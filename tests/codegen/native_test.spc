// The native backend: LIR text compiles to an object, which links with a C driver and runs, on the host
// and for wasm32 (with a wasi-sdk in WASI_SDK_PATH and wasmtime on the PATH, as the wasm lane has).
import lir::ir as *;
import lir::parse as lparse;
import lir::verify as verify;
import target::native as nat;
import target::table as tgt;
import target::win64 as w64;
import target::aapcs64 as aa;
import target::sysv as sv;
import target::wasmabi as wa;
import codegen::abi as ab;
import tests::cli_harness as cli;
import std::platform::fs;
import std::platform::process;
import stdio;
import stdlib;
import module::loader;
import std::cpu;
import std::cpu::detect;

// The package options a test may set (`object_of`): sibling calls (`Package.tail`), 32-byte vectors
// (`Package.vector`: x86-64's ymm registers with AVX2), binary16 instructions (`Package.half`: arithmetic
// on macOS arm64, whose every processor has FEAT_FP16, else conversions), 64-byte vectors (x86-64's zmm
// registers with AVX-512), `popcnt`, SSE4.1's roundings (`Package.sse41`), arm64's LSE atomics and RCpc
// acquire loads (`Package.lse`, `Package.rcpc`); equal edges of a body sharing one record, as the
// optimizer's rewrites may leave them (`SHARE`); no frame pointer kept (`Package.omit_fp`); a fused
// multiply-add (`Package.fma`: x86-64's FMA3); x86-64's `lzcnt` (`Package.lzcnt`); loops at 16-byte
// boundaries in functions placed by their lines (`Package.align_loops`, `Package.fit_lines`); arm64's
// FEAT_CSSC (`Cpu.cssc`); x86-64's BMI1, BMI2 and MOVBE together (`Cpu.bmi1`, `Cpu.bmi2`, `Cpu.movbe`);
// the dot products of bytes and of signed 2-byte lanes (`Cpu.vec_dot`); and arm64's SVE predicates
// (`Cpu.vpred`).
const TAIL: u32 = 1;
const WIDE: u32 = 2;
const HALF: u32 = 4;
const Z512: u32 = 8;
const POPCNT: u32 = 16;
const SSE41: u32 = 32;
const LSE: u32 = 64;
const RCPC: u32 = 128;
const SHARE: u32 = 256;
const OMIT_FP: u32 = 512;
const FMA: u32 = 1024;
const LZCNT: u32 = 2048;
const LINES: u32 = 4096;
const CSSC: u32 = 8192;
const BMI: u32 = 16384;
const DOT: u32 = 32768;
const RELAXED: u32 = 65536;
const LSE_RT: u32 = 131072;
const DIT: u32 = 262144;
const CSSC_RT: u32 = 524288;
const V3_RT: u32 = 1048576;
const VPRED: u32 = 2097152;

// Compile LIR `text` natively on the host, link it with C `driver` and run it; the exit code, or -1 when
// a step failed (the failure on stderr). 0 on a host without a native backend.
fn run_native(text: str, driver: str) i32 {
    return run_native_with(text, driver, 0);
}

// `run_native` with package options `opts` (TAIL, WIDE, HALF, Z512, POPCNT).
fn run_native_with(text: str, driver: str, opts: u32) i32 {
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return 0;
    }
    return run_lir(text, driver, tgt::host_os(), tgt::host_isa(), unsafe str::from_cstr(cli::cc_name()), "", opts);
}

// `run_native` with 32-byte vectors on an x86-64 host: the driver's `main` (`int main(void) {`) returns 0
// first on a processor without AVX2. 0 on another host.
fn run_wide(text: str, driver: str) i32 {
    if tgt::host_isa() != tgt::axis_index("x86_64", true) {
        return 0;
    }
    let head = "int main(void) {\n";
    let at = driver.find(head);
    assert(at >= 0, "the driver's main");
    let d = format(
        "{}{}  if (!__builtin_cpu_supports(\"avx2\")) return 0;\n{}",
        driver.slice(0, at as usize),
        head,
        driver.slice(at as usize + head.len(), driver.len()),
    );
    return run_native_with(text, &d, WIDE);
}

// `run_native` with `popcnt` on an x86-64 host: the driver's `main` returns 0 first on a processor without
// it. 0 on another host.
fn run_popcnt(text: str, driver: str) i32 {
    return run_x64_feature(text, driver, "popcnt", POPCNT);
}

// `run_native` with SSE4.1 on an x86-64 host, as `run_popcnt`.
fn run_sse41(text: str, driver: str) i32 {
    return run_x64_feature(text, driver, "sse4.1", SSE41);
}

// `run_native` with SVE predicates (`Cpu.vpred`) on an arm64 Linux host: the driver's `main` returns 0 first
// on a processor without SVE (`getauxval(AT_HWCAP)`'s HWCAP_SVE). 0 on another host, which has no SVE
// outside streaming mode (macOS) or no runner for it.
fn run_sve(text: str, driver: str) i32 {
    if tgt::host_isa() != tgt::axis_index("aarch64", true) || tgt::host_os() != tgt::axis_index("linux", false) {
        return 0;
    }
    let head = "int main(void) {\n";
    let at = driver.find(head);
    assert(at >= 0, "the driver's main");
    let d = format(
        "#include <sys/auxv.h>\n{}{}  if (!(getauxval(AT_HWCAP) & (1UL << 22))) return 0;\n{}",
        driver.slice(0, at as usize),
        head,
        driver.slice(at as usize + head.len(), driver.len()),
    );
    return run_native_with(text, &d, VPRED);
}

// `run_native` with package option `opt` on an x86-64 host: the driver's `main` returns 0 first on a
// processor without feature `name` (`__builtin_cpu_supports`). 0 on another host.
fn run_x64_feature(text: str, driver: str, name: str, opt: u32) i32 {
    if tgt::host_isa() != tgt::axis_index("x86_64", true) {
        return 0;
    }
    let head = "int main(void) {\n";
    let at = driver.find(head);
    assert(at >= 0, "the driver's main");
    let d = format(
        "{}{}  if (!__builtin_cpu_supports(\"{}\")) return 0;\n{}",
        driver.slice(0, at as usize),
        head,
        name,
        driver.slice(at as usize + head.len(), driver.len()),
    );
    return run_native_with(text, &d, opt);
}

// `run_native` with 32-byte vectors, SSE4.1 and FMA3 on an x86-64 host: the driver's `main` returns 0 first on a
// processor without AVX2 or FMA3. 0 on another host.
fn run_fma(text: str, driver: str) i32 {
    if tgt::host_isa() != tgt::axis_index("x86_64", true) {
        return 0;
    }
    let head = "int main(void) {\n";
    let at = driver.find(head);
    assert(at >= 0, "the driver's main");
    let d = format(
        "{}{}  if (!__builtin_cpu_supports(\"avx2\") || !__builtin_cpu_supports(\"fma\")) return 0;\n{}",
        driver.slice(0, at as usize),
        head,
        driver.slice(at as usize + head.len(), driver.len()),
    );
    return run_native_with(text, &d, WIDE | SSE41 | FMA);
}

// `run_native` with BMI1, BMI2 and MOVBE on an x86-64 host: the driver's `main` returns 0 first on a
// processor without one of them (CPUID leaf 7 EBX bits 3 and 8, leaf 1 ECX bit 22). 0 on another host.
fn run_bmi(text: str, driver: str) i32 {
    if tgt::host_isa() != tgt::axis_index("x86_64", true) {
        return 0;
    }
    let head = "int main(void) {\n";
    let at = driver.find(head);
    assert(at >= 0, "the driver's main");
    let d = format(
        "#include <cpuid.h>\n{}{}  {{ unsigned a, b, c, e; if (!__get_cpuid_count(7, 0, &a, &b, &c, &e) || (b >> 3 & 1) == 0 || (b >> 8 & 1) == 0) return 0; if (!__get_cpuid(1, &a, &b, &c, &e) || (c >> 22 & 1) == 0) return 0; }}\n{}",
        driver.slice(0, at as usize),
        head,
        driver.slice(at as usize + head.len(), driver.len()),
    );
    return run_native_with(text, &d, BMI);
}

// `run_native_with` of `text` and `driver` on an x86-64 host with x86-64-v3's scalar instructions (BMI1,
// BMI2, MOVBE, POPCNT, LZCNT, FMA with the OS's AVX state), at the run-time level (`V3_RT`); 0 elsewhere.
fn run_v3(text: str, driver: str) i32 {
    if tgt::host_isa() != tgt::axis_index("x86_64", true) {
        return 0;
    }
    let head = "int main(void) {\n";
    let at = driver.find(head);
    assert(at >= 0, "the driver's main");
    let d = format(
        "#include <cpuid.h>\n{}{}  {{ unsigned a, b, c, e; if (!__get_cpuid_count(7, 0, &a, &b, &c, &e) || (b >> 3 & 1) == 0 || (b >> 8 & 1) == 0) return 0; if (!__get_cpuid(1, &a, &b, &c, &e) || (c >> 22 & 1) == 0 || (c >> 23 & 1) == 0 || (c >> 12 & 1) == 0 || (c >> 27 & 1) == 0) return 0; if (!__get_cpuid(0x80000001, &a, &b, &c, &e) || (c >> 5 & 1) == 0) return 0; unsigned lo, hi; __asm__ volatile(\"xgetbv\" : \"=a\"(lo), \"=d\"(hi) : \"c\"(0)); if ((lo & 6) != 6) return 0; }}\n{}",
        driver.slice(0, at as usize),
        head,
        driver.slice(at as usize + head.len(), driver.len()),
    );
    return run_native_with(text, &d, V3_RT);
}

// A Microsoft x64 frame aligned past 16 bytes (a 64-byte slot) whose values across a call take more
// registers than the callee-saved ones keeps one for the unwind information's frame register: r15 stays
// out of the allocation (`x64gen`).
@test
fn an_over_aligned_windows_frame_keeps_a_frame_register() {
    let lir = "lir ptr 8\nsym @f fn global\nsym @g fn global\nfn @f\n  sig (i64, ptr) -> i64\n  slot s0 size 64 align 6\nb0(v0: i64, v1: ptr):\n  v2 = slotaddr s0\n  store v0, v2 align 6\n  v3 = load.i64 v1+0 align 3\n  v4 = load.i64 v1+8 align 3\n  v5 = load.i64 v1+16 align 3\n  v6 = load.i64 v1+24 align 3\n  v7 = load.i64 v1+32 align 3\n  v8 = load.i64 v1+40 align 3\n  v9 = load.i64 v1+48 align 3\n  v10 = load.i64 v1+56 align 3\n  v11 = load.i64 v1+64 align 3\n  v12 = load.i64 v1+72 align 3\n  v13 = call.i64 @g(v2) : (ptr) -> i64\n  v14 = mul.i64 v13, v3\n  v15 = mul.i64 v14, v4\n  v16 = mul.i64 v15, v5\n  v17 = mul.i64 v16, v6\n  v18 = mul.i64 v17, v7\n  v19 = mul.i64 v18, v8\n  v20 = mul.i64 v19, v9\n  v21 = mul.i64 v20, v10\n  v22 = mul.i64 v21, v11\n  v23 = mul.i64 v22, v12\n  v24 = load.i64 v2 align 6\n  v25 = add.i64 v23, v24\n  ret v25\n";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Microsoft x64 object");
}

// The byte products of `std::simd::matrix` on the AMX tiles (ffi/sc_amx.spc), under the emulator command
// `SC_SDE` names on an x86-64 Linux host (Intel SDE as CI's AVX-512 lane runs it: a Sapphire Rapids, which
// has AMX-INT8): the program finds AMX, Linux grants the tile state, and `mul_i8` and `mul_u8i8` equal the
// reference sums on shapes with every kind of edge block and inner-dimension tail and on shapes with none.
// Nothing elsewhere: no host here has AMX.
@test(timeout = 1800)
fn amx_byte_products_match_the_sums_under_the_emulator() {
    let sde = stdlib::get_env("SC_SDE").unwrap_or(String::new());
    if sde.len() == 0 || tgt::host_isa() != tgt::axis_index("x86_64", true) || tgt::host_os() != tgt::axis_index(
        "linux",
        false,
    ) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", AMX_CHECK);
    let r = cli::superc_in(p.dir(), "build main.spc --profile=release -o amx");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "the program builds");
    let mut out = format("{}/out.txt", p.dir());
    let mut cmd = format("{} \"{}/amx\"", sde.as_str(), p.dir());
    let rc = cli::run_with(cmd.cstr(), null, out.cstr(), null, "");
    let text = cli::read_text(&out);
    assert(
        rc == 0 && text.contains("amx-int8 true, tiles granted true") && text.contains("wrong elements 0"),
        text.as_str(),
    );
}

const AMX_CHECK: str = M"(import std::simd::matrix;
import std::cpu;
import std::cpu::detect as detect;

// The reference: each element the wrapping sum of the products.
fn reference(c: []mut i32, a: []i32, b: []i32, m: usize, k: usize, n: usize) {
    for i in 0..m {
        for j in 0..n {
            let mut s: i32 = 0;
            for p in 0..k {
                s = s.wrapping_add(a[i * k + p].wrapping_mul(b[p * n + j]));
            }
            c[i * n + j] = s;
        }
    }
}

fn main() i32 {
    println("amx-int8 {}, tiles granted {}", detect::has(cpu::Feature::AmxInt8), detect::request(cpu::Feature::AmxInt8));
    let shapes: [(usize, usize, usize); 11] = [(1, 1, 1), (3, 5, 7), (16, 64, 16), (32, 64, 32), (33, 65, 31), (17, 200, 50), (64, 128, 64), (5, 1000, 3), (40, 3, 70), (100, 70, 40), (48, 64, 96)];
    let mut x: u64 = 0x9E3779B97F4A7C15;
    let mut bad: u32 = 0;
    for s in shapes {
        let (m, k, n) = s;
        let mut a = Vector::<i8>::new();
        let mut au = Vector::<u8>::new();
        let mut b = Vector::<i8>::new();
        let mut ai = Vector::<i32>::new();
        let mut aui = Vector::<i32>::new();
        let mut bi = Vector::<i32>::new();
        for _ in 0..m * k {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            a.push(x as i8);
            au.push((x >> 8) as u8);
            ai.push(x as i8);
            aui.push((x >> 8) as u8);
        }
        for _ in 0..k * n {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            b.push(x as i8);
            bi.push(x as i8);
        }
        let mut c = Vector::<i32>::new();
        let mut r = Vector::<i32>::new();
        for _ in 0..m * n {
            c.push(7);
            r.push(0);
        }
        matrix::mul_i8(&mut c, &a, &b, m, k, n);
        reference(&mut r, &ai, &bi, m, k, n);
        for i in 0..m * n {
            if c[i] != r[i] {
                bad += 1;
            }
        }
        matrix::mul_u8i8(&mut c, &au, &b, m, k, n);
        reference(&mut r, &aui, &bi, m, k, n);
        for i in 0..m * n {
            if c[i] != r[i] {
                bad += 1;
            }
        }
    }
    println("9 shapes, i8 and u8 x i8, wrong elements {}", bad);
    return (bad != 0) as i32;
}
)";

// `run_native` with 64-byte vectors on an x86-64 host: under the emulator command `SC_SDE` names (Intel
// SDE, as CI's AVX-512 lane runs), else the driver's `main` returns 0 first on a processor without
// AVX-512 BW. 0 on another host.
fn run_zmm(text: str, driver: str) i32 {
    if tgt::host_isa() != tgt::axis_index("x86_64", true) || !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return 0;
    }
    let sde = stdlib::get_env("SC_SDE").unwrap_or(String::new());
    if sde.len() != 0 {
        let runner = format("{} ", sde.as_str());
        return run_lir(
            text,
            driver,
            tgt::host_os(),
            tgt::host_isa(),
            unsafe str::from_cstr(cli::cc_name()),
            &runner,
            Z512,
        );
    }
    let head = "int main(void) {\n";
    let at = driver.find(head);
    assert(at >= 0, "the driver's main");
    let d = format(
        "{}{}  if (!__builtin_cpu_supports(\"avx512bw\")) return 0;\n{}",
        driver.slice(0, at as usize),
        head,
        driver.slice(at as usize + head.len(), driver.len()),
    );
    return run_native_with(text, &d, Z512);
}

// `run_native` for wasm32, its pointers 4 bytes in place of the text's 8: the wasi-sdk's clang links,
// wasmtime runs. 0 without WASI_SDK_PATH.
fn run_wasm(text: str, driver: str) i32 {
    let sdk = stdlib::get_env("WASI_SDK_PATH").unwrap_or(String::new());
    if sdk.len() == 0 {
        return 0;
    }
    assert(text.starts_with("lir ptr 8\n"), "the text's header");
    let t = format("lir ptr 4\n{}", text.slice(10, text.len()));
    let cc = format("\"{}/bin/clang\" --target=wasm32-wasip1", sdk.as_str());
    return run_lir(&t, driver, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), &cc, "wasmtime run ", 0);
}

// `run_wasm` with relaxed SIMD (`Cpu.relaxed`); 0 without WASI_SDK_PATH.
fn run_wasm_relaxed(text: str, driver: str) i32 {
    let sdk = stdlib::get_env("WASI_SDK_PATH").unwrap_or(String::new());
    if sdk.len() == 0 {
        return 0;
    }
    let t = format("lir ptr 4\n{}", text.slice(10, text.len()));
    let cc = format("\"{}/bin/clang\" --target=wasm32-wasip1", sdk.as_str());
    return run_lir(
        &t,
        driver,
        tgt::axis_index("wasm", false),
        tgt::axis_index("wasm32", true),
        &cc,
        "wasmtime run ",
        RELAXED,
    );
}

// Compile LIR `text` for `(os, isa)` into object `obj`, with package options `opts` (TAIL, WIDE, HALF, Z512, POPCNT);
// whether it did (the failure on stderr).
fn object_of(text: str, os: i32, isa: i32, opts: u32, obj: &mut Vector<u8>) bool {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    if q.is_none() {
        eprint("parse: {}\n", err.as_str());
        return false;
    }
    let mut p = q.unwrap();
    p.tail = (opts & TAIL) != 0;
    p.omit_fp = (opts & OMIT_FP) != 0;
    p.cpu.popcnt = (opts & POPCNT) != 0;
    p.cpu.lzcnt = (opts & LZCNT) != 0;
    p.align_loops = (opts & LINES) != 0;
    p.fit_lines = p.align_loops;
    // The lanes the target counts and swaps in registers, as a build sets them (`CEmit`): with AVX-512 also
    // the leading zeros of 4- and 8-byte lanes (CD and VL).
    p.cpu.vec_bits = tgt::isa(isa).vector_bits;
    if (opts & Z512) != 0 && isa == tgt::axis_index("x86_64", true) {
        p.cpu.vec_bits |= 0x0C;
    }
    p.cpu.sse41 = (opts & SSE41) != 0;
    // SSE4.1 implies SSSE3's byte lookups and SSE3's alternating sums.
    p.cpu.vtbl = p.cpu.sse41 && isa == tgt::axis_index("x86_64", true);
    p.cpu.addsub = p.cpu.vtbl;
    p.cpu.lse = (opts & LSE) != 0;
    // The run-time levels' flags (`Package.copy_flags`), as a build of the target sets them (`CEmit`):
    // arm64 Linux's LSE and RCPC, then CSSC too; x86-64-v3's scalar instructions.
    if (opts & (LSE_RT | CSSC_RT)) != 0 {
        p.copy_flags.push(CPU_LSE | CPU_RCPC);
    }
    if (opts & CSSC_RT) != 0 {
        p.copy_flags.push(CPU_LSE | CPU_RCPC | CPU_CSSC);
    }
    if (opts & V3_RT) != 0 {
        p.copy_flags.push(CPU_POPCNT | CPU_LZCNT | CPU_BMI1 | CPU_BMI2 | CPU_MOVBE | CPU_FMA);
    }
    // A build's DIT mode, the target's (`CEmit`).
    p.dit = (switch tgt::target_of(os, isa) {
        Some(r) if (opts & DIT) != 0 => r.dit,
        _ => tgt::DIT_NONE,
    });
    p.cpu.rcpc = (opts & RCPC) != 0;
    p.cpu.fma = (opts & FMA) != 0;
    p.cpu.cssc = (opts & CSSC) != 0;
    p.cpu.bmi1 = (opts & BMI) != 0;
    p.cpu.bmi2 = p.cpu.bmi1;
    p.cpu.movbe = p.cpu.bmi1;
    p.cpu.relaxed = (opts & RELAXED) != 0;
    p.cpu.vpred = (opts & VPRED) != 0;
    p.cpu.vec_dot = if (opts & DOT) != 0 {
        0x301
    } else {
        0
    };
    p.bitrev = isa == tgt::axis_index("aarch64", true);
    // The aggregates the backend copies, as a build sets them (`CEmit`).
    p.arg_copy = if tgt::callconv_of(os, isa).arg_copy != 0 {
        tgt::callconv_of(os, isa).arg_copy
    } else {
        tgt::isa(isa).arg_copy
    };
    if (opts & WIDE) != 0 {
        p.cpu.vector = 32;
    }
    if (opts & Z512) != 0 {
        p.cpu.vector = 64;
    }
    if (opts & HALF) != 0 {
        p.cpu.half = if isa == tgt::axis_index("aarch64", true) && os == tgt::axis_index("macos", false) {
            HALF_ARITH
        } else {
            HALF_CVT
        };
    }
    if (opts & SHARE) != 0 {
        for d in 0..p.bodies.len() {
            share_edges(p.bodies.index_mut(d));
        }
    }
    let mut v = verify::Verifier::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE && s.kind == SK_FUNC && !v.check(&p, p.spell(s.name), &p.bodies[s.def as usize]) {
            eprint("verify: {}\n", v.err.as_str());
            return false;
        }
    }
    // The thunks `prepare` adds compile too.
    if !nat::prepare(&mut p, os, isa, &mut err) {
        eprint("native: {}\n", err.as_str());
        return false;
    }
    let mut fs_ = Vector::<u32>::new();
    let mut ds = Vector::<u32>::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE {
            if s.kind == SK_FUNC {
                fs_.push(i as u32);
            } else {
                ds.push(i as u32);
            }
        }
    }
    if !nat::object(&p, os, isa, fs_[0..fs_.len()], ds[0..ds.len()], "", obj, &mut err) {
        eprint("native: {}\n", err.as_str());
        return false;
    }
    return true;
}

// Each jump's and branch's edge of `b` that equals an earlier one (its target and arguments) takes that
// one's record.
fn share_edges(b: &mut Body) {
    let mut seen = Vector::<u32>::new();
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        if bk.len == 0 {
            continue;
        }
        let at = (bk.start + bk.len - 1) as usize;
        let mut t = b.insts[at];
        if t.op == O_JMP {
            t.a = shared_edge(b, &mut seen, t.a);
        } else if t.op == O_BR {
            t.b = shared_edge(b, &mut seen, t.b);
            t.c = shared_edge(b, &mut seen, t.c);
        }
        b.insts[at] = t;
    }
}

// The edge of `seen` equal to edge `e` of `b`, else `e`, which `seen` takes.
fn shared_edge(b: &Body, seen: &mut Vector<u32>, e: u32) u32 {
    for j in 0..seen.len() {
        let s = seen[j];
        let mut same = b.edge_target(s) == b.edge_target(e) && b.edge_nargs(s) == b.edge_nargs(e);
        for q in 0..b.edge_nargs(e) {
            same = same && b.edge_arg(s, q) == b.edge_arg(e, q);
        }
        if same {
            return s;
        }
    }
    seen.push(e);
    return e;
}

// `text` with each function symbol of the package that `driver` names marked `used`: C reaches it by name,
// so it takes the C convention (Microsoft x64 passes an aggregate of 9 to 16 bytes by reference, where
// Super-C's own convention takes two registers: `x64gen::sc_conv`).
fn c_reached(text: str, driver: str) String {
    let mut out = String::new();
    let mut lines = text.split("\n");
    let mut first = true;
    loop {
        let line = switch lines.next() {
            Some(l) => l,
            None => {
                break;
            },
        };
        if !first {
            out.push_str("\n");
        }
        first = false;
        // `used` is the first keyword after the linkage (`lir::parse`).
        let sp = line.find(" fn global");
        if line.starts_with("sym @") && sp >= 0 && !names(line, "ext") && !names(line, "used") && names(
            driver,
            line.slice(5, sp as usize),
        ) {
            let at = sp as usize + 10;
            out.push_str(line.slice(0, at));
            out.push_str(" used");
            out.push_str(line.slice(at, line.len()));
        } else {
            out.push_str(line);
        }
    }
    return out;
}

// Whether C text `c` holds identifier `name` as a whole word.
const fn names(c: str, name: str) bool {
    let mut from: usize = 0;
    while from + name.len() <= c.len() {
        let at = c.slice(from, c.len()).find(name);
        if at < 0 {
            return false;
        }
        let i = from + at as usize;
        let e = i + name.len();
        if (i == 0 || !ident_byte(c.byte_at(i - 1))) && (e == c.len() || !ident_byte(c.byte_at(e))) {
            return true;
        }
        from = i + 1;
    }
    return false;
}

const fn ident_byte(c: u8) bool {
    return c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' || c == b'_';
}

// Compile LIR `text` for `(os, isa)` (with package options `opts`), link it with C `driver` by C compiler
// command `cc` and run the program through command prefix `runner`; the exit code, or -1 when a step
// failed (the failure on stderr).
fn run_lir(text: str, driver: str, os: i32, isa: i32, cc: str, runner: str, opts: u32) i32 {
    let mut obj = Vector::<u8>::new();
    let lir = c_reached(text, driver);
    if !object_of(&lir, os, isa, opts, &mut obj) {
        return -1;
    }
    let dir = format("{}/native_{}", cli::tmp_dir().as_str(), process::pid().unwrap_or(1));
    let _ = fs::mkdir_all(&dir);
    let op = format("{}/lir.o", dir.as_str());
    let cp = format("{}/main.c", dir.as_str());
    let bp = format("{}/prog", dir.as_str());
    let f = stdio::fopen(&op, "wb");
    unsafe stdio::fwrite(obj.as_ptr(), 1, obj.len(), f);
    unsafe stdio::fclose(f);
    let g = stdio::fopen(&cp, "wb");
    unsafe stdio::fwrite(driver.ptr(), 1, driver.len(), g);
    unsafe stdio::fclose(g);
    // The driver may call the C math library: its link flag where the C library does not hold it.
    let mut cmd = format("{} -o \"{}\" \"{}\" \"{}\" {}", cc, bp.as_str(), cp.as_str(), op.as_str(), tgt::os(os).libm);
    if cli::run_with(cmd.cstr(), null, null, null, "") != 0 {
        return -1;
    }
    let mut run = format("{}\"{}\"", runner, bp.as_str());
    let rc = cli::run_with(run.cstr(), null, null, null, "");
    // SC_NATIVE_KEEP keeps the object and the program for a look.
    if stdlib::getenv("SC_NATIVE_KEEP") == null {
        let _ = fs::remove_all(&dir);
    } else {
        eprint("native: kept {}\n", dir.as_str());
    }
    return rc;
}

@test
fn arithmetic_and_a_loop_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @sum_to fn global\nsym @mid fn global\nfn @sum_to\n  sig (i32) -> i64\nb0(v0: i32):\n  v1 = iconst.i64 0\n  v2 = iconst.i32 0\n  v3 = iconst.i32 1\n  jmp b1(v2, v1)\nb1(v4: i32, v5: i64):\n  v6 = icmp.ult v4, v0\n  br v6, b3, b2\nb2:\n  ret v5\nb3:\n  v7 = zext.i64 v4\n  v8 = add.i64 v5, v7\n  v9 = add.i32 v4, v3\n  jmp b1(v9, v8)\nfn @mid\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2, v3 = addo.s.i64 v0, v1\n  br v3, b2, b1\nb1:\n  v4 = iconst.i64 2\n  v5 = sdiv.i64 v2, v4\n  ret v5\nb2:\n  v6 = iconst.i64 -1\n  ret v6\n";
    let drv = "#include <stdint.h>\nint64_t sum_to(int32_t);\nint64_t mid(int64_t, int64_t);\nint main(void) {\n  if (sum_to(10) != 45) return 1;\n  if (mid(10, 31) != 20) return 2;\n  if (mid(INT64_MAX, 1) != -1) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// The system operations run as the processor's instructions: the spin hint and the barriers, the cycle
// counter, the floating-point control state against the driver's own read of it; on x86-64 CPUID and
// XGETBV against the driver's, on arm64 RDSVL where SME is. wasm32 has the spin hint and the barriers.
@test
fn system_operations_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let common = "lir ptr 8\nsym @sysops fn global\nsym @spin fn global\nsym @machine fn global\nfn @sysops\n  sig (ptr) -> i64\nb0(v0: ptr):\n  sys.spin\n  sys.barrier\n  sys.keep v0\n  sys.fpsave v0\n  v1 = sys.cycles.i64\n  v2 = sys.cycles.i64\n  v3 = sub.i64 v2, v1\n  ret v3\nfn @spin\n  sig (ptr) -> void\nb0(v0: ptr):\n  sys.spin\n  sys.barrier\n  sys.keep v0\n  ret\n";
    let x64 = "fn @machine\n  sig (ptr, i32) -> i64\nb0(v0: ptr, v1: i32):\n  v2 = iconst.i32 0\n  sys.cpuid v0, v1, v2\n  v3 = iconst.i64 0\n  v4 = icmp.ne v1, v2\n  br v4, b2, b1\nb1:\n  ret v3\nb2:\n  v5 = sys.xgetbv.i64 v2\n  ret v5\n";
    let a64 = "fn @machine\n  sig (ptr, i32) -> i64\nb0(v0: ptr, v1: i32):\n  v2 = iconst.i64 0\n  v3 = iconst.i32 0\n  v4 = icmp.ne v1, v3\n  br v4, b2, b1\nb1:\n  ret v2\nb2:\n  v5 = sys.svl.i64\n  ret v5\n";
    let drv = M"(#include <stdint.h>
#include <string.h>
#if defined(__APPLE__) && defined(__aarch64__)
#include <sys/sysctl.h>
#elif defined(__linux__) && defined(__aarch64__)
#include <sys/auxv.h>
#endif
int64_t sysops(void *);
void spin(void *);
int64_t machine(void *, int32_t);
int main(void) {
  uint64_t buf[2] = {0, 0};
#if defined(__x86_64__) || defined(__aarch64__)
  if (sysops(buf) < 0) return 1;
#endif
#if defined(__x86_64__)
  uint32_t m = 0;
  uint16_t cw = 0;
  __asm__ volatile("stmxcsr %0" : "=m"(m));
  __asm__ volatile("fnstcw %0" : "=m"(cw));
  if ((uint32_t)buf[0] != m || (uint16_t)(buf[0] >> 32) != cw) return 2;
  uint32_t r[4] = {0, 0, 0, 0};
  uint32_t a, b, c, d;
  (void)machine(r, 0);
  __asm__ volatile("cpuid" : "=a"(a), "=b"(b), "=c"(c), "=d"(d) : "a"(0), "c"(0));
  if (r[0] != a || r[1] != b || r[2] != c || r[3] != d) return 3;
  (void)machine(r, 1);
  if ((r[2] >> 27 & 1) != 0) {
    uint32_t lo, hi;
    __asm__ volatile("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0));
    if ((uint64_t)machine(r, 1) != ((uint64_t)hi << 32 | lo)) return 4;
  }
#elif defined(__aarch64__)
  uint64_t f = 0;
  __asm__ volatile("mrs %0, fpcr" : "=r"(f));
  if (buf[0] != f) return 2;
  int sme = 0;
#if defined(__APPLE__)
  size_t n = sizeof(sme);
  if (sysctlbyname("hw.optional.arm.FEAT_SME", &sme, &n, 0, 0) != 0) sme = 0;
#elif defined(__linux__)
  sme = (getauxval(AT_HWCAP2) >> 23 & 1) != 0;
#endif
  if (sme) {
    uint64_t v = 0;
    __asm__ volatile(".arch_extension sme\n\trdsvl %0, #1" : "=r"(v));
    if ((uint64_t)machine(buf, 1) != v || v == 0) return 3;
  }
#else
  spin(buf);
#endif
  return 0;
}
)";
    let isa = tgt::isa(tgt::host_isa()).name;
    if isa == "x86_64" || isa == "aarch64" {
        let text = format(
            "{}{}",
            common,
            if isa == "x86_64" {
                x64
            } else {
                a64
            },
        );
        assert_eq(run_native(&text, drv), 0);
    }
    let w = "lir ptr 8\nsym @spin fn global\nfn @spin\n  sig (ptr) -> void\nb0(v0: ptr):\n  sys.spin\n  sys.barrier\n  sys.keep v0\n  ret\n";
    assert_eq(run_wasm(w, drv), 0);
}

@test
fn wide_integers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @div fn global\nsym @mul fn global\nsym @shr fn global\nfn @div\n  sig (i64, i64, i64, ptr) -> i64\nb0(v0: i64, v1: i64, v2: i64, v3: ptr):\n  v4 = zext.i128 v0\n  v5 = wconst.i128 0x40, 0x0\n  v6 = shl.i128 v4, v5\n  v7 = zext.i128 v1\n  v8 = or.i128 v6, v7\n  v9 = zext.i128 v2\n  v10 = urem.i128 v8, v9\n  v11 = trunc.i64 v10\n  store v11, v3 align 3\n  v12 = udiv.i128 v8, v9\n  v13 = trunc.i64 v12\n  ret v13\nfn @mul\n  sig (i64, i64, ptr) -> i64\nb0(v0: i64, v1: i64, v2: ptr):\n  v3 = zext.i128 v0\n  v4 = zext.i128 v1\n  v5 = mul.i128 v3, v4\n  v6 = wconst.i128 0x40, 0x0\n  v7 = lshr.i128 v5, v6\n  v8 = trunc.i64 v7\n  store v8, v2 align 3\n  v9 = trunc.i64 v5\n  ret v9\nfn @shr\n  sig (i64, i64, i32) -> i64\nb0(v0: i64, v1: i64, v2: i32):\n  v3 = sext.i128 v1\n  v4 = wconst.i128 0x40, 0x0\n  v5 = shl.i128 v3, v4\n  v6 = zext.i128 v0\n  v7 = or.i128 v5, v6\n  v8 = zext.i128 v2\n  v9 = ashr.i128 v7, v8\n  v10 = trunc.i64 v9\n  ret v10\n";
    // Microsoft x64 code divides through the runtime's `__sc_<name>` (`std::rt::builtins`), which a C
    // driver alone does not link: the driver defines them.
    let drv = "#include <stdint.h>\n#ifdef _WIN32\ntypedef unsigned __int128 u128;\nvoid __sc_udivti3(u128 *o, const u128 *a, const u128 *b) { *o = *a / *b; }\nvoid __sc_umodti3(u128 *o, const u128 *a, const u128 *b) { *o = *a % *b; }\n#endif\nint64_t div(int64_t, int64_t, int64_t, int64_t *);\nint64_t mul(int64_t, int64_t, int64_t *);\nint64_t shr(int64_t, int64_t, int32_t);\nint main(void) {\n  int64_t r = 0;\n  if (div(3, 5, 7, &r) != (int64_t)(((unsigned __int128)3 << 64 | 5) / 7) || r != (int64_t)(((unsigned __int128)3 << 64 | 5) % 7)) return 1;\n  int64_t h = 0;\n  if (mul(-1, -1, &h) != 1 || h != -2) return 2;\n  if (shr(0, -2, 65) != -1 || shr(0, 4, 1) != 0 || shr(0, 4, 64) != 4 || shr(8, 0, 3) != 1) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A loop header's parameter keeps its home past its last use to the back edge, which writes it again;
// here its last use is the checked increment in the back edge's own block.
@test
fn loop_parameters_keep_their_homes() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @id fn global\nsym @f fn global\nfn @f\n  sig (ptr, i64) -> i64\nb0(v0: ptr, v1: i64):\n  v2 = iconst.i64 0\n  v3 = iconst.i64 1\n  jmp b1(v2, v2, v0)\nb1(v4: i64, v5: i64, v6: ptr):\n  v7 = icmp.ult v4, v1\n  br v7, b2, b3\nb2:\n  v8 = load.i64 v6 align 3\n  v9 = call.i64 @id(v8) : (i64) -> i64\n  v10 = add.i64 v5, v9\n  v11 = ptradd v6+8\n  v12, v13 = addo.u.i64 v4, v3\n  br v13, b4, b1(v12, v10, v11)\nb3:\n  ret v5\nb4: cold\n  panic \"attempt to add with overflow\"\n";
    let drv = "#include <stdint.h>\nint64_t f(const int64_t *, int64_t);\nint64_t id(int64_t x) { return x; }\nvoid __sc_panic(const char *m) { (void)m; __builtin_trap(); }\nint main(void) {\n  int64_t a[4] = {1, 2, 3, 4};\n  return f(a, 4) == 10 ? 0 : 1;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Values a loop keeps past their last use in its last block hold their homes over the back edge: a
// later value of that block takes no register or slot of theirs.
@test
fn loop_kept_values_keep_their_homes() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @id fn global\nsym @f fn global\nfn @f\n  sig (ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, i64) -> i64\nb0(v0: ptr, v1: ptr, v2: ptr, v3: ptr, v4: ptr, v5: ptr, v6: ptr, v7: ptr, v8: i64):\n  v9 = iconst.i64 0\n  v10 = iconst.i64 1\n  jmp b1(v9, v9)\nb1(v11: i64, v12: i64):\n  v13 = icmp.ult v11, v8\n  br v13, b2, b3\nb2:\n  v14 = load.i64 v0 align 3\n  v15 = load.i64 v1 align 3\n  v16 = load.i64 v2 align 3\n  v17 = load.i64 v3 align 3\n  v18 = load.i64 v4 align 3\n  v19 = load.i64 v5 align 3\n  v20 = load.i64 v6 align 3\n  v21 = load.i64 v7 align 3\n  v22 = add.i64 v14, v15\n  v23 = add.i64 v22, v16\n  v24 = add.i64 v23, v17\n  v25 = add.i64 v24, v18\n  v26 = add.i64 v25, v19\n  v27 = add.i64 v26, v20\n  v28 = add.i64 v27, v21\n  v29 = add.i64 v12, v28\n  v30 = call.i64 @id(v29) : (i64) -> i64\n  v31 = call.i64 @id(v11) : (i64) -> i64\n  v32 = add.i64 v31, v10\n  jmp b1(v32, v30)\nb3:\n  ret v12\n";
    let drv = "#include <stdint.h>\nint64_t f(const int64_t *, const int64_t *, const int64_t *, const int64_t *, const int64_t *, const int64_t *, const int64_t *, const int64_t *, int64_t);\nint64_t id(int64_t x) { return x; }\nint main(void) {\n  int64_t a[8] = {1, 2, 3, 4, 5, 6, 7, 8};\n  return f(a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7, 3) == 108 ? 0 : 1;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A comparison only branches and selects read, an `and` only tested against 0 (an 8-bit one with the
// bits above its width set in its register), a product added or subtracted, a shifted field masked:
// each folds into its user's instruction where the target has one, with the scalar results.
@test
fn folded_compares_and_fields_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @tst8 fn global\nsym @tst64 fn global\nsym @msub fn global\nsym @madd fn global\nsym @field fn global\nsym @field32 fn global\nsym @spread fn global\nfn @tst8\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = trunc.i8 v0\n  v3 = trunc.i8 v1\n  v4 = and.i8 v2, v3\n  v5 = iconst.i8 0\n  v6 = icmp.eq v4, v5\n  v7 = iconst.i32 7\n  v8 = iconst.i32 9\n  v9 = select.i32 v6, v7, v8\n  ret v9\nfn @tst64\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = and.i64 v0, v1\n  v3 = iconst.i64 0\n  v4 = icmp.ne v2, v3\n  br v4, b1, b2\nb1:\n  v5 = iconst.i64 1\n  ret v5\nb2:\n  v6 = iconst.i64 2\n  ret v6\nfn @msub\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = mul.i64 v1, v2\n  v4 = sub.i64 v0, v3\n  ret v4\nfn @madd\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = mul.i32 v1, v2\n  v4 = add.i32 v0, v3\n  ret v4\nfn @field\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 12\n  v2 = lshr.i64 v0, v1\n  v3 = iconst.i64 255\n  v4 = and.i64 v2, v3\n  ret v4\nfn @field32\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 28\n  v2 = lshr.i32 v0, v1\n  v3 = iconst.i32 15\n  v4 = and.i32 v2, v3\n  ret v4\nfn @spread\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = icmp.slt v0, v1\n  v3 = select.i64 v2, v0, v1\n  v4 = select.i64 v2, v1, v0\n  v5 = sub.i64 v4, v3\n  ret v5\n";
    let drv = "#include <stdint.h>\nint32_t tst8(int32_t, int32_t);\nint64_t tst64(int64_t, int64_t);\nint64_t msub(int64_t, int64_t, int64_t);\nint32_t madd(int32_t, int32_t, int32_t);\nint64_t field(int64_t);\nint32_t field32(int32_t);\nint64_t spread(int64_t, int64_t);\nint main(void) {\n  if (tst8(0x100, 0x1FF) != 7 || tst8(0x101, 0x01) != 9) return 1;\n  if (tst64(INT64_C(1) << 40, INT64_C(1) << 40) != 1 || tst64(INT64_C(1) << 40, 1) != 2) return 2;\n  if (msub(100, 7, 9) != 37 || msub(0, -3, 5) != 15) return 3;\n  if (madd(1, 0x10000, 0x10000) != 1 || madd(-4, 3, 2) != 2) return 4;\n  if (field(INT64_C(0xABCDE123456)) != 0x23 || field(-1) != 255) return 5;\n  if (field32((int32_t)0xF0000000u) != 15 || field32(0x0FFFFFFF) != 0) return 6;\n  if (spread(3, -5) != 8 || spread(-5, 3) != 8) return 7;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// `and`s and `or`s of comparisons fold into chains of conditional comparisons (arm64 `ccmp`, `ccmn` for a
// negative constant): nested, mixed, of 8 and 64 bits, against registers, as a value, a branch's
// condition and a select's.
@test
fn chains_of_compared_flags_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @and3 fn global\nsym @mix fn global\nsym @small fn global\nsym @wide fn global\nsym @brc fn global\nsym @selc fn global\nfn @and3\n  sig (i32, i32, i32) -> i8\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 3\n  v4 = iconst.i32 9\n  v5 = iconst.i32 0\n  v6 = icmp.eq v0, v3\n  v7 = icmp.ult v1, v4\n  v8 = icmp.ne v2, v5\n  v9 = and.i8 v7, v8\n  v10 = and.i8 v6, v9\n  ret v10\nfn @mix\n  sig (i32, i32, i32) -> i8\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 -7\n  v4 = icmp.slt v0, v3\n  v5 = icmp.sgt v1, v2\n  v6 = or.i8 v4, v5\n  v7 = iconst.i32 100\n  v8 = icmp.ule v2, v7\n  v9 = and.i8 v6, v8\n  ret v9\nfn @small\n  sig (i8, i8) -> i8\nb0(v0: i8, v1: i8):\n  v2 = iconst.i8 -3\n  v3 = icmp.sge v0, v2\n  v4 = icmp.ult v1, v0\n  v5 = or.i8 v3, v4\n  ret v5\nfn @wide\n  sig (i64, i64) -> i8\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 1000000\n  v3 = icmp.ugt v0, v2\n  v4 = icmp.eq v1, v0\n  v5 = and.i8 v3, v4\n  ret v5\nfn @brc\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 0\n  v3 = icmp.eq v0, v2\n  v4 = icmp.eq v1, v2\n  v5 = or.i8 v3, v4\n  br v5, b1, b2\nb1:\n  v6 = iconst.i32 11\n  ret v6\nb2:\n  v7 = iconst.i32 22\n  ret v7\nfn @selc\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 5\n  v3 = icmp.sgt v0, v2\n  v4 = icmp.slt v1, v2\n  v5 = and.i8 v3, v4\n  v6 = select.i64 v5, v0, v1\n  ret v6\n";
    let drv = "#include <stdint.h>\nint8_t and3(int32_t, int32_t, int32_t);\nint8_t mix(int32_t, int32_t, int32_t);\nint8_t small(int8_t, int8_t);\nint8_t wide(int64_t, int64_t);\nint32_t brc(int32_t, int32_t);\nint64_t selc(int64_t, int64_t);\nint main(void) {\n  for (int32_t a = -12; a < 12; a++)\n    for (int32_t b = -12; b < 12; b++)\n      for (int32_t c = -2; c < 120; c += 7) {\n        if (and3(a, b, c) != (a == 3 && (uint32_t)b < 9 && c != 0)) return 1;\n        if (mix(a, b, c) != ((a < -7 || b > c) && (uint32_t)c <= 100)) return 2;\n      }\n  for (int32_t a = -128; a < 128; a++)\n    for (int32_t b = -128; b < 128; b += 3)\n      if (small((int8_t)a, (int8_t)b) != (a >= -3 || (uint8_t)b < (uint8_t)a)) return 3;\n  int64_t ws[5] = {0, 1000000, 1000001, INT64_C(1) << 40, -1};\n  for (int i = 0; i < 5; i++)\n    for (int j = 0; j < 5; j++)\n      if (wide(ws[i], ws[j]) != ((uint64_t)ws[i] > 1000000 && ws[j] == ws[i])) return 4;\n  for (int32_t a = -1; a < 2; a++)\n    for (int32_t b = -1; b < 2; b++)\n      if (brc(a, b) != ((a == 0 || b == 0) ? 11 : 22)) return 5;\n  for (int64_t a = 0; a < 10; a++)\n    for (int64_t b = 0; b < 10; b++)\n      if (selc(a, b) != ((a > 5 && b < 5) ? a : b)) return 6;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A chain of 8 comparisons of values loaded before a branch, 20 of them live across it, in a body that
// calls only in rare blocks, compiles: each comparison of the chain locks its operands' registers only
// until it is emitted (arm64 has 16 registers for values loaded at their use).
@test
fn long_chains_of_held_comparisons_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @boom fn global\nsym @ne9 fn global\nfn @ne9\n  sig (ptr, i64, i32, i32) -> i8\nb0(v0: ptr, v1: i64, v2: i32, v3: i32):\n  v4 = iconst.i8 1\n  v5 = iconst.i8 0\n  v6 = zext.i64 v2\n  v7 = icmp.uge v6, v1\n  br v7, b2, b1\nb1:\n  v8 = ptradd v0, v6 * 88 inbounds nonnull\n  v9 = load.i64 v8 align 0\n  v10 = load.i64 v8+8 align 0\n  v11 = load.i64 v8+16 align 0\n  v12 = load.i64 v8+24 align 0\n  v13 = load.i64 v8+32 align 0\n  v14 = load.i64 v8+40 align 0\n  v15 = load.i64 v8+48 align 0\n  v16 = load.i64 v8+56 align 0\n  v17 = load.i64 v8+64 align 0\n  v18 = load.i8 v8+82 align 0\n  v19 = zext.i64 v3\n  v20 = icmp.uge v19, v1\n  br v20, b4, b3\nb2: unlikely\n  call @boom() : () -> void\n  unreachable\nb3:\n  v21 = ptradd v0, v19 * 88 inbounds nonnull\n  v22 = load.i64 v21 align 0\n  v23 = load.i64 v21+8 align 0\n  v24 = load.i64 v21+16 align 0\n  v25 = load.i64 v21+24 align 0\n  v26 = load.i64 v21+32 align 0\n  v27 = load.i64 v21+40 align 0\n  v28 = load.i64 v21+48 align 0\n  v29 = load.i64 v21+56 align 0\n  v30 = load.i64 v21+64 align 0\n  v31 = load.i8 v21+82 align 0\n  v32 = icmp.ne v18, v31\n  v33 = icmp.ne v9, v22\n  v34 = or.i8 v32, v33\n  v35 = icmp.ne v10, v23\n  v36 = or.i8 v34, v35\n  v37 = icmp.ne v11, v24\n  v38 = or.i8 v36, v37\n  v39 = icmp.ne v12, v25\n  v40 = or.i8 v38, v39\n  v41 = icmp.ne v13, v26\n  v42 = or.i8 v40, v41\n  v43 = icmp.ne v14, v27\n  v44 = or.i8 v42, v43\n  v45 = icmp.ne v15, v28\n  v46 = or.i8 v44, v45\n  br v46, b6, b5\nb4: unlikely\n  call @boom() : () -> void\n  unreachable\nb5:\n  v47 = icmp.ne v16, v29\n  v48 = icmp.eq v17, v30\n  v49 = icmp.ule v48, v47\n  br v49, b6, b7\nb6:\n  ret v5\nb7:\n  ret v4\n";
    let drv = "#include <stdint.h>\n#include <stdlib.h>\n#include <string.h>\nstruct k { uint64_t l[9]; uint8_t pad[10]; uint8_t tag; uint8_t rest[5]; };\nvoid boom(void) { abort(); }\nint8_t ne9(const struct k *, uint64_t, int32_t, int32_t);\nint main(void) {\n  struct k v[2];\n  memset(v, 0, sizeof v);\n  for (int i = 0; i < 9; i++) v[0].l[i] = 0x0101010101010101ull * (i + 1);\n  v[0].tag = 3;\n  v[1] = v[0];\n  if (ne9(v, 2, 0, 1) != 1) return 1;\n  for (int i = 0; i < 9; i++) {\n    v[1] = v[0];\n    v[1].l[i] ^= 1ull << (i * 7);\n    if (ne9(v, 2, 0, 1) != 0) return 2 + i;\n  }\n  v[1] = v[0];\n  v[1].tag = 4;\n  return ne9(v, 2, 1, 0) != 0 ? 20 : 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A bit count of a 32-bit value truncated from a 64-bit one counts the 32 bits only: the register's bits
// above them are not the value's.
@test
fn a_narrow_bit_count_ignores_the_bits_above_it() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @pop32 fn global\nfn @pop32\n  sig (i64) -> i32\nb0(v0: i64):\n  v1 = trunc.i32 v0\n  v2 = popcnt.i32 v1\n  ret v2\n";
    let drv = "#include <stdint.h>\nint32_t pop32(int64_t);\nint main(void) {\n  return pop32(-1) != 32 || pop32(INT64_C(0x500000003)) != 2;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A branch on a float comparison whose sides each return a value returns a select (arm64 `fcmp` with
// `fcsel`, a comparison with zero against #0.0), for every ordered and unordered condition and NaN or
// signed zero operands.
@test
fn float_return_diamonds_select() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @s_olt fn global\nsym @s_ogt fn global\nsym @s_ole fn global\nsym @s_oge fn global\nsym @s_oeq fn global\nsym @s_une fn global\nsym @s_uno fn global\nsym @s_one fn global\nsym @s_ueq fn global\nsym @fneg_abs fn global\nfn @s_olt\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.olt v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @s_ogt\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.ogt v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @s_ole\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.ole v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @s_oge\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.oge v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @s_oeq\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.oeq v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @s_une\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.une v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @s_uno\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.uno v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @s_one\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.one v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @s_ueq\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.ueq v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @fneg_abs\n  sig (f32) -> f32\nb0(v0: f32):\n  v1 = fconst.f32 0x0\n  v2 = fcmp.olt v0, v1\n  br v2, b1, b2\nb1:\n  v3 = fneg.f32 v0\n  ret v3\nb2:\n  ret v0\n";
    let drv = "#include <math.h>\ndouble s_olt(double, double, double, double);\ndouble s_ogt(double, double, double, double);\ndouble s_ole(double, double, double, double);\ndouble s_oge(double, double, double, double);\ndouble s_oeq(double, double, double, double);\ndouble s_une(double, double, double, double);\ndouble s_uno(double, double, double, double);\ndouble s_one(double, double, double, double);\ndouble s_ueq(double, double, double, double);\nfloat fneg_abs(float);\nint main(void) {\n  double v[6] = {0.0, -0.0, 1.0, -2.5, 1e300, NAN};\n  for (int i = 0; i < 6; i++)\n    for (int j = 0; j < 6; j++) {\n      double a = v[i], b = v[j];\n      if (s_olt(a, b, 1.0, 2.0) != ((a < b) ? 1.0 : 2.0)) return 1;\n      if (s_ogt(a, b, 1.0, 2.0) != ((a > b) ? 1.0 : 2.0)) return 2;\n      if (s_ole(a, b, 1.0, 2.0) != ((a <= b) ? 1.0 : 2.0)) return 3;\n      if (s_oge(a, b, 1.0, 2.0) != ((a >= b) ? 1.0 : 2.0)) return 4;\n      if (s_oeq(a, b, 1.0, 2.0) != ((a == b) ? 1.0 : 2.0)) return 5;\n      if (s_une(a, b, 1.0, 2.0) != ((!(a == b)) ? 1.0 : 2.0)) return 6;\n      if (s_uno(a, b, 1.0, 2.0) != ((a != a || b != b) ? 1.0 : 2.0)) return 7;\n      if (s_one(a, b, 1.0, 2.0) != ((a < b || a > b) ? 1.0 : 2.0)) return 8;\n      if (s_ueq(a, b, 1.0, 2.0) != (!(a < b || a > b) ? 1.0 : 2.0)) return 9;\n      float f = (float)a;\n      float w = f < 0.0f ? -f : f;\n      float g = fneg_abs(f);\n      if (!(g == w || (g != g && w != w)) || signbit(g) != signbit(w)) return 20;\n    }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A parameter of 8 or 16 bits that a loop compares and shifts, passed with other bits above its type (C
// passes a 32-bit value): the loop reads it extended (arm64 extends it once on entry).
@test
fn small_parameters_a_loop_compares_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @count fn global\nsym @below fn global\nfn @count\n  sig (ptr, i64, i8) -> i64\nb0(v0: ptr, v1: i64, v2: i8):\n  v3 = iconst.i64 0\n  v4 = iconst.i64 1\n  jmp b1(v3, v3)\nb1(v5: i64, v6: i64):\n  v7 = icmp.ult v5, v1\n  br v7, b2, b3\nb2:\n  v8 = ptradd v0, v5 * 1\n  v9 = load.i8 v8 align 0\n  v10 = icmp.eq v9, v2\n  v11 = zext.i64 v10\n  v12 = add.i64 v6, v11\n  v13 = add.i64 v5, v4\n  jmp b1(v13, v12)\nb3:\n  ret v6\nfn @below\n  sig (ptr, i64, i16) -> i64\nb0(v0: ptr, v1: i64, v2: i16):\n  v3 = iconst.i64 0\n  v4 = iconst.i64 1\n  v5 = iconst.i16 1\n  jmp b1(v3, v3)\nb1(v6: i64, v7: i64):\n  v8 = icmp.ult v6, v1\n  br v8, b2, b3\nb2:\n  v9 = ptradd v0, v6 * 1\n  v10 = load.i8 v9 align 0\n  v11 = zext.i16 v10\n  v12 = lshr.i16 v2, v5\n  v13 = icmp.ult v11, v12\n  v14 = zext.i64 v13\n  v15 = add.i64 v7, v14\n  v16 = add.i64 v6, v4\n  jmp b1(v16, v15)\nb3:\n  ret v7\n";
    let drv = "#include <stdint.h>\nuint64_t count(const uint8_t *, uint64_t, uint32_t);\nuint64_t below(const uint8_t *, uint64_t, uint32_t);\nint main(void) {\n  uint8_t s[256];\n  for (int i = 0; i < 256; i++) s[i] = (uint8_t)(i * 37);\n  for (uint32_t c = 0; c < 256; c += 17) {\n    uint64_t want = 0, under = 0;\n    for (int i = 0; i < 256; i++) {\n      want += s[i] == c;\n      under += s[i] < ((c * 3) >> 1);\n    }\n    if (count(s, 256, 0xABCD0000u | c) != want) return 1;\n    if (below(s, 256, 0xAB0000u | (c * 3)) != under) return 2;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A run of 8-byte stores of 0 at consecutive offsets (x86-64: a zeroed xmm register stored 16 bytes at a
// time, an odd last store alone; arm64: a zeroed q register stored by `stp q` per 32 bytes from a 16-byte
// offset, the rest by `stp xzr`), and one a volatile store breaks, write those bytes alone; a rare block
// the layout puts after such a run, of lower instructions, keeps its stores.
@test
fn runs_of_zero_stores_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @zero5 fn global\nsym @zero4 fn global\nsym @zcold fn global\nsym @zero9 fn global\nfn @zero9\n  sig (ptr) -> void\nb0(v0: ptr):\n  v1 = iconst.i64 0\n  store v1, v0+16 align 0\n  store v1, v0+24 align 0\n  store v1, v0+32 align 0\n  store v1, v0+40 align 0\n  store v1, v0+48 align 0\n  store v1, v0+56 align 0\n  store v1, v0+64 align 0\n  store v1, v0+72 align 0\n  store v1, v0+80 align 0\n  ret\nfn @zero5\n  sig (ptr) -> void\nb0(v0: ptr):\n  v1 = iconst.i64 0\n  store v1, v0+8 align 0\n  store v1, v0+16 align 0\n  store v1, v0+24 align 0\n  store v1, v0+32 align 0\n  store v1, v0+40 align 0\n  ret\nfn @zero4\n  sig (ptr) -> void\nb0(v0: ptr):\n  v1 = iconst.i64 0\n  store v1, v0 align 0\n  store v1, v0+8 align 0\n  store v1, v0+16 align 0 volatile\n  store v1, v0+24 align 0\n  ret\nfn @zcold\n  sig (ptr, i8) -> void\nb0(v0: ptr, v1: i8):\n  v2 = iconst.i64 0\n  v3 = iconst.i64 7\n  br v1, b1, b2\nb1: unlikely\n  store v3, v0+40 align 0\n  ret\nb2:\n  store v2, v0 align 0\n  store v2, v0+8 align 0\n  store v2, v0+16 align 0\n  store v2, v0+24 align 0\n  ret\n";
    let drv = "#include <stdint.h>\nvoid zero5(uint64_t *);\nvoid zero4(uint64_t *);\nvoid zcold(uint64_t *, int8_t);\nvoid zero9(uint64_t *);\nint main(void) {\n  uint64_t z[13];\n  for (int i = 0; i < 13; i++) z[i] = 5;\n  zero9(z);\n  for (int i = 0; i < 13; i++) if (z[i] != (i >= 2 && i < 11 ? 0 : 5)) return 7;\n  uint64_t a[7];\n  for (int i = 0; i < 7; i++) a[i] = 0x1111111111111111ull * (i + 1);\n  zero5(a);\n  if (a[0] != 0x1111111111111111ull || a[6] != 0x7777777777777777ull) return 1;\n  for (int i = 1; i < 6; i++) if (a[i] != 0) return 2;\n  uint64_t b[5];\n  for (int i = 0; i < 5; i++) b[i] = 9;\n  zero4(b);\n  for (int i = 0; i < 4; i++) if (b[i] != 0) return 3;\n  if (b[4] != 9) return 4;\n  uint64_t c[6] = {1, 1, 1, 1, 1, 1};\n  zcold(c, 0);\n  if (c[0] != 0 || c[3] != 0 || c[5] != 1) return 5;\n  zcold(c, 1);\n  if (c[5] != 7) return 6;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Atomic read-modify-writes that return the old value, compare-and-swaps that store and that do not, and
// acquire and sequentially consistent loads of 8 to 64 bits: arm64 with LSE (`ldadd`, `cas`) and without
// (exclusive load and store loops), with RCpc (`ldapr`) and without.
@test
fn atomic_operations_of_every_width_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @at fn global
fn @at
  sig (ptr, ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr, v4: ptr):
  v5 = iconst.i8 53
  v6 = armw.add.i8 v5, v0 acq_rel
  v7 = iconst.i8 17
  v8 = armw.sub.i8 v7, v0 relaxed
  v9 = iconst.i8 90
  v10 = armw.and.i8 v9, v0 seq_cst
  v11 = iconst.i8 129
  v12 = armw.or.i8 v11, v0 acquire
  v13 = iconst.i8 126
  v14 = armw.xor.i8 v13, v0 release
  v15 = iconst.i8 108
  v16 = armw.xchg.i8 v15, v0 seq_cst
  v17 = iconst.i8 108
  v18 = iconst.i8 71
  v19 = acas v0, v17, v18 seq_cst seq_cst
  v20 = iconst.i8 19
  v21 = acas v0, v17, v20 acquire relaxed
  v22 = aload.i8 v0 acquire
  v23 = aload.i8 v0 seq_cst
  v24 = iconst.i16 53
  v25 = armw.add.i16 v24, v1 acq_rel
  v26 = iconst.i16 17
  v27 = armw.sub.i16 v26, v1 relaxed
  v28 = iconst.i16 90
  v29 = armw.and.i16 v28, v1 seq_cst
  v30 = iconst.i16 129
  v31 = armw.or.i16 v30, v1 acquire
  v32 = iconst.i16 126
  v33 = armw.xor.i16 v32, v1 release
  v34 = iconst.i16 108
  v35 = armw.xchg.i16 v34, v1 seq_cst
  v36 = iconst.i16 108
  v37 = iconst.i16 71
  v38 = acas v1, v36, v37 seq_cst seq_cst
  v39 = iconst.i16 19
  v40 = acas v1, v36, v39 acquire relaxed
  v41 = aload.i16 v1 acquire
  v42 = aload.i16 v1 seq_cst
  v43 = iconst.i32 53
  v44 = armw.add.i32 v43, v2 acq_rel
  v45 = iconst.i32 17
  v46 = armw.sub.i32 v45, v2 relaxed
  v47 = iconst.i32 90
  v48 = armw.and.i32 v47, v2 seq_cst
  v49 = iconst.i32 129
  v50 = armw.or.i32 v49, v2 acquire
  v51 = iconst.i32 126
  v52 = armw.xor.i32 v51, v2 release
  v53 = iconst.i32 108
  v54 = armw.xchg.i32 v53, v2 seq_cst
  v55 = iconst.i32 108
  v56 = iconst.i32 71
  v57 = acas v2, v55, v56 seq_cst seq_cst
  v58 = iconst.i32 19
  v59 = acas v2, v55, v58 acquire relaxed
  v60 = aload.i32 v2 acquire
  v61 = aload.i32 v2 seq_cst
  v62 = iconst.i64 53
  v63 = armw.add.i64 v62, v3 acq_rel
  v64 = iconst.i64 17
  v65 = armw.sub.i64 v64, v3 relaxed
  v66 = iconst.i64 90
  v67 = armw.and.i64 v66, v3 seq_cst
  v68 = iconst.i64 129
  v69 = armw.or.i64 v68, v3 acquire
  v70 = iconst.i64 126
  v71 = armw.xor.i64 v70, v3 release
  v72 = iconst.i64 108
  v73 = armw.xchg.i64 v72, v3 seq_cst
  v74 = iconst.i64 108
  v75 = iconst.i64 71
  v76 = acas v3, v74, v75 seq_cst seq_cst
  v77 = iconst.i64 19
  v78 = acas v3, v74, v77 acquire relaxed
  v79 = aload.i64 v3 acquire
  v80 = aload.i64 v3 seq_cst
  store v6, v4+0 align 0
  store v8, v4+8 align 0
  store v10, v4+16 align 0
  store v12, v4+24 align 0
  store v14, v4+32 align 0
  store v16, v4+40 align 0
  store v19, v4+48 align 0
  store v21, v4+56 align 0
  store v22, v4+64 align 0
  store v23, v4+72 align 0
  store v25, v4+80 align 0
  store v27, v4+88 align 0
  store v29, v4+96 align 0
  store v31, v4+104 align 0
  store v33, v4+112 align 0
  store v35, v4+120 align 0
  store v38, v4+128 align 0
  store v40, v4+136 align 0
  store v41, v4+144 align 0
  store v42, v4+152 align 0
  store v44, v4+160 align 0
  store v46, v4+168 align 0
  store v48, v4+176 align 0
  store v50, v4+184 align 0
  store v52, v4+192 align 0
  store v54, v4+200 align 0
  store v57, v4+208 align 0
  store v59, v4+216 align 0
  store v60, v4+224 align 0
  store v61, v4+232 align 0
  store v63, v4+240 align 0
  store v65, v4+248 align 0
  store v67, v4+256 align 0
  store v69, v4+264 align 0
  store v71, v4+272 align 0
  store v73, v4+280 align 0
  store v76, v4+288 align 0
  store v78, v4+296 align 0
  store v79, v4+304 align 0
  store v80, v4+312 align 0
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid at(void *, void *, void *, void *, unsigned char *);\n#define CHECK(T, at0, x) { T v = (T)(x); T w; uint64_t o = at0; \\\n  memcpy(&w, r + o, sizeof(T)); if (w != v) return 1; v = (T)(v + 0x35); o += 8; \\\n  memcpy(&w, r + o, sizeof(T)); if (w != v) return 2; v = (T)(v - 0x11); o += 8; \\\n  memcpy(&w, r + o, sizeof(T)); if (w != v) return 3; v = (T)(v & 0x5A); o += 8; \\\n  memcpy(&w, r + o, sizeof(T)); if (w != v) return 4; v = (T)(v | 0x81); o += 8; \\\n  memcpy(&w, r + o, sizeof(T)); if (w != v) return 5; v = (T)(v ^ 0x7E); o += 8; \\\n  memcpy(&w, r + o, sizeof(T)); if (w != v) return 6; o += 8; \\\n  if (r[o] != 1) return 7; o += 8; \\\n  if (r[o] != 0) return 8; o += 8; \\\n  memcpy(&w, r + o, sizeof(T)); if (w != 0x47) return 9; o += 8; \\\n  memcpy(&w, r + o, sizeof(T)); if (w != 0x47) return 10; }\nint main(void) {\n  uint8_t a = 0xF3; uint16_t b = 0x8123; uint32_t c = 0x80001234u; uint64_t d = 0x8000000012345678ull;\n  unsigned char r[320];\n  memset(r, 0xEE, sizeof r);\n  at(&a, &b, &c, &d, r);\n  CHECK(uint8_t, 0, 0xF3) CHECK(uint16_t, 80, 0x8123) CHECK(uint32_t, 160, 0x80001234u)\n  CHECK(uint64_t, 240, 0x8000000012345678ull)\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_native_with(lir, drv, LSE | RCPC), 0);
}

// Trailing zeros and set bits of 8 to 64 bits; the minimum and maximum of two values, signed and unsigned,
// by every comparison and both sides of its select, and of a value and a constant within and past an 8-bit
// immediate; and the lane-by-lane forms (minimum, maximum and their reductions of 8-byte lanes, the absolute
// value, minimum, maximum, trailing zeros and set bits of a 4-byte vector's lanes): arm64 with FEAT_CSSC
// (`ctz`, `cnt`, `smin`, `umax`, `abs` of general registers, on a host that has it) and without.
@test
fn counts_minimums_and_maximums_of_every_width_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @absl8 fn global
sym @absg8 fn global
sym @absl16 fn global
sym @absg16 fn global
sym @absl32 fn global
sym @absg32 fn global
sym @absl64 fn global
sym @absg64 fn global
sym @ctz8 fn global
sym @popcnt8 fn global
sym @smin8 fn global
sym @smax8 fn global
sym @umax8 fn global
sym @umax28 fn global
sym @smax28 fn global
sym @umin8 fn global
sym @smaxk8 fn global
sym @umink8 fn global
sym @smink8 fn global
sym @umaxk8 fn global
sym @ctz16 fn global
sym @popcnt16 fn global
sym @smin16 fn global
sym @smax16 fn global
sym @umax16 fn global
sym @umax216 fn global
sym @smax216 fn global
sym @umin16 fn global
sym @smaxk16 fn global
sym @umink16 fn global
sym @smink16 fn global
sym @umaxk16 fn global
sym @sminb16 fn global
sym @ctz32 fn global
sym @popcnt32 fn global
sym @smin32 fn global
sym @smax32 fn global
sym @umax32 fn global
sym @umax232 fn global
sym @smax232 fn global
sym @umin32 fn global
sym @smaxk32 fn global
sym @umink32 fn global
sym @smink32 fn global
sym @umaxk32 fn global
sym @sminb32 fn global
sym @ctz64 fn global
sym @popcnt64 fn global
sym @smin64 fn global
sym @smax64 fn global
sym @umax64 fn global
sym @umax264 fn global
sym @smax264 fn global
sym @umin64 fn global
sym @smaxk64 fn global
sym @umink64 fn global
sym @smink64 fn global
sym @umaxk64 fn global
sym @sminb64 fn global
sym @vminmax fn global
fn @ctz8
  sig (i8) -> i8
b0(v0: i8):
  v1 = ctz.i8 v0
  ret v1
fn @popcnt8
  sig (i8) -> i8
b0(v0: i8):
  v1 = popcnt.i8 v0
  ret v1
fn @smin8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = icmp.slt v0, v1
  v3 = select.i8 v2, v0, v1
  ret v3
fn @smax8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = icmp.sgt v0, v1
  v3 = select.i8 v2, v0, v1
  ret v3
fn @umax8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = icmp.ult v0, v1
  v3 = select.i8 v2, v1, v0
  ret v3
fn @umax28
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = icmp.uge v0, v1
  v3 = select.i8 v2, v0, v1
  ret v3
fn @smax28
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = icmp.sle v0, v1
  v3 = select.i8 v2, v1, v0
  ret v3
fn @umin8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = icmp.ugt v0, v1
  v3 = select.i8 v2, v1, v0
  ret v3
fn @smaxk8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 -100
  v2 = icmp.sgt v0, v1
  v3 = select.i8 v2, v0, v1
  ret v3
fn @umink8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 200
  v2 = icmp.ult v0, v1
  v3 = select.i8 v2, v0, v1
  ret v3
fn @smink8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 -128
  v2 = icmp.slt v0, v1
  v3 = select.i8 v2, v0, v1
  ret v3
fn @umaxk8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 255
  v2 = icmp.ugt v0, v1
  v3 = select.i8 v2, v0, v1
  ret v3
fn @ctz16
  sig (i16) -> i16
b0(v0: i16):
  v1 = ctz.i16 v0
  ret v1
fn @popcnt16
  sig (i16) -> i16
b0(v0: i16):
  v1 = popcnt.i16 v0
  ret v1
fn @smin16
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = icmp.slt v0, v1
  v3 = select.i16 v2, v0, v1
  ret v3
fn @smax16
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = icmp.sgt v0, v1
  v3 = select.i16 v2, v0, v1
  ret v3
fn @umax16
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = icmp.ult v0, v1
  v3 = select.i16 v2, v1, v0
  ret v3
fn @umax216
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = icmp.uge v0, v1
  v3 = select.i16 v2, v0, v1
  ret v3
fn @smax216
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = icmp.sle v0, v1
  v3 = select.i16 v2, v1, v0
  ret v3
fn @umin16
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = icmp.ugt v0, v1
  v3 = select.i16 v2, v1, v0
  ret v3
fn @smaxk16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 -100
  v2 = icmp.sgt v0, v1
  v3 = select.i16 v2, v0, v1
  ret v3
fn @umink16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 200
  v2 = icmp.ult v0, v1
  v3 = select.i16 v2, v0, v1
  ret v3
fn @smink16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 -128
  v2 = icmp.slt v0, v1
  v3 = select.i16 v2, v0, v1
  ret v3
fn @umaxk16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 255
  v2 = icmp.ugt v0, v1
  v3 = select.i16 v2, v0, v1
  ret v3
fn @sminb16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 1000
  v2 = icmp.slt v0, v1
  v3 = select.i16 v2, v0, v1
  ret v3
fn @ctz32
  sig (i32) -> i32
b0(v0: i32):
  v1 = ctz.i32 v0
  ret v1
fn @popcnt32
  sig (i32) -> i32
b0(v0: i32):
  v1 = popcnt.i32 v0
  ret v1
fn @smin32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = icmp.slt v0, v1
  v3 = select.i32 v2, v0, v1
  ret v3
fn @smax32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = icmp.sgt v0, v1
  v3 = select.i32 v2, v0, v1
  ret v3
fn @umax32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = icmp.ult v0, v1
  v3 = select.i32 v2, v1, v0
  ret v3
fn @umax232
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = icmp.uge v0, v1
  v3 = select.i32 v2, v0, v1
  ret v3
fn @smax232
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = icmp.sle v0, v1
  v3 = select.i32 v2, v1, v0
  ret v3
fn @umin32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = icmp.ugt v0, v1
  v3 = select.i32 v2, v1, v0
  ret v3
fn @smaxk32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 -100
  v2 = icmp.sgt v0, v1
  v3 = select.i32 v2, v0, v1
  ret v3
fn @umink32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 200
  v2 = icmp.ult v0, v1
  v3 = select.i32 v2, v0, v1
  ret v3
fn @smink32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 -128
  v2 = icmp.slt v0, v1
  v3 = select.i32 v2, v0, v1
  ret v3
fn @umaxk32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 255
  v2 = icmp.ugt v0, v1
  v3 = select.i32 v2, v0, v1
  ret v3
fn @sminb32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1000
  v2 = icmp.slt v0, v1
  v3 = select.i32 v2, v0, v1
  ret v3
fn @ctz64
  sig (i64) -> i64
b0(v0: i64):
  v1 = ctz.i64 v0
  ret v1
fn @popcnt64
  sig (i64) -> i64
b0(v0: i64):
  v1 = popcnt.i64 v0
  ret v1
fn @smin64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.slt v0, v1
  v3 = select.i64 v2, v0, v1
  ret v3
fn @smax64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.sgt v0, v1
  v3 = select.i64 v2, v0, v1
  ret v3
fn @umax64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  v3 = select.i64 v2, v1, v0
  ret v3
fn @umax264
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.uge v0, v1
  v3 = select.i64 v2, v0, v1
  ret v3
fn @smax264
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.sle v0, v1
  v3 = select.i64 v2, v1, v0
  ret v3
fn @umin64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ugt v0, v1
  v3 = select.i64 v2, v1, v0
  ret v3
fn @smaxk64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -100
  v2 = icmp.sgt v0, v1
  v3 = select.i64 v2, v0, v1
  ret v3
fn @umink64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 200
  v2 = icmp.ult v0, v1
  v3 = select.i64 v2, v0, v1
  ret v3
fn @smink64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -128
  v2 = icmp.slt v0, v1
  v3 = select.i64 v2, v0, v1
  ret v3
fn @umaxk64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 255
  v2 = icmp.ugt v0, v1
  v3 = select.i64 v2, v0, v1
  ret v3
fn @sminb64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1000
  v2 = icmp.slt v0, v1
  v3 = select.i64 v2, v0, v1
  ret v3
fn @vminmax
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v2i64 v0 align 0
  v3 = load.v2i64 v0+16 align 0
  v4 = vop.min.s.v2i64 (v2, v3)
  store v4, v1 align 0
  v5 = vop.max.v2i64 (v2, v3)
  store v5, v1+16 align 0
  v6 = vop.reduce_min.i64 (v2)
  store v6, v1+32 align 0
  v7 = vop.reduce_max.s.i64 (v3)
  store v7, v1+40 align 0
  v8 = load.v4i8 v0+32 align 0
  v9 = load.v4i8 v0+36 align 0
  v10 = vop.wrapping_abs.s.v4i8 (v8)
  store v10, v1+48 align 0
  v11 = vop.min.v4i8 (v8, v9)
  store v11, v1+52 align 0
  v12 = vop.max.s.v4i8 (v8, v9)
  store v12, v1+56 align 0
  v13 = vop.trailing_zeros.v4i8 (v8)
  store v13, v1+60 align 0
  v14 = vop.count_ones.v4i8 (v9)
  store v14, v1+64 align 0
  ret
fn @absl8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 0
  v2 = icmp.slt v0, v1
  v3 = neg.i8 v0
  v4 = select.i8 v2, v3, v0
  ret v4
fn @absg8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 0
  v2 = icmp.sge v0, v1
  v3 = sub.i8 v1, v0
  v4 = select.i8 v2, v0, v3
  ret v4
fn @absl16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 0
  v2 = icmp.slt v0, v1
  v3 = neg.i16 v0
  v4 = select.i16 v2, v3, v0
  ret v4
fn @absg16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 0
  v2 = icmp.sge v0, v1
  v3 = sub.i16 v1, v0
  v4 = select.i16 v2, v0, v3
  ret v4
fn @absl32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.slt v0, v1
  v3 = neg.i32 v0
  v4 = select.i32 v2, v3, v0
  ret v4
fn @absg32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.sge v0, v1
  v3 = sub.i32 v1, v0
  v4 = select.i32 v2, v0, v3
  ret v4
fn @absl64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.slt v0, v1
  v3 = neg.i64 v0
  v4 = select.i64 v2, v3, v0
  ret v4
fn @absg64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.sge v0, v1
  v3 = sub.i64 v1, v0
  v4 = select.i64 v2, v0, v3
  ret v4
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
uint8_t ctz8(uint8_t); uint8_t popcnt8(uint8_t);
uint8_t smin8(int8_t, int8_t);
uint8_t smax8(int8_t, int8_t);
uint8_t smax28(int8_t, int8_t);
uint8_t umax8(uint8_t, uint8_t);
uint8_t umax28(uint8_t, uint8_t);
uint8_t umin8(uint8_t, uint8_t);
uint8_t smaxk8(int8_t); uint8_t smink8(int8_t);
uint16_t ctz16(uint16_t); uint16_t popcnt16(uint16_t);
uint16_t smin16(int16_t, int16_t);
uint16_t smax16(int16_t, int16_t);
uint16_t smax216(int16_t, int16_t);
uint16_t umax16(uint16_t, uint16_t);
uint16_t umax216(uint16_t, uint16_t);
uint16_t umin16(uint16_t, uint16_t);
uint16_t smaxk16(int16_t); uint16_t smink16(int16_t);
uint16_t umink16(uint16_t); uint16_t umaxk16(uint16_t); uint16_t sminb16(int16_t);
uint32_t ctz32(uint32_t); uint32_t popcnt32(uint32_t);
uint32_t smin32(int32_t, int32_t);
uint32_t smax32(int32_t, int32_t);
uint32_t smax232(int32_t, int32_t);
uint32_t umax32(uint32_t, uint32_t);
uint32_t umax232(uint32_t, uint32_t);
uint32_t umin32(uint32_t, uint32_t);
uint32_t smaxk32(int32_t); uint32_t smink32(int32_t);
uint32_t umink32(uint32_t); uint32_t umaxk32(uint32_t); uint32_t sminb32(int32_t);
uint64_t ctz64(uint64_t); uint64_t popcnt64(uint64_t);
uint64_t smin64(int64_t, int64_t);
uint64_t smax64(int64_t, int64_t);
uint64_t smax264(int64_t, int64_t);
uint64_t umax64(uint64_t, uint64_t);
uint64_t umax264(uint64_t, uint64_t);
uint64_t umin64(uint64_t, uint64_t);
uint64_t smaxk64(int64_t); uint64_t smink64(int64_t);
uint64_t umink64(uint64_t); uint64_t umaxk64(uint64_t); uint64_t sminb64(int64_t);
uint8_t absl8(int8_t); uint8_t absg8(int8_t);
uint16_t absl16(int16_t); uint16_t absg16(int16_t);
uint32_t absl32(int32_t); uint32_t absg32(int32_t);
uint64_t absl64(int64_t); uint64_t absg64(int64_t);
void vminmax(const unsigned char *, unsigned char *);
static const uint64_t v[] = {0, 1, 2, 3, 0x7F, 0x80, 0x81, 0xFF, 0x100, 0x7FFF, 0x8000, 0xFFFF, 0x12345678, 0x7FFFFFFF,
  0x80000000, 0xFFFFFFFF, 0x100000000ull, 0x7FFFFFFFFFFFFFFFull, 0x8000000000000000ull, 0xFFFFFFFFFFFFFFFFull,
  0xFFFFFFFFFFFFFF9Cull, 0xFFFFFFFFFFFFFF80ull, 0xC8, 0x3E8, 0xFFFFFFFFFFFFFC18ull};
#define N (int)(sizeof v / sizeof v[0])
int main(void) {
  for (int i = 0; i < N; i++) {
    uint8_t x = (uint8_t)v[i];
    int8_t sx = (int8_t)x;
    if (ctz8(x) != (x ? (uint8_t)__builtin_ctzll(x) : 8)) return 801;
    if (popcnt8(x) != (uint8_t)__builtin_popcountll(x)) return 802;
    if ((sx < -100 ? -100 : sx) != (int8_t)smaxk8(sx)) return 805;
    if ((sx < -128 ? sx : -128) != (int8_t)smink8(sx)) return 806;
    for (int j = 0; j < N; j++) {
      uint8_t y = (uint8_t)v[j];
      int8_t sy = (int8_t)y;
      if ((int8_t)smin8(sx, sy) != (sx < sy ? sx : sy)) return 810;
      if ((int8_t)smax8(sx, sy) != (sx > sy ? sx : sy)) return 811;
      if ((int8_t)smax28(sx, sy) != (sx <= sy ? sy : sx)) return 812;
      if (umax8(x, y) != (x < y ? y : x)) return 813;
      if (umax28(x, y) != (x >= y ? x : y)) return 814;
      if (umin8(x, y) != (x > y ? y : x)) return 815;
    }
  }
  for (int i = 0; i < N; i++) {
    uint16_t x = (uint16_t)v[i];
    int16_t sx = (int16_t)x;
    if (ctz16(x) != (x ? (uint16_t)__builtin_ctzll(x) : 16)) return 1601;
    if (popcnt16(x) != (uint16_t)__builtin_popcountll(x)) return 1602;
    if ((sx < -100 ? -100 : sx) != (int16_t)smaxk16(sx)) return 1605;
    if ((sx < -128 ? sx : -128) != (int16_t)smink16(sx)) return 1606;
    if ((x < 200 ? x : 200) != umink16(x)) return 1607;
    if ((x > 255 ? x : 255) != umaxk16(x)) return 1608;
    if ((sx < 1000 ? sx : 1000) != (int16_t)sminb16(sx)) return 1609;
    for (int j = 0; j < N; j++) {
      uint16_t y = (uint16_t)v[j];
      int16_t sy = (int16_t)y;
      if ((int16_t)smin16(sx, sy) != (sx < sy ? sx : sy)) return 1610;
      if ((int16_t)smax16(sx, sy) != (sx > sy ? sx : sy)) return 1611;
      if ((int16_t)smax216(sx, sy) != (sx <= sy ? sy : sx)) return 1612;
      if (umax16(x, y) != (x < y ? y : x)) return 1613;
      if (umax216(x, y) != (x >= y ? x : y)) return 1614;
      if (umin16(x, y) != (x > y ? y : x)) return 1615;
    }
  }
  for (int i = 0; i < N; i++) {
    uint32_t x = (uint32_t)v[i];
    int32_t sx = (int32_t)x;
    if (ctz32(x) != (x ? (uint32_t)__builtin_ctzll(x) : 32)) return 3201;
    if (popcnt32(x) != (uint32_t)__builtin_popcountll(x)) return 3202;
    if ((sx < -100 ? -100 : sx) != (int32_t)smaxk32(sx)) return 3205;
    if ((sx < -128 ? sx : -128) != (int32_t)smink32(sx)) return 3206;
    if ((x < 200 ? x : 200) != umink32(x)) return 3207;
    if ((x > 255 ? x : 255) != umaxk32(x)) return 3208;
    if ((sx < 1000 ? sx : 1000) != (int32_t)sminb32(sx)) return 3209;
    for (int j = 0; j < N; j++) {
      uint32_t y = (uint32_t)v[j];
      int32_t sy = (int32_t)y;
      if ((int32_t)smin32(sx, sy) != (sx < sy ? sx : sy)) return 3210;
      if ((int32_t)smax32(sx, sy) != (sx > sy ? sx : sy)) return 3211;
      if ((int32_t)smax232(sx, sy) != (sx <= sy ? sy : sx)) return 3212;
      if (umax32(x, y) != (x < y ? y : x)) return 3213;
      if (umax232(x, y) != (x >= y ? x : y)) return 3214;
      if (umin32(x, y) != (x > y ? y : x)) return 3215;
    }
  }
  for (int i = 0; i < N; i++) {
    uint64_t x = (uint64_t)v[i];
    int64_t sx = (int64_t)x;
    if (ctz64(x) != (x ? (uint64_t)__builtin_ctzll(x) : 64)) return 6401;
    if (popcnt64(x) != (uint64_t)__builtin_popcountll(x)) return 6402;
    if ((sx < -100 ? -100 : sx) != (int64_t)smaxk64(sx)) return 6405;
    if ((sx < -128 ? sx : -128) != (int64_t)smink64(sx)) return 6406;
    if ((x < 200 ? x : 200) != umink64(x)) return 6407;
    if ((x > 255 ? x : 255) != umaxk64(x)) return 6408;
    if ((sx < 1000 ? sx : 1000) != (int64_t)sminb64(sx)) return 6409;
    for (int j = 0; j < N; j++) {
      uint64_t y = (uint64_t)v[j];
      int64_t sy = (int64_t)y;
      if ((int64_t)smin64(sx, sy) != (sx < sy ? sx : sy)) return 6410;
      if ((int64_t)smax64(sx, sy) != (sx > sy ? sx : sy)) return 6411;
      if ((int64_t)smax264(sx, sy) != (sx <= sy ? sy : sx)) return 6412;
      if (umax64(x, y) != (x < y ? y : x)) return 6413;
      if (umax264(x, y) != (x >= y ? x : y)) return 6414;
      if (umin64(x, y) != (x > y ? y : x)) return 6415;
    }
  }
  for (int i = 0; i < N; i++) {
    int8_t sx = (int8_t)v[i];
    uint8_t m = sx < 0 ? (uint8_t)(0 - (uint8_t)sx) : (uint8_t)sx;
    if (absl8(sx) != m || absg8(sx) != m) return 816;
  }
  for (int i = 0; i < N; i++) {
    int16_t sx = (int16_t)v[i];
    uint16_t m = sx < 0 ? (uint16_t)(0 - (uint16_t)sx) : (uint16_t)sx;
    if (absl16(sx) != m || absg16(sx) != m) return 1616;
  }
  for (int i = 0; i < N; i++) {
    int32_t sx = (int32_t)v[i];
    uint32_t m = sx < 0 ? (uint32_t)(0 - (uint32_t)sx) : (uint32_t)sx;
    if (absl32(sx) != m || absg32(sx) != m) return 3216;
  }
  for (int i = 0; i < N; i++) {
    int64_t sx = (int64_t)v[i];
    uint64_t m = sx < 0 ? (uint64_t)(0 - (uint64_t)sx) : (uint64_t)sx;
    if (absl64(sx) != m || absg64(sx) != m) return 6416;
  }
  int64_t a[2] = {-5, 0x7000000000000000ll}, b[2] = {3, -0x7000000000000000ll};
  int8_t c[4] = {-128, -3, 0, 100}, d[4] = {5, -4, -1, 127};
  unsigned char in[40], out[68];
  memcpy(in, a, 16); memcpy(in + 16, b, 16); memcpy(in + 32, c, 4); memcpy(in + 36, d, 4);
  vminmax(in, out);
  int64_t r[6]; memcpy(r, out, 48);
  if (r[0] != (a[0] < b[0] ? a[0] : b[0]) || r[1] != (a[1] < b[1] ? a[1] : b[1])) return 1;
  if ((uint64_t)r[2] != ((uint64_t)a[0] > (uint64_t)b[0] ? (uint64_t)a[0] : (uint64_t)b[0])) return 2;
  if ((uint64_t)r[3] != ((uint64_t)a[1] > (uint64_t)b[1] ? (uint64_t)a[1] : (uint64_t)b[1])) return 3;
  if ((uint64_t)r[4] != ((uint64_t)a[0] < (uint64_t)a[1] ? (uint64_t)a[0] : (uint64_t)a[1])) return 4;
  if (r[5] != (b[0] > b[1] ? b[0] : b[1])) return 5;
  for (int i = 0; i < 4; i++) {
    int8_t x = c[i], y = d[i];
    if ((int8_t)out[48 + i] != (int8_t)(x < 0 ? -x : x)) return 6;
    if (out[52 + i] != ((uint8_t)x < (uint8_t)y ? (uint8_t)x : (uint8_t)y)) return 7;
    if ((int8_t)out[56 + i] != (x > y ? x : y)) return 8;
    if (out[60 + i] != (x ? __builtin_ctz((uint8_t)x) : 8)) return 9;
    if (out[64 + i] != __builtin_popcount((uint8_t)y)) return 10;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
    if tgt::host_isa() == tgt::axis_index("aarch64", true) && detect::has(cpu::Feature::Cssc) {
        assert_eq(run_native_with(lir, drv, CSSC), 0);
    }
}

// BMI1's `andn`, `blsr`, `blsi` and `blsmsk` (one `x - 1` that a test and a `xor` share), BMI2's shifts
// by a register of 8 to 64 bits, `rorx` and `mulx` (of a register and of a load), and `movbe` loads and
// stores of 16 to 64 bits: x86-64 with the three features on a processor that has them, and every
// target without them. A product whose high half follows it (`mulpair`, a 2-by-1 division step) is one
// `mul`: rax and rdx no homes there, the x86-64 object built with the features on every host.
@test
fn bmi_and_byte_reversed_forms_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @andn8 fn global
sym @blsr8 fn global
sym @blsi8 fn global
sym @blsmsk8 fn global
sym @shl8 fn global
sym @lshr8 fn global
sym @ashr8 fn global
sym @andn16 fn global
sym @blsr16 fn global
sym @blsi16 fn global
sym @blsmsk16 fn global
sym @shl16 fn global
sym @lshr16 fn global
sym @ashr16 fn global
sym @andn32 fn global
sym @blsr32 fn global
sym @blsi32 fn global
sym @blsmsk32 fn global
sym @shl32 fn global
sym @lshr32 fn global
sym @ashr32 fn global
sym @andn64 fn global
sym @blsr64 fn global
sym @blsi64 fn global
sym @blsmsk64 fn global
sym @shl64 fn global
sym @lshr64 fn global
sym @ashr64 fn global
sym @pow32 fn global
sym @rotl32 fn global
sym @ldbe32 fn global
sym @pow64 fn global
sym @rotl64 fn global
sym @ldbe64 fn global
sym @stbe16 fn global
sym @stbe32 fn global
sym @stbe64 fn global
sym @mulpair fn global
sym @mulhi fn global
sym @mulhim fn global
fn @andn8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = not.i8 v0
  v3 = and.i8 v2, v1
  ret v3
fn @blsr8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 -1
  v2 = add.i8 v0, v1
  v3 = and.i8 v0, v2
  ret v3
fn @blsi8
  sig (i8) -> i8
b0(v0: i8):
  v1 = neg.i8 v0
  v2 = and.i8 v1, v0
  ret v2
fn @blsmsk8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 1
  v2 = sub.i8 v0, v1
  v3 = xor.i8 v2, v0
  ret v3
fn @shl8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = shl.i8 v0, v1
  ret v2
fn @lshr8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = lshr.i8 v0, v1
  ret v2
fn @ashr8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = ashr.i8 v0, v1
  ret v2
fn @andn16
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = not.i16 v0
  v3 = and.i16 v2, v1
  ret v3
fn @blsr16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 -1
  v2 = add.i16 v0, v1
  v3 = and.i16 v0, v2
  ret v3
fn @blsi16
  sig (i16) -> i16
b0(v0: i16):
  v1 = neg.i16 v0
  v2 = and.i16 v1, v0
  ret v2
fn @blsmsk16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 1
  v2 = sub.i16 v0, v1
  v3 = xor.i16 v2, v0
  ret v3
fn @shl16
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = shl.i16 v0, v1
  ret v2
fn @lshr16
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = lshr.i16 v0, v1
  ret v2
fn @ashr16
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = ashr.i16 v0, v1
  ret v2
fn @andn32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = not.i32 v0
  v3 = and.i32 v2, v1
  ret v3
fn @blsr32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 -1
  v2 = add.i32 v0, v1
  v3 = and.i32 v0, v2
  ret v3
fn @blsi32
  sig (i32) -> i32
b0(v0: i32):
  v1 = neg.i32 v0
  v2 = and.i32 v1, v0
  ret v2
fn @blsmsk32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = sub.i32 v0, v1
  v3 = xor.i32 v2, v0
  ret v3
fn @shl32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = shl.i32 v0, v1
  ret v2
fn @lshr32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = lshr.i32 v0, v1
  ret v2
fn @ashr32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = ashr.i32 v0, v1
  ret v2
fn @andn64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = not.i64 v0
  v3 = and.i64 v2, v1
  ret v3
fn @blsr64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -1
  v2 = add.i64 v0, v1
  v3 = and.i64 v0, v2
  ret v3
fn @blsi64
  sig (i64) -> i64
b0(v0: i64):
  v1 = neg.i64 v0
  v2 = and.i64 v1, v0
  ret v2
fn @blsmsk64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = sub.i64 v0, v1
  v3 = xor.i64 v2, v0
  ret v3
fn @shl64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = shl.i64 v0, v1
  ret v2
fn @lshr64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = lshr.i64 v0, v1
  ret v2
fn @ashr64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = ashr.i64 v0, v1
  ret v2
fn @pow32
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 -1
  v2 = add.i32 v0, v1
  v3 = and.i32 v0, v2
  v4 = iconst.i32 0
  v5 = icmp.eq v3, v4
  v6 = iconst.i8 1
  v7 = iconst.i8 0
  v8 = select.i8 v5, v6, v7
  ret v8
fn @rotl32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 5
  v2 = shl.i32 v0, v1
  v3 = iconst.i32 27
  v4 = lshr.i32 v0, v3
  v5 = or.i32 v2, v4
  ret v5
fn @ldbe32
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 0
  v2 = bswap.i32 v1
  ret v2
fn @pow64
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 -1
  v2 = add.i64 v0, v1
  v3 = and.i64 v0, v2
  v4 = iconst.i64 0
  v5 = icmp.eq v3, v4
  v6 = iconst.i8 1
  v7 = iconst.i8 0
  v8 = select.i8 v5, v6, v7
  ret v8
fn @rotl64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 13
  v2 = shl.i64 v0, v1
  v3 = iconst.i64 51
  v4 = lshr.i64 v0, v3
  v5 = or.i64 v2, v4
  ret v5
fn @ldbe64
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 0
  v2 = bswap.i64 v1
  ret v2
fn @stbe16
  sig (ptr, i16) -> void
b0(v0: ptr, v1: i16):
  v2 = bswap.i16 v1
  store v2, v0 align 0
  ret
fn @stbe32
  sig (ptr, i32) -> void
b0(v0: ptr, v1: i32):
  v2 = bswap.i32 v1
  store v2, v0 align 0
  ret
fn @stbe64
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = bswap.i64 v1
  store v2, v0 align 0
  ret
fn @mulpair
  sig (i64, i64, i64, i64, ptr) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: ptr):
  v5 = iconst.i64 1
  v6 = mul.i64 v3, v0
  v7 = mulhu.i64 v3, v0
  v8, v9 = addo.u.i64 v6, v1
  v10 = add.i64 v7, v0
  v11 = zext.i64 v9
  v12 = add.i64 v10, v11
  v13 = add.i64 v12, v5
  v14 = mul.i64 v13, v2
  v15 = sub.i64 v1, v14
  v16 = add.i64 v15, v2
  v17 = icmp.ugt v15, v8
  v18 = select.i64 v17, v16, v15
  v19 = select.i64 v17, v12, v13
  v20 = icmp.uge v18, v2
  br v20, b1, b2(v18, v19)
b1: unlikely
  v21 = add.i64 v19, v5
  v22 = sub.i64 v18, v2
  jmp b2(v22, v21)
b2(v23: i64, v24: i64):
  store v23, v4 align 3
  ret v24
fn @mulhi
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = mulhu.i64 v0, v1
  ret v2
fn @mulhim
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0 align 0
  v3 = mulhu.i64 v2, v1
  ret v3
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
uint8_t andn8(uint8_t, uint8_t); uint8_t blsr8(uint8_t); uint8_t blsi8(uint8_t); uint8_t blsmsk8(uint8_t); uint8_t shl8(uint8_t, uint8_t); uint8_t lshr8(uint8_t, uint8_t); uint8_t ashr8(uint8_t, uint8_t);
uint16_t andn16(uint16_t, uint16_t); uint16_t blsr16(uint16_t); uint16_t blsi16(uint16_t); uint16_t blsmsk16(uint16_t); uint16_t shl16(uint16_t, uint16_t); uint16_t lshr16(uint16_t, uint16_t); uint16_t ashr16(uint16_t, uint16_t);
uint32_t andn32(uint32_t, uint32_t); uint32_t blsr32(uint32_t); uint32_t blsi32(uint32_t); uint32_t blsmsk32(uint32_t); uint32_t shl32(uint32_t, uint32_t); uint32_t lshr32(uint32_t, uint32_t); uint32_t ashr32(uint32_t, uint32_t);
uint64_t andn64(uint64_t, uint64_t); uint64_t blsr64(uint64_t); uint64_t blsi64(uint64_t); uint64_t blsmsk64(uint64_t); uint64_t shl64(uint64_t, uint64_t); uint64_t lshr64(uint64_t, uint64_t); uint64_t ashr64(uint64_t, uint64_t);
uint8_t pow32(uint32_t); uint32_t rotl32(uint32_t); uint32_t ldbe32(const void *);
uint8_t pow64(uint64_t); uint64_t rotl64(uint64_t); uint64_t ldbe64(const void *);
void stbe16(void *, uint16_t);
void stbe32(void *, uint32_t);
void stbe64(void *, uint64_t);
uint64_t mulhi(uint64_t, uint64_t); uint64_t mulhim(const uint64_t *, uint64_t);
uint64_t mulpair(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static const uint64_t v[] = {0, 1, 2, 3, 0x40, 0x7F, 0x80, 0xFF, 0x100, 0x8000, 0xFFFF, 0x12345678, 0x80000000, 0xFFFFFFFF,
  0x100000000ull, 0x8000000000000000ull, 0xFFFFFFFFFFFFFFFFull, 0x123456789ABCDEF0ull, 0xF0F0F0F0F0F0F0F0ull};
#define N (int)(sizeof v / sizeof v[0])
int main(void) {
  for (int i = 0; i < N; i++) {
    uint8_t x = (uint8_t)v[i], y = (uint8_t)v[(i + 5) % N];
    if (andn8(x, y) != (uint8_t)(~x & y)) return 801;
    if (blsr8(x) != (uint8_t)(x & (x - 1))) return 802;
    if (blsi8(x) != (uint8_t)(x & (0 - x))) return 803;
    if (blsmsk8(x) != (uint8_t)(x ^ (x - 1))) return 804;
    for (unsigned n = 0; n < 8; n += 3) {
      if (shl8(x, (uint8_t)n) != (uint8_t)(x << n)) return 805;
      if (lshr8(x, (uint8_t)n) != (uint8_t)(x >> n)) return 806;
      if (ashr8(x, (uint8_t)n) != (uint8_t)((int8_t)x >> n)) return 807;
    }
  }
  for (int i = 0; i < N; i++) {
    uint16_t x = (uint16_t)v[i], y = (uint16_t)v[(i + 5) % N];
    if (andn16(x, y) != (uint16_t)(~x & y)) return 1601;
    if (blsr16(x) != (uint16_t)(x & (x - 1))) return 1602;
    if (blsi16(x) != (uint16_t)(x & (0 - x))) return 1603;
    if (blsmsk16(x) != (uint16_t)(x ^ (x - 1))) return 1604;
    for (unsigned n = 0; n < 16; n += 3) {
      if (shl16(x, (uint16_t)n) != (uint16_t)(x << n)) return 1605;
      if (lshr16(x, (uint16_t)n) != (uint16_t)(x >> n)) return 1606;
      if (ashr16(x, (uint16_t)n) != (uint16_t)((int16_t)x >> n)) return 1607;
    }
  }
  for (int i = 0; i < N; i++) {
    uint32_t x = (uint32_t)v[i], y = (uint32_t)v[(i + 5) % N];
    if (andn32(x, y) != (uint32_t)(~x & y)) return 3201;
    if (blsr32(x) != (uint32_t)(x & (x - 1))) return 3202;
    if (blsi32(x) != (uint32_t)(x & (0 - x))) return 3203;
    if (blsmsk32(x) != (uint32_t)(x ^ (x - 1))) return 3204;
    for (unsigned n = 0; n < 32; n += 3) {
      if (shl32(x, (uint32_t)n) != (uint32_t)(x << n)) return 3205;
      if (lshr32(x, (uint32_t)n) != (uint32_t)(x >> n)) return 3206;
      if (ashr32(x, (uint32_t)n) != (uint32_t)((int32_t)x >> n)) return 3207;
    }
  }
  for (int i = 0; i < N; i++) {
    uint64_t x = (uint64_t)v[i], y = (uint64_t)v[(i + 5) % N];
    if (andn64(x, y) != (uint64_t)(~x & y)) return 6401;
    if (blsr64(x) != (uint64_t)(x & (x - 1))) return 6402;
    if (blsi64(x) != (uint64_t)(x & (0 - x))) return 6403;
    if (blsmsk64(x) != (uint64_t)(x ^ (x - 1))) return 6404;
    for (unsigned n = 0; n < 64; n += 3) {
      if (shl64(x, (uint64_t)n) != (uint64_t)(x << n)) return 6405;
      if (lshr64(x, (uint64_t)n) != (uint64_t)(x >> n)) return 6406;
      if (ashr64(x, (uint64_t)n) != (uint64_t)((int64_t)x >> n)) return 6407;
    }
  }
  for (int i = 0; i < N; i++) {
    uint32_t x = (uint32_t)v[i];
    if (pow32(x) != ((x & (x - 1)) == 0)) return 3208;
    if (rotl32(x) != (uint32_t)(x << 5 | x >> 27)) return 3209;
    unsigned char b[8]; memcpy(b, &v[i], 8);
    uint32_t be = 0; for (int k = 0; k < 4; k++) be = (uint32_t)(be << 8 | b[k]);
    if (ldbe32(b) != be) return 3210;
  }
  for (int i = 0; i < N; i++) {
    uint64_t x = (uint64_t)v[i];
    if (pow64(x) != ((x & (x - 1)) == 0)) return 6408;
    if (rotl64(x) != (uint64_t)(x << 13 | x >> 51)) return 6409;
    unsigned char b[8]; memcpy(b, &v[i], 8);
    uint64_t be = 0; for (int k = 0; k < 8; k++) be = (uint64_t)(be << 8 | b[k]);
    if (ldbe64(b) != be) return 6410;
  }
  for (int i = 0; i < N; i++) {
    unsigned char o[8] = {0}; uint16_t x = (uint16_t)v[i];
    stbe16(o, x);
    for (int k = 0; k < 2; k++) if (o[k] != (unsigned char)(x >> (16 - 8 - 8 * k))) return 1611;
  }
  for (int i = 0; i < N; i++) {
    unsigned char o[8] = {0}; uint32_t x = (uint32_t)v[i];
    stbe32(o, x);
    for (int k = 0; k < 4; k++) if (o[k] != (unsigned char)(x >> (32 - 8 - 8 * k))) return 3211;
  }
  for (int i = 0; i < N; i++) {
    unsigned char o[8] = {0}; uint64_t x = (uint64_t)v[i];
    stbe64(o, x);
    for (int k = 0; k < 8; k++) if (o[k] != (unsigned char)(x >> (64 - 8 - 8 * k))) return 6411;
  }
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
    uint64_t h = (uint64_t)(((unsigned __int128)v[i] * v[j]) >> 64);
    if (mulhi(v[i], v[j]) != h || mulhim(&v[i], v[j]) != h) return 12;
    uint64_t a = v[i], u0 = v[j], d = v[(i + j) % N] | 1, u1 = v[(i + 3) % N], r = 0, q;
    unsigned __int128 p = (unsigned __int128)u1 * a, s = p + u0;
    uint64_t q0 = (uint64_t)s, q1 = (uint64_t)(s >> 64) + a + 1, rr = u0 - q1 * d;
    if (rr > q0) { q1--; rr += d; }
    if (rr >= d) { q1++; rr -= d; }
    if (mulpair(a, u0, d, u1, &r) != q1 || r != rr) return 13;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
    assert_eq(run_bmi(lir, drv), 0);
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), BMI, &mut o),
        "the x86-64 object",
    );
}

// A loop that clears the lowest set bit (`w & (w - 1)`, BLSR) keeps the value in the register the loop
// carries it in and branches on BLSR's zero flag: one BLSR whose source is its destination, and the one
// `test` of the entry's check, no other. The counts it computes are the bits set.
@test
fn a_cleared_lowest_bit_stays_in_its_register() {
    let lir = M"(lir ptr 8
sym @ones fn global
fn @ones
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b2(v1), b1(v0, v1)
b1(v3: i64, v4: i64):
  v5 = iconst.i64 1
  v6 = add.i64 v4, v5
  v7 = sub.i64 v3, v5
  v8 = and.i64 v3, v7
  v9 = iconst.i64 0
  v10 = icmp.ne v8, v9
  br v10, b1(v8, v6), b2(v6)
b2(v11: i64):
  ret v11
)";
    let mut o = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), BMI, &mut o), "the object");
    let (at, size) = elf_text(&o);
    let mut blsr: u32 = 0;
    let mut same: u32 = 0;
    let mut tests: u32 = 0;
    for k in at..at + size {
        // BLSR r64: VEX C4, map 0F38, W1 with the destination in vvvv, F3 /1.
        if k + 4 < at + size && o[k] == 0xC4 && (o[k + 1] & 0x1F) == 2 && (o[k + 2] & 0x83) == 0x80 && o[k + 3] == 0xF3 && (o[k + 4] & 0xF8) == 0xC8 {
            blsr += 1;
            let dst = 15 - (o[k + 2] >> 3 & 15);
            let src = o[k + 4] & 7 | (o[k + 1] >> 5 & 1 ^ 1) << 3;
            same += (dst == src) as u32;
        }
        // TEST r64, r64 of one register: REX.W (and .R, .B alike), 85, mod 11 with reg = rm.
        if k + 2 < at + size && (o[k] & 0xFA) == 0x48 && (o[k] >> 2 & 1) == (o[k] & 1) && o[k + 1] == 0x85 && o[k + 2] >> 6 == 3 && (o[k + 2] >> 3 & 7) == (o[k + 2] & 7) {
            tests += 1;
        }
    }
    assert_eq(blsr, 1);
    assert_eq(same, 1);
    assert_eq(tests, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t ones(int64_t);
int main(void) {
  int64_t xs[5] = {0, 1, 0x50, -1, 0x123456789ABCDEF0};
  int64_t want[5] = {0, 1, 2, 64, 32};
  for (int i = 0; i < 5; i++) {
    if (ones(xs[i]) != want[i]) return 1 + i;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_bmi(lir, drv), 0);
}

// Dot products (`vdot`) of signed and unsigned bytes into 4-byte lanes, of signed 2-byte lanes into 4-byte
// ones and of unsigned 2-byte lanes into 8-byte ones, their products summed in runs over the accumulator:
// arm64's SDOT and UDOT with FEAT_DotProd, x86-64's PMADDWD, wasm's `i32x4.dot_i16x8_s`, each lane's
// products elsewhere. The extremes' products (-128 * -128, -32768 * -32768) included.
@test
fn dot_products_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @d8s fn global
sym @d8u fn global
sym @d16s fn global
sym @d16u fn global
fn @d8s
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4i32 v0 align 0
  v4 = load.v16i8 v1 align 0
  v5 = load.v16i8 v2 align 0
  v6 = vdot.s.v4i32 v3, v4, v5
  store v6, v0 align 0
  ret
fn @d8u
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4i32 v0 align 0
  v4 = load.v16i8 v1 align 0
  v5 = load.v16i8 v2 align 0
  v6 = vdot.v4i32 v3, v4, v5
  store v6, v0 align 0
  ret
fn @d16s
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4i32 v0 align 0
  v4 = load.v8i16 v1 align 0
  v5 = load.v8i16 v2 align 0
  v6 = vdot.s.v4i32 v3, v4, v5
  store v6, v0 align 0
  ret
fn @d16u
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v2i64 v0 align 0
  v4 = load.v8i16 v1 align 0
  v5 = load.v8i16 v2 align 0
  v6 = vdot.v2i64 v3, v4, v5
  store v6, v0 align 0
  ret
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
void d8s(int32_t *, const int8_t *, const int8_t *);
void d8u(uint32_t *, const uint8_t *, const uint8_t *);
void d16s(int32_t *, const int16_t *, const int16_t *);
void d16u(uint64_t *, const uint16_t *, const uint16_t *);
static uint32_t x = 12345;
static uint32_t next(void) { x = x * 1103515245u + 12345u; return x >> 8; }
int main(void) {
  for (int r = 0; r < 200; r++) {
    uint8_t a[16], b[16];
    uint16_t c[8], d[8];
    for (int i = 0; i < 16; i++) { a[i] = (uint8_t)next(); b[i] = (uint8_t)next(); }
    for (int i = 0; i < 8; i++) { c[i] = (uint16_t)next(); d[i] = (uint16_t)next(); }
    if (r == 0) { memset(a, 0x80, 16); memset(b, 0x80, 16); for (int i = 0; i < 8; i++) c[i] = d[i] = 0x8000; }
    int32_t s[4], s0[4]; uint32_t u[4], u0[4]; int32_t w[4], w0[4]; uint64_t q[2], q0[2];
    for (int k = 0; k < 4; k++) { s[k] = s0[k] = (int32_t)next(); u[k] = u0[k] = next(); w[k] = w0[k] = (int32_t)next(); }
    for (int k = 0; k < 2; k++) { q[k] = q0[k] = (uint64_t)next() << 20; }
    d8s(s, (const int8_t *)a, (const int8_t *)b);
    d8u(u, a, b);
    d16s(w, (const int16_t *)c, (const int16_t *)d);
    d16u(q, c, d);
    for (int k = 0; k < 4; k++) {
      uint32_t es = (uint32_t)s0[k], eu = u0[k], ew = (uint32_t)w0[k];
      for (int j = 0; j < 4; j++) {
        es += (uint32_t)((int32_t)(int8_t)a[4 * k + j] * (int32_t)(int8_t)b[4 * k + j]);
        eu += (uint32_t)a[4 * k + j] * b[4 * k + j];
      }
      for (int j = 0; j < 2; j++) ew += (uint32_t)((int32_t)(int16_t)c[2 * k + j] * (int32_t)(int16_t)d[2 * k + j]);
      if ((uint32_t)s[k] != es) return 1;
      if (u[k] != eu) return 2;
      if ((uint32_t)w[k] != ew) return 3;
    }
    for (int k = 0; k < 2; k++) {
      uint64_t e = q0[k];
      for (int j = 0; j < 4; j++) e += (uint64_t)c[4 * k + j] * d[4 * k + j];
      if (q[k] != e) return 4;
    }
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
    if tgt::host_isa() == tgt::axis_index("aarch64", true) && detect::has(cpu::Feature::Dotprod) {
        assert_eq(run_native_with(lir, drv, DOT), 0);
    }
}

// wasm's relaxed SIMD where its result is the exact form's: a select of a lane mask is
// `relaxed_laneselect` of the mask's lanes, a byte lookup of indices below 16 (`and` 15) is
// `relaxed_swizzle`. They give the C results, without relaxed SIMD too.
@test
fn relaxed_simd_takes_the_determined_forms() {
    let lir = M"(lir ptr 8
sym @pick fn global
sym @look fn global
fn @pick
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v8i16 v1 align 0
  v4 = load.v8i16 v2 align 0
  v5 = vcmp.slt.v8i16 v3, v4
  v6 = vsel.v8i16 v5, v4, v3
  store v6, v0 align 0
  v7 = load.v4i32 v1 align 0
  v8 = load.v4i32 v2 align 0
  v9 = vcmp.ult.v4i32 v7, v8
  v10 = vsel.v4i32 v9, v7, v8
  store v10, v0+16 align 0
  ret
fn @look
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i8 v1 align 0
  v4 = load.v16i8 v2 align 0
  v5 = iconst.i8 15
  v6 = splat.v16i8 v5
  v7 = and.v16i8 v4, v6
  v8 = vop.swizzle_or_zero.v16i8 (v3, v7)
  store v8, v0 align 0
  ret
)";
    let mut wo = Vector::<u8>::new();
    let t = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&t, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), RELAXED, &mut wo),
        "the module",
    );
    // 0xFD then the LEB128 opcodes 0x10A, 0x10B (lane selects of 2- and 4-byte lanes), 0x100 (swizzle).
    let sel16: [u8; 3] = [0xFD, 0x8A, 0x02];
    let sel32: [u8; 3] = [0xFD, 0x8B, 0x02];
    let swz: [u8; 3] = [0xFD, 0x80, 0x02];
    assert(holds(&wo, sel16[0..3]) && holds(&wo, sel32[0..3]) && holds(&wo, swz[0..3]), "the relaxed forms");
    let mut wp = Vector::<u8>::new();
    assert(object_of(&t, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut wp), "the module");
    assert(!holds(&wp, sel16[0..3]) && !holds(&wp, swz[0..3]), "no relaxed form without relaxed SIMD");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
void pick(void *, const void *, const void *);
void look(uint8_t *, const uint8_t *, const uint8_t *);
int main(void) {
  for (int r = 0; r < 64; r++) {
    int16_t a[8], b[8]; uint32_t c[4], d[4];
    union { int16_t h[8]; uint32_t w[4]; } x, y;
    uint8_t out[32];
    for (int i = 0; i < 8; i++) { x.h[i] = (int16_t)(r * 131 + i * 7919); y.h[i] = (int16_t)(r * 17 - i * 3001); }
    for (int i = 0; i < 8; i++) { a[i] = x.h[i]; b[i] = y.h[i]; }
    pick(out, x.h, y.h);
    const int16_t *m = (const int16_t *)out;
    for (int i = 0; i < 8; i++) if (m[i] != (a[i] < b[i] ? b[i] : a[i])) return 1;
    for (int i = 0; i < 4; i++) { c[i] = x.w[i]; d[i] = y.w[i]; }
    const uint32_t *u = (const uint32_t *)(out + 16);
    for (int i = 0; i < 4; i++) if (u[i] != (c[i] < d[i] ? c[i] : d[i])) return 2;
    uint8_t t[16], ix[16], o[16];
    for (int i = 0; i < 16; i++) { t[i] = (uint8_t)(i * 29 + r); ix[i] = (uint8_t)(i * 37 + r * 5); }
    look(o, t, ix);
    for (int i = 0; i < 16; i++) if (o[i] != t[ix[i] & 15]) return 3;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
    assert_eq(run_wasm_relaxed(lir, drv), 0);
}

// Atomic read-modify-writes whose old value nothing reads (x86-64 `lock or`, `lock and`, `lock add`,
// `lock sub`, `lock xor` on the memory, with an immediate or a register) of 16, 32 and 64 bits.
@test
fn atomic_updates_without_their_old_values_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @rmw fn global\nfn @rmw\n  sig (ptr, ptr, ptr, i64) -> void\nb0(v0: ptr, v1: ptr, v2: ptr, v3: i64):\n  v4 = iconst.i32 4\n  v5 = armw.or.i32 v4, v0 relaxed\n  v6 = iconst.i32 -2\n  v7 = armw.and.i32 v6, v0 seq_cst\n  v8 = armw.add.i64 v3, v1 acq_rel\n  v9 = iconst.i16 5\n  v10 = armw.sub.i16 v9, v2 relaxed\n  v11 = iconst.i64 255\n  v12 = armw.xor.i64 v11, v1 release\n  ret\n";
    let drv = "#include <stdint.h>\nvoid rmw(uint32_t *, uint64_t *, uint16_t *, uint64_t);\nint main(void) {\n  uint32_t a = 0x13;\n  uint64_t b = 0x100000000ull;\n  uint16_t c = 3;\n  rmw(&a, &b, &c, 0x7777);\n  if (a != ((0x13u | 4u) & 0xFFFFFFFEu)) return 1;\n  if (b != ((0x100000000ull + 0x7777) ^ 255)) return 2;\n  if (c != (uint16_t)(3 - 5)) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A float absolute value by a select (`x < 0 ? -x : x`, x86-64 `maxsd` of `-x` and `x`) keeps -0 and NaN as
// the select does; a trailing-zero count of 32 or 64 bits counts the width for 0 (x86-64 `tzcnt` into the
// width preset).
@test
fn float_absolute_selects_and_trailing_zero_counts_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @abs64 fn global\nsym @abs32 fn global\nsym @ctz32 fn global\nsym @ctz64 fn global\nfn @abs64\n  sig (f64) -> f64\nb0(v0: f64):\n  v1 = fconst.f64 0x0\n  v2 = fcmp.olt v0, v1\n  v3 = fneg.f64 v0\n  v4 = select.f64 v2, v3, v0\n  ret v4\nfn @abs32\n  sig (f32) -> f32\nb0(v0: f32):\n  v1 = fconst.f32 0x80000000\n  v2 = fcmp.olt v0, v1\n  v3 = fneg.f32 v0\n  v4 = select.f32 v2, v3, v0\n  ret v4\nfn @ctz32\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = ctz.i32 v0\n  ret v1\nfn @ctz64\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = ctz.i64 v0\n  ret v1\n";
    let drv = "#include <math.h>\n#include <string.h>\n#include <stdint.h>\ndouble abs64(double);\nfloat abs32(float);\nuint32_t ctz32(uint32_t);\nuint64_t ctz64(uint64_t);\nstatic int bits64(double x, double y) { uint64_t a, b; memcpy(&a, &x, 8); memcpy(&b, &y, 8); return a == b; }\nstatic int bits32(float x, float y) { uint32_t a, b; memcpy(&a, &x, 4); memcpy(&b, &y, 4); return a == b; }\nint main(void) {\n  double v[9] = {0.0, -0.0, 1.5, -1.5, INFINITY, -INFINITY, NAN, -NAN, -1e-310};\n  for (int i = 0; i < 9; i++) {\n    double x = v[i];\n    float f = (float)x;\n    if (!bits64(abs64(x), x < 0.0 ? -x : x)) return 1;\n    if (!bits32(abs32(f), f < -0.0f ? -f : f)) return 2;\n  }\n  if (ctz32(0) != 32 || ctz64(0) != 64) return 3;\n  for (int k = 0; k < 64; k++) {\n    uint64_t x = (0x8000000000000000ull >> k) | (0x8000000000000000ull >> (k / 2));\n    if (ctz64(x) != (uint64_t)__builtin_ctzll(x)) return 4;\n    if ((uint32_t)x != 0 && ctz32((uint32_t)x) != (uint32_t)__builtin_ctz((uint32_t)x)) return 5;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A 64-bit product of two 32-bit extensions, or of one and a constant within its range, is one widening
// multiply (arm64 `umull`, `smull`; not with a constant past the range, `umulb`); a sum,
// difference or bitwise operation of a value shifted by a constant takes it as a shifted operand, but
// not next to a product a multiply-add computes (`madsh`).
@test
fn widening_products_and_shifted_operands_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @umulw fn global\nsym @smulw fn global\nsym @addsh fn global\nsym @subsh fn global\nsym @orsh fn global\nsym @xorsh fn global\nsym @madsh fn global\nsym @umulk fn global\nsym @smulk fn global\nsym @umulb fn global\nfn @umulk\n  sig (i32) -> i64\nb0(v0: i32):\n  v1 = zext.i64 v0\n  v2 = iconst.i64 3435973837\n  v3 = mul.i64 v1, v2\n  ret v3\nfn @smulk\n  sig (i32) -> i64\nb0(v0: i32):\n  v1 = sext.i64 v0\n  v2 = iconst.i64 -7\n  v3 = mul.i64 v1, v2\n  ret v3\nfn @umulb\n  sig (i32) -> i64\nb0(v0: i32):\n  v1 = zext.i64 v0\n  v2 = iconst.i64 4294967297\n  v3 = mul.i64 v1, v2\n  ret v3\nfn @umulw\n  sig (i32, i32) -> i64\nb0(v0: i32, v1: i32):\n  v2 = zext.i64 v0\n  v3 = zext.i64 v1\n  v4 = mul.i64 v2, v3\n  ret v4\nfn @smulw\n  sig (i32, i32) -> i64\nb0(v0: i32, v1: i32):\n  v2 = sext.i64 v0\n  v3 = sext.i64 v1\n  v4 = mul.i64 v2, v3\n  ret v4\nfn @addsh\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 3\n  v3 = lshr.i64 v1, v2\n  v4 = add.i64 v3, v0\n  ret v4\nfn @subsh\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 5\n  v3 = shl.i64 v1, v2\n  v4 = sub.i64 v0, v3\n  ret v4\nfn @orsh\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 3\n  v3 = ashr.i32 v1, v2\n  v4 = or.i32 v0, v3\n  ret v4\nfn @xorsh\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 31\n  v3 = shl.i32 v1, v2\n  v4 = xor.i32 v3, v0\n  ret v4\nfn @madsh\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 3\n  v4 = shl.i64 v0, v3\n  v5 = mul.i64 v1, v2\n  v6 = add.i64 v4, v5\n  ret v6\n";
    let drv = "#include <stdint.h>\nuint64_t umulw(uint32_t, uint32_t);\nint64_t smulw(int32_t, int32_t);\nuint64_t addsh(uint64_t, uint64_t);\nuint64_t subsh(uint64_t, uint64_t);\nint32_t orsh(int32_t, int32_t);\nuint32_t xorsh(uint32_t, uint32_t);\nuint64_t madsh(uint64_t, uint64_t, uint64_t);\nuint64_t umulk(uint32_t);\nint64_t smulk(int32_t);\nuint64_t umulb(uint32_t);\nint main(void) {\n  uint64_t s = 0x9E3779B97F4A7C15ull;\n  for (int i = 0; i < 1000; i++) {\n    s ^= s << 13; s ^= s >> 7; s ^= s << 17;\n    uint32_t a = (uint32_t)s, b = (uint32_t)(s >> 32);\n    if (umulw(a, b) != (uint64_t)a * b) return 1;\n    if (smulw((int32_t)a, (int32_t)b) != (int64_t)(int32_t)a * (int32_t)b) return 2;\n    if (addsh(s, s * 7) != s + ((s * 7) >> 3)) return 3;\n    if (subsh(s, s * 7) != s - ((s * 7) << 5)) return 4;\n    if (orsh((int32_t)a, (int32_t)b) != ((int32_t)a | ((int32_t)b >> 3))) return 5;\n    if (xorsh(a, b) != (a ^ (b << 31))) return 6;\n    if (madsh(s, a, b) != (s << 3) + (uint64_t)a * b) return 7;\n    if (umulk(a) != (uint64_t)a * 3435973837u) return 8;\n    if (smulk((int32_t)a) != (int64_t)(int32_t)a * -7) return 9;\n    if (umulb(a) != (uint64_t)a * 4294967297ull) return 10;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A select of a value and that value plus 1, negated or inverted, or of a value and 1 or all ones, is one
// conditional instruction (arm64 `cinc`, `cneg`, `csinv`, `csinc` with the zero register), in 8, 32 and
// 64 bits.
@test
fn conditional_increments_negations_and_inversions_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @iabs fn global\nsym @cinc fn global\nsym @cmp3 fn global\nsym @one fn global\nsym @ones fn global\nsym @inv fn global\nsym @dec fn global\nfn @iabs\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 0\n  v2 = icmp.slt v0, v1\n  v3 = sub.i64 v1, v0\n  v4 = select.i64 v2, v3, v0\n  ret v4\nfn @cinc\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = icmp.ugt v0, v1\n  v4 = iconst.i32 1\n  v5 = add.i32 v2, v4\n  v6 = select.i32 v3, v2, v5\n  ret v6\nfn @cmp3\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = icmp.slt v0, v1\n  v3 = icmp.sgt v0, v1\n  v4 = zext.i32 v3\n  v5 = iconst.i32 -1\n  v6 = select.i32 v2, v5, v4\n  ret v6\nfn @one\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 7\n  v3 = icmp.eq v0, v2\n  v4 = iconst.i32 1\n  v5 = select.i32 v3, v1, v4\n  ret v5\nfn @ones\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 0\n  v3 = icmp.sge v0, v2\n  v4 = iconst.i64 -1\n  v5 = select.i64 v3, v4, v1\n  ret v5\nfn @inv\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 100\n  v3 = icmp.ult v0, v2\n  v4 = iconst.i32 -1\n  v5 = xor.i32 v1, v4\n  v6 = select.i32 v3, v5, v1\n  ret v6\nfn @dec\n  sig (i8, i8) -> i8\nb0(v0: i8, v1: i8):\n  v2 = icmp.ugt v0, v1\n  v3 = iconst.i8 -1\n  v4 = sub.i8 v1, v3\n  v5 = select.i8 v2, v4, v1\n  ret v5\n";
    let drv = "#include <stdint.h>\nint64_t iabs(int64_t);\nint32_t cinc(int32_t, int32_t, int32_t);\nint32_t cmp3(int32_t, int32_t);\nint32_t one(int32_t, int32_t);\nint64_t ones(int64_t, int64_t);\nint32_t inv(int32_t, int32_t);\nuint8_t dec(uint8_t, uint8_t);\nint main(void) {\n  int64_t xs[6] = {0, 1, -1, INT64_C(1) << 40, -(INT64_C(1) << 40), INT64_MIN + 1};\n  for (int i = 0; i < 6; i++) {\n    if (iabs(xs[i]) != (xs[i] < 0 ? -xs[i] : xs[i])) return 1;\n    if (ones(xs[i], 5) != (xs[i] >= 0 ? -1 : 5)) return 5;\n  }\n  for (int32_t a = -3; a < 4; a++)\n    for (int32_t b = -3; b < 4; b++) {\n      if (cinc(a, b, 10) != ((uint32_t)a > (uint32_t)b ? 10 : 11)) return 2;\n      if (cmp3(a, b) != (a < b ? -1 : a > b)) return 3;\n      if (one(a + 5, b) != (a + 5 == 7 ? b : 1)) return 4;\n      if (inv(a * 60, b) != ((uint32_t)(a * 60) < 100 ? ~b : b)) return 6;\n    }\n  for (int a = 0; a < 256; a += 5)\n    for (int b = 0; b < 256; b += 7)\n      if (dec((uint8_t)a, (uint8_t)b) != (uint8_t)(a > b ? b + 1 : b)) return 7;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Selects between a value and its negation on the value's sign (x86-64: the negation's sign flag picks, no
// comparison) in 32 and 64 bits, the comparison either way round, `abs` and its negation; and comparisons
// that only 8-bit operations read (x86-64: `setcc` alone, no extension), widened after their `and`, stored,
// branched and selected on.
@test
fn absolute_values_and_byte_comparisons_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @abs32 fn global
sym @nabs64 fn global
sym @absm fn global
sym @nabs32 fn global
sym @all3 fn global
sym @any2 fn global
sym @flags fn global
fn @abs32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.slt v0, v1
  v3 = sub.i32 v1, v0
  v4 = select.i32 v2, v3, v0
  ret v4
fn @nabs64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.sge v0, v1
  v3 = neg.i64 v0
  v4 = select.i64 v2, v3, v0
  ret v4
fn @absm
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.sgt v1, v0
  v3 = sub.i64 v1, v0
  v4 = select.i64 v2, v3, v0
  ret v4
fn @nabs32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.sle v0, v1
  v3 = neg.i32 v0
  v4 = select.i32 v2, v0, v3
  ret v4
fn @all3
  sig (i32, i32, i32) -> i64
b0(v0: i32, v1: i32, v2: i32):
  v3 = iconst.i32 1048579
  v4 = icmp.eq v0, v3
  v5 = iconst.i32 1048585
  v6 = icmp.ult v1, v5
  v7 = and.i8 v4, v6
  v8 = iconst.i32 0
  v9 = icmp.ne v2, v8
  v10 = and.i8 v7, v9
  v11 = zext.i64 v10
  ret v11
fn @any2
  sig (i32, i32) -> i64
b0(v0: i32, v1: i32):
  v2 = iconst.i32 1048579
  v3 = icmp.eq v0, v2
  v4 = icmp.ugt v1, v2
  v5 = or.i8 v3, v4
  v6 = zext.i64 v5
  ret v6
fn @flags
  sig (ptr, i32, i32) -> i32
b0(v0: ptr, v1: i32, v2: i32):
  v3 = icmp.slt v1, v2
  store v3, v0 align 0
  v4 = icmp.eq v1, v2
  v5 = or.i8 v3, v4
  v6 = iconst.i64 1
  v7 = ptradd v0, v6 * 1
  store v5, v7 align 0
  br v4, b1, b2
b1:
  v8 = iconst.i32 7
  ret v8
b2:
  v9 = iconst.i32 10
  v10 = iconst.i32 20
  v11 = select.i32 v3, v9, v10
  ret v11
)";
    let drv = "#include <stdint.h>\nint32_t abs32(int32_t);\nint64_t nabs64(int64_t);\nint64_t absm(int64_t);\nint32_t nabs32(int32_t);\nint64_t all3(uint32_t, uint32_t, uint32_t);\nint64_t any2(uint32_t, uint32_t);\nint32_t flags(uint8_t *, int32_t, int32_t);\nint main(void) {\n  int64_t xs[7] = {0, 1, -1, INT64_C(1) << 40, -(INT64_C(1) << 40), INT64_MIN, INT64_MAX};\n  for (int i = 0; i < 7; i++) {\n    int64_t x = xs[i];\n    int32_t y = (int32_t)(x >> 8) | (int32_t)x;\n    if (i == 5) y = INT32_MIN;\n    uint64_t ux = (uint64_t)x, uy = (uint32_t)y;\n    if (abs32(y) != (int32_t)(y < 0 ? 0u - (uint32_t)uy : (uint32_t)uy)) return 1;\n    if (nabs64(x) != (int64_t)(x >= 0 ? 0 - ux : ux)) return 2;\n    if (absm(x) != (int64_t)(x < 0 ? 0 - ux : ux)) return 3;\n    if (nabs32(y) != (y <= 0 ? y : (int32_t)(0u - (uint32_t)uy))) return 4;\n  }\n  for (uint32_t a = 0; a < 6; a++)\n    for (uint32_t b = 6; b < 12; b++)\n      for (uint32_t c = 0; c < 2; c++)\n        if (all3(a | 0x100000u, b | 0x100000u, c << 20) != (int64_t)(a == 3 && b < 9 && c != 0)) return 5;\n  for (uint32_t a = 0; a < 6; a++)\n    for (uint32_t b = 0; b < 6; b++)\n      if (any2(a | 0x100000u, b | 0x100000u) != (int64_t)(a == 3 || b > 3)) return 7;\n  for (int32_t a = -2; a < 3; a++)\n    for (int32_t b = -2; b < 3; b++) {\n      uint8_t m[2] = {9, 9};\n      int32_t r = flags(m, a * 0x10001, b * 0x10001);\n      if (m[0] != (a < b) || m[1] != (a <= b) || r != (a == b ? 7 : a < b ? 10 : 20)) return 6;\n    }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// An `and`, `or` or `xor` of an inverted value (`not`, or `xor` with all ones; arm64 `bic`, `orn`, `eon`) in
// 64, 32 and 8 bits, a right shift of a left shift by at most as much (arm64 `sbfx`, `ubfx`), and a field
// inserted into the other bits of a value (arm64 `bfi`; not with a mask that keeps bits of the field),
// also as a value's truncation extended under an extended field shifted above it (not with bits between
// them), with their results.
@test
fn inverted_operands_and_shifted_fields_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @bic64 fn global\nsym @orn32 fn global\nsym @eon64 fn global\nsym @bicx32 fn global\nsym @bic8 fn global\nsym @sbf32 fn global\nsym @ubf64 fn global\nsym @sbf64 fn global\nsym @ubf32 fn global\nsym @bfi32 fn global\nsym @bfi64 fn global\nsym @nobfi fn global\nsym @bfiz fn global\nsym @bfiz16 fn global\nsym @nobfiz fn global\nfn @bic64\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = not.i64 v0\n  v3 = and.i64 v2, v1\n  ret v3\nfn @orn32\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = not.i32 v1\n  v3 = or.i32 v0, v2\n  ret v3\nfn @eon64\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 -1\n  v3 = xor.i64 v1, v2\n  v4 = xor.i64 v0, v3\n  ret v4\nfn @bicx32\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 -1\n  v3 = xor.i32 v0, v2\n  v4 = and.i32 v1, v3\n  ret v4\nfn @bic8\n  sig (i8, i8) -> i8\nb0(v0: i8, v1: i8):\n  v2 = not.i8 v0\n  v3 = and.i8 v2, v1\n  ret v3\nfn @sbf32\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 20\n  v2 = shl.i32 v0, v1\n  v3 = iconst.i32 24\n  v4 = ashr.i32 v2, v3\n  ret v4\nfn @ubf64\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 3\n  v2 = shl.i64 v0, v1\n  v3 = iconst.i64 60\n  v4 = lshr.i64 v2, v3\n  ret v4\nfn @sbf64\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 8\n  v2 = shl.i64 v0, v1\n  v3 = iconst.i64 8\n  v4 = ashr.i64 v2, v3\n  ret v4\nfn @ubf32\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 0\n  v2 = shl.i32 v0, v1\n  v3 = iconst.i32 31\n  v4 = lshr.i32 v2, v3\n  ret v4\nfn @bfi32\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 4294902015\n  v3 = and.i32 v0, v2\n  v4 = iconst.i32 255\n  v5 = and.i32 v1, v4\n  v6 = iconst.i32 8\n  v7 = shl.i32 v5, v6\n  v8 = or.i32 v3, v7\n  ret v8\nfn @bfi64\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 65535\n  v3 = and.i64 v1, v2\n  v4 = iconst.i64 40\n  v5 = shl.i64 v3, v4\n  v6 = iconst.i64 -72056494526300161\n  v7 = and.i64 v0, v6\n  v8 = or.i64 v5, v7\n  ret v8\nfn @nobfi\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 4294901775\n  v3 = and.i32 v0, v2\n  v4 = iconst.i32 255\n  v5 = and.i32 v1, v4\n  v6 = iconst.i32 8\n  v7 = shl.i32 v5, v6\n  v8 = or.i32 v3, v7\n  ret v8\nfn @bfiz\n  sig (i64, i32) -> i64\nb0(v0: i64, v1: i32):\n  v2 = trunc.i32 v0\n  v3 = zext.i64 v2\n  v4 = zext.i64 v1\n  v5 = iconst.i64 32\n  v6 = shl.i64 v4, v5\n  v7 = or.i64 v6, v3\n  ret v7\nfn @bfiz16\n  sig (i32, i16) -> i32\nb0(v0: i32, v1: i16):\n  v2 = trunc.i16 v0\n  v3 = zext.i32 v2\n  v4 = zext.i32 v1\n  v5 = iconst.i32 16\n  v6 = shl.i32 v4, v5\n  v7 = or.i32 v3, v6\n  ret v7\nfn @nobfiz\n  sig (i32, i16) -> i32\nb0(v0: i32, v1: i16):\n  v2 = trunc.i8 v0\n  v3 = zext.i32 v2\n  v4 = zext.i32 v1\n  v5 = iconst.i32 16\n  v6 = shl.i32 v4, v5\n  v7 = or.i32 v3, v6\n  ret v7\n";
    let drv = "#include <stdint.h>\nint64_t bic64(int64_t, int64_t);\nint32_t orn32(int32_t, int32_t);\nint64_t eon64(int64_t, int64_t);\nint32_t bicx32(int32_t, int32_t);\nuint8_t bic8(uint8_t, uint8_t);\nint32_t sbf32(int32_t);\nuint64_t ubf64(uint64_t);\nint64_t sbf64(int64_t);\nuint32_t ubf32(uint32_t);\nuint32_t bfi32(uint32_t, uint32_t);\nuint64_t bfi64(uint64_t, uint64_t);\nuint32_t nobfi(uint32_t, uint32_t);\nuint64_t bfiz(uint64_t, uint32_t);\nuint32_t bfiz16(uint32_t, uint16_t);\nuint32_t nobfiz(uint32_t, uint16_t);\nint main(void) {\n  uint64_t s = 0x9E3779B97F4A7C15u;\n  for (int i = 0; i < 1000; i++) {\n    s ^= s << 13;\n    s ^= s >> 7;\n    s ^= s << 17;\n    uint64_t r = s * 0x2545F4914F6CDD1Du;\n    if (bic64((int64_t)s, (int64_t)r) != (int64_t)(~s & r)) return 1;\n    if (orn32((int32_t)s, (int32_t)r) != (int32_t)((uint32_t)s | ~(uint32_t)r)) return 2;\n    if (eon64((int64_t)s, (int64_t)r) != (int64_t)(s ^ ~r)) return 3;\n    if (bicx32((int32_t)s, (int32_t)r) != (int32_t)((uint32_t)r & ~(uint32_t)s)) return 4;\n    if (bic8((uint8_t)s, (uint8_t)r) != (uint8_t)(~(uint8_t)s & (uint8_t)r)) return 5;\n    if (sbf32((int32_t)s) != (int32_t)((uint32_t)s << 20) >> 24) return 6;\n    if (ubf64(s) != (s << 3) >> 60) return 7;\n    if (sbf64((int64_t)s) != (int64_t)(s << 8) >> 8) return 8;\n    if (ubf32((uint32_t)s) != (uint32_t)s >> 31) return 9;\n    if (bfi32((uint32_t)s, (uint32_t)r) != (((uint32_t)s & 0xffff00ffu) | (((uint32_t)r & 0xffu) << 8))) return 10;\n    if (bfi64(s, r) != ((s & ~(UINT64_C(0xffff) << 40)) | ((r & 0xffff) << 40))) return 11;\n    if (nobfi((uint32_t)s, (uint32_t)r) != (((uint32_t)s & 0xffff000fu) | (((uint32_t)r & 0xffu) << 8))) return 12;\n    if (bfiz(s, (uint32_t)r) != ((s & 0xffffffffu) | ((uint64_t)(uint32_t)r << 32))) return 13;\n    if (bfiz16((uint32_t)s, (uint16_t)r) != (((uint32_t)s & 0xffffu) | ((uint32_t)(uint16_t)r << 16))) return 14;\n    if (nobfiz((uint32_t)s, (uint16_t)r) != ((uint32_t)(uint8_t)s | ((uint32_t)(uint16_t)r << 16))) return 15;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Products of a loaded operand, in 32 and 64 bits, the load either side (x86-64: `imul` reads the memory),
// and a load's square and a load by a constant, which keep the load apart.
@test
fn products_of_loaded_operands_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @mul32 fn global
sym @mul64 fn global
sym @sq64 fn global
sym @mulk fn global
fn @mul32
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = load.i32 v0 align 2
  v3 = mul.i32 v1, v2
  ret v3
fn @mul64
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0+8 align 3
  v3 = mul.i64 v2, v1
  ret v3
fn @sq64
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = mul.i64 v1, v1
  ret v2
fn @mulk
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = iconst.i32 12345
  v3 = mul.i32 v1, v2
  ret v3
)";
    let drv = "#include <stdint.h>\nuint32_t mul32(const uint32_t *, uint32_t);\nuint64_t mul64(const uint64_t *, uint64_t);\nuint64_t sq64(const uint64_t *);\nuint32_t mulk(const uint32_t *);\nint main(void) {\n  uint64_t s = 0x9E3779B97F4A7C15u;\n  for (int i = 0; i < 100; i++) {\n    s ^= s << 13;\n    s ^= s >> 7;\n    s ^= s << 17;\n    uint64_t m[2] = {s, s * 31};\n    uint32_t w = (uint32_t)(s >> 7);\n    if (mul32(&w, (uint32_t)s) != w * (uint32_t)s) return 1;\n    if (mul64(m, s >> 3) != m[1] * (s >> 3)) return 2;\n    if (sq64(m) != s * s) return 3;\n    if (mulk(&w) != w * 12345u) return 4;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Narrow results whose register holds other bits above them (a truncation, a comparison set in a byte):
// the caller extends them (x86-64 returns them as they are, as clang's callers expect), signed or not.
@test
fn narrow_results_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @lo8 fn global
sym @lo16 fn global
sym @hi8 fn global
sym @lt fn global
fn @lo8
  sig (i32) -> i8
b0(v0: i32):
  v1 = trunc.i8 v0
  ret v1
fn @lo16
  sig (i64) -> i16.s
b0(v0: i64):
  v1 = trunc.i16 v0
  ret v1
fn @hi8
  sig (i32) -> i8.s
b0(v0: i32):
  v1 = trunc.i8 v0
  ret v1
fn @lt
  sig (i32, i32) -> i8
b0(v0: i32, v1: i32):
  v2 = icmp.slt v0, v1
  ret v2
)";
    let drv = "#include <stdint.h>\n#include <stdbool.h>\nuint8_t lo8(uint32_t);\nint16_t lo16(int64_t);\nint8_t hi8(int32_t);\nbool lt(int32_t, int32_t);\nint main(void) {\n  if (lo8(0x12345678u) != 0x78) return 1;\n  if ((int)lo16(INT64_C(0x123456789ABCDEF0)) != (int)(int16_t)0xDEF0) return 2;\n  if ((int)hi8((int32_t)0x7FFFFF80) != -128) return 3;\n  if (lt(0x7FFFFF00, 1) != 0 || lt(-5, 3) != 1) return 4;\n  if (lt(-5, 3) + lt(3, -5) * 4 != 1) return 5;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Vector constants of each MOVI form on arm64 (a repeated byte, bytes each 0 or all ones, 4- and 2-byte
// lanes of one nonzero byte at each place, 8-byte vectors) and some of none (two bytes in a lane, words that
// differ), stored for the driver to read.
@test
fn vector_constants_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @consts fn global
fn @consts
  sig (ptr) -> void
b0(v0: ptr):
  v1 = wconst.v16i8 0xa0a0a0a0a0a0a0a, 0xa0a0a0a0a0a0a0a
  store v1, v0 align 0
  v2 = wconst.v2i64 0xff00ff0000ffff00, 0xff00ff0000ffff00
  store v2, v0+16 align 0
  v3 = wconst.v4i32 0x8000000080000000, 0x8000000080000000
  store v3, v0+32 align 0
  v4 = wconst.v4i32 0x5500000055, 0x5500000055
  store v4, v0+48 align 0
  v5 = wconst.v4i32 0xc0000000c000, 0xc0000000c000
  store v5, v0+64 align 0
  v6 = wconst.v4i32 0x7f0000007f0000, 0x7f0000007f0000
  store v6, v0+80 align 0
  v7 = wconst.v8i16 0x3300330033003300, 0x3300330033003300
  store v7, v0+96 align 0
  v8 = wconst.v8i16 0x11001100110011, 0x11001100110011
  store v8, v0+112 align 0
  v9 = wconst.v8i16 0x123412341234, 0x123412341234
  store v9, v0+128 align 0
  v10 = wconst.v2i64 0x1, 0x2
  store v10, v0+144 align 0
  v11 = wconst.v8i8 0xfefefefefefefefe
  store v11, v0+160 align 0
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid consts(uint8_t *);\nint main(void) {\n  uint8_t m[168];\n  memset(m, 0x5A, sizeof m);\n  consts(m);\n  uint64_t w[21];\n  memcpy(w, m, sizeof w);\n  const uint64_t e[21] = {0x0a0a0a0a0a0a0a0aull, 0x0a0a0a0a0a0a0a0aull, 0xff00ff0000ffff00ull, 0xff00ff0000ffff00ull, 0x8000000080000000ull, 0x8000000080000000ull, 0x5500000055ull, 0x5500000055ull, 0xc0000000c000ull, 0xc0000000c000ull, 0x7f0000007f0000ull, 0x7f0000007f0000ull, 0x3300330033003300ull, 0x3300330033003300ull, 0x11001100110011ull, 0x11001100110011ull, 0x123412341234ull, 0x123412341234ull, 1, 2, 0xfefefefefefefefeull};\n  for (int k = 0; k < 21; k++) if (w[k] != e[k]) return k + 1;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Branches on an `and` or `or` of two comparisons (x86-64: a jump after each comparison, `FOLD_BRCONJ`), one
// whose settled edge passes values (both conditions in bytes then), and comparisons of extended values with
// constants (compared narrow).
@test
fn branches_on_two_comparisons_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @inr fn global
sym @either fn global
sym @moved fn global
sym @tag fn global
fn @inr
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = icmp.sge v0, v1
  v4 = icmp.sle v0, v2
  v5 = and.i8 v3, v4
  br v5, b1, b2
b1:
  v6 = iconst.i32 1
  ret v6
b2:
  v7 = iconst.i32 0
  ret v7
fn @either
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  v4 = icmp.eq v1, v2
  v5 = or.i8 v3, v4
  br v5, b1, b2
b1:
  v6 = iconst.i64 7
  ret v6
b2:
  v7 = mul.i64 v0, v1
  ret v7
fn @moved
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 10
  v3 = icmp.ult v0, v2
  v4 = icmp.ugt v1, v0
  v5 = and.i8 v3, v4
  v6 = add.i64 v0, v1
  v7 = sub.i64 v1, v0
  br v5, b1(v6), b1(v7)
b1(v8: i64):
  ret v8
fn @tag
  sig (i64) -> i32
b0(v0: i64):
  v1 = trunc.i8 v0
  v2 = zext.i32 v1
  v3 = iconst.i32 200
  v4 = icmp.ugt v2, v3
  v5 = sext.i32 v1
  v6 = iconst.i32 -3
  v7 = icmp.eq v5, v6
  v8 = zext.i32 v4
  v9 = zext.i32 v7
  v10 = iconst.i32 2
  v11 = mul.i32 v9, v10
  v12 = add.i32 v8, v11
  ret v12
)";
    let drv = "#include <stdint.h>\nint32_t inr(int32_t, int32_t, int32_t);\nint64_t either(int64_t, int64_t);\nint64_t moved(uint64_t, uint64_t);\nint32_t tag(uint64_t);\nint main(void) {\n  for (int32_t x = -3; x < 4; x++)\n    for (int32_t lo = -2; lo < 2; lo++)\n      if (inr(x, lo, lo + 2) != (x >= lo && x <= lo + 2)) return 1;\n  for (int64_t a = -1; a < 2; a++)\n    for (int64_t b = -1; b < 2; b++)\n      if (either(a, b) != (a == 0 || b == 0 ? 7 : a * b)) return 2;\n  for (uint64_t a = 8; a < 12; a++)\n    for (uint64_t b = 7; b < 13; b++)\n      if (moved(a, b) != (a < 10 && b > a ? a + b : b - a)) return 3;\n  for (uint64_t v = 0; v < 512; v += 7) {\n    uint64_t x = v | 0xABCD00ull << 8;\n    uint8_t lo = (uint8_t)x;\n    if (tag(x) != (lo > 200) + 2 * ((int8_t)lo == -3)) return 4;\n  }\n  if (tag(0x1FDu) != 3) return 5;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A branch in a loop on an `and` of two comparisons whose edge passes views of 14 values (the low words of
// shifts): the conditions keep only the registers of what they read (x86-64 `cond_reads`), so the first
// comparison, of a parameter's low byte in its home, finds a register while the shifts fill the others.
@test
fn a_conjunction_passing_views_runs() {
    let lir = M"(lir ptr 8
sym @views fn global
fn @views
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 8
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i8 3
  jmp b1(v1, v4, v4, v4)
b1(v7: i64, v8: i64, v9: i64, v10: i64):
  v11 = load.i64 v0 align 3
  v12 = load.i64 v0+8 align 3
  v13 = load.i64 v0+16 align 3
  v14 = load.i64 v0+24 align 3
  v15 = load.i64 v0+32 align 3
  v16 = load.i64 v0+40 align 3
  v17 = load.i64 v0+48 align 3
  v18 = load.i64 v0+56 align 3
  v19 = load.i64 v0+64 align 3
  v20 = load.i64 v0+72 align 3
  v21 = load.i64 v0+80 align 3
  v22 = load.i64 v0+88 align 3
  v23 = load.i64 v0+96 align 3
  v24 = load.i64 v0+104 align 3
  v25 = lshr.i64 v11, v3
  v26 = lshr.i64 v12, v3
  v27 = lshr.i64 v13, v3
  v28 = lshr.i64 v14, v3
  v29 = lshr.i64 v15, v3
  v30 = lshr.i64 v16, v3
  v31 = lshr.i64 v17, v3
  v32 = lshr.i64 v18, v3
  v33 = lshr.i64 v19, v3
  v34 = lshr.i64 v20, v3
  v35 = lshr.i64 v21, v3
  v36 = lshr.i64 v22, v3
  v37 = lshr.i64 v23, v3
  v38 = lshr.i64 v24, v3
  v39 = trunc.i32 v25
  v40 = trunc.i32 v26
  v41 = trunc.i32 v27
  v42 = trunc.i32 v28
  v43 = trunc.i32 v29
  v44 = trunc.i32 v30
  v45 = trunc.i32 v31
  v46 = trunc.i32 v32
  v47 = trunc.i32 v33
  v48 = trunc.i32 v34
  v49 = trunc.i32 v35
  v50 = trunc.i32 v36
  v51 = trunc.i32 v37
  v52 = trunc.i32 v38
  v53 = trunc.i8 v7
  v54 = icmp.eq v53, v6
  v55 = iconst.i64 40926266145
  v56 = icmp.ne v2, v55
  v57 = and.i8 v54, v56
  br v57, b2(v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52), b3
b2(v58: i32, v59: i32, v60: i32, v61: i32, v62: i32, v63: i32, v64: i32, v65: i32, v66: i32, v67: i32, v68: i32, v69: i32, v70: i32, v71: i32):
  v72 = zext.i64 v58
  v73 = zext.i64 v59
  v74 = add.i64 v72, v73
  v75 = zext.i64 v60
  v76 = add.i64 v74, v75
  v77 = zext.i64 v61
  v78 = add.i64 v76, v77
  v79 = zext.i64 v62
  v80 = add.i64 v78, v79
  v81 = zext.i64 v63
  v82 = add.i64 v80, v81
  v83 = zext.i64 v64
  v84 = add.i64 v82, v83
  v85 = zext.i64 v65
  v86 = add.i64 v84, v85
  v87 = zext.i64 v66
  v88 = add.i64 v86, v87
  v89 = zext.i64 v67
  v90 = add.i64 v88, v89
  v91 = zext.i64 v68
  v92 = add.i64 v90, v91
  v93 = zext.i64 v69
  v94 = add.i64 v92, v93
  v95 = zext.i64 v70
  v96 = add.i64 v94, v95
  v97 = zext.i64 v71
  v98 = add.i64 v96, v97
  ret v98
b3:
  v99 = add.i64 v8, v5
  v100 = add.i64 v7, v5
  v101 = iconst.i64 5
  v102 = add.i64 v9, v8
  v103 = add.i64 v10, v8
  v104 = icmp.ult v99, v101
  br v104, b1(v100, v99, v102, v103), b4
b4:
  v105 = add.i64 v4, v9
  v106 = add.i64 v105, v10
  ret v106
)";
    let mut x = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x),
        "the x86-64 object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t views(const uint64_t *, int64_t, int64_t);
int main(void) {
  uint64_t w[14];
  int64_t s = 0;
  for (int k = 0; k < 14; k++) {
    w[k] = 0xF00000000ull + 0x1000000000ull * k + 0x100ull * (k + 1);
    s += (uint32_t)(w[k] >> 8);
  }
  if (views(w, 3, 0) != s || views(w, 1, 0) != s || views(w, 0x103, 0) != s) return 1;
  if (views(w, 3, 40926266145) != 12 || views(w, 10, 0) != 12) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Returned values that take the return register or a dying argument's home: a shift loop unrolled by 4
// whose remainder loop and exit take the registers its last values leave (`home_dying` when the value
// already took a loop parameter's register over), a bit count and a constant minus a leading zero count
// that the return reads (`next_reg`, a constant's temporary given to the result: `take_dying`), a select
// of a sum or 0 that writes over the sum (x86-64 `select_op`).
@test
fn returned_values_take_their_registers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @shl fn global
sym @pop fn global
sym @lg2 fn global
sym @inc_or_zero fn global
fn @shl
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 4
  v2 = iconst.i32 1
  v3 = iconst.i32 0
  v4 = iconst.i32 -4
  v5 = and.i32 v0, v4
  v6 = icmp.ne v5, v3
  br v6, b2(v3, v2), b3(v3, v2)
b1(v7: i32, v8: i32):
  v9 = shl.i32 v7, v2
  v10 = add.i32 v8, v2
  v11 = icmp.ult v10, v0
  br v11, b1(v9, v10), b5
b2(v12: i32, v13: i32):
  v14 = shl.i32 v13, v1
  v15 = add.i32 v12, v1
  v16 = icmp.ne v15, v5
  br v16, b2(v15, v14), b3(v15, v14)
b3(v17: i32, v18: i32):
  v19 = icmp.ult v17, v0
  br v19, b1(v18, v17), b4(v18)
b4(v20: i32):
  ret v20
b5:
  ret v9
fn @pop
  sig (i64) -> i64
b0(v0: i64):
  v1 = popcnt.i64 v0
  ret v1
fn @lg2
  sig (i32) -> i32
b0(v0: i32):
  v1 = clz.i32 v0
  v2 = iconst.i32 32
  v3 = sub.i32 v2, v1
  ret v3
fn @inc_or_zero
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  v4 = iconst.i64 0
  v5 = icmp.ne v0, v4
  v6 = select.i64 v5, v3, v4
  ret v6
)";
    let drv = M"(#include <stdint.h>
uint32_t shl(uint32_t);
int64_t pop(int64_t);
uint32_t lg2(uint32_t);
int64_t inc_or_zero(int64_t, int64_t);
int main(void) {
  for (int64_t c = -1; c < 2; c++)
    for (int64_t x = -2; x < 3; x++)
      if (inc_or_zero(c, x) != (c != 0 ? x + 1 : 0)) return 4;
  for (uint32_t n = 0; n < 40; n++)
    if (shl(n) != (n < 32 ? 1u << n : 0u)) return 1;
  for (int k = 0; k < 64; k++) {
    uint64_t x = 0x9E3779B97F4A7C15ull >> k;
    if (pop((int64_t)x) != __builtin_popcountll(x)) return 2;
    uint32_t y = (uint32_t)(x >> 32) >> (k & 31);
    if (lg2(y) != (y == 0 ? 0u : 32u - (uint32_t)__builtin_clz(y))) return 3;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_popcnt(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A switch whose cases pass constants to one block and whose blocks after it pass constants to blocks
// that store and return, the arguments' homes dying at the edges: every register home ends with its value
// (`a64gen`'s check at the body's end).
@test
fn constant_edges_after_a_switch_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @__sc_panic fn global
sym @range fn global
fn @range
  sig (i32, i8, ptr, ptr) -> void
  ref p2 16 noalias
  ref p3 16 noalias
  bool p1
b0(v0: i32, v1: i8, v2: ptr, v3: ptr):
  v4 = iconst.i8 4
  v5 = iconst.i64 0
  v6 = iconst.i8 7
  v7 = iconst.i64 64
  v8 = iconst.i64 1
  v9 = iconst.i64 9223372036854775807
  v10 = iconst.i64 -1
  v11 = iconst.i32 0
  v12 = iconst.i32 64
  v13 = iconst.i32 32
  v14 = iconst.i32 16
  v15 = iconst.i32 8
  switch v0 [2 -> b2(v15), 7 -> b2(v15), 3 -> b2(v14), 8 -> b2(v14), 4 -> b2(v13), 9 -> b2(v13), 5 -> b2(v12), 10 -> b2(v12), 6 -> b1, 11 -> b1] else b2(v11)
b1:
  v16 = select.i32 v1, v13, v12
  jmp b3(v16)
b2(v17: i32):
  jmp b3(v17)
b3(v18: i32):
  v19 = zext.i64 v18
  v20 = trunc.i8 v0
  v21 = sub.i8 v20, v6
  v22 = icmp.ule v21, v4
  br v22, b7, b4
b4:
  v23 = icmp.eq v18, v12
  br v23, b6(v9), b5
b5:
  v24 = sub.i64 v19, v8
  v25 = icmp.uge v24, v7
  br v25, b10, b11
b6(v26: i64):
  v27 = sub.i64 v5, v26
  v28 = sub.i64 v27, v8
  v29 = iconst.i64 63
  v30 = ashr.i64 v28, v29
  store v28, v2 align 0
  store v30, v2+8 align 0
  v31 = ashr.i64 v26, v29
  store v26, v3 align 0
  store v31, v3+8 align 0
  ret
b7:
  v32 = icmp.eq v18, v12
  br v32, b9(v10), b8
b8:
  v33 = icmp.uge v18, v12
  br v33, b12, b13
b9(v34: i64):
  store v5, v2 align 0
  store v5, v2+8 align 0
  store v34, v3 align 0
  store v5, v3+8 align 0
  ret
b10: cold
  panic "attempt to shift left with overflow"
b11:
  v35 = shl.i64 v8, v24
  v36 = sub.i64 v35, v8
  jmp b6(v36)
b12: cold
  panic "attempt to shift left with overflow"
b13:
  v37 = shl.i64 v8, v19
  v38 = sub.i64 v37, v8
  jmp b9(v38)
)";
    let drv = M"(#include <stdint.h>
void range(int32_t, int8_t, int64_t *, int64_t *);
void __sc_panic(const char *m) { (void)m; __builtin_trap(); }
int main(void) {
  for (int32_t k = 2; k < 12; k++)
    for (int8_t b = 0; b < 2; b++) {
      int64_t lo[2], hi[2];
      range(k, b, lo, hi);
      int w = k == 2 || k == 7 ? 8 : k == 3 || k == 8 ? 16 : k == 4 || k == 9 ? 32 : k == 5 || k == 10 ? 64 : b ? 32 : 64;
      if (k >= 7) {
        uint64_t m = w == 64 ? ~0ull : (1ull << w) - 1;
        if (lo[0] != 0 || lo[1] != 0 || hi[0] != (int64_t)m || hi[1] != 0) return 1;
      } else {
        int64_t top = w == 64 ? INT64_MAX : (int64_t)((1ull << (w - 1)) - 1);
        if (lo[0] != -top - 1 || lo[1] != -1 || hi[0] != top || hi[1] != 0) return 2;
      }
    }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Comparisons of 8- and 16-bit truncations of wider values, under every condition, against each other and
// a constant, into a value, a branch and a conditional comparison: each reads the low bits in the source's
// register (`lv::FOLD_TRUNC`).
@test
fn comparisons_of_truncations_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @c8 fn global
sym @z8 fn global
sym @j8 fn global
sym @c16 fn global
sym @z16 fn global
sym @j16 fn global
fn @c8
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = trunc.i8 v0
  v3 = trunc.i8 v1
  v4 = iconst.i8 5
  v5 = iconst.i64 0
  v6 = icmp.eq v2, v3
  v7 = zext.i64 v6
  v8 = iconst.i64 0
  v9 = shl.i64 v7, v8
  v10 = or.i64 v5, v9
  v11 = icmp.eq v2, v4
  v12 = zext.i64 v11
  v13 = iconst.i64 1
  v14 = shl.i64 v12, v13
  v15 = or.i64 v10, v14
  v16 = icmp.ne v2, v3
  v17 = zext.i64 v16
  v18 = iconst.i64 2
  v19 = shl.i64 v17, v18
  v20 = or.i64 v15, v19
  v21 = icmp.ne v2, v4
  v22 = zext.i64 v21
  v23 = iconst.i64 3
  v24 = shl.i64 v22, v23
  v25 = or.i64 v20, v24
  v26 = icmp.slt v2, v3
  v27 = zext.i64 v26
  v28 = iconst.i64 4
  v29 = shl.i64 v27, v28
  v30 = or.i64 v25, v29
  v31 = icmp.slt v2, v4
  v32 = zext.i64 v31
  v33 = iconst.i64 5
  v34 = shl.i64 v32, v33
  v35 = or.i64 v30, v34
  v36 = icmp.sle v2, v3
  v37 = zext.i64 v36
  v38 = iconst.i64 6
  v39 = shl.i64 v37, v38
  v40 = or.i64 v35, v39
  v41 = icmp.sle v2, v4
  v42 = zext.i64 v41
  v43 = iconst.i64 7
  v44 = shl.i64 v42, v43
  v45 = or.i64 v40, v44
  v46 = icmp.sgt v2, v3
  v47 = zext.i64 v46
  v48 = iconst.i64 8
  v49 = shl.i64 v47, v48
  v50 = or.i64 v45, v49
  v51 = icmp.sgt v2, v4
  v52 = zext.i64 v51
  v53 = iconst.i64 9
  v54 = shl.i64 v52, v53
  v55 = or.i64 v50, v54
  v56 = icmp.sge v2, v3
  v57 = zext.i64 v56
  v58 = iconst.i64 10
  v59 = shl.i64 v57, v58
  v60 = or.i64 v55, v59
  v61 = icmp.sge v2, v4
  v62 = zext.i64 v61
  v63 = iconst.i64 11
  v64 = shl.i64 v62, v63
  v65 = or.i64 v60, v64
  v66 = icmp.ult v2, v3
  v67 = zext.i64 v66
  v68 = iconst.i64 12
  v69 = shl.i64 v67, v68
  v70 = or.i64 v65, v69
  v71 = icmp.ult v2, v4
  v72 = zext.i64 v71
  v73 = iconst.i64 13
  v74 = shl.i64 v72, v73
  v75 = or.i64 v70, v74
  v76 = icmp.ule v2, v3
  v77 = zext.i64 v76
  v78 = iconst.i64 14
  v79 = shl.i64 v77, v78
  v80 = or.i64 v75, v79
  v81 = icmp.ule v2, v4
  v82 = zext.i64 v81
  v83 = iconst.i64 15
  v84 = shl.i64 v82, v83
  v85 = or.i64 v80, v84
  v86 = icmp.ugt v2, v3
  v87 = zext.i64 v86
  v88 = iconst.i64 16
  v89 = shl.i64 v87, v88
  v90 = or.i64 v85, v89
  v91 = icmp.ugt v2, v4
  v92 = zext.i64 v91
  v93 = iconst.i64 17
  v94 = shl.i64 v92, v93
  v95 = or.i64 v90, v94
  v96 = icmp.uge v2, v3
  v97 = zext.i64 v96
  v98 = iconst.i64 18
  v99 = shl.i64 v97, v98
  v100 = or.i64 v95, v99
  v101 = icmp.uge v2, v4
  v102 = zext.i64 v101
  v103 = iconst.i64 19
  v104 = shl.i64 v102, v103
  v105 = or.i64 v100, v104
  ret v105
fn @z8
  sig (i32) -> i32
b0(v0: i32):
  v1 = trunc.i8 v0
  v2 = iconst.i8 0
  v3 = icmp.eq v1, v2
  br v3, b1, b2
b1:
  v4 = iconst.i32 7
  ret v4
b2:
  v5 = iconst.i32 9
  ret v5
fn @j8
  sig (i64, i64) -> i32
b0(v0: i64, v1: i64):
  v2 = trunc.i8 v0
  v3 = trunc.i8 v1
  v4 = iconst.i8 3
  v5 = iconst.i8 0
  v6 = icmp.slt v2, v4
  v7 = icmp.ne v3, v5
  v8 = and.i8 v6, v7
  v9 = iconst.i32 11
  v10 = iconst.i32 13
  v11 = select.i32 v8, v9, v10
  ret v11
fn @c16
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = trunc.i16 v0
  v3 = trunc.i16 v1
  v4 = iconst.i16 5
  v5 = iconst.i64 0
  v6 = icmp.eq v2, v3
  v7 = zext.i64 v6
  v8 = iconst.i64 0
  v9 = shl.i64 v7, v8
  v10 = or.i64 v5, v9
  v11 = icmp.eq v2, v4
  v12 = zext.i64 v11
  v13 = iconst.i64 1
  v14 = shl.i64 v12, v13
  v15 = or.i64 v10, v14
  v16 = icmp.ne v2, v3
  v17 = zext.i64 v16
  v18 = iconst.i64 2
  v19 = shl.i64 v17, v18
  v20 = or.i64 v15, v19
  v21 = icmp.ne v2, v4
  v22 = zext.i64 v21
  v23 = iconst.i64 3
  v24 = shl.i64 v22, v23
  v25 = or.i64 v20, v24
  v26 = icmp.slt v2, v3
  v27 = zext.i64 v26
  v28 = iconst.i64 4
  v29 = shl.i64 v27, v28
  v30 = or.i64 v25, v29
  v31 = icmp.slt v2, v4
  v32 = zext.i64 v31
  v33 = iconst.i64 5
  v34 = shl.i64 v32, v33
  v35 = or.i64 v30, v34
  v36 = icmp.sle v2, v3
  v37 = zext.i64 v36
  v38 = iconst.i64 6
  v39 = shl.i64 v37, v38
  v40 = or.i64 v35, v39
  v41 = icmp.sle v2, v4
  v42 = zext.i64 v41
  v43 = iconst.i64 7
  v44 = shl.i64 v42, v43
  v45 = or.i64 v40, v44
  v46 = icmp.sgt v2, v3
  v47 = zext.i64 v46
  v48 = iconst.i64 8
  v49 = shl.i64 v47, v48
  v50 = or.i64 v45, v49
  v51 = icmp.sgt v2, v4
  v52 = zext.i64 v51
  v53 = iconst.i64 9
  v54 = shl.i64 v52, v53
  v55 = or.i64 v50, v54
  v56 = icmp.sge v2, v3
  v57 = zext.i64 v56
  v58 = iconst.i64 10
  v59 = shl.i64 v57, v58
  v60 = or.i64 v55, v59
  v61 = icmp.sge v2, v4
  v62 = zext.i64 v61
  v63 = iconst.i64 11
  v64 = shl.i64 v62, v63
  v65 = or.i64 v60, v64
  v66 = icmp.ult v2, v3
  v67 = zext.i64 v66
  v68 = iconst.i64 12
  v69 = shl.i64 v67, v68
  v70 = or.i64 v65, v69
  v71 = icmp.ult v2, v4
  v72 = zext.i64 v71
  v73 = iconst.i64 13
  v74 = shl.i64 v72, v73
  v75 = or.i64 v70, v74
  v76 = icmp.ule v2, v3
  v77 = zext.i64 v76
  v78 = iconst.i64 14
  v79 = shl.i64 v77, v78
  v80 = or.i64 v75, v79
  v81 = icmp.ule v2, v4
  v82 = zext.i64 v81
  v83 = iconst.i64 15
  v84 = shl.i64 v82, v83
  v85 = or.i64 v80, v84
  v86 = icmp.ugt v2, v3
  v87 = zext.i64 v86
  v88 = iconst.i64 16
  v89 = shl.i64 v87, v88
  v90 = or.i64 v85, v89
  v91 = icmp.ugt v2, v4
  v92 = zext.i64 v91
  v93 = iconst.i64 17
  v94 = shl.i64 v92, v93
  v95 = or.i64 v90, v94
  v96 = icmp.uge v2, v3
  v97 = zext.i64 v96
  v98 = iconst.i64 18
  v99 = shl.i64 v97, v98
  v100 = or.i64 v95, v99
  v101 = icmp.uge v2, v4
  v102 = zext.i64 v101
  v103 = iconst.i64 19
  v104 = shl.i64 v102, v103
  v105 = or.i64 v100, v104
  ret v105
fn @z16
  sig (i32) -> i32
b0(v0: i32):
  v1 = trunc.i16 v0
  v2 = iconst.i16 0
  v3 = icmp.eq v1, v2
  br v3, b1, b2
b1:
  v4 = iconst.i32 7
  ret v4
b2:
  v5 = iconst.i32 9
  ret v5
fn @j16
  sig (i64, i64) -> i32
b0(v0: i64, v1: i64):
  v2 = trunc.i16 v0
  v3 = trunc.i16 v1
  v4 = iconst.i16 3
  v5 = iconst.i16 0
  v6 = icmp.slt v2, v4
  v7 = icmp.ne v3, v5
  v8 = and.i8 v6, v7
  v9 = iconst.i32 11
  v10 = iconst.i32 13
  v11 = select.i32 v8, v9, v10
  ret v11
)";
    let drv = M"(#include <stdint.h>
int64_t c8(int64_t, int32_t);
int32_t z8(int32_t);
int32_t j8(int64_t, int64_t);
int64_t c16(int64_t, int32_t);
int32_t z16(int32_t);
int32_t j16(int64_t, int64_t);
static int64_t want8(int64_t x, int32_t y) {
  int8_t sa = (int8_t)x, sb = (int8_t)y, sk = 5;
  uint8_t ua = (uint8_t)x, ub = (uint8_t)y, uk = 5;
  int64_t r = 0; int bit = 0;
  r |= (int64_t)(ua == ub) << bit++;
  r |= (int64_t)(ua == uk) << bit++;
  r |= (int64_t)(ua != ub) << bit++;
  r |= (int64_t)(ua != uk) << bit++;
  r |= (int64_t)(sa < sb) << bit++;
  r |= (int64_t)(sa < sk) << bit++;
  r |= (int64_t)(sa <= sb) << bit++;
  r |= (int64_t)(sa <= sk) << bit++;
  r |= (int64_t)(sa > sb) << bit++;
  r |= (int64_t)(sa > sk) << bit++;
  r |= (int64_t)(sa >= sb) << bit++;
  r |= (int64_t)(sa >= sk) << bit++;
  r |= (int64_t)(ua < ub) << bit++;
  r |= (int64_t)(ua < uk) << bit++;
  r |= (int64_t)(ua <= ub) << bit++;
  r |= (int64_t)(ua <= uk) << bit++;
  r |= (int64_t)(ua > ub) << bit++;
  r |= (int64_t)(ua > uk) << bit++;
  r |= (int64_t)(ua >= ub) << bit++;
  r |= (int64_t)(ua >= uk) << bit++;
  return r;
}
static int64_t want16(int64_t x, int32_t y) {
  int16_t sa = (int16_t)x, sb = (int16_t)y, sk = 5;
  uint16_t ua = (uint16_t)x, ub = (uint16_t)y, uk = 5;
  int64_t r = 0; int bit = 0;
  r |= (int64_t)(ua == ub) << bit++;
  r |= (int64_t)(ua == uk) << bit++;
  r |= (int64_t)(ua != ub) << bit++;
  r |= (int64_t)(ua != uk) << bit++;
  r |= (int64_t)(sa < sb) << bit++;
  r |= (int64_t)(sa < sk) << bit++;
  r |= (int64_t)(sa <= sb) << bit++;
  r |= (int64_t)(sa <= sk) << bit++;
  r |= (int64_t)(sa > sb) << bit++;
  r |= (int64_t)(sa > sk) << bit++;
  r |= (int64_t)(sa >= sb) << bit++;
  r |= (int64_t)(sa >= sk) << bit++;
  r |= (int64_t)(ua < ub) << bit++;
  r |= (int64_t)(ua < uk) << bit++;
  r |= (int64_t)(ua <= ub) << bit++;
  r |= (int64_t)(ua <= uk) << bit++;
  r |= (int64_t)(ua > ub) << bit++;
  r |= (int64_t)(ua > uk) << bit++;
  r |= (int64_t)(ua >= ub) << bit++;
  r |= (int64_t)(ua >= uk) << bit++;
  return r;
}
int main(void) {
  static const int64_t xs[] = {0, 1, 5, 6, -1, -5, 127, 128, 255, 256, 0x7FFF, 0x8000, 0xFFFF, 0x10005, -0x10000, 0x123456789ABCDEF0};
  for (int i = 0; i < 16; i++)
    for (int j = 0; j < 16; j++) {
      int64_t x = xs[i], y = xs[j];
      if (c8(x, (int32_t)y) != want8(x, (int32_t)y)) return 8;
      if (z8((int32_t)x) != ((int8_t)x == 0 ? 7 : 9)) return 9;
      if (j8(x, y) != ((int8_t)x < 3 && (int8_t)y != 0 ? 11 : 13)) return 10;
      if (c16(x, (int32_t)y) != want16(x, (int32_t)y)) return 16;
      if (z16((int32_t)x) != ((int16_t)x == 0 ? 7 : 9)) return 17;
      if (j16(x, y) != ((int16_t)x < 3 && (int16_t)y != 0 ? 11 : 13)) return 18;
    }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Sums and differences of two-word values: the high words with the low words' carry or borrow (`addo`,
// `subo` and the extension of their flag), 64 and 32 bits, either operand order, a constant high word, and
// a comparison between, which sets the flags, so that sum does not fold (`lv::FOLD_ADC`: `adc`, `sbc`,
// x86-64 `sbb`).
@test
fn sums_with_a_carry_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @add64 fn global
sym @sub64 fn global
sym @add32 fn global
sym @addk fn global
sym @mixed fn global
fn @add64
  sig (ptr, i64, i64, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64, v3: i64, v4: i64):
  v5, v6 = addo.u.i64 v1, v3
  v7, v8 = addo.u.i64 v2, v4
  v9 = zext.i64 v6
  v10, v11 = addo.u.i64 v9, v7
  store v5, v0 align 3
  store v10, v0+8 align 3
  ret
fn @sub64
  sig (ptr, i64, i64, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64, v3: i64, v4: i64):
  v5, v6 = subo.u.i64 v1, v3
  v7 = sub.i64 v2, v4
  v8 = zext.i64 v6
  v9 = sub.i64 v7, v8
  store v5, v0 align 3
  store v9, v0+8 align 3
  ret
fn @add32
  sig (ptr, i32, i32, i32, i32) -> void
b0(v0: ptr, v1: i32, v2: i32, v3: i32, v4: i32):
  v5, v6 = addo.u.i32 v1, v3
  v7 = zext.i32 v6
  v8 = add.i32 v2, v4
  v9 = add.i32 v8, v7
  store v5, v0 align 2
  store v9, v0+4 align 2
  ret
fn @addk
  sig (ptr, i64, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 0
  v5, v6 = addo.u.i64 v1, v3
  v7 = add.i64 v2, v4
  v8 = zext.i64 v6
  v9 = add.i64 v7, v8
  store v5, v0 align 3
  store v9, v0+8 align 3
  ret
fn @mixed
  sig (ptr, i64, i64, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64, v3: i64, v4: i64):
  v5, v6 = addo.u.i64 v1, v3
  v7 = icmp.ult v2, v4
  v8 = add.i64 v2, v4
  v9 = zext.i64 v6
  v10 = add.i64 v8, v9
  v11 = zext.i64 v7
  store v5, v0 align 3
  store v10, v0+8 align 3
  store v11, v0+16 align 3
  ret
)";
    let drv = M"(#include <stdint.h>
void add64(uint64_t *, uint64_t, uint64_t, uint64_t, uint64_t);
void sub64(uint64_t *, uint64_t, uint64_t, uint64_t, uint64_t);
void add32(uint32_t *, uint32_t, uint32_t, uint32_t, uint32_t);
void addk(uint64_t *, uint64_t, uint64_t, uint64_t);
void mixed(uint64_t *, uint64_t, uint64_t, uint64_t, uint64_t);
int main(void) {
  static const uint64_t xs[] = {0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x100000000ull, 0x7FFFFFFFFFFFFFFFull, 0x8000000000000000ull, 0xFFFFFFFFFFFFFFFEull, 0xFFFFFFFFFFFFFFFFull, 0x123456789ABCDEFull};
  for (int i = 0; i < 12; i++)
    for (int j = 0; j < 12; j++) {
      uint64_t x = xs[i], y = xs[j], h1 = xs[(i + 3) % 12], h2 = xs[(j + 5) % 12];
      unsigned __int128 a = (unsigned __int128)h1 << 64 | x, b = (unsigned __int128)h2 << 64 | y;
      uint64_t r[3];
      add64(r, x, h1, y, h2);
      unsigned __int128 s = a + b;
      if (r[0] != (uint64_t)s || r[1] != (uint64_t)(s >> 64)) return 1;
      sub64(r, x, h1, y, h2);
      unsigned __int128 d = a - b;
      if (r[0] != (uint64_t)d || r[1] != (uint64_t)(d >> 64)) return 2;
      uint32_t q[2];
      add32(q, (uint32_t)x, (uint32_t)h1, (uint32_t)y, (uint32_t)h2);
      uint64_t s32 = ((uint64_t)(uint32_t)h1 << 32 | (uint32_t)x) + ((uint64_t)(uint32_t)h2 << 32 | (uint32_t)y);
      if (q[0] != (uint32_t)s32 || q[1] != (uint32_t)(s32 >> 32)) return 3;
      addk(r, x, h1, y);
      unsigned __int128 sk = a + y;
      if (r[0] != (uint64_t)sk || r[1] != (uint64_t)(sk >> 64)) return 4;
      mixed(r, x, h1, y, h2);
      uint64_t lo = x + y, hi = h1 + h2 + (lo < x);
      if (r[0] != lo || r[1] != hi || r[2] != (h1 < h2)) return 5;
    }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Sums and differences of four words with the carry or borrow of each word into the next, as std's limb
// loop gives them (`IntBits::add_carry`, `sub_borrow`): the loads between the words, each word's carry
// the `or` of its two sums' (`lv::FOLD_ADC`'s chains). arm64 adds with ADDS, ADCS and ADC and subtracts
// with SUBS, SBCS and SBC, its loads in pairs across the sums; the carry or borrow out is one CSET, and a
// branch on it reads the flags; a difference from 0 is NEGS and NGC. x86-64 chains ADD and ADC, SUB and
// SBB, its carry out one SETB. Exact sums and differences of the C driver's words, natively and on wasm32.
@test
fn carry_chains_keep_the_carry_in_the_flags() {
    let lir = M"(lir ptr 8
sym @add4 fn global
sym @sub4 fn global
sym @fits2 fn global
sym @neg2 fn global
fn @add4
  sig (ptr, ptr, ptr) -> i64
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i64 v0 align 3
  v4 = load.i64 v1 align 3
  v5, v6 = addo.u.i64 v3, v4
  v7 = zext.i64 v6
  v8 = load.i64 v0+8 align 3
  v9 = load.i64 v1+8 align 3
  v10, v11 = addo.u.i64 v8, v9
  v12 = zext.i64 v11
  v13, v14 = addo.u.i64 v10, v7
  v15 = zext.i64 v14
  v16 = or.i64 v12, v15
  v17 = load.i64 v0+16 align 3
  v18 = load.i64 v1+16 align 3
  v19, v20 = addo.u.i64 v17, v18
  v21 = zext.i64 v20
  v22, v23 = addo.u.i64 v19, v16
  v24 = zext.i64 v23
  v25 = or.i64 v21, v24
  v26 = load.i64 v0+24 align 3
  v27 = load.i64 v1+24 align 3
  v28, v29 = addo.u.i64 v26, v27
  v30 = zext.i64 v29
  v31, v32 = addo.u.i64 v28, v25
  v33 = zext.i64 v32
  v34 = or.i64 v30, v33
  store v5, v2 align 3
  store v13, v2+8 align 3
  store v22, v2+16 align 3
  store v31, v2+24 align 3
  ret v34
fn @sub4
  sig (ptr, ptr, ptr) -> i64
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i64 v0 align 3
  v4 = load.i64 v1 align 3
  v5, v6 = subo.u.i64 v3, v4
  v7 = zext.i64 v6
  v8 = load.i64 v0+8 align 3
  v9 = load.i64 v1+8 align 3
  v10, v11 = subo.u.i64 v8, v9
  v12 = zext.i64 v11
  v13, v14 = subo.u.i64 v10, v7
  v15 = zext.i64 v14
  v16 = or.i64 v12, v15
  v17 = load.i64 v0+16 align 3
  v18 = load.i64 v1+16 align 3
  v19, v20 = subo.u.i64 v17, v18
  v21 = zext.i64 v20
  v22, v23 = subo.u.i64 v19, v16
  v24 = zext.i64 v23
  v25 = or.i64 v21, v24
  v26 = load.i64 v0+24 align 3
  v27 = load.i64 v1+24 align 3
  v28, v29 = subo.u.i64 v26, v27
  v30 = zext.i64 v29
  v31, v32 = subo.u.i64 v28, v25
  v33 = zext.i64 v32
  v34 = or.i64 v30, v33
  store v5, v2 align 3
  store v13, v2+8 align 3
  store v22, v2+16 align 3
  store v31, v2+24 align 3
  ret v34
fn @fits2
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 0
  v3 = load.i64 v0 align 3
  v4 = load.i64 v1 align 3
  v5, v6 = addo.u.i64 v3, v4
  v7 = zext.i64 v6
  v8 = load.i64 v0+8 align 3
  v9 = load.i64 v1+8 align 3
  v10, v11 = addo.u.i64 v8, v9
  v12 = zext.i64 v11
  v13, v14 = addo.u.i64 v10, v7
  v15 = zext.i64 v14
  v16 = or.i64 v12, v15
  v17 = icmp.ne v16, v2
  br v17, b1, b2
b1:
  v18 = iconst.i32 0
  ret v18
b2:
  v19 = iconst.i32 1
  ret v19
fn @neg2
  sig (ptr, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4, v5 = subo.u.i64 v3, v1
  v6 = zext.i64 v5
  v7 = sub.i64 v3, v2
  v8 = sub.i64 v7, v6
  store v4, v0 align 3
  store v8, v0+8 align 3
  ret
)";
    let mut a = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a),
        "the arm64 object",
    );
    assert_eq(elf_text_count(&a, 0xFFE0FC00, 0xBA000000), 4); // ADCS: three in add4, one in fits2
    assert_eq(elf_text_count(&a, 0xFFE0FC00, 0xFA000000), 3); // SBCS
    assert_eq(elf_text_count(&a, 0xFFE0FC00, 0x9A000000), 0); // ADC: every word's carry goes on
    assert_eq(elf_text_count(&a, 0xFFE0FFE0, 0xDA0003E0), 1); // NGC (SBC from xzr)
    assert_eq(elf_text_count(&a, 0xFFE0FFE0, 0xEB0003E0), 1); // NEGS
    assert_eq(elf_text_count(&a, 0xFFFF0FE0, 0x1A9F07E0), 2); // CSET: each carry out, but the branch's
    assert(elf_text_count(&a, 0xFFC00000, 0xA9400000) >= 8, "the loads in pairs");
    let mut x = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x),
        "the x86-64 object",
    );
    let (at, size) = elf_text(&x);
    let (mut adc, mut sbb, mut setb): (u32, u32, u32) = (0, 0, 0);
    for k in at..at + size - 2 {
        // ADC and SBB of 64 bits: REX.W, 11 or 13 (19 or 1B), mod 11 or a memory operand; SETB: 0F 92.
        let w = (x[k] & 0xF8) == 0x48;
        adc += (w && (x[k + 1] == 0x11 || x[k + 1] == 0x13)) as u32;
        sbb += (w && (x[k + 1] == 0x19 || x[k + 1] == 0x1B)) as u32;
        setb += (x[k] == 0x0F && x[k + 1] == 0x92) as u32;
    }
    assert(adc >= 4 && sbb >= 4, "the chains add with the carry");
    assert_eq(setb, 2);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
uint64_t add4(const uint64_t *, const uint64_t *, uint64_t *);
uint64_t sub4(const uint64_t *, const uint64_t *, uint64_t *);
int fits2(const uint64_t *, const uint64_t *);
void neg2(uint64_t *, uint64_t, uint64_t);
int main(void) {
  static const uint64_t ws[] = {0, 1, 2, 0x7FFFFFFFFFFFFFFFull, 0x8000000000000000ull, 0xFFFFFFFFFFFFFFFEull, 0xFFFFFFFFFFFFFFFFull, 0x123456789ABCDEFull};
  for (int i = 0; i < 8 * 8 * 8; i++) {
    uint64_t a[4], b[4], r[4], s[4];
    for (int k = 0; k < 4; k++) {
      a[k] = ws[(i >> (k % 3 * 3)) % 8];
      b[k] = ws[(i * 5 + k) % 8];
    }
    unsigned c = 0, d = 0;
    for (int k = 0; k < 4; k++) {
      unsigned __int128 t = (unsigned __int128)a[k] + b[k] + c;
      s[k] = (uint64_t)t;
      c = (unsigned)(t >> 64);
    }
    if (add4(a, b, r) != c) return 1;
    for (int k = 0; k < 4; k++) if (r[k] != s[k]) return 2;
    for (int k = 0; k < 4; k++) {
      unsigned __int128 t = (unsigned __int128)a[k] - b[k] - d;
      s[k] = (uint64_t)t;
      d = a[k] < b[k] || a[k] - b[k] < d;
    }
    if (sub4(a, b, r) != d) return 3;
    for (int k = 0; k < 4; k++) if (r[k] != s[k]) return 4;
    unsigned __int128 x = (unsigned __int128)a[1] << 64 | a[0], y = (unsigned __int128)b[1] << 64 | b[0];
    if (fits2(a, b) != (x + y >= x)) return 5;
    neg2(r, a[0], a[1]);
    if (r[0] != (uint64_t)-x || r[1] != (uint64_t)(-x >> 64)) return 6;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Sums and differences whose higher words add only the carry or borrow (`u256 + 1`, `- u64`), as std's
// limb loop gives them once the sums with 0 fold: each word goes on in the chain (`lv::adc_word`). arm64
// adds the word and xzr with ADCS and ADC and subtracts with SBCS and SBC; x86-64 with ADC and SBB of 0. A
// carry out that no next word takes is one CSET or SETB. Exact results of the C driver's words.
@test
fn carry_chains_take_words_alone() {
    let lir = M"(lir ptr 8
sym @inc4 fn global
sym @dec4 fn global
sym @inc2c fn global
fn @inc4
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 1
  v3 = load.i64 v0 align 3
  v4, v5 = addo.u.i64 v3, v2
  v6 = zext.i64 v5
  v7 = load.i64 v0+8 align 3
  v8, v9 = addo.u.i64 v7, v6
  v10 = zext.i64 v9
  v11 = load.i64 v0+16 align 3
  v12, v13 = addo.u.i64 v11, v10
  v14 = zext.i64 v13
  v15 = load.i64 v0+24 align 3
  v16, v17 = addo.u.i64 v15, v14
  store v4, v1 align 3
  store v8, v1+8 align 3
  store v12, v1+16 align 3
  store v16, v1+24 align 3
  ret
fn @dec4
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = load.i64 v0 align 3
  v4, v5 = subo.u.i64 v3, v1
  v6 = zext.i64 v5
  v7 = load.i64 v0+8 align 3
  v8, v9 = subo.u.i64 v7, v6
  v10 = zext.i64 v9
  v11 = load.i64 v0+16 align 3
  v12, v13 = subo.u.i64 v11, v10
  v14 = zext.i64 v13
  v15 = load.i64 v0+24 align 3
  v16, v17 = subo.u.i64 v15, v14
  store v4, v2 align 3
  store v8, v2+8 align 3
  store v12, v2+16 align 3
  store v16, v2+24 align 3
  ret
fn @inc2c
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 1
  v3 = load.i64 v0 align 3
  v4, v5 = addo.u.i64 v3, v2
  v6 = zext.i64 v5
  v7 = load.i64 v0+8 align 3
  v8, v9 = addo.u.i64 v7, v6
  v10 = zext.i64 v9
  store v4, v1 align 3
  store v8, v1+8 align 3
  ret v10
)";
    let mut a = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a),
        "the arm64 object",
    );
    assert_eq(elf_text_count(&a, 0xFFFFFC00, 0xBA1F0000), 3); // ADCS of xzr: two in inc4, one in inc2c
    assert_eq(elf_text_count(&a, 0xFFFFFC00, 0x9A1F0000), 1); // ADC of xzr
    assert_eq(elf_text_count(&a, 0xFFFFFC00, 0xFA1F0000), 2); // SBCS of xzr
    assert_eq(elf_text_count(&a, 0xFFFFFC00, 0xDA1F0000), 1); // SBC of xzr
    assert_eq(elf_text_count(&a, 0xFFFF0FE0, 0x1A9F07E0), 1); // CSET: inc2c's carry out
    let mut x = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x),
        "the x86-64 object",
    );
    let (at, size) = elf_text(&x);
    let (mut adc0, mut sbb0, mut setb): (u32, u32, u32) = (0, 0, 0);
    for k in at..at + size - 3 {
        // ADC and SBB of 64 bits and the immediate 0: REX.W, 83 /2 or /3 of a register, 00; SETB: 0F 92.
        let r0 = (x[k] & 0xF8) == 0x48 && x[k + 1] == 0x83 && (x[k + 2] & 0xC0) == 0xC0 && x[k + 3] == 0;
        adc0 += (r0 && (x[k + 2] >> 3 & 7) == 2) as u32;
        sbb0 += (r0 && (x[k + 2] >> 3 & 7) == 3) as u32;
        setb += (x[k] == 0x0F && x[k + 1] == 0x92) as u32;
    }
    assert_eq(adc0, 4);
    assert_eq(sbb0, 3);
    assert_eq(setb, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
void inc4(const uint64_t *, uint64_t *);
void dec4(const uint64_t *, uint64_t, uint64_t *);
uint64_t inc2c(const uint64_t *, uint64_t *);
int main(void) {
  static const uint64_t ws[] = {0, 1, 0x7FFFFFFFFFFFFFFFull, 0xFFFFFFFFFFFFFFFEull, 0xFFFFFFFFFFFFFFFFull};
  for (int i = 0; i < 5 * 5 * 5 * 5; i++) {
    uint64_t a[4], r[4], s[4];
    for (int k = 0, n = i; k < 4; k++, n /= 5) a[k] = ws[n % 5];
    unsigned c = 1, d = 0;
    uint64_t w = ws[i % 5];
    for (int k = 0; k < 4; k++) {
      s[k] = a[k] + c;
      c = c && s[k] == 0;
    }
    inc4(a, r);
    for (int k = 0; k < 4; k++) if (r[k] != s[k]) return 1;
    for (int k = 0; k < 4; k++) {
      uint64_t b = k == 0 ? w : 0;
      s[k] = a[k] - b - d;
      d = a[k] < b || a[k] - b < d;
    }
    dec4(a, w, r);
    for (int k = 0; k < 4; k++) if (r[k] != s[k]) return 2;
    unsigned __int128 x = (unsigned __int128)a[1] << 64 | a[0], y = x + 1;
    if (inc2c(a, r) != (y == 0) || r[0] != (uint64_t)y || r[1] != (uint64_t)(y >> 64)) return 3;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A checked sum of four words whose words a later block stores (`checked_add`): each word's sum keeps its
// register to the branch on the carry, and each word loads into the register of the sum that writes over it
// (x86-64 `Gen::over_user`), so the pointers stay in their registers: no stack slot holds one. The sums and
// carries of the C driver's words.
@test
fn checked_word_sums_load_into_their_homes() {
    let lir = M"(lir ptr 8
sym @chk4 fn global
fn @chk4
  sig (ptr, ptr, ptr) -> i32
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i64 v0 align 3
  v4 = load.i64 v1 align 3
  v5, v6 = addo.u.i64 v3, v4
  v7 = zext.i64 v6
  v8 = load.i64 v0+8 align 3
  v9 = load.i64 v1+8 align 3
  v10, v11 = addo.u.i64 v8, v9
  v12 = zext.i64 v11
  v13, v14 = addo.u.i64 v10, v7
  v15 = zext.i64 v14
  v16 = or.i64 v12, v15
  v17 = load.i64 v0+16 align 3
  v18 = load.i64 v1+16 align 3
  v19, v20 = addo.u.i64 v17, v18
  v21 = zext.i64 v20
  v22, v23 = addo.u.i64 v19, v16
  v24 = zext.i64 v23
  v25 = or.i64 v21, v24
  v26 = load.i64 v0+24 align 3
  v27 = load.i64 v1+24 align 3
  v28, v29 = addo.u.i64 v26, v27
  v30 = zext.i64 v29
  v31, v32 = addo.u.i64 v28, v25
  v33 = zext.i64 v32
  v34 = or.i64 v30, v33
  v35 = iconst.i64 0
  v36 = icmp.ne v34, v35
  br v36, b1, b2
b1:
  v37 = iconst.i32 0
  ret v37
b2:
  store v5, v2 align 3
  store v13, v2+8 align 3
  store v22, v2+16 align 3
  store v31, v2+24 align 3
  v38 = iconst.i32 1
  ret v38
)";
    let mut x = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x),
        "the x86-64 object",
    );
    let (at, size) = elf_text(&x);
    let mut spills: u32 = 0;
    for k in at..at + size - 3 {
        // MOV to or from [rsp + d]: REX.W, 89 or 8B, a memory ModRM of r/m 100, the SIB of base rsp (24).
        spills += ((x[k] & 0xF8) == 0x48 && (x[k + 1] == 0x89 || x[k + 1] == 0x8B) && (x[k + 2] & 0x07) == 4 && (x[k + 2] & 0xC0) != 0xC0 && x[k + 3] == 0x24) as u32;
    }
    assert_eq(spills, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int chk4(const uint64_t *, const uint64_t *, uint64_t *);
int main(void) {
  static const uint64_t ws[] = {0, 1, 0x7FFFFFFFFFFFFFFFull, 0xFFFFFFFFFFFFFFFFull};
  for (int i = 0; i < 4 * 4 * 4 * 4 * 4; i++) {
    uint64_t a[4], b[4], r[4] = {7, 7, 7, 7}, s[4];
    for (int k = 0, n = i; k < 4; k++, n /= 4) {
      a[k] = ws[n % 4];
      b[k] = ws[(n + i / 256) % 4];
    }
    unsigned c = 0;
    for (int k = 0; k < 4; k++) {
      unsigned __int128 t = (unsigned __int128)a[k] + b[k] + c;
      s[k] = (uint64_t)t;
      c = (unsigned)(t >> 64);
    }
    if (chk4(a, b, r) != !c) return 1;
    for (int k = 0; k < 4; k++) if (r[k] != (c ? 7 : s[k])) return 2;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A 128-bit division of two values joined from their words, its quotient split again, as `lir::pairs` gives
// an operation without a word form (`hi << 64 | lo`, `trunc(q >> 64)`): each join stores its two words and the
// high word loads from the quotient's memory (`lv::FOLD_PAIR`), no shift by the constant 64 (arm64 LSLV,
// LSRV; x86-64 SHL, SHR or SHLD by cl). The quotients and remainders of the C driver's values.
@test
fn joined_words_divide_without_shifts() {
    let lir = M"(lir ptr 8
sym @divmod2 fn global
fn @divmod2
  sig (ptr, i64, i64, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64, v3: i64, v4: i64):
  v5 = wconst.i128 0x40, 0x0
  v6 = zext.i128 v1
  v7 = zext.i128 v2
  v8 = shl.i128 v7, v5
  v9 = or.i128 v8, v6
  v10 = zext.i128 v3
  v11 = zext.i128 v4
  v12 = shl.i128 v11, v5
  v13 = or.i128 v12, v10
  v14 = udiv.i128 v9, v13
  v15 = trunc.i64 v14
  v16 = lshr.i128 v14, v5
  v17 = trunc.i64 v16
  v18 = urem.i128 v9, v13
  v19 = trunc.i64 v18
  v20 = lshr.i128 v18, v5
  v21 = trunc.i64 v20
  store v15, v0 align 3
  store v17, v0+8 align 3
  store v19, v0+16 align 3
  store v21, v0+24 align 3
  ret
)";
    let mut a = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a),
        "the arm64 object",
    );
    assert_eq(elf_text_count(&a, 0xFFE0F800, 0x9AC02000), 0); // LSLV, LSRV
    let mut x = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x),
        "the x86-64 object",
    );
    let (at, size) = elf_text(&x);
    let mut by_cl: u32 = 0;
    for k in at..at + size - 2 {
        // REX.W D3 /4 or /5 (SHL, SHR by cl); 0F A5 and AD (SHLD, SHRD by cl).
        by_cl += ((x[k] & 0xF8) == 0x48 && x[k + 1] == 0xD3 && (x[k + 2] >> 3 & 6) == 4 || x[k] == 0x0F && (x[k + 1] == 0xA5 || x[k + 1] == 0xAD)) as u32;
    }
    assert_eq(by_cl, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    // Microsoft x64 code divides through the runtime's `__sc_<name>`, which the driver defines.
    let drv = M"(#include <stdint.h>
#ifdef _WIN32
typedef unsigned __int128 u128;
void __sc_udivti3(u128 *o, const u128 *a, const u128 *b) { *o = *a / *b; }
void __sc_umodti3(u128 *o, const u128 *a, const u128 *b) { *o = *a % *b; }
#endif
void divmod2(uint64_t *, uint64_t, uint64_t, uint64_t, uint64_t);
int main(void) {
  static const uint64_t ws[] = {0, 1, 3, 0x7FFFFFFFFFFFFFFFull, 0x8000000000000000ull, 0xFFFFFFFFFFFFFFFFull, 0x123456789ABCDEFull};
  for (int i = 0; i < 7 * 7 * 7 * 7; i++) {
    uint64_t al = ws[i % 7], ah = ws[i / 7 % 7], bl = ws[i / 49 % 7], bh = ws[i / 343];
    if (bl == 0 && bh == 0) continue;
    unsigned __int128 a = (unsigned __int128)ah << 64 | al, b = (unsigned __int128)bh << 64 | bl, q = a / b, r = a % b;
    uint64_t o[4];
    divmod2(o, al, ah, bl, bh);
    if (o[0] != (uint64_t)q || o[1] != (uint64_t)(q >> 64) || o[2] != (uint64_t)r || o[3] != (uint64_t)(r >> 64)) return 1;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Fills, copies and overlapping moves of run-time sizes (`memset`, `memcpy`, `memcpy` with MEM_OVERLAP):
// the C routines on arm64 and x86-64, the bulk memory forms on wasm32 (`memory.fill`, `memory.copy`).
// Right before a return, with sibling calls, the routine is one (no `BL` on arm64), but for a copy out of
// the frame (`stage`), which the epilogue would free first.
@test
fn memory_operations_of_run_time_sizes_run() {
    let lir = M"(lir ptr 8
sym @fill fn global
sym @copy fn global
sym @move fn global
sym @stage fn global
fn @fill
  sig (ptr, i8, i64) -> void
b0(v0: ptr, v1: i8, v2: i64):
  memset v0, v1, v2
  ret
fn @copy
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  memcpy v0, v1, v2
  ret
fn @move
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  memcpy.overlap v0, v1, v2
  ret
fn @stage
  sig (ptr, i64) -> void
  slot s0 size 64 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i8 9
  v4 = iconst.i64 64
  memset v2, v3, v4
  memcpy v0, v2, v1
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), TAIL, &mut obj),
        "the arm64 object",
    );
    assert_eq(elf_text_count(&obj, 0xFC000000, 0x94000000), 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void fill(uint8_t *, int8_t, int64_t);
void copy(uint8_t *, const uint8_t *, int64_t);
void move(uint8_t *, const uint8_t *, int64_t);
void stage(uint8_t *, int64_t);
int main(void) {
  for (int64_t n = 0; n < 40; n++) {
    uint8_t a[64], b[64], c[64];
    for (int k = 0; k < 64; k++) { a[k] = (uint8_t)k; b[k] = (uint8_t)(200 - k); }
    memcpy(c, a, 64);
    fill(a + 3, (int8_t)0x5A, n);
    for (int k = 0; k < 64; k++) if (a[k] != (k >= 3 && k < 3 + n ? 0x5A : (uint8_t)k)) return 1;
    copy(b + 1, c + 2, n);
    for (int k = 0; k < 64; k++) if (b[k] != (k >= 1 && k < 1 + n ? (uint8_t)(k + 1) : (uint8_t)(200 - k))) return 2;
    move(c + 5, c + 1, n);
    for (int k = 0; k < 64; k++) if (c[k] != (k >= 5 && k < 5 + n ? (uint8_t)(k - 4) : (uint8_t)k)) return 3;
    memset(a, 0, 64);
    stage(a, n);
    for (int k = 0; k < 64; k++) if (a[k] != (k < n ? 9 : 0)) return 4;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_native_with(lir, drv, TAIL), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// How many 32-bit words of the `.text` section of ELF object `o` have bits `mask` equal to `want`.
const fn elf_text_count(o: &Vector<u8>, mask: u32, want: u32) u32 {
    let shoff = le_at(o, 0x28, 8) as usize;
    let shsize = le_at(o, 0x3A, 2) as usize;
    let strs = le_at(o, shoff + le_at(o, 0x3E, 2) as usize * shsize + 0x18, 8) as usize;
    let mut n: u32 = 0;
    for k in 0..le_at(o, 0x3C, 2) as usize {
        let sh = shoff + k * shsize;
        let name = strs + le_at(o, sh, 4) as usize;
        if !(o[name] == b'.' && o[name + 1] == b't' && o[name + 2] == b'e' && o[name + 3] == b'x' && o[name + 4] == b't' && o[name + 5] == 0) {
            continue;
        }
        let off = le_at(o, sh + 0x18, 8) as usize;
        for w in 0..le_at(o, sh + 0x20, 8) as usize / 4 {
            n += ((le_at(o, off + w * 4, 4) as u32 & mask) == want) as u32;
        }
    }
    return n;
}

// The file offset and size of the `.text` section of ELF object `o`.
const fn elf_text(o: &Vector<u8>) (usize, usize) {
    let shoff = le_at(o, 0x28, 8) as usize;
    let shsize = le_at(o, 0x3A, 2) as usize;
    let strs = le_at(o, shoff + le_at(o, 0x3E, 2) as usize * shsize + 0x18, 8) as usize;
    for k in 0..le_at(o, 0x3C, 2) as usize {
        let sh = shoff + k * shsize;
        let name = strs + le_at(o, sh, 4) as usize;
        if o[name] == b'.' && o[name + 1] == b't' && o[name + 2] == b'e' && o[name + 3] == b'x' && o[name + 4] == b't' && o[name + 5] == 0 {
            return (le_at(o, sh + 0x18, 8) as usize, le_at(o, sh + 0x20, 8) as usize);
        }
    }
    return (0, 0);
}

// The relocations of the read-only data of ELF object `o` (`.rela.rodata`): how many, and how many of them
// name a section symbol.
const fn elf_rodata_rels(o: &Vector<u8>) (u32, u32) {
    let shoff = le_at(o, 0x28, 8) as usize;
    let shsize = le_at(o, 0x3A, 2) as usize;
    let strs = le_at(o, shoff + le_at(o, 0x3E, 2) as usize * shsize + 0x18, 8) as usize;
    let want = ".rela.rodata";
    let mut n: u32 = 0;
    let mut secs: u32 = 0;
    for k in 0..le_at(o, 0x3C, 2) as usize {
        let sh = shoff + k * shsize;
        let name = strs + le_at(o, sh, 4) as usize;
        let mut same = o[name + want.len()] == 0;
        for c in 0..want.len() {
            same = same && o[name + c] == want.byte_at(c);
        }
        if !same {
            continue;
        }
        let symtab = shoff + le_at(o, sh + 0x28, 4) as usize * shsize;
        let syms = le_at(o, symtab + 0x18, 8) as usize;
        let off = le_at(o, sh + 0x18, 8) as usize;
        for r in 0..le_at(o, sh + 0x20, 8) as usize / 24 {
            let y = (le_at(o, off + r * 24 + 8, 8) >> 32) as usize;
            n += 1;
            secs += ((o[syms + y * 24 + 4] & 0xF) == 3) as u32;
        }
    }
    return (n, secs);
}

// The `n`-byte little-endian integer at `o[at..]`.
const fn le_at(o: &Vector<u8>, at: usize, n: usize) u64 {
    let mut v: u64 = 0;
    for k in 0..n {
        v |= o[at + k] as u64 << (8 * k) as u64;
    }
    return v;
}

// Loops whose exit passes a value the back edge passes on too (a swap: Euclid's remainders, Fibonacci
// pairs), ending on a register test or on flags: one edge's moves among the other's run before the branch
// (arm64 `homes_free`), the test's register kept.
@test
fn loops_ending_on_a_swap_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @gcd fn global
sym @fibm fn global
fn @gcd
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b2(v0), b1(v0, v1)
b1(v4: i32, v5: i32):
  v6 = urem.i32 v4, v5
  v7 = icmp.eq v6, v2
  br v7, b2(v5), b1(v5, v6)
b2(v8: i32):
  ret v8
fn @fibm
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v3, v0)
b1(v4: i64, v5: i64, v6: i64):
  v7 = add.i64 v4, v5
  v8 = urem.i64 v7, v1
  v9 = sub.i64 v6, v3
  v10 = icmp.ult v9, v3
  br v10, b2(v5), b1(v5, v8, v9)
b2(v11: i64):
  ret v11
)";
    let drv = "#include <stdint.h>\nuint32_t gcd(uint32_t, uint32_t);\nuint64_t fibm(uint64_t, uint64_t);\nint main(void) {\n  for (uint32_t a = 0; a < 60; a++)\n    for (uint32_t b = 0; b < 60; b++) {\n      uint32_t x = a, y = b;\n      while (y != 0) { uint32_t r = x % y; x = y; y = r; }\n      if (gcd(a, b) != x) return 1;\n    }\n  for (uint64_t n = 1; n < 40; n++) {\n    uint64_t p = 0, q = 1, k = n;\n    for (;;) { uint64_t s = (p + q) % 1000003; k--; if (k < 1) break; p = q; q = s; }\n    if (fibm(n, 1000003) != q) return 2;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A masked vector access `vmem_masked` runs in general registers takes five temporaries and three operands:
// a leaf body with one keeps ten of x0..x15 for temporaries (arm64 `plan_homes`), not six, so a loop that
// keeps sixteen integers across a `compress_store` compiles.
@test
fn a_masked_access_in_a_leaf_keeps_its_temporaries() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, i64, ptr) -> i64
  slot s0 size 16 align 3
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = slotaddr s0
  store v2, v3 align 3
  store v1, v3+8 align 3
  v4 = iconst.i64 0
  jmp b1(v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4)
b1(v5: i64, v6: i64, v7: i64, v8: i64, v9: i64, v10: i64, v11: i64, v12: i64, v13: i64, v14: i64, v15: i64, v16: i64, v17: i64, v18: i64, v19: i64, v20: i64):
  v21 = load.v16f32 v0 align 2
  v22 = trunc.i16 v6
  v23 = vop.compress_store.s.i64 (v3, v5, v22, v21)
  v24 = add.i64 v5, v23
  v25 = add.i64 v6, v5
  v26 = add.i64 v7, v6
  v27 = add.i64 v8, v7
  v28 = add.i64 v9, v8
  v29 = add.i64 v10, v9
  v30 = add.i64 v11, v10
  v31 = add.i64 v12, v11
  v32 = add.i64 v13, v12
  v33 = add.i64 v14, v13
  v34 = add.i64 v15, v14
  v35 = add.i64 v16, v15
  v36 = add.i64 v17, v16
  v37 = add.i64 v18, v17
  v38 = add.i64 v19, v18
  v39 = add.i64 v20, v19
  v40 = icmp.ult v24, v1
  br v40, b1(v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39), b2
b2:
  v41 = add.i64 v5, v6
  v42 = add.i64 v41, v7
  v43 = add.i64 v42, v8
  v44 = add.i64 v43, v9
  v45 = add.i64 v44, v10
  v46 = add.i64 v45, v11
  v47 = add.i64 v46, v12
  v48 = add.i64 v47, v13
  v49 = add.i64 v48, v14
  v50 = add.i64 v49, v15
  v51 = add.i64 v50, v16
  v52 = add.i64 v51, v17
  v53 = add.i64 v52, v18
  v54 = add.i64 v53, v19
  v55 = add.i64 v54, v20
  ret v55
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
}

// A value a loop's entry edge passes that no block the loop reaches reads takes the same register as the
// loop's parameter (`lv::Live::assign`; arm64), its early return laid out before the loop
// (`early_returns`): `@gcd`'s `a`, which that return reads, is the loop's first parameter in x0, so only the
// loop's two moves stay (no copy on the entry or the exit). It gives the C results.
@test
fn loop_parameters_take_the_registers_of_values_dead_in_the_loop() {
    let lir = M"(lir ptr 8
sym @gcd fn global
fn @gcd
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b3, b1(v0, v1)
b1(v4: i32, v5: i32):
  v6 = urem.i32 v4, v5
  v7 = icmp.eq v6, v2
  br v7, b2(v5), b1(v5, v6)
b2(v8: i32):
  ret v8
b3:
  ret v0
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    // Register copies (`mov`: ORR with the zero register, either width).
    assert_eq(elf_text_count(&obj, 0x7FE0FFE0, 0x2A0003E0), 2);
    let drv = "#include <stdint.h>\nuint32_t gcd(uint32_t, uint32_t);\nint main(void) {\n  for (uint32_t a = 0; a < 40; a++)\n    for (uint32_t b = 0; b < 40; b++) {\n      uint32_t x = a, y = b;\n      while (y != 0) { uint32_t r = x % y; x = y; y = r; }\n      if (gcd(a, b) != x) return 1;\n    }\n  return 0;\n}\n";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// An edge that passes only constants past a loop has its moves in a stub at the first place no block falls
// into (`lv::Live::late`); a block with no code falls into the next, so that is not such a place: `b27`,
// whose arguments already sit in `b1`'s parameter registers (`lv::Live::assign`), has none after
// loop `b14` ends with a jump. The stub of `b0`'s edge to `b27` went between them and jumped to itself
// (arm64: a `b` one word back, to its move). It gives the C results.
@test
fn late_edge_stubs_skip_blocks_without_code() {
    let lir = M"(lir ptr 8
sym @sv fn global
sym @sift fn global
sym @oops fn global
sym @tick fn global
sym @cancel fn global
sym @slot data global
sym @msg data global
fn @sv
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (ptr, i64, i8) -> void
  ref p0 24 noalias
  owned p0 0
  bool p2
  slot s0 size 16 align 3
b0(v0: ptr, v1: i64, v2: i8):
  v3 = iconst.i32 0
  v4 = iconst.i32 2048
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i32 1
  v8 = slotaddr s0
  v9 = symaddr @msg
  v10 = iconst.i64 33
  v11 = load.i64 v0+8 align 3 tbaa 4
  v12 = sub.i64 v11, v1
  v13 = lshr.i64 v12, v6
  v14 = icmp.ne v13, v5
  br v14, b14(v4, v13), b27(v4)
b1(v15: i64, v16: i32):
  v17 = icmp.ugt v15, v6
  br v17, b3, b2
b2:
  ret
b3:
  v18 = sub.i32 v16, v7
  v19 = icmp.eq v18, v3
  br v19, b23, b24(v18, v3)
b4:
  v20 = sub.i64 v15, v6
  v21 = add.i64 v1, v20
  v22 = load.i64 v0+8 align 3 tbaa 4
  v23 = icmp.ult v1, v21
  v24 = select.i64 v23, v21, v1
  v25 = icmp.ule v22, v24
  br v25, b6, b5
b5:
  v26 = load.ptr v0 align 3 tbaa 8
  v27 = ptradd v26, v1 * 8
  v28 = load.i64 v27 align 3 tbaa 4
  v29 = ptradd v26, v21 * 8
  v30 = load.i64 v29 align 3 tbaa 4
  store v30, v27 align 3 tbaa 4
  store v28, v29 align 3 tbaa 4
  call @sift(v0, v1, v5, v20, v2) : (ptr, i64, i64, i64, i8) -> void
  jmp b1(v20, v77)
b6: unlikely
  store v9, v8 align 3
  store v10, v8+8 align 3
  call @oops(v8) : (l0) -> void
  unreachable
b7:
  v31 = iconst.ptr 0
  v32 = symaddr @slot
  v33 = load.ptr v32 align 3 tbaa 8
  v34 = icmp.ne v33, v31
  br v34, b8, b10
b8:
  v35 = load.i32 v33+32 align 2 tbaa 3
  v36 = icmp.ne v35, v3
  v37 = select.ptr v36, v31, v33
  v38 = icmp.eq v37, v31
  br v38, b10, b9
b9:
  store v3, v37+316 align 2 tbaa 3
  v39 = load.i32 v37+304 align 2 tbaa 3
  v40 = add.i32 v39, v7
  store v40, v37+304 align 2 tbaa 3
  jmp b10
b10:
  v41 = symaddr @slot
  v42 = load.ptr v41 align 3 tbaa 8
  v43 = icmp.ne v42, v31
  br v43, b11, b13
b11:
  v44 = load.i32 v42+32 align 2 tbaa 3
  v45 = icmp.ne v44, v3
  v46 = select.ptr v45, v31, v42
  v47 = icmp.eq v46, v31
  br v47, b13, b12
b12:
  v48 = load.i32 v46+304 align 2 tbaa 3
  v49 = sub.i32 v48, v7
  store v49, v46+304 align 2 tbaa 3
  store v7, v46+316 align 2 tbaa 3
  ret
b13:
  ret
b14(v50: i32, v51: i64):
  v52 = sub.i32 v50, v7
  v53 = icmp.eq v52, v3
  br v53, b25, b26(v52, v3)
b15:
  v54 = sub.i64 v51, v6
  call @sift(v0, v1, v54, v12, v2) : (ptr, i64, i64, i64, i8) -> void
  v55 = icmp.ne v54, v5
  br v55, b14(v82, v54), b27(v82)
b16:
  v56 = iconst.ptr 0
  v57 = symaddr @slot
  v58 = load.ptr v57 align 3 tbaa 8
  v59 = icmp.ne v58, v56
  br v59, b17, b19
b17:
  v60 = load.i32 v58+32 align 2 tbaa 3
  v61 = icmp.ne v60, v3
  v62 = select.ptr v61, v56, v58
  v63 = icmp.eq v62, v56
  br v63, b19, b18
b18:
  store v3, v62+316 align 2 tbaa 3
  v64 = load.i32 v62+304 align 2 tbaa 3
  v65 = add.i32 v64, v7
  store v65, v62+304 align 2 tbaa 3
  jmp b19
b19:
  v66 = symaddr @slot
  v67 = load.ptr v66 align 3 tbaa 8
  v68 = icmp.ne v67, v56
  br v68, b20, b22
b20:
  v69 = load.i32 v67+32 align 2 tbaa 3
  v70 = icmp.ne v69, v3
  v71 = select.ptr v70, v56, v67
  v72 = icmp.eq v71, v56
  br v72, b22, b21
b21:
  v73 = load.i32 v71+304 align 2 tbaa 3
  v74 = sub.i32 v73, v7
  store v74, v71+304 align 2 tbaa 3
  store v7, v71+316 align 2 tbaa 3
  ret
b22:
  ret
b23: unlikely
  v75 = call.i32 @tick() : () -> i32
  v76 = call.i32 @cancel() : () -> i32
  jmp b24(v75, v76)
b24(v77: i32, v78: i32):
  v79 = icmp.eq v78, v7
  br v79, b7, b4
b25: unlikely
  v80 = call.i32 @tick() : () -> i32
  v81 = call.i32 @cancel() : () -> i32
  jmp b26(v80, v81)
b26(v82: i32, v83: i32):
  v84 = icmp.eq v83, v7
  br v84, b16, b15
b27(v85: i32):
  jmp b1(v12, v85)
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    assert_eq(elf_text_count(&obj, 0xFFFFFFFF, 0x17FFFFFF), 0);
    let drv = "#include <stdint.h>\n#include <stdlib.h>\nstruct V { int64_t *p; uint64_t n; };\nstruct M { const void *s; int64_t n; };\nvoid sv(struct V *, uint64_t, uint8_t);\nvoid *slot = 0;\nchar msg[33];\nstatic uint64_t l[64], c;\nvoid sift(struct V *v, uint64_t f, uint64_t k, uint64_t n, uint8_t u) { l[c++] = k * 1000 + n + f * 100000 + u * 10000000; }\nvoid oops(struct M m) { exit(3); }\nint tick(void) { return 2048; }\nint cancel(void) { return 0; }\nint main(void) {\n  static int64_t a[40], w[40];\n  for (uint64_t len = 0; len < 40; len++)\n    for (uint64_t f = 0; f <= len && f < 3; f++) {\n      struct V v = {a, len};\n      for (uint64_t i = 0; i < len; i++) a[i] = w[i] = (int64_t)(i * 7 % 13);\n      c = 0;\n      sv(&v, f, (uint8_t)(len & 1));\n      uint64_t n = len - f, q = 0, x = f * 100000 + (len & 1) * 10000000;\n      for (uint64_t k = n / 2; k > 0; k--, q++)\n        if (l[q] != (k - 1) * 1000 + n + x) return 1;\n      for (uint64_t e = n; e > 1; e--, q++) {\n        int64_t s = w[f]; w[f] = w[f + e - 1]; w[f + e - 1] = s;\n        if (l[q] != e - 1 + x) return 2;\n      }\n      if (c != q) return 4;\n      for (uint64_t i = 0; i < len; i++)\n        if (a[i] != w[i]) return 5;\n    }\n  return 0;\n}\n";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// The late edges' stubs go at the first place no block falls into, and a far conditional branch's test
// (arm64, retried with every conditional branch over a `b`) jumps past that `b` to the next block: that is
// such a place. `b2`'s bit test to `b4`, 40 KB away past `b3`, makes the retry; the stub of `b0`'s late edge
// into `b2` went between the `b` and `b3`, so an odd count re-entered `b2` with 4.
@test
fn late_edge_stubs_skip_far_branch_landings() {
    let mut lir = String::from_str(
        "lir ptr 8\nsym @f fn global\nfn @f\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 0\n  v3 = iconst.i64 1\n  v4 = iconst.i64 4\n  v5 = icmp.ne v1, v2\n  br v5, b1(v2), b2(v4)\nb1(v6: i64):\n  v7 = add.i64 v6, v3\n  v8 = icmp.ult v7, v0\n  br v8, b1(v7), b2(v7)\nb2(v9: i64):\n  v10 = and.i64 v9, v3\n  v11 = icmp.ne v10, v2\n  br v11, b3, b4(v9)\nb3:\n  v12 = add.i64 v9, v3\n",
    );
    for k in 0..9999u32 {
        lir.format_into("  v{} = add.i64 v{}, v3\n", 13 + k, 12 + k);
    }
    lir.push_str("  jmp b4(v10011)\nb4(v10012: i64):\n  ret v10012\n");
    if cli::has_cc() {
        assert_eq(
            run_native(
                &lir,
                "long long f(long long, long long);\nint main(void) {\n  if (f(5, 1) != 10005) return 1;\n  if (f(4, 1) != 4) return 2;\n  if (f(9, 0) != 4) return 3;\n  return 0;\n}\n",
            ),
            0,
        );
    }
}

// A branch on an `and` of two comparisons whose second operand lives in memory across a call, its false
// edge the next block: the jump after the first comparison does not take that block, which keeps the
// registers the second comparison leaves (x86-64 `branch_conj`).
@test
fn a_conjunction_past_a_call_runs() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @opq fn global
sym @conj fn global
fn @conj
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = mul.i64 v0, v2
  v4 = add.i64 v3, v1
  v5 = iconst.i64 4
  v6 = mul.i64 v0, v5
  v7 = add.i64 v6, v1
  v8 = iconst.i64 7
  v9 = mul.i64 v0, v8
  v10 = add.i64 v9, v1
  v11 = iconst.i64 10
  v12 = mul.i64 v0, v11
  v13 = add.i64 v12, v1
  v14 = iconst.i64 13
  v15 = mul.i64 v0, v14
  v16 = add.i64 v15, v1
  v17 = iconst.i64 16
  v18 = mul.i64 v0, v17
  v19 = add.i64 v18, v1
  v20 = iconst.i64 19
  v21 = mul.i64 v0, v20
  v22 = add.i64 v21, v1
  v23 = iconst.i64 22
  v24 = mul.i64 v0, v23
  v25 = add.i64 v24, v1
  v26 = iconst.i64 25
  v27 = mul.i64 v0, v26
  v28 = add.i64 v27, v1
  v29 = iconst.i64 28
  v30 = mul.i64 v0, v29
  v31 = add.i64 v30, v1
  v32 = iconst.i64 31
  v33 = mul.i64 v0, v32
  v34 = add.i64 v33, v1
  v35 = iconst.i64 34
  v36 = mul.i64 v0, v35
  v37 = add.i64 v36, v1
  v38 = iconst.i64 37
  v39 = mul.i64 v0, v38
  v40 = add.i64 v39, v1
  v41 = iconst.i64 40
  v42 = mul.i64 v0, v41
  v43 = add.i64 v42, v1
  call @opq() : () -> void
  v44 = iconst.i64 12
  v45 = icmp.eq v0, v44
  v46 = icmp.eq v43, v44
  v47 = and.i8 v45, v46
  br v47, b2, b1
b1:
  v48 = add.i64 v4, v7
  v49 = add.i64 v48, v10
  v50 = add.i64 v49, v13
  v51 = add.i64 v50, v16
  v52 = add.i64 v51, v19
  v53 = add.i64 v52, v22
  v54 = add.i64 v53, v25
  v55 = add.i64 v54, v28
  v56 = add.i64 v55, v31
  v57 = add.i64 v56, v34
  v58 = add.i64 v57, v37
  v59 = add.i64 v58, v40
  v60 = add.i64 v59, v43
  ret v60
b2:
  v61 = iconst.i64 77
  ret v61
)";
    let drv = "#include <stdint.h>\nvoid opq(void) {}\nint64_t conj(int64_t, int64_t);\nint main(void) {\n  static const int64_t c[14] = {1, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 34, 37, 40};\n  for (int64_t a = 10; a < 14; a++)\n    for (int64_t b = -60; b < 60; b++) {\n      int64_t s = 0, last = 0;\n      for (int k = 0; k < 14; k++) { last = a * c[k] + b; s += last; }\n      int64_t want = a == 12 && last == 12 ? 77 : s;\n      if (conj(a, b) != want) return 1;\n    }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Leading zero counts of 16 and 8 bits, every value (x86-64: the zero-extended operand's highest set bit
// against the width's, the width for 0).
@test
fn narrow_leading_zero_counts_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @lz16 fn global
sym @lz8 fn global
fn @lz16
  sig (i16) -> i32
b0(v0: i16):
  v1 = clz.i16 v0
  v2 = zext.i32 v1
  ret v2
fn @lz8
  sig (i8) -> i8
b0(v0: i8):
  v1 = clz.i8 v0
  ret v1
)";
    let drv = "#include <stdint.h>\nuint32_t lz16(uint16_t);\nuint8_t lz8(uint8_t);\nint main(void) {\n  for (uint32_t x = 0; x < 65536; x++) {\n    uint32_t n = 16;\n    for (uint32_t y = x; y != 0; y >>= 1) n--;\n    if (lz16((uint16_t)x) != n) return 1;\n    if (x < 256 && lz8((uint8_t)x) != (uint8_t)(n - 8)) return 2;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Bit counts of 64, 32, 16 and 8 bits with the processor's count instruction (x86-64 `popcnt`, the
// narrow operands zero-extended) and without it.
@test
fn bit_counts_with_and_without_popcnt_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @p64 fn global\nsym @p32 fn global\nsym @p16 fn global\nsym @p8 fn global\nfn @p64\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = popcnt.i64 v0\n  ret v1\nfn @p32\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = popcnt.i32 v0\n  ret v1\nfn @p16\n  sig (i16) -> i16\nb0(v0: i16):\n  v1 = popcnt.i16 v0\n  ret v1\nfn @p8\n  sig (i8) -> i8\nb0(v0: i8):\n  v1 = popcnt.i8 v0\n  ret v1\n";
    let drv = "#include <stdint.h>\nuint64_t p64(uint64_t);\nuint32_t p32(uint32_t);\nuint16_t p16(uint16_t);\nuint8_t p8(uint8_t);\nint main(void) {\n  uint64_t s = 0x9E3779B97F4A7C15u;\n  for (int i = 0; i < 1000; i++) {\n    s ^= s << 13;\n    s ^= s >> 7;\n    s ^= s << 17;\n    if (p64(s) != (uint64_t)__builtin_popcountll(s)) return 1;\n    if (p32((uint32_t)s) != (uint32_t)__builtin_popcount((uint32_t)s)) return 2;\n    if (p16((uint16_t)s) != (uint16_t)__builtin_popcount((uint16_t)s)) return 3;\n    if (p8((uint8_t)s) != (uint8_t)__builtin_popcount((uint8_t)s)) return 4;\n  }\n  if (p64(UINT64_MAX) != 64 || p64(0) != 0 || p32(UINT32_MAX) != 32 || p16(0xFFFF) != 16 || p8(0xFF) != 8) return 5;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_popcnt(lir, drv), 0);
}

// The PINSRD and PINSRQ (66, a REX with W, 0F 3A 22) in x86-64 code `obj`.
const fn pinsr_counts(obj: &Vector<u8>) (u32, u32) {
    let mut d: u32 = 0;
    let mut q: u32 = 0;
    for k in 2..obj.len() - 2 {
        if obj[k] != 0x0F || obj[k + 1] != 0x3A || obj[k + 2] != 0x22 {
            continue;
        }
        let rex = (obj[k - 1] & 0xF0) == 0x40;
        let w = rex && (obj[k - 1] & 0x08) != 0;
        let p = if rex {
            obj[k - 2]
        } else {
            obj[k - 1]
        };
        d += (p == 0x66 && !w) as u32;
        q += (p == 0x66 && w) as u32;
    }
    return (d, q);
}

// x86-64 inserts a 4- or 8-byte integer lane into an xmm register with SSE4.1 (PINSRD, PINSRQ: 66 [REX]
// 0F 3A 22), not through memory; without SSE4.1 through memory (no 0F 3A 22). Both run the same.
@test
fn x86_inserts_integer_lanes_with_sse41() {
    let lir = "lir ptr 8\nsym @ins4 fn global\nsym @ins2 fn global\nfn @ins4\n  sig (ptr, ptr, i32, i32) -> void\nb0(v0: ptr, v1: ptr, v2: i32, v3: i32):\n  v4 = load.v4i32 v0 align 0\n  v5 = vinsert.1.v4i32 v4, v2\n  v6 = vinsert.3.v4i32 v5, v3\n  v7 = add.v4i32 v6, v4\n  store v7, v1 align 0\n  ret\nfn @ins2\n  sig (ptr, ptr, i64) -> void\nb0(v0: ptr, v1: ptr, v2: i64):\n  v3 = load.v2i64 v0 align 0\n  v4 = vinsert.1.v2i64 v3, v2\n  v5 = add.v2i64 v4, v3\n  store v5, v1 align 0\n  ret\n";
    let drv = "#include <stdint.h>\nvoid ins4(const uint32_t *, uint32_t *, uint32_t, uint32_t);\nvoid ins2(const uint64_t *, uint64_t *, uint64_t);\nint main(void) {\n  uint32_t a[4] = {1, 2, 3, 0x80000004u}, r[4];\n  ins4(a, r, 10, 0x7FFFFFFFu);\n  if (r[0] != 2 || r[1] != 12 || r[2] != 6 || r[3] != 0x00000003u) return 1;\n  uint64_t b[2] = {5, 0x8000000000000006u}, q[2];\n  ins2(b, q, 0x7FFFFFFFFFFFFFFFu);\n  if (q[0] != 10 || q[1] != 0x0000000000000005u) return 2;\n  return 0;\n}\n";
    let x64 = tgt::axis_index("x86_64", true);
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), x64, SSE41, &mut obj), "the SSE4.1 object");
    let (dw, qw) = pinsr_counts(&obj);
    assert(dw == 2 && qw == 1, format("PINSRD, PINSRQ: {} {}", dw, qw).as_str());
    let mut base = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut base), "the SSE2 object");
    let (bd, bq) = pinsr_counts(&base);
    assert(bd + bq == 0, "no PINSR without SSE4.1");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_sse41(lir, drv), 0);
}

// A branch on two comparisons (`branch_conj`) whose edge passes more values than x86-64 has registers,
// in a loop: the first comparison's operand takes a register of an edge argument (stored first, as a
// plain branch's would), not none of the locked ones.
@test
fn a_branch_on_two_comparisons_passing_many_values_compiles_on_x86() {
    let lir = M"(lir ptr 8
sym @wide fn global
fn @wide
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 32
  v4 = iconst.i64 8
  v5 = iconst.i64 77
  v6 = iconst.i64 1
  jmp b1(v1)
b1(v7: i64):
  v8 = load.i64 v0+0 align 0
  v9 = load.i64 v0+8 align 0
  v10 = load.i64 v0+16 align 0
  v11 = load.i64 v0+24 align 0
  v12 = load.i64 v0+32 align 0
  v13 = load.i64 v0+40 align 0
  v14 = load.i64 v0+48 align 0
  v15 = load.i64 v0+56 align 0
  v16 = load.i64 v0+64 align 0
  v17 = trunc.i32 v16
  v18 = lshr.i64 v16, v3
  v19 = trunc.i32 v18
  v20 = trunc.i8 v8
  v21 = lshr.i64 v8, v4
  v22 = trunc.i16 v21
  v23 = trunc.i32 v14
  v24 = trunc.i32 v15
  v25 = zext.i64 v17
  v26 = zext.i64 v19
  v27 = shl.i64 v26, v3
  v28 = or.i64 v25, v27
  v29 = icmp.eq v7, v2
  v30 = icmp.eq v28, v5
  v31 = and.i8 v29, v30
  br v31, b2, b3(v8, v9, v10, v11, v12, v13, v14, v15, v17, v19, v20, v22, v23, v24, v9, v10, v11, v12, v13, v17, v19, v19)
b2:
  v32 = add.i64 v7, v6
  v33 = icmp.ult v32, v5
  br v33, b1(v32), b3(v8, v9, v10, v11, v12, v13, v14, v15, v17, v19, v20, v22, v23, v24, v9, v10, v11, v12, v13, v17, v19, v19)
b3(v34: i64, v35: i64, v36: i64, v37: i64, v38: i64, v39: i64, v40: i64, v41: i64, v42: i32, v43: i32, v44: i8, v45: i16, v46: i32, v47: i32, v48: i64, v49: i64, v50: i64, v51: i64, v52: i64, v53: i32, v54: i32, v55: i32):
  v56 = add.i64 v34, v35
  v57 = add.i64 v56, v36
  v58 = add.i64 v57, v37
  v59 = add.i64 v58, v38
  v60 = add.i64 v59, v39
  v61 = add.i64 v60, v40
  v62 = add.i64 v61, v41
  v63 = zext.i64 v42
  v64 = add.i64 v62, v63
  v65 = zext.i64 v43
  v66 = add.i64 v64, v65
  v67 = zext.i64 v44
  v68 = add.i64 v66, v67
  v69 = zext.i64 v45
  v70 = add.i64 v68, v69
  v71 = zext.i64 v46
  v72 = add.i64 v70, v71
  v73 = zext.i64 v47
  v74 = add.i64 v72, v73
  v75 = add.i64 v74, v48
  v76 = add.i64 v75, v49
  v77 = add.i64 v76, v50
  v78 = add.i64 v77, v51
  v79 = add.i64 v78, v52
  v80 = zext.i64 v53
  v81 = add.i64 v79, v80
  v82 = zext.i64 v54
  v83 = add.i64 v81, v82
  v84 = zext.i64 v55
  v85 = add.i64 v83, v84
  ret v85
)";
    let drv = "#include <stdint.h>\nint64_t wide(const uint64_t *, int64_t, int64_t);\nstatic uint64_t want(const uint64_t *m) {\n  uint64_t lo = (uint32_t)m[8], hi = (uint32_t)(m[8] >> 32), s = 0;\n  for (int q = 0; q < 8; q++) s += m[q];\n  for (int q = 1; q < 6; q++) s += m[q];\n  return s + 2 * lo + 3 * hi + (uint8_t)m[0] + (uint16_t)(m[0] >> 8) + (uint32_t)m[6] + (uint32_t)m[7];\n}\nint main(void) {\n  uint64_t m[9] = {0x8123456789ABCDEFu, 2, 3, 0xFFFFFFFFFFFFFFF0u, 5, 6, 0x1FFFFFFFFu, 8, 77};\n  if ((uint64_t)wide(m, 3, 3) != want(m)) return 1;\n  if ((uint64_t)wide(m, 3, 4) != want(m)) return 2;\n  m[8] = 0x500000004Du;\n  if ((uint64_t)wide(m, 9, 9) != want(m)) return 3;\n  return 0;\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
}

// The C library's exact rounding, absolute value, minimum and maximum of f64 and f32, which arm64 expands
// in place of the call (`frintm`, `frintp`, `frinta`, `frintz`, `fabs`, `fminnm`, `fmaxnm`) and x86-64 too
// (SSE2's `andpd`, `minsd`, `maxsd`; SSE4.1's `roundsd`, `blendvpd`), equal the library's on signed zeros, halves, the
// last fraction below one half, infinities and NaN (a minimum or maximum of two zeros may be either).
@test
fn libm_rounding_minimum_and_maximum_calls_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @floor fn global\nsym @t_floor fn global\nsym @floorf fn global\nsym @t_floorf fn global\nsym @ceil fn global\nsym @t_ceil fn global\nsym @ceilf fn global\nsym @t_ceilf fn global\nsym @round fn global\nsym @t_round fn global\nsym @roundf fn global\nsym @t_roundf fn global\nsym @trunc fn global\nsym @t_trunc fn global\nsym @truncf fn global\nsym @t_truncf fn global\nsym @fabs fn global\nsym @t_fabs fn global\nsym @fabsf fn global\nsym @t_fabsf fn global\nsym @fmin fn global\nsym @t_fmin fn global\nsym @fminf fn global\nsym @t_fminf fn global\nsym @fmax fn global\nsym @t_fmax fn global\nsym @fmaxf fn global\nsym @t_fmaxf fn global\nfn @t_floor\n  sig (f64) -> f64\nb0(v0: f64):\n  v1 = call.f64 @floor(v0) : (f64) -> f64\n  ret v1\nfn @t_floorf\n  sig (f32) -> f32\nb0(v0: f32):\n  v1 = call.f32 @floorf(v0) : (f32) -> f32\n  ret v1\nfn @t_ceil\n  sig (f64) -> f64\nb0(v0: f64):\n  v1 = call.f64 @ceil(v0) : (f64) -> f64\n  ret v1\nfn @t_ceilf\n  sig (f32) -> f32\nb0(v0: f32):\n  v1 = call.f32 @ceilf(v0) : (f32) -> f32\n  ret v1\nfn @t_round\n  sig (f64) -> f64\nb0(v0: f64):\n  v1 = call.f64 @round(v0) : (f64) -> f64\n  ret v1\nfn @t_roundf\n  sig (f32) -> f32\nb0(v0: f32):\n  v1 = call.f32 @roundf(v0) : (f32) -> f32\n  ret v1\nfn @t_trunc\n  sig (f64) -> f64\nb0(v0: f64):\n  v1 = call.f64 @trunc(v0) : (f64) -> f64\n  ret v1\nfn @t_truncf\n  sig (f32) -> f32\nb0(v0: f32):\n  v1 = call.f32 @truncf(v0) : (f32) -> f32\n  ret v1\nfn @t_fabs\n  sig (f64) -> f64\nb0(v0: f64):\n  v1 = call.f64 @fabs(v0) : (f64) -> f64\n  ret v1\nfn @t_fabsf\n  sig (f32) -> f32\nb0(v0: f32):\n  v1 = call.f32 @fabsf(v0) : (f32) -> f32\n  ret v1\nfn @t_fmin\n  sig (f64, f64) -> f64\nb0(v0: f64, v1: f64):\n  v2 = call.f64 @fmin(v0, v1) : (f64, f64) -> f64\n  ret v2\nfn @t_fminf\n  sig (f32, f32) -> f32\nb0(v0: f32, v1: f32):\n  v2 = call.f32 @fminf(v0, v1) : (f32, f32) -> f32\n  ret v2\nfn @t_fmax\n  sig (f64, f64) -> f64\nb0(v0: f64, v1: f64):\n  v2 = call.f64 @fmax(v0, v1) : (f64, f64) -> f64\n  ret v2\nfn @t_fmaxf\n  sig (f32, f32) -> f32\nb0(v0: f32, v1: f32):\n  v2 = call.f32 @fmaxf(v0, v1) : (f32, f32) -> f32\n  ret v2\n";
    let drv = "#include <math.h>\n#include <string.h>\n#include <stdint.h>\ndouble t_floor(double);\nfloat t_floorf(float);\ndouble t_ceil(double);\nfloat t_ceilf(float);\ndouble t_round(double);\nfloat t_roundf(float);\ndouble t_trunc(double);\nfloat t_truncf(float);\ndouble t_fabs(double);\nfloat t_fabsf(float);\ndouble t_fmin(double, double);\nfloat t_fminf(float, float);\ndouble t_fmax(double, double);\nfloat t_fmaxf(float, float);\nstatic int same64(double x, double y) { uint64_t a, b; memcpy(&a, &x, 8); memcpy(&b, &y, 8); return a == b || (x != x && y != y) || (x == 0 && y == 0); }\nstatic int same32(float x, float y) { uint32_t a, b; memcpy(&a, &x, 4); memcpy(&b, &y, 4); return a == b || (x != x && y != y) || (x == 0 && y == 0); }\nstatic int bits64(double x, double y) { uint64_t a, b; memcpy(&a, &x, 8); memcpy(&b, &y, 8); return a == b || (x != x && y != y); }\nstatic int bits32(float x, float y) { uint32_t a, b; memcpy(&a, &x, 4); memcpy(&b, &y, 4); return a == b || (x != x && y != y); }\nint main(void) {\n  double v[14] = {0.0, -0.0, 0.5, -0.5, 1.5, -1.5, 2.5, -2.5, 0.49999999999999994, 4503599627370497.0, 1e300, -INFINITY, NAN, -3.75};\n  for (int i = 0; i < 14; i++) {\n    double x = v[i];\n    float f = (float)x;\n    if (!bits64(t_floor(x), floor(x))) return 1;\n    if (!bits32(t_floorf(f), floorf(f))) return 2;\n    if (!bits64(t_ceil(x), ceil(x))) return 3;\n    if (!bits32(t_ceilf(f), ceilf(f))) return 4;\n    if (!bits64(t_round(x), round(x))) return 5;\n    if (!bits32(t_roundf(f), roundf(f))) return 6;\n    if (!bits64(t_trunc(x), trunc(x))) return 7;\n    if (!bits32(t_truncf(f), truncf(f))) return 8;\n    if (!bits64(t_fabs(x), fabs(x))) return 9;\n    if (!bits32(t_fabsf(f), fabsf(f))) return 10;\n    for (int j = 0; j < 14; j++) {\n      double y = v[j];\n      float g = (float)y;\n      if (!same64(t_fmin(x, y), fmin(x, y))) return 11;\n      if (!same32(t_fminf(f, g), fminf(f, g))) return 12;\n      if (!same64(t_fmax(x, y), fmax(x, y))) return 13;\n      if (!same32(t_fmaxf(f, g), fmaxf(f, g))) return 14;\n    }\n  }\n  return 0;\n}\n";
    // SSE4.1's `fmin` and `fmax` (`fminf`, `fmaxf`) blend the NaN's mask in xmm0: BLENDVPS, BLENDVPD.
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), SSE41, &mut obj),
        "the SSE4.1 object",
    );
    let bps: [u8; 4] = [0x66, 0x0F, 0x38, 0x14];
    let bpd: [u8; 4] = [0x66, 0x0F, 0x38, 0x15];
    assert(holds(&obj, bps[0..4]) && holds(&obj, bpd[0..4]), "the blends");
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_sse41(lir, drv), 0);
}

// The float lane operations the loop vectorizer makes of C's calls (`vop.abs`, `floor`, `ceil`, `trunc`,
// `min.num`, `max.num`, `fma`) equal the library's lane by lane through signed zeros, halves, infinities,
// subnormals and quiet and signaling NaNs; a minimum or maximum of a vector in one register equals the
// scalar call's bits (x86-64: the packed forms of its expansion; arm64: FMINNM and FMAXNM). x86-64
// computes them in registers with SSE2 and SSE4.1, AVX2 and FMA3, AVX-512.
@test
fn float_lane_operations_run() {
    let mut lir = String::from_str(
        "lir ptr 8\nsym @fminf fn global\nsym @fmaxf fn global\nsym @fmin fn global\nsym @fmax fn global\n",
    );
    let tys: [str; 6] = ["v4f32", "v8f32", "v16f32", "v2f64", "v4f64", "v8f64"];
    let nbs: [u32; 6] = [16, 32, 64, 16, 32, 64];
    // The bodies of vectors of at most 32 bytes, which x86-64 holds in registers with AVX2.
    let mut regs = String::from_str("lir ptr 8\n");
    for q in 0..6usize {
        let t = tys[q];
        let mut one = String::new();
        one.format_into(
            "sym @v_{} fn global\nfn @v_{}\n  sig (ptr, ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):\n  v4 = load.{} v0 align 0\n  v5 = load.{} v1 align 0\n  v6 = load.{} v2 align 0\n  v7 = vop.abs.{} (v4)\n  v8 = vop.floor.{} (v4)\n  v9 = vop.ceil.{} (v4)\n  v10 = vop.trunc.{} (v4)\n  v11 = vop.min.num.{} (v4, v5)\n  v12 = vop.max.num.{} (v4, v5)\n  v13 = vop.fma.{} (v4, v5, v6)\n",
            t,
            t,
            t,
            t,
            t,
            t,
            t,
            t,
            t,
            t,
            t,
            t,
        );
        for k in 0..7u32 {
            one.format_into("  store v{}, v3+{} align 0\n", 7 + k, k * nbs[q]);
        }
        one.push_str("  ret\n");
        lir.push_str(&one);
        if nbs[q] <= 32 {
            regs.push_str(&one);
        }
    }
    let names: [str; 4] = ["fminf", "fmaxf", "fmin", "fmax"];
    for q in 0..4usize {
        let ft = if q < 2 {
            "f32"
        } else {
            "f64"
        };
        lir.format_into(
            "sym @s{} fn global\nfn @s{}\n  sig ({}, {}) -> {}\nb0(v0: {}, v1: {}):\n  v2 = call.{} @{}(v0, v1) : ({}, {}) -> {}\n  ret v2\n",
            names[q].slice(1, names[q].len()),
            names[q].slice(1, names[q].len()),
            ft,
            ft,
            ft,
            ft,
            ft,
            ft,
            names[q],
            ft,
            ft,
            ft,
        );
    }
    // x86-64's objects: ROUNDPS and ROUNDPD with SSE4.1, a packed unordered comparison (CMPPS 3, of C's
    // `fmin` and `fmax`) whose mask BLENDVPS and BLENDVPD take, and with AVX2 and FMA3 VBLENDVPS and
    // VBLENDVPD and no call of `fma` or `fmaf`.
    let x64 = tgt::axis_index("x86_64", true);
    let mut obj = Vector::<u8>::new();
    assert(object_of(&regs, tgt::axis_index("linux", false), x64, SSE41, &mut obj), "the x86-64 object");
    let mut rps = false;
    let mut rpd = false;
    let mut unord = false;
    let mut bps = false;
    let mut bpd = false;
    for x in 2..obj.len() - 4 {
        // 66, maybe a REX prefix, 0F 38 14 or 15.
        let o66 = obj[x - 1] == 0x66 || (obj[x - 1] & 0xF0) == 0x40 && obj[x - 2] == 0x66;
        bps = bps || o66 && obj[x] == 0x0F && obj[x + 1] == 0x38 && obj[x + 2] == 0x14;
        bpd = bpd || o66 && obj[x] == 0x0F && obj[x + 1] == 0x38 && obj[x + 2] == 0x15;
        rps = rps || obj[x] == 0x0F && obj[x + 1] == 0x3A && obj[x + 2] == 0x08;
        rpd = rpd || obj[x] == 0x0F && obj[x + 1] == 0x3A && obj[x + 2] == 0x09;
        // The byte before the opcode or its REX prefix: not F3 or F2 (CMPSS, CMPSD).
        let pre = if (obj[x - 1] & 0xF0) == 0x40 {
            obj[x - 2]
        } else {
            obj[x - 1]
        };
        unord = unord || pre != 0xF3 && pre != 0xF2 && obj[x] == 0x0F && obj[x + 1] == 0xC2 && obj[x + 3] == 0x03;
    }
    assert(rps && rpd && unord && bps && bpd, "packed roundings, comparisons and blends");
    let mut wide = Vector::<u8>::new();
    assert(object_of(&regs, tgt::axis_index("linux", false), x64, SSE41 | WIDE | FMA, &mut wide), "the AVX2 object");
    let mut calls = false;
    let mut vbps = false;
    let mut vbpd = false;
    for x in 0..wide.len() - 5 {
        // VEX's three-byte form (C4), the 0F3A map.
        let v3 = wide[x] == 0xC4 && (wide[x + 1] & 0x1F) == 3;
        vbps = vbps || v3 && wide[x + 3] == 0x4A;
        vbpd = vbpd || v3 && wide[x + 3] == 0x4B;
        calls = calls || wide[x] == b'f' && wide[x + 1] == b'm' && wide[x + 2] == b'a' && (wide[x + 3] == 0 || wide[x + 3] == b'f' && wide[x + 4] == 0);
    }
    assert(!calls && vbps && vbpd, "a fused multiply-add in registers calls nothing; the blends");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <math.h>
#include <string.h>
#include <stdint.h>
typedef void (*lanes_fn)(const void *, const void *, const void *, void *);
void v_v4f32(const void *, const void *, const void *, void *);
void v_v8f32(const void *, const void *, const void *, void *);
void v_v16f32(const void *, const void *, const void *, void *);
void v_v2f64(const void *, const void *, const void *, void *);
void v_v4f64(const void *, const void *, const void *, void *);
void v_v8f64(const void *, const void *, const void *, void *);
float sminf(float, float);
float smaxf(float, float);
double smin(double, double);
double smax(double, double);
static const uint32_t F[16] = {0x00000000u, 0x80000000u, 0x3F000000u, 0xBF000000u, 0x40200000u, 0xC0200000u, 0x3EFFFFFFu, 0x4B000001u, 0x7F800000u, 0xFF800000u, 0x7FC00000u, 0x7FA00000u, 0xFFC00001u, 0x00000001u, 0xC0700000u, 0x3FC00000u};
static const uint64_t D[16] = {0x0u, 0x8000000000000000u, 0x3FE0000000000000u, 0xBFE0000000000000u, 0x4004000000000000u, 0xC004000000000000u, 0x3FDFFFFFFFFFFFFFu, 0x4330000000000001u, 0x7FF0000000000000u, 0xFFF0000000000000u, 0x7FF8000000000000u, 0x7FF4000000000000u, 0xFFF8000000000001u, 0x1u, 0xC00E000000000000u, 0x3FF8000000000000u};
static int nan32(uint32_t x) { return (x & 0x7FFFFFFFu) > 0x7F800000u; }
static int nan64(uint64_t x) { return (x & 0x7FFFFFFFFFFFFFFFu) > 0x7FF0000000000000u; }
static uint32_t b32(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static uint64_t b64(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static float f32v(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }
static double f64v(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
/* Lanes of `n` floats; a minimum or maximum equals the scalar call's bits (`exact`), else a NaN may be any. */
static int check32(lanes_fn f, int n, int exact) {
  uint32_t a[16], b[16], c[16], o[7 * 16];
  for (int r = 0; r < 256; r++) {
    for (int k = 0; k < n; k++) { a[k] = F[(r + k) % 16]; b[k] = F[(r / 16 + k) % 16]; c[k] = F[(r * 7 + k) % 16]; }
    f(a, b, c, o);
    for (int k = 0; k < n; k++) {
      float x = f32v(a[k]), y = f32v(b[k]), z = f32v(c[k]);
      uint32_t lo = b32(sminf(x, y)), hi = b32(smaxf(x, y)), m = b32(fmaf(x, y, z));
      if (o[k] != b32(fabsf(x)) && !(nan32(o[k]) && nan32(a[k]))) return 1;
      if (o[n + k] != b32(floorf(x)) && !(nan32(o[n + k]) && nan32(a[k]))) return 2;
      if (o[2 * n + k] != b32(ceilf(x)) && !(nan32(o[2 * n + k]) && nan32(a[k]))) return 3;
      if (o[3 * n + k] != b32(truncf(x)) && !(nan32(o[3 * n + k]) && nan32(a[k]))) return 4;
      if (o[4 * n + k] != lo && (exact || !(nan32(o[4 * n + k]) && nan32(lo)))) return 5;
      if (o[5 * n + k] != hi && (exact || !(nan32(o[5 * n + k]) && nan32(hi)))) return 6;
      if (o[6 * n + k] != m && !(nan32(o[6 * n + k]) && nan32(m))) return 7;
    }
  }
  return 0;
}
static int check64(lanes_fn f, int n, int exact) {
  uint64_t a[8], b[8], c[8], o[7 * 8];
  for (int r = 0; r < 256; r++) {
    for (int k = 0; k < n; k++) { a[k] = D[(r + k) % 16]; b[k] = D[(r / 16 + k) % 16]; c[k] = D[(r * 7 + k) % 16]; }
    f(a, b, c, o);
    for (int k = 0; k < n; k++) {
      double x = f64v(a[k]), y = f64v(b[k]), z = f64v(c[k]);
      uint64_t lo = b64(smin(x, y)), hi = b64(smax(x, y)), m = b64(fma(x, y, z));
      if (o[k] != b64(fabs(x)) && !(nan64(o[k]) && nan64(a[k]))) return 1;
      if (o[n + k] != b64(floor(x)) && !(nan64(o[n + k]) && nan64(a[k]))) return 2;
      if (o[2 * n + k] != b64(ceil(x)) && !(nan64(o[2 * n + k]) && nan64(a[k]))) return 3;
      if (o[3 * n + k] != b64(trunc(x)) && !(nan64(o[3 * n + k]) && nan64(a[k]))) return 4;
      if (o[4 * n + k] != lo && (exact || !(nan64(o[4 * n + k]) && nan64(lo)))) return 5;
      if (o[5 * n + k] != hi && (exact || !(nan64(o[5 * n + k]) && nan64(hi)))) return 6;
      if (o[6 * n + k] != m && !(nan64(o[6 * n + k]) && nan64(m))) return 7;
    }
  }
  return 0;
}
/* wasm32's `fminf` is C code (musl's), which gives the second of two NaNs. */
#ifdef __wasm__
#define EXACT 0
#else
#define EXACT 1
#endif
int main(void) {
  int e;
  if ((e = check32(v_v4f32, 4, EXACT)) != 0) return e;
  if ((e = check64(v_v2f64, 2, EXACT)) != 0) return 10 + e;
  if ((e = check32(v_v8f32, 8, 0)) != 0) return 20 + e;
  if ((e = check64(v_v4f64, 4, 0)) != 0) return 30 + e;
  if ((e = check32(v_v16f32, 16, 0)) != 0) return 40 + e;
  if ((e = check64(v_v8f64, 8, 0)) != 0) return 50 + e;
  return 0;
}
)";
    assert_eq(run_native(&lir, drv), 0);
    assert_eq(run_sse41(&lir, drv), 0);
    assert_eq(run_fma(&lir, drv), 0);
    assert_eq(run_zmm(&lir, drv), 0);
    assert_eq(run_wasm(&lir, drv), 0);
}

// Vector extensions to lanes twice as wide, zero and sign (x86-64: SSE2's unpacking, SSE4.1's `pmovzx`
// and `pmovsx`).
@test
fn vector_extensions_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @vext fn global
fn @vext
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8i8 v0 align 0
  v3 = zext.v8i16 v2
  v4 = sext.v8i16 v2
  store v3, v1+0 align 0
  store v4, v1+16 align 0
  v5 = load.v4i16 v0 align 0
  v6 = zext.v4i32 v5
  v7 = sext.v4i32 v5
  store v6, v1+32 align 0
  store v7, v1+48 align 0
  v8 = load.v2i32 v0 align 0
  v9 = zext.v2i64 v8
  v10 = sext.v2i64 v8
  store v9, v1+64 align 0
  store v10, v1+80 align 0
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid vext(const void *, void *);\n#define T(N, S, U, WS, WU, at) { S s[N]; U u[N]; WS ws[N]; WU wu[N]; memcpy(s, a, sizeof s); memcpy(u, a, sizeof u); memcpy(wu, o + at, sizeof wu); memcpy(ws, o + at + 16, sizeof ws); for (int i = 0; i < N; i++) { if (wu[i] != (WU)u[i]) return at / 32 * 2 + 1; if (ws[i] != (WS)s[i]) return at / 32 * 2 + 2; } }\nint main(void) {\n  unsigned char a[8], o[96];\n  for (int k = 0; k < 4; k++) {\n    for (int i = 0; i < 8; i++) a[i] = (unsigned char)(i * 89 + k * 61 + 200);\n    vext(a, o);\n    T(8, int8_t, uint8_t, int16_t, uint16_t, 0) T(4, int16_t, uint16_t, int32_t, uint32_t, 32) T(2, int32_t, uint32_t, int64_t, uint64_t, 64)\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_sse41(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A select of floats of one width on a comparison of floats of the other: the comparison's own width
// compares (on x86-64 a branch on the flags, not a mask of the select's width).
@test
fn float_selects_on_comparisons_of_the_other_width_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @s32on64 fn global\nsym @s64on32 fn global\nfn @s32on64\n  sig (f64, f64, f32, f32) -> f32\nb0(v0: f64, v1: f64, v2: f32, v3: f32):\n  v4 = fcmp.olt v0, v1\n  v5 = select.f32 v4, v2, v3\n  ret v5\nfn @s64on32\n  sig (f32, f32, f64, f64) -> f64\nb0(v0: f32, v1: f32, v2: f64, v3: f64):\n  v4 = fcmp.oge v0, v1\n  v5 = select.f64 v4, v2, v3\n  ret v5\n";
    let drv = "#include <math.h>\nfloat s32on64(double, double, float, float);\ndouble s64on32(float, float, double, double);\nint main(void) {\n  double v[5] = {0.0, -1.5, 2.0, 1e300, NAN};\n  for (int i = 0; i < 5; i++)\n    for (int j = 0; j < 5; j++) {\n      double a = v[i], b = v[j];\n      if (s32on64(a, b, 1.25f, -3.5f) != (a < b ? 1.25f : -3.5f)) return 1;\n      float fa = (float)a, fb = (float)b;\n      if (s64on32(fa, fb, 1e200, -2e-200) != (fa >= fb ? 1e200 : -2e-200)) return 2;\n    }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A select of the lesser or greater of two floats by `<` or `>`, either side first, in 64 and 32 bits
// (x86-64 `mins`, `maxs`: their unordered and equal cases give the second operand, as the select does),
// on NaN, infinities and signed zeros.
@test
fn float_minimum_and_maximum_selects_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @m_olt_ab_f64 fn global\nsym @m_olt_ba_f64 fn global\nsym @m_ogt_ab_f64 fn global\nsym @m_ogt_ba_f64 fn global\nsym @m_olt_ab_f32 fn global\nsym @m_olt_ba_f32 fn global\nsym @m_ogt_ab_f32 fn global\nsym @m_ogt_ba_f32 fn global\nfn @m_olt_ab_f64\n  sig (f64, f64) -> f64\nb0(v0: f64, v1: f64):\n  v2 = fcmp.olt v0, v1\n  v3 = select.f64 v2, v0, v1\n  ret v3\nfn @m_olt_ba_f64\n  sig (f64, f64) -> f64\nb0(v0: f64, v1: f64):\n  v2 = fcmp.olt v0, v1\n  v3 = select.f64 v2, v1, v0\n  ret v3\nfn @m_ogt_ab_f64\n  sig (f64, f64) -> f64\nb0(v0: f64, v1: f64):\n  v2 = fcmp.ogt v0, v1\n  v3 = select.f64 v2, v0, v1\n  ret v3\nfn @m_ogt_ba_f64\n  sig (f64, f64) -> f64\nb0(v0: f64, v1: f64):\n  v2 = fcmp.ogt v0, v1\n  v3 = select.f64 v2, v1, v0\n  ret v3\nfn @m_olt_ab_f32\n  sig (f32, f32) -> f32\nb0(v0: f32, v1: f32):\n  v2 = fcmp.olt v0, v1\n  v3 = select.f32 v2, v0, v1\n  ret v3\nfn @m_olt_ba_f32\n  sig (f32, f32) -> f32\nb0(v0: f32, v1: f32):\n  v2 = fcmp.olt v0, v1\n  v3 = select.f32 v2, v1, v0\n  ret v3\nfn @m_ogt_ab_f32\n  sig (f32, f32) -> f32\nb0(v0: f32, v1: f32):\n  v2 = fcmp.ogt v0, v1\n  v3 = select.f32 v2, v0, v1\n  ret v3\nfn @m_ogt_ba_f32\n  sig (f32, f32) -> f32\nb0(v0: f32, v1: f32):\n  v2 = fcmp.ogt v0, v1\n  v3 = select.f32 v2, v1, v0\n  ret v3\n";
    let drv = "#include <math.h>\n#include <string.h>\n#include <stdint.h>\ndouble m_olt_ab_f64(double, double);\ndouble m_olt_ba_f64(double, double);\ndouble m_ogt_ab_f64(double, double);\ndouble m_ogt_ba_f64(double, double);\nfloat m_olt_ab_f32(float, float);\nfloat m_olt_ba_f32(float, float);\nfloat m_ogt_ab_f32(float, float);\nfloat m_ogt_ba_f32(float, float);\nstatic int same64(double x, double y) { uint64_t a, b; memcpy(&a, &x, 8); memcpy(&b, &y, 8); return a == b || (x != x && y != y); }\nstatic int same32(float x, float y) { uint32_t a, b; memcpy(&a, &x, 4); memcpy(&b, &y, 4); return a == b || (x != x && y != y); }\nint main(void) {\n  double v[7] = {0.0, -0.0, 1.0, -2.5, 1e300, -INFINITY, NAN};\n  for (int i = 0; i < 7; i++)\n    for (int j = 0; j < 7; j++) {\n      double a = v[i], b = v[j];\n      float fa = (float)a, fb = (float)b;\n      if (!same64(m_olt_ab_f64(a, b), a < b ? a : b)) return 1;\n      if (!same64(m_olt_ba_f64(a, b), a < b ? b : a)) return 2;\n      if (!same64(m_ogt_ab_f64(a, b), a > b ? a : b)) return 3;\n      if (!same64(m_ogt_ba_f64(a, b), a > b ? b : a)) return 4;\n      if (!same32(m_olt_ab_f32(fa, fb), fa < fb ? fa : fb)) return 5;\n      if (!same32(m_olt_ba_f32(fa, fb), fa < fb ? fb : fa)) return 6;\n      if (!same32(m_ogt_ab_f32(fa, fb), fa > fb ? fa : fb)) return 7;\n      if (!same32(m_ogt_ba_f32(fa, fb), fa > fb ? fb : fa)) return 8;\n    }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A select of a value and that value plus 1 on an unsigned order comparison, the increment on either
// side, in 32 and 64 bits, a constant compared first (x86-64 `cmp` then `adc 0` or `sbb -1`), or on
// another comparison, of bytes or signed (x86-64 `setcc` into a zeroed register, then `add`); the bit
// length `width - clz(x)` (x86-64 `bsr`, `add 1`, `cmove` for 0); comparison values (x86-64 `xor` of the
// register before the compare, `setcc` after).
@test
fn carry_selects_bit_lengths_and_comparison_values_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @c_ult_t32 fn global\nsym @c_ult_t64 fn global\nsym @c_ult_f32 fn global\nsym @c_ult_f64 fn global\nsym @c_ugt_t32 fn global\nsym @c_ugt_t64 fn global\nsym @c_ugt_f32 fn global\nsym @c_ugt_f64 fn global\nsym @c_ule_t32 fn global\nsym @c_ule_t64 fn global\nsym @c_ule_f32 fn global\nsym @c_ule_f64 fn global\nsym @c_uge_t32 fn global\nsym @c_uge_t64 fn global\nsym @c_uge_f32 fn global\nsym @c_uge_f64 fn global\nsym @c_imm fn global\nsym @c_eq8 fn global\nsym @c_slt_f32 fn global\nsym @blen32 fn global\nsym @blen64 fn global\nsym @cmpv fn global\nfn @c_ult_t32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.ult v0, v1\n  v6 = select.i32 v5, v4, v2\n  ret v6\nfn @c_ult_t64\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.ult v0, v1\n  v6 = select.i64 v5, v4, v2\n  ret v6\nfn @c_ult_f32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.ult v0, v1\n  v6 = select.i32 v5, v2, v4\n  ret v6\nfn @c_ult_f64\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.ult v0, v1\n  v6 = select.i64 v5, v2, v4\n  ret v6\nfn @c_ugt_t32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.ugt v0, v1\n  v6 = select.i32 v5, v4, v2\n  ret v6\nfn @c_ugt_t64\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.ugt v0, v1\n  v6 = select.i64 v5, v4, v2\n  ret v6\nfn @c_ugt_f32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.ugt v0, v1\n  v6 = select.i32 v5, v2, v4\n  ret v6\nfn @c_ugt_f64\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.ugt v0, v1\n  v6 = select.i64 v5, v2, v4\n  ret v6\nfn @c_ule_t32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.ule v0, v1\n  v6 = select.i32 v5, v4, v2\n  ret v6\nfn @c_ule_t64\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.ule v0, v1\n  v6 = select.i64 v5, v4, v2\n  ret v6\nfn @c_ule_f32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.ule v0, v1\n  v6 = select.i32 v5, v2, v4\n  ret v6\nfn @c_ule_f64\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.ule v0, v1\n  v6 = select.i64 v5, v2, v4\n  ret v6\nfn @c_uge_t32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.uge v0, v1\n  v6 = select.i32 v5, v4, v2\n  ret v6\nfn @c_uge_t64\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.uge v0, v1\n  v6 = select.i64 v5, v4, v2\n  ret v6\nfn @c_uge_f32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.uge v0, v1\n  v6 = select.i32 v5, v2, v4\n  ret v6\nfn @c_uge_f64\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.uge v0, v1\n  v6 = select.i64 v5, v2, v4\n  ret v6\nfn @c_imm\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 1\n  v3 = add.i32 v1, v2\n  v4 = iconst.i32 100\n  v5 = icmp.ugt v4, v0\n  v6 = select.i32 v5, v3, v1\n  ret v6\nfn @c_eq8\n  sig (i8, i8, i64) -> i64\nb0(v0: i8, v1: i8, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.eq v0, v1\n  v6 = select.i64 v5, v4, v2\n  ret v6\nfn @c_slt_f32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.slt v0, v1\n  v6 = select.i32 v5, v2, v4\n  ret v6\nfn @blen32\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = clz.i32 v0\n  v2 = iconst.i32 32\n  v3 = sub.i32 v2, v1\n  ret v3\nfn @blen64\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = clz.i64 v0\n  v2 = iconst.i64 64\n  v3 = sub.i64 v2, v1\n  ret v3\nfn @cmpv\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = icmp.slt v0, v1\n  v3 = zext.i32 v2\n  v4 = icmp.eq v0, v1\n  v5 = zext.i32 v4\n  v6 = add.i32 v3, v5\n  v7 = icmp.ne v6, v0\n  v8 = zext.i32 v7\n  v9 = add.i32 v6, v8\n  ret v9\n";
    let drv = "#include <stdint.h>\nuint32_t c_ult_t32(uint32_t, uint32_t, uint32_t);\nuint64_t c_ult_t64(uint64_t, uint64_t, uint64_t);\nuint32_t c_ult_f32(uint32_t, uint32_t, uint32_t);\nuint64_t c_ult_f64(uint64_t, uint64_t, uint64_t);\nuint32_t c_ugt_t32(uint32_t, uint32_t, uint32_t);\nuint64_t c_ugt_t64(uint64_t, uint64_t, uint64_t);\nuint32_t c_ugt_f32(uint32_t, uint32_t, uint32_t);\nuint64_t c_ugt_f64(uint64_t, uint64_t, uint64_t);\nuint32_t c_ule_t32(uint32_t, uint32_t, uint32_t);\nuint64_t c_ule_t64(uint64_t, uint64_t, uint64_t);\nuint32_t c_ule_f32(uint32_t, uint32_t, uint32_t);\nuint64_t c_ule_f64(uint64_t, uint64_t, uint64_t);\nuint32_t c_uge_t32(uint32_t, uint32_t, uint32_t);\nuint64_t c_uge_t64(uint64_t, uint64_t, uint64_t);\nuint32_t c_uge_f32(uint32_t, uint32_t, uint32_t);\nuint64_t c_uge_f64(uint64_t, uint64_t, uint64_t);\nuint32_t c_imm(uint32_t, uint32_t);\nuint64_t c_eq8(uint8_t, uint8_t, uint64_t);\nuint32_t c_slt_f32(int32_t, int32_t, uint32_t);\nuint32_t blen32(uint32_t);\nuint64_t blen64(uint64_t);\nint32_t cmpv(int32_t, int32_t);\nint main(void) {\n  uint64_t vs[7] = {0, 1, 2, 99, 100, 0xFFFFFFFFu, UINT64_MAX};\n  for (int i = 0; i < 7; i++)\n    for (int j = 0; j < 7; j++) {\n      uint64_t a = vs[i], b = vs[j], c = vs[(i + j) % 7];\n      uint32_t a32 = (uint32_t)a, b32 = (uint32_t)b, c32 = (uint32_t)c;\n      if (c_ult_t32(a32, b32, c32) != ((a32 < b32) ? (uint32_t)(c32 + 1) : c32)) return 1;\n      if (c_ult_t64(a, b, c) != ((a < b) ? c + 1 : c)) return 2;\n      if (c_ult_f32(a32, b32, c32) != ((a32 < b32) ? c32 : (uint32_t)(c32 + 1))) return 3;\n      if (c_ult_f64(a, b, c) != ((a < b) ? c : c + 1)) return 4;\n      if (c_ugt_t32(a32, b32, c32) != ((a32 > b32) ? (uint32_t)(c32 + 1) : c32)) return 5;\n      if (c_ugt_t64(a, b, c) != ((a > b) ? c + 1 : c)) return 6;\n      if (c_ugt_f32(a32, b32, c32) != ((a32 > b32) ? c32 : (uint32_t)(c32 + 1))) return 7;\n      if (c_ugt_f64(a, b, c) != ((a > b) ? c : c + 1)) return 8;\n      if (c_ule_t32(a32, b32, c32) != ((a32 <= b32) ? (uint32_t)(c32 + 1) : c32)) return 9;\n      if (c_ule_t64(a, b, c) != ((a <= b) ? c + 1 : c)) return 10;\n      if (c_ule_f32(a32, b32, c32) != ((a32 <= b32) ? c32 : (uint32_t)(c32 + 1))) return 11;\n      if (c_ule_f64(a, b, c) != ((a <= b) ? c : c + 1)) return 12;\n      if (c_uge_t32(a32, b32, c32) != ((a32 >= b32) ? (uint32_t)(c32 + 1) : c32)) return 13;\n      if (c_uge_t64(a, b, c) != ((a >= b) ? c + 1 : c)) return 14;\n      if (c_uge_f32(a32, b32, c32) != ((a32 >= b32) ? c32 : (uint32_t)(c32 + 1))) return 15;\n      if (c_uge_f64(a, b, c) != ((a >= b) ? c : c + 1)) return 16;\n      if (c_imm(a32, c32) != (100u > a32 ? c32 + 1 : c32)) return 17;\n      if (c_eq8((uint8_t)a, (uint8_t)b, c) != ((uint8_t)a == (uint8_t)b ? c + 1 : c)) return 21;\n      if (c_slt_f32((int32_t)a32, (int32_t)b32, c32) != ((int32_t)a32 < (int32_t)b32 ? c32 : c32 + 1)) return 22;\n      if (blen32(a32) != (a32 ? 32 - __builtin_clz(a32) : 0)) return 18;\n      if (blen64(a) != (a ? 64 - __builtin_clzll(a) : 0)) return 19;\n      int32_t x = (int32_t)a32, y = (int32_t)b32;\n      int32_t s = (x < y) + (x == y);\n      if (cmpv(x, y) != s + (s != x)) return 20;\n    }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Products of 32-bit lanes in a register, wrapping, of signed and unsigned values, a square and operands
// a load gives: x86-64 SSE2 has no such product (`pmuludq` pairs, through the vector scratch registers
// the operands leave), AVX2 `vpmulld`.
@test
fn products_of_32_bit_lanes_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @mul4 fn global
fn @mul4
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4i32 v0 align 2
  v4 = load.v4i32 v1 align 2
  v5 = mul.v4i32 v3, v4
  v6 = mul.v4i32 v5, v3
  v7 = mul.v4i32 v6, v6
  v8 = load.v4i32 v1 align 2
  v9 = mul.v4i32 v8, v7
  store v9, v2 align 2
  ret
)";
    let drv = "#include <stdint.h>\nvoid mul4(const uint32_t *, const uint32_t *, uint32_t *);\nint main(void) {\n  uint32_t a[4] = {3, 0xFFFFFFFFu, 0x80000001u, 123456789u};\n  uint32_t b[4] = {7, 0xFFFFFFFEu, 0x7FFFFFFFu, 987654321u};\n  uint32_t d[4];\n  mul4(a, b, d);\n  for (int k = 0; k < 4; k++) {\n    uint32_t e = a[k] * b[k] * a[k];\n    if (d[k] != b[k] * (e * e)) return k + 1;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A wasm32 switch whose compares read a loaded value one after another while a case's block writes the
// value's local (it holds the merge block's parameter there): the value stays in its local
// (`wasmgen::stack_values`, `ctl_at`), for the compares past that case's `if`. Every case gives its result.
@test
fn a_wasm_switch_keeps_its_value_past_a_cases_write() {
    let lir = M"(lir ptr 8
sym @code fn global
fn @code
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = iconst.i32 3
  switch v1 [0 -> b2, 9 -> b1(v2), 10 -> b1(v3), -3 -> b1(v4)] else b3
b1(v5: i32):
  ret v5
b2:
  v6 = load.i32 v0+4 align 2
  jmp b1(v6)
b3:
  v7 = load.i32 v0+4 align 2
  v8 = add.i32 v7, v7
  jmp b1(v8)
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let drv = M"(#include <stdint.h>
int32_t code(const int32_t *);
int main(void) {
  int32_t p[5][2] = {{0, 5}, {9, 0}, {10, 0}, {-3, 0}, {7, 4}};
  int32_t want[5] = {5, 1, 2, 3, 8};
  for (int k = 0; k < 5; k++) {
    if (code(p[k]) != want[k]) return 1 + k;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32 values whose one reader comes later in their block and reads them in the order they were made stay
// on the operand stack (`wasmgen::stack_order`): `inord`'s two shifts feed its difference with no local
// (local.get 0, i32.const 24, i32.shr_u, local.get 0, i32.const 8, i32.shl, i32.sub, end); `rev` reads
// them the other way, so the first one made goes through its local. `comm`'s sum reads them the other way
// too, but a sum reads either first: both stay (i32.shl, local.get 0, i32.const 24, i32.shr_u, i32.add).
// `shm`'s count masked to 31 is the shift's own (`lv::FOLD_SHAMT`: its body local.get 0, local.get 1, i32.shl).
// `qeq` compares two loads, then writes the second's local again inside an `if`: both stay on the stack, the
// second's write a `local.tee`. All give the C results.
@test
fn values_read_in_order_stay_on_the_wasm_stack() {
    let lir = M"(lir ptr 8
sym @inord fn global
sym @rev fn global
sym @twice fn global
sym @comm fn global
sym @shm fn global
sym @qeq fn global
fn @inord
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 24
  v2 = lshr.i32 v0, v1
  v3 = iconst.i32 8
  v4 = shl.i32 v0, v3
  v5 = sub.i32 v2, v4
  ret v5
fn @rev
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 24
  v2 = lshr.i32 v0, v1
  v3 = iconst.i32 8
  v4 = shl.i32 v0, v3
  v5 = sub.i32 v4, v2
  ret v5
fn @twice
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 24
  v2 = lshr.i32 v0, v1
  v3 = iconst.i32 8
  v4 = shl.i32 v0, v3
  v5 = sub.i32 v2, v4
  v6 = mul.i32 v5, v2
  ret v6
fn @comm
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 8
  v2 = shl.i32 v0, v1
  v3 = iconst.i32 24
  v4 = lshr.i32 v0, v3
  v5 = add.i32 v4, v2
  ret v5
fn @shm
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 31
  v3 = and.i32 v1, v2
  v4 = shl.i32 v0, v3
  ret v4
fn @qeq
  sig (ptr, ptr) -> i8
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v0 align 2
  v3 = load.i32 v1 align 2
  v4 = icmp.eq v2, v3
  br v4, b1, b4
b1:
  v5 = load.i32 v0+4 align 2
  v6 = load.i32 v1+4 align 2
  v7 = icmp.eq v5, v6
  br v7, b2, b3(v7)
b2:
  v8 = load.i32 v0+8 align 2
  v9 = load.i32 v1+8 align 2
  v10 = icmp.eq v8, v9
  ret v10
b3(v11: i8):
  ret v11
b4:
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // The whole body: its size (13), no locals (the shifts' went with their accesses), the code.
    let inord: [u8; 14] = [0x0D, 0x00, 0x20, 0x00, 0x41, 0x18, 0x76, 0x20, 0x00, 0x41, 0x08, 0x74, 0x6B, 0x0B];
    assert(holds(&obj, inord[0..14]), "inord");
    // `twice` reads its first shift again after the difference: its write stays, a `local.tee` (i32.shr_u,
    // local.tee), and the difference takes it from the stack (i32.shl, i32.sub).
    let tee: [u8; 2] = [0x76, 0x22];
    let sub: [u8; 2] = [0x74, 0x6B];
    assert(holds(&obj, tee[0..2]) && holds(&obj, sub[0..2]), "twice");
    let comm: [u8; 7] = [0x74, 0x20, 0x00, 0x41, 0x18, 0x76, 0x6A];
    assert(holds(&obj, comm[0..7]), "comm");
    // The whole body: its size (7), no locals, the code.
    let shm: [u8; 8] = [0x07, 0x00, 0x20, 0x00, 0x20, 0x01, 0x74, 0x0B];
    assert(holds(&obj, shm[0..8]), "shm");
    // local.get 0, i32.load, local.get 1, i32.load, local.tee, i32.eq.
    let qeq: [u8; 13] = [0x20, 0x00, 0x28, 0x02, 0x00, 0x20, 0x01, 0x28, 0x02, 0x00, 0x22, 0x03, 0x46];
    assert(holds(&obj, qeq[0..13]), "qeq");
    let drv = M"(#include <stdint.h>
int32_t inord(int32_t);
int32_t rev(int32_t);
int32_t twice(int32_t);
int32_t comm(int32_t);
int32_t shm(int32_t, int32_t);
_Bool qeq(const uint32_t *, const uint32_t *);
int main(void) {
  static const uint32_t q[4][3] = {{1, 2, 3}, {1, 2, 3}, {1, 2, 4}, {0, 2, 3}};
  for (int i = 0; i < 4; i++)
    for (int k = 0; k < 4; k++)
      if (qeq(q[i], q[k]) != (q[i][0] == q[k][0] && q[i][1] == q[k][1] && q[i][2] == q[k][2])) return 5;
  int32_t xs[4] = {0x12345678, -1, 7, -0x7fffffff};
  for (int k = 0; k < 4; k++) {
    uint32_t x = (uint32_t)xs[k];
    if ((uint32_t)inord(xs[k]) != (x >> 24) - (x << 8) || (uint32_t)rev(xs[k]) != (x << 8) - (x >> 24)) return 1;
    if ((uint32_t)twice(xs[k]) != ((x >> 24) - (x << 8)) * (x >> 24)) return 2;
    if ((uint32_t)comm(xs[k]) != (x >> 24) + (x << 8)) return 3;
    for (int n = 0; n < 70; n += 13) {
      if ((uint32_t)shm(xs[k], n) != x << (n & 31)) return 4;
    }
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A wasm32 loop with an unlikely block inside emits that block in place, so the values live across it
// keep their ranges (`live::in_place`): the counter's next value takes the counter's local, and the back
// edge moves nothing (local.get L, i32.const 1, i32.add, local.tee L). Both targets give the C result.
@test
fn a_wasm_loops_rare_block_keeps_its_counters_local() {
    let lir = M"(lir ptr 8
sym @slow fn global noinline
sym @count fn global
fn @slow
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i32 1000
  store v1, v0 align 2
  ret
fn @count
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = icmp.ne v1, v2
  br v4, b1(v2, v2), b4(v2)
b1(v5: i32, v6: i32):
  v7 = load.i32 v0 align 2
  v8 = icmp.eq v7, v5
  br v8, b2, b3
b2: unlikely
  call @slow(v0) : (ptr) -> void
  jmp b3
b3:
  v9 = add.i32 v6, v5
  v10 = add.i32 v5, v3
  v11 = icmp.ult v10, v1
  br v11, b1(v10, v9), b4(v9)
b4(v12: i32):
  ret v12
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let mut joined = false;
    for l in 0..8u8 {
        let step: [u8; 7] = [0x20, l, 0x41, 0x01, 0x6A, 0x22, l];
        joined = joined || holds(&obj, step[0..7]);
    }
    assert(joined, "the counter's next value takes its local");
    let drv = M"(#include <stdint.h>
int32_t count(int32_t *, int32_t);
int main(void) {
  int32_t f = 3;
  /* 0..9 sum to 45; slow runs at i = 3 and sets the flag past the loop. */
  if (count(&f, 10) != 45 || f != 1000) return 1;
  if (count(&f, 0) != 0) return 2;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A select whose side truncates a 64-bit value to 8 bits that its condition bounds (`live::bounded_side`)
// builds on wasm32 and gives the value below the bound, 0 above.
@test
fn a_bounded_truncation_of_a_64_bit_value_selects() {
    let lir = M"(lir ptr 8
sym @lo fn global
fn @lo
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 200
  v2 = icmp.ult v0, v1
  v3 = trunc.i8 v0
  v4 = iconst.i8 0
  v5 = select.i8 v2, v3, v4
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let drv = M"(#include <stdint.h>
uint8_t lo(uint64_t);
int main(void) {
  return lo(199) == 199 && lo(200) == 0 && lo(0x100000005ull) == 0 && lo(7) == 7 ? 0 : 1;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A wasm32 frame only a failure path uses (the slots a rare block that does not return fills, as a panic's
// message parts; their addresses made in the entry block) is set up where that path starts
// (`wasmgen::lazy_frame`): the fast path moves no stack pointer, so the object writes `__stack_pointer`
// (`global.set` and its relocatable index, 24 80 80 80 80 00) once, on the panic path, not twice. Both
// paths run.
@test
fn a_frame_only_a_panic_uses_is_set_up_on_its_path() {
    let lir = M"(lir ptr 8
sym @at fn global
sym @hook fn global
fn @at
  layout l0 size 8 align 2 [0 i32, 4 i32]
  sig (ptr, i32, i32) -> i32
  slot s0 size 8 align 2
  slot s1 size 8 align 2
b0(v0: ptr, v1: i32, v2: i32):
  v3 = slotaddr s0
  v4 = slotaddr s1
  v5 = icmp.ult v2, v1
  br v5, b1, b2
b1:
  v6 = ptradd v0, v2 * 4
  v7 = load.i32 v6 align 2
  ret v7
b2: unlikely
  store v2, v3 align 2
  store v1, v3+4 align 2
  store v1, v4 align 2
  store v2, v4+4 align 2
  call @hook(v3, v4) : (l0, l0) -> void
  unreachable
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let mut sets: u32 = 0;
    for x in 0..obj.len() - 6 {
        sets += (obj[x] == 0x24 && obj[x + 1] == 0x80 && obj[x + 2] == 0x80 && obj[x + 3] == 0x80 && obj[x + 4] == 0x80 && obj[x + 5] == 0x00) as u32;
    }
    assert(sets <= 1, "no stack pointer write on the fast path");
    let drv = M"(#include <stdint.h>
#include <stdlib.h>
typedef struct { int32_t a, b; } P;
int32_t at(const int32_t *, int32_t, int32_t);
void hook(P x, P y) { exit(x.a == 5 && x.b == 3 && y.a == 3 && y.b == 5 ? 7 : 3); }
int main(void) {
  int32_t a[3] = {5, 7, 9};
  if (at(a, 3, 0) + at(a, 3, 2) != 14) return 1;
  at(a, 3, 5);
  return 2;
}
)";
    // `run_wasm` gives 0 without a wasi-sdk.
    if cli::has_cc() && stdlib::get_env("WASI_SDK_PATH").is_some() {
        assert_eq(run_wasm(lir, drv), 7);
    }
}

// A function with run-time copies (`lir::lower`'s CPU-level check: the level byte, then a call of the copy
// with the entry's parameters) is on x86-64 a check that jumps to the copy with the arguments as they arrived
// (`x64gen::dispatcher`: cmp byte ptr [rip + level], 1 (80 3D, a relocation, 01); jae rel32 (0F 83)), then
// the body without the check, under a local name. Both sides run: the level byte 0 adds, 1 takes the copy,
// which subtracts. On Microsoft x64 a vector result's body keeps the result's pointer in rcx (mov rax, rcx:
// 48 89 C8), no slot (no mov [rbp + d], rcx: 48 89 4D; nor mov [rsp + d], rcx: 48 89 4C 24).
@test
fn a_copys_check_jumps_with_the_arguments_as_they_arrived() {
    let lir = M"(lir ptr 8
sym @__sc_simd_lv data global
sym @pick fn global
sym @pick_hi fn global
data @__sc_simd_lv size 1 align 0
fn @pick_hi
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = sub.i64 v0, v1
  ret v2
fn @pick
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = symaddr @__sc_simd_lv
  v3 = iconst.i8 1
  v4 = aload.i8 v2 relaxed
  v5 = icmp.uge v4, v3
  br v5, b2, b1
b1:
  v6 = add.i64 v0, v1
  ret v6
b2:
  v7 = call.i64 @pick_hi(v0, v1) : (i64, i64) -> i64
  ret v7
)";
    let chk: [u8; 2] = [0x80, 0x3D];
    let jae: [u8; 3] = [0x01, 0x0F, 0x83];
    let x64 = tgt::axis_index("x86_64", true);
    let oss: [str; 2] = ["linux", "windows"];
    for k in 0..2usize {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index(unsafe oss[k], false), x64, 0, &mut obj), unsafe oss[k]);
        assert(holds(&obj, chk[0..2]) && holds(&obj, jae[0..3]), unsafe oss[k]);
    }
    let vec = M"(lir ptr 8
sym @__sc_simd_lv data global
sym @vadd fn global
sym @vadd_hi fn global
data @__sc_simd_lv size 1 align 0
fn @vadd_hi
  sig (v4f32, v4f32) -> v4f32
b0(v0: v4f32, v1: v4f32):
  v2 = fsub.v4f32 v0, v1
  ret v2
fn @vadd
  sig (v4f32, v4f32) -> v4f32
b0(v0: v4f32, v1: v4f32):
  v2 = symaddr @__sc_simd_lv
  v3 = iconst.i8 1
  v4 = aload.i8 v2 relaxed
  v5 = icmp.uge v4, v3
  br v5, b2, b1
b1:
  v6 = fadd.v4f32 v0, v1
  ret v6
b2:
  v7 = call.v4f32 @vadd_hi(v0, v1) : (v4f32, v4f32) -> v4f32
  ret v7
)";
    let mut wo = Vector::<u8>::new();
    assert(object_of(vec, tgt::axis_index("windows", false), x64, 0, &mut wo), "the Microsoft x64 object");
    let kept: [u8; 3] = [0x48, 0x89, 0xC8];
    let spill: [u8; 3] = [0x48, 0x89, 0x4D];
    let spsp: [u8; 4] = [0x48, 0x89, 0x4C, 0x24];
    assert(
        holds(&wo, chk[0..2]) && holds(&wo, kept[0..3]) && !holds(&wo, spill[0..3]) && !holds(&wo, spsp[0..4]),
        "the vector body",
    );
    // System V: the body without the check is one block with its entry (`strip_dispatch`), so the arguments
    // stay where they arrive: `addps xmm0, xmm1` (0F 58 C1), no `movaps` copy (0F 28, a register ModRM).
    let mut lo = Vector::<u8>::new();
    assert(object_of(vec, tgt::axis_index("linux", false), x64, 0, &mut lo), "the System V object");
    let add01: [u8; 3] = [0x0F, 0x58, 0xC1];
    let mut copies = false;
    for at in 0..lo.len() - 2 {
        copies = copies || lo[at] == 0x0F && lo[at + 1] == 0x28 && lo[at + 2] >= 0xC0;
    }
    assert(holds(&lo, add01[0..3]) && !copies, "the System V vector body");
    let drv = M"(#include <stdint.h>
extern unsigned char __sc_simd_lv;
int64_t pick(int64_t, int64_t);
int main(void) {
  if (pick(5, 3) != 8) return 1;
  __sc_simd_lv = 1;
  if (pick(5, 3) != 2) return 2;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64: a 64-bit product and its high half of the same operands in one block are one `mul` (rdx:rax,
// `x64gen::twin_product`), the low half first or the high one: no `imul r64, r/m64` (REX.W 0F AF) stays.
// Both give C's 128-bit product's halves.
@test
fn a_product_and_its_high_half_are_one_mul() {
    let lir = M"(lir ptr 8
sym @lohi fn global
sym @hilo fn global
fn @lohi
  sig (i64, i64, ptr) -> i64
b0(v0: i64, v1: i64, v2: ptr):
  v3 = mul.i64 v0, v1
  v4 = mulhu.i64 v0, v1
  store v4, v2 align 3
  ret v3
fn @hilo
  sig (i64, i64, ptr) -> i64
b0(v0: i64, v1: i64, v2: ptr):
  v3 = mulhu.i64 v1, v0
  v4 = mul.i64 v0, v1
  store v3, v2 align 3
  ret v4
)";
    let imul: [u8; 3] = [0x48, 0x0F, 0xAF];
    let x64 = tgt::axis_index("x86_64", true);
    let oss: [str; 2] = ["linux", "windows"];
    for k in 0..2usize {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index(unsafe oss[k], false), x64, 0, &mut obj), unsafe oss[k]);
        assert(!holds(&obj, imul[0..3]), unsafe oss[k]);
    }
    let drv = M"(#include <stdint.h>
int64_t lohi(int64_t, int64_t, int64_t *);
int64_t hilo(int64_t, int64_t, int64_t *);
int main(void) {
  uint64_t xs[4] = {3, 0xFFFFFFFFFFFFFFFFull, 0x123456789ABCDEFull, 0x8000000000000001ull};
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) {
    unsigned __int128 p = (unsigned __int128)xs[i] * xs[j];
    int64_t h1 = 0, h2 = 0;
    if ((uint64_t)lohi((int64_t)xs[i], (int64_t)xs[j], &h1) != (uint64_t)p || (uint64_t)h1 != (uint64_t)(p >> 64)) return 1;
    if ((uint64_t)hilo((int64_t)xs[i], (int64_t)xs[j], &h2) != (uint64_t)p || (uint64_t)h2 != (uint64_t)(p >> 64)) return 2;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// System V: a body with a result in memory that calls an intrinsic keeps the result's pointer in its slot
// (`x64gen::kept_sret` takes no body with a call): the intrinsic's code reads its argument in edi (`movd
// %edi, %xmm`), which the call moves there over the pointer (mov rdi, rsi: 48 89 F7). The slot's store (mov
// [rsp + d], rdi: 48 89 3C 24 or 48 89 7C 24) stays; the result arrives whole on an x86-64 host.
@test
fn a_result_pointer_stays_in_its_slot_past_an_intrinsic() {
    let lir = M"(lir ptr 8
sym @_mm_cvtsi32_si128 fn global
sym @mk fn global
fn @mk
  sig (i32) -> v8i32
b0(v0: i32):
  v1 = call.v2i64 @_mm_cvtsi32_si128(v0) : (i32) -> v2i64
  v2 = vextract.0.i64 v1
  v3 = trunc.i32 v2
  v4 = splat.v8i32 v3
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let mv: [u8; 3] = [0x48, 0x89, 0xF7];
    let at0: [u8; 4] = [0x48, 0x89, 0x3C, 0x24];
    let atd: [u8; 4] = [0x48, 0x89, 0x7C, 0x24];
    assert(holds(&obj, mv[0..3]) && (holds(&obj, at0[0..4]) || holds(&obj, atd[0..4])), "the pointer's slot");
    let drv = M"(#include <stdint.h>
typedef struct { int32_t v[8]; } V8;
V8 mk(int32_t);
int main(void) {
  V8 r = mk(-77);
  for (int k = 0; k < 8; k++) if (r.v[k] != -77) return 1 + k;
  return 0;
}
)";
    if cli::has_cc() && tgt::host_isa() == tgt::axis_index("x86_64", true) {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A product of 32-bit lanes by a splat (a value from outside, a constant) under SSE2: the splat's odd lanes
// are its even ones, so only the other operand takes a `pshufd` (66 [REX] 0F 70 /r F5), one per product.
@test
fn products_of_32_bit_lanes_by_a_splat_run() {
    let lir = M"(lir ptr 8
sym @mulk fn global
fn @mulk
  sig (ptr, i32, ptr) -> void
b0(v0: ptr, v1: i32, v2: ptr):
  v3 = load.v4i32 v0 align 2
  v4 = splat.v4i32 v1
  v5 = mul.v4i32 v3, v4
  v6 = iconst.i32 12345
  v7 = splat.v4i32 v6
  v8 = mul.v4i32 v5, v7
  store v8, v2 align 2
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    let mut n: u32 = 0;
    for x in 0..obj.len() - 5 {
        // A REX prefix (40..4F) for xmm8 and above may follow 66.
        let r = ((obj[x + 1] & 0xF0) == 0x40) as usize;
        n += (obj[x] == 0x66 && obj[x + 1 + r] == 0x0F && obj[x + 2 + r] == 0x70 && obj[x + 4 + r] == 0xF5) as u32;
    }
    assert_eq(n, 2);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nvoid mulk(const uint32_t *, uint32_t, uint32_t *);\nint main(void) {\n  uint32_t a[4] = {3, 0xFFFFFFFFu, 0x80000001u, 123456789u};\n  uint32_t d[4];\n  mulk(a, 0x9E3779B9u, d);\n  for (int k = 0; k < 4; k++) if (d[k] != a[k] * 0x9E3779B9u * 12345u) return k + 1;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Bits of a vector in a register read as another vector type of its size (`bitcast`): the register
// stays, no memory; halves of 16-bit lanes interleaved with 0 read as 32-bit lanes (a widening).
@test
fn vector_bitcasts_in_registers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @widen fn global
fn @widen
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8i16 v0 align 1
  v3 = iconst.i16 0
  v4 = splat.v8i16 v3
  v5 = vziplo.v8i16 v2, v4
  v6 = bitcast.v4i32 v5
  v7 = vziphi.v8i16 v2, v4
  v8 = bitcast.v4i32 v7
  v9 = add.v4i32 v6, v8
  v10 = add.v4i32 v9, v6
  store v10, v1 align 2
  v11 = bitcast.v8i16 v10
  store v11, v1+16 align 1
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid widen(const uint16_t *, uint32_t *);\nint main(void) {\n  uint16_t a[8] = {1, 2, 65535, 4, 5, 60000, 7, 8};\n  uint32_t d[8];\n  widen(a, d);\n  for (int k = 0; k < 4; k++) if (d[k] != 2u * a[k] + a[k + 4]) return k + 1;\n  if (memcmp(d, d + 4, 16) != 0) return 5;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A loop that carries 18 vectors, more than the caller-saved vector homes: on arm64 the others take
// v8..v15, whose low halves the prologue saves; none goes through memory, and each sum is right.
@test
fn many_loop_vectors_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @acc fn global\nfn @acc\n  sig (ptr, i64, ptr) -> void\nb0(v0: ptr, v1: i64, v2: ptr):\n  v3 = iconst.i32 0\n  v4 = splat.v4i32 v3\n  v5 = iconst.i64 0\n  jmp b1(v5, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4)\nb1(v6: i64, v7: v4i32, v8: v4i32, v9: v4i32, v10: v4i32, v11: v4i32, v12: v4i32, v13: v4i32, v14: v4i32, v15: v4i32, v16: v4i32, v17: v4i32, v18: v4i32, v19: v4i32, v20: v4i32, v21: v4i32, v22: v4i32, v23: v4i32, v24: v4i32):\n  v25 = icmp.ult v6, v1\n  br v25, b2, b3\nb2:\n  v26 = iconst.i64 288\n  v27 = mul.i64 v6, v26\n  v28 = ptradd v0, v27 * 1\n  v29 = load.v4i32 v28+0 align 2\n  v30 = add.v4i32 v7, v29\n  v31 = load.v4i32 v28+16 align 2\n  v32 = add.v4i32 v8, v31\n  v33 = load.v4i32 v28+32 align 2\n  v34 = add.v4i32 v9, v33\n  v35 = load.v4i32 v28+48 align 2\n  v36 = add.v4i32 v10, v35\n  v37 = load.v4i32 v28+64 align 2\n  v38 = add.v4i32 v11, v37\n  v39 = load.v4i32 v28+80 align 2\n  v40 = add.v4i32 v12, v39\n  v41 = load.v4i32 v28+96 align 2\n  v42 = add.v4i32 v13, v41\n  v43 = load.v4i32 v28+112 align 2\n  v44 = add.v4i32 v14, v43\n  v45 = load.v4i32 v28+128 align 2\n  v46 = add.v4i32 v15, v45\n  v47 = load.v4i32 v28+144 align 2\n  v48 = add.v4i32 v16, v47\n  v49 = load.v4i32 v28+160 align 2\n  v50 = add.v4i32 v17, v49\n  v51 = load.v4i32 v28+176 align 2\n  v52 = add.v4i32 v18, v51\n  v53 = load.v4i32 v28+192 align 2\n  v54 = add.v4i32 v19, v53\n  v55 = load.v4i32 v28+208 align 2\n  v56 = add.v4i32 v20, v55\n  v57 = load.v4i32 v28+224 align 2\n  v58 = add.v4i32 v21, v57\n  v59 = load.v4i32 v28+240 align 2\n  v60 = add.v4i32 v22, v59\n  v61 = load.v4i32 v28+256 align 2\n  v62 = add.v4i32 v23, v61\n  v63 = load.v4i32 v28+272 align 2\n  v64 = add.v4i32 v24, v63\n  v65 = iconst.i64 1\n  v66 = add.i64 v6, v65\n  jmp b1(v66, v30, v32, v34, v36, v38, v40, v42, v44, v46, v48, v50, v52, v54, v56, v58, v60, v62, v64)\nb3:\n  store v7, v2+0 align 2\n  store v8, v2+16 align 2\n  store v9, v2+32 align 2\n  store v10, v2+48 align 2\n  store v11, v2+64 align 2\n  store v12, v2+80 align 2\n  store v13, v2+96 align 2\n  store v14, v2+112 align 2\n  store v15, v2+128 align 2\n  store v16, v2+144 align 2\n  store v17, v2+160 align 2\n  store v18, v2+176 align 2\n  store v19, v2+192 align 2\n  store v20, v2+208 align 2\n  store v21, v2+224 align 2\n  store v22, v2+240 align 2\n  store v23, v2+256 align 2\n  store v24, v2+272 align 2\n  ret\n";
    let drv = "#include <stdint.h>\nvoid acc(const uint32_t *, int64_t, uint32_t *);\nint main(void) {\n  static uint32_t a[5 * 18 * 4];\n  uint32_t d[18 * 4];\n  for (int k = 0; k < 5 * 18 * 4; k++) a[k] = (uint32_t)(k * 2654435761u);\n  acc(a, 5, d);\n  for (int k = 0; k < 18 * 4; k++) {\n    uint32_t s = 0;\n    for (int r = 0; r < 5; r++) s += a[r * 18 * 4 + k];\n    if (d[k] != s) return 1;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A load one comparison or operation reads folds into it (x86-64 `lv::FOLD_LDOP`): the memory against an
// immediate or a register either way, a byte, a global's (RIP-relative), the second operand of a `sub`,
// the first of an `and`; a store between the load and its use keeps the load.
@test
fn loads_read_by_one_operation_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @g data global
sym @cmi fn global
sym @crm fn global
sym @cmr fn global
sym @cb fn global
sym @addm fn global
sym @subm fn global
sym @andm fn global
sym @xg fn global
sym @kept fn global
fn @cmi
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0+4 align 2
  v2 = iconst.i32 7
  v3 = icmp.eq v1, v2
  v4 = iconst.i32 10
  v5 = iconst.i32 20
  v6 = select.i32 v3, v4, v5
  ret v6
fn @crm
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0+8 align 3
  v3 = icmp.ult v1, v2
  br v3, b1, b2
b1:
  ret v1
b2:
  ret v2
fn @cmr
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = load.i32 v0 align 2
  v3 = icmp.slt v2, v1
  v4 = zext.i32 v3
  ret v4
fn @cb
  sig (ptr, i8) -> i32
b0(v0: ptr, v1: i8):
  v2 = load.i8 v0+3 align 0
  v3 = icmp.eq v2, v1
  v4 = zext.i32 v3
  ret v4
fn @addm
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0+8 align 3
  v3 = add.i64 v1, v2
  ret v3
fn @subm
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = load.i32 v0 align 2
  v3 = sub.i32 v1, v2
  ret v3
fn @andm
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = load.i32 v0+4 align 2
  v3 = and.i32 v2, v1
  ret v3
fn @xg
  sig (i32) -> i32
b0(v0: i32):
  v1 = symaddr @g
  v2 = load.i32 v1 align 2
  v3 = xor.i32 v0, v2
  v4 = iconst.i32 5
  v5 = load.i32 v1+4 align 2
  v6 = icmp.ugt v5, v4
  v7 = zext.i32 v6
  v8 = add.i32 v3, v7
  ret v8
fn @kept
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = load.i32 v0 align 2
  store v1, v0 align 2
  v3 = add.i32 v1, v2
  ret v3
data @g size 8 align 2 bytes f00f000009000000
)";
    let drv = "#include <stdint.h>\nint32_t cmi(const int32_t *);\nint64_t crm(const int64_t *, int64_t);\nint32_t cmr(const int32_t *, int32_t);\nint32_t cb(const uint8_t *, uint8_t);\nint64_t addm(const int64_t *, int64_t);\nint32_t subm(const int32_t *, int32_t);\nint32_t andm(const int32_t *, int32_t);\nint32_t xg(int32_t);\nint32_t kept(int32_t *, int32_t);\nint main(void) {\n  int32_t a[2] = {-3, 7};\n  int64_t q[2] = {0, 100};\n  uint8_t s[4] = {1, 2, 3, 200};\n  if (cmi(a) != 10) return 1;\n  a[1] = 8;\n  if (cmi(a) != 20) return 2;\n  if (crm(q, 99) != 99 || crm(q, 100) != 100 || crm(q, -1) != 100) return 3;\n  if (cmr(a, -2) != 1 || cmr(a, -3) != 0 || cmr(a, -4) != 0) return 4;\n  if (cb(s, 200) != 1 || cb(s, 3) != 0) return 5;\n  if (addm(q, -1) != 99) return 6;\n  if (subm(a, 10) != 13) return 7;\n  if (andm(a, 12) != 8) return 8;\n  if (xg(0xFF) != (0xFF ^ 0xFF0) + 1) return 9;\n  int32_t w = 4;\n  if (kept(&w, 9) != 13 || w != 9) return 10;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Products by 2^s + 1 and 2^s - 1 (a shifted sum, a shift and a difference; `lea` by 3, 5 and 9, then a
// shift by their multiples by 2^s; a product by all ones, which no shift within the width gives,
// multiplies), and
// loads and stores of consecutive bytes through one address (`ldp`, `stp`), with their results.
@test
fn constant_products_and_paired_accesses_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @k3 fn global\nsym @k7 fn global\nsym @k9w fn global\nsym @kn fn global\nsym @kw fn global\nsym @ks fn global\nsym @ksw fn global\nsym @swap4 fn global\nfn @k3\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 3\n  v2 = mul.i64 v0, v1\n  ret v2\nfn @k7\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 7\n  v2 = mul.i64 v0, v1\n  ret v2\nfn @k9w\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 9\n  v2 = mul.i32 v0, v1\n  ret v2\nfn @kn\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 -1\n  v2 = mul.i64 v0, v1\n  ret v2\nfn @kw\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 4294967295\n  v2 = mul.i32 v0, v1\n  v3 = iconst.i32 2147483647\n  v4 = mul.i32 v0, v3\n  v5 = add.i32 v2, v4\n  ret v5\nfn @ks\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 40\n  v2 = mul.i64 v0, v1\n  v3 = iconst.i64 12\n  v4 = mul.i64 v0, v3\n  v5 = iconst.i64 31\n  v6 = mul.i64 v0, v5\n  v7 = add.i64 v2, v4\n  v8 = add.i64 v7, v6\n  ret v8\nfn @ksw\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 72\n  v2 = mul.i32 v0, v1\n  v3 = iconst.i32 10\n  v4 = mul.i32 v0, v3\n  v5 = add.i32 v2, v4\n  ret v5\nfn @swap4\n  sig (ptr) -> i64\nb0(v0: ptr):\n  v1 = load.i64 v0 align 3\n  v2 = load.i64 v0+8 align 3\n  v3 = load.i32 v0+16 align 2\n  v4 = load.i32 v0+20 align 2\n  store v2, v0 align 3\n  store v1, v0+8 align 3\n  store v4, v0+16 align 2\n  store v3, v0+20 align 2\n  v5 = sext.i64 v3\n  v6 = add.i64 v1, v5\n  ret v6\n";
    let drv = "#include <stdint.h>\nint64_t k3(int64_t);\nint64_t k7(int64_t);\nint32_t k9w(int32_t);\nint64_t kn(int64_t);\nint32_t kw(int32_t);\nint64_t ks(int64_t);\nint32_t ksw(int32_t);\nint64_t swap4(void *);\nstruct S { int64_t a, b; int32_t c, d; };\nint main(void) {\n  if (k3(-5) != -15 || k3(INT64_C(1) << 62) != (int64_t)(UINT64_C(3) << 62)) return 1;\n  if (k7(6) != 42 || k7(-1) != -7) return 2;\n  if (k9w(-3) != -27 || k9w(0x10000000) != (int32_t)0x90000000u) return 3;\n  if (kn(5) != -5 || kn(INT64_MIN) != INT64_MIN) return 5;\n  if (kw(3) != (int32_t)(3u * 0xFFFFFFFFu + 3u * 0x7FFFFFFFu)) return 6;\n  if (ks(-7) != -7 * 83 || ks(INT64_C(1) << 60) != (int64_t)(UINT64_C(83) << 60)) return 7;\n  if (ksw(-9) != -9 * 82 || ksw(0x7FFFFFF) != (int32_t)(0x7FFFFFFu * 82u)) return 8;\n  struct S s = {1, 2, -3, 4};\n  if (swap4(&s) != -2 || s.a != 2 || s.b != 1 || s.c != 4 || s.d != -3) return 4;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Rotations (`lv::FOLD_ROT`: a constant amount, a masked amount and its negation through extensions, a
// right one; 8 and 16 bits, by a constant and by a register either way, which arm64 rotates in a 32-bit
// register filled with the value's copies; a masked `xor` of shifts, which a 0 amount sets to 0, stays two
// shifts),
// high products of every width (`mulhs`, `mulhu`: a constant first in rax on x86-64), sums an address
// computes (`lv::FOLD_LEA`: a shifted index, a displacement, an inner sum, an operand that stays live) and
// products by constants (`lea` pairs, a shift and a sum, a negation), with their results; a sum on memory
// whose other operand folds into it (a shifted index, an inner sum), which x86-64 computes in a register,
// not on memory (`add [m], r`): its object builds for x86-64 on any host. A narrow result returns
// zero-extended: the driver reads it unsigned.
@test
fn rotations_high_products_and_address_sums_run() {
    let lir = M"(lir ptr 8
sym @rl64 fn global
sym @rr32 fn global
sym @rc64 fn global
sym @r8 fn global
sym @rc8 fn global
sym @r16r fn global
sym @rx fn global
sym @hs64 fn global
sym @hs32 fn global
sym @hs16 fn global
sym @hs8 fn global
sym @hu64 fn global
sym @hu32 fn global
sym @hv64 fn global
sym @lea fn global
sym @live fn global
sym @lsub fn global
sym @idx fn global
sym @ks fn global
sym @mi fn global
sym @ms fn global
fn @rl64
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = iconst.i32 63
  v3 = iconst.i32 64
  v4 = and.i32 v1, v2
  v5 = zext.i64 v4
  v6 = shl.i64 v0, v5
  v7 = sub.i32 v3, v4
  v8 = and.i32 v7, v2
  v9 = zext.i64 v8
  v10 = lshr.i64 v0, v9
  v11 = or.i64 v6, v10
  ret v11
fn @rr32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 31
  v3 = and.i32 v1, v2
  v4 = lshr.i32 v0, v3
  v5 = neg.i32 v1
  v6 = and.i32 v5, v2
  v7 = shl.i32 v0, v6
  v8 = or.i32 v4, v7
  ret v8
fn @rc64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 13
  v2 = iconst.i64 51
  v3 = shl.i64 v0, v1
  v4 = lshr.i64 v0, v2
  v5 = xor.i64 v3, v4
  ret v5
fn @r8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = iconst.i8 7
  v3 = iconst.i8 8
  v4 = and.i8 v1, v2
  v5 = shl.i8 v0, v4
  v6 = sub.i8 v3, v4
  v7 = and.i8 v6, v2
  v8 = lshr.i8 v0, v7
  v9 = or.i8 v5, v8
  ret v9
fn @rc8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 3
  v2 = iconst.i8 5
  v3 = shl.i8 v0, v1
  v4 = lshr.i8 v0, v2
  v5 = or.i8 v3, v4
  ret v5
fn @r16r
  sig (i16, i32) -> i16
b0(v0: i16, v1: i32):
  v2 = iconst.i32 15
  v3 = and.i32 v1, v2
  v4 = trunc.i16 v3
  v5 = lshr.i16 v0, v4
  v6 = neg.i32 v1
  v7 = and.i32 v6, v2
  v8 = trunc.i16 v7
  v9 = shl.i16 v0, v8
  v10 = or.i16 v5, v9
  ret v10
fn @rx
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 63
  v3 = and.i64 v1, v2
  v4 = shl.i64 v0, v3
  v5 = neg.i64 v1
  v6 = and.i64 v5, v2
  v7 = lshr.i64 v0, v6
  v8 = xor.i64 v4, v7
  ret v8
fn @hs64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 6148914691236517206
  v2 = mulhs.i64 v0, v1
  ret v2
fn @hs32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 -1840700269
  v2 = mulhs.i32 v0, v1
  ret v2
fn @hs16
  sig (i16.s) -> i16
b0(v0: i16):
  v1 = iconst.i16 21846
  v2 = mulhs.i16 v1, v0
  ret v2
fn @hs8
  sig (i8.s) -> i8
b0(v0: i8):
  v1 = iconst.i8 -109
  v2 = mulhs.i8 v0, v1
  ret v2
fn @hu64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -6148914691236517205
  v2 = mulhu.i64 v1, v0
  ret v2
fn @hu32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 2863311531
  v2 = mulhu.i32 v0, v1
  ret v2
fn @hv64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = mulhs.i64 v0, v1
  ret v2
fn @lea
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 3
  v3 = shl.i64 v1, v2
  v4 = add.i64 v0, v3
  v5 = iconst.i64 40
  v6 = add.i64 v4, v5
  ret v6
fn @live
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  v3 = xor.i64 v2, v0
  ret v3
fn @lsub
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = add.i32 v0, v1
  v3 = iconst.i32 9
  v4 = sub.i32 v2, v3
  ret v4
fn @idx
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = shl.i64 v0, v1
  v3 = iconst.i64 7
  v4 = add.i64 v2, v3
  ret v4
fn @ks
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 15
  v2 = mul.i64 v0, v1
  v3 = iconst.i64 13
  v4 = mul.i64 v0, v3
  v5 = iconst.i64 -9
  v6 = mul.i64 v0, v5
  v7 = iconst.i64 -16
  v8 = mul.i64 v0, v7
  v9 = iconst.i64 33
  v10 = mul.i64 v0, v9
  v11 = iconst.i64 45
  v12 = mul.i64 v0, v11
  v13 = add.i64 v2, v4
  v14 = xor.i64 v13, v6
  v15 = add.i64 v14, v8
  v16 = xor.i64 v15, v10
  v17 = add.i64 v16, v12
  ret v17
fn @mi
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 3
  v3 = shl.i64 v1, v2
  v4 = load.i64 v0 align 3
  v5 = add.i64 v4, v3
  store v5, v0 align 3
  ret
fn @ms
  sig (ptr, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64):
  v3 = add.i64 v1, v2
  v4 = load.i64 v0+8 align 3
  v5 = add.i64 v4, v3
  store v5, v0+8 align 3
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t rl64(int64_t, int32_t);
int32_t rr32(int32_t, int32_t);
int64_t rc64(int64_t);
uint8_t r8(uint8_t, uint8_t);
uint8_t rc8(uint8_t);
uint16_t r16r(uint16_t, int32_t);
int64_t rx(int64_t, int64_t);
int64_t hs64(int64_t);
int32_t hs32(int32_t);
uint16_t hs16(int16_t);
uint8_t hs8(int8_t);
int64_t hu64(int64_t);
int32_t hu32(int32_t);
int64_t hv64(int64_t, int64_t);
int64_t lea(int64_t, int64_t);
int64_t live(int64_t, int64_t);
int32_t lsub(int32_t, int32_t);
int64_t idx(int64_t);
int64_t ks(int64_t);
void mi(int64_t *, int64_t);
void ms(int64_t *, int64_t, int64_t);
static uint64_t rot(uint64_t x, unsigned s, unsigned w) {
  uint64_t m = w == 64 ? ~UINT64_C(0) : (UINT64_C(1) << w) - 1;
  x &= m;
  s %= w;
  return s == 0 ? x : ((x << s) | (x >> (w - s))) & m;
}
int main(void) {
  static const int64_t xs[] = {0, 1, -1, 3, 0x5A, -0x80, INT64_MIN, INT64_MAX, INT64_C(0x123456789ABCDEF0), -INT64_C(1000000007)};
  for (int i = 0; i < 10; i++) {
    int64_t x = xs[i];
    uint64_t u = (uint64_t)x;
    for (int n = -3; n < 140; n++) {
      if ((uint64_t)rl64(x, n) != rot(u, (unsigned)n & 63, 64)) return 1;
      if ((uint32_t)rr32((int32_t)x, n) != (uint32_t)rot(u, (32 - ((unsigned)n & 31)) & 31, 32)) return 2;
      if (r8((uint8_t)x, (uint8_t)n) != (uint8_t)rot(u, (unsigned)n & 7, 8)) return 3;
      if (r16r((uint16_t)x, n) != (uint16_t)rot(u, (16 - ((unsigned)n & 15)) & 15, 16)) return 18;
      unsigned s = (unsigned)n & 63;
      if ((uint64_t)rx(x, n) != ((u << s) ^ (u >> ((0u - (unsigned)n) & 63)))) return 4;
    }
    if ((uint64_t)rc64(x) != rot(u, 13, 64)) return 5;
    if (rc8((uint8_t)x) != (uint8_t)rot(u, 3, 8)) return 19;
    if (hs64(x) != (int64_t)(((__int128)x * INT64_C(6148914691236517206)) >> 64)) return 6;
    if (hs32((int32_t)x) != (int32_t)(((int64_t)(int32_t)x * -1840700269) >> 32)) return 7;
    if (hs16((int16_t)x) != (uint16_t)(((int32_t)(int16_t)x * 21846) >> 16)) return 8;
    if (hs8((int8_t)x) != (uint8_t)(((int32_t)(int8_t)x * -109) >> 8)) return 9;
    if ((uint64_t)hu64(x) != (uint64_t)(((unsigned __int128)u * UINT64_C(0xAAAAAAAAAAAAAAAB)) >> 64)) return 10;
    if ((uint32_t)hu32((int32_t)x) != (uint32_t)(((uint64_t)(uint32_t)x * UINT64_C(0xAAAAAAAB)) >> 32)) return 11;
    for (int j = 0; j < 10; j++) {
      int64_t y = xs[j];
      uint64_t v = (uint64_t)y;
      if (hv64(x, y) != (int64_t)(((__int128)x * y) >> 64)) return 12;
      if ((uint64_t)lea(x, y) != u + (v << 3) + 40) return 13;
      if ((uint64_t)live(x, y) != ((u + v) ^ u)) return 14;
      if ((uint32_t)lsub((int32_t)x, (int32_t)y) != (uint32_t)u + (uint32_t)v - 9) return 15;
    }
    if ((uint64_t)idx(x) != (u << 1) + 7) return 16;
    if ((uint64_t)ks(x) != (((u * 15 + u * 13) ^ (u * (uint64_t)-9)) + u * (uint64_t)-16 ^ u * 33) + u * 45) return 17;
  }
  int64_t m[2] = {5, 7};
  mi(m, 3);
  ms(m, 10, -4);
  if (m[0] != 29 || m[1] != 13) return 20;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// An aggregate passed in registers whose entry block only loads its parts: the loads take the registers
// when no call comes before them, and read its memory after one (the call writes the registers: its
// result arrives in the first one).
@test
fn register_passed_aggregate_parts_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @three fn global\nsym @before fn global\nsym @after fn global\nfn @before\n  layout l0 size 16 align 3 [0 i64, 8 i64]\n  sig (l0, i64) -> i64\nb0(v0: ptr, v1: i64):\n  v2 = load.i64 v0 align 3\n  v3 = load.i64 v0+8 align 3\n  v4 = call.i64 @three() : () -> i64\n  v5 = sub.i64 v2, v3\n  v6 = add.i64 v5, v4\n  v7 = add.i64 v6, v1\n  ret v7\nfn @after\n  layout l0 size 16 align 3 [0 i64, 8 i64]\n  sig (l0, i64) -> i64\nb0(v0: ptr, v1: i64):\n  v2 = call.i64 @three() : () -> i64\n  v3 = load.i64 v0 align 3\n  v4 = load.i64 v0+8 align 3\n  v5 = sub.i64 v3, v4\n  v6 = add.i64 v5, v2\n  v7 = add.i64 v6, v1\n  ret v7\n";
    let drv = "#include <stdint.h>\nstruct P { int64_t a, b; };\nint64_t before(struct P, int64_t);\nint64_t after(struct P, int64_t);\nint64_t three(void) { return 3000; }\nint main(void) {\n  struct P p = {50, 8};\n  if (before(p, 3) != 3045) return 1;\n  if (after(p, 4) != 3046) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// The high halves of vector lanes' products (`mulhs`, `mulhu`; the lane sizes `Package.vec_mulh` names) run
// against the C driver's products of the lanes' extremes, -1, 0 and a sequence of both signs: on arm64
// lanes of 8, 16 and 32 bits in 8- and 16-byte registers and in 32-byte vectors in memory; on x86-64 those
// of 16 and 32 bits, in xmm registers with SSE2 and with SSE4.1, in ymm (AVX2) and zmm (AVX-512) ones, and
// lane by lane in memory.
@test
fn vector_high_products_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let x64 = tgt::host_isa() == tgt::axis_index("x86_64", true);
    // (signed, lane bits, lanes)
    let cases: [(bool, u32, u32); 12] = [
        (true, 8, 16),
        (false, 8, 16),
        (true, 16, 8),
        (false, 16, 8),
        (true, 32, 4),
        (false, 32, 4),
        (true, 8, 8),
        (false, 16, 4),
        (true, 32, 2),
        (true, 32, 8),
        (false, 16, 16),
        (false, 8, 32),
    ];
    let mut lir = String::from_str("lir ptr 8\n");
    let mut fns = String::new();
    let mut drv = String::from_str(
        "#include <stdint.h>\nstatic uint64_t s = 0x9E3779B97F4A7C15u;\nstatic uint64_t next(void) { s = s * 6364136223846793005u + 1442695040888963407u; return s >> 17; }\n",
    );
    let mut calls = String::new();
    for c in 0..12usize {
        let (sg, w, n) = unsafe cases[c];
        if x64 && w == 8 {
            continue; // no product of bytes
        }
        let vt = format("v{}i{}", n, w);
        let op = if sg {
            "mulhs"
        } else {
            "mulhu"
        };
        let al = (w / 8).trailing_zeros();
        lir.push_str(format("sym @h{} fn global\n", c).as_str());
        fns.push_str(
            format(
                "fn @h{}\n  sig (ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr):\n  v3 = load.{} v1 align {}\n  v4 = load.{} v2 align {}\n  v5 = {}.{} v3, v4\n  store v5, v0 align {}\n  ret\n",
                c,
                vt,
                al,
                vt,
                al,
                op,
                vt,
                al,
            ).as_str(),
        );
        let ct = format(
            "{}int{}_t",
            if sg {
                ""
            } else {
                "u"
            },
            w,
        );
        let wide = if sg {
            "int64_t"
        } else {
            "uint64_t"
        };
        drv.push_str(
            format("void h{}({} *, const {} *, const {} *);\n", c, ct.as_str(), ct.as_str(), ct.as_str()).as_str(),
        );
        calls.push_str(
            format(
                "  for (int r = 0; r < 64; r++) {{\n    {} a[{}], b[{}], d[{}];\n    for (int k = 0; k < {}; k++) {{ a[k] = ({})next(); b[k] = ({})next(); }}\n    if (r == 0) {{\n      {} e[4] = {{ ({})((uint64_t)1 << {}), ({})~((uint64_t)1 << {}), ({})-1, 0 }};\n      {} f[4] = {{ e[0], e[0], ({})-1, e[1] }};\n      for (int k = 0; k < {} && k < 4; k++) {{ a[k] = e[k]; b[k] = f[k]; }}\n    }}\n    h{}(d, a, b);\n    for (int k = 0; k < {}; k++) if (d[k] != ({})((({})a[k] * ({})b[k]) >> {})) return {};\n  }}\n",
                ct.as_str(),
                n,
                n,
                n,
                n,
                ct.as_str(),
                ct.as_str(),
                ct.as_str(),
                ct.as_str(),
                w - 1,
                ct.as_str(),
                w - 1,
                ct.as_str(),
                ct.as_str(),
                ct.as_str(),
                n,
                c,
                n,
                ct.as_str(),
                wide,
                wide,
                w,
                c + 1,
            ).as_str(),
        );
    }
    lir.push_str(&fns);
    drv.push_str("int main(void) {\n");
    drv.push_str(&calls);
    drv.push_str("  return 0;\n}\n");
    assert_eq(run_native(&lir, &drv), 0);
    assert_eq(run_sse41(&lir, &drv), 0);
    assert_eq(run_wide(&lir, &drv), 0);
    assert_eq(run_zmm(&lir, &drv), 0);
}

// Lane quotients and remainders by constants as the optimizer gives them, their operands and constants in
// registers: high products by a wide constant or by a splat of a parameter (x86-64 multiplies the odd lanes
// by it unmoved), a sum with a lane shift by an immediate (arm64 USRA and SSRA, over a dying sum, a
// constant, a value read again after, or a loop's accumulator), a difference with a product (arm64 MLS,
// x86-64 `pmulld` with SSE4.1), constants of one repeated 2- or 4-byte element (arm64 DUP of the element).
@test
fn lane_divisions_by_constants_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @sdiv7 fn global
sym @udiv7 fn global
sym @urem10 fn global
sym @udiv3 fn global
sym @ssra fn global
sym @mulhs_by fn global
sym @usra_sum fn global
fn @sdiv7
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = wconst.v4i32 0x9249249392492493, 0x9249249392492493
  v3 = wconst.v4i32 0x200000002, 0x200000002
  v4 = wconst.v4i32 0x1f0000001f, 0x1f0000001f
  v5 = load.v4i32 v1 align 2
  v6 = mulhs.v4i32 v5, v2
  v7 = add.v4i32 v6, v5
  v8 = ashr.v4i32 v7, v3
  v9 = lshr.v4i32 v5, v4
  v10 = add.v4i32 v8, v9
  store v10, v0 align 2
  ret
fn @udiv7
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = wconst.v4i32 0x2492492524924925, 0x2492492524924925
  v3 = wconst.v4i32 0x100000001, 0x100000001
  v4 = wconst.v4i32 0x200000002, 0x200000002
  v5 = load.v4i32 v1 align 2
  v6 = mulhu.v4i32 v5, v2
  v7 = sub.v4i32 v5, v6
  v8 = lshr.v4i32 v7, v3
  v9 = add.v4i32 v8, v6
  v10 = lshr.v4i32 v9, v4
  store v10, v0 align 2
  ret
fn @urem10
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = wconst.v4i32 0xcccccccdcccccccd, 0xcccccccdcccccccd
  v3 = wconst.v4i32 0x300000003, 0x300000003
  v4 = wconst.v4i32 0xa0000000a, 0xa0000000a
  v5 = load.v4i32 v1 align 2
  v6 = mulhu.v4i32 v5, v2
  v7 = lshr.v4i32 v6, v3
  v8 = mul.v4i32 v7, v4
  v9 = sub.v4i32 v5, v8
  store v9, v0 align 2
  ret
fn @udiv3
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = wconst.v8i16 0xaaabaaabaaabaaab, 0xaaabaaabaaabaaab
  v3 = wconst.v8i16 0x1000100010001, 0x1000100010001
  v4 = wconst.v4i16 0x1234567812345678
  v5 = load.v8i16 v1 align 1
  v6 = mulhu.v8i16 v5, v2
  v7 = lshr.v8i16 v6, v3
  store v7, v0 align 1
  v8 = load.v4i16 v1+16 align 1
  v9 = add.v4i16 v8, v4
  store v9, v0+16 align 1
  ret
fn @ssra
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = wconst.v2i32 0x300000003
  v3 = wconst.v2i32 0x8765432187654321
  v4 = load.v2i32 v1 align 2
  v5 = load.v2i32 v1+8 align 2
  v6 = ashr.v2i32 v5, v2
  v7 = add.v2i32 v3, v6
  v8 = add.v2i32 v7, v4
  v9 = ashr.v2i32 v4, v2
  v10 = add.v2i32 v9, v5
  v11 = add.v2i32 v10, v5
  store v8, v0 align 2
  store v11, v0+8 align 2
  ret
fn @mulhs_by
  sig (ptr, ptr, i32) -> void
b0(v0: ptr, v1: ptr, v2: i32):
  v3 = splat.v4i32 v2
  v4 = load.v4i32 v1 align 2
  v5 = load.v4i32 v1+16 align 2
  v6 = mulhs.v4i32 v4, v3
  v7 = mulhu.v4i32 v5, v3
  v8 = add.v4i32 v6, v7
  store v8, v0 align 2
  ret
fn @usra_sum
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i32 0
  v4 = splat.v4i32 v3
  v5 = wconst.v4i32 0x500000005, 0x500000005
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  jmp b1(v6, v4, v1)
b1(v8: i64, v9: v4i32, v10: ptr):
  v11 = icmp.ult v8, v2
  br v11, b2, b3
b2:
  v12 = load.v4i32 v10 align 2
  v13 = lshr.v4i32 v12, v5
  v14 = add.v4i32 v9, v13
  v15 = add.i64 v8, v7
  v16 = ptradd v10+16
  jmp b1(v15, v14, v16)
b3:
  store v9, v0 align 2
  ret
)";
    let drv = M"(#include <stdint.h>
void sdiv7(int32_t *, const int32_t *);
void udiv7(uint32_t *, const uint32_t *);
void urem10(uint32_t *, const uint32_t *);
void udiv3(uint16_t *, const uint16_t *);
void ssra(int32_t *, const int32_t *);
void mulhs_by(uint32_t *, const int32_t *, int32_t);
void usra_sum(uint32_t *, const uint32_t *, int64_t);
static uint64_t s = 0x9E3779B97F4A7C15u;
static uint32_t next(void) { s = s * 6364136223846793005u + 1442695040888963407u; return (uint32_t)(s >> 29); }
int main(void) {
  for (int r = 0; r < 256; r++) {
    uint32_t u[12];
    for (int k = 0; k < 12; k++) u[k] = next();
    if (r == 0) { u[0] = 0; u[1] = 0x7FFFFFFFu; u[2] = 0x80000000u; u[3] = 0xFFFFFFFFu; u[4] = 7; u[5] = 0xFFFFFFF9u; u[6] = 9; u[7] = 10; }
    const int32_t *a = (const int32_t *)u;
    int32_t q[4];
    uint32_t p[4];
    uint16_t h[12];
    sdiv7(q, a);
    for (int k = 0; k < 4; k++) if (q[k] != a[k] / 7) return 1;
    udiv7(p, u);
    for (int k = 0; k < 4; k++) if (p[k] != u[k] / 7) return 2;
    urem10(p, u);
    for (int k = 0; k < 4; k++) if (p[k] != u[k] % 10) return 3;
    const uint16_t *w = (const uint16_t *)u;
    udiv3(h, w);
    for (int k = 0; k < 8; k++) if (h[k] != w[k] / 3) return 4;
    const uint16_t c[4] = {0x5678, 0x1234, 0x5678, 0x1234};
    for (int k = 0; k < 4; k++) if (h[8 + k] != (uint16_t)(w[8 + k] + c[k])) return 5;
    ssra(q, a);
    for (int k = 0; k < 2; k++) {
      uint32_t e = 0x87654321u + (uint32_t)(a[2 + k] >> 3) + (uint32_t)a[k];
      if ((uint32_t)q[k] != e || (uint32_t)q[2 + k] != (uint32_t)(a[k] >> 3) + 2u * (uint32_t)a[2 + k]) return 6;
    }
    int32_t m = (int32_t)u[8];
    mulhs_by(p, a, m);
    for (int k = 0; k < 4; k++) {
      uint32_t hs = (uint32_t)(((int64_t)a[k] * m) >> 32), hu = (uint32_t)(((uint64_t)u[4 + k] * (uint32_t)m) >> 32);
      if (p[k] != hs + hu) return 7;
    }
    usra_sum(p, u, 3);
    for (int k = 0; k < 4; k++) if (p[k] != (u[k] >> 5) + (u[4 + k] >> 5) + (u[8 + k] >> 5)) return 8;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_sse41(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Saturating sums and differences, absolute differences and widening sums of integer lanes, as the loop
// vectorizer makes them: in registers (arm64 UQADD, UABD, UADDLP and UADALP; x86-64 PADDUS, PSUBUS and
// their `or`, PMAXS less PMINS or, bytes without SSE4.1, the difference negated where the second is
// greater, PSADBW of an absolute difference or of zeros, then PADDQ), each lane width and sign, a loop's
// accumulator, and 32- and 64-byte vectors (in registers with AVX2 and AVX-512, else lane by lane).
@test
fn lane_idioms_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @sat fn global
sym @absd fn global
sym @sums fn global
sym @sad_loop fn global
sym @wide32 fn global
sym @wide64 fn global
fn @sat
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i8 v1 align 0
  v4 = load.v16i8 v2 align 0
  v5 = vop.saturating_add.v16i8 (v3, v4)
  store v5, v0 align 0
  v6 = vop.saturating_add.s.v16i8 (v3, v4)
  store v6, v0+16 align 0
  v7 = vop.saturating_sub.v16i8 (v3, v4)
  store v7, v0+32 align 0
  v8 = vop.saturating_sub.s.v16i8 (v3, v4)
  store v8, v0+48 align 0
  v9 = load.v8i16 v1 align 1
  v10 = load.v8i16 v2 align 1
  v11 = vop.saturating_add.v8i16 (v9, v10)
  store v11, v0+64 align 1
  v12 = vop.saturating_add.s.v8i16 (v9, v10)
  store v12, v0+80 align 1
  v13 = vop.saturating_sub.v8i16 (v9, v10)
  store v13, v0+96 align 1
  v14 = vop.saturating_sub.s.v8i16 (v9, v10)
  store v14, v0+112 align 1
  ret
fn @absd
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i8 v1 align 0
  v4 = load.v16i8 v2 align 0
  v5 = vop.abs_diff.v16i8 (v3, v4)
  store v5, v0 align 0
  v6 = vop.abs_diff.s.v16i8 (v3, v4)
  store v6, v0+16 align 0
  v7 = load.v8i16 v1 align 1
  v8 = load.v8i16 v2 align 1
  v9 = vop.abs_diff.v8i16 (v7, v8)
  store v9, v0+32 align 1
  v10 = vop.abs_diff.s.v8i16 (v7, v8)
  store v10, v0+48 align 1
  ret
fn @sums
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i8 v1 align 0
  v4 = load.v2i64 v0 align 3
  v5 = vsumw.v2i64 v4, v3
  store v5, v0 align 3
  v6 = load.v4i32 v0+16 align 2
  v7 = vsumw.v4i32 v6, v3
  store v7, v0+16 align 2
  v8 = load.v8i16 v1 align 1
  v9 = load.v4i32 v0+32 align 2
  v10 = vsumw.v4i32 v9, v8
  store v10, v0+32 align 2
  v11 = load.v2i64 v0+48 align 3
  v12 = vsumw.v2i64 v11, v8
  store v12, v0+48 align 3
  v13 = load.v4i32 v1 align 2
  v14 = load.v2i64 v0+64 align 3
  v15 = vsumw.v2i64 v14, v13
  store v15, v0+64 align 3
  v16 = load.v16i8 v2 align 0
  v17 = vop.abs_diff.v16i8 (v3, v16)
  v18 = load.v2i64 v0+80 align 3
  v19 = vsumw.v2i64 v18, v17
  store v19, v0+80 align 3
  v20 = load.v8i16 v0+96 align 1
  v21 = vsumw.v8i16 v20, v3
  store v21, v0+96 align 1
  ret
fn @sad_loop
  sig (ptr, ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = load.v2i64 v0 align 3
  jmp b1(v4, v6, v1, v2)
b1(v7: i64, v8: v2i64, v9: ptr, v10: ptr):
  v11 = icmp.ult v7, v3
  br v11, b2, b3
b2:
  v12 = load.v16i8 v9 align 0
  v13 = load.v16i8 v10 align 0
  v14 = vop.abs_diff.v16i8 (v12, v13)
  v15 = vsumw.v2i64 v8, v14
  v16 = add.i64 v7, v5
  v17 = ptradd v9+16
  v18 = ptradd v10+16
  jmp b1(v16, v15, v17, v18)
b3:
  store v8, v0 align 3
  ret
fn @wide32
  sig (ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.v32i8 v1 align 0
  v5 = load.v32i8 v2 align 0
  v6 = vop.saturating_add.v32i8 (v4, v5)
  store v6, v0 align 0
  v7 = vop.abs_diff.v32i8 (v4, v5)
  store v7, v0+32 align 0
  v8 = vop.abs_diff.s.v32i8 (v4, v5)
  store v8, v0+64 align 0
  v9 = load.v4i64 v3 align 3
  v10 = vsumw.v4i64 v9, v7
  store v10, v3 align 3
  ret
fn @wide64
  sig (ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.v64i8 v1 align 0
  v5 = load.v64i8 v2 align 0
  v6 = vop.saturating_sub.v64i8 (v4, v5)
  store v6, v0 align 0
  v7 = vop.abs_diff.v64i8 (v4, v5)
  store v7, v0+64 align 0
  v8 = vop.abs_diff.s.v64i8 (v4, v5)
  store v8, v0+128 align 0
  v9 = load.v8i64 v3 align 3
  v10 = vsumw.v8i64 v9, v4
  store v10, v3 align 3
  ret
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
void sat(uint8_t *, const uint8_t *, const uint8_t *);
void absd(uint8_t *, const uint8_t *, const uint8_t *);
void sums(uint8_t *, const uint8_t *, const uint8_t *);
void sad_loop(uint64_t *, const uint8_t *, const uint8_t *, int64_t);
void wide32(uint8_t *, const uint8_t *, const uint8_t *, uint64_t *);
void wide64(uint8_t *, const uint8_t *, const uint8_t *, uint64_t *);
static uint64_t s = 0x9E3779B97F4A7C15u;
static uint64_t next(void) { s = s * 6364136223846793005u + 1442695040888963407u; return s; }
static int64_t clamp(int64_t v, int64_t lo, int64_t hi) { return v < lo ? lo : v > hi ? hi : v; }
static uint64_t dist(int64_t x, int64_t y) { return (uint64_t)(x > y ? x - y : y - x); }
int main(void) {
  for (int r = 0; r < 64; r++) {
    uint8_t a[128], b[128], o[256];
    uint16_t a16[8], b16[8], o16[32];
    uint32_t a32[4], o32[12];
    uint64_t acc[16], o64[16];
    for (int k = 0; k < 128; k++) { a[k] = (uint8_t)(next() >> 56); b[k] = (uint8_t)(next() >> 56); }
    if (r == 0) for (int k = 0; k < 128; k++) { a[k] = (uint8_t)(k & 1 ? 0xFF : k * 2); b[k] = (uint8_t)(k & 2 ? 0x80 : 0x7F - k); }
    memcpy(a16, a, 16); memcpy(b16, b, 16); memcpy(a32, a, 16);
    sat(o, a, b);
    memcpy(o16, o + 64, 64);
    for (int k = 0; k < 16; k++) {
      if (o[k] != clamp(a[k] + b[k], 0, 255)) return 1;
      if ((int8_t)o[16 + k] != clamp((int8_t)a[k] + (int8_t)b[k], -128, 127)) return 2;
      if (o[32 + k] != clamp(a[k] - b[k], 0, 255)) return 3;
      if ((int8_t)o[48 + k] != clamp((int8_t)a[k] - (int8_t)b[k], -128, 127)) return 4;
    }
    for (int k = 0; k < 8; k++) {
      if (o16[k] != clamp(a16[k] + b16[k], 0, 65535)) return 5;
      if ((int16_t)o16[8 + k] != clamp((int16_t)a16[k] + (int16_t)b16[k], -32768, 32767)) return 6;
      if (o16[16 + k] != clamp(a16[k] - b16[k], 0, 65535)) return 7;
      if ((int16_t)o16[24 + k] != clamp((int16_t)a16[k] - (int16_t)b16[k], -32768, 32767)) return 8;
    }
    absd(o, a, b);
    memcpy(o16, o + 32, 32);
    for (int k = 0; k < 16; k++) {
      if (o[k] != dist(a[k], b[k])) return 9;
      if (o[16 + k] != (uint8_t)dist((int8_t)a[k], (int8_t)b[k])) return 10;
    }
    for (int k = 0; k < 8; k++) {
      if (o16[k] != dist(a16[k], b16[k])) return 11;
      if (o16[8 + k] != (uint16_t)dist((int16_t)a16[k], (int16_t)b16[k])) return 12;
    }
    for (int k = 0; k < 16; k++) acc[k] = next();
    memcpy(o, acc, 128);
    sums(o, a, b);
    memcpy(o64, o, 128);
    const uint32_t *acc32 = (const uint32_t *)acc;
    const uint16_t *acc16 = (const uint16_t *)acc;
    memcpy(o32, o + 16, 48);
    memcpy(o16, o + 96, 16);
    for (int k = 0; k < 2; k++) {
      uint64_t e = acc[k], f = acc[6 + k], g = acc[8 + k], h = acc[10 + k];
      for (int j = 0; j < 8; j++) { e += a[8 * k + j]; h += dist(a[8 * k + j], b[8 * k + j]); }
      for (int j = 0; j < 4; j++) f += a16[4 * k + j];
      for (int j = 0; j < 2; j++) g += a32[2 * k + j];
      if (o64[k] != e) return 13;
      if (o64[6 + k] != f) return 16;
      if (o64[8 + k] != g) return 17;
      if (o64[10 + k] != h) return 18;
    }
    for (int k = 0; k < 4; k++) {
      uint32_t e = acc32[4 + k] + a[4 * k] + a[4 * k + 1] + a[4 * k + 2] + a[4 * k + 3];
      uint32_t f = acc32[8 + k] + a16[2 * k] + a16[2 * k + 1];
      if (o32[k] != e) return 14;
      if (o32[4 + k] != f) return 15;
    }
    for (int k = 0; k < 8; k++) if (o16[k] != (uint16_t)(acc16[48 + k] + a[2 * k] + a[2 * k + 1])) return 19;
    uint64_t sl[2] = {acc[0], acc[1]};
    sad_loop(sl, a, b, 8);
    for (int k = 0; k < 2; k++) {
      uint64_t e = acc[k];
      for (int v = 0; v < 8; v++) for (int j = 0; j < 8; j++) e += dist(a[16 * v + 8 * k + j], b[16 * v + 8 * k + j]);
      if (sl[k] != e) return 20;
    }
    uint64_t w[8];
    memcpy(w, acc, 64);
    wide32(o, a, b, w);
    for (int k = 0; k < 32; k++) {
      if (o[k] != clamp(a[k] + b[k], 0, 255)) return 21;
      if (o[32 + k] != dist(a[k], b[k])) return 22;
      if (o[64 + k] != (uint8_t)dist((int8_t)a[k], (int8_t)b[k])) return 23;
    }
    for (int k = 0; k < 4; k++) {
      uint64_t e = acc[k];
      for (int j = 0; j < 8; j++) e += dist(a[8 * k + j], b[8 * k + j]);
      if (w[k] != e) return 24;
    }
    memcpy(w, acc, 64);
    wide64(o, a, b, w);
    for (int k = 0; k < 64; k++) {
      if (o[k] != clamp(a[k] - b[k], 0, 255)) return 25;
      if (o[64 + k] != dist(a[k], b[k])) return 26;
      if (o[128 + k] != (uint8_t)dist((int8_t)a[k], (int8_t)b[k])) return 27;
    }
    for (int k = 0; k < 8; k++) {
      uint64_t e = acc[k];
      for (int j = 0; j < 8; j++) e += a[8 * k + j];
      if (w[k] != e) return 28;
    }
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_sse41(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_zmm(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// wasm32 keeps a value the next instruction reads on the operand stack: neither `local.set` nor
// `local.get` when nothing reads it again, `local.tee` when an instruction does; an equality with 0 is
// `eqz`; a body that ends in its return ends without it. Each runs as before.
@test
fn wasm_values_stay_on_the_stack() {
    let lir = M"(lir ptr 8
sym @sq1 fn global
sym @tw fn global
sym @isz fn global
fn @sq1
  sig (i32) -> i32
b0(v0: i32):
  v1 = mul.i32 v0, v0
  v2 = iconst.i32 1
  v3 = add.i32 v1, v2
  ret v3
fn @tw
  sig (i32) -> i32
b0(v0: i32):
  v1 = mul.i32 v0, v0
  v2 = add.i32 v1, v1
  ret v2
fn @isz
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  v3 = zext.i32 v2
  ret v3
)";
    let mut obj = Vector::<u8>::new();
    let t = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&t, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // local.get 0, local.get 0, i32.mul, then: i32.const 1, i32.add, end; local.tee 0 (the parameter's
    // local, free past the product), local.get 0, i32.add, end; and local.get 0, i32.eqz, end.
    let sq1: [u8; 9] = [0x20, 0x00, 0x20, 0x00, 0x6C, 0x41, 0x01, 0x6A, 0x0B];
    let tw: [u8; 11] = [0x20, 0x00, 0x20, 0x00, 0x6C, 0x22, 0x00, 0x20, 0x00, 0x6A, 0x0B];
    let isz: [u8; 4] = [0x20, 0x00, 0x45, 0x0B];
    assert(holds(&obj, sq1[0..9]), "sq1");
    assert(holds(&obj, tw[0..11]), "tw");
    assert(holds(&obj, isz[0..4]), "isz");
    let drv = M"(#include <stdint.h>
int32_t sq1(int32_t);
int32_t tw(int32_t);
int32_t isz(int32_t);
int main(void) {
  for (int32_t x = -3; x < 4; x++) {
    if (sq1(x) != x * x + 1 || tw(x) != 2 * x * x || isz(x) != (x == 0)) return 1;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32 locals: a loop's parameters take the entry parameters' locals their first edge passes, so that edge
// and an exit's edge into a block that returns its parameter move nothing; a truncation of a value that
// fits, or one a select takes only where its condition bounds the value, masks nothing; a parameter one
// instruction reads right after its only edge, and a value a return reads right after its write, stay on
// the stack; a comparison only
// a select reads is computed at the select, inverted when a constant true side goes second. Each runs as
// before.
@test
fn wasm_locals_follow_their_values() {
    let lir = M"(lir ptr 8
sym @gcd fn global
sym @sat fn global
sym @hi8 fn global
sym @mid8 fn global
sym @pick fn global
sym @sat2 fn global
sym @sw fn global
fn @gcd
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b3, b1(v0, v1)
b1(v4: i32, v5: i32):
  v6 = urem.i32 v4, v5
  v7 = icmp.eq v6, v2
  br v7, b2(v5), b1(v5, v6)
b2(v8: i32):
  ret v8
b3:
  ret v0
fn @sat
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = iconst.i32 255
  v3 = iconst.i8 -1
  v4 = zext.i32 v0
  v5 = zext.i32 v1
  v6 = add.i32 v4, v5
  v7 = trunc.i8 v6
  v8 = icmp.ugt v6, v2
  v9 = select.i8 v8, v3, v7
  ret v9
fn @hi8
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 24
  v2 = lshr.i32 v0, v1
  v3 = trunc.i8 v2
  ret v3
fn @mid8
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 16
  v2 = lshr.i32 v0, v1
  v3 = trunc.i8 v2
  ret v3
fn @pick
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 7
  v2 = iconst.i32 0
  v3 = icmp.eq v0, v2
  br v3, b1(v1), b2
b1(v4: i32):
  ret v4
b2:
  v5 = iconst.i32 9
  ret v5
fn @sat2
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = iconst.i32 256
  v3 = iconst.i8 -1
  v4 = zext.i32 v0
  v5 = zext.i32 v1
  v6 = add.i32 v4, v5
  v7 = trunc.i8 v6
  v8 = icmp.ult v6, v2
  v9 = select.i8 v8, v7, v3
  ret v9
fn @sw
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 2
  v3 = iconst.i32 5
  v4 = iconst.i32 3
  v5 = iconst.i32 1
  switch v0 [0 -> b4, 1 -> b3, 2 -> b2] else b1
b1:
  v6 = sub.i32 v1, v2
  ret v6
b2:
  v7 = xor.i32 v1, v3
  ret v7
b3:
  v8 = mul.i32 v1, v4
  ret v8
b4:
  v9 = add.i32 v1, v5
  ret v9
)";
    let mut obj = Vector::<u8>::new();
    let t = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&t, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // pick: if, i32.const 7, return: the edge's write and the return's read of the parameter go.
    let pick: [u8; 5] = [0x04, 0x40, 0x41, 0x07, 0x0F];
    assert(holds(&obj, pick[0..5]), "pick");
    // gcd: end of the early return, loop, local.get 0, local.get 1, i32.rem_u (no copy into the loop's
    // locals); i32.eqz, if, local.get 1, return (no copy into the exit's).
    let gcd_in: [u8; 8] = [0x0B, 0x03, 0x40, 0x20, 0x00, 0x20, 0x01, 0x70];
    let gcd_out: [u8; 6] = [0x45, 0x04, 0x40, 0x20, 0x01, 0x0F];
    // sat: local.get 0, local.get 1, i32.add, local.tee 1, i32.const 255, local.get 1, i32.const 255,
    // i32.le_u, select, end.
    let sat: [u8; 17] = [
        0x20,
        0x00,
        0x20,
        0x01,
        0x6A,
        0x22,
        0x01,
        0x41,
        0xFF,
        0x01,
        0x20,
        0x01,
        0x41,
        0xFF,
        0x01,
        0x4D,
        0x1B,
    ];
    // hi8: local.get 0, i32.const 24, i32.shr_u, end; mid8 masks: i32.const 16, i32.shr_u, i32.const 255,
    // i32.and.
    // sat2: i32.add, local.tee 1, i32.const 255, local.get 1, i32.const 256, i32.lt_u, select.
    let sat2: [u8; 13] = [0x6A, 0x22, 0x01, 0x41, 0xFF, 0x01, 0x20, 0x01, 0x41, 0x80, 0x02, 0x49, 0x1B];
    // sw: local.get 1, i32.const 1, i32.add, return: the sum, whose local the switch's value had, stays
    // on the stack though the next compare reads that local.
    let sw: [u8; 6] = [0x20, 0x01, 0x41, 0x01, 0x6A, 0x0F];
    let hi8: [u8; 6] = [0x20, 0x00, 0x41, 0x18, 0x76, 0x0B];
    let mid8: [u8; 7] = [0x41, 0x10, 0x76, 0x41, 0xFF, 0x01, 0x71];
    assert(holds(&obj, gcd_in[0..8]), "gcd's loop");
    assert(holds(&obj, gcd_out[0..6]), "gcd's exit");
    assert(holds(&obj, sat[0..17]), "sat");
    assert(holds(&obj, sat2[0..13]), "sat2");
    assert(holds(&obj, sw[0..6]), "sw");
    assert(holds(&obj, hi8[0..6]), "hi8");
    assert(holds(&obj, mid8[0..7]), "mid8");
    let drv = M"(#include <stdint.h>
uint32_t gcd(uint32_t, uint32_t);
uint8_t sat(uint8_t, uint8_t);
uint8_t hi8(uint32_t);
uint8_t mid8(uint32_t);
int32_t pick(int32_t);
uint8_t sat2(uint8_t, uint8_t);
uint32_t sw(uint32_t, uint32_t);
static uint32_t ref(uint32_t a, uint32_t b) { while (b) { uint32_t r = a % b; a = b; b = r; } return a; }
int main(void) {
  for (uint32_t a = 0; a < 40; a++) {
    for (uint32_t b = 0; b < 40; b++) {
      if (gcd(a * 7, b * 3) != ref(a * 7, b * 3)) return 1;
      unsigned s = (a * 13 + b * 7) & 255, u = (a * 5 + b * 11) & 255;
      if (sat(s, u) != (s + u > 255 ? 255 : s + u) || sat2(s, u) != sat(s, u)) return 2;
      uint32_t x = a * 0x9E3779B9u + b * 0x85EBCA6Bu;
      if (hi8(x) != (x >> 24) || mid8(x) != ((x >> 16) & 255)) return 3;
      if (pick((int32_t)a - 3) != (a == 3 ? 7 : 9)) return 4;
      uint32_t e = a % 5;
      if (sw(e, b) != (e == 0 ? b + 1 : e == 1 ? b * 3 : e == 2 ? (b ^ 5) : b - 2)) return 5;
    }
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// x86-64: a commutative operation whose result the return's part takes writes over the operand already in
// that register (`or rax, rdx`, no copy after); a loop's products that replace its header parameters share
// their registers in the plan, so the invariant bound and the exit's parameters keep registers too (no
// frame for slots). Each runs as before.
@test
fn x86_results_and_loop_steps_keep_their_registers() {
    let lir = M"(lir ptr 8
sym @dm fn global
sym @fact fn global
fn @dm
  layout l0 size 8 align 2 [0 i32, 4 i32]
  sig (i32, i32) -> l0
b0(v0: i32, v1: i32, v2: ptr):
  v3 = iconst.i64 32
  v4 = udiv.i32 v0, v1
  v5 = mul.i32 v4, v1
  v6 = sub.i32 v0, v5
  v7 = zext.i64 v6
  v8 = shl.i64 v7, v3
  v9 = zext.i64 v4
  v10 = or.i64 v8, v9
  store v10, v2 align 2
  ret
fn @fact
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 0
  v3 = iconst.i64 -4
  v4 = and.i64 v0, v3
  v5 = icmp.ne v4, v2
  br v5, b3, b2(v0, v1)
b1(v6: i64, v7: i64):
  v8 = mul.i64 v7, v6
  v9 = sub.i64 v6, v1
  v10 = icmp.eq v9, v2
  br v10, b7, b1(v9, v8)
b2(v11: i64, v12: i64):
  v13 = icmp.eq v11, v2
  br v13, b6(v12), b1(v11, v12)
b3:
  v14 = sub.i64 v0, v4
  v15 = iconst.i64 2
  v16 = iconst.i64 3
  v17 = iconst.i64 4
  jmp b4(v0, v1, v1, v1, v1)
b4(v18: i64, v19: i64, v20: i64, v21: i64, v22: i64):
  v23 = sub.i64 v18, v1
  v24 = sub.i64 v18, v15
  v25 = sub.i64 v18, v16
  v26 = mul.i64 v19, v18
  v27 = mul.i64 v20, v23
  v28 = mul.i64 v21, v24
  v29 = mul.i64 v22, v25
  v30 = sub.i64 v18, v17
  v31 = icmp.ugt v30, v14
  br v31, b4(v30, v26, v27, v28, v29), b5
b5:
  v32 = mul.i64 v26, v27
  v33 = mul.i64 v32, v28
  v34 = mul.i64 v33, v29
  jmp b2(v14, v34)
b6(v35: i64):
  ret v35
b7:
  ret v8
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    // dm: or rax, rdx; leave; ret. fact: no `sub rsp, imm8` (no slot).
    let orr: [u8; 5] = [0x48, 0x09, 0xD0, 0xC9, 0xC3];
    let sub_rsp: [u8; 3] = [0x48, 0x83, 0xEC];
    assert(holds(&obj, orr[0..5]), "dm's or");
    assert(!holds(&obj, sub_rsp[0..3]), "fact's slots");
    let drv = M"(#include <stdint.h>
struct qr { uint32_t q, r; };
struct qr dm(uint32_t, uint32_t);
uint64_t fact(uint64_t);
int main(void) {
  for (uint32_t a = 0; a < 50; a++) {
    struct qr x = dm(a * 977u + 13u, a % 7u + 1u);
    if (x.q != (a * 977u + 13u) / (a % 7u + 1u) || x.r != (a * 977u + 13u) % (a % 7u + 1u)) return 1;
    uint64_t f = 1;
    for (uint64_t k = 1; k <= a; k++) f *= k;
    if (fact(a) != f) return 2;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32: an edge that passes one value to two parameters of a loop header, the value live on past the
// loop on another path: each parameter takes its own local, though the value's local may go to one.
@test
fn wasm_one_argument_to_two_parameters_keeps_two_locals() {
    let lir = M"(lir ptr 8
sym @two fn global
fn @two
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.sle v0, v2
  br v3, b4, b1(v2, v1, v1)
b1(v4: i32, v5: i32, v6: i32):
  v7 = icmp.slt v4, v0
  br v7, b2, b3
b2:
  v8 = add.i32 v5, v4
  v9 = iconst.i32 1
  v10 = shl.i32 v6, v9
  v11 = add.i32 v10, v9
  v12 = add.i32 v4, v9
  jmp b1(v12, v8, v11)
b3:
  v13 = iconst.i32 1000
  v14 = mul.i32 v5, v13
  v15 = add.i32 v14, v6
  ret v15
b4:
  v16 = sub.i32 v2, v1
  ret v16
)";
    let drv = M"(#include <stdint.h>
int32_t two(int32_t, int32_t);
int main(void) {
  return two(5, 3) == 13127 && two(0, 3) == -3 && two(2, 10) == 11043 ? 0 : 1;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// Whether `bytes` holds `seq` at some offset.
const fn holds(bytes: &Vector<u8>, seq: []u8) bool {
    let n = seq.len();
    if bytes.len() < n {
        return false;
    }
    for at in 0..bytes.len() - n + 1 {
        let mut k: usize = 0;
        while k < n && bytes[at + k] == seq[k] {
            k += 1;
        }
        if k == n {
            return true;
        }
    }
    return false;
}

// A body whose one call is in a rare block, with aggregates in registers that its entry stores into slots,
// after a body of more blocks: the stores use the frame, so the frame is set up at the entry, not on the
// edge into the rare block (no shrink-wrapping).
@test
fn register_aggregates_stored_at_entry_keep_the_frame() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @steps fn global
sym @fail fn global
sym @need fn global
fn @steps
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 3
  v3 = icmp.ult v0, v2
  br v3, b1, b2
b1:
  v4 = add.i64 v0, v1
  jmp b3(v4)
b2:
  v5 = sub.i64 v0, v1
  jmp b3(v5)
b3(v6: i64):
  v7 = icmp.eq v6, v2
  br v7, b4, b5
b4:
  v8 = mul.i64 v6, v2
  jmp b6(v8)
b5:
  v9 = xor.i64 v6, v2
  jmp b6(v9)
b6(v10: i64):
  ret v10
fn @need
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (ptr, l0, ptr, i32, i8, l0) -> i8
b0(v0: ptr, v1: ptr, v2: ptr, v3: i32, v4: i8, v5: ptr):
  br v4, b1, b2
b1:
  v6 = iconst.i8 1
  ret v6
b2: unlikely
  v7 = call.i8 @fail(v0, v1, v2, v3, v5) : (ptr, l0, ptr, i32, l0) -> i8
  ret v7
)";
    let drv = M"(#include <stdint.h>
struct S { const char *p; int64_t n; };
int64_t steps(int64_t);
int8_t need(void *, struct S, void *, int32_t, int8_t, struct S);
int8_t fail(void *c, struct S name, void *b, int32_t i, struct S what) {
  return (int8_t)(name.n + what.n + i + (c == b) + name.p[0] - what.p[0]);
}
int main(void) {
  struct S a = {"x", 5}, w = {"y", 7};
  int x = 0;
  if (steps(1) != 1 || steps(2) != 9 || steps(5) != 7) return 1;
  if (need(&x, a, &x, 2, 1, w) != 1) return 2;
  if (need(&x, a, &x, 2, 0, w) != 5 + 7 + 2 + 1 - 1) return 3;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Aggregates a call takes in registers, built by stores into a slot no other access reads: the stores'
// values go to the argument registers (the last of each part, a constant, a float part, a slot two calls
// share); a slot read after the call keeps its stores, also one a call takes twice. A runtime call (`memset`) takes its operands from
// their registers, its fill byte extended.
@test
fn relayed_aggregate_arguments_and_runtime_calls_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @take fn global
sym @takef fn global
sym @relay fn global
sym @kept fn global
sym @take2 fn global
sym @peek fn global
sym @twice fn global
sym @fill fn global
fn @relay
  layout l0 size 16 align 3 [0 i64, 8 i64]
  layout l1 size 16 align 3 [0 f64, 8 i64]
  sig (i64, i64, f64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: i64, v1: i64, v2: f64):
  v3 = slotaddr s0
  v4 = iconst.i64 7
  store v0, v3 align 3
  store v4, v3+8 align 3
  store v1, v3+8 align 3
  v5 = call.i64 @take(v3, v0) : (l0, i64) -> i64
  store v5, v3 align 3
  store v4, v3+8 align 3
  v6 = call.i64 @take(v3, v1) : (l0, i64) -> i64
  v7 = slotaddr s1
  store v2, v7 align 3
  store v6, v7+8 align 3
  v8 = call.i64 @takef(v7) : (l1) -> i64
  v9 = add.i64 v8, v5
  ret v9
fn @kept
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  store v0, v1+8 align 3
  v2 = call.i64 @take(v1, v0) : (l0, i64) -> i64
  v3 = load.i64 v1+8 align 3
  v4 = add.i64 v2, v3
  ret v4
fn @twice
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 7
  store v0, v1 align 3
  store v2, v1+8 align 3
  v3 = call.i64 @take2(v1, v1) : (l0, l0) -> i64
  v4 = call.i64 @peek(v1) : (ptr) -> i64
  v5 = load.i64 v1+8 align 3
  v6 = add.i64 v3, v4
  v7 = add.i64 v6, v5
  ret v7
fn @fill
  sig (ptr, i32, i64) -> void
b0(v0: ptr, v1: i32, v2: i64):
  v3 = trunc.i8 v1
  memset v0, v3, v2
  ret
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
struct P { int64_t a, b; };
struct Q { double d; int64_t b; };
int64_t relay(int64_t, int64_t, double);
int64_t kept(int64_t);
int64_t twice(int64_t);
void fill(unsigned char *, int, int64_t);
int64_t take(struct P p, int64_t k) { return p.a * 3 + p.b * 5 + k; }
int64_t take2(struct P p, struct P q) { return p.a * 3 + q.b * 5; }
int64_t peek(const struct P *p) { return p->a * 11 + p->b; }
int64_t takef(struct Q q) { return (int64_t)(q.d * 2) + q.b; }
int main(void) {
  int64_t t1 = 11 * 3 + 13 * 5 + 11;
  int64_t t2 = t1 * 3 + 7 * 5 + 13;
  if (relay(11, 13, 2.5) != 5 + t2 + t1) return 1;
  if (kept(4) != 4 * 3 + 4 * 5 + 4 + 4) return 2;
  if (twice(4) != 4 * 3 + 7 * 5 + 4 * 11 + 7 + 7) return 4;
  unsigned char b[40];
  memset(b, 1, sizeof b);
  fill(b + 3, 0x1A5, 29);
  for (int k = 0; k < 40; k++) {
    if (b[k] != (k >= 3 && k < 32 ? 0xA5 : 1)) return 3;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Float loop values across calls: callee-saved xmm homes under Microsoft x64 (the prologue saves them, so
// the C caller's live doubles survive), memory under System V, v8..v15 on arm64.
@test
fn float_loop_values_live_across_calls() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @g fn global\nsym @fl fn global\nfn @fl\n  sig (i64) -> f64\nb0(v0: i64):\n  v1 = iconst.i64 0\n  v2 = fconst.f64 0x3ff0000000000000\n  v3 = fconst.f64 0x4000000000000000\n  jmp b1(v1, v2, v3, v3)\nb1(v4: i64, v5: f64, v6: f64, v7: f64):\n  v8 = call.f64 @g(v4) : (i64) -> f64\n  v9 = fadd.f64 v5, v8\n  v10 = fmul.f64 v6, v3\n  v11 = fsub.f64 v7, v8\n  v12 = iconst.i64 1\n  v13 = add.i64 v4, v12\n  v14 = icmp.slt v13, v0\n  br v14, b1(v13, v9, v10, v11), b2\nb2:\n  v15 = fadd.f64 v9, v10\n  v16 = fadd.f64 v15, v11\n  ret v16\n";
    let drv = "#include <stdint.h>\ndouble fl(int64_t);\ndouble g(int64_t i) { return (double)i * 0.5; }\nint main(void) {\n  double s = 0, t = 1, u = 3, w = 7;\n  for (int k = 0; k < 4; k++) {\n    double r = fl(10);\n    s += r;\n    t *= 1.5;\n    u -= 0.25;\n    w += t;\n  }\n  return s == 4 * 2051.0 && t == 5.0625 && u == 2.0 && w == 19.1875 ? 0 : 1;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A scalar in every lane (`splat`), for each lane type, of 8, 16 and 32 bytes: the vector's bytes and
// not one past them.
@test
fn splats_of_every_lane_type_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @b16 fn global\nsym @h8 fn global\nsym @w4 fn global\nsym @d2 fn global\nsym @f4 fn global\nsym @g2 fn global\nsym @b8 fn global\nsym @f2 fn global\nsym @g4 fn global\nfn @b16\n  sig (ptr, i8) -> void\nb0(v0: ptr, v1: i8):\n  v2 = splat.v16i8 v1\n  store v2, v0 align 0\n  ret\nfn @h8\n  sig (ptr, i16) -> void\nb0(v0: ptr, v1: i16):\n  v2 = splat.v8i16 v1\n  store v2, v0 align 0\n  ret\nfn @w4\n  sig (ptr, i32) -> void\nb0(v0: ptr, v1: i32):\n  v2 = splat.v4i32 v1\n  store v2, v0 align 0\n  ret\nfn @d2\n  sig (ptr, i64) -> void\nb0(v0: ptr, v1: i64):\n  v2 = splat.v2i64 v1\n  store v2, v0 align 0\n  ret\nfn @f4\n  sig (ptr, f32) -> void\nb0(v0: ptr, v1: f32):\n  v2 = splat.v4f32 v1\n  store v2, v0 align 0\n  ret\nfn @g2\n  sig (ptr, f64) -> void\nb0(v0: ptr, v1: f64):\n  v2 = splat.v2f64 v1\n  store v2, v0 align 0\n  ret\nfn @b8\n  sig (ptr, i8) -> void\nb0(v0: ptr, v1: i8):\n  v2 = splat.v8i8 v1\n  store v2, v0 align 0\n  ret\nfn @f2\n  sig (ptr, f32) -> void\nb0(v0: ptr, v1: f32):\n  v2 = splat.v2f32 v1\n  store v2, v0 align 0\n  ret\nfn @g4\n  sig (ptr, f64) -> void\nb0(v0: ptr, v1: f64):\n  v2 = splat.v4f64 v1\n  store v2, v0 align 0\n  ret\n";
    let drv = "#include <stdint.h>\nvoid b16(void *, int8_t);\nvoid h8(void *, int16_t);\nvoid w4(void *, int32_t);\nvoid d2(void *, int64_t);\nvoid f4(void *, float);\nvoid g2(void *, double);\nvoid b8(void *, int8_t);\nvoid f2(void *, float);\nvoid g4(void *, double);\nint main(void) {\n  int r = 0;\n  { int8_t a[17] = {0}; b16(a, -7); for (int i = 0; i < 16; i++) if (a[i] != -7) r = 1; }\n  { int8_t a[17] = {0}; b16(a, -7); if (a[16] != 0) r = 20; }\n  { int16_t a[9] = {0}; h8(a, -1234); for (int i = 0; i < 8; i++) if (a[i] != -1234) r = 2; }\n  { int16_t a[9] = {0}; h8(a, -1234); if (a[8] != 0) r = 21; }\n  { int32_t a[5] = {0}; w4(a, -123456789); for (int i = 0; i < 4; i++) if (a[i] != -123456789) r = 3; }\n  { int32_t a[5] = {0}; w4(a, -123456789); if (a[4] != 0) r = 22; }\n  { int64_t a[3] = {0}; d2(a, INT64_C(-1234567890123)); for (int i = 0; i < 2; i++) if (a[i] != INT64_C(-1234567890123)) r = 4; }\n  { int64_t a[3] = {0}; d2(a, INT64_C(-1234567890123)); if (a[2] != 0) r = 23; }\n  { float a[5] = {0}; f4(a, 1.5f); for (int i = 0; i < 4; i++) if (a[i] != 1.5f) r = 5; }\n  { float a[5] = {0}; f4(a, 1.5f); if (a[4] != 0) r = 24; }\n  { double a[3] = {0}; g2(a, -2.25); for (int i = 0; i < 2; i++) if (a[i] != -2.25) r = 6; }\n  { double a[3] = {0}; g2(a, -2.25); if (a[2] != 0) r = 25; }\n  { int8_t a[9] = {0}; b8(a, -7); for (int i = 0; i < 8; i++) if (a[i] != -7) r = 7; }\n  { int8_t a[9] = {0}; b8(a, -7); if (a[8] != 0) r = 26; }\n  { float a[3] = {0}; f2(a, 1.5f); for (int i = 0; i < 2; i++) if (a[i] != 1.5f) r = 8; }\n  { float a[3] = {0}; f2(a, 1.5f); if (a[2] != 0) r = 27; }\n  { double a[5] = {0}; g4(a, -2.25); for (int i = 0; i < 4; i++) if (a[i] != -2.25) r = 9; }\n  { double a[5] = {0}; g4(a, -2.25); if (a[4] != 0) r = 28; }\n  return r;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Six sums a loop updates on one side of a branch, then passes through a block that jumps back to the
// header: that block's parameters share the header parameters' registers (`Live::assign`) or slots (`back_share`), and
// the updates write them in place.
@test
fn sums_through_a_join_into_the_loop_header_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @acc fn global\nfn @acc\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 0\n  v2 = iconst.i64 1\n  v3 = iconst.i64 3\n  v4 = iconst.i64 5\n  jmp b1(v1, v1, v1, v1, v1, v1, v1)\nb1(v5: i64, v6: i64, v7: i64, v8: i64, v9: i64, v10: i64, v11: i64):\n  v12 = icmp.slt v5, v0\n  br v12, b2, b5\nb2:\n  v13 = and.i64 v5, v2\n  v14 = icmp.ne v13, v1\n  br v14, b3, b4(v6, v7, v8, v9, v10, v11)\nb3:\n  v15 = add.i64 v6, v5\n  v16 = add.i64 v7, v3\n  v17 = add.i64 v8, v13\n  v18 = mul.i64 v5, v4\n  v19 = add.i64 v9, v18\n  v20 = sub.i64 v10, v5\n  v21 = xor.i64 v11, v5\n  jmp b4(v15, v16, v17, v19, v20, v21)\nb4(v22: i64, v23: i64, v24: i64, v25: i64, v26: i64, v27: i64):\n  v28 = add.i64 v5, v2\n  jmp b1(v28, v22, v23, v24, v25, v26, v27)\nb5:\n  v29 = mul.i64 v7, v3\n  v30 = mul.i64 v8, v4\n  v31 = iconst.i64 7\n  v32 = mul.i64 v9, v31\n  v33 = iconst.i64 11\n  v34 = mul.i64 v10, v33\n  v35 = iconst.i64 13\n  v36 = mul.i64 v11, v35\n  v37 = add.i64 v6, v29\n  v38 = add.i64 v37, v30\n  v39 = add.i64 v38, v32\n  v40 = add.i64 v39, v34\n  v41 = add.i64 v40, v36\n  ret v41\n";
    let drv = "#include <stdint.h>\nint64_t acc(int64_t);\nstatic int64_t want(int64_t n) {\n  int64_t a = 0, b = 0, c = 0, d = 0, e = 0, f = 0;\n  for (int64_t i = 0; i < n; i++) {\n    if (i & 1) { a += i; b += 3; c += i & 1; d += i * 5; e -= i; f ^= i; }\n  }\n  return a + b * 3 + c * 5 + d * 7 + e * 11 + f * 13;\n}\nint main(void) {\n  int64_t ns[4] = {0, 1, 10, 1001};\n  for (int k = 0; k < 4; k++) if (acc(ns[k]) != want(ns[k])) return k + 1;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A loop whose latch exits on its other edge: the next counter is defined in the counter's register when
// no path from that exit reads the counter before the header (`probe`; the header's own exit reads it
// first), and not when one does (`last` reads the counter the latch leaves with).
@test
fn a_latch_exit_that_reads_no_counter_lets_the_step_take_its_register() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @probe fn global\nsym @last fn global\nfn @probe\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 0\n  v3 = iconst.i64 1\n  v4 = iconst.i64 3\n  v5 = iconst.i64 10\n  v6 = iconst.i64 -1\n  jmp b1(v2)\nb1(v7: i64):\n  v8 = mul.i64 v7, v4\n  v9 = icmp.eq v8, v1\n  br v9, b3, b2\nb2:\n  v10 = add.i64 v7, v3\n  v11 = icmp.slt v10, v0\n  br v11, b1(v10), b4\nb3:\n  v12 = mul.i64 v7, v5\n  ret v12\nb4:\n  ret v6\nfn @last\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 0\n  v3 = iconst.i64 1\n  v4 = iconst.i64 3\n  v5 = iconst.i64 10\n  v6 = iconst.i64 100\n  jmp b1(v2)\nb1(v7: i64):\n  v8 = mul.i64 v7, v4\n  v9 = icmp.eq v8, v1\n  br v9, b3, b2\nb2:\n  v10 = add.i64 v7, v3\n  v11 = icmp.slt v10, v0\n  br v11, b1(v10), b4\nb3:\n  v12 = mul.i64 v7, v5\n  ret v12\nb4:\n  v13 = mul.i64 v7, v6\n  ret v13\n";
    let drv = "#include <stdint.h>\nint64_t probe(int64_t, int64_t);\nint64_t last(int64_t, int64_t);\nint main(void) {\n  if (probe(10, 9) != 30 || probe(10, 27) != 90 || probe(10, 11) != -1 || probe(1, 0) != 0) return 1;\n  if (last(10, 9) != 30 || last(10, 11) != 900 || last(1, 5) != 0) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Lane-wise comparisons (`vcmp`) of every lane type and condition, and lane selects (`vsel`), in vector
// registers (8 and 16 bytes) and in memory (32 and 64 bytes; ymm and zmm registers with AVX2 and AVX-512):
// each lane's mask against C's comparison, signed and unsigned limits, NaN and signed zeros included. The
// x86-64 objects build on every host.
@test
fn lane_compares_and_selects_run() {
    // Per vector type: its text, its C lane type and the unsigned one, its lanes, whether its lanes are
    // floats.
    let names: []str = [
        "v16i8",
        "v8i16",
        "v4i32",
        "v2i64",
        "v8i32",
        "v8i8",
        "v4f32",
        "v2f64",
        "v4f64",
        "v2f32",
        "v32i8",
        "v16i16",
        "v4i64",
        "v8f32",
        "v64i8",
        "v32i16",
        "v16i32",
        "v8i64",
        "v16f32",
        "v8f64",
    ];
    let cty: []str = [
        "int8_t",
        "int16_t",
        "int32_t",
        "int64_t",
        "int32_t",
        "int8_t",
        "float",
        "double",
        "double",
        "float",
        "int8_t",
        "int16_t",
        "int64_t",
        "float",
        "int8_t",
        "int16_t",
        "int32_t",
        "int64_t",
        "float",
        "double",
    ];
    let uty: []str = [
        "uint8_t",
        "uint16_t",
        "uint32_t",
        "uint64_t",
        "uint32_t",
        "uint8_t",
        "int32_t",
        "int64_t",
        "int64_t",
        "int32_t",
        "uint8_t",
        "uint16_t",
        "uint64_t",
        "int32_t",
        "uint8_t",
        "uint16_t",
        "uint32_t",
        "uint64_t",
        "int32_t",
        "int64_t",
    ];
    let nl: []u32 = [16, 8, 4, 2, 8, 8, 4, 2, 4, 2, 32, 16, 4, 8, 64, 32, 16, 8, 16, 8];
    let isf: []bool = [
        false,
        false,
        false,
        false,
        false,
        false,
        true,
        true,
        true,
        true,
        false,
        false,
        false,
        true,
        false,
        false,
        false,
        false,
        true,
        true,
    ];
    let conds: []str = ["eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge"];
    let cops: []str = ["==", "!=", "<", "<=", ">", ">=", "<", "<=", ">", ">="];
    let fconds: []str = ["oeq", "une", "olt", "ole", "ogt", "oge"];
    let fops: []str = ["==", "!=", "<", "<=", ">", ">="];
    let mut lir = String::from_str("lir ptr 8\n");
    let mut decl = String::from_str("#include <stdint.h>\n#include <math.h>\n#include <string.h>\n");
    let mut body = String::from_str("int main(void) {\n  int r = 0;\n");
    let mut nf: u32 = 0;
    for k in 0..names.len() {
        let fl = isf[k];
        let n = if fl {
            6usize
        } else {
            10usize
        };
        // The inputs: limits and repeats, equal lanes among them.
        let eb = if cty[k] == "int8_t" {
            1u32
        } else if cty[k] == "int16_t" {
            2u32
        } else if cty[k] == "int32_t" || cty[k] == "float" {
            4u32
        } else {
            8u32
        };
        let vals = if fl {
            "0.0, -0.0, 1.5, -2.0, NAN, INFINITY, -INFINITY, 3.0"
        } else if eb == 1 {
            "0, 1, -1, 127, -128, 5, -5, 100"
        } else if eb == 2 {
            "0, 1, -1, 32767, -32768, 5, -5, 1000"
        } else if eb == 4 {
            "0, 1, -1, 2147483647, -2147483647 - 1, 5, -5, 100000"
        } else {
            "0, 1, -1, INT64_MAX, INT64_MIN, 5, -5, 100000"
        };
        let mty = if fl && eb == 4 {
            "int32_t"
        } else if fl {
            "int64_t"
        } else {
            cty[k]
        };
        let mname = if names[k] == "v4f32" {
            "v4i32"
        } else if names[k] == "v2f64" {
            "v2i64"
        } else if names[k] == "v4f64" {
            "v4i64"
        } else if names[k] == "v2f32" {
            "v2i32"
        } else if names[k] == "v8f32" {
            "v8i32"
        } else if names[k] == "v16f32" {
            "v16i32"
        } else if names[k] == "v8f64" {
            "v8i64"
        } else {
            names[k]
        };
        body.format_into(
            "  {{\n    {} v[8] = {{{}}};\n    {} a[64], b[64], o[64], x[64], y[64]; {} m[64], w[64];\n    for (int i = 0; i < 64; i++) {{ a[i] = v[i % 8]; b[i] = i % 4 == 0 ? a[i] : v[(i * 3 + 1) % 8]; m[i] = i % 3 == 0 ? -1 : 0; x[i] = a[i]; y[i] = b[i]; }}\n",
            cty[k],
            vals,
            cty[k],
            mty,
        );
        for c in 0..n {
            let cond = if fl {
                fconds[c]
            } else {
                conds[c]
            };
            lir.format_into(
                "sym @c{} fn global\nfn @c{}\n  sig (ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr):\n  v3 = load.{} v1 align 0\n  v4 = load.{} v2 align 0\n  v5 = vcmp.{}.{} v3, v4\n  store v5, v0 align 0\n  ret\n",
                nf,
                nf,
                names[k],
                names[k],
                cond,
                mname,
            );
            decl.format_into("void c{}(void *, const void *, const void *);\n", nf);
            let (l, rr) = if !fl && c >= 6 {
                (format("({})a[i]", uty[k]), format("({})b[i]", uty[k]))
            } else {
                (String::from_str("a[i]"), String::from_str("b[i]"))
            };
            let op = if fl {
                fops[c]
            } else {
                cops[c]
            };
            body.format_into(
                "    c{}(w, a, b); for (int i = 0; i < {}; i++) if (w[i] != ({} {} {} ? -1 : 0)) r = {};\n",
                nf,
                nl[k],
                l.as_str(),
                op,
                rr.as_str(),
                nf + 1,
            );
            nf += 1;
        }
        lir.format_into(
            "sym @s{} fn global\nfn @s{}\n  sig (ptr, ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):\n  v4 = load.{} v1 align 0\n  v5 = load.{} v2 align 0\n  v6 = load.{} v3 align 0\n  v7 = vsel.{} v4, v5, v6\n  store v7, v0 align 0\n  ret\n",
            k,
            k,
            mname,
            names[k],
            names[k],
            names[k],
        );
        decl.format_into("void s{}(void *, const void *, const void *, const void *);\n", k);
        body.format_into(
            "    s{}(o, m, x, y); if (memcmp(o, x, 0) != 0) r = 999; for (int i = 0; i < {}; i++) if (memcmp(&o[i], m[i] ? &x[i] : &y[i], sizeof o[i]) != 0) r = {};\n  }}\n",
            k,
            nl[k],
            200 + k,
        );
    }
    body.push_str("  return r;\n}\n");
    decl.push_str(&body);
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the System V object");
    assert(object_of(&lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Microsoft x64 object");
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, WIDE, &mut obj), "the AVX2 object");
    assert(object_of(&lir, tgt::axis_index("windows", false), x64, WIDE, &mut obj), "the Microsoft x64 AVX2 object");
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, Z512, &mut obj), "the AVX-512 object");
    assert(object_of(&lir, tgt::axis_index("windows", false), x64, Z512, &mut obj), "the Microsoft x64 AVX-512 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(&lir, &decl), 0);
    assert_eq(run_wide(&lir, &decl), 0);
    assert_eq(run_zmm(&lir, &decl), 0);
    assert_eq(run_wasm(&lir, &decl), 0);
}

// The even and odd lanes of two vectors (`vunzip`, `vunzip.odd`) of every lane width, in vector registers
// (8 and 16 bytes) and in memory (32 and 64 bytes; ymm and zmm registers with AVX2 and AVX-512): lane k is
// lane 2k (2k + 1) of the two operands' lanes in order, its bits unchanged (lanes with the sign bit set
// included).
@test
fn even_lanes_of_two_vectors_run() {
    let names: []str = [
        "v16i8",
        "v8i16",
        "v4i32",
        "v2i64",
        "v4f32",
        "v2f64",
        "v8i8",
        "v8i32",
        "v32i8",
        "v16i16",
        "v4i64",
        "v8f32",
        "v4f64",
        "v64i8",
        "v32i16",
        "v16i32",
        "v8i64",
        "v16f32",
        "v8f64",
    ];
    let cty: []str = [
        "int8_t",
        "int16_t",
        "int32_t",
        "int64_t",
        "float",
        "double",
        "int8_t",
        "int32_t",
        "int8_t",
        "int16_t",
        "int64_t",
        "float",
        "double",
        "int8_t",
        "int16_t",
        "int32_t",
        "int64_t",
        "float",
        "double",
    ];
    let nl: []u32 = [16, 8, 4, 2, 4, 2, 8, 8, 32, 16, 4, 8, 4, 64, 32, 16, 8, 16, 8];
    let eb: []u32 = [1, 2, 4, 8, 4, 8, 1, 4, 1, 2, 8, 4, 8, 1, 2, 4, 8, 4, 8];
    let mut lir = String::from_str("lir ptr 8\n");
    let mut drv = String::from_str("#include <stdint.h>\n#include <string.h>\n");
    let mut body = String::from_str("int main(void) {\n  int r = 0;\n");
    for k in 0..names.len() {
        lir.format_into(
            "sym @u{} fn global\nfn @u{}\n  sig (ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr):\n  v3 = load.{} v1 align 0\n  v4 = load.{} v2 align 0\n  v5 = vunzip.{} v3, v4\n  v6 = vunzip.odd.{} v3, v4\n  store v5, v0 align 0\n  store v6, v0+{} align 0\n  ret\n",
            k,
            k,
            names[k],
            names[k],
            names[k],
            names[k],
            nl[k] * eb[k],
        );
        drv.format_into("void u{}(void *, const void *, const void *);\n", k);
        body.format_into(
            "  {{\n    {} a[64], b[64], o[128];\n    for (int i = 0; i < 64; i++) {{ a[i] = ({})(i * 37 - 100); b[i] = ({})(i * 53 + 7); }}\n    u{}(o, a, b);\n    for (int i = 0; i < {}; i++) for (int p = 0; p < 2; p++) if (memcmp(&o[p * {} + i], 2 * i + p < {} ? &a[2 * i + p] : &b[2 * i + p - {}], sizeof o[i]) != 0) r = {};\n  }}\n",
            cty[k],
            cty[k],
            cty[k],
            k,
            nl[k],
            nl[k],
            nl[k],
            nl[k],
            k + 1,
        );
    }
    body.push_str("  return r;\n}\n");
    drv.push_str(&body);
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the System V object");
    assert(object_of(&lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Microsoft x64 object");
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, WIDE, &mut obj), "the AVX2 object");
    assert(object_of(&lir, tgt::axis_index("windows", false), x64, WIDE, &mut obj), "the Microsoft x64 AVX2 object");
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, Z512, &mut obj), "the AVX-512 object");
    assert(object_of(&lir, tgt::axis_index("windows", false), x64, Z512, &mut obj), "the Microsoft x64 AVX-512 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(&lir, &drv), 0);
    assert_eq(run_wide(&lir, &drv), 0);
    assert_eq(run_zmm(&lir, &drv), 0);
    assert_eq(run_wasm(&lir, &drv), 0);
}

// A value plus 1 when another is (or is not) 0 adds the carry of `cmp p, 1` (x86-64): `@nei` (`x + (p != 0)`) and
// `@eqf` subtract the borrow from `x + 1` (`sbb r, -1`), `@eqi` and `@nef` add it (`adc r, 0`); the zero on
// either side of the comparison; `@nel`'s loaded value, which the comparison reads from memory, keeps the
// `setcc`. They give the C results.
@test
fn x86_increments_on_a_zero_test_take_the_carry() {
    let lir = M"(lir ptr 8
sym @nei fn global
sym @eqi fn global
sym @nef fn global
sym @eqf fn global
sym @nel fn global
fn @nei
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = add.i32 v0, v3
  v5 = icmp.ne v1, v2
  v6 = select.i32 v5, v4, v0
  ret v6
fn @eqi
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = add.i32 v0, v3
  v5 = icmp.eq v1, v2
  v6 = select.i32 v5, v4, v0
  ret v6
fn @nef
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = add.i32 v0, v3
  v5 = icmp.ne v2, v1
  v6 = select.i32 v5, v0, v4
  ret v6
fn @eqf
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = add.i32 v0, v3
  v5 = icmp.eq v2, v1
  v6 = select.i32 v5, v0, v4
  ret v6
fn @nel
  sig (i32, ptr) -> i32
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = add.i32 v0, v3
  v5 = load.i32 v1 align 2
  v6 = icmp.ne v5, v2
  v7 = select.i32 v6, v4, v0
  ret v7
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the System V object");
    // Each: cmp esi, 1; sbb edi, -1 (`@nei`) or adc edi, 0 (`@eqi`, `@nef`); mov rax, rdi; ret; the padding.
    let seq: [u8; 38] = [
        0x83,
        0xFE,
        0x01,
        0x83,
        0xDF,
        0xFF,
        0x48,
        0x89,
        0xF8,
        0xC3,
        0xCC,
        0xCC,
        0xCC,
        0xCC,
        0xCC,
        0xCC,
        0x83,
        0xFE,
        0x01,
        0x83,
        0xD7,
        0x00,
        0x48,
        0x89,
        0xF8,
        0xC3,
        0xCC,
        0xCC,
        0xCC,
        0xCC,
        0xCC,
        0xCC,
        0x83,
        0xFE,
        0x01,
        0x83,
        0xD7,
        0x00,
    ];
    assert(holds(&obj, seq[0..38]), "nei, eqi, nef");
    let drv = M"(#include <stdint.h>
int32_t nei(int32_t, int32_t);
int32_t eqi(int32_t, int32_t);
int32_t nef(int32_t, int32_t);
int32_t eqf(int32_t, int32_t);
int32_t nel(int32_t, const int32_t *);
int main(void) {
  static const int32_t v[5] = {0, 1, -1, 7, -2147483647 - 1};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      int32_t x = v[i], p = v[k];
      int32_t x1 = (int32_t)((uint32_t)x + 1);
      if (nei(x, p) != (p != 0 ? x1 : x)) return 1;
      if (eqi(x, p) != (p == 0 ? x1 : x)) return 2;
      if (nef(x, p) != (0 != p ? x : x1)) return 3;
      if (eqf(x, p) != (0 == p ? x : x1)) return 4;
      if (nel(x, &p) != (p != 0 ? x1 : x)) return 5;
    }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A shift by a narrow integer the width's mask reads reads the count's low bits where they are (x86-64, arm64):
// `@space`'s bit table lookup shifts by `cl` as the byte arrived (Microsoft x64), with no extension and no
// copy out of rcx and back. It gives the C result.
@test
fn shift_counts_read_narrow_integers_where_they_are() {
    let lir = M"(lir ptr 8
sym @space fn global
fn @space
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i64 63
  v2 = iconst.i64 4294977024
  v3 = iconst.i8 32
  v4 = icmp.ule v0, v3
  v5 = zext.i64 v0
  v6 = and.i64 v5, v1
  v7 = lshr.i64 v2, v6
  v8 = trunc.i8 v7
  v9 = and.i8 v4, v8
  ret v9
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("windows", false), x64, OMIT_FP, &mut obj), "the Microsoft x64 object");
    // setbe al; movabs rdx, 0x100002600; shr rdx, cl; and eax, edx; ret.
    let seq: [u8; 19] = [
        0x0F,
        0x96,
        0xC0,
        0x48,
        0xBA,
        0x00,
        0x26,
        0x00,
        0x00,
        0x01,
        0x00,
        0x00,
        0x00,
        0x48,
        0xD3,
        0xEA,
        0x21,
        0xD0,
        0xC3,
    ];
    assert(holds(&obj, seq[0..19]), "space");
    let drv = M"(#include <stdint.h>
#include <stdbool.h>
bool space(uint8_t);
int main(void) {
  for (int c = 0; c < 256; c++)
    if (space((uint8_t)c) != (c == 32 || c == 9 || c == 10 || c == 13)) return 1;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A value the home plan gives a caller-saved register that none is free for when it is made takes a
// callee-saved one, which no later home takes over (Microsoft x64): `@ipow`'s `b^8`, which its unrolled loop
// multiplies by, stays in a register; nothing goes to the stack (`mov [rsp + d], r`, `mov r, [rsp + d]`).
// It gives the C result.
@test
fn x86_homes_without_a_free_scratch_register_take_a_callee_saved_one() {
    let lir = M"(lir ptr 8
sym @ipow fn global
fn @ipow
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = iconst.i64 1
  v3 = iconst.i32 0
  v4 = iconst.i32 1
  v5 = iconst.i32 -8
  v6 = and.i32 v1, v5
  v7 = icmp.ne v6, v3
  br v7, b3, b2(v1, v2)
b1(v8: i32, v9: i64):
  v10 = mul.i64 v9, v0
  v11 = sub.i32 v8, v4
  v12 = icmp.eq v11, v3
  br v12, b7, b1(v11, v10)
b2(v13: i32, v14: i64): novec
  v15 = icmp.eq v13, v3
  br v15, b5(v14), b1(v13, v14)
b3:
  v16 = sub.i32 v1, v6
  v17 = mul.i64 v0, v0
  v18 = mul.i64 v17, v17
  v19 = mul.i64 v18, v18
  v20 = iconst.i32 8
  jmp b4(v6, v2)
b4(v21: i32, v22: i64): novec
  v23 = mul.i64 v22, v19
  v24 = sub.i32 v21, v20
  v25 = icmp.ne v24, v3
  br v25, b4(v24, v23), b6
b5(v26: i64):
  ret v26
b6:
  jmp b2(v16, v23)
b7:
  ret v10
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("windows", false), x64, OMIT_FP, &mut obj), "the Microsoft x64 object");
    let mut stack = false;
    for x in 0..obj.len() - 2 {
        // 89 or 8B, ModRM with a disp8 and a SIB byte, the SIB of [rsp].
        stack = stack || (obj[x] == 0x89 || obj[x] == 0x8B) && (obj[x + 1] & 0xC7) == 0x44 && obj[x + 2] == 0x24;
    }
    assert(!stack, "ipow");
    let drv = M"(#include <stdint.h>
int64_t ipow(int64_t, int32_t);
int main(void) {
  for (int e = 0; e < 40; e++) {
    int64_t r = 1;
    for (int k = 0; k < e; k++) r = (int64_t)((uint64_t)r * 3u);
    if (ipow(3, e) != r) return 1;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Apple's arm64 convention has the caller extend an argument of 8 or 16 bits to 32 (zero, or sign for a
// signed one): `@sat8`'s and `@diff8`'s extensions of their parameters are their registers there (no
// `uxtb`, `sxtb`), and elsewhere (Linux) they extend. They give the C results.
@test
fn apple_arm64_narrow_parameters_arrive_extended() {
    let lir = M"(lir ptr 8
sym @sat8 fn global
sym @diff8 fn global
fn @sat8
  sig (i8, i8) -> i32
b0(v0: i8, v1: i8):
  v2 = zext.i32 v0
  v3 = zext.i32 v1
  v4 = add.i32 v2, v3
  v5 = iconst.i32 255
  v6 = icmp.ult v4, v5
  v7 = select.i32 v6, v4, v5
  ret v7
fn @diff8
  sig (i8.s, i8.s) -> i32
b0(v0: i8, v1: i8):
  v2 = sext.i32 v0
  v3 = sext.i32 v1
  v4 = sub.i32 v2, v3
  ret v4
)";
    let a64 = tgt::axis_index("aarch64", true);
    let mut mac = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("macos", false), a64, 0, &mut mac), "the macOS object");
    let mut lin = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut lin), "the Linux object");
    // UXTB and SXTB: UBFM and SBFM of bits 0 to 7 (53001C00, 13001C00 under the register fields).
    let mut ext_mac: u32 = 0;
    let mut ext_lin: u32 = 0;
    for q in 0..2usize {
        let o = if q == 0 {
            &mac
        } else {
            &lin
        };
        let mut x: usize = 0;
        while x + 4 <= o.len() {
            let w = o[x] as u32 | o[x + 1] as u32 << 8 | o[x + 2] as u32 << 16 | o[x + 3] as u32 << 24;
            let e = (w & 0xFFFFFC00) == 0x53001C00 || (w & 0xFFFFFC00) == 0x13001C00;
            if e && q == 0 {
                ext_mac += 1;
            }
            if e && q == 1 {
                ext_lin += 1;
            }
            x += 4;
        }
    }
    assert(ext_mac == 0 && ext_lin >= 4, "sat8, diff8");
    let drv = M"(#include <stdint.h>
int32_t sat8(uint8_t, uint8_t);
int32_t diff8(int8_t, int8_t);
int main(void) {
  static const int v[5] = {0, 1, 127, 128, 255};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      int s = v[i] + v[k];
      if (sat8((uint8_t)v[i], (uint8_t)v[k]) != (s < 255 ? s : 255)) return 1;
      if (diff8((int8_t)v[i], (int8_t)v[k]) != (int8_t)v[i] - (int8_t)v[k]) return 2;
    }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A comparison of the registers the block's last instruction subtracted sets the flags there (arm64's
// `subs`): `@satsub` compares nothing (`@absd` of `arm64_selects_of_opposite_differences_negate_one` the
// same). It gives the C results.
@test
fn arm64_comparisons_read_a_subtraction_s_flags() {
    let lir = M"(lir ptr 8
sym @satsub fn global
fn @satsub
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = sub.i32 v0, v1
  v3 = iconst.i32 0
  v4 = icmp.ult v0, v1
  v5 = select.i32 v4, v3, v2
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // subs w2, w0, w1; csel x0, xzr, x2, lo (6B010002 9A8233E0).
    let ss: [u8; 8] = [0x02, 0x00, 0x01, 0x6B, 0xE0, 0x33, 0x82, 0x9A];
    assert(holds(&obj, ss[0..8]), "satsub");
    let drv = M"(#include <stdint.h>
uint32_t satsub(uint32_t, uint32_t);
int main(void) {
  static const uint32_t v[5] = {0, 1, 7, 0x80000000u, 0xFFFFFFFFu};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      uint32_t a = v[i], b = v[k];
      if (satsub(a, b) != (a < b ? 0 : a - b)) return 1;
    }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A mask of the low bits of a right shift within the width is `ubfx` (arm64): `@byte1`'s
// `(x >> 8) & 0xff` is `ubfx w0, w0, #8, #8`; `@top`'s `(x >> 28) & 0xff`, past the width, ands the
// shifted register. They give the C results.
@test
fn arm64_masked_right_shifts_extract_fields() {
    let lir = M"(lir ptr 8
sym @byte1 fn global
sym @top fn global
fn @byte1
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 8
  v2 = iconst.i32 255
  v3 = lshr.i32 v0, v1
  v4 = and.i32 v3, v2
  ret v4
fn @top
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 28
  v2 = iconst.i32 255
  v3 = lshr.i32 v0, v1
  v4 = and.i32 v3, v2
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // ubfx w0, w0, #8, #8 (53083C00).
    let f: [u8; 4] = [0x00, 0x3C, 0x08, 0x53];
    assert(holds(&obj, f[0..4]), "byte1");
    let drv = M"(#include <stdint.h>
uint32_t byte1(uint32_t);
uint32_t top(uint32_t);
int main(void) {
  static const uint32_t v[4] = {0, 0x12345678u, 0xFFFFFFFFu, 0x80000100u};
  for (int i = 0; i < 4; i++) {
    if (byte1(v[i]) != (v[i] >> 8 & 0xff)) return 1;
    if (top(v[i]) != (v[i] >> 28 & 0xff)) return 2;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A shift by a masked field of the value (`x >> ((x >> 50) & 63)`): the field is one `ubfx`, which the
// shift reads; the mask does not fold into the shift past it (the shift took `x` itself as its count).
// arm64; it gives the C results.
@test
fn a_shift_by_an_extracted_field_reads_the_field() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 50
  v2 = iconst.i64 63
  v3 = lshr.i64 v0, v1
  v4 = and.i64 v3, v2
  v5 = lshr.i64 v0, v4
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // lsr x0, x0, x0 (9AC02400): the count would be x itself.
    let bad: [u8; 4] = [0x00, 0x24, 0xC0, 0x9A];
    assert(!holds(&obj, bad[0..4]), "f");
    let drv = M"(#include <stdint.h>
uint64_t f(uint64_t);
int main(void) {
  static const uint64_t v[4] = {4025353432212273003u, 0, 0xFFFFFFFFFFFFFFFFu, 0x8000000000000001u};
  for (int i = 0; i < 4; i++) {
    if (f(v[i]) != v[i] >> (v[i] >> 50 & 63)) return 1 + i;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A value whose truncation the block returns next is made in the return's register (`@lz`'s count:
// `clz x0, x0`), and 0 - x reads the zero register (`@lowbit`: `neg`, no 0 made). arm64; they give the C
// results.
@test
fn returned_truncations_and_negations_take_no_extra_register() {
    let lir = M"(lir ptr 8
sym @lz fn global
sym @lowbit fn global
fn @lz
  sig (i64) -> i32
b0(v0: i64):
  v1 = clz.i64 v0
  v2 = trunc.i32 v1
  ret v2
fn @lowbit
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = sub.i64 v1, v0
  v3 = and.i64 v0, v2
  ret v3
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // clz x0, x0 (DAC01000); neg x1, x0 (CB0003E1), little-endian words.
    let lz: [u8; 4] = [0x00, 0x10, 0xC0, 0xDA];
    let ng: [u8; 4] = [0xE1, 0x03, 0x00, 0xCB];
    assert(holds(&obj, lz[0..4]) && holds(&obj, ng[0..4]), "lz, lowbit");
    let drv = M"(#include <stdint.h>
int32_t lz(uint64_t);
uint64_t lowbit(uint64_t);
int main(void) {
  static const uint64_t v[5] = {1, 2, 0x80, 0x8000000000000000u, 0x00F0F00000000000u};
  for (int i = 0; i < 5; i++) {
    if (lz(v[i]) != __builtin_clzll(v[i])) return 1;
    if (lowbit(v[i]) != (v[i] & -v[i])) return 2;
  }
  if (lz(0) != 64) return 3;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A comparison of the operands of the subtraction just emitted reads its flags (x86-64): `@absd`'s
// `b - a` is the comparison of `a` and `b` the other way, `@satsub`'s `a - b` that comparison itself; no
// `cmp`. They give the C results.
@test
fn x86_comparisons_read_a_subtraction_s_flags() {
    let lir = M"(lir ptr 8
sym @absd fn global
sym @satsub fn global
fn @absd
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = sub.i32 v0, v1
  v3 = sub.i32 v1, v0
  v4 = icmp.ugt v0, v1
  v5 = select.i32 v4, v2, v3
  ret v5
fn @satsub
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = sub.i32 v0, v1
  v3 = iconst.i32 0
  v4 = icmp.ult v0, v1
  v5 = select.i32 v4, v3, v2
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the System V object");
    // sub ecx, edi; cmovae rax, rcx. sub eax, esi; mov ecx, 0; cmovb rax, rcx.
    let ab: [u8; 6] = [0x29, 0xF9, 0x48, 0x0F, 0x43, 0xC1];
    let ss: [u8; 11] = [0x29, 0xF0, 0xB9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0F, 0x42, 0xC1];
    assert(holds(&obj, ab[0..6]) && holds(&obj, ss[0..11]), "absd, satsub");
    let drv = M"(#include <stdint.h>
uint32_t absd(uint32_t, uint32_t);
uint32_t satsub(uint32_t, uint32_t);
int main(void) {
  static const uint32_t v[5] = {0, 1, 7, 0x80000000u, 0xFFFFFFFFu};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      uint32_t a = v[i], b = v[k];
      if (absd(a, b) != (a > b ? a - b : b - a)) return 1;
      if (satsub(a, b) != (a < b ? 0 : a - b)) return 2;
    }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// The first of a chain of in-place integer operations that the return takes the last of starts in the
// return's register (x86-64): `@align`'s sum is `lea rax, [rdi + 15]` before `and rax, -16`, `@sdiv4`'s
// rounding sum adds into rax, the register of its dying second operand, before `sar eax, 2`; no copy
// before the `ret`. They give the C results.
@test
fn x86_operation_chains_start_in_the_return_register() {
    let lir = M"(lir ptr 8
sym @align fn global
sym @sdiv4 fn global
fn @align
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 15
  v2 = iconst.i64 -16
  v3 = add.i64 v0, v1
  v4 = and.i64 v3, v2
  ret v4
fn @sdiv4
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 31
  v2 = iconst.i32 30
  v3 = iconst.i32 2
  v4 = ashr.i32 v0, v1
  v5 = lshr.i32 v4, v2
  v6 = add.i32 v0, v5
  v7 = ashr.i32 v6, v3
  ret v7
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the System V object");
    // lea rax, [rdi + 15]; and rax, -16; ret. add eax, edi; sar eax, 2; ret.
    let al: [u8; 9] = [0x48, 0x8D, 0x47, 0x0F, 0x48, 0x83, 0xE0, 0xF0, 0xC3];
    let sd: [u8; 6] = [0x01, 0xF8, 0xC1, 0xF8, 0x02, 0xC3];
    assert(holds(&obj, al[0..9]) && holds(&obj, sd[0..6]), "align, sdiv4");
    let drv = M"(#include <stdint.h>
int64_t align(int64_t);
int32_t sdiv4(int32_t);
int main(void) {
  static const int32_t v[6] = {0, 1, -1, 7, -7, -2147483647 - 1};
  for (int i = 0; i < 6; i++) {
    if (align(v[i]) != ((int64_t)v[i] + 15 & -16)) return 1;
    if (sdiv4(v[i]) != v[i] / 4) return 2;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// wasm32: a signed sum whose overflow flag is read takes a local of its own, apart from its operands'
// locals, which the flag reads after the sum: no copy (`local.get x`, `local.set y`). The flag, which only
// the select reads, is computed there as `(b < 0) ^ (sum < a)` (`i32.lt_s`, `i32.xor`, `select`). `@sd`'s
// difference flags `(b < 0) ^ (a < d)`, `@s64`'s 64-bit sum likewise. They give the C results.
@test
fn wasm_signed_overflow_sums_take_their_own_local() {
    let lir = M"(lir ptr 8
sym @ss fn global
sym @sd fn global
sym @s64 fn global
fn @ss
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 31
  v3 = iconst.i32 2147483647
  v4 = ashr.i32 v1, v2
  v5 = xor.i32 v4, v3
  v6, v7 = addo.s.i32 v0, v1
  v8 = select.i32 v7, v5, v6
  ret v8
fn @sd
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 7
  v3, v4 = subo.s.i32 v0, v1
  v5 = select.i32 v4, v2, v3
  ret v5
fn @s64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 7
  v3, v4 = addo.s.i64 v0, v1
  v5 = select.i64 v4, v2, v3
  ret v5
)";
    let drv = M"(#include <stdint.h>
int32_t ss(int32_t, int32_t);
int32_t sd(int32_t, int32_t);
int64_t s64(int64_t, int64_t);
int main(void) {
  static const int32_t v[6] = {0, 1, -1, 1000, INT32_MAX, INT32_MIN};
  for (int i = 0; i < 6; i++)
    for (int k = 0; k < 6; k++) {
      int64_t s = (int64_t)v[i] + v[k];
      int32_t e = s > INT32_MAX ? INT32_MAX : s < INT32_MIN ? INT32_MIN : (int32_t)s;
      if (ss(v[i], v[k]) != e) return 1;
      int64_t d = (int64_t)v[i] - v[k];
      if (sd(v[i], v[k]) != (d > INT32_MAX || d < INT32_MIN ? 7 : (int32_t)d)) return 2;
      int64_t a = (int64_t)v[i] << 32 | (uint32_t)v[k], b = (int64_t)v[k] << 32 | (uint32_t)v[i];
      int64_t r;
      if (s64(a, b) != (__builtin_add_overflow(a, b, &r) ? 7 : r)) return 3;
    }
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    for x in 0..5u8 {
        for y in 0..5u8 {
            let cp: [u8; 4] = [0x20, x, 0x21, y];
            assert(x == y || !holds(&obj, cp[0..4]), "a copy");
        }
    }
    let sel: [u8; 3] = [0x48, 0x73, 0x1B];
    assert(holds(&obj, sel[0..3]), "the flag at the select");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32: a value its reader takes off the stack leaves no write to its local even when the local's next
// write comes past a control instruction, if every read of that local sees a write before it with none
// between: `@mx`'s second load each round (`v128.load` at offset 16, no `local.tee`), whose local the
// maximum after the loop takes. It gives the C result.
@test
fn wasm_stack_values_drop_writes_no_read_sees() {
    let lir = M"(lir ptr 8
sym @mx fn global
fn @mx
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 8
  v4 = load.v4i32 v0 align 2
  jmp b1(v2, v4, v4)
b1(v5: i32, v6: v4i32, v7: v4i32):
  v8 = ptradd v0, v5 * 4
  v9 = load.v4i32 v8 align 2
  v10 = vop.max.s.v4i32 (v9, v6)
  v11 = load.v4i32 v8+16 align 2
  v12 = vop.max.s.v4i32 (v11, v7)
  v13 = add.i32 v5, v3
  v14 = icmp.ult v13, v1
  br v14, b1(v13, v10, v12), b2
b2:
  v15 = vop.max.s.v4i32 (v12, v10)
  v16 = vop.reduce_max.s.i32 (v15)
  ret v16
)";
    let drv = M"(#include <stdint.h>
int32_t mx(const int32_t *, int32_t);
int main(void) {
  static int32_t a[24];
  for (int i = 0; i < 24; i++) a[i] = (i * 37) % 23 - 11;
  a[13] = 99;
  return mx(a, 24) != 99;
}
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let ld: [u8; 4] = [0x00, 0x02, 0x10, 0x22];
    assert(!holds(&obj, ld[0..4]), "mx");
    let ld0: [u8; 3] = [0x00, 0x02, 0x10];
    assert(holds(&obj, ld0[0..3]), "the load");
    if cli::has_cc() {
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32: a `br` to the code right after the `end`s that follow it goes (those labels of no block type, the
// last not a loop's): `@up`'s loop exit falls out of the loop and its block (`i32.lt_u`, `br_if 0`, `end`,
// `end`, no `br 1`). `@fb`'s loop branches back on the inverted exit test, its edges moving nothing, and
// falls to the exit (`i32.ge_u`, `br_if 0`, `end`, `end`). They give the C results.
@test
fn wasm_branches_to_the_code_after_their_ends_go() {
    let lir = M"(lir ptr 8
sym @up fn global
sym @fb fn global
fn @up
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = icmp.eq v1, v2
  br v4, b2(v1), b1(v2)
b1(v5: i32):
  v6 = add.i32 v5, v3
  v7 = icmp.ult v6, v0
  br v7, b1(v6), b2(v6)
b2(v8: i32):
  v9 = add.i32 v8, v1
  ret v9
fn @fb
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 2
  v3 = iconst.i32 1
  v4 = icmp.ult v0, v2
  br v4, b2(v1, v0), b1(v0, v1)
b1(v5: i32, v6: i32):
  v7 = sub.i32 v5, v3
  v8 = call.i32 @fb(v7) : (i32) -> i32
  v9 = add.i32 v6, v8
  v10 = sub.i32 v5, v2
  v11 = icmp.ult v10, v2
  br v11, b2(v9, v10), b1(v10, v9)
b2(v12: i32, v13: i32):
  v14 = add.i32 v12, v13
  ret v14
)";
    let drv = M"(#include <stdint.h>
uint32_t up(uint32_t, uint32_t);
uint32_t fb(uint32_t);
int main(void) {
  for (uint32_t n = 0; n < 6; n++)
    for (uint32_t m = 0; m < 3; m++)
      if (up(n, m) != (m == 0 ? 0 : (n > 1 ? n : 1) + m)) return 1;
  uint32_t f0 = 0, f1 = 1;
  for (uint32_t n = 0; n < 20; n++) {
    if (fb(n) != f0) return 2;
    uint32_t s = f0 + f1;
    f0 = f1;
    f1 = s;
  }
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let tail: [u8; 5] = [0x49, 0x0D, 0x00, 0x0B, 0x0B];
    assert(holds(&obj, tail[0..5]), "up");
    let fb: [u8; 5] = [0x4F, 0x0D, 0x00, 0x0B, 0x0B];
    assert(holds(&obj, fb[0..5]), "fb");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32: a select of -1 and a comparison's bit under a comparison of the same values that never holds with
// it is that bit less the condition's: `@c3` (`a > b` less `a < b`: `i32.gt_s`, ..., `i32.lt_s`,
// `i32.sub`) and `@c3u` (`b <u a` less `a <u b`). `@c3n`'s `<=` and `>=` both hold for equal values: a
// select. They give the C results.
@test
fn wasm_three_way_comparisons_subtract_their_bits() {
    let lir = M"(lir ptr 8
sym @c3 fn global
sym @c3u fn global
sym @c3n fn global
fn @c3
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 -1
  v3 = icmp.slt v0, v1
  v4 = icmp.sgt v0, v1
  v5 = zext.i32 v4
  v6 = select.i32 v3, v2, v5
  ret v6
fn @c3u
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 -1
  v3 = icmp.ult v0, v1
  v4 = icmp.ult v1, v0
  v5 = zext.i32 v4
  v6 = select.i32 v3, v2, v5
  ret v6
fn @c3n
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 -1
  v3 = icmp.sle v0, v1
  v4 = icmp.sge v0, v1
  v5 = zext.i32 v4
  v6 = select.i32 v3, v2, v5
  ret v6
)";
    let drv = M"(#include <stdint.h>
int32_t c3(int32_t, int32_t);
int32_t c3u(uint32_t, uint32_t);
int32_t c3n(int32_t, int32_t);
int main(void) {
  static const int32_t v[5] = {-7, -1, 0, 1, 2147483647};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      int32_t a = v[i], b = v[k];
      uint32_t ua = (uint32_t)a, ub = (uint32_t)b;
      if (c3(a, b) != (a < b ? -1 : a > b)) return 1;
      if (c3u(ua, ub) != (ua < ub ? -1 : ub < ua)) return 2;
      if (c3n(a, b) != (a <= b ? -1 : a >= b)) return 3;
    }
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let s: [u8; 7] = [0x4A, 0x20, 0x00, 0x20, 0x01, 0x48, 0x6B];
    let u: [u8; 11] = [0x20, 0x01, 0x20, 0x00, 0x49, 0x20, 0x00, 0x20, 0x01, 0x49, 0x6B];
    assert(holds(&obj, s[0..7]) && holds(&obj, u[0..11]), "c3");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// x86-64: a value a returned select takes as its false side, past the select's folded comparison, is
// made in the return register: `@od`'s `b + 7` is `lea eax, [rdx + 7]`, the `cmovne` writes over it, no
// `mov rax, rdx`. It gives the C results.
@test
fn x86_returned_selects_make_their_false_side_in_the_return_register() {
    let lir = M"(lir ptr 8
sym @od fn global
fn @od
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = iconst.i32 1
  v4 = iconst.i32 0
  v5 = iconst.i32 7
  v6 = and.i32 v0, v3
  v7 = add.i32 v2, v5
  v8 = icmp.ne v6, v4
  v9 = select.i32 v8, v1, v7
  ret v9
)";
    let drv = M"(#include <stdint.h>
uint32_t od(uint32_t, uint32_t, uint32_t);
int main(void) {
  return od(3, 10, 20) != 10 || od(4, 10, 20) != 27;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let lea: [u8; 3] = [0x8D, 0x42, 0x07];
    let mv: [u8; 3] = [0x48, 0x89, 0xD0];
    assert(holds(&obj, lea[0..3]) && !holds(&obj, mv[0..3]), "od");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// arm64: `max(y, 0)` is `bic rd, y, y, asr #31`, no comparison: `@mz`'s `x < 0 ? 0 : x`, and `@cp`'s
// clamp to 0..255, whose upper bound's select has `x`'s sign. `@ncp`'s inner select takes 7 where
// `x > -5`, which a negative `x` may be: a comparison. They give the C results.
@test
fn arm64_maxima_with_zero_clear_the_sign_bits() {
    let lir = M"(lir ptr 8
sym @mz fn global
sym @cp fn global
sym @ncp fn global
fn @mz
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.slt v0, v1
  v3 = select.i32 v2, v1, v0
  ret v3
fn @cp
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 255
  v3 = icmp.sgt v0, v2
  v4 = select.i32 v3, v2, v0
  v5 = icmp.slt v0, v1
  v6 = select.i32 v5, v1, v4
  ret v6
fn @ncp
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 -5
  v3 = iconst.i32 7
  v4 = icmp.sgt v0, v2
  v5 = select.i32 v4, v3, v0
  v6 = icmp.slt v0, v1
  v7 = select.i32 v6, v1, v5
  ret v7
)";
    let drv = M"(#include <stdint.h>
int32_t mz(int32_t);
int32_t cp(int32_t);
int32_t ncp(int32_t);
int main(void) {
  static const int32_t v[7] = {-2147483647 - 1, -9, -3, 0, 5, 300, 2147483647};
  for (int i = 0; i < 7; i++) {
    int32_t x = v[i];
    if (mz(x) != (x < 0 ? 0 : x)) return 1;
    if (cp(x) != (x < 0 ? 0 : x > 255 ? 255 : x)) return 2;
    if (ncp(x) != (x < 0 ? 0 : x > -5 ? 7 : x)) return 3;
  }
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    // bic w0, w0, w0, asr #31.
    let bic: [u8; 4] = [0x00, 0x7C, 0xA0, 0x0A];
    assert(holds(&obj, bic[0..4]), "mz");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64: a returned load whose address dies in another register loads into the return register:
// `@sl`'s `mov eax, [rdx]` after the `cmov` of the addresses, no `mov rax, rdx`. It gives the C results.
@test
fn x86_returned_loads_load_into_the_return_register() {
    let lir = M"(lir ptr 8
sym @sl fn global
fn @sl
  sig (i32, ptr, ptr) -> i32
b0(v0: i32, v1: ptr, v2: ptr):
  v3 = iconst.i32 0
  v4 = icmp.ne v0, v3
  v5 = select.ptr v4, v1, v2
  v6 = load.i32 v5 align 2
  ret v6
)";
    let drv = M"(#include <stdint.h>
int32_t sl(int32_t, const int32_t *, const int32_t *);
int main(void) {
  static const int32_t p = 5, q = 9;
  return sl(1, &p, &q) != 5 || sl(0, &p, &q) != 9;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let ld: [u8; 2] = [0x8B, 0x02];
    let mv: [u8; 3] = [0x48, 0x89, 0xD0];
    assert(holds(&obj, ld[0..2]) && !holds(&obj, mv[0..3]), "sl");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64: a returned `lea` sum takes the return register over an operand that dies there: `@sw`'s swap of
// adjacent bit pairs ends in `lea eax, [rax + 2*rdi]`, no copy after it. It gives the C results.
@test
fn x86_returned_lea_sums_write_over_a_dying_operand() {
    let lir = M"(lir ptr 8
sym @sw fn global
fn @sw
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = iconst.i32 1431655765
  v3 = lshr.i32 v0, v1
  v4 = and.i32 v3, v2
  v5 = and.i32 v0, v2
  v6 = shl.i32 v5, v1
  v7 = add.i32 v4, v6
  ret v7
)";
    let drv = M"(#include <stdint.h>
uint32_t sw(uint32_t);
int main(void) {
  static const uint32_t v[4] = {0, 1, 0x80000000u, 0x12345678u};
  for (int i = 0; i < 4; i++)
    if (sw(v[i]) != (((v[i] >> 1) & 0x55555555u) | ((v[i] & 0x55555555u) << 1))) return 1;
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // lea eax, [rax + 2*rdi].
    let lea: [u8; 3] = [0x8D, 0x04, 0x78];
    assert(holds(&obj, lea[0..3]), "sw");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Whether `bytes` holds an x86-64 `movaps` between two registers (0F 28, a register ModRM byte).
const fn movaps_rr(bytes: &Vector<u8>) bool {
    for at in 0..bytes.len() - 2 {
        if bytes[at] == 0x0F && bytes[at + 1] == 0x28 && bytes[at + 2] >= 0xC0 {
            return true;
        }
    }
    return false;
}

// A scalar float operation reads lane 0 of a vector in the vector's register: `@l0` adds lanes 0 and 1
// to `x` with no copy of lane 0 (arm64 `fmov s, s`, x86-64 `movaps`). `@m0` and `@m1` read lane 0 of an
// 8- and a 16-byte vector after a call, which leaves them in their slots: a vector register takes each
// back. They give the C results.
@test
fn scalar_float_operations_read_lane_0_in_the_vectors_register() {
    let one = M"(lir ptr 8
sym @l0 fn global
fn @l0
  sig (ptr, f32) -> f32
b0(v0: ptr, v1: f32):
  v2 = load.v4f32 v0 align 2
  v3 = vextract.0.f32 v2
  v4 = fadd.f32 v1, v3
  v5 = vextract.1.f32 v2
  v6 = fadd.f32 v4, v5
  ret v6
)";
    let lir = M"(lir ptr 8
sym @l0 fn global
sym @m0 fn global
sym @m1 fn global
sym @g fn global
fn @m0
  sig (ptr, f32) -> f32
b0(v0: ptr, v1: f32):
  v2 = load.v2f32 v0 align 2
  call @g() : () -> void
  v3 = vextract.0.f32 v2
  v4 = fadd.f32 v1, v3
  ret v4
fn @m1
  sig (ptr, f64) -> f64
b0(v0: ptr, v1: f64):
  v2 = load.v2f64 v0 align 3
  call @g() : () -> void
  v3 = vextract.0.f64 v2
  v4 = fmul.f64 v3, v1
  ret v4
fn @l0
  sig (ptr, f32) -> f32
b0(v0: ptr, v1: f32):
  v2 = load.v4f32 v0 align 2
  v3 = vextract.0.f32 v2
  v4 = fadd.f32 v1, v3
  v5 = vextract.1.f32 v2
  v6 = fadd.f32 v4, v5
  ret v6
)";
    let drv = M"(float l0(const float *, float);
float m0(const float *, float);
double m1(const double *, double);
void g(void) {}
int main(void) {
  static const float a[4] = {1.5f, 2.25f, 3.0f, 4.0f};
  static const double d[2] = {2.5, 7.0};
  return l0(a, 0.5f) != 4.25f || m0(a, 0.25f) != 1.75f || m1(d, 3.0) != 7.5;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(one, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    let mut w: usize = 0;
    // Each word: no FMOV (register) of a single.
    while w + 4 <= obj.len() {
        let x = obj[w] as u32 | obj[w + 1] as u32 << 8 | obj[w + 2] as u32 << 16 | obj[w + 3] as u32 << 24;
        assert((x & 0xFFFFFC00) != 0x1E204000, "an fmov");
        w += 4;
    }
    let mut xo = Vector::<u8>::new();
    assert(object_of(one, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut xo), "the object");
    assert(!movaps_rr(&xo), "a movaps");
    let mut xa = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut xa), "all");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64: `@bs` sums the bytes with `psadbw` in the zeros' register, no copy of the bytes (`movaps`). It
// gives the C results.
@test
fn x86_byte_sums_take_the_zeros_register() {
    let lir = M"(lir ptr 8
sym @bs fn global
fn @bs
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v1 align 0
  v3 = load.v2i64 v0 align 3
  v4 = vsumw.v2i64 v3, v2
  store v4, v0 align 3
  ret
)";
    let drv = M"(#include <stdint.h>
void bs(uint64_t *, const uint8_t *);
int main(void) {
  static uint8_t b[16];
  uint64_t s[2] = {7, 9}, w0 = 7, w1 = 9;
  for (int k = 0; k < 16; k++) {
    b[k] = (uint8_t)(k * 37 + 200);
    if (k < 8) w0 += b[k]; else w1 += b[k];
  }
  bs(s, b);
  return s[0] != w0 || s[1] != w1;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let sad: [u8; 2] = [0x0F, 0xF6];
    assert(holds(&obj, sad[0..2]) && !movaps_rr(&obj), "bs");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Whether `bytes` holds an x86-64 64-bit copy into rax (`mov rax, r`: REX.W 89, a register ModRM byte
// whose destination is rax).
const fn copies_into_rax(bytes: &Vector<u8>) bool {
    for at in 0..bytes.len() - 2 {
        let m = bytes[at + 2];
        if (bytes[at] == 0x48 || bytes[at] == 0x4C) && bytes[at + 1] == 0x89 && m >= 0xC0 && (m & 7) == 0 && m != 0xC0 {
            return true;
        }
    }
    return false;
}

// x86-64: a returned value is made in the return register through the steps before the return: a
// commutative one reading it second (`@or0`'s `or` of two tests of 8 bits, `@bf`'s field), a truncation
// (`@mh`), an `and` of the low 8 bits as `movzx` (`@bf`) and an extension (`@mh`) into it. `@sx`'s field
// of 8 bits that a left and a right shift extract is `shr` and `movsx`; `@sv`'s right shift by a variable
// extracts no field. No copy into rax; they give the C results.
@test
fn x86_returned_chains_make_their_values_in_the_return_register() {
    let lir = M"(lir ptr 8
sym @or0 fn global
sym @mh fn global
sym @bf fn global
sym @sx fn global
fn @or0
  sig (i32, i32) -> i8
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v0, v2
  v4 = icmp.eq v1, v2
  v5 = or.i8 v3, v4
  ret v5
fn @mh
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i64 32
  v3 = zext.i64 v0
  v4 = zext.i64 v1
  v5 = mul.i64 v3, v4
  v6 = lshr.i64 v5, v2
  v7 = trunc.i32 v6
  ret v7
fn @bf
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 -65281
  v3 = iconst.i32 255
  v4 = iconst.i32 8
  v5 = and.i32 v0, v2
  v6 = and.i32 v1, v3
  v7 = shl.i32 v6, v4
  v8 = or.i32 v5, v7
  ret v8
fn @sx
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 20
  v2 = iconst.i32 24
  v3 = shl.i32 v0, v1
  v4 = ashr.i32 v3, v2
  ret v4
)";
    let drv = M"(#include <stdint.h>
_Bool or0(uint32_t, uint32_t);
uint32_t mh(uint32_t, uint32_t);
uint32_t bf(uint32_t, uint32_t);
int32_t sx(uint32_t);
int main(void) {
  static const uint32_t v[4] = {0, 1, 0x89ABCDEFu, 0xFFFFFFFFu};
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++) {
      uint32_t x = v[i], y = v[j];
      if (or0(x, y) != (x == 0 || y == 0)) return 1;
      if (mh(x, y) != (uint32_t)(((uint64_t)x * y) >> 32)) return 2;
      if (bf(x, y) != ((x & 0xffff00ffu) | ((y & 0xffu) << 8))) return 3;
    }
  for (int i = 0; i < 4; i++)
    if (sx(v[i]) != ((int32_t)(v[i] << 20) >> 24)) return 4;
  return 0;
}
)";
    let sv = M"(lir ptr 8
sym @sv fn global
fn @sv
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 3
  v3 = shl.i32 v0, v2
  v4 = lshr.i32 v3, v1
  ret v4
)";
    let svd = M"(#include <stdint.h>
uint32_t sv(uint32_t, uint32_t);
int main(void) {
  for (uint32_t n = 0; n < 32; n++)
    if (sv(0x89ABCDEFu, n) != (0x89ABCDEFu << 3) >> n) return 1;
  return 0;
}
)";
    let mut so = Vector::<u8>::new();
    assert(object_of(sv, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut so), "sv");
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // shr edi, 4; movsx eax, dil.
    let sx: [u8; 7] = [0xC1, 0xEF, 0x04, 0x40, 0x0F, 0xBE, 0xC7];
    assert(holds(&obj, sx[0..7]) && !copies_into_rax(&obj), "or0, mh, bf, sx");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_native(sv, svd), 0);
    }
}

// arm64: values the return takes in result registers keep off those registers until then (`@qm`'s third
// field goes straight into w1, no `mov x1`); a block that a `cbz` alone enters starts with that register
// 0 (`@zr` returns 0 with no `mov w0, #0`). They give the C results.
@test
fn arm64_result_parts_and_cbz_zeros_need_no_moves() {
    let lir = M"(lir ptr 8
sym @qm fn global
sym @zr fn global
fn @qm
  layout l0 size 12 align 2 [0 i32, 4 i32, 8 i32]
  sig (i32) -> l0
b0(v0: i32, v1: ptr):
  v2 = iconst.i64 32
  v3 = iconst.i32 1
  v4 = iconst.i32 2
  v5 = add.i32 v0, v3
  v6 = add.i32 v0, v4
  v7 = zext.i64 v5
  v8 = shl.i64 v7, v2
  v9 = zext.i64 v0
  v10 = or.i64 v8, v9
  store v10, v1 align 2
  store v6, v1+8 align 2
  ret
fn @zr
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  ret v1
b2:
  v3 = iconst.i32 5
  v4 = mul.i32 v0, v3
  ret v4
)";
    let drv = M"(#include <stdint.h>
struct q { uint32_t a, b, c; };
struct q qm(uint32_t);
int32_t zr(int32_t);
int main(void) {
  struct q r = qm(41);
  return r.a != 41 || r.b != 42 || r.c != 43 || zr(0) != 0 || zr(3) != 15;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    let mut w: usize = 0;
    // Each word: no `mov x1, xN` or `mov w1, wN` (ORR from the zero register), no `mov w0, #0`.
    while w + 4 <= obj.len() {
        let x = obj[w] as u32 | obj[w + 1] as u32 << 8 | obj[w + 2] as u32 << 16 | obj[w + 3] as u32 << 24;
        assert((x & 0x7FE0FFFF) != 0x2A0003E1 && x != 0x52800000, "a move");
        w += 4;
    }
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Whether `bytes` holds an x86-64 64-bit `mov` between a register and `[rsp + d]` (REX.W 89 or 8B, a
// ModRM byte with a SIB byte of rsp alone).
const fn rsp_moves(bytes: &Vector<u8>) bool {
    for at in 0..bytes.len() - 3 {
        let r = bytes[at];
        let m = bytes[at + 2];
        if (r & 0xF8) == 0x48 && (bytes[at + 1] == 0x89 || bytes[at + 1] == 0x8B) && m < 0xC0 && (m & 7) == 4 && bytes[at + 3] == 0x24 {
            return true;
        }
    }
    return false;
}

// x86-64: the registers a loop's values take are capped by the largest need of the loop's blocks, not of
// the body: `@acc`'s last block multiplies with an overflow test, which needs 8 registers, while its loop keeps 7 values,
// all in registers (no `[rsp]` move). It gives the C results.
@test
fn x86_loop_homes_take_their_blocks_cap() {
    let lir = M"(lir ptr 8
sym @acc fn global
fn @acc
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3, v3, v3, v3)
b1(v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = icmp.ult v5, v1
  br v10, b2, b3
b2:
  v11 = ptradd v0, v5 * 8
  v12 = load.i64 v11 align 3
  v13 = add.i64 v6, v12
  v14 = xor.i64 v7, v12
  v15 = sub.i64 v8, v12
  v16 = or.i64 v9, v12
  v17 = add.i64 v5, v4
  jmp b1(v17, v13, v14, v15, v16)
b3:
  v18 = add.i64 v6, v7
  v19 = add.i64 v18, v8
  v20 = add.i64 v19, v9
  store v20, v2 align 3
  jmp b4
b4:
  v21 = load.i64 v2 align 3
  v22, v23 = mulo.u.i64 v21, v21
  v24 = zext.i64 v23
  v25 = add.i64 v22, v24
  store v25, v2+8 align 3
  ret
)";
    let drv = M"(#include <stdint.h>
void acc(const uint64_t *, int64_t, uint64_t *);
int main(void) {
  static uint64_t s[9];
  uint64_t a = 0, b = 0, c = 0, d = 0, e = 0, f = 0, g = 0, h = 0;
  for (int k = 0; k < 9; k++) {
    s[k] = (uint64_t)k * 0x9E3779B97F4A7C15u + 3;
    a += s[k]; b ^= s[k]; c -= s[k]; d |= s[k];
  }
  uint64_t r[2] = {5, 7};
  acc(s, 9, r);
  uint64_t w = a + b + c + d;
  (void)a; (void)b; (void)c; (void)d; (void)e; (void)f; (void)g; (void)h;
  uint64_t q;
  int o = __builtin_mul_overflow(w, w, &q);
  return r[0] != w || r[1] != q + (uint64_t)o;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    assert(!rsp_moves(&obj), "a spill");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A call's aggregate result in registers that loads alone read stays in those registers: the loads fold
// into no memory operand (`lv::result_load`) and its slot has no memory (`rslot`); the swap of the two parts
// for the return breaks its cycle through r11 (x86-64 `scratch`). `n`, read before the call only, takes no
// callee-saved register (its range ends at its last read in the call's block, `lv::Live::last_read`): arm64
// saves no x19. It gives the C results.
@test
fn call_results_in_registers_stay_there() {
    let lir = M"(lir ptr 8
sym @fp fn global
fn @fp
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i32) -> l0
  slot s0 size 16 align 3
b0(v0: i32, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i32 0
  v4 = iconst.i32 1
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = icmp.eq v0, v3
  br v7, b2, b1
b1:
  v8 = sub.i32 v0, v4
  call @fp(v8, v2) : (i32) -> l0
  v9 = load.i64 v2 align 3
  v10 = load.i64 v2+8 align 3
  v11 = add.i64 v9, v10
  store v10, v1 align 3
  store v11, v1+8 align 3
  ret
b2:
  store v5, v1 align 3
  store v6, v1+8 align 3
  ret
)";
    let drv = "#include <stdint.h>\ntypedef struct { uint64_t a, b; } P;\nP fp(uint32_t);\nint main(void) {\n  uint64_t a = 0, b = 1;\n  for (uint32_t n = 0; n < 60; n++) {\n    P p = fp(n);\n    if (p.a != a || p.b != b) return 1;\n    uint64_t t = a + b; a = b; b = t;\n  }\n  return 0;\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    assert(!rsp_moves(&obj), "a store of the result");
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "the object");
    // `stp xN, x19, [sp, #-d]!`: x19 saved.
    assert_eq(elf_text_count(&a64, 0xFFC07C00, 0xA9804C00), 0);
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Whether `bytes` holds an x86-64 64-bit copy between two registers (REX.W 89 or 8B, a register ModRM
// byte) but the frame's `mov rbp, rsp`.
const fn reg_copies(bytes: &Vector<u8>) bool {
    for at in 0..bytes.len() - 2 {
        let m = bytes[at + 2];
        if (bytes[at] & 0xFA) == 0x48 && (bytes[at + 1] == 0x89 || bytes[at + 1] == 0x8B) && m >= 0xC0 && !(bytes[at] == 0x48 && bytes[at + 1] == 0x89 && m == 0xE5) {
            return true;
        }
    }
    return false;
}

// A 16-byte vector of a System V aggregate passed in two 8-byte xmm halves is one `punpcklqdq` of them (66 0F
// 6C), and one stored to a result of two such halves gives the high one by `pshufd` (66 0F 70): no copy
// through the stack (`movdqu`, F3 0F 6F or 7F). It gives the C results.
@test
fn vectors_over_two_register_halves_stay_in_registers() {
    let lir = M"(lir ptr 8
sym @v4add fn global
fn @v4add
  layout l0 size 16 align 2 [0 f32, 4 f32, 8 f32, 12 f32]
  sig (l0, l0) -> l0
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4f32 v0 align 2
  v4 = load.v4f32 v1 align 2
  v5 = fadd.v4f32 v3, v4
  store v5, v2 align 2
  ret
)";
    let drv = "typedef struct { float x, y, z, w; } V4;\nV4 v4add(V4, V4);\nint main(void) {\n  V4 a = {1, 2, 3, 4}, b = {10, 20, 30, 40};\n  V4 r = v4add(a, b);\n  return !(r.x == 11 && r.y == 22 && r.z == 33 && r.w == 44);\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let unpck: [u8; 3] = [0x66, 0x0F, 0x6C];
    let shuf: [u8; 3] = [0x66, 0x0F, 0x70];
    let ld: [u8; 3] = [0xF3, 0x0F, 0x6F];
    let st: [u8; 3] = [0xF3, 0x0F, 0x7F];
    assert(
        holds(&obj, unpck[0..3]) && holds(&obj, shuf[0..3]) && !holds(&obj, ld[0..3]) && !holds(&obj, st[0..3]),
        "the halves",
    );
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// arm64: the side of a `cbnz` taken when the register is 0, which that branch alone enters, starts with it 0
// (`zin`): its `return 0` moves nothing (no `mov w0, #0`, 52800000). A parameter whose range holds no
// instruction that writes an argument register keeps the register it arrives in (`quiet_param`): `@half`'s
// `n` stays in x0 across its blocks (no `mov xN, x0`). x86-64 reads a float constant operand from its data
// (`mulsd xmm0, [rip + d]`: F2 0F 59 05). They give the C results.
@test
fn zero_sides_argument_homes_and_constant_operands() {
    let lir = M"(lir ptr 8
sym @deref fn global
sym @half fn global
sym @scale fn global
fn @deref
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = iconst.ptr 0
  v2 = icmp.ne v0, v1
  br v2, b1, b2
b1:
  v3 = load.i32 v0 align 2
  ret v3
b2:
  v4 = iconst.i32 0
  ret v4
fn @half
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = icmp.eq v0, v1
  br v3, b2, b1
b1:
  v4 = sub.i32 v0, v2
  v5 = call.i32 @half(v4) : (i32) -> i32
  v6 = add.i32 v5, v2
  ret v6
b2:
  ret v2
fn @scale
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x4004000000000000
  v2 = fmul.f64 v0, v1
  ret v2
)";
    let drv = "#include <stdint.h>\nint32_t deref(const int32_t *);\nint32_t half(int32_t);\ndouble scale(double);\nint main(void) {\n  int32_t x = 7;\n  if (deref(&x) != 7 || deref(0) != 0) return 1;\n  if (half(0) != 1 || half(9) != 10) return 2;\n  if (scale(2.0) != 5.0) return 3;\n  return 0;\n}\n";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "the object");
    assert_eq(elf_text_count(&a64, 0xFFFFFFFF, 0x52800000), 0);
    assert_eq(elf_text_count(&a64, 0xFFFFFFE0, 0xAA0003E0), 0);
    let mut x64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x64), "the object");
    let mulk: [u8; 4] = [0xF2, 0x0F, 0x59, 0x05];
    assert(holds(&x64, mulk[0..4]), "a constant operand");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64 with AVX: a lane operation is the VEX form of three operands, no copy of its first operand (no
// `movaps`, 0F 28 with a register ModRM), and a vector load its one use reads second folds into it
// (`lv::FOLD_VLDOP`): `vaddps x, x, [m]` (C5, 58, a memory ModRM), 16 and 32 bytes.
@test
fn avx_lane_operations_take_three_operands_and_read_memory() {
    let lir = M"(lir ptr 8
sym @mix fn global
sym @mix8 fn global
fn @mix
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 2
  v3 = load.v4f32 v1 align 2
  v4 = fadd.v4f32 v2, v3
  v5 = fmul.v4f32 v4, v2
  store v5, v0 align 2
  ret
fn @mix8
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8f32 v0 align 2
  v3 = load.v8f32 v1 align 2
  v4 = fadd.v8f32 v2, v3
  v5 = fmul.v8f32 v4, v2
  store v5, v0 align 2
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), WIDE, &mut obj),
        "the object",
    );
    // A VEX prefix of map 0F (C5, or C4 with map 1): its L bit, opcode and ModRM's mod; 58 (vaddps) with a
    // memory operand, 59 (vmulps) with a register one.
    let mut mem = [0u32; 2];
    let mut mul = 0u32;
    let mut copies = false;
    for at in 0..obj.len() - 4 {
        let c4 = obj[at] == 0xC4 && (obj[at + 1] & 0x1F) == 1;
        if obj[at] == 0xC5 || c4 {
            let k = at + 1 + c4 as usize;
            if obj[k + 1] == 0x58 && obj[k + 2] >> 6 != 3 {
                mem[(obj[k] >> 2 & 1) as usize] += 1;
            }
            if obj[k + 1] == 0x59 && obj[k + 2] >> 6 == 3 {
                mul += 1;
            }
        }
        copies = copies || obj[at] == 0x0F && obj[at + 1] == 0x28 && obj[at + 2] >= 0xC0;
    }
    assert(mem[0] == 1 && mem[1] == 1 && mul == 2 && !copies, "the VEX forms");
}

// x86-64: a loop's chain of sums from its accumulator to the value the back edge passes it stays in the
// accumulator's register (`x64gen::step_chain`): every `addss` (F3, maybe a REX, 0F 58) writes one register,
// and at most one register `movaps` (0F 28, the result into xmm0) is left. It gives the C sum.
@test
fn a_loops_chain_of_sums_stays_in_its_accumulators_register() {
    let lir = M"(lir ptr 8
sym @sum2 fn global
fn @sum2
  sig (ptr, i64) -> f32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = fconst.f32 0x0
  v4 = iconst.i64 2
  jmp b1(v2, v3)
b1(v5: i64, v6: f32):
  v7 = ptradd v0, v5 * 4
  v8 = load.f32 v7 align 2
  v9 = load.f32 v7+4 align 2
  v10 = fadd.f32 v6, v8
  v11 = fadd.f32 v10, v9
  v12 = add.i64 v5, v4
  v13 = icmp.ult v12, v1
  br v13, b1(v12, v11), b2
b2:
  ret v11
)";
    let drv = "float sum2(const float *, long);\nint main(void) {\n  float a[6] = {1, 2, 3, 4, 5, 6};\n  return sum2(a, 6) != 21.0f;\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let mut dst = Vector::<u32>::new();
    let mut copies = 0u32;
    for at in 0..obj.len() - 4 {
        let rex = (obj[at + 1] & 0xF0) == 0x40;
        let k = at + 1 + rex as usize;
        if obj[at] == 0xF3 && obj[k] == 0x0F && obj[k + 1] == 0x58 {
            let r = if rex {
                (obj[at + 1] >> 2 & 1) as u32
            } else {
                0
            };
            dst.push(r << 3 | (obj[k + 2] >> 3 & 7) as u32);
        }
        copies += (obj[at] == 0x0F && obj[at + 1] == 0x28 && obj[at + 2] >= 0xC0) as u32;
    }
    assert(dst.len() == 2 && dst[0] == dst[1] && copies <= 1, "the chain");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// arm64: a load pairs with a later load of the bytes beside it through the same address when nothing between
// writes memory (`a64gen::load_partner`): four 4-byte loads in any order are two `ldp` (29400000, mask
// FFC00000) and no `ldr` (B9400000). A select of two constants, one of them 1, is the other's `mov` and
// `csinc` against the zero register (1A9F0400, mask FFFF0C00): one `movz` (52800000, mask FF800000). They
// give the C results.
@test
fn later_loads_pair_and_constant_selects_take_csinc() {
    let lir = M"(lir ptr 8
sym @sum4 fn global
sym @pick fn global
fn @sum4
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0+12 align 2
  v2 = load.i32 v0 align 2
  v3 = add.i32 v1, v2
  v4 = load.i32 v0+4 align 2
  v5 = add.i32 v3, v4
  v6 = load.i32 v0+8 align 2
  v7 = add.i32 v5, v6
  ret v7
fn @pick
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.ne v0, v1
  v3 = iconst.i32 9
  v4 = iconst.i32 1
  v5 = select.i32 v2, v3, v4
  ret v5
)";
    let drv = "#include <stdint.h>\nint32_t sum4(const int32_t *);\nint32_t pick(int32_t);\nint main(void) {\n  int32_t a[4] = {1, 2, 3, 4};\n  return !(sum4(a) == 10 && pick(5) == 9 && pick(0) == 1);\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    assert_eq(elf_text_count(&obj, 0xFFC00000, 0x29400000), 2);
    assert_eq(elf_text_count(&obj, 0xFFC00000, 0xB9400000), 0);
    assert_eq(elf_text_count(&obj, 0xFFFF0C00, 0x1A9F0400), 1);
    assert_eq(elf_text_count(&obj, 0xFF800000, 0x52800000), 1);
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64 with AVX-512 keeps a loop's values in xmm16..xmm31 too (EVEX forms): 22 accumulators (10 `v4f32`
// sums, 6 `v4i32` sums and xors of loads shifted by an immediate, 4 `f64` sums, 2 `v2f64` differences) stay
// in registers, no frame (no `sub rsp`: 48 83 EC or 48 81 EC), where SSE2's 16 registers spill. It gives the
// C results.
@test
fn a_loops_many_accumulators_take_the_upper_vector_registers() {
    let mut t = String::from(
        "lir ptr 8\nsym @acc fn global\nfn @acc\n  sig (ptr, i64, ptr) -> void\nb0(v0: ptr, v1: i64, v2: ptr):\n  v3 = iconst.i64 0\n  v4 = iconst.i64 1\n  v5 = iconst.i32 3\n  v6 = splat.v4i32 v5\n  v7 = fconst.f32 0x0\n  v8 = splat.v4f32 v7\n  v9 = iconst.i32 0\n  v10 = splat.v4i32 v9\n  v11 = fconst.f64 0x0\n  v12 = splat.v2f64 v11\n  jmp b1(v3, v0",
    );
    let ty: [str; 4] = ["v4f32", "v4i32", "f64", "v2f64"];
    let zero: [u32; 4] = [8, 10, 11, 12];
    // Accumulator `k`'s kind (an index of `ty`) and offset in a 320-byte record.
    let kind = |k: u32| if k < 10 {
        0u32
    } else if k < 16 {
        1u32
    } else if k < 20 {
        2u32
    } else {
        3u32
    };
    let off = |k: u32| if k < 16 {
        16 * k
    } else if k < 20 {
        256 + 8 * (k - 16)
    } else {
        288 + 16 * (k - 20)
    };
    for k in 0..22u32 {
        t.format_into(", v{}", unsafe zero[kind(k) as usize]);
    }
    t.push_str(")\nb1(v13: i64, v14: ptr");
    for k in 0..22u32 {
        t.format_into(", v{}: {}", 15 + k, unsafe ty[kind(k) as usize]);
    }
    t.push_str("):\n  v37 = icmp.ult v13, v1\n  br v37, b2, b3\nb2:\n");
    let mut n: u32 = 38;
    let mut next = Vector::<u32>::new();
    for k in 0..22u32 {
        let tk = unsafe ty[kind(k) as usize];
        t.format_into("  v{} = load.{} v14+{} align 2\n", n, tk, off(k));
        let x = n;
        n += 1;
        if kind(k) == 1 && (k - 10) % 2 == 1 {
            t.format_into("  v{} = shl.v4i32 v{}, v6\n  v{} = xor.v4i32 v{}, v{}\n", n, x, n + 1, 15 + k, n);
            n += 2;
        } else {
            let op = if kind(k) == 1 {
                "add"
            } else if kind(k) == 3 {
                "fsub"
            } else {
                "fadd"
            };
            t.format_into("  v{} = {}.{} v{}, v{}\n", n, op, tk, 15 + k, x);
            n += 1;
        }
        next.push(n - 1);
    }
    t.format_into("  v{} = add.i64 v13, v4\n  v{} = ptradd v14+320\n  jmp b1(v{}, v{}", n, n + 1, n, n + 1);
    for k in 0..22usize {
        t.format_into(", v{}", next[k]);
    }
    t.push_str(")\nb3:\n");
    for k in 0..22u32 {
        t.format_into("  store v{}, v2+{} align 2\n", 15 + k, off(k));
    }
    t.push_str("  ret\n");
    let drv = M"(#include <stdint.h>
#include <string.h>
typedef struct { float f[40]; uint32_t u[24]; double d[8]; } B;
void acc(const B *, int64_t, B *);
static void fill(B *b, int it) {
  for (int j = 0; j < 40; j++) b->f[j] = (float)((it * 7 + j) % 13) - 6.0f;
  for (int j = 0; j < 24; j++) b->u[j] = (uint32_t)it * 2654435761u + (uint32_t)j * 40503u;
  for (int j = 0; j < 8; j++) b->d[j] = (double)((it * 5 + j) % 11) * 0.5;
}
int main(void) {
  static B in[5];
  B out, ref;
  for (int it = 0; it < 5; it++) fill(&in[it], it);
  fill(&out, 9);
  memset(&ref, 0, sizeof ref);
  for (int it = 0; it < 5; it++) {
    for (int j = 0; j < 40; j++) ref.f[j] += in[it].f[j];
    for (int j = 0; j < 24; j++) ref.u[j] = j / 4 % 2 == 0 ? ref.u[j] + in[it].u[j] : ref.u[j] ^ in[it].u[j] << 3;
    for (int j = 0; j < 4; j++) ref.d[j] += in[it].d[j];
    for (int j = 4; j < 8; j++) ref.d[j] -= in[it].d[j];
  }
  acc(in, 5, &out);
  return memcmp(&out, &ref, sizeof out) != 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let (linux, x64) = (tgt::axis_index("linux", false), tgt::axis_index("x86_64", true));
    let s8: [u8; 3] = [0x48, 0x83, 0xEC];
    let s32: [u8; 3] = [0x48, 0x81, 0xEC];
    assert(object_of(&t, linux, x64, 0, &mut obj), "the SSE2 object");
    assert(holds(&obj, s8[0..3]) || holds(&obj, s32[0..3]), "SSE2 spills");
    assert(object_of(&t, linux, x64, Z512, &mut obj), "the AVX-512 object");
    assert(!holds(&obj, s8[0..3]) && !holds(&obj, s32[0..3]), "no frame with AVX-512");
    assert(object_of(&t, tgt::axis_index("windows", false), x64, Z512, &mut obj), "the Microsoft x64 AVX-512 object");
    if !cli::has_cc() {
        return;
    }
    assert_eq(run_native(&t, drv), 0);
    assert_eq(run_wide(&t, drv), 0);
    assert_eq(run_zmm(&t, drv), 0);
}

// A loop's entry values made for the entry edge alone take their header parameters' registers
// (`Live::assign`): 20 `v4f32` sums loaded before the loop, more than the temporaries, spill none
// with AVX-512 (no `sub rsp`: 48 83 EC or 48 81 EC). It gives the C sums.
@test
fn a_loops_loaded_entry_values_take_its_registers() {
    let mut t = String::from(
        "lir ptr 8\nsym @sums fn global\nfn @sums\n  sig (ptr, i64, ptr) -> void\nb0(v0: ptr, v1: i64, v2: ptr):\n  v3 = iconst.i64 0\n  v4 = iconst.i64 1\n",
    );
    for k in 0..20u32 {
        t.format_into("  v{} = load.v4f32 v2+{} align 2\n", 5 + k, 16 * k);
    }
    t.push_str("  jmp b1(v3, v0");
    for k in 0..20u32 {
        t.format_into(", v{}", 5 + k);
    }
    t.push_str(")\nb1(v25: i64, v26: ptr");
    for k in 0..20u32 {
        t.format_into(", v{}: v4f32", 27 + k);
    }
    t.push_str("):\n  v47 = icmp.ult v25, v1\n  br v47, b2, b3\nb2:\n");
    for k in 0..20u32 {
        t.format_into(
            "  v{} = load.v4f32 v26+{} align 2\n  v{} = fadd.v4f32 v{}, v{}\n",
            48 + 2 * k,
            16 * k,
            49 + 2 * k,
            27 + k,
            48 + 2 * k,
        );
    }
    t.push_str("  v88 = add.i64 v25, v4\n  v89 = ptradd v26+320\n  jmp b1(v88, v89");
    for k in 0..20u32 {
        t.format_into(", v{}", 49 + 2 * k);
    }
    t.push_str(")\nb3:\n");
    for k in 0..20u32 {
        t.format_into("  store v{}, v2+{} align 2\n", 27 + k, 16 * k);
    }
    t.push_str("  ret\n");
    let mut obj = Vector::<u8>::new();
    let s8: [u8; 3] = [0x48, 0x83, 0xEC];
    let s32: [u8; 3] = [0x48, 0x81, 0xEC];
    assert(
        object_of(&t, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), Z512, &mut obj),
        "the AVX-512 object",
    );
    assert(!holds(&obj, s8[0..3]) && !holds(&obj, s32[0..3]), "no frame with AVX-512");
    let drv = M"(#include <stdint.h>
void sums(const float *, int64_t, float *);
int main(void) {
  static float in[3][80];
  float out[80], ref[80];
  for (int i = 0; i < 3; i++) for (int j = 0; j < 80; j++) in[i][j] = (float)((i * 7 + j) % 13) - 6.0f;
  for (int j = 0; j < 80; j++) out[j] = ref[j] = (float)(j % 5);
  for (int i = 0; i < 3; i++) for (int j = 0; j < 80; j++) ref[j] += in[i][j];
  sums(&in[0][0], 3, out);
  for (int j = 0; j < 80; j++) if (out[j] != ref[j]) return 1;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(&t, drv), 0);
        assert_eq(run_zmm(&t, drv), 0);
    }
}

// A second loop's parameters share the registers of the values its one entry passes, also when those
// continue the first loop's parameters (`Live::assign`): a 128-bit sum of
// products over an unrolled loop and its remainder loop keeps every value in a register on x86-64 without
// a frame pointer, no frame below the saved registers (no `sub rsp`: 48 83 EC or 48 81 EC). It gives the C
// sum.
@test
fn a_remainder_loop_takes_its_entrys_registers() {
    let lir = M"(lir ptr 8
sym @mac fn global
fn @mac
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  layout l1 size 16 align 3 [0 i64, 8 i64]
  sig (l0, i64) -> l1
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = load.i64 v0+8 align 3
  v4 = load.ptr v0 align 3
  v5 = iconst.i64 4
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  v8 = iconst.i64 -4
  v9 = and.i64 v3, v8
  v10 = icmp.ne v9, v6
  br v10, b3(v6, v6, v6), b1(v6, v6, v6)
b1(v11: i64, v12: i64, v13: i64):
  v14 = icmp.ult v11, v3
  br v14, b2(v11, v12, v13), b4(v12, v13)
b2(v15: i64, v16: i64, v17: i64):
  v18 = ptradd v4, v15 * 8
  v19 = load.i64 v18 align 3
  v20 = mul.i64 v19, v1
  v21 = mulhu.i64 v19, v1
  v22, v23 = addo.u.i64 v16, v20
  v24, v25 = addo.u.i64 v17, v21
  v26 = zext.i64 v23
  v27, v28 = addo.u.i64 v24, v26
  v29 = add.i64 v15, v7
  v30 = icmp.ult v29, v3
  br v30, b2(v29, v22, v27), b4(v22, v27)
b3(v31: i64, v32: i64, v33: i64):
  v34 = ptradd v4, v31 * 8
  v35 = load.i64 v34 align 3
  v36 = mul.i64 v35, v1
  v37 = mulhu.i64 v35, v1
  v38, v39 = addo.u.i64 v32, v36
  v40, v41 = addo.u.i64 v33, v37
  v42 = zext.i64 v39
  v43, v44 = addo.u.i64 v40, v42
  v45 = load.i64 v34+8 align 3
  v46 = mul.i64 v45, v1
  v47 = mulhu.i64 v45, v1
  v48, v49 = addo.u.i64 v38, v46
  v50, v51 = addo.u.i64 v43, v47
  v52 = zext.i64 v49
  v53, v54 = addo.u.i64 v50, v52
  v55 = load.i64 v34+16 align 3
  v56 = mul.i64 v55, v1
  v57 = mulhu.i64 v55, v1
  v58, v59 = addo.u.i64 v48, v56
  v60, v61 = addo.u.i64 v53, v57
  v62 = zext.i64 v59
  v63, v64 = addo.u.i64 v60, v62
  v65 = load.i64 v34+24 align 3
  v66 = mul.i64 v65, v1
  v67 = mulhu.i64 v65, v1
  v68, v69 = addo.u.i64 v58, v66
  v70, v71 = addo.u.i64 v63, v67
  v72 = zext.i64 v69
  v73, v74 = addo.u.i64 v70, v72
  v75 = add.i64 v31, v5
  v76 = icmp.ne v75, v9
  br v76, b3(v75, v68, v73), b1(v75, v68, v73)
b4(v77: i64, v78: i64):
  store v77, v2 align 3
  store v78, v2+8 align 3
  ret
)";
    let drv = "#include <stdint.h>\ntypedef struct { const uint64_t *p; int64_t n; } S;\ntypedef struct { uint64_t lo, hi; } R;\nR mac(S, uint64_t);\nint main(void) {\n  uint64_t s[7] = {~0ull, 2, ~0ull, 4, 5, ~0ull, 7};\n  unsigned __int128 t = 0;\n  for (int i = 0; i < 7; i++) t += (unsigned __int128)s[i] * 0x123456789abcdefull;\n  R r = mac((S){s, 7}, 0x123456789abcdefull);\n  return !(r.lo == (uint64_t)t && r.hi == (uint64_t)(t >> 64));\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), OMIT_FP, &mut obj),
        "the object",
    );
    let s8: [u8; 3] = [0x48, 0x83, 0xEC];
    let s32: [u8; 3] = [0x48, 0x81, 0xEC];
    assert(!holds(&obj, s8[0..3]) && !holds(&obj, s32[0..3]), "no frame below the saved registers");
    // The remainder loop's high sum (`adc`) is written over its accumulator, which ends there
    // (`lv::Live.two`): 16 register copies in all, 19 with a register of its own.
    assert(x64_copies(&obj) <= 16, "the sums are made in place");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// arm64: a select side that is another value plus 1, negated or inverted folds into the select
// (`lv::FOLD_CSEL`): `csinc` from that value (9A800400, mask FFE00C00), no `add` (91000000, mask
// FF800000), and `csneg` (DA800400) for a negation. They give the C results.
@test
fn a_select_side_stepped_from_any_value_is_one_conditional_step() {
    let lir = M"(lir ptr 8
sym @up fn global
sym @flip fn global
fn @up
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = icmp.ult v0, v1
  v4 = iconst.i64 1
  v5 = add.i64 v2, v4
  v6 = select.i64 v3, v5, v0
  ret v6
fn @flip
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = icmp.slt v0, v1
  v4 = neg.i64 v2
  v5 = select.i64 v3, v1, v4
  ret v5
)";
    let drv = "#include <stdint.h>\nint64_t up(int64_t, int64_t, int64_t);\nint64_t flip(int64_t, int64_t, int64_t);\nint main(void) {\n  return !(up(1, 2, 5) == 6 && up(3, 2, 5) == 3 && flip(1, 2, 7) == 2 && flip(3, 2, 7) == -7);\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), OMIT_FP, &mut obj),
        "the object",
    );
    assert_eq(elf_text_count(&obj, 0xFFE00C00, 0x9A800400), 1);
    assert_eq(elf_text_count(&obj, 0xFFE00C00, 0xDA800400), 1);
    assert_eq(elf_text_count(&obj, 0xFF800000, 0x91000000), 0);
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Two selects on one boolean in a block test it once when nothing between writes the flags: one arm64
// `tst wN, #0xff` (ANDS WZR, 7200001F with Rn, mask FFFFFC1F) and one x86-64 `test r8, 0xff` (F6 /0 FF).
// They give the C results.
@test
fn selects_on_one_boolean_test_it_once() {
    let lir = M"(lir ptr 8
sym @two fn global
fn @two
  sig (i8, i32, i32) -> i32
b0(v0: i8, v1: i32, v2: i32):
  v3 = iconst.i32 7
  v4 = select.i32 v0, v1, v3
  v5 = iconst.i32 9
  v6 = select.i32 v0, v2, v5
  v7 = add.i32 v4, v6
  ret v7
)";
    let drv = "#include <stdint.h>\nint32_t two(_Bool, int32_t, int32_t);\nint main(void) {\n  return !(two(1, 3, 4) == 7 && two(0, 3, 4) == 16);\n}\n";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "the object");
    assert_eq(elf_text_count(&a64, 0xFFFFFC1F, 0x72001C1F), 1);
    let mut x64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x64), "the object");
    let mut tests = 0u32;
    for at in 0..x64.len() - 2 {
        tests += (x64[at] == 0xF6 && (x64[at + 1] & 0xF8) == 0xC0 && x64[at + 2] == 0xFF) as u32;
    }
    assert_eq(tests, 1);
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64: `fabs`, `fabsf`, `round` and `roundf` read their masks from the body's constants, in any
// registers: `andpd`/`andps` with a rip-relative mask for the magnitudes, `orpd`/`orps` with the half below
// 0.5 for the roundings, no mask built in a register (`pcmpeqd`). They give the C library's results.
@test
fn float_magnitudes_and_roundings_read_their_masks() {
    let lir = M"(lir ptr 8
sym @fabs fn global
sym @fabsf fn global
sym @round fn global
sym @roundf fn global
sym @mag fn global
sym @magf fn global
sym @rnd fn global
sym @rndf fn global
fn @mag
  sig (f64, f64) -> f64
b0(v0: f64, v1: f64):
  v2 = call.f64 @fabs(v1) : (f64) -> f64
  v3 = fadd.f64 v0, v2
  ret v3
fn @magf
  sig (f32) -> f32
b0(v0: f32):
  v1 = call.f32 @fabsf(v0) : (f32) -> f32
  ret v1
fn @rnd
  sig (f64, f64) -> f64
b0(v0: f64, v1: f64):
  v2 = call.f64 @round(v1) : (f64) -> f64
  v3 = fsub.f64 v0, v2
  ret v3
fn @rndf
  sig (f32) -> f32
b0(v0: f32):
  v1 = call.f32 @roundf(v0) : (f32) -> f32
  ret v1
)";
    let drv = "#include <math.h>\ndouble mag(double, double);\nfloat magf(float);\ndouble rnd(double, double);\nfloat rndf(float);\nint main(void) {\n  double v[8] = {0.5, -0.5, 1.5, -2.5, 0.49999999999999994, -0.0, 4503599627370497.0, -7.25};\n  for (int i = 0; i < 8; i++) {\n    double x = v[i];\n    float f = (float)x;\n    if (mag(1.0, x) != 1.0 + fabs(x) || magf(f) != fabsf(f)) return 1;\n    if (rnd(1.0, x) != 1.0 - round(x) || rndf(f) != roundf(f)) return 2;\n  }\n  return 0;\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), SSE41, &mut obj),
        "the object",
    );
    // Each `and` (0F 54) or `or` (0F 56) of a rip-relative operand (ModRM 00 reg 101), each `pcmpeqd`
    // (0F 76).
    let mut ands = 0u32;
    let mut ors = 0u32;
    let mut ones = 0u32;
    for at in 0..obj.len() - 2 {
        let rip = (obj[at + 2] & 0xC7) == 0x05;
        ands += (obj[at] == 0x0F && obj[at + 1] == 0x54 && rip) as u32;
        ors += (obj[at] == 0x0F && obj[at + 1] == 0x56 && rip) as u32;
        ones += (obj[at] == 0x0F && obj[at + 1] == 0x76) as u32;
    }
    assert(ands == 2 && ors == 2 && ones == 0, "the masks");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64: a select between two constants on a boolean in a register is `movzx` and `lea` when their
// difference is 1, 2, 3, 4, 5, 8 or 9: no `cmov` (0F 40 to 4F) nor `test` (F6 /0) but `@back`'s (3 - 7
// wraps); `[4*r + 3]` takes the SIB form without a base (8D, ModRM 00 reg 100, SIB base 101). They give the
// C results.
@test
fn a_select_of_constants_on_a_boolean_is_a_scaled_sum() {
    let lir = M"(lir ptr 8
sym @pick4 fn global
sym @pick3 fn global
sym @back fn global
fn @pick4
  sig (i8) -> i32
b0(v0: i8):
  v1 = iconst.i32 7
  v2 = iconst.i32 3
  v3 = select.i32 v0, v1, v2
  ret v3
fn @pick3
  sig (i8) -> i64
b0(v0: i8):
  v1 = iconst.i64 -2
  v2 = iconst.i64 -5
  v3 = select.i64 v0, v1, v2
  ret v3
fn @back
  sig (i8) -> i32
b0(v0: i8):
  v1 = iconst.i32 3
  v2 = iconst.i32 7
  v3 = select.i32 v0, v1, v2
  ret v3
)";
    let drv = "#include <stdint.h>\nint32_t pick4(_Bool);\nint64_t pick3(_Bool);\nint32_t back(_Bool);\nint main(void) {\n  return !(pick4(1) == 7 && pick4(0) == 3 && pick3(1) == -2 && pick3(0) == -5 && back(1) == 3 && back(0) == 7);\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), OMIT_FP, &mut obj),
        "the object",
    );
    let mut cmovs = 0u32;
    let mut tests = 0u32;
    let mut nobase = 0u32;
    for at in 0..obj.len() - 2 {
        cmovs += (obj[at] == 0x0F && (obj[at + 1] & 0xF0) == 0x40 && obj[at + 2] >= 0xC0) as u32;
        tests += (obj[at] == 0xF6 && (obj[at + 1] & 0xF8) == 0xC0) as u32;
        nobase += (obj[at] == 0x8D && (obj[at + 1] & 0xC7) == 0x04 && (obj[at + 2] & 7) == 5) as u32;
    }
    assert(cmovs == 1 && tests == 1 && nobase == 1, "the scaled sums");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// An atomic's result takes the register of an operand that dies there: x86-64 `lock xadd` returns the old
// value in the register the constant was built in (no copy), arm64's compare-and-swap sets its flag in the
// pointer's register, which the return takes (no `mov x0`; an exclusive-access loop's old value cannot take
// the address's register, which the loop reads again). They give the C results.
@test
fn atomic_results_take_dying_operands_registers() {
    let swap = M"(sym @swap fn global
fn @swap
  sig (ptr, i32, i32) -> i8
b0(v0: ptr, v1: i32, v2: i32):
  v3 = acas v0, v1, v2 seq_cst seq_cst
  ret v3
)";
    let lir = format(
        M"(lir ptr 8
sym @inc fn global
fn @inc
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 1
  v2 = armw.add.i64 v1, v0 relaxed
  ret v2
{})",
        swap,
    );
    let drv = "#include <stdint.h>\nint64_t inc(int64_t *);\nint8_t swap(int32_t *, int32_t, int32_t);\nint main(void) {\n  int64_t c = 41;\n  if (inc(&c) != 41 || c != 42) return 1;\n  int32_t x = 5;\n  if (swap(&x, 4, 9) != 0 || x != 5) return 2;\n  if (swap(&x, 5, 9) != 1 || x != 9) return 3;\n  return 0;\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(object_of(&lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let mut a64 = Vector::<u8>::new();
    let one = format("lir ptr 8\n{}", swap);
    assert(
        object_of(&one, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64),
        "the object",
    );
    // `mov rax, rcx` (the old value copied) after `xadd`.
    let mut copied = false;
    for at in 0..obj.len() - 2 {
        copied = copied || obj[at] == 0x48 && (obj[at + 1] == 0x89 && obj[at + 2] == 0xC8 || obj[at + 1] == 0x8B && obj[at + 2] == 0xC1);
    }
    assert(!copied, "a copy of the old value");
    // `mov x0, xN`.
    assert_eq(elf_text_count(&a64, 0xFFE0FFFF, 0xAA0003E0), 0);
    if cli::has_cc() {
        assert_eq(run_native(&lir, drv), 0);
    }
}

// x86-64: a loop's sums that one `lea` makes (`acc + s[i] * 5 + 72`, two accumulators) take their header
// parameters' registers, so the back edge moves nothing (no register copy). It gives the C results.
@test
fn x86_lea_steps_take_their_parameters_registers() {
    let lir = M"(lir ptr 8
sym @lacc fn global
fn @lacc
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 72
  v6 = iconst.i64 5
  jmp b1(v3, v3, v3)
b1(v7: i64, v8: i64, v9: i64):
  v10 = icmp.ult v7, v1
  br v10, b2, b3
b2:
  v11 = ptradd v0, v7 * 8
  v12 = load.i64 v11 align 3
  v13 = mul.i64 v12, v6
  v14 = add.i64 v13, v5
  v15 = add.i64 v8, v14
  v16 = load.i64 v11+8 align 3
  v17 = add.i64 v16, v5
  v18 = add.i64 v9, v17
  v19 = add.i64 v7, v4
  jmp b1(v19, v15, v18)
b3:
  store v8, v2 align 3
  store v9, v2+8 align 3
  ret
)";
    let drv = M"(#include <stdint.h>
void lacc(const uint64_t *, int64_t, uint64_t *);
int main(void) {
  static uint64_t s[10];
  uint64_t a = 0, b = 0;
  for (int k = 0; k < 10; k++) s[k] = (uint64_t)k * 0x9E3779B97F4A7C15u + 3;
  for (int k = 0; k < 9; k++) {
    a += s[k] * 5 + 72;
    b += s[k + 1] + 72;
  }
  uint64_t r[2] = {0, 0};
  lacc(s, 9, r);
  return r[0] != a || r[1] != b;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    assert(!reg_copies(&obj), "a copy");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A select of a value plus 1 and the value under a test against 0 adds the test's 0 or 1, not the
// tested value (a quotient rounded up: `q + (r != 0)`). It gives the C results.
@test
fn selects_of_an_increment_add_their_condition_bit() {
    let lir = M"(lir ptr 8
sym @ceil fn global
fn @ceil
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = udiv.i32 v0, v1
  v5 = mul.i32 v4, v1
  v6 = sub.i32 v0, v5
  v7 = add.i32 v4, v3
  v8 = icmp.ne v6, v2
  v9 = select.i32 v8, v7, v4
  ret v9
)";
    let drv = M"(#include <stdint.h>
uint32_t ceil(uint32_t, uint32_t);
int main(void) {
  static const uint32_t v[6] = {0, 1, 2, 3, 8, 0xFFFFFFFFu};
  for (int i = 0; i < 6; i++)
    for (int k = 1; k < 6; k++)
      if (ceil(v[i], v[k]) != v[i] / v[k] + (v[i] % v[k] != 0)) return 1;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32: a loop's new value takes the local of the parameter it passes to when nothing reads that
// parameter after it: `@bits`'s back edge moves nothing, nor `@bx`'s, whose sum the exit edge passes
// too (no `local.get x`, `local.set y`). `@fib` reads its parameter `b` after its sum
// (`b | 0`, passed on as `a`): the sum keeps its own local. They give the C results.
@test
fn wasm_loop_values_take_their_parameters_locals() {
    let lir = M"(lir ptr 8
sym @bits fn global
sym @fib fn global
sym @bx fn global
fn @bits
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  jmp b1(v0, v1)
b1(v3: i32, v4: i32):
  v5 = and.i32 v3, v2
  v6 = add.i32 v4, v5
  v7 = lshr.i32 v3, v2
  v8 = icmp.ne v7, v1
  br v8, b1(v7, v6), b2
b2:
  ret v6
fn @fib
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  jmp b1(v1, v2, v0)
b1(v3: i32, v4: i32, v5: i32):
  v6 = icmp.eq v5, v1
  br v6, b3, b2
b2:
  v7 = add.i32 v3, v4
  v8 = sub.i32 v5, v2
  v9 = or.i32 v4, v1
  jmp b1(v9, v7, v8)
b3:
  ret v3
fn @bx
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  jmp b1(v0, v1)
b1(v3: i32, v4: i32):
  v5 = and.i32 v3, v2
  v6 = add.i32 v4, v5
  v7 = lshr.i32 v3, v2
  v8 = icmp.ne v7, v1
  br v8, b1(v7, v6), b2(v6)
b2(v9: i32):
  ret v9
)";
    let drv = M"(#include <stdint.h>
uint32_t bits(uint32_t);
uint32_t fib(uint32_t);
uint32_t bx(uint32_t);
int main(void) {
  static const uint32_t v[5] = {0, 1, 7, 0x80000001u, 0xFFFFFFFFu};
  for (int i = 0; i < 5; i++)
    if (bits(v[i]) != (uint32_t)__builtin_popcount(v[i]) || bx(v[i]) != bits(v[i])) return 1;
  uint32_t a = 0, b = 1;
  for (uint32_t n = 0; n < 40; n++) {
    if (fib(n) != a) return 2;
    uint32_t s = a + b;
    a = b;
    b = s;
  }
  return 0;
}
)";
    // `@bits` alone: its loop ends `i32.shr_u`, `local.tee 1`, `br_if 0` (the shift into its parameter's
    // local, the sum in its own: no moves).
    let fb = lir.find("fn @fib") as usize;
    let w = format("lir ptr 4\nsym @bits fn global\n{}", lir.slice(lir.find("fn @bits") as usize, fb));
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let tail: [u8; 5] = [0x76, 0x22, 0x01, 0x0D, 0x00];
    assert(holds(&obj, tail[0..5]), "bits");
    let xs = lir.find("fn @bx") as usize;
    let wx = format("lir ptr 4\nsym @bx fn global\n{}", lir.slice(xs, lir.len()));
    obj.truncate(0);
    assert(
        object_of(&wx, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    for x in 0..4u8 {
        for y in 0..4u8 {
            let cp: [u8; 4] = [0x20, x, 0x21, y];
            assert(x == y || !holds(&obj, cp[0..4]), "bx");
        }
    }
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32: an operation whose first operand stays (a constant, a parameter) computes its second where it
// reads it, no local between: `@np`'s `-1 >> clz(x - 1)` is `i32.const -1`, `local.get 0`, `i32.const 1`,
// `i32.sub`, `i32.clz`, `i32.shr_u`. `@bs`'s byte swap reads its parameter's local twice, no copy. `@chk`'s
// overflow flag, which only the select reads, is computed there (`local.get 0`, `i32.lt_u`, `select`), and
// the select's constant goes before the sum, which stays on the stack (`i32.const 0`, ..., `i32.add`,
// `local.tee`).
// `@mh`'s 64-bit high product splits each parameter from its own local (`local.get 0`, `i64.const 32`,
// `i64.shr_u`), no copy; `@two`'s lane sums read the vector's own local (no `local.get`, `local.tee`).
// `@sx`'s store of `a * x[2] + p[0]` computes the whole sum after its address (`f32.add` then
// `f32.store`, no local), and `@vx`'s of `y * x + p` on four lanes too, `x` from the block before
// (`f32x4.add` then `v128.store`). `@dq`'s sum of the quotient and the remainder made right before it
// computes the remainder after the quotient (`i32.mul`, `i32.sub`, `i32.add`), and `@tb`'s shift its
// count past its folded mask (`i64.extend_i32_u`, `i64.shl`, `i64.shr_u`). `@rv`'s lane reversal reads its
// vector once, a scratch local as the shuffle's unread second operand (no `local.tee x`, `local.get x`).
// `@p5`'s `x * (x * x)^2` computes the moved square of the square first, the square on the stack
// (`i32.mul`, `local.tee 1`, `local.get 1`, `i32.mul`, `local.get 0`, `i32.mul`). `@ce`'s `a + (b == c)`
// computes the comparison in the sum, past its free extension (`i32.eq`, `i32.add`), as `@cl`'s `a + (*p
// == c)` does with the load too, and `@cz`'s `a + (b != 0)` adds 0 or 1, not `b`.
// They give the C results.
@test
fn wasm_second_operands_compute_where_they_are_read() {
    let lir = M"(lir ptr 8
sym @np fn global
sym @dm fn global
sym @dq fn global
sym @tb fn global
sym @rv fn global
sym @p5 fn global
sym @ce fn global
sym @cz fn global
sym @cl fn global
fn @ce
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = icmp.eq v1, v2
  v4 = zext.i32 v3
  v5 = add.i32 v0, v4
  ret v5
fn @cl
  sig (i32, ptr, i32) -> i32
b0(v0: i32, v1: ptr, v2: i32):
  v3 = load.i32 v1 align 2
  v4 = icmp.eq v3, v2
  v5 = zext.i32 v4
  v6 = add.i32 v0, v5
  ret v6
fn @cz
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.ne v1, v2
  v4 = zext.i32 v3
  v5 = add.i32 v0, v4
  ret v5
fn @p5
  sig (i32) -> i32
b0(v0: i32):
  v1 = mul.i32 v0, v0
  v2 = mul.i32 v1, v1
  v3 = mul.i32 v0, v2
  ret v3
fn @rv
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.v4i32 v0 align 2
  v2 = vop.swizzle.v4i32 (v1) lanes [3, 2, 1, 0]
  store v2, v0 align 2
  ret
fn @tb
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i64 0
  v2 = iconst.i32 4
  v3 = icmp.ule v0, v2
  v4 = zext.i64 v0
  v5 = iconst.i64 3
  v6 = shl.i64 v4, v5
  v7 = iconst.i64 63
  v8 = and.i64 v6, v7
  v9 = iconst.i64 23136248074
  v10 = lshr.i64 v9, v8
  v11 = iconst.i64 255
  v12 = and.i64 v10, v11
  v13 = select.i64 v3, v12, v1
  v14 = trunc.i32 v13
  ret v14
fn @dq
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = udiv.i32 v0, v1
  v3 = mul.i32 v2, v1
  v4 = sub.i32 v0, v3
  v5 = add.i32 v2, v4
  ret v5
sym @bs fn global
sym @chk fn global
sym @mh fn global
sym @two fn global
sym @sx fn global
sym @vx fn global
fn @vx
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4f32 v1 align 2
  jmp b1
b1:
  v4 = load.v4f32 v2 align 2
  v5 = fmul.v4f32 v4, v3
  v6 = load.v4f32 v0 align 2
  v7 = fadd.v4f32 v5, v6
  store v7, v0 align 2
  ret
fn @sx
  sig (ptr, ptr, f32) -> void
b0(v0: ptr, v1: ptr, v2: f32):
  v3 = ptradd v1+8
  v4 = load.f32 v3 align 2
  v5 = fmul.f32 v2, v4
  v6 = load.f32 v0 align 2
  v7 = fadd.f32 v5, v6
  store v7, v0 align 2
  ret
fn @two
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.v4i32 v0 align 2
  v2 = vop.reduce_add.i32 (v1)
  v3 = vop.reduce_xor.i32 (v1)
  v4 = add.i32 v2, v3
  ret v4
fn @mh
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = mulhu.i64 v0, v1
  ret v2
fn @chk
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3, v4 = addo.u.i32 v0, v1
  v5 = select.i32 v4, v2, v3
  ret v5
fn @bs
  sig (i32) -> i32
b0(v0: i32):
  v1 = bswap.i32 v0
  ret v1
fn @np
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = sub.i32 v0, v1
  v3 = clz.i32 v2
  v4 = iconst.i32 -1
  v5 = lshr.i32 v4, v3
  v6 = add.i32 v5, v1
  ret v6
fn @dm
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = udiv.i32 v0, v1
  v3 = mul.i32 v2, v1
  v4 = sub.i32 v0, v3
  v5 = add.i32 v4, v2
  ret v5
)";
    let drv = M"(#include <stdint.h>
uint32_t np(uint32_t);
uint32_t dm(uint32_t, uint32_t);
uint32_t dq(uint32_t, uint32_t);
uint32_t tb(uint32_t);
void rv(uint32_t *);
uint32_t p5(uint32_t);
uint32_t ce(uint32_t, uint32_t, uint32_t);
uint32_t cz(uint32_t, uint32_t);
uint32_t cl(uint32_t, const uint32_t *, uint32_t);
uint32_t bs(uint32_t);
uint32_t chk(uint32_t, uint32_t);
uint64_t mh(uint64_t, uint64_t);
uint32_t two(const uint32_t *);
void sx(float *, const float *, float);
void vx(float *, const float *, const float *);
int main(void) {
  for (uint32_t x = 0; x < 40; x += 3)
    if (p5(x * 0x9E3779B9u) != (x * 0x9E3779B9u) * (x * 0x9E3779B9u) * (x * 0x9E3779B9u) * (x * 0x9E3779B9u) * (x * 0x9E3779B9u)) return 11;
  static const uint32_t cv = 41;
  if (ce(5, 7, 7) != 6 || ce(5, 7, 8) != 5 || cz(5, 9) != 6 || cz(5, 0) != 5) return 12;
  if (cl(5, &cv, 41) != 6 || cl(5, &cv, 40) != 5) return 13;
  uint32_t r4[4] = {1, 2, 3, 4};
  rv(r4);
  if (r4[0] != 4 || r4[1] != 3 || r4[2] != 2 || r4[3] != 1) return 10;
  static const uint32_t tv[6] = {10, 33, 7, 99, 5, 0};
  for (uint32_t i = 0; i < 9; i++)
    if (tb(i) != tv[i < 5 ? i : 5]) return 9;
  float vp[4] = {1.0f, 2.0f, -3.0f, 0.5f};
  static const float vxs[4] = {2.0f, 4.0f, 8.0f, 16.0f};
  static const float vys[4] = {0.5f, -1.0f, 0.25f, 2.0f};
  vx(vp, vxs, vys);
  if (vp[0] != 2.0f || vp[1] != -2.0f || vp[2] != -1.0f || vp[3] != 32.5f) return 8;
  float p = 1.5f;
  static const float xs[3] = {2.0f, -4.0f, 8.0f};
  sx(&p, xs, 0.25f);
  if (p != 3.5f) return 7;
  static const uint32_t q[4] = {5, 0xFFFFFFF0u, 77, 1u << 31};
  if (two(q) != (q[0] + q[1] + q[2] + q[3]) + (q[0] ^ q[1] ^ q[2] ^ q[3])) return 6;
  static const uint64_t m[4] = {0, 3, 0xFFFFFFFFull, 0xFEDCBA9876543210ull};
  for (int i = 0; i < 4; i++)
    for (int k = 0; k < 4; k++)
      if (mh(m[i], m[k] + 5) != (uint64_t)(((unsigned __int128)m[i] * (m[k] + 5)) >> 64)) return 5;
  static const uint32_t c[5] = {0, 1, 0x7FFFFFFFu, 0x80000000u, 0xFFFFFFFFu};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      uint32_t s = c[i] + c[k];
      if (chk(c[i], c[k]) != (s < c[i] ? 0 : s)) return 4;
    }
  if (bs(0x12345678u) != 0x78563412u || bs(0xFF00u) != 0xFF0000u) return 3;
  for (uint32_t x = 2; x < 70000; x += 997)
    if (np(x) != (0xFFFFFFFFu >> __builtin_clz(x - 1)) + 1) return 1;
  for (uint32_t a = 0; a < 1000; a += 37)
    for (uint32_t b = 1; b < 50; b += 7)
      if (dm(a, b) != a / b + a % b || dq(a, b) != a / b + a % b) return 2;
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let np: [u8; 9] = [0x41, 0x7F, 0x20, 0x00, 0x41, 0x01, 0x6B, 0x67, 0x76];
    assert(holds(&obj, np[0..9]), "np");
    // i32.rotr, local.get 0, i32.const 24, i32.rotr.
    let bs: [u8; 6] = [0x78, 0x20, 0x00, 0x41, 0x18, 0x78];
    assert(holds(&obj, bs[0..6]), "bs");
    let ck: [u8; 4] = [0x20, 0x00, 0x49, 0x1B];
    let ck0: [u8; 8] = [0x41, 0x00, 0x20, 0x00, 0x20, 0x01, 0x6A, 0x22];
    assert(holds(&obj, ck[0..4]) && holds(&obj, ck0[0..8]), "chk");
    let mh: [u8; 5] = [0x20, 0x00, 0x42, 0x20, 0x88];
    let tee: [u8; 3] = [0x20, 0x00, 0x22];
    assert(holds(&obj, mh[0..5]) && !holds(&obj, tee[0..3]), "mh");
    let st: [u8; 2] = [0x92, 0x38];
    assert(holds(&obj, st[0..2]), "sx");
    let vst: [u8; 5] = [0xFD, 0xE4, 0x01, 0xFD, 0x0B];
    assert(holds(&obj, vst[0..5]), "vx");
    let dq: [u8; 3] = [0x6C, 0x6B, 0x6A];
    assert(holds(&obj, dq[0..3]), "dq");
    let tb: [u8; 7] = [0x20, 0x00, 0xAD, 0x42, 0x03, 0x86, 0x88];
    assert(holds(&obj, tb[0..7]), "tb");
    for k in 0..8u8 {
        let tg: [u8; 6] = [0x22, k, 0x20, k, 0xFD, 0x0D];
        assert(!holds(&obj, tg[0..6]), "rv");
    }
    let p5: [u8; 9] = [0x6C, 0x22, 0x01, 0x20, 0x01, 0x6C, 0x20, 0x00, 0x6C];
    assert(holds(&obj, p5[0..9]), "p5");
    let ce: [u8; 8] = [0x20, 0x00, 0x20, 0x01, 0x20, 0x02, 0x46, 0x6A];
    assert(holds(&obj, ce[0..8]), "ce");
    let cl: [u8; 11] = [0x20, 0x00, 0x20, 0x01, 0x28, 0x02, 0x00, 0x20, 0x02, 0x46, 0x6A];
    assert(holds(&obj, cl[0..11]), "cl");
    for k in 0..8u8 {
        let cp: [u8; 3] = [0x20, k, 0x22];
        assert(!holds(&obj, cp[0..3]), "two");
    }
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// An arm64 return of a narrow value a register holds extends from that register into w0: `@sat`'s select
// extends from its register, with no `mov x0, x` then `uxtb w0, w0`. It gives the C results.
@test
fn arm64_narrow_returns_extend_from_their_register() {
    let lir = M"(lir ptr 8
sym @sat fn global
fn @sat
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = iconst.i32 255
  v3 = iconst.i8 -1
  v4 = zext.i32 v0
  v5 = zext.i32 v1
  v6 = add.i32 v4, v5
  v7 = trunc.i8 v6
  v8 = icmp.ugt v6, v2
  v9 = select.i8 v8, v3, v7
  ret v9
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // MOV x0, xm (ORR x0, xzr, xm) then UXTB w0, w0.
    let mut mv: u32 = 0;
    let mut x: usize = 0;
    while x + 8 <= obj.len() {
        let w = obj[x] as u32 | obj[x + 1] as u32 << 8 | obj[x + 2] as u32 << 16 | obj[x + 3] as u32 << 24;
        let n = obj[x + 4] as u32 | obj[x + 5] as u32 << 8 | obj[x + 6] as u32 << 16 | obj[x + 7] as u32 << 24;
        if (w & 0xFFE0FFFF) == 0xAA0003E0 && n == 0x53001C00 {
            mv += 1;
        }
        x += 4;
    }
    assert_eq(mv, 0);
    let drv = M"(#include <stdint.h>
uint8_t sat(uint8_t, uint8_t);
int main(void) {
  static const int v[5] = {0, 1, 127, 128, 255};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      int s = v[i] + v[k];
      if (sat((uint8_t)v[i], (uint8_t)v[k]) != (s > 255 ? 255 : s)) return 1;
    }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// An arm64 select between `x - y` and `y - x` is one subtraction and `csneg`: `@absd`'s `a > b ? a - b :
// b - a` is `subs` (the comparison's flags) and `cneg`, no second subtraction. It gives the C result.
@test
fn arm64_selects_of_opposite_differences_negate_one() {
    let lir = M"(lir ptr 8
sym @absd fn global
fn @absd
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = sub.i32 v0, v1
  v3 = sub.i32 v1, v0
  v4 = icmp.ugt v0, v1
  v5 = select.i32 v4, v2, v3
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // SUB or SUBS (32-bit, shifted register), and CSNEG (32-bit).
    let mut subs: u32 = 0;
    let mut csneg: u32 = 0;
    let mut x: usize = 0;
    while x + 4 <= obj.len() {
        let w = obj[x] as u32 | obj[x + 1] as u32 << 8 | obj[x + 2] as u32 << 16 | obj[x + 3] as u32 << 24;
        if (w & 0xDF200000) == 0x4B000000 {
            subs += 1;
        }
        if (w & 0xFFE00C00) == 0x5A800400 {
            csneg += 1;
        }
        x += 4;
    }
    assert(subs == 1 && csneg == 1, "absd");
    let drv = M"(#include <stdint.h>
uint32_t absd(uint32_t, uint32_t);
int main(void) {
  static const uint32_t v[5] = {0, 1, 7, 0x80000000u, 0xFFFFFFFFu};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++)
      if (absd(v[i], v[k]) != (v[i] > v[k] ? v[i] - v[k] : v[k] - v[i])) return 1;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Late edges alike (one target, the same arguments) share one stub of moves: `@find`'s two edges into
// the scalar search from 0 (`b1(v3)`, from the entry and the first vector block) take one stub that
// zeroes the counter: one stub of `xor r32, r32` then a jump on x86-64 (the vector loop, which follows its
// entry, starts in line), one of `mov x, #0` then `b` on arm64. It finds the C index.
@test
fn alike_late_edges_share_one_stub() {
    let lir = M"(lir ptr 8
sym @find fn global
fn @find
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, i8) -> i64
b0(v0: ptr, v1: i8):
  v2 = load.ptr v0 align 3
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = load.i64 v0+8 align 3
  v6 = iconst.i64 -32
  v7 = and.i64 v5, v6
  v8 = icmp.ne v7, v3
  br v8, b4, b1(v3)
b1(v9: i64): novec
  v10 = icmp.ult v9, v5
  br v10, b3(v9), b2
b2:
  ret v5
b3(v11: i64):
  v12 = ptradd v2, v11 * 1 inbounds nonnull
  v13 = load.i8 v12 align 0
  v14 = icmp.eq v13, v1
  v15 = add.i64 v11, v4
  br v14, b6, b7
b4:
  v16 = splat.v16i8 v1
  v17 = iconst.i8 0
  v18 = iconst.i64 32
  v19 = load.v16i8 v2 align 0
  v20 = vcmp.eq.v16i8 v19, v16
  v21 = load.v16i8 v2+16 align 0
  v22 = vcmp.eq.v16i8 v21, v16
  v23 = or.v16i8 v20, v22
  v24 = vop.reduce_or.i8 (v23)
  v25 = icmp.eq v24, v17
  br v25, b5(v3), b1(v3)
b5(v26: i64):
  v27 = add.i64 v26, v18
  v28 = icmp.ult v27, v7
  br v28, b8, b9
b6:
  ret v11
b7: novec
  v29 = icmp.ult v15, v5
  br v29, b3(v15), b2
b8: novec
  v30 = ptradd v2, v26 * 1
  v31 = load.v16i8 v30+32 align 0
  v32 = vcmp.eq.v16i8 v31, v16
  v33 = load.v16i8 v30+48 align 0
  v34 = vcmp.eq.v16i8 v33, v16
  v35 = or.v16i8 v32, v34
  v36 = vop.reduce_or.i8 (v35)
  v37 = icmp.eq v36, v17
  br v37, b5(v27), b1(v27)
b9:
  jmp b1(v7)
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), OMIT_FP, &mut obj),
        "the System V object",
    );
    // xor r32, r32 (REX.RB for r8 to r15) then jmp.
    let mut zx: u32 = 0;
    let mut x: usize = 0;
    while x + 4 <= obj.len() {
        let r = obj[x] == 0x45;
        let o = if r {
            x + 1
        } else {
            x
        };
        let m = obj[o + 1];
        if (obj[o] == 0x31 || obj[o] == 0x33) && m >= 0xC0 && (m >> 3 & 7) == (m & 7) && (obj[o + 2] == 0xEB || obj[o + 2] == 0xE9) {
            zx += 1;
        }
        x += 1;
    }
    assert_eq(zx, 1);
    let mut ao = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut ao),
        "the arm64 object",
    );
    // MOVZ x, #0 (D2800000 under the register field) then B.
    let mut za: u32 = 0;
    let mut y: usize = 0;
    while y + 8 <= ao.len() {
        let w = ao[y] as u32 | ao[y + 1] as u32 << 8 | ao[y + 2] as u32 << 16 | ao[y + 3] as u32 << 24;
        let n = ao[y + 4] as u32 | ao[y + 5] as u32 << 8 | ao[y + 6] as u32 << 16 | ao[y + 7] as u32 << 24;
        if (w & 0xFFFFFFE0) == 0xD2800000 && (n & 0xFC000000) == 0x14000000 {
            za += 1;
        }
        y += 4;
    }
    assert_eq(za, 1);
    let drv = M"(#include <stdint.h>
#include <string.h>
typedef struct { const uint8_t *p; int64_t n; } S;
int64_t find(S, uint8_t);
int main(void) {
  static uint8_t a[100];
  for (int i = 0; i < 100; i++) a[i] = (uint8_t)(i * 7 + 3);
  for (int64_t n = 0; n <= 100; n += 11)
    for (int c = 0; c < 256; c += 5) {
      int64_t w = n;
      for (int64_t k = 0; k < n; k++) if (a[k] == c) { w = k; break; }
      S s = {a, n};
      if (find(s, (uint8_t)c) != w) return 1;
    }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A count read only where its operand is not 0 (`.nz`) takes no fix-up for 0 on x86-64: `@top`'s top bit
// index after `x == 0` is `bsr eax, edi` and the return, `@low`'s `ctz` on a select's arm for `x != 0` a
// `bsf` with no `tzcnt` preset. They give the C results.
@test
fn x86_counts_of_nonzero_operands_take_no_fix_up() {
    let lir = M"(lir ptr 8
sym @top fn global
sym @low fn global
fn @top
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 31
  v3 = icmp.eq v0, v1
  br v3, b2, b1
b1:
  v4 = clz.nz.i32 v0
  v5 = xor.i32 v4, v2
  ret v5
b2:
  ret v1
fn @low
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 99
  v3 = icmp.eq v0, v1
  v4 = ctz.nz.i32 v0
  v5 = select.i32 v3, v2, v4
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the System V object");
    // bsr eax, edi; ret. bsf eax, edi with no F3 (tzcnt) before.
    let bsr: [u8; 4] = [0x0F, 0xBD, 0xC7, 0xC3];
    let bsf: [u8; 3] = [0x0F, 0xBC, 0xC7];
    let tz: [u8; 4] = [0xF3, 0x0F, 0xBC, 0xC7];
    assert(holds(&obj, bsr[0..4]) && holds(&obj, bsf[0..3]) && !holds(&obj, tz[0..4]), "top, low");
    let drv = M"(#include <stdint.h>
int32_t top(int32_t);
int32_t low(int32_t);
int main(void) {
  static const uint32_t v[6] = {0, 1, 2, 0x80000000u, 0x00F00000u, 0xFFFFFFFFu};
  for (int i = 0; i < 6; i++) {
    uint32_t x = v[i];
    if (top((int32_t)x) != (x == 0 ? 0 : 31 - __builtin_clz(x))) return 1;
    if (low((int32_t)x) != (x == 0 ? 99 : __builtin_ctz(x))) return 2;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A store of an operation on a load of its own address is one instruction on the memory (x86-64):
// `@inc` is `add dword ptr [rdi + 4], 5`, `@dec` `sub dword ptr [rdi + 8], esi`, `@orb` `or byte ptr [rdi],
// sil`; `@between` (a store between) and `@twice` (the load read again) load first. They give the C
// results.
@test
fn x86_stores_of_operations_on_their_loads_modify_memory() {
    let lir = M"(lir ptr 8
sym @inc fn global
sym @dec fn global
sym @orb fn global
sym @between fn global
sym @twice fn global
fn @inc
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.i32 v0+4 align 2
  v2 = iconst.i32 5
  v3 = add.i32 v1, v2
  store v3, v0+4 align 2
  ret
fn @dec
  sig (ptr, i32) -> void
b0(v0: ptr, v1: i32):
  v2 = load.i32 v0+8 align 2
  v3 = sub.i32 v2, v1
  store v3, v0+8 align 2
  ret
fn @orb
  sig (ptr, i8) -> void
b0(v0: ptr, v1: i8):
  v2 = load.i8 v0 align 0
  v3 = or.i8 v1, v2
  store v3, v0 align 0
  ret
fn @between
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v0 align 2
  v3 = iconst.i32 1
  v4 = add.i32 v2, v3
  v5 = iconst.i32 7
  store v5, v1 align 2
  store v4, v0 align 2
  ret
fn @twice
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = iconst.i32 3
  v3 = add.i32 v1, v2
  store v3, v0 align 2
  ret v1
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the System V object");
    // add dword ptr [rdi + 4], 5; sub dword ptr [rdi + 8], esi; or byte ptr [rdi], sil.
    let inc: [u8; 4] = [0x83, 0x47, 0x04, 0x05];
    let dec: [u8; 3] = [0x29, 0x77, 0x08];
    let orb: [u8; 3] = [0x40, 0x08, 0x37];
    assert(holds(&obj, inc[0..4]) && holds(&obj, dec[0..3]) && holds(&obj, orb[0..3]), "inc, dec, orb");
    // No add dword ptr [rdi], 1 or 3.
    let bw: [u8; 3] = [0x83, 0x07, 0x01];
    let tw: [u8; 3] = [0x83, 0x07, 0x03];
    assert(!holds(&obj, bw[0..3]) && !holds(&obj, tw[0..3]), "between, twice");
    let drv = M"(#include <stdint.h>
void inc(int32_t *);
void dec(int32_t *, int32_t);
void orb(uint8_t *, uint8_t);
void between(int32_t *, int32_t *);
int32_t twice(int32_t *);
int main(void) {
  int32_t a[3] = {1, 2, 3};
  inc(a);
  dec(a, 10);
  if (a[1] != 7 || a[2] != -7) return 1;
  uint8_t b = 0x21;
  orb(&b, 0x14);
  if (b != 0x35) return 2;
  int32_t c = 4;
  between(&c, &c);
  if (c != 5) return 3;
  int32_t d = 9;
  if (twice(&d) != 9 || d != 12) return 4;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A mask of the low bits of a right shift is a field (x86-64): `@byte1`'s bits 8 to 15 of rcx are
// `movzx eax, ch` (Microsoft x64); `@f12` shifts and masks, `@f40` (no 32-bit mask) shifts up and down,
// `@zero1` tests its field. They give the C results.
@test
fn x86_fields_of_right_shifts_extract() {
    let lir = M"(lir ptr 8
sym @byte1 fn global
sym @f12 fn global
sym @f40 fn global
sym @zero1 fn global
fn @byte1
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 8
  v2 = iconst.i32 255
  v3 = lshr.i32 v0, v1
  v4 = and.i32 v3, v2
  ret v4
fn @f12
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 20
  v2 = iconst.i32 4095
  v3 = lshr.i32 v0, v1
  v4 = and.i32 v3, v2
  ret v4
fn @f40
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 4
  v2 = iconst.i64 1099511627775
  v3 = lshr.i64 v0, v1
  v4 = and.i64 v3, v2
  ret v4
fn @zero1
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 8
  v2 = iconst.i32 255
  v3 = iconst.i32 0
  v4 = lshr.i32 v0, v1
  v5 = and.i32 v4, v2
  v6 = icmp.eq v5, v3
  v7 = iconst.i32 7
  v8 = select.i32 v6, v7, v0
  ret v8
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("windows", false), x64, OMIT_FP, &mut obj), "the Microsoft x64 object");
    // movzx eax, ch; ret.
    let mz: [u8; 4] = [0x0F, 0xB6, 0xC5, 0xC3];
    assert(holds(&obj, mz[0..4]), "byte1");
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the System V object");
    let drv = M"(#include <stdint.h>
uint32_t byte1(uint32_t);
uint32_t f12(uint32_t);
uint64_t f40(uint64_t);
uint32_t zero1(uint32_t);
int main(void) {
  static const uint64_t v[5] = {0, 0x12345678u, 0xFFFFFFFFu, 0x80000100u, 0xFEDCBA9876543210u};
  for (int i = 0; i < 5; i++) {
    uint32_t x = (uint32_t)v[i];
    if (byte1(x) != (x >> 8 & 0xff)) return 1;
    if (f12(x) != (x >> 20 & 0xfff)) return 2;
    if (f40(v[i]) != (v[i] >> 4 & 0xFFFFFFFFFFu)) return 3;
    if (zero1(x) != ((x >> 8 & 0xff) == 0 ? 7 : x)) return 4;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A select whose true side is a constant takes it in the result's register, the false side moved in with the
// condition inverted (x86-64): `@sat`'s saturating sum is add, mov eax, -1, cmovae eax, edi, ret (System V),
// no copy after the `cmov`. It gives the C result.
@test
fn x86_constant_true_sides_go_into_the_result() {
    let lir = M"(lir ptr 8
sym @sat fn global
fn @sat
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 -1
  v3, v4 = addo.u.i32 v0, v1
  v5 = select.i32 v4, v2, v3
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the System V object");
    // mov eax, 0xFFFFFFFF; cmovae rax, rdi; ret.
    let sel: [u8; 10] = [0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0x48, 0x0F, 0x43, 0xC7, 0xC3];
    assert(holds(&obj, sel[0..10]), "sat");
    let drv = M"(#include <stdint.h>
uint32_t sat(uint32_t, uint32_t);
int main(void) {
  static const uint32_t v[5] = {0, 1, 0x7FFFFFFF, 0xFFFFFFFE, 0xFFFFFFFF};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      uint32_t s = v[i] + v[k];
      if (sat(v[i], v[k]) != (s < v[i] ? 0xFFFFFFFF : s)) return 1;
    }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_sse41(lir, drv), 0);
    }
}

// A Microsoft x64 body that calls nothing and keeps no slot or spill needs no home area for callees: `@sum`
// (a vector loop and its scalar rest, the optimizer's output for a slice's sum) keeps every value in a
// caller-saved register (the slice's parts in the ones they arrive in: no `push rbx`), with no
// `sub rsp, 32`. It gives the C result.
@test
fn microsoft_x64_leaves_take_no_home_area() {
    let lir = M"(lir ptr 8
sym @sum fn global
fn @sum
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> i32
b0(v0: ptr):
  v1 = load.ptr v0 align 3
  v2 = iconst.i32 0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = load.i64 v0+8 align 3
  v6 = iconst.i64 -8
  v7 = and.i64 v5, v6
  v8 = icmp.ne v7, v3
  br v8, b3, b1(v3, v2)
b1(v9: i64, v10: i32): novec
  v11 = icmp.ult v9, v5
  br v11, b2(v9, v10), b7
b2(v12: i64, v13: i32):
  v14 = ptradd v1, v12 * 4 inbounds nonnull
  v15 = load.i32 v14 align 2
  v16 = add.i32 v13, v15
  v17 = add.i64 v12, v4
  v18 = icmp.ult v17, v5
  br v18, b2(v17, v16), b6(v16)
b3:
  v19 = wconst.v4i32 0x0, 0x0
  v20 = iconst.i64 8
  jmp b4(v3, v19, v19)
b4(v21: i64, v22: v4i32, v23: v4i32): novec
  v24 = ptradd v1, v21 * 4
  v25 = load.v4i32 v24 align 2
  v26 = add.v4i32 v22, v25
  v27 = load.v4i32 v24+16 align 2
  v28 = add.v4i32 v23, v27
  v29 = add.i64 v21, v20
  v30 = icmp.ult v29, v7
  br v30, b4(v29, v26, v28), b5
b5:
  v31 = add.v4i32 v26, v28
  v32 = vop.reduce_add.i32 (v31)
  jmp b1(v7, v32)
b6(v33: i32):
  ret v33
b7:
  ret v10
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("windows", false), x64, OMIT_FP, &mut obj), "the Microsoft x64 object");
    let sub: [u8; 4] = [0x48, 0x83, 0xEC, 0x20];
    let push: [u8; 1] = [0x53];
    assert(!holds(&obj, sub[0..4]) && !holds(&obj, push[0..1]), "sum");
    let drv = M"(#include <stdint.h>
struct s { const int32_t *p; int64_t n; };
int32_t sum(struct s);
int main(void) {
  int32_t a[37];
  for (int k = 0; k < 37; k++) a[k] = k * 3 - 20;
  for (int n = 0; n <= 37; n++) {
    struct s v = {a, n};
    int32_t r = 0;
    for (int k = 0; k < n; k++) r += a[k];
    if (sum(v) != r) return 1;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// 16-byte vectors passed and returned in vector registers stay there (arm64, System V; Microsoft x64
// passes them by reference into registers and returns them through memory): a sum straight into the
// result's register, a vector passed to a call from its register, a parameter a loop reads from its home
// and one that crosses a call. The driver holds each vector in a struct, as Super-C's C does
// (`mangle::vec_def`): the same registers on arm64 and System V, Microsoft x64's aggregate rules.
@test
fn vectors_pass_and_return_in_registers() {
    let lir = M"(lir ptr 8
sym @vadd fn global noinline
sym @vchain fn global
sym @vscale fn global
fn @vadd
  sig (v4f32, v4f32) -> v4f32
b0(v0: v4f32, v1: v4f32):
  v2 = fadd.v4f32 v0, v1
  ret v2
fn @vchain
  sig (v4f32, v4f32, v4f32) -> v4f32
b0(v0: v4f32, v1: v4f32, v2: v4f32):
  v3 = fmul.v4f32 v0, v1
  v4 = call.v4f32 @vadd(v3, v2) : (v4f32, v4f32) -> v4f32
  v5 = fmul.v4f32 v4, v0
  ret v5
fn @vscale
  sig (v4f32, ptr, i64) -> v4f32
b0(v0: v4f32, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = wconst.v4f32 0x0, 0x0
  jmp b1(v3, v5)
b1(v6: i64, v7: v4f32):
  v8 = icmp.ult v6, v2
  br v8, b2, b3
b2:
  v9 = ptradd v1, v6 * 16
  v10 = load.v4f32 v9 align 2
  v11 = fmul.v4f32 v10, v0
  v12 = fadd.v4f32 v7, v11
  v13 = add.i64 v6, v4
  jmp b1(v13, v12)
b3:
  v14 = call.v4f32 @vadd(v7, v0) : (v4f32, v4f32) -> v4f32
  ret v14
)";
    let drv = M"(#include <stdint.h>
typedef float f4 __attribute__((vector_size(16)));
typedef struct { f4 v; } V4;
V4 vadd(V4, V4);
V4 vchain(V4, V4, V4);
V4 vscale(V4, const f4 *, int64_t);
int main(void) {
  f4 a = {1, 2, 3, 4}, b = {5, -6, 7, 0.5f}, c = {0.25f, 8, -1, 3};
  V4 va = {a}, vb = {b}, vc = {c};
  f4 s = vadd(va, vb).v, h = vchain(va, vb, vc).v;
  f4 xs[3] = {{1, 1, 1, 1}, {2, 0, -2, 4}, {0.5f, 3, 1, -1}};
  f4 k = vscale(vb, xs, 3).v;
  for (int i = 0; i < 4; i++) {
    if (s[i] != a[i] + b[i]) return 1 + i;
    if (h[i] != (a[i] * b[i] + c[i]) * a[i]) return 5 + i;
    if (k[i] != ((xs[0][i] * b[i] + xs[1][i] * b[i]) + xs[2][i] * b[i]) + b[i]) return 9 + i;
  }
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the System V object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Microsoft x64 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
}

// The halves of a 16-byte vector in registers (arm64: the low one its register's D view, copied when the
// vector lives on; the high one by `ext`), and lane 0 of a float vector as its register's scalar view: a
// float tree sum of four lanes, as `reduce_add_tree` gives it.
@test
fn vector_halves_and_low_lanes_run() {
    let lir = M"(lir ptr 8
sym @halves fn global
fn @halves
  sig (ptr, ptr) -> f32
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 2
  v3 = vop.low_half.v2f32 (v2)
  v4 = vop.high_half.v2f32 (v2)
  v5 = fadd.v2f32 v3, v4
  store v5, v1 align 2
  v6 = load.v4i32 v0+16 align 2
  v7 = vop.high_half.v2i32 (v6)
  store v7, v1+8 align 2
  v8 = vop.low_half.v2i32 (v6)
  store v8, v1+16 align 2
  v9 = vextract.0.f32 v5
  v10 = vextract.1.f32 v5
  v11 = fadd.f32 v9, v10
  ret v11
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
float halves(const void *, void *);
int main(void) {
  float f[4] = {1.5f, -20, 300.25f, 4000};
  int32_t w[4] = {7, -8, 9, -10};
  unsigned char in[32], o[24];
  memcpy(in, f, 16);
  memcpy(in + 16, w, 16);
  float r = halves(in, o);
  float s[2]; int32_t h[2], l[2];
  memcpy(s, o, 8); memcpy(h, o + 8, 8); memcpy(l, o + 16, 8);
  if (s[0] != f[0] + f[2] || s[1] != f[1] + f[3]) return 1;
  if (h[0] != w[2] || h[1] != w[3] || l[0] != w[0] || l[1] != w[1]) return 2;
  if (r != (f[0] + f[2]) + (f[1] + f[3])) return 3;
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// The address a reference takes is never null (`PTR_NONNULL`): a switch on `Vector::last`, a `None` test of
// an `Option` of a reference, tests the length, and the `Some` side reads the element through no select.
@test
fn a_switch_on_an_optional_reference_tests_the_length() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "@noinline\nfn last(v: &Vector<u32>) u32 {\n    return switch v.last() { Some(x) => *x, None => 0 };\n}\n\nfn main() i32 {\n    let v = Vector::<u32>::new();\n    return last(&v) as i32;\n}\n",
    );
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "last", "build -O2 main.spc -o app");
    let ok = r.ok() && r.out_has("fn @") && !r.out_has("select");
    if !ok {
        r.show();
    }
    assert(ok, "no select");
}

// x86-64 swaps the bytes of 2-, 4- and 8-byte lanes in an xmm register, in SSE2 (`swap_lane_bytes`): the
// words of a lane reversed by PSHUFLW and PSHUFHW (F2/F3 0F 70), then each word's bytes by PSLLW and PSRLW
// by 8 (66 0F 71) and POR; no lane by lane through memory (no `bswap`, 0F C8+r).
@test
fn x86_swaps_lane_bytes_in_registers() {
    let lir = M"(lir ptr 8
sym @sw fn global
fn @sw
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v0 align 0
  v3 = vop.swap_bytes.v4i32 (v2)
  store v3, v1 align 0
  v4 = load.v8i16 v0 align 0
  v5 = vop.swap_bytes.v8i16 (v4)
  store v5, v1+16 align 0
  v6 = load.v2i64 v0 align 0
  v7 = vop.swap_bytes.v2i64 (v6)
  store v7, v1+32 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    let mut shuf: u32 = 0;
    let mut shift: u32 = 0;
    let mut scalar = false;
    for k in 2..obj.len() - 1 {
        // The prefix, then a REX for the high registers.
        let p = if (obj[k - 1] & 0xF0) == 0x40 {
            obj[k - 2]
        } else {
            obj[k - 1]
        };
        shuf += (obj[k] == 0x0F && obj[k + 1] == 0x70 && (p == 0xF2 || p == 0xF3)) as u32;
        shift += (obj[k] == 0x0F && obj[k + 1] == 0x71) as u32;
        scalar = scalar || obj[k] == 0x0F && obj[k + 1] >= 0xC8 && obj[k + 1] <= 0xCF && (obj[k - 1] & 0xF0) == 0x40;
    }
    assert(
        shuf == 4 && shift == 6 && !scalar,
        format("PSHUFLW, PSHUFHW, word shifts: {} {} {}", shuf, shift, scalar).as_str(),
    );
}

// A sign or zero extension of a narrow load that its reader computes in place is one extending load on
// wasm32 (`i32.load8_s`, `i32.load16_s`, `i64.load8_s` to `i64.load32_u`), for each width and both
// signednesses, with values whose top bit is set and clear.
@test
fn wasm_extends_narrow_loads_in_the_load() {
    let lir = M"(lir ptr 8
sym @l8s fn global
sym @l16s fn global
sym @l32s fn global
sym @l8z fn global
sym @l16z fn global
sym @l32z fn global
sym @l8s16 fn global
sym @l16s32 fn global
fn @l8s
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = sext.i32 v1
  ret v2
fn @l16s
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i16 v0 align 0
  v2 = sext.i64 v1
  ret v2
fn @l32s
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i32 v0 align 0
  v2 = sext.i64 v1
  ret v2
fn @l8z
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = zext.i64 v1
  ret v2
fn @l16z
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i16 v0 align 0
  v2 = zext.i64 v1
  ret v2
fn @l32z
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i32 v0 align 0
  v2 = zext.i64 v1
  ret v2
fn @l8s16
  sig (ptr) -> i16
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = sext.i16 v1
  ret v2
fn @l16s32
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i16 v0 align 0
  v2 = sext.i32 v1
  ret v2
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
uint32_t l8s(const void *);
uint64_t l16s(const void *);
uint64_t l32s(const void *);
uint64_t l8z(const void *);
uint64_t l16z(const void *);
uint64_t l32z(const void *);
uint16_t l8s16(const void *);
uint32_t l16s32(const void *);
int main(void) {
  static const unsigned char v[][4] = {{0x80, 0x81, 0x82, 0x83}, {0x7F, 0xFF, 0xFF, 0x7F}, {0xFF, 0x00, 0x00, 0x80}, {0x01, 0x80, 0x00, 0x00}};
  for (int i = 0; i < 4; i++) {
    const unsigned char *b = v[i];
    { int8_t x; memcpy(&x, b, sizeof x); if (l8s(b) != (uint32_t)(int32_t)x) return 1; }
    { int16_t x; memcpy(&x, b, sizeof x); if (l16s(b) != (uint64_t)(int64_t)x) return 2; }
    { int32_t x; memcpy(&x, b, sizeof x); if (l32s(b) != (uint64_t)(int64_t)x) return 3; }
    { uint8_t x; memcpy(&x, b, sizeof x); if (l8z(b) != (uint64_t)(int64_t)x) return 4; }
    { uint16_t x; memcpy(&x, b, sizeof x); if (l16z(b) != (uint64_t)(int64_t)x) return 5; }
    { uint32_t x; memcpy(&x, b, sizeof x); if (l32z(b) != (uint64_t)(int64_t)x) return 6; }
    { int8_t x; memcpy(&x, b, sizeof x); if (l8s16(b) != (uint16_t)(int16_t)x) return 7; }
    { int16_t x; memcpy(&x, b, sizeof x); if (l16s32(b) != (uint32_t)(int32_t)x) return 8; }
  }
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let wt = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&wt, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // Each body: `local.get 0` and the extending load, and no `i32.extend8_s` (0xC0) or `i32.extend16_s`
    // (0xC1) after a load.
    let ops: [u8; 7] = [0x2C, 0x2E, 0x32, 0x34, 0x31, 0x33, 0x35];
    for op in ops {
        let mut seen = false;
        for k in 0..obj.len() - 2 {
            seen = seen || obj[k] == 0x20 && obj[k + 1] == 0 && obj[k + 2] == op;
        }
        assert(seen, format("extending load {}", op).as_str());
    }
    if !cli::has_cc() {
        return;
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// The set bits of 1-, 2- and 4-byte lanes and the swapped bytes of 2-, 4- and 8-byte lanes in wasm32's
// registers (`vector_bits`): `i8x16.popcnt` and pairwise sums, `i8x16.shuffle`; each lane as the scalar's.
@test
fn wasm_counts_bits_and_swaps_bytes_in_registers() {
    let lir = M"(lir ptr 8
sym @bits fn global
fn @bits
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = vop.count_ones.v16i8 (v2)
  store v3, v1 align 0
  v4 = load.v8i16 v0 align 0
  v5 = vop.count_ones.v8i16 (v4)
  store v5, v1+16 align 0
  v6 = load.v4i32 v0 align 0
  v7 = vop.count_ones.v4i32 (v6)
  store v7, v1+32 align 0
  v8 = vop.swap_bytes.v4i32 (v6)
  store v8, v1+48 align 0
  v9 = vop.swap_bytes.v8i16 (v4)
  store v9, v1+64 align 0
  v10 = load.v2i64 v0 align 0
  v11 = vop.swap_bytes.v2i64 (v10)
  store v11, v1+80 align 0
  ret
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
void bits(const void *, void *);
int main(void) {
  unsigned char in[16], o[96];
  for (int k = 0; k < 16; k++) in[k] = (unsigned char)(k * 37 + 11);
  bits(in, o);
  uint8_t b[16]; uint16_t h[8], hs[8]; uint32_t w[4], c[4], s[4]; uint64_t d[2], ds[2];
  memcpy(b, in, 16); memcpy(h, in, 16); memcpy(w, in, 16); memcpy(d, in, 16);
  for (int k = 0; k < 16; k++) if (o[k] != __builtin_popcount(b[k])) return 1;
  memcpy(hs, o + 16, 16);
  for (int k = 0; k < 8; k++) if (hs[k] != __builtin_popcount(h[k])) return 2;
  memcpy(c, o + 32, 16); memcpy(s, o + 48, 16);
  for (int k = 0; k < 4; k++) if (c[k] != (uint32_t)__builtin_popcount(w[k]) || s[k] != __builtin_bswap32(w[k])) return 3;
  memcpy(hs, o + 64, 16);
  for (int k = 0; k < 8; k++) if (hs[k] != __builtin_bswap16(h[k])) return 4;
  memcpy(ds, o + 80, 16);
  for (int k = 0; k < 2; k++) if (ds[k] != __builtin_bswap64(d[k])) return 5;
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let wt = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&wt, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // `i8x16.popcnt`: the SIMD prefix and 0x62.
    let mut pop = false;
    for k in 0..obj.len() - 1 {
        pop = pop || obj[k] == 0xFD && obj[k + 1] == 0x62;
    }
    assert(pop, "i8x16.popcnt");
    if !cli::has_cc() {
        return;
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Widening products (`O_VMULW`) in registers: of the low and the high lanes, signed and unsigned, of 4-, 2-
// and 1-byte lanes, of an 8-byte vector, and a sum and a difference that accumulate them (arm64 SMULL,
// UMULL, the `2` forms, SMLAL2 and UMLSL; x86-64 PSHUFD and PMULDQ (SSE4.1) or PMULUDQ for 4-byte lanes,
// the others lane by lane; wasm `extmul`). A sum of a lane product and a zero-extended half (`FOLD_VMLA`
// and `FOLD_VWADD` both apply) accumulates the product into the extension (the sum of a folded product
// read as its accumulator stopped the compiler). With AVX2 and AVX-512 a product of 32 and 64 bytes: the
// low or high half of the operand extended (VEXTRACTI128 and VPMOVZXDQ).
@test
fn widening_products_run_in_registers() {
    let lir = M"(lir ptr 8
sym @mw fn global
fn @mw
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v0 align 0
  v3 = load.v4i32 v0+16 align 0
  v4 = vmulw.s.v2i64 v2, v3
  store v4, v1 align 0
  v5 = vmulw.s.hi.v2i64 v2, v3
  store v5, v1+16 align 0
  v6 = vmulw.v2i64 v2, v3
  store v6, v1+32 align 0
  v7 = vmulw.hi.v2i64 v2, v3
  store v7, v1+48 align 0
  v8 = load.v8i16 v0 align 0
  v9 = load.v8i16 v0+16 align 0
  v10 = vmulw.s.hi.v4i32 v8, v9
  store v10, v1+64 align 0
  v11 = vmulw.v4i32 v8, v9
  store v11, v1+80 align 0
  v12 = load.v16i8 v0 align 0
  v13 = load.v16i8 v0+16 align 0
  v14 = vmulw.s.v8i16 v12, v13
  store v14, v1+96 align 0
  v15 = vmulw.hi.v8i16 v12, v13
  store v15, v1+112 align 0
  v16 = load.v2i32 v0+8 align 0
  v17 = load.v2i32 v0+24 align 0
  v18 = vmulw.s.v2i64 v16, v17
  store v18, v1+128 align 0
  v19 = load.v2i64 v0+32 align 0
  v20 = vmulw.s.hi.v2i64 v2, v3
  v21 = add.v2i64 v19, v20
  store v21, v1+144 align 0
  v22 = vmulw.v2i64 v2, v3
  v23 = sub.v2i64 v19, v22
  store v23, v1+160 align 0
  v24 = mul.v4i32 v2, v3
  v25 = wconst.v8i16 0x0, 0x0
  v26 = vziplo.v8i16 v8, v25
  v27 = bitcast.v4i32 v26
  v28 = add.v4i32 v24, v27
  store v28, v1+176 align 0
  ret
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
void mw(const void *, void *);
int main(void) {
  unsigned char in[48], o[192];
  for (int k = 0; k < 48; k++) in[k] = (unsigned char)(k * 73 + 5);
  int32_t e[8] = {INT32_MIN, INT32_MAX, -1, 3, INT32_MIN, -7, -1, 0x7FFF0001};
  memcpy(in, e, 32);
  mw(in, o);
  int32_t a[4], b[4]; uint32_t ua[4], ub[4]; int64_t s[4], w[2], acc[2], m[2], q[2]; uint64_t u[4];
  memcpy(a, in, 16); memcpy(b, in + 16, 16); memcpy(ua, in, 16); memcpy(ub, in + 16, 16);
  memcpy(s, o, 32); memcpy(u, o + 32, 32);
  for (int k = 0; k < 4; k++) if (s[k] != (int64_t)a[k] * b[k] || u[k] != (uint64_t)ua[k] * ub[k]) return 1 + k;
  int16_t h[8], g[8]; uint16_t uh[8], ug[8]; int32_t r[4]; uint32_t ur[4];
  memcpy(h, in, 16); memcpy(g, in + 16, 16); memcpy(uh, in, 16); memcpy(ug, in + 16, 16);
  memcpy(r, o + 64, 16); memcpy(ur, o + 80, 16);
  for (int k = 0; k < 4; k++) if (r[k] != (int32_t)h[4 + k] * g[4 + k] || ur[k] != (uint32_t)uh[k] * ug[k]) return 5 + k;
  int8_t c[16], d[16]; uint8_t uc[16], ud[16]; int16_t p[8]; uint16_t up[8];
  memcpy(c, in, 16); memcpy(d, in + 16, 16); memcpy(uc, in, 16); memcpy(ud, in + 16, 16);
  memcpy(p, o + 96, 16); memcpy(up, o + 112, 16);
  for (int k = 0; k < 8; k++) if (p[k] != (int16_t)(c[k] * d[k]) || up[k] != (uint16_t)(uc[8 + k] * ud[8 + k])) return 9 + k;
  memcpy(w, o + 128, 16); memcpy(acc, in + 32, 16); memcpy(m, o + 144, 16); memcpy(q, o + 160, 16);
  for (int k = 0; k < 2; k++) {
    if (w[k] != (int64_t)a[2 + k] * b[2 + k]) return 17 + k;
    if ((uint64_t)m[k] != (uint64_t)acc[k] + (uint64_t)((int64_t)a[2 + k] * b[2 + k])) return 19 + k;
    if ((uint64_t)q[k] != (uint64_t)acc[k] - (uint64_t)ua[k] * ub[k]) return 21 + k;
  }
  uint32_t z[4];
  memcpy(z, o + 176, 16);
  for (int k = 0; k < 4; k++) if (z[k] != (uint32_t)a[k] * (uint32_t)b[k] + uh[k]) return 23 + k;
  return 0;
}
)";
    // 32- and 64-byte products with AVX2 and AVX-512: of a register's lanes whole, of a wider one's high half.
    let ymm = M"(lir ptr 8
sym @mw fn global
fn @mw
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v0 align 0
  v3 = load.v4i32 v0+16 align 0
  v4 = vmulw.s.v4i64 v2, v3
  store v4, v1 align 0
  v5 = load.v8i32 v0 align 0
  v6 = load.v8i32 v0+32 align 0
  v7 = vmulw.hi.v4i64 v5, v6
  store v7, v1+32 align 0
  ret
)";
    let ydrv = M"(#include <stdint.h>
#include <string.h>
void mw(const void *, void *);
int main(void) {
  int32_t a[16]; uint32_t ua[16]; int64_t s[4]; uint64_t u[4]; unsigned char o[64];
  for (int k = 0; k < 16; k++) a[k] = (int32_t)(0x9E3779B9u * (uint32_t)(k + 1));
  a[0] = INT32_MIN; a[4] = INT32_MIN; a[12] = -1;
  memcpy(ua, a, 64);
  mw(a, o);
  memcpy(s, o, 32); memcpy(u, o + 32, 32);
  for (int k = 0; k < 4; k++) if (s[k] != (int64_t)a[k] * a[4 + k] || u[k] != (uint64_t)ua[4 + k] * ua[12 + k]) return 1 + k;
  return 0;
}
)";
    let zmm = M"(lir ptr 8
sym @mw fn global
fn @mw
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8i32 v0 align 0
  v3 = load.v8i32 v0+32 align 0
  v4 = vmulw.v8i64 v2, v3
  store v4, v1 align 0
  v5 = load.v16i32 v0 align 0
  v6 = load.v16i32 v0+64 align 0
  v7 = vmulw.hi.v8i64 v5, v6
  store v7, v1+64 align 0
  ret
)";
    let zdrv = M"(#include <stdint.h>
#include <string.h>
void mw(const void *, void *);
int main(void) {
  uint32_t a[32]; uint64_t u[16]; unsigned char o[128];
  for (int k = 0; k < 32; k++) a[k] = 0x9E3779B9u * (uint32_t)(k + 1);
  a[0] = UINT32_MAX; a[24] = UINT32_MAX;
  mw(a, o);
  memcpy(u, o, 128);
  for (int k = 0; k < 8; k++) if (u[k] != (uint64_t)a[k] * a[8 + k] || u[8 + k] != (uint64_t)a[8 + k] * a[24 + k]) return 1 + k;
  return 0;
}
)";
    let x64 = tgt::axis_index("x86_64", true);
    let linux = tgt::axis_index("linux", false);
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, linux, x64, SSE41, &mut obj), "the x86-64 object");
    // PMULDQ (66 0F 38 28) and PMULUDQ (66 0F F4), one per 4-byte product: four signed, three unsigned.
    let mut smul: u32 = 0;
    let mut umul: u32 = 0;
    for k in 3..obj.len() {
        smul += (obj[k - 3] == 0x0F && obj[k - 2] == 0x38 && obj[k - 1] == 0x28 && (obj[k] & 0xC0) == 0xC0) as u32;
        umul += (obj[k - 2] == 0x0F && obj[k - 1] == 0xF4 && (obj[k] & 0xC0) == 0xC0) as u32;
    }
    assert(smul == 4 && umul == 3, format("PMULDQ, PMULUDQ: {} {}", smul, umul).as_str());
    assert(object_of(ymm, linux, x64, WIDE | SSE41, &mut obj), "the AVX2 object");
    assert(object_of(zmm, linux, x64, Z512, &mut obj), "the AVX-512 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    // x86-64 multiplies signed 4-byte lanes with SSE4.1 only (`Package.vec_mulw`).
    if tgt::host_isa() != x64 {
        assert_eq(run_native(lir, drv), 0);
    }
    assert_eq(run_sse41(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
    assert_eq(run_fma(ymm, ydrv), 0);
    assert_eq(run_zmm(zmm, zdrv), 0);
}

// A scan with no bound vectorizes as aligned block loads (`lir::loops::aligned_scan`): through strings that
// end at the last byte of a readable page, or 1 or 2 bytes before it, the next page reserved without
// access, no load faults and each length (0 to 40) comes out.
@test
fn an_unbounded_scan_reads_no_page_past_its_string() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::platform::vm;

@noinline
fn len8(p: *const u8) usize {
    let mut i: usize = 0;
    unsafe {
        while *(p + i) != 0 {
            i += 1;
        }
    }
    return i;
}

fn main() i32 {
    let page = vm::page_size().unwrap();
    let mut m = vm::reserve(2 * page).unwrap();
    m.commit(0, page).unwrap();
    let mut bad: i32 = 0;
    for gap in 0..3usize {
        for len in 0..41usize {
            unsafe {
                let end = m.as_ptr() + page - 1 - gap;
                for k in 0..len {
                    *(end - len + k) = 65;
                }
                *end = 0;
                if len8(end - len) != len {
                    bad += 1;
                }
            }
        }
    }
    return bad;
}
)",
    );
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "len8", "build -O2 main.spc -o bin");
    let ok = r.ok() && r.out_has(" block");
    if !ok {
        r.show();
    }
    assert(ok, "an aligned block load");
    assert_eq(p.run_bin(), 0);
}

// x86-64 looks up bytes by a vector of indices in registers with SSSE3 (`Package.vtbl`): PSHUFB (66 0F 38
// 00), indices that may be 16 or more first saturated past bit 7 (PADDUSB, 66 0F DC), those an `and`
// keeps below 16 as they are; 32 bytes with AVX2 for a table of one repeated 16-byte pattern; 8 bytes lane
// by lane, as PSHUFB would read the register's 8 bytes past the table. Each lane is the table's byte, 0
// past the table.
@test
fn x86_looks_up_bytes_in_registers() {
    let lir = M"(lir ptr 8
sym @tb fn global
fn @tb
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v0+16 align 0
  v4 = vop.swizzle_or_zero.v16i8 (v2, v3)
  store v4, v1 align 0
  v5 = wconst.v16i8 0x0f0f0f0f0f0f0f0f, 0x0f0f0f0f0f0f0f0f
  v6 = and.v16i8 v3, v5
  v7 = vop.swizzle_or_zero.v16i8 (v2, v6)
  store v7, v1+16 align 0
  v8 = wconst.v8i8 0x0807060504030201
  v9 = load.v8i8 v0+16 align 0
  v10 = wconst.v8i8 0x0f0f0f0f0f0f0f0f
  v11 = and.v8i8 v9, v10
  v12 = vop.swizzle_or_zero.v8i8 (v8, v11)
  store v12, v1+32 align 0
  ret
)";
    let drv = M"(#include <stdint.h>
void tb(const void *, void *);
int main(void) {
  uint8_t in[32], o[40];
  for (int k = 0; k < 16; k++) in[k] = (uint8_t)(k * 17 + 3);
  for (int k = 0; k < 16; k++) in[16 + k] = (uint8_t)(k * 29 + 250);
  tb(in, o);
  for (int k = 0; k < 16; k++) {
    uint8_t ix = in[16 + k];
    if (o[k] != (ix < 16 ? in[ix] : 0)) return 1 + k;
    if (o[16 + k] != in[ix & 15]) return 17 + k;
    if (k < 8 && o[32 + k] != ((ix & 15) < 8 ? (ix & 15) + 1 : 0)) return 33 + k;
  }
  return 0;
}
)";
    let wide = M"(lir ptr 8
sym @tb fn global
fn @tb
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = wconst.v32i8 0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x0706050403020100, 0x0f0e0d0c0b0a0908
  v3 = load.v32i8 v0 align 0
  v4 = wconst.v32i8 0x0f0f0f0f0f0f0f0f, 0x0f0f0f0f0f0f0f0f, 0x0f0f0f0f0f0f0f0f, 0x0f0f0f0f0f0f0f0f
  v5 = and.v32i8 v3, v4
  v6 = vop.swizzle_or_zero.v32i8 (v2, v5)
  store v6, v1 align 0
  ret
)";
    let wdrv = M"(#include <stdint.h>
void tb(const void *, void *);
int main(void) {
  uint8_t in[32], o[32];
  for (int k = 0; k < 32; k++) in[k] = (uint8_t)(k * 37 + 5);
  tb(in, o);
  for (int k = 0; k < 32; k++) if (o[k] != (in[k] & 15)) return 1 + k;
  return 0;
}
)";
    let x64 = tgt::axis_index("x86_64", true);
    let linux = tgt::axis_index("linux", false);
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, linux, x64, SSE41, &mut obj), "the x86-64 object");
    let mut shuf: u32 = 0;
    let mut sat: u32 = 0;
    for k in 3..obj.len() {
        shuf += (obj[k - 3] == 0x0F && obj[k - 2] == 0x38 && obj[k - 1] == 0x00 && (obj[k] & 0xC0) == 0xC0) as u32;
        sat += (obj[k - 2] == 0x0F && obj[k - 1] == 0xDC && (obj[k] & 0xC0) == 0xC0) as u32;
    }
    // The two 16-byte lookups by PSHUFB, the 8-byte one lane by lane.
    assert(shuf == 2 && sat == 1, format("PSHUFB, PADDUSB: {} {}", shuf, sat).as_str());
    assert(object_of(wide, linux, x64, WIDE | SSE41, &mut obj), "the AVX2 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_sse41(lir, drv), 0);
    assert_eq(run_fma(wide, wdrv), 0);
}

// x86-64 counts the leading zeros of 4- and 8-byte lanes in registers with AVX-512 CD and VL (VPLZCNTD,
// VPLZCNTQ: EVEX 0F38 44, its W bit for 8-byte lanes) at each vector length, else lane by lane; and the
// scalar count with LZCNT (F3 0F BD) where the processor has it, else BSR (0F BD). Each lane as the scalar.
@test
fn x86_counts_leading_zeros_of_lanes_with_avx512() {
    let lir = M"(lir ptr 8
sym @lz fn global
fn @lz
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v0 align 0
  v3 = vop.leading_zeros.v4i32 (v2)
  store v3, v1 align 0
  v4 = load.v2i64 v0 align 0
  v5 = vop.leading_zeros.v2i64 (v4)
  store v5, v1+16 align 0
  v6 = load.v16i32 v0 align 0
  v7 = vop.leading_zeros.v16i32 (v6)
  store v7, v1+32 align 0
  v8 = load.i32 v0+4 align 2
  v9 = clz.i32 v8
  ret v9
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
int lz(const void *, void *);
static int c32(uint32_t x) { return x ? __builtin_clz(x) : 32; }
static int c64(uint64_t x) { return x ? __builtin_clzll(x) : 64; }
int main(void) {
  uint32_t in[16], o[24]; uint64_t w[2], q[2];
  for (int k = 0; k < 16; k++) in[k] = k == 1 ? 0 : 0x80000000u >> (k * 3 % 31);
  int r = lz(in, o);
  if (r != 32) return 1;
  for (int k = 0; k < 4; k++) if (o[k] != (uint32_t)c32(in[k])) return 2 + k;
  memcpy(w, in, 16); memcpy(q, o + 4, 16);
  for (int k = 0; k < 2; k++) if (q[k] != (uint64_t)c64(w[k])) return 6 + k;
  for (int k = 0; k < 16; k++) if (o[8 + k] != (uint32_t)c32(in[k])) return 8 + k;
  return 0;
}
)";
    let x64 = tgt::axis_index("x86_64", true);
    let linux = tgt::axis_index("linux", false);
    let mut obj = Vector::<u8>::new();
    for z in 0..2u32 {
        let opts = if z == 1 {
            Z512 | LZCNT
        } else {
            0u32
        };
        assert(object_of(lir, linux, x64, opts, &mut obj), "the x86-64 object");
        let mut ev: u32 = 0;
        let mut lzc: u32 = 0;
        let mut bsr: u32 = 0;
        for k in 5..obj.len() {
            // EVEX P0 with map 2, then the opcode 44 and a register-direct ModRM.
            ev += (obj[k - 5] == 0x62 && (obj[k - 4] & 3) == 2 && obj[k - 1] == 0x44 && (obj[k] & 0xC0) == 0xC0) as u32;
            let p = if (obj[k - 3] & 0xF0) == 0x40 {
                obj[k - 4]
            } else {
                obj[k - 3]
            };
            lzc += (obj[k - 2] == 0x0F && obj[k - 1] == 0xBD && p == 0xF3) as u32;
            bsr += (obj[k - 2] == 0x0F && obj[k - 1] == 0xBD && p != 0xF3) as u32;
        }
        let want = if z == 1 {
            ev == 3 && lzc == 1 && bsr == 0
        } else {
            ev == 0 && lzc == 0 && bsr >= 1
        };
        assert(want, format("AVX-512 {}: VPLZCNT, LZCNT, BSR: {} {} {}", z, ev, lzc, bsr).as_str());
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_zmm(lir, drv), 0);
}

// x86-64 with SSE3 subtracts the even lanes and adds the odd ones of float vectors in one instruction: a
// select by a constant of the even lanes of a difference and a sum of the same operands (`lv::FOLD_ADDSUB`)
// is ADDSUBPS (F2 0F D0) or ADDSUBPD (66 0F D0), with AVX of 32 bytes too (VEX); without SSE3, the select
// of both (`pand`). Each lane as the scalar operation.
@test
fn x86_alternates_subtraction_and_addition_in_one_instruction() {
    let lir = M"(lir ptr 8
sym @as fn global
fn @as
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 0
  v3 = load.v4f32 v0+16 align 0
  v4 = fsub.v4f32 v2, v3
  v5 = fadd.v4f32 v2, v3
  v6 = wconst.v4i32 0xffffffff, 0xffffffff
  v7 = vsel.v4f32 v6, v4, v5
  store v7, v1 align 0
  v8 = load.v2f64 v0+32 align 0
  v9 = load.v2f64 v0+48 align 0
  v10 = fsub.v2f64 v8, v9
  v11 = fadd.v2f64 v8, v9
  v12 = wconst.v2i64 0xffffffffffffffff, 0x0
  v13 = vsel.v2f64 v12, v10, v11
  store v13, v1+16 align 0
  ret
)";
    let drv = M"(#include <string.h>
void as(const void *, void *);
int main(void) {
  float f[8], o[4]; double d[4], q[2]; unsigned char in[64], out[32];
  for (int k = 0; k < 8; k++) f[k] = (float)(k * 3 - 7) * 0.375f;
  for (int k = 0; k < 4; k++) d[k] = (double)(k * 5 - 9) * 1.125;
  memcpy(in, f, 32); memcpy(in + 32, d, 32);
  as(in, out);
  memcpy(o, out, 16); memcpy(q, out + 16, 16);
  for (int k = 0; k < 4; k++) if (o[k] != (k % 2 == 0 ? f[k] - f[4 + k] : f[k] + f[4 + k])) return 1 + k;
  if (q[0] != d[0] - d[2] || q[1] != d[1] + d[3]) return 5;
  return 0;
}
)";
    let wide = M"(lir ptr 8
sym @as fn global
fn @as
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8f32 v0 align 0
  v3 = load.v8f32 v0+32 align 0
  v4 = fsub.v8f32 v2, v3
  v5 = fadd.v8f32 v2, v3
  v6 = wconst.v8i32 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff
  v7 = vsel.v8f32 v6, v4, v5
  store v7, v1 align 0
  ret
)";
    let wdrv = M"(#include <string.h>
void as(const void *, void *);
int main(void) {
  float f[16], o[8];
  for (int k = 0; k < 16; k++) f[k] = (float)(k * 7 - 40) * 0.25f;
  as(f, o);
  for (int k = 0; k < 8; k++) if (o[k] != (k % 2 == 0 ? f[k] - f[8 + k] : f[k] + f[8 + k])) return 1 + k;
  return 0;
}
)";
    let x64 = tgt::axis_index("x86_64", true);
    let linux = tgt::axis_index("linux", false);
    let mut obj = Vector::<u8>::new();
    for z in 0..2u32 {
        let opts = if z == 1 {
            SSE41
        } else {
            0u32
        };
        assert(object_of(lir, linux, x64, opts, &mut obj), "the x86-64 object");
        let mut ps: u32 = 0;
        let mut pd: u32 = 0;
        let mut pand: u32 = 0;
        for k in 4..obj.len() {
            // The prefix, a REX between or not, then 0F D0.
            let p = if (obj[k - 2] & 0xF0) == 0x40 {
                obj[k - 3]
            } else {
                obj[k - 2]
            };
            let op = obj[k - 1] == 0x0F && obj[k] == 0xD0;
            ps += (op && p == 0xF2) as u32;
            pd += (op && p == 0x66) as u32;
            pand += (obj[k - 1] == 0x0F && obj[k] == 0xDB) as u32;
        }
        let want = if z == 1 {
            ps == 1 && pd == 1 && pand == 0
        } else {
            ps == 0 && pd == 0 && pand == 2
        };
        assert(want, format("SSE3 {}: ADDSUBPS, ADDSUBPD, PAND: {} {} {}", z, ps, pd, pand).as_str());
    }
    assert(object_of(wide, linux, x64, WIDE | SSE41, &mut obj), "the AVX2 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_sse41(lir, drv), 0);
    assert_eq(run_fma(wide, wdrv), 0);
}

// A body past CALLER_MAX instructions still takes its checked slice indexes, whose warm path is a few
// instructions and a rare failure path (`il::cheap`): its loops vectorize.
@test
fn a_long_bodys_slice_indexes_inline() {
    let p = cli::proj_new();
    let mut src = String::from_str(
        "@noinline\nfn many(d: []mut i32, a0: []i32) i32 {\n    let n = d.len().min(a0.len());\n    let a = &a0[0..n];\n    let mut s: i32 = 0;\n",
    );
    for k in 0..300 {
        src.format_into(
            "    for i in 0..n {{\n        d[i] = a[i] + {};\n    }}\n    for i in 0..n {{\n        s = s.wrapping_add(a[i] ^ {});\n    }}\n",
            k,
            k,
        );
    }
    src.push_str(
        "    return s;\n}\n\nfn main() i32 {\n    let mut d = Vector::<i32>::new();\n    d.push(1);\n    let a = d.clone();\n    return many(&mut d, &a);\n}\n",
    );
    p.mkfile("main.spc", &src);
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "many", "build -O2 main.spc -o app");
    let ok = r.ok() && r.out_has("fn @") && !r.out_has("call.ptr @Slice") && !r.out_has("call.ptr @SliceMut") && r.out_has(
        "v4i32",
    );
    if !ok {
        r.show();
    }
    assert(ok, "no index call, vector loops");
}

// A reference made of a pointer (`&*(data + i)`, the iterator's `next`) is never null: a sum over a
// `Vector`'s `iter()` tests no `Option` of it, and vectorizes.
@test
fn a_sum_over_a_vectors_iterator_vectorizes() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "@noinline\nfn total(v: &Vector<u32>) u32 {\n    let mut s: u32 = 0;\n    for x in v.iter() {\n        s = s.wrapping_add(*x);\n    }\n    return s;\n}\n\nfn main() i32 {\n    let mut v = Vector::<u32>::new();\n    v.push(3);\n    return total(&v) as i32;\n}\n",
    );
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "total", "build -O2 main.spc -o app");
    let ok = r.ok() && r.out_has("fn @") && r.out_has("add.v4i32") && !r.out_has("ptrtoint");
    if !ok {
        r.show();
    }
    assert(ok, "a vector sum, no null test");
}

// A loop that reads `s[n - 1 - k]` with its check hoisted vectorizes: each vector loads the elements below
// and reverses its lanes (a `swizzle`; arm64 `rev64` and `ext`, x86-64 `pshufd`), for lanes of 1 to 8 bytes,
// with each element in its place.
@test
fn reversed_accesses_vectorize() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(@noinline
fn rev8(d: []mut u8, s: []u8) { let n = d.len(); for k in 0..n { d[k] = s[n - 1 - k]; } }
@noinline
fn rev16(d: []mut u16, s: []u16) { let n = d.len(); for k in 0..n { d[k] = s[n - 1 - k]; } }
@noinline
fn rev32(d: []mut u32, s: []u32) { let n = d.len(); for k in 0..n { d[k] = s[n - 1 - k]; } }
@noinline
fn rev64(d: []mut u64, s: []u64) { let n = d.len(); for k in 0..n { d[k] = s[n - 1 - k] + 1; } }

fn main() i32 {
    let mut a = Vector::<u8>::new();
    let mut b = Vector::<u8>::new();
    let mut c = Vector::<u16>::new();
    let mut e = Vector::<u16>::new();
    let mut f = Vector::<u32>::new();
    let mut g = Vector::<u32>::new();
    let mut h = Vector::<u64>::new();
    let mut q = Vector::<u64>::new();
    for k in 0..67usize {
        a.push((k * 3 + 1) as u8);
        c.push((k * 5 + 2) as u16);
        f.push((k * 7 + 3) as u32);
        h.push((k * 11 + 4) as u64);
        b.push(0);
        e.push(0);
        g.push(0);
        q.push(0);
    }
    rev8(b.as_mut_slice(), a.as_slice());
    rev16(e.as_mut_slice(), c.as_slice());
    rev32(g.as_mut_slice(), f.as_slice());
    rev64(q.as_mut_slice(), h.as_slice());
    for k in 0..67usize {
        if b[k] != a[66 - k] || e[k] != c[66 - k] || g[k] != f[66 - k] || q[k] != h[66 - k] + 1 {
            return 1;
        }
    }
    return 0;
}
)",
    );
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "rev32", "build --profile=release main.spc -o app");
    let ok = r.ok() && r.out_has("swizzle");
    if !ok {
        r.show();
    }
    assert(ok, "a swizzle");
    let mut cmd = format("\"{}/app\"", p.dir());
    assert_eq(cli::run_with(cmd.cstr(), null, null, null, ""), 0);
}

// On an arm64 host, `reduce_add_tree` of an `f32x4` (its Neon entry's `vget_low_f32` and `vget_lane_f32`)
// lowers to a vector's low half and lane reads at constant indexes (`intrin::lane_read`), through no slot.
@test
fn neon_low_halves_and_lane_reads_lower_to_vector_operations() {
    if tgt::host_isa() != tgt::axis_index("aarch64", true) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "import std::simd;\n@noinline\nfn tree(v: f32x4) f32 {\n    return simd::reduce_add_tree(v);\n}\n\nfn main() i32 {\n    return tree(f32x4::splat(2.5)) as i32 - 10;\n}\n",
    );
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "tree", "build -O2 main.spc -o app");
    let ok = r.ok() && r.out_has("vop.low_half.v2f32") && r.out_has("vextract.1.f32") && !r.out_has("slotaddr");
    if !ok {
        r.show();
    }
    assert(ok, "a low half and lane reads");
}

// A splat of a lane of a vector in a register broadcasts the lane in place (`lv::FOLD_LANE`; arm64 `dup v,
// v[k]`, x86-64 `pshufd`): 4- and 8-byte lanes, integer and float, of 8- and 16-byte vectors, every index;
// a float product by one multiplies by the lane (arm64 `fmul v, v, v[k]`, `lv::FOLD_LANE_MUL`).
@test
fn splats_of_lanes_run() {
    let lir = M"(lir ptr 8
sym @lsplat fn global
fn @lsplat
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 2
  v3 = vextract.0.f32 v2
  v4 = splat.v4f32 v3
  v5 = vextract.3.f32 v2
  v6 = splat.v4f32 v5
  v7 = fmul.v4f32 v4, v2
  v8 = fadd.v4f32 v7, v6
  store v8, v1 align 2
  v9 = load.v2f64 v0+16 align 3
  v10 = vextract.1.f64 v9
  v11 = splat.v2f64 v10
  store v11, v1+16 align 3
  v12 = load.v4i32 v0 align 2
  v13 = vextract.2.i32 v12
  v14 = splat.v4i32 v13
  v15 = add.v4i32 v14, v12
  store v15, v1+32 align 2
  v16 = load.v2i64 v0 align 3
  v17 = vextract.1.i64 v16
  v18 = splat.v2i64 v17
  v19 = vextract.0.i64 v16
  v20 = splat.v2i64 v19
  v21 = xor.v2i64 v18, v20
  store v21, v1+48 align 3
  v22 = load.v2f32 v0 align 2
  v23 = vextract.1.f32 v22
  v24 = splat.v2f32 v23
  store v24, v1+64 align 2
  v25 = vextract.1.f32 v2
  v26 = splat.v2f32 v25
  store v26, v1+72 align 2
  v27 = vextract.2.f32 v2
  v28 = splat.v4f32 v27
  v29 = fmul.v4f32 v2, v28
  store v29, v1+80 align 2
  v30 = vextract.1.f64 v9
  v31 = splat.v2f64 v30
  v32 = fmul.v2f64 v9, v31
  store v32, v1+96 align 3
  v33 = vextract.1.f32 v22
  v34 = splat.v2f32 v33
  v35 = fmul.v2f32 v22, v34
  store v35, v1+112 align 2
  ret
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
void lsplat(const void *, void *);
int main(void) {
  float f[8] = {1.5f, -2, 3.25f, 8, 0, 0, 0, 0};
  double d[2];
  unsigned char in[32], o[120];
  memcpy(in, f, 16);
  d[0] = 7.5; d[1] = -0.125;
  memcpy(in + 16, d, 16);
  lsplat(in, o);
  float r[4], s[2], u[2], m[4], t[2]; double e[2], g[2]; int32_t w[4], iw[4]; int64_t q[2], iq[2];
  memcpy(m, o + 80, 16); memcpy(g, o + 96, 16); memcpy(t, o + 112, 8);
  memcpy(r, o, 16); memcpy(e, o + 16, 16); memcpy(w, o + 32, 16); memcpy(q, o + 48, 16);
  memcpy(s, o + 64, 8); memcpy(u, o + 72, 8); memcpy(iw, in, 16); memcpy(iq, in, 16);
  for (int i = 0; i < 4; i++) {
    if (r[i] != f[0] * f[i] + f[3]) return 1 + i;
    if (w[i] != (int32_t)((uint32_t)iw[2] + (uint32_t)iw[i])) return 5 + i;
    if (m[i] != f[i] * f[2]) return 15 + i;
  }
  for (int i = 0; i < 2; i++) {
    if (e[i] != d[1]) return 9 + i;
    if (q[i] != (iq[0] ^ iq[1])) return 11 + i;
    if (s[i] != f[1] || u[i] != f[1]) return 13 + i;
    if (g[i] != d[i] * d[1] || t[i] != f[i] * f[1]) return 19 + i;
  }
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the x86-64 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// 32- and 64-byte vectors passed to and returned from calls, in a body that holds them in registers: with
// AVX2 and 32-byte vector registers (`vec 32`) in ymm registers, with AVX-512 and 64-byte ones (`vec 64`)
// in zmm registers, which no `vzeroupper` before the call or the return clears; a sibling call too.
@test
fn wide_vectors_cross_calls() {
    let lir = M"(lir ptr 8
sym @twice fn global noinline
sym @again fn global noinline
sym @wide fn global
fn @twice
  sig (v8i32) -> v8i32
b0(v0: v8i32):
  v1 = add.v8i32 v0, v0
  ret v1
fn @again
  sig (v8i32) -> v8i32
b0(v0: v8i32):
  v1 = sub.v8i32 v0, v0
  v2 = add.v8i32 v1, v0
  v3 = call.v8i32 @twice(v2) : (v8i32) -> v8i32
  ret v3
fn @wide
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8i32 v1 align 0
  v3 = add.v8i32 v2, v2
  v4 = call.v8i32 @twice(v3) : (v8i32) -> v8i32
  v5 = call.v8i32 @again(v4) : (v8i32) -> v8i32
  v6 = add.v8i32 v5, v2
  store v6, v0 align 0
  ret
)";
    let drv = M"(#include <stdint.h>
void wide(int32_t *, const int32_t *);
int main(void) {
  int32_t a[8], o[8];
  for (int i = 0; i < 8; i++) a[i] = i * 1000 - 3000;
  wide(o, a);
  for (int i = 0; i < 8; i++) if (o[i] != a[i] * 9) return i + 1;
  return 0;
}
)";
    let ymm = format("lir ptr 8 vec 32\n{}", lir.slice(10, lir.len()));
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(&ymm, tgt::axis_index("linux", false), x64, WIDE | TAIL, &mut obj), "the AVX2 object");
    assert(
        object_of(&ymm, tgt::axis_index("windows", false), x64, WIDE | TAIL, &mut obj),
        "the Microsoft x64 AVX2 object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_native_with(lir, drv, TAIL), 0);
    assert_eq(run_wide(&ymm, drv), 0);
    // The same with 16 lanes.
    let zlir = String::from_str(lir).replace("v8i32", "v16i32");
    let zmm = format("lir ptr 8 vec 64\n{}", zlir.as_str().slice(10, zlir.len()));
    let zdrv = String::from_str(drv).replace("[8]", "[16]").replace("i < 8", "i < 16");
    assert(object_of(&zmm, tgt::axis_index("linux", false), x64, Z512 | TAIL, &mut obj), "the AVX-512 object");
    assert(
        object_of(&zmm, tgt::axis_index("windows", false), x64, Z512 | TAIL, &mut obj),
        "the Microsoft x64 AVX-512 object",
    );
    assert_eq(run_native(&zlir, &zdrv), 0);
    assert_eq(run_zmm(&zmm, &zdrv), 0);
}

// Lane-wise arithmetic of 16-, 32- and 64-byte vectors of every lane type, splats and vector constants
// (zero, all ones, one word repeated, several words): each result's bits against C's, integers wrapping.
// With 32-byte vectors in ymm registers too (`run_wide`), and 64-byte ones in zmm registers (`run_zmm`).
@test
fn vector_arithmetic_of_every_width_runs() {
    let names: []str = [
        "v16i8",
        "v8i16",
        "v4i32",
        "v2i64",
        "v4f32",
        "v2f64",
        "v32i8",
        "v16i16",
        "v8i32",
        "v4i64",
        "v8f32",
        "v4f64",
        "v64i8",
        "v32i16",
        "v16i32",
        "v8i64",
        "v16f32",
        "v8f64",
    ];
    let lty: []str = [
        "i8",
        "i16",
        "i32",
        "i64",
        "f32",
        "f64",
        "i8",
        "i16",
        "i32",
        "i64",
        "f32",
        "f64",
        "i8",
        "i16",
        "i32",
        "i64",
        "f32",
        "f64",
    ];
    let cty: []str = [
        "uint8_t",
        "uint16_t",
        "uint32_t",
        "uint64_t",
        "float",
        "double",
        "uint8_t",
        "uint16_t",
        "uint32_t",
        "uint64_t",
        "float",
        "double",
        "uint8_t",
        "uint16_t",
        "uint32_t",
        "uint64_t",
        "float",
        "double",
    ];
    let nl: []u32 = [16, 8, 4, 2, 4, 2, 32, 16, 8, 4, 8, 4, 64, 32, 16, 8, 16, 8];
    let iops: []str = ["add", "sub", "mul", "and", "or", "xor", "neg", "not"];
    let icx: []str = [
        "a[i] + b[i]",
        "a[i] - b[i]",
        "a[i] * b[i]",
        "a[i] & b[i]",
        "a[i] | b[i]",
        "a[i] ^ b[i]",
        "0 - a[i]",
        "~a[i]",
    ];
    let fops: []str = ["fadd", "fsub", "fmul", "fdiv", "fneg"];
    let fcx: []str = ["a[i] + b[i]", "a[i] - b[i]", "a[i] * b[i]", "a[i] / b[i]", "-a[i]"];
    let mut lir = String::from_str("lir ptr 8\n");
    let mut drv = String::from_str("#include <stdint.h>\n#include <string.h>\n");
    let mut body = String::from_str("int main(void) {\n  int r = 0;\n");
    let mut nf: u32 = 0;
    for k in 0..names.len() {
        let fl = lty[k] == "f32" || lty[k] == "f64";
        body.format_into(
            "  {{\n    {} a[64], b[64], o[64], e[64];\n    for (int i = 0; i < 64; i++) {{ a[i] = ({})(i * 37 - 100); b[i] = ({})(i * 53 + 7); }}\n",
            cty[k],
            cty[k],
            cty[k],
        );
        let n = if fl {
            fops.len()
        } else {
            iops.len()
        };
        for o in 0..n {
            let (op, cx) = if fl {
                (fops[o], fcx[o])
            } else {
                (iops[o], icx[o])
            };
            let un = op == "neg" || op == "not" || op == "fneg";
            lir.format_into(
                "sym @a{} fn global\nfn @a{}\n  sig (ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr):\n  v3 = load.{} v1 align 0\n  v4 = load.{} v2 align 0\n",
                nf,
                nf,
                names[k],
                names[k],
            );
            if un {
                lir.format_into("  v5 = {}.{} v3\n", op, names[k]);
            } else {
                lir.format_into("  v5 = {}.{} v3, v4\n", op, names[k]);
            }
            lir.push_str("  store v5, v0 align 0\n  ret\n");
            drv.format_into("void a{}(void *, const void *, const void *);\n", nf);
            body.format_into(
                "    a{}(o, a, b); for (int i = 0; i < {}; i++) {{ e[i] = ({})({}); if (memcmp(&o[i], &e[i], sizeof o[i]) != 0) r = {}; }}\n",
                nf,
                nl[k],
                cty[k],
                cx,
                nf + 1,
            );
            nf += 1;
        }
        // A splat of the scalar argument.
        lir.format_into(
            "sym @p{} fn global\nfn @p{}\n  sig (ptr, {}) -> void\nb0(v0: ptr, v1: {}):\n  v2 = splat.{} v1\n  store v2, v0 align 0\n  ret\n",
            k,
            k,
            lty[k],
            lty[k],
            names[k],
        );
        drv.format_into("void p{}(void *, {});\n", k, cty[k]);
        body.format_into(
            "    p{}(o, a[5]); for (int i = 0; i < {}; i++) if (memcmp(&o[i], &a[5], sizeof o[i]) != 0) r = {};\n  }}\n",
            k,
            nl[k],
            500 + k,
        );
    }
    // Vector constants: zero, all ones, one word repeated, four words (eight for 64 bytes: the four twice).
    let words: []str = [
        "0x0, 0x0, 0x0, 0x0",
        "0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff",
        "0x123456789abcdef0, 0x123456789abcdef0, 0x123456789abcdef0, 0x123456789abcdef0",
        "0x1, 0x8000000000000000, 0x7f7f7f7f7f7f7f7f, 0xfedcba9876543210",
    ];
    let cwords: []str = [
        "0, 0, 0, 0",
        "~0ull, ~0ull, ~0ull, ~0ull",
        "0x123456789ABCDEF0ull, 0x123456789ABCDEF0ull, 0x123456789ABCDEF0ull, 0x123456789ABCDEF0ull",
        "1, 0x8000000000000000ull, 0x7F7F7F7F7F7F7F7Full, 0xFEDCBA9876543210ull",
    ];
    for c in 0..words.len() {
        for wide in 0..3usize {
            let (ty, nw, w) = if wide == 2 {
                ("v16i32", 8u32, format("{}, {}", words[c], words[c]))
            } else if wide == 1 {
                ("v8i32", 4u32, String::from_str(words[c]))
            } else {
                // The first two words of the four.
                let s = words[c];
                let cut = s.find(", ");
                let rest = s.slice(cut as usize + 2, s.len());
                let cut2 = rest.find(", ");
                ("v4i32", 2u32, String::from_str(s.slice(0, cut as usize + 2 + cut2 as usize)))
            };
            lir.format_into(
                "sym @w{} fn global\nfn @w{}\n  sig (ptr) -> void\nb0(v0: ptr):\n  v1 = wconst.{} {}\n  store v1, v0 align 0\n  ret\n",
                3 * c + wide,
                3 * c + wide,
                ty,
                w.as_str(),
            );
            drv.format_into("void w{}(void *);\n", 3 * c + wide);
            body.format_into(
                "  {{ uint64_t e[8] = {{{}, {}}}, o[8]; w{}(o); if (memcmp(o, e, {}) != 0) r = {}; }}\n",
                cwords[c],
                cwords[c],
                3 * c + wide,
                8 * nw,
                700 + 3 * c + wide,
            );
        }
    }
    body.push_str("  return r;\n}\n");
    drv.push_str(&body);
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    let lin = tgt::axis_index("linux", false);
    let win = tgt::axis_index("windows", false);
    assert(object_of(&lir, lin, x64, 0, &mut obj), "the System V object");
    assert(object_of(&lir, win, x64, 0, &mut obj), "the Microsoft x64 object");
    assert(object_of(&lir, lin, x64, WIDE, &mut obj), "the AVX2 object");
    assert(object_of(&lir, win, x64, WIDE, &mut obj), "the Microsoft x64 AVX2 object");
    assert(object_of(&lir, lin, x64, Z512, &mut obj), "the AVX-512 object");
    assert(object_of(&lir, win, x64, Z512, &mut obj), "the Microsoft x64 AVX-512 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(&lir, &drv), 0);
    assert_eq(run_wide(&lir, &drv), 0);
    assert_eq(run_zmm(&lir, &drv), 0);
    assert_eq(run_wasm(&lir, &drv), 0);
}

// A frame of exactly 4 KiB (the slot and two spills): the stack pointer moves by all of it.
@test
fn a_page_sized_frame_runs() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @id fn global\nsym @g fn global\nfn @g\n  sig (i64) -> i64\n  slot s0 size 4080 align 3\nb0(v0: i64):\n  v1 = slotaddr s0\n  v2 = ptradd v1+8\n  store v0, v1 align 3\n  store v0, v2 align 3\n  v3 = call.i64 @id(v0) : (i64) -> i64\n  v4 = load.i64 v2 align 3\n  v5 = add.i64 v3, v4\n  ret v5\n";
    let drv = "#include <stdint.h>\nint64_t g(int64_t);\nint64_t id(int64_t x) { return x; }\nint main(void) { return g(21) == 42 ? 0 : 1; }\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Float constants that fit the 8-bit immediate of `fmov`.
@test
fn float_immediates_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @kd fn global\nsym @kf fn global\nfn @kd\n  sig () -> f64\nb0:\n  v0 = fconst.f64 0x3ff0000000000000\n  v1 = fconst.f64 0x4000000000000000\n  v2 = fconst.f64 0xc028000000000000\n  v3 = fconst.f64 0x3fc0000000000000\n  v4 = fadd.f64 v0, v1\n  v5 = fadd.f64 v4, v2\n  v6 = fadd.f64 v5, v3\n  ret v6\nfn @kf\n  sig () -> f32\nb0:\n  v0 = fconst.f32 0x3f800000\n  v1 = fconst.f32 0x40000000\n  v2 = fconst.f32 0x3f000000\n  v3 = fconst.f32 0xc1f80000\n  v4 = fadd.f32 v0, v1\n  v5 = fadd.f32 v4, v2\n  v6 = fadd.f32 v5, v3\n  ret v6\n";
    let drv = "double kd(void);\nfloat kf(void);\nint main(void) { return kd() == -8.875 && kf() == -27.5f ? 0 : 1; }\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A loop's values stay live through a cold block that branches back into the loop, though the layout puts
// the cold block last: the call's result there takes no home of the counter's.
@test
fn a_cold_block_inside_a_loop_keeps_the_loop_values() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @poll fn global
sym @count fn global
fn @count
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = iconst.i32 3
  jmp b1(v1, v1)
b1(v4: i32, v5: i32):
  v6 = icmp.ult v4, v0
  br v6, b2, b5
b2:
  v7 = urem.i32 v4, v3
  v8 = icmp.eq v7, v1
  br v8, b3, b4(v5)
b3: cold
  v9 = call.i32 @poll() : () -> i32
  v10 = add.i32 v5, v9
  jmp b4(v10)
b4(v11: i32):
  v12 = add.i32 v4, v2
  v13 = add.i32 v11, v4
  jmp b1(v12, v13)
b5:
  ret v5
)";
    let drv = "int count(int);\nint poll(void) { return 100; }\nint main(void) { return count(10) == 445 ? 0 : 1; }\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// binary16 conversions (`htof`, `ftoh`) and arithmetic (an `fadd`, `fsub`, `fmul` or `fdiv` between them,
// in binary16 on macOS arm64) against the C compiler's `_Float16`: every encoding widened, every finite
// one's value, its midpoints to its neighbours and the floats next to those rounded, and pseudo-random pairs
// combined, NaNs alike as NaNs. A C compiler without `_Float16`, or an x86-64 processor without F16C, runs
// nothing. The x86-64 objects build on every host.
@test
fn binary16_conversions_and_arithmetic_run() {
    let lir = M"(lir ptr 8
sym @h2f fn global
sym @f2h fn global
sym @hop fn global
fn @h2f
  sig (i16) -> f32
b0(v0: i16):
  v1 = htof.f32 v0
  ret v1
fn @f2h
  sig (f32) -> i16
b0(v0: f32):
  v1 = ftoh.i16 v0
  ret v1
fn @hop
  sig (i16, i16, i32) -> i16
b0(v0: i16, v1: i16, v2: i32):
  v3 = htof.f32 v0
  v4 = htof.f32 v1
  v5 = fadd.f32 v3, v4
  v6 = ftoh.i16 v5
  v7 = fsub.f32 v3, v4
  v8 = ftoh.i16 v7
  v9 = fmul.f32 v3, v4
  v10 = ftoh.i16 v9
  v11 = fdiv.f32 v3, v4
  v12 = ftoh.i16 v11
  v13 = iconst.i32 1
  v14 = iconst.i32 2
  v15 = iconst.i32 3
  v16 = icmp.eq v2, v13
  v17 = icmp.eq v2, v14
  v18 = icmp.eq v2, v15
  v19 = select.i16 v16, v8, v6
  v20 = select.i16 v17, v10, v19
  v21 = select.i16 v18, v12, v20
  ret v21
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
#include <stdio.h>
float h2f(uint16_t);
uint16_t f2h(float);
uint16_t hop(uint16_t, uint16_t, int32_t);
#ifdef __FLT16_MANT_DIG__
static uint32_t fbits(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static float hval(uint16_t h) { _Float16 v; memcpy(&v, &h, 2); return (float)v; }
static uint16_t hround(float f) { _Float16 v = (_Float16)f; uint16_t h; memcpy(&h, &v, 2); return h; }
static int hnan(uint16_t h) { return (h & 0x7FFF) > 0x7C00; }
static int same(uint16_t got, uint16_t want) { return got == want || hnan(got) && hnan(want); }
static float fnext(float f, int up) { uint32_t u = fbits(f); u = up ? u + 1 : u - 1; memcpy(&f, &u, 4); return f; }
#endif
int main(void) {
#ifndef __FLT16_MANT_DIG__
  return 0;
#else
#if defined(__x86_64__)
  if (!__builtin_cpu_supports("f16c")) return 0;
#endif
  for (uint32_t h = 0; h < 65536; h++) {
    float want = hval((uint16_t)h), got = h2f((uint16_t)h);
    if (want != want ? got == got : fbits(got) != fbits(want)) { printf("h2f %x\n", h); return 1; }
    if ((h & 0x7C00) == 0x7C00) continue;
    float lo = want, hi = hval((uint16_t)(h + 1));
    if ((h & 0x7FFF) == 0x7BFF) hi = 65536.0f;
    float mid = (lo + hi) / 2;
    float probes[5] = {lo, mid, fnext(mid, 0), fnext(mid, 1), (lo + mid) / 2};
    for (int k = 0; k < 5; k++) {
      if (!same(f2h(probes[k]), hround(probes[k]))) { printf("f2h %x %d\n", h, k); return 2; }
    }
  }
  uint32_t s = 12345;
  for (int n = 0; n < 200000; n++) {
    s = s * 1103515245u + 12345u;
    uint16_t a = (uint16_t)(s >> 8);
    s = s * 1103515245u + 12345u;
    uint16_t b = (uint16_t)(s >> 8);
    float x = hval(a), y = hval(b);
    uint16_t want[4] = {hround(x + y), hround(x - y), hround(x * y), hround(x / y)};
    for (int k = 0; k < 4; k++) {
      if (!same(hop(a, b, k), want[k])) { printf("hop %x %x %d\n", a, b, k); return 3; }
    }
  }
  return 0;
#endif
}
)";
    let x64 = tgt::axis_index("x86_64", true);
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), x64, HALF, &mut obj), "the System V object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, HALF, &mut obj), "the Microsoft x64 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native_with(lir, drv, HALF), 0);
}

// Branches on a value against zero (`cbz` on arm64) at every width, on one bit (`tbz`), and on the result of
// a subtraction (its flags on x86-64); an index scaled by 16; and a loop of eight values in registers
// across a call in a cold block (`@mix` takes every temporary register), which saves them around it.
@test
fn zero_tests_scales_and_cold_calls_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @z8 fn global
sym @z16 fn global
sym @z64 fn global
sym @bit fn global
sym @steps fn global
sym @at16 fn global
sym @mix fn global
sym @sums fn global
fn @z8
  sig (i8) -> i32
b0(v0: i8):
  v1 = iconst.i8 0
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = icmp.ne v0, v1
  br v4, b1, b2
b1:
  ret v2
b2:
  ret v3
fn @z16
  sig (i16) -> i32
b0(v0: i16):
  v1 = iconst.i16 0
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = icmp.eq v0, v1
  br v4, b1, b2
b1:
  ret v2
b2:
  ret v3
fn @z64
  sig (i64) -> i32
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = icmp.eq v0, v1
  br v4, b1, b2
b1:
  ret v2
b2:
  ret v3
fn @bit
  sig (i64) -> i32
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 -9223372036854775808
  v3 = iconst.i64 16
  v4 = iconst.i32 1
  v5 = iconst.i32 2
  v6 = iconst.i32 4
  v7 = and.i64 v0, v2
  v8 = icmp.ne v7, v1
  br v8, b1, b2
b1:
  ret v4
b2:
  v9 = and.i64 v0, v3
  v10 = icmp.eq v9, v1
  br v10, b3, b4
b3:
  ret v5
b4:
  ret v6
fn @steps
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  jmp b1(v0, v1)
b1(v3: i32, v4: i32):
  v5 = sub.i32 v3, v2
  v6 = add.i32 v4, v2
  v7 = icmp.eq v5, v1
  br v7, b2, b1(v5, v6)
b2:
  ret v6
fn @at16
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 16
  v3 = load.i64 v2+8 align 3
  ret v3
fn @mix
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 3
  v2 = mul.i64 v0, v1
  v3 = add.i64 v2, v1
  v4 = xor.i64 v3, v0
  v5 = mul.i64 v4, v3
  v6 = add.i64 v5, v2
  v7 = sub.i64 v6, v4
  v8 = mul.i64 v7, v6
  v9 = xor.i64 v8, v5
  v10 = add.i64 v9, v7
  v11 = mul.i64 v10, v2
  v12 = add.i64 v11, v3
  v13 = xor.i64 v12, v4
  v14 = add.i64 v13, v5
  v15 = add.i64 v14, v6
  v16 = add.i64 v15, v7
  v17 = add.i64 v16, v8
  v18 = add.i64 v17, v9
  v19 = add.i64 v18, v10
  v20 = add.i64 v19, v11
  v21 = iconst.i64 0
  v22 = and.i64 v20, v21
  ret v22
fn @sums
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 7
  jmp b1(v1, v1, v1, v1, v1, v1, v1, v1)
b1(v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64, v10: i64, v11: i64):
  v12 = icmp.ult v4, v0
  br v12, b2, b5
b2:
  v13 = and.i64 v4, v3
  v14 = icmp.eq v13, v1
  br v14, b3, b4(v5)
b3: cold
  v15 = call.i64 @mix(v4) : (i64) -> i64
  v16 = add.i64 v5, v15
  jmp b4(v16)
b4(v17: i64):
  v18 = add.i64 v17, v4
  v19 = add.i64 v6, v18
  v20 = add.i64 v7, v19
  v21 = add.i64 v8, v20
  v22 = add.i64 v9, v21
  v23 = add.i64 v10, v22
  v24 = add.i64 v11, v23
  v25 = add.i64 v4, v2
  jmp b1(v25, v18, v19, v20, v21, v22, v23, v24)
b5:
  v26 = add.i64 v5, v6
  v27 = add.i64 v26, v7
  v28 = add.i64 v27, v8
  v29 = add.i64 v28, v9
  v30 = add.i64 v29, v10
  v31 = add.i64 v30, v11
  ret v31
)";
    let drv = M"(
#include <stdint.h>
int z8(int8_t);
int z16(int16_t);
int z64(int64_t);
int bit(int64_t);
int steps(int);
int64_t at16(int64_t *, int64_t);
int64_t sums(int64_t);
static int64_t model(int64_t n) {
    int64_t a[7] = {0};
    for (int64_t i = 0; i < n; i++) {
        int64_t s = a[0] + i;
        a[0] = s;
        for (int k = 1; k < 7; k++) {
            s = a[k] + s;
            a[k] = s;
        }
    }
    int64_t t = 0;
    for (int k = 0; k < 7; k++) {
        t += a[k];
    }
    return t;
}
int main(void) {
    int64_t t[6] = {1, 2, 3, 4, 5, 6};
    int ok = z8(0) == 2 && z8(-128) == 1 && z8(1) == 1 && z16(0) == 1 && z16(-32768) == 2 && z16(256) == 2;
    ok = ok && z64(0) == 1 && z64(INT64_MIN) == 2 && z64((int64_t)1 << 32) == 2;
    ok = ok && bit(INT64_MIN) == 1 && bit(16) == 4 && bit(15) == 2 && bit(0) == 2;
    ok = ok && steps(1) == 1 && steps(5) == 5 && at16(t, 0) == 2 && at16(t, 2) == 6;
    ok = ok && sums(0) == 0 && sums(1) == model(1) && sums(100) == model(100);
    return ok ? 0 : 1;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// The instructions that hold the most registers on x86-64 besides the homes, each with values that live
// past it in rax and rdx and a result a call later reads: an unsigned 64-bit division, checked product and
// high product, a narrow division and checked sum (their operands extended). They compile for x86-64 on
// every host (`end_inst` asserts each one's count against `need`) and run on the host.
@test
fn register_hungry_instructions_compile_and_run() {
    let lir = "lir ptr 8\nsym @id fn global\nsym @dv fn global\nsym @mo fn global\nsym @mh fn global\nsym @nr fn global\nfn @dv\n  sig (i64, i64, ptr) -> i64\nb0(v0: i64, v1: i64, v2: ptr):\n  v3 = load.i64 v2 align 3\n  v4 = udiv.i64 v0, v1\n  v5 = load.i64 v2+8 align 3\n  v6 = add.i64 v3, v5\n  v7 = call.i64 @id(v6) : (i64) -> i64\n  v8 = add.i64 v7, v4\n  ret v8\nfn @mo\n  sig (i64, i64, ptr) -> i64\nb0(v0: i64, v1: i64, v2: ptr):\n  v3 = load.i64 v2 align 3\n  v4, v5 = mulo.u.i64 v0, v1\n  v6 = zext.i64 v5\n  v7 = load.i64 v2+8 align 3\n  v8 = add.i64 v3, v7\n  v9 = call.i64 @id(v8) : (i64) -> i64\n  v10 = add.i64 v9, v4\n  v11 = add.i64 v10, v6\n  ret v11\nfn @mh\n  sig (i64, i64, ptr) -> i64\nb0(v0: i64, v1: i64, v2: ptr):\n  v3 = load.i64 v2 align 3\n  v4 = mulhu.i64 v0, v1\n  v5 = load.i64 v2+8 align 3\n  v6 = add.i64 v3, v5\n  v7 = call.i64 @id(v6) : (i64) -> i64\n  v8 = add.i64 v7, v4\n  ret v8\nfn @nr\n  sig (i64, i64, ptr) -> i64\nb0(v0: i64, v1: i64, v2: ptr):\n  v3 = load.i64 v2 align 3\n  v4 = trunc.i8 v0\n  v5 = trunc.i8 v1\n  v6 = sdiv.i8 v4, v5\n  v7, v8 = addo.s.i8 v4, v5\n  v9 = sext.i64 v6\n  v10 = sext.i64 v7\n  v11 = zext.i64 v8\n  v12 = load.i64 v2+8 align 3\n  v13 = add.i64 v3, v12\n  v14 = call.i64 @id(v13) : (i64) -> i64\n  v15 = add.i64 v14, v9\n  v16 = add.i64 v15, v10\n  v17 = add.i64 v16, v11\n  ret v17\n";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the System V object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Microsoft x64 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t id(int64_t x) { return x; }\nuint64_t dv(uint64_t, uint64_t, const int64_t *);\nuint64_t mo(uint64_t, uint64_t, const int64_t *);\nuint64_t mh(uint64_t, uint64_t, const int64_t *);\nint64_t nr(int64_t, int64_t, const int64_t *);\nstatic int64_t n(int8_t a, int8_t b) { int8_t s = (int8_t)(uint8_t)((uint8_t)a + (uint8_t)b); return 3 + a / b + s + (a + b != s); }\nint main(void) {\n  const int64_t m[2] = {1, 2};\n  unsigned __int128 p = (unsigned __int128)UINT64_MAX * 3;\n  if (dv(1000, 7, m) != 3 + 1000 / 7 || mh(UINT64_MAX, 3, m) != 3 + (uint64_t)(p >> 64)) return 1;\n  if (mo(UINT64_MAX, 3, m) != 3 + (uint64_t)p + 1 || mo(6, 7, m) != 3 + 42) return 2;\n  if (nr(100, 7, m) != n(100, 7) || nr(100, 60, m) != n(100, 60) || nr(-100, -60, m) != n(-100, -60)) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A leaf with more long-lived values than x0..x15 hold beside its instructions' registers: the first
// instruction while the parameters arrive in x0..x7, a select of a folded comparison with constant
// operands, values that live past both into a join. Its homes leave each instruction what `a64gen`'s
// `need` counts, which `end_inst` asserts. It compiles for arm64 on every host and runs on the host.
@test
fn a_leafs_homes_leave_each_instruction_its_registers() {
    let lir = "lir ptr 8\nsym @hungry fn global\nfn @hungry\n  sig (ptr, i64, i64, i64, i64, i64, i64, i64) -> i64\nb0(v0: ptr, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64):\n  v8 = load.i32 v0+64 align 2\n  v9 = iconst.i32 0\n  v10 = iconst.ptr 0\n  v11 = icmp.ne v8, v9\n  v12 = select.ptr v11, v10, v0\n  v13 = load.i64 v0 align 3\n  v14 = load.i64 v0+8 align 3\n  v15 = load.i64 v0+16 align 3\n  br v11, b1, b2\nb1:\n  v16 = add.i64 v1, v2\n  jmp b3(v16)\nb2:\n  v17 = load.i64 v12+24 align 3\n  jmp b3(v17)\nb3(v18: i64):\n  v19 = add.i64 v18, v3\n  v20 = add.i64 v19, v4\n  v21 = add.i64 v20, v5\n  v22 = add.i64 v21, v6\n  v23 = add.i64 v22, v7\n  v24 = add.i64 v23, v13\n  v25 = add.i64 v24, v14\n  v26 = add.i64 v25, v15\n  v27 = add.i64 v26, v1\n  v28 = add.i64 v27, v2\n  ret v28\n";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    assert(object_of(lir, tgt::axis_index("macos", false), a64, 0, &mut obj), "the macOS object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t hungry(const int64_t *, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);\nint main(void) {\n  int64_t m[9] = {10, 20, 30, 40, 0, 0, 0, 0, 0};\n  if (hungry(m, 1, 2, 3, 4, 5, 6, 7) != 40 + 3 + 4 + 5 + 6 + 7 + 60 + 1 + 2) return 1;\n  m[8] = 1;\n  if (hungry(m, 1, 2, 3, 4, 5, 6, 7) != 3 + 3 + 4 + 5 + 6 + 7 + 60 + 1 + 2) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// More values live through a loop than the register homes hold, and a call on one path of each iteration:
// the values without a home take registers over the loop's blocks that do not call (`Live::spans`),
// loaded on the edge out of the call's block, and each keeps its stack home. The loop's sum follows the
// C driver's; the function compiles for every native target.
@test
fn values_past_the_homes_hold_registers_between_calls() {
    let n: u32 = 24;
    let mut lir = String::from(
        "lir ptr 8\nsym @bump fn global\nsym @segs fn global\nfn @segs\n  sig (ptr, i64) -> i64\nb0(v0: ptr, v1: i64):\n",
    );
    for k in 0..n {
        lir.push_str(format("  v{} = load.i64 v0+{} align 3\n", 2 + k, 8 * k).as_str());
    }
    let z = 2 + n;
    lir.push_str(
        format(
            "  v{} = iconst.i64 0\n  v{} = iconst.i64 1\n  v{} = iconst.i64 7\n  jmp b1(v{}, v{})\n",
            z,
            z + 1,
            z + 2,
            z,
            z,
        ).as_str(),
    );
    let i = z + 3;
    let acc = z + 4;
    lir.push_str(
        format("b1(v{}: i64, v{}: i64):\n  v{} = icmp.ult v{}, v1\n  br v{}, b2, b5\n", i, acc, z + 5, i, z + 5).as_str(),
    );
    lir.push_str(
        format(
            "b2:\n  v{} = and.i64 v{}, v{}\n  v{} = icmp.eq v{}, v{}\n  br v{}, b3, b4(v{})\n",
            z + 6,
            i,
            z + 2,
            z + 7,
            z + 6,
            z,
            z + 7,
            acc,
        ).as_str(),
    );
    lir.push_str(format("b3:\n  v{} = call.i64 @bump(v{}) : (i64) -> i64\n  jmp b4(v{})\n", z + 8, acc, z + 8).as_str());
    let mut cur = z + 9;
    lir.push_str(format("b4(v{}: i64):\n", cur).as_str());
    for k in 0..n {
        lir.push_str(format("  v{} = add.i64 v{}, v{}\n", cur + 1, cur, 2 + k).as_str());
        cur += 1;
    }
    lir.push_str(
        format("  v{} = add.i64 v{}, v{}\n  jmp b1(v{}, v{})\nb5:\n", cur + 1, i, z + 1, cur + 1, cur).as_str(),
    );
    cur += 1;
    let mut last = acc;
    for k in 0..n {
        lir.push_str(format("  v{} = add.i64 v{}, v{}\n", cur + 1, last, 2 + k).as_str());
        cur += 1;
        last = cur;
    }
    lir.push_str(format("  ret v{}\n", last).as_str());
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(&lir, tgt::axis_index("macos", false), a64, 0, &mut obj), "the macOS arm64 object");
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(&lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    assert(object_of(&lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    // arm64: the 24 values live across the call; 10 hold x19..x28, and the others hold x9..x15 and the
    // argument registers in the blocks that do not call, so the sums read few of them from the stack
    // (`ldr x, [sp, #n]`: F94003E0 under the offset and the register).
    let mut loads: u32 = 0;
    let mut at: usize = 0;
    while at + 4 <= obj.len() {
        let w = obj[at] as u32 | obj[at + 1] as u32 << 8 | obj[at + 2] as u32 << 16 | obj[at + 3] as u32 << 24;
        loads += ((w & 0xFFC003E0) == 0xF94003E0) as u32;
        at += 4;
    }
    assert(loads <= 26, format("{} stack loads", loads).as_str());
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nuint64_t segs(const uint64_t *, uint64_t);\nuint64_t bump(uint64_t x) { return x * 3 + 1; }\nint main(void) {\n  uint64_t a[24], s = 0, acc = 0;\n  for (int k = 0; k < 24; k++) { a[k] = (uint64_t)k * 1000003 + 1; s += a[k]; }\n  for (uint64_t i = 0; i < 37; i++) { if ((i & 7) == 0) acc = bump(acc); acc += s; }\n  if (segs(a, 37) != acc + s) return 1;\n  if (segs(a, 0) != s) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(&lir, drv), 0);
}

// A loop whose latch ends in a branch and passes its own parameter back to the header's (a value an arm of
// the body may change): the latch's parameter shares the header parameter's register (`Live::assign`),
// so neither the edge into the latch that passes the value on nor the edge back moves it. The one register
// move left on arm64 is the result's into x0.
@test
fn a_branch_latch_shares_the_header_parameters_register() {
    let lir = "lir ptr 8\nsym @drain fn global\nfn @drain\n  sig (ptr, i64, i64) -> i64\nb0(v0: ptr, v1: i64, v2: i64):\n  v3 = iconst.i64 0\n  v4 = iconst.i64 1\n  jmp b1(v3, v2)\nb1(v5: i64, v6: i64):\n  v7 = ptradd v0, v5 * 8\n  v8 = load.i64 v7 align 3\n  v9 = icmp.eq v8, v3\n  br v9, b3(v6), b2\nb2:\n  v10 = sub.i64 v6, v4\n  jmp b3(v10)\nb3(v11: i64):\n  v12 = add.i64 v5, v4\n  v13 = icmp.ult v12, v1\n  br v13, b1(v12, v11), b4(v11)\nb4(v14: i64):\n  ret v14\n";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    // `mov xd, xm`.
    assert(elf_text_count(&obj, 0xFFE0FFE0, 0xAA0003E0) <= 1, "the loop moves its value between registers");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t drain(const int64_t *, int64_t, int64_t);\nint main(void) {\n  int64_t a[6] = {1, 0, 2, 3, 0, 4};\n  if (drain(a, 6, 10) != 6) return 1;\n  if (drain(a, 1, 10) != 9) return 2;\n  if (drain(a + 1, 1, 10) != 10) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A value whose one use is the next instruction, a zero extension with a register home (it lives past
// its block): the value is made in that home (`next_reg`), so the extension copies nothing from another
// register. On arm64 no `mov wd, wm` between two registers is left.
@test
fn a_conversions_operand_is_made_in_its_home() {
    let lir = "lir ptr 8\nsym @widen fn global\nfn @widen\n  sig (ptr, i64) -> i64\nb0(v0: ptr, v1: i64):\n  v2 = load.i32 v0 align 2\n  v3 = load.i32 v0+4 align 2\n  v4 = mul.i32 v2, v3\n  v5 = zext.i64 v4\n  v6 = icmp.ult v5, v1\n  br v6, b1, b2\nb1:\n  v7 = add.i64 v5, v1\n  jmp b3(v7)\nb2:\n  v8 = sub.i64 v5, v1\n  jmp b3(v8)\nb3(v9: i64):\n  v10 = add.i64 v9, v5\n  ret v10\n";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    let (off, size) = elf_text(&obj);
    let mut copies: u32 = 0;
    for k in 0..size / 4 {
        let w = le_at(&obj, off + k * 4, 4) as u32;
        // `mov wd, wm` with two registers.
        copies += ((w & 0xFFE0FFE0) == 0x2A0003E0 && (w >> 16 & 31) != (w & 31)) as u32;
    }
    assert_eq(copies, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t widen(const uint32_t *, int64_t);\nint main(void) {\n  uint32_t a[2] = {70000, 70000};\n  uint32_t b[2] = {3, 5};\n  /* 70000 * 70000 wraps to 605032704 in 32 bits. */\n  if (widen(a, 1) != 605032704 - 1 + 605032704) return 1;\n  if (widen(b, 100) != 15 + 100 + 15) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A rare block's call whose result a later join reads, in a body with more long-lived values than
// register homes: the result holds a register over those blocks (`Live::spans`), which it takes at its
// call. The registers saved around a rare call (`save_scratch`) come back after it, so a register that
// held the result from the block's start would come back over it.
@test
fn a_rare_calls_result_takes_its_register_at_the_call() {
    let n: u32 = 13;
    let mut lir = String::from(
        "lir ptr 8\nsym @bump fn global\nsym @late fn global\nfn @late\n  sig (ptr, i64) -> i64\nb0(v0: ptr, v1: i64):\n  v2 = call.i64 @bump(v1) : (i64) -> i64\n",
    );
    for k in 0..n {
        lir.push_str(format("  v{} = load.i64 v0+{} align 3\n", 3 + k, 8 * k).as_str());
    }
    let z = 3 + n;
    lir.push_str(
        format(
            "  v{} = iconst.i64 0\n  v{} = iconst.i64 2\n  v{} = icmp.ult v1, v{}\n  br v{}, b1, b4(v2)\n",
            z,
            z + 1,
            z + 2,
            z + 1,
            z + 2,
        ).as_str(),
    );
    lir.push_str(
        format(
            "b1: unlikely\n  v{} = call.i64 @bump(v2) : (i64) -> i64\n  v{} = call.i64 @bump(v{}) : (i64) -> i64\n  v{} = icmp.eq v1, v{}\n  br v{}, b2, b3(v{})\n",
            z + 3,
            z + 4,
            z + 3,
            z + 5,
            z,
            z + 5,
            z + 4,
        ).as_str(),
    );
    lir.push_str(format("b2:\n  v{} = add.i64 v{}, v{}\n  jmp b3(v{})\n", z + 6, z + 4, z + 1, z + 6).as_str());
    // A join reads the first call's result: no block before it leaves that in a register.
    lir.push_str(
        format("b3(v{}: i64):\n  v{} = add.i64 v{}, v{}\n  jmp b4(v{})\n", z + 7, z + 8, z + 3, z + 7, z + 8).as_str(),
    );
    let mut cur = z + 9;
    lir.push_str(format("b4(v{}: i64):\n", cur).as_str());
    for k in 0..n {
        lir.push_str(format("  v{} = add.i64 v{}, v{}\n", cur + 1, cur, 3 + k).as_str());
        cur += 1;
    }
    // The pointer and the count live to the end too.
    lir.push_str(
        format(
            "  v{} = load.i64 v0 align 3\n  v{} = add.i64 v{}, v{}\n  v{} = add.i64 v{}, v1\n  ret v{}\n",
            cur + 1,
            cur + 2,
            cur,
            cur + 1,
            cur + 3,
            cur + 2,
            cur + 3,
        ).as_str(),
    );
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(&lir, tgt::axis_index("macos", false), a64, 0, &mut obj), "the macOS arm64 object");
    assert(object_of(&lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(&lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nuint64_t late(const uint64_t *, uint64_t);\nuint64_t bump(uint64_t x) { return x * 3 + 1; }\nint main(void) {\n  uint64_t a[13], s = 0;\n  for (int k = 0; k < 13; k++) { a[k] = (uint64_t)k * 1000003 + 1; s += a[k]; }\n  s += a[0];\n  /* bump: 0, 1, 4, 13, 40. */\n  if (late(a, 0) != 4 + 13 + 2 + s) return 1;\n  if (late(a, 1) != 13 + 40 + s + 1) return 2;\n  if (late(a, 5) != 16 + s + 5) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(&lir, drv), 0);
}

// A loop's count-down made in the header, read by nothing else and passed back from the latch, with a
// rare call it lives across: it is made in its header parameter's register (`Live::assign`), so the
// edge back moves nothing. On arm64 the count stays in x2, where it arrives: no move writes x2. The rare
// block runs when the count's low three bits are 0.
@test
fn a_step_in_the_header_takes_its_parameters_register() {
    let lir = "lir ptr 8\nsym @bump fn global\nsym @ticks fn global\nfn @ticks\n  sig (ptr, i64, i32) -> i64\nb0(v0: ptr, v1: i64, v2: i32):\n  v3 = iconst.i64 0\n  v4 = iconst.i32 1\n  v5 = iconst.i32 7\n  v6 = iconst.i32 0\n  v7 = iconst.i64 1\n  jmp b1(v3, v3, v2)\nb1(v8: i64, v9: i64, v10: i32):\n  v11 = sub.i32 v10, v4\n  v12 = and.i32 v11, v5\n  v13 = icmp.eq v12, v6\n  br v13, b2, b3\nb2: unlikely\n  v14 = call.i64 @bump(v9) : (i64) -> i64\n  jmp b3\nb3:\n  v15 = ptradd v0, v8 * 8\n  v16 = load.i64 v15 align 3\n  v17 = add.i64 v9, v16\n  v18 = add.i64 v8, v7\n  v19 = icmp.ult v18, v1\n  br v19, b1(v18, v17, v11), b4\nb4:\n  ret v17\n";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    let (off, size) = elf_text(&obj);
    let mut copies: u32 = 0;
    for k in 0..size / 4 {
        let w = le_at(&obj, off + k * 4, 4) as u32;
        // `mov xd, xm` into x2, the count's register.
        copies += ((w & 0xFFE0FFFF) == 0xAA0003E2) as u32;
    }
    assert_eq(copies, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t ticks(const int64_t *, int64_t, int32_t);\nstatic int calls;\nint64_t bump(int64_t x) { calls++; return x; }\nint main(void) {\n  int64_t a[16], s = 0;\n  for (int k = 0; k < 16; k++) { a[k] = k * 1000003 + 1; s += a[k]; }\n  /* The count runs 19 down to 4: 16 and 8 call. */\n  if (ticks(a, 16, 20) != s || calls != 2) return 1;\n  if (ticks(a, 1, 9) != a[0] || calls != 3) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A sum or difference with a constant of 12 bits shifted left by 12 (arm64's second immediate form):
// one instruction, no constant built in a register (no `movz wd, #imm, lsl #16`).
@test
fn a_shifted_immediate_adds_in_one_instruction() {
    let lir = "lir ptr 8\nsym @steps fn global\nfn @steps\n  sig (i32, i64) -> i64\nb0(v0: i32, v1: i64):\n  v2 = iconst.i32 2097152\n  v3 = sub.i32 v0, v2\n  v4 = iconst.i64 16773120\n  v5 = add.i64 v1, v4\n  v6 = zext.i64 v3\n  v7 = add.i64 v5, v6\n  ret v7\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Linux x86-64 object",
    );
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the Linux arm64 object",
    );
    // `movz wd, #imm16, lsl #16` and its 64-bit form.
    assert_eq(elf_text_count(&obj, 0x7FE00000, 0x52A00000), 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t steps(int32_t, int64_t);\nint main(void) {\n  if (steps(2097152 + 5, 1) != 1 + 16773120 + 5) return 1;\n  /* 3 - 2097152 wraps in 32 bits and extends with zeros. */\n  if (steps(3, 0) != 16773120 + (int64_t)(uint32_t)(3 - 2097152)) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A truncation to 8 bits that two comparisons read alone: arm64 makes it extended once
// (`Live.xtrunc`), so one `uxtb` serves both. A sum of 8 bits compared in one block and extended in a
// later one that another path reaches: the comparison's extension stays out of the sum's register (its
// range does not end in that block), and the later block extends it itself.
@test
fn narrow_values_extend_once_where_every_reader_follows() {
    let lir = "lir ptr 8\nsym @pick fn global\nsym @paths fn global\nfn @pick\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = trunc.i8 v0\n  v3 = iconst.i8 3\n  v4 = icmp.eq v2, v3\n  br v4, b1, b2\nb1:\n  ret v1\nb2:\n  v5 = iconst.i8 200\n  v6 = icmp.ugt v2, v5\n  br v6, b3, b4\nb3:\n  v7 = add.i64 v1, v1\n  ret v7\nb4:\n  v8 = iconst.i64 0\n  ret v8\nfn @paths\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = trunc.i8 v0\n  v4 = trunc.i8 v1\n  v5 = add.i8 v3, v4\n  v6 = iconst.i64 0\n  v7 = icmp.eq v2, v6\n  br v7, b1, b2\nb1:\n  v8 = iconst.i8 5\n  v9 = icmp.ugt v5, v8\n  br v9, b3, b2\nb2:\n  v10 = zext.i64 v5\n  ret v10\nb3:\n  ret v6\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Linux x86-64 object",
    );
    let one = "lir ptr 8\nsym @pick fn global\nfn @pick\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = trunc.i8 v0\n  v3 = iconst.i8 3\n  v4 = icmp.eq v2, v3\n  br v4, b1, b2\nb1:\n  ret v1\nb2:\n  v5 = iconst.i8 200\n  v6 = icmp.ugt v2, v5\n  br v6, b3, b4\nb3:\n  v7 = add.i64 v1, v1\n  ret v7\nb4:\n  v8 = iconst.i64 0\n  ret v8\n";
    assert(
        object_of(one, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the Linux arm64 object",
    );
    // `uxtb wd, wn`.
    assert_eq(elf_text_count(&obj, 0xFFFFFC00, 0x53001C00), 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t pick(int64_t, int64_t);\nint64_t paths(int64_t, int64_t, int64_t);\nint main(void) {\n  if (pick(3 + 256 * 5, 9) != 9 || pick(201, 9) != 18 || pick(201 + 256, 9) != 18 || pick(7, 9) != 0) return 1;\n  /* 255 + 2 is 1 in 8 bits, on the path that skips the comparison and on the one through it. */\n  if (paths(255, 2, 1) != 1 || paths(255, 2, 0) != 1) return 2;\n  if (paths(10, 0, 0) != 0 || paths(4, 1, 0) != 5) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A loop whose exit edge moves two values (the block after it has its homes from an edge that skips the
// loop) and whose edge back moves none: the exit's moves run on the exit's path, not before the branch on
// every iteration (`place::Core::colder`), and the conditional branch is the edge back's. On arm64 a
// conditional branch goes back, and no register move stands right before it.
@test
fn a_loop_exits_moves_stay_off_the_edge_back() {
    let lir = "lir ptr 8\nsym @last fn global\nfn @last\n  sig (ptr, i64) -> i64\nb0(v0: ptr, v1: i64):\n  v2 = iconst.i64 0\n  v3 = iconst.i64 1\n  v4 = icmp.eq v1, v2\n  br v4, b2(v1, v3), b1(v2, v2)\nb1(v5: i64, v6: i64):\n  v7 = ptradd v0, v5 * 8\n  v8 = load.i64 v7 align 3\n  v9 = add.i64 v6, v8\n  v10 = add.i64 v5, v3\n  v11 = icmp.ult v10, v1\n  br v11, b1(v10, v9), b2(v8, v9)\nb2(v12: i64, v13: i64):\n  v14 = mul.i64 v12, v13\n  ret v14\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Linux x86-64 object",
    );
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the Linux arm64 object",
    );
    let (off, size) = elf_text(&obj);
    let mut back: u32 = 0;
    for k in 1..size / 4 {
        let w = le_at(&obj, off + k * 4, 4) as u32;
        // `b.cond` with a negative offset.
        if (w & 0xFF800010) == 0x54800000 {
            back += 1;
            let p = le_at(&obj, off + (k - 1) * 4, 4) as u32;
            assert((p & 0xFFE0FFE0) != 0xAA0003E0, "a move before the branch back");
        }
    }
    assert_eq(back, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t last(const int64_t *, int64_t);\nint main(void) {\n  int64_t a[5] = {3, 1, 4, 1, 5};\n  if (last(a, 5) != 5 * 14 || last(a, 1) != 3 * 3 || last(a, 0) != 0) return 1;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A vector join that a store writes to memory: the join's parameter takes an xmm register home on x86-64,
// and the store writes that register, as it does an xmm-held vector of any other home. A loop's vector
// sum that a reduction after the loop reads lane by lane in memory: it takes no register of the loop's
// parameter as its home, but a slot. They compile for x86-64 on every host and run on the host.
@test
fn a_stored_vector_join_runs() {
    let lir = M"(lir ptr 8
sym @pick fn global
sym @vsum fn global
fn @pick
  sig (i8, ptr) -> void
b0(v0: i8, v1: ptr):
  br v0, b1, b2
b1:
  v2 = load.v4f32 v1 align 2
  jmp b3(v2)
b2:
  v3 = load.v4f32 v1+16 align 2
  jmp b3(v3)
b3(v4: v4f32):
  store v4, v1+32 align 2
  ret
fn @vsum
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = wconst.v2i64 0x0, 0x0
  v3 = iconst.i64 0
  v4 = iconst.i64 2
  jmp b1(v3, v2)
b1(v5: i64, v6: v2i64):
  v7 = ptradd v0, v5 * 8
  v8 = load.v2i64 v7 align 3
  v9 = add.v2i64 v6, v8
  v10 = add.i64 v5, v4
  v11 = icmp.ult v10, v1
  br v11, b1(v10, v9), b2
b2:
  v12 = vop.reduce_add.i64 (v9)
  ret v12
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the System V object");
    obj.truncate(0);
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Microsoft x64 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nvoid pick(signed char, float *);\nint64_t vsum(const int64_t *, int64_t);\nint main(void) {\n  float a[12] = {1, 2, 3, 4, 5, 6, 7, 8, 0, 0, 0, 0};\n  pick(1, a);\n  if (a[8] != 1 || a[11] != 4) return 1;\n  pick(0, a);\n  if (a[8] != 5 || a[11] != 8) return 2;\n  const int64_t q[6] = {1, 2, 3, 4, 5, -6};\n  if (vsum(q, 6) != 9 || vsum(q, 2) != 3) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// Sibling calls (`Package.tail`): a call whose result its block returns at once jumps to its callee after
// the caller's epilogue, so mutual recursion ten million deep runs in a constant stack; through a pointer
// too, after a call that keeps a value in a callee-saved register, which the epilogue restores, and before
// a block that returns at the body's end, which keeps the epilogue. They compile for x86-64 on every host.
@test
fn sibling_calls_run_in_a_constant_stack() {
    let lir = M"(lir ptr 8
sym @g fn global noinline
sym @even fn global
sym @odd fn global
sym @apply fn global
sym @framed fn global
sym @pick fn global
fn @g
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = mul.i64 v0, v1
  ret v2
fn @even
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  v3 = iconst.i64 1
  ret v3
b2:
  v4 = iconst.i64 1
  v5 = sub.i64 v0, v4
  v6 = call.i64 @odd(v5) : (i64) -> i64
  ret v6
fn @odd
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  ret v1
b2:
  v3 = iconst.i64 1
  v4 = sub.i64 v0, v3
  v5 = call.i64 @even(v4) : (i64) -> i64
  ret v5
fn @apply
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = call.ind.i64 v0(v1) : (i64) -> i64
  ret v2
fn @framed
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @g(v0, v0) : (i64, i64) -> i64
  v2 = add.i64 v1, v0
  v3 = call.i64 @g(v2, v1) : (i64, i64) -> i64
  ret v3
fn @pick
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 10
  v2 = icmp.sgt v0, v1
  br v2, b2, b1
b1:
  v3 = iconst.i64 2
  v4 = call.i64 @g(v0, v3) : (i64, i64) -> i64
  ret v4
b2:
  ret v0
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, TAIL, &mut obj), "the System V object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, TAIL, &mut obj), "the Microsoft x64 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t even(int64_t);
int64_t odd(int64_t);
int64_t apply(int64_t (*)(int64_t), int64_t);
int64_t framed(int64_t);
int64_t pick(int64_t);
static int64_t neg(int64_t x) { return -x; }
int main(void) {
  if (even(10000000) != 1 || odd(10000001) != 1 || even(7) != 0) return 1;
  if (apply(neg, 5) != -5) return 2;
  if (framed(3) != 108) return 3;
  if (pick(4) != 8 || pick(11) != 11) return 4;
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, TAIL), 0);
}

// Switches: dense ones (a jump table; from 0, of 8 and 64 bits, the value's register its index), a sparse
// one, a wide one whose value less the lowest case does not fit 32 bits, and one that drives a loop.
@test
fn switches_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @dense fn global
sym @sparse fn global
sym @wide fn global
sym @machine fn global
sym @from0 fn global
sym @byte0 fn global
fn @from0
  sig (i64) -> i32
b0(v0: i64):
  switch v0 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b1, 4 -> b4] else b5
b1:
  v1 = iconst.i32 10
  ret v1
b2:
  v2 = iconst.i32 20
  ret v2
b3:
  v3 = iconst.i32 30
  ret v3
b4:
  v4 = iconst.i32 40
  ret v4
b5:
  v5 = iconst.i32 -1
  ret v5
fn @byte0
  sig (i8) -> i32
b0(v0: i8):
  switch v0 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4] else b5
b1:
  v1 = iconst.i32 1
  ret v1
b2:
  v2 = iconst.i32 2
  ret v2
b3:
  v3 = iconst.i32 3
  ret v3
b4:
  v4 = iconst.i32 4
  ret v4
b5:
  v5 = iconst.i32 -1
  ret v5
fn @dense
  sig (i32) -> i32
b0(v0: i32):
  switch v0 [2 -> b1, 3 -> b2, 4 -> b3, 5 -> b2, 7 -> b4(v0), 8 -> b1] else b5
b1:
  v1 = iconst.i32 10
  ret v1
b2:
  v2 = iconst.i32 20
  ret v2
b3:
  v3 = iconst.i32 30
  ret v3
b4(v4: i32):
  v5 = iconst.i32 100
  v6 = add.i32 v4, v5
  ret v6
b5:
  v7 = iconst.i32 -1
  ret v7
fn @sparse
  sig (i64) -> i32
b0(v0: i64):
  switch v0 [0 -> b1, 1000 -> b2, -5 -> b3, 1099511627776 -> b2] else b4
b1:
  v1 = iconst.i32 1
  ret v1
b2:
  v2 = iconst.i32 2
  ret v2
b3:
  v3 = iconst.i32 3
  ret v3
b4:
  v4 = iconst.i32 4
  ret v4
fn @wide
  sig (i64) -> i32
b0(v0: i64):
  switch v0 [10 -> b1, 11 -> b2, 12 -> b1, 13 -> b2, 15 -> b1] else b3
b1:
  v1 = iconst.i32 1
  ret v1
b2:
  v2 = iconst.i32 2
  ret v2
b3:
  v3 = iconst.i32 3
  ret v3
fn @machine
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = iconst.i32 10
  v5 = iconst.i32 100
  jmp b1(v1, v0)
b1(v6: i32, v7: i32):
  switch v7 [0 -> b2(v6), 1 -> b3, 2 -> b4, 3 -> b5] else b6
b2(v8: i32):
  ret v8
b3:
  v9 = add.i32 v6, v2
  jmp b1(v9, v3)
b4:
  v10 = add.i32 v6, v4
  jmp b1(v10, v1)
b5:
  v11 = add.i32 v6, v5
  jmp b1(v11, v2)
b6:
  v12 = iconst.i32 -1
  ret v12
)";
    // x86-64: each jump table is offsets from its start in the read-only data, each entry relocated through
    // the code's section symbol (a global function symbol there would need a dynamic relocation in a shared
    // object).
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let (n, secs) = elf_rodata_rels(&obj);
    assert(n >= 6 && secs == n, "the tables' entries");
    let drv = "#include <stdint.h>\nint dense(int);\nint sparse(int64_t);\nint wide(int64_t);\nint machine(int);\nint from0(int64_t);\nint byte0(uint8_t);\nint main(void) {\n  int f[6] = {10, 20, 30, 10, 40, -1};\n  for (int i = 0; i < 6; i++) if (from0(i) != f[i]) return 7;\n  if (from0(-1) != -1 || from0((int64_t)1 << 32) != -1) return 8;\n  for (int i = 0; i < 256; i++) if (byte0((uint8_t)i) != (i < 4 ? i + 1 : -1)) return 9;\n  int d[10] = {-1, -1, 10, 20, 30, 20, -1, 107, 10, -1};\n  for (int i = 0; i < 10; i++) if (dense(i) != d[i]) return 1;\n  if (dense(-2) != -1 || dense(1 << 30) != -1) return 2;\n  if (sparse(0) != 1 || sparse(1000) != 2 || sparse(-5) != 3 || sparse((int64_t)1 << 40) != 2 || sparse(5) != 4) return 3;\n  int w[7] = {3, 1, 2, 1, 2, 3, 1};\n  for (int i = 0; i < 7; i++) if (wide(9 + i) != w[i]) return 4;\n  if (wide(((int64_t)1 << 33) + 10) != 3 || wide(-1) != 3) return 5;\n  if (machine(3) != 111 || machine(0) != 0 || machine(9) != -1) return 6;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// x86-64 shrink-wrapping of a call outside rare blocks: the entry tests and returns without a frame, and
// the frame's set-up runs before the call's block alone (in place, not in a stub, which jumps to the
// block). The block the call's block alone reaches comes after it. A value that lives across the call is
// saved around it, the frame still on the call's path; three of them cost more than a frame at the entry
// (`Live::frame_pays`), which keeps it.
@test
fn a_warm_call_sets_the_frame_up_in_its_block_alone() {
    let lir = M"(lir ptr 8
sym @half fn global
sym @leaf fn global
fn @half
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b2, b1
b1:
  v3 = call.i64 @leaf(v0) : (i64) -> i64
  v4 = icmp.eq v3, v1
  br v4, b2, b3
b2:
  ret v1
b3:
  v5 = add.i64 v3, v3
  ret v5
fn @leaf
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = lshr.i64 v0, v1
  ret v2
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // `half` starts with `test rdi, rdi`, not a push or `sub rsp`.
    let (off, _) = elf_text(&obj);
    assert(obj[off] == 0x48 && obj[off + 1] == 0x85 && obj[off + 2] == 0xFF, "no frame before the test");
    // `push rbp; mov rbp, rsp`, not followed by a jump (a stub's).
    let pro: [u8; 4] = [0x55, 0x48, 0x89, 0xE5];
    assert(holds(&obj, pro[0..4]), "the prologue");
    let mut stub = false;
    for k in 0..obj.len() - 4 {
        stub = stub || obj[k] == 0x55 && obj[k + 1] == 0x48 && obj[k + 2] == 0x89 && obj[k + 3] == 0xE5 && (obj[k + 4] == 0xE9 || obj[k + 4] == 0xEB);
    }
    assert(!stub, "the prologue in place");
    let kept = M"(lir ptr 8
sym @keep fn global
sym @leaf fn global ext
fn @keep
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b2, b1
b1:
  v3 = call.i64 @leaf(v0) : (i64) -> i64
  v4 = add.i64 v3, v0
  ret v4
b2:
  ret v1
)";
    let mut ko = Vector::<u8>::new();
    assert(
        object_of(kept, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut ko),
        "the kept object",
    );
    let (ko0, _) = elf_text(&ko);
    assert(ko[ko0] == 0x48 && ko[ko0 + 1] == 0x85 && ko[ko0 + 2] == 0xFF, "no frame before the test, one value saved");
    let many = M"(lir ptr 8
sym @many fn global
sym @leaf fn global ext
fn @many
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = icmp.eq v0, v3
  br v4, b2, b1
b1:
  v5 = call.i64 @leaf(v0) : (i64) -> i64
  v6 = add.i64 v5, v0
  v7 = add.i64 v6, v1
  v8 = add.i64 v7, v2
  ret v8
b2:
  ret v3
)";
    let mut mo = Vector::<u8>::new();
    assert(
        object_of(many, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut mo),
        "the object of three values",
    );
    let (mo0, _) = elf_text(&mo);
    assert(!(mo[mo0] == 0x48 && mo[mo0 + 1] == 0x85), "the frame first");
    let drv = "#include <stdint.h>\nint64_t half(int64_t);\nint main(void) {\n  if (half(0) != 0 || half(1) != 0 || half(10) != 10 || half(-4) != -4) return 1;\n  return 0;\n}\n";
    if cli::has_cc() && tgt::host_isa() == tgt::axis_index("x86_64", true) {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A call outside rare blocks sets the frame up on its path on arm64 too: the entry tests the parameter in
// the register it arrived in and returns with no frame (its first word is no `stp` that moves sp), and a
// value that lives across the call holds a callee-saved register on the call's path, which the frame's
// setup saves. Of five such values, three hold callee-saved registers there, and two stay in the registers
// they arrived in (x2 and x3) up to the call, which saves them around itself with one `stp`. The call's
// argument is still in x0, the register the edge's move read: no move brings it back. The functions give
// the C results on the host.
@test
fn a_call_outside_rare_blocks_sets_the_frame_up_on_its_path() {
    let one = M"(lir ptr 8
sym @keep fn global
sym @leaf fn global ext
fn @keep
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b2, b1
b1:
  v3 = call.i64 @leaf(v0) : (i64) -> i64
  v4 = add.i64 v3, v0
  ret v4
b2:
  ret v1
)";
    let five = M"(lir ptr 8
sym @five fn global
sym @leaf fn global ext
fn @five
  sig (i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64):
  v5 = iconst.i64 0
  v6 = icmp.eq v0, v5
  br v6, b2, b1
b1:
  v7 = call.i64 @leaf(v0) : (i64) -> i64
  v8 = add.i64 v7, v0
  v9 = add.i64 v8, v1
  v10 = add.i64 v9, v2
  v11 = add.i64 v10, v3
  v12 = add.i64 v11, v4
  ret v12
b2:
  ret v5
)";
    let a64 = tgt::axis_index("aarch64", true);
    let mut o1 = Vector::<u8>::new();
    assert(object_of(one, tgt::axis_index("linux", false), a64, 0, &mut o1), "the object of one value");
    let (t1, _) = elf_text(&o1);
    // `cbz` or `cbnz` of x0.
    assert((le_at(&o1, t1, 4) as u32 & 0x7E00001F) == 0x34000000, "the entry tests x0, with no frame");
    // `stp x20, x19, [sp, #-32]!`.
    assert(elf_text_count(&o1, 0xFFFFFFFF, 0xA9BE4FF4) == 1, "the frame on the call's path, with the value's register");
    // `mov x19, x0`, then `bl`: x0 still holds the argument, which no move brings back.
    let kept: [u8; 8] = [0xF3, 0x03, 0x00, 0xAA, 0, 0, 0, 0x94];
    assert(holds(&o1, kept[0..8]), "the argument stays in the register the value left");
    let mut o5 = Vector::<u8>::new();
    assert(object_of(five, tgt::axis_index("linux", false), a64, 0, &mut o5), "the object of five values");
    let (t5, _) = elf_text(&o5);
    assert((le_at(&o5, t5, 4) as u32 & 0x7E00001F) == 0x34000000, "the entry tests x0, with no frame, five values");
    // `stp x22, x21, [sp, #-48]!`.
    assert(elf_text_count(&o5, 0xFFFFFFFF, 0xA9BD57F6) == 1, "the frame on the call's path, five values");
    // `stp x2, x3, [sp]`.
    assert(elf_text_count(&o5, 0xFFFFFFFF, 0xA9000FE2) == 1, "two values saved from the registers they arrived in");
    // That `stp`, then `bl`: the saves write no register, so x0 still holds the argument.
    let kept5: [u8; 8] = [0xE2, 0x0F, 0x00, 0xA9, 0, 0, 0, 0x94];
    assert(holds(&o5, kept5[0..8]), "the argument stays in the register the value left, past the saves");
    let both = M"(lir ptr 8
sym @keep fn global
sym @five fn global
sym @leaf fn global ext
fn @keep
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b2, b1
b1:
  v3 = call.i64 @leaf(v0) : (i64) -> i64
  v4 = add.i64 v3, v0
  ret v4
b2:
  ret v1
fn @five
  sig (i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64):
  v5 = iconst.i64 0
  v6 = icmp.eq v0, v5
  br v6, b2, b1
b1:
  v7 = call.i64 @leaf(v0) : (i64) -> i64
  v8 = add.i64 v7, v0
  v9 = add.i64 v8, v1
  v10 = add.i64 v9, v2
  v11 = add.i64 v10, v3
  v12 = add.i64 v11, v4
  ret v12
b2:
  ret v5
)";
    // `leaf` writes every caller-saved register it may: a value not saved around the call is lost.
    let drv = "#include <stdint.h>\nint64_t keep(int64_t);\nint64_t five(int64_t, int64_t, int64_t, int64_t, int64_t);\n__attribute__((noinline)) int64_t leaf(int64_t x) {\n  volatile int64_t a[16];\n  for (int i = 0; i < 16; i++) a[i] = x * (i + 3);\n  int64_t s = 0;\n  for (int i = 0; i < 16; i++) s += a[i];\n  return s - x * 183 + 100;\n}\nint main(void) {\n  if (keep(0) != 0 || keep(7) != 2 || keep(-3) != 142) return 1;\n  if (five(0, 1, 2, 3, 4) != 0 || five(5, 1, 2, 3, 4) != 40) return 2;\n  return 0;\n}\n";
    if cli::has_cc() {
        assert_eq(run_native(both, drv), 0);
    }
}

// Values that live past several calls outside rare blocks hold callee-saved registers on the calls' path
// alone: the entry tests and returns with no frame, the edge into that path sets the frame up, saves the
// registers and moves the values into them (on arm64 from the registers they arrived in: the entry
// moves nothing), and no call saves a register around itself; the unwind rules of that path name the
// saved registers. A call in a loop: the frame is set up once, before the loop. The functions give the
// C results on the host.
@test
fn values_past_several_calls_hold_callee_saved_registers_on_the_calls_path() {
    let head = "lir ptr 8\nsym @two fn global\nsym @lp fn global\nsym @leaf fn global ext\n";
    let two = M"(fn @two
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b2, b1
b1:
  v4 = call.i64 @leaf(v0) : (i64) -> i64
  v5 = call.i64 @leaf(v4) : (i64) -> i64
  v6 = call.i64 @leaf(v5) : (i64) -> i64
  v7 = add.i64 v6, v1
  v8 = add.i64 v7, v0
  ret v8
b2:
  ret v1
)";
    let lp = M"(fn @lp
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b4, b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v0
  br v6, b2, b3
b2:
  v7 = call.i64 @leaf(v4) : (i64) -> i64
  v8 = add.i64 v5, v7
  v9 = iconst.i64 1
  v10 = add.i64 v4, v9
  jmp b1(v10, v8)
b3:
  v11 = add.i64 v5, v1
  ret v11
b4:
  ret v1
)";
    let texts: [String; 2] = [format("{}{}", head, two), format("{}{}", head, lp)];
    let linux = tgt::axis_index("linux", false);
    for k in 0..2usize {
        let mut o = Vector::<u8>::new();
        assert(object_of(&texts[k], linux, tgt::axis_index("aarch64", true), 0, &mut o), "the arm64 object");
        let (t, _) = elf_text(&o);
        assert((le_at(&o, t, 4) as u32 & 0xFFC00000) != 0xA9800000, "arm64: no frame at the entry");
        // `stp x29, x30, [sp, #n]`, after the callee-saved pair's `stp` that moves sp.
        assert(elf_text_count(&o, 0xFFC07FFF, 0xA9007BFD) == 1, "arm64: the frame set up once");
        let mut x = Vector::<u8>::new();
        assert(object_of(&texts[k], linux, tgt::axis_index("x86_64", true), 0, &mut x), "the x86-64 object");
        // `test rdi, rdi` first; `push rbp; mov rbp, rsp; push rbx` once.
        let (xt, _) = elf_text(&x);
        assert(x[xt] == 0x48 && x[xt + 1] == 0x85 && x[xt + 2] == 0xFF, "x86-64: no frame before the test");
        let pro: [u8; 5] = [0x55, 0x48, 0x89, 0xE5, 0x53];
        assert(holds(&x, pro[0..5]), "x86-64: the frame and a pushed register");
        // `cbz` or `cbnz` of x0: the parameter stays in the register it arrives in up to the frame's edge.
        assert((le_at(&o, t, 4) as u32 & 0x7E00001F) == 0x34000000, "arm64: the entry tests x0");
        if k == 0 {
            // `mov x19, x0; mov x20, x1; bl`; `mov rbx, rdi; mov r12, rsi; call`: the first argument is
            // still in the register the edge's move read.
            let ain: [u8; 12] = [0xF3, 0x03, 0x00, 0xAA, 0xF4, 0x03, 0x01, 0xAA, 0, 0, 0, 0x94];
            assert(holds(&o, ain[0..12]), "arm64: no move of the argument back");
            let xin: [u8; 7] = [0x48, 0x89, 0xFB, 0x49, 0x89, 0xF4, 0xE8];
            assert(holds(&x, xin[0..7]), "x86-64: no move of the argument back");
            // Three `bl` in a row; `call; mov rdi, rax; call; mov rdi, rax; call`.
            let bls: [u8; 12] = [0, 0, 0, 0x94, 0, 0, 0, 0x94, 0, 0, 0, 0x94];
            assert(holds(&o, bls[0..12]), "arm64: no register saved around a call");
            let calls: [u8; 21] = [
                0xE8,
                0,
                0,
                0,
                0,
                0x48,
                0x89,
                0xC7,
                0xE8,
                0,
                0,
                0,
                0,
                0x48,
                0x89,
                0xC7,
                0xE8,
                0,
                0,
                0,
                0,
            ];
            assert(holds(&x, calls[0..21]), "x86-64: no register saved around a call");
            // The unwind rules of the framed code name the saved registers: the CFA is x29 + 16 with x29,
            // x30, x19 and x20 below it; rbp + 16 with rbp, rbx and r12 below it.
            let arules: [u8; 13] = [0x0C, 0x1D, 0x10, 0x9D, 0x02, 0x9E, 0x01, 0x05, 0x13, 0x03, 0x05, 0x14, 0x04];
            assert(holds(&o, arules[0..13]), "arm64: the unwind rules of the saved pair");
            let xrules: [u8; 10] = [0x0E, 0x10, 0x86, 0x02, 0x0D, 0x06, 0x83, 0x03, 0x8C, 0x04];
            assert(holds(&x, xrules[0..10]), "x86-64: the unwind rules of the pushed registers");
        }
    }
    let drv = "#include <stdint.h>\nint64_t two(int64_t, int64_t);\nint64_t lp(int64_t, int64_t);\n__attribute__((noinline)) int64_t leaf(int64_t x) {\n  volatile int64_t a[16];\n  for (int i = 0; i < 16; i++) a[i] = x * (i + 3);\n  int64_t s = 0;\n  for (int i = 0; i < 16; i++) s += a[i];\n  return s - x * 183 + 100;\n}\nint main(void) {\n  if (two(0, 9) != 9 || two(5, 9) != 4239) return 1;\n  if (lp(0, 7) != 7 || lp(3, 7) != 262) return 2;\n  return 0;\n}\n";
    if cli::has_cc() {
        assert_eq(run_native(format("{}{}{}", head, two, lp).as_str(), drv), 0);
    }
}

// A register saved around a call is loaded back only when it still holds the saved value. Here a block
// parameter's last read on the call's path is before the call, and a rare block laid out after the
// call's block reads it too, so the save takes it for live; the call's result, which lives past its
// block, takes the parameter's register. The result must reach its readers.
@test
fn a_saved_register_the_result_took_is_not_loaded_back() {
    let lir = M"(lir ptr 8
sym @pick fn global
sym @leaf fn global ext
sym @slow fn global ext
fn @pick
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0+8
  v4 = icmp.eq v1, v2
  br v4, b6, b1(v3)
b1(v5: ptr):
  v6 = iconst.i64 100
  v7 = load.i64 v5 align 3
  v8 = add.i64 v7, v1
  v9 = icmp.ult v8, v6
  br v9, b3, b2
b2: unlikely
  v10 = load.i64 v5 align 3
  v11 = call.i64 @slow(v10) : (i64) -> i64
  jmp b3
b3:
  v12 = load.i64 v5 align 3
  v13 = load.i64 v5 align 3
  v14 = add.i64 v12, v13
  v15 = call.i64 @leaf(v14) : (i64) -> i64
  v16 = icmp.ult v15, v6
  br v16, b4, b5
b4:
  v17 = load.i64 v0 align 3
  v18 = add.i64 v15, v17
  ret v18
b5:
  v19 = sub.i64 v15, v6
  ret v19
b6:
  ret v2
)";
    // `leaf` and `slow` write every caller-saved register they may.
    let drv = "#include <stdint.h>\nint64_t pick(int64_t *, int64_t);\nstatic int64_t seen;\n__attribute__((noinline)) int64_t leaf(int64_t x) {\n  volatile int64_t a[16];\n  for (int i = 0; i < 16; i++) a[i] = x + i;\n  int64_t s = 0;\n  for (int i = 0; i < 16; i++) s += a[i];\n  return (s - 120) / 16 * 3;\n}\n__attribute__((noinline)) int64_t slow(int64_t x) {\n  volatile int64_t a[16];\n  for (int i = 0; i < 16; i++) a[i] = x + i;\n  seen += a[15];\n  return seen;\n}\nint main(void) {\n  int64_t x[2] = {7, 7}, y[2] = {50, 50};\n  if (pick(x, 0) != 0) return 1;\n  if (pick(x, 5) != 49) return 2;\n  if (pick(y, 5) != 200) return 3;\n  if (pick(x, 200) != 49 || seen != 22) return 4;\n  if (pick(y, 300) != 200 || seen != 87) return 5;\n  return 0;\n}\n";
    let mut a64 = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64),
        "the arm64 object",
    );
    let mut x64 = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x64),
        "the x86-64 object",
    );
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A shrink-wrapped body whose jump table, in the warm code, enters the first framed block: the entry takes
// the prologue (a stub), as a jump into that block takes the prologue before it. Each case runs.
@test
fn a_jump_table_enters_framed_code_through_the_prologue() {
    let lir = M"(lir ptr 8
sym @pick fn global
sym @leaf fn global
fn @pick
  sig (i64) -> i64
b0(v0: i64):
  switch v0 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4, 4 -> b5] else b6
b1:
  v1 = call.i64 @leaf(v0) : (i64) -> i64
  ret v1
b2:
  v2 = iconst.i64 20
  ret v2
b3:
  v3 = iconst.i64 30
  ret v3
b4:
  v4 = iconst.i64 40
  ret v4
b5:
  v5 = iconst.i64 50
  ret v5
b6:
  v6 = iconst.i64 -1
  ret v6
fn @leaf
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 7
  v2 = add.i64 v0, v1
  ret v2
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let drv = "#include <stdint.h>\nint64_t pick(int64_t);\nint main(void) {\n  int64_t w[7] = { -1, 7, 20, 30, 40, 50, -1 };\n  for (int i = -1; i < 6; i++) if (pick(i) != w[i + 1]) return 1 + i + 1;\n  return 0;\n}\n";
    if cli::has_cc() && tgt::host_isa() == tgt::axis_index("x86_64", true) {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64: the loads an `add` and its `adc` (a `sub` and its `sbb`) read alone fold into them (`add r, [m]`,
// `adc r, [m]`), also of a 16-byte aggregate parameter that Microsoft x64 passes by reference, but not of
// one Super-C's own convention passes in registers there; the load the two halves of one 64-bit product
// read is `mul`'s memory operand.
@test
fn sums_with_a_carry_and_wide_products_read_memory() {
    let lir = M"(lir ptr 8
sym @add128 fn global used
sym @addp fn global
sym @mac fn global
fn @addp
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i64 v0 align 3
  v4 = load.i64 v1 align 3
  v5 = load.i64 v0+8 align 3
  v6 = load.i64 v1+8 align 3
  v7, v8 = subo.u.i64 v3, v4
  v9, v10 = subo.u.i64 v5, v6
  v11 = zext.i64 v8
  v12, v13 = subo.u.i64 v9, v11
  store v7, v2 align 3
  store v12, v2+8 align 3
  ret
fn @add128
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (l0, l0) -> l0
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i64 v0 align 3
  v4 = load.i64 v0+8 align 3
  v5 = load.i64 v1 align 3
  v6 = load.i64 v1+8 align 3
  v7, v8 = addo.u.i64 v3, v5
  v9, v10 = addo.u.i64 v4, v6
  v11 = zext.i64 v8
  v12, v13 = addo.u.i64 v9, v11
  store v7, v2 align 3
  store v12, v2+8 align 3
  ret
fn @mac
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = load.i64 v0 align 3
  v4 = mul.i64 v3, v1
  v5 = mulhu.i64 v3, v1
  store v4, v2 align 3
  store v5, v2+8 align 3
  ret
)";
    let own = M"(lir ptr 8
sym @add128 fn global
fn @add128
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (l0, l0) -> l0
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i64 v0 align 3
  v4 = load.i64 v0+8 align 3
  v5 = load.i64 v1 align 3
  v6 = load.i64 v1+8 align 3
  v7, v8 = addo.u.i64 v3, v5
  v9, v10 = addo.u.i64 v4, v6
  v11 = zext.i64 v8
  v12, v13 = addo.u.i64 v9, v11
  store v7, v2 align 3
  store v12, v2+8 align 3
  ret
)";
    let x64 = tgt::axis_index("x86_64", true);
    for os in ["windows", "linux", "own"] {
        let mut obj = Vector::<u8>::new();
        let (src, sys) = if os == "own" {
            (own, "windows")
        } else {
            (lir, os)
        };
        assert(object_of(src, tgt::axis_index(sys, false), x64, 0, &mut obj), os);
        // REX.W, then `adc r64, r/m64` (13), `add r64, r/m64` (03), `sbb r64, r/m64` (1B), `sub r64, r/m64`
        // (2B) or `mul r/m64` (F7 /4), a memory operand. System V passes `add128`'s operands in registers.
        let mut adc = false;
        let mut add = false;
        let mut sbb = false;
        let mut sub = false;
        let mut mul = false;
        for k in 0..obj.len() - 2 {
            let m = obj[k + 2];
            if (obj[k] & 0xF8) == 0x48 && m < 0xC0 {
                adc = adc || obj[k + 1] == 0x13;
                add = add || obj[k + 1] == 0x03;
                sbb = sbb || obj[k + 1] == 0x1B;
                sub = sub || obj[k + 1] == 0x2B;
                mul = mul || obj[k + 1] == 0xF7 && (m & 0x38) == 0x20;
            }
        }
        assert(
            (sbb && sub && mul) == (os != "own") && (adc && add) == (os == "windows") && !(adc || add) == (os != "windows"),
            os,
        );
    }
    let drv = "#include <stdint.h>\ntypedef struct { uint64_t lo, hi; } U;\nU add128(U, U);\nvoid mac(const uint64_t *, uint64_t, uint64_t *);\nvoid addp(const uint64_t *, const uint64_t *, uint64_t *);\nint main(void) {\n  U a = { ~0ull, 1 }, b = { 2, 3 };\n  U r = add128(a, b);\n  if (r.lo != 1 || r.hi != 5) return 1;\n  uint64_t p[2] = { 1, 7 }, q[2] = { 2, 3 }, d[2];\n  addp(p, q, d);\n  if (d[0] != ~0ull || d[1] != 3) return 3;\n  uint64_t x = 0xFFFFFFFFFFFFFFFFull, o[2];\n  mac(&x, 3, o);\n  if (o[0] != 0xFFFFFFFFFFFFFFFDull || o[1] != 2) return 2;\n  return 0;\n}\n";
    if cli::has_cc() && tgt::host_isa() == x64 {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A 64-bit load, a constant whose high word is the load's number, then two reads of the load by no product
// pair: the load-fold analysis reads only a product's operands as values (a constant's fields are bits).
@test
fn a_load_read_twice_after_a_constant_compiles() {
    let lir = M"(lir ptr 8
sym @twice fn global
fn @twice
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0 align 3
  v3 = iconst.i64 4096
  v4 = add.i64 v2, v1
  v5 = sub.i64 v2, v3
  v6 = mul.i64 v4, v5
  ret v6
)";
    for os in ["windows", "linux"] {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index(os, false), tgt::axis_index("x86_64", true), 0, &mut obj), os);
    }
}

// AVX-512: a float that lives past its block may be in xmm16..xmm31; its saturating conversion to an
// integer reads its sign with an instruction EVEX encodes there (`movq`, not `movmskpd`).
@test
fn a_saturating_conversion_reads_an_upper_register() {
    let lir = M"(lir ptr 8
sym @cv fn global
fn @cv
  sig (f64, i64) -> i64
b0(v0: f64, v1: i64):
  v2 = fadd.f64 v0, v0
  v3 = fadd.f64 v2, v0
  v4 = fadd.f64 v3, v0
  v5 = fadd.f64 v4, v0
  v6 = fadd.f64 v5, v0
  v7 = fadd.f64 v6, v0
  v8 = fadd.f64 v7, v0
  v9 = fadd.f64 v8, v0
  v10 = fadd.f64 v9, v0
  v11 = fadd.f64 v10, v0
  v12 = iconst.i64 0
  v13 = icmp.eq v1, v12
  br v13, b2, b1
b1:
  v14 = fptosi.i64 v2
  v15 = fptosi.i64 v3
  v16 = add.i64 v14, v15
  v17 = fptosi.i64 v4
  v18 = add.i64 v16, v17
  v19 = fptosi.i64 v5
  v20 = add.i64 v18, v19
  v21 = fptosi.i64 v6
  v22 = add.i64 v20, v21
  v23 = fptosi.i64 v7
  v24 = add.i64 v22, v23
  v25 = fptosi.i64 v8
  v26 = add.i64 v24, v25
  v27 = fptosi.i64 v9
  v28 = add.i64 v26, v27
  v29 = fptosi.i64 v10
  v30 = add.i64 v28, v29
  v31 = fptosi.i64 v11
  v32 = add.i64 v30, v31
  ret v32
b2:
  ret v12
)";
    for os in ["windows", "linux"] {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index(os, false), tgt::axis_index("x86_64", true), Z512, &mut obj), os);
    }
}

// Panics with one message share the object's thunk of it (`__sc_pk.<k>`: the message's address, then a
// jump to `__sc_panic`, in the cold text): each site is one call (arm64 `bl`) and loads no message. Each
// site still panics with its message.
@test
fn panics_of_one_message_share_a_thunk() {
    let lir = M"(lir ptr 8
sym @divs fn global
fn @divs
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = icmp.eq v1, v3
  br v4, b4, b1
b1:
  v5 = udiv.i64 v0, v1
  v6 = icmp.eq v2, v3
  br v6, b5, b2
b2:
  v7 = udiv.i64 v0, v2
  v8 = add.i64 v5, v7
  v9 = icmp.ugt v8, v0
  br v9, b6, b3
b3:
  ret v8
b4: cold
  panic "attempt to divide by zero"
b5: cold
  panic "attempt to divide by zero"
b6: cold
  panic "attempt to add with overflow"
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // In `.text` (the thunks are in the cold text): no `adrp` of a message, one `bl` per site.
    assert_eq(elf_text_count(&obj, 0x9F000000, 0x90000000), 0);
    assert_eq(elf_text_count(&obj, 0xFC000000, 0x94000000), 3);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\n#include <stdlib.h>\n#include <stdio.h>\nint64_t divs(int64_t, int64_t, int64_t);\nvoid __sc_panic(const char *m) { puts(m); fflush(stdout); exit(divs(12, 4, 3) == 7 ? 3 : 9); }\nint main(int argc, char **argv) {\n  (void)argv;\n  if (divs(12, 4, 3) != 7) return 1;\n  return (int)divs(1, argc == 1 ? 0 : 1, 1);\n}\n";
    assert_eq(run_native(lir, drv), 3);
}

// A bounded load's bound (`range`) is no operand: on x86-64 the load folds into its compare, and a bound
// that equals a folded value's number is not taken for a use of it (each bound from 0 to 7, so one names
// the compare whatever the backend's numbering).
@test
fn a_folded_bounded_load_takes_no_bound_as_operand() {
    for k in 0..8u32 {
        let lir = format(
            "lir ptr 8\nsym @tagged fn global\nfn @tagged\n  sig (ptr) -> i32\nb0(v0: ptr):\n  v1 = iconst.i8 1\n  v2 = load.i8 v0 align 0 range {}\n  v3 = icmp.ne v2, v1\n  v4 = iconst.i32 5\n  v5 = iconst.i32 7\n  br v3, b1, b2\nb1:\n  ret v4\nb2:\n  ret v5\n",
            k,
        );
        let mut obj = Vector::<u8>::new();
        assert(
            object_of(&lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
            "the x86-64 object",
        );
    }
}

// A signed lane maximum or minimum against zero, either side (x86-64 before SSE4.1: the other operand
// under its compare mask): 32-bit and 8-bit lanes, the extremes too.
@test
fn signed_lane_extremes_against_zero() {
    let lir = M"(lir ptr 8
sym @clamp fn global
fn @clamp
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v1 align 2
  v3 = wconst.v4i32 0x0, 0x0
  v4 = vop.max.s.v4i32 (v2, v3)
  store v4, v0 align 2
  v5 = vop.min.s.v4i32 (v3, v2)
  store v5, v0+16 align 2
  v6 = load.v16i8 v1+16 align 0
  v7 = wconst.v16i8 0x0, 0x0
  v8 = vop.max.s.v16i8 (v7, v6)
  store v8, v0+32 align 0
  v9 = vop.min.s.v16i8 (v6, v7)
  store v9, v0+48 align 0
  ret
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid clamp(uint8_t *, const uint8_t *);\nint main(void) {\n  int32_t w[4] = {5, -7, 0, -2147483647 - 1};\n  int8_t b[16] = {1, -1, 0, 127, -128, 3, -3, 9, -9, 64, -64, 2, -2, 100, -100, 0};\n  uint8_t in[32], out[64];\n  memcpy(in, w, 16);\n  memcpy(in + 16, b, 16);\n  clamp(out, in);\n  int32_t mx[4], mn[4];\n  int8_t bx[16], bn[16];\n  memcpy(mx, out, 16);\n  memcpy(mn, out + 16, 16);\n  memcpy(bx, out + 32, 16);\n  memcpy(bn, out + 48, 16);\n  for (int i = 0; i < 4; i++) if (mx[i] != (w[i] > 0 ? w[i] : 0) || mn[i] != (w[i] < 0 ? w[i] : 0)) return 1 + i;\n  for (int i = 0; i < 16; i++) if (bx[i] != (b[i] > 0 ? b[i] : 0) || bn[i] != (b[i] < 0 ? b[i] : 0)) return 10 + i;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A lane select with a zero side keeps the other side's lanes under the mask (`m ? x : 0`) or under its
// complement (`m ? 0 : x`): one `pand` or `pandn` on x86-64.
@test
fn lane_selects_with_a_zero_side() {
    let lir = M"(lir ptr 8
sym @split fn global
fn @split
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v1 align 2
  v3 = wconst.v4i32 0x0, 0x0
  v4 = vcmp.sgt.v4i32 v2, v3
  v5 = vsel.v4i32 v4, v2, v3
  store v5, v0 align 2
  v6 = vsel.v4i32 v4, v3, v2
  store v6, v0+16 align 2
  ret
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nvoid split(int32_t *, const int32_t *);\nint main(void) {\n  int32_t in[4] = {5, -7, 0, 2147483647}, out[8];\n  split(out, in);\n  for (int i = 0; i < 4; i++) {\n    if (out[i] != (in[i] > 0 ? in[i] : 0)) return 1 + i;\n    if (out[4 + i] != (in[i] > 0 ? 0 : in[i])) return 5 + i;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// C's `fmin`/`fmax` of lanes against a constant with no NaN and no zero lane (one MINPS/MAXPS on
// x86-64, the constant either side): a NaN lane gives the constant, every other lane the lesser or
// greater, zeros and infinities too.
@test
fn lane_fmin_and_fmax_of_an_ordinary_constant() {
    let lir = M"(lir ptr 8
sym @vmin fn global
sym @vmax fn global
fn @vmin
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.v4f32 v0 align 2
  v2 = wconst.v4f32 0xc040000040200000, 0x7149f2ca42c80000
  v3 = vop.min.num.v4f32 (v1, v2)
  store v3, v0 align 2
  ret
fn @vmax
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.v2f64 v0 align 3
  v2 = wconst.v2f64 0xc004000000000000, 0x4059000000000000
  v3 = vop.max.num.v2f64 (v2, v1)
  store v3, v0 align 3
  ret
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <string.h>\nvoid vmin(float *);\nvoid vmax(double *);\nint main(void) {\n  float k[4] = {2.5f, -3.0f, 100.0f, 1e30f};\n  float inf = 1.0f / 0.0f, nan = 0.0f / 0.0f;\n  float in[3][4] = {{nan, -0.0f, 200.0f, -inf}, {1.0f, nan, inf, 1e31f}, {-0.0f, 0.0f, 99.0f, nan}};\n  for (int r = 0; r < 3; r++) {\n    float v[4], w[4];\n    memcpy(v, in[r], sizeof v);\n    vmin(v);\n    for (int i = 0; i < 4; i++) w[i] = in[r][i] != in[r][i] ? k[i] : in[r][i] < k[i] ? in[r][i] : k[i];\n    if (memcmp(v, w, sizeof v) != 0) return 1 + r;\n  }\n  double c[2] = {-2.5, 100.0};\n  double dn = 0.0 / 0.0, din = 1.0 / 0.0;\n  double dd[3][2] = {{dn, -0.0}, {din, dn}, {-din, 100.0}};\n  for (int r = 0; r < 3; r++) {\n    double v[2], w[2];\n    memcpy(v, dd[r], sizeof v);\n    vmax(v);\n    for (int i = 0; i < 2; i++) w[i] = dd[r][i] != dd[r][i] ? c[i] : dd[r][i] > c[i] ? dd[r][i] : c[i];\n    if (memcmp(v, w, sizeof v) != 0) return 4 + r;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// Microsoft x64: a loop of C's `fminf` calls (an intrinsic, in xmm registers) beside its vector loop
// (`min.num`) compiles; the homes the vector loop takes (callee-saved xmm registers) all free.
@test
fn windows_fminf_loops_free_their_vector_homes() {
    let lir = M"(lir ptr 8
sym @fminf fn global
sym @fmin fn global
fn @fmin
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> void
  ref p0 0 inner noalias
b0(v0: ptr):
  v1 = load.ptr v0 align 3 tbaa 8
  v2 = fconst.f32 0x42c80000
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = load.i64 v0+8 align 3 tbaa 4
  v6 = iconst.i64 -8
  v7 = and.i64 v5, v6
  v8 = icmp.ne v7, v3
  br v8, b4, b1(v3)
b1(v9: i64): novec
  v10 = icmp.ult v9, v5
  br v10, b3(v9), b2
b2:
  ret
b3(v11: i64):
  v12 = ptradd v1, v11 * 4 inbounds nonnull
  v13 = load.f32 v12 align 2 tbaa 6
  v14 = call.f32 @fminf(v13, v2) : (f32, f32) -> f32
  store v14, v12 align 2 tbaa 6
  v15 = add.i64 v11, v4
  v16 = icmp.ult v15, v5
  br v16, b3(v15), b2
b4:
  v17 = wconst.v4f32 0x42c8000042c80000, 0x42c8000042c80000
  v18 = iconst.i64 8
  jmp b5(v3)
b5(v19: i64): novec
  v20 = ptradd v1, v19 * 4
  v21 = load.v4f32 v20 align 2 tbaa 6
  v22 = vop.min.num.v4f32 (v21, v17)
  store v22, v20 align 2 tbaa 6
  v23 = load.v4f32 v20+16 align 2 tbaa 6
  v24 = vop.min.num.v4f32 (v23, v17)
  store v24, v20+16 align 2 tbaa 6
  v25 = add.i64 v19, v18
  v26 = icmp.ult v25, v7
  br v26, b5(v25), b6
b6:
  jmp b1(v7)
)";
    let mut win = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), SSE41, &mut win),
        "the Microsoft x64 object",
    );
}

// A switch on a bounded load (an enum's tag, `range`) whose table holds every value up to the bound
// branches through it with no bound test, one whose bound passes the cases takes the default's entries up
// to it, and one without the bound keeps its test; the `xor` of a `bool` load with 1 returns as loaded,
// with no zero extension (arm64).
@test
fn bounded_switch_tables_take_no_bound_test() {
    let lir = M"(lir ptr 8
sym @op fn global
sym @past fn global
sym @plain fn global
sym @not fn global
fn @op
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = load.i8 v0 align 0 range 4
  switch v2 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4, 4 -> b5] else b6
b1:
  v3 = add.i32 v1, v1
  ret v3
b2:
  v4 = mul.i32 v1, v1
  ret v4
b3:
  v5 = sub.i32 v1, v1
  ret v5
b4:
  v6 = iconst.i32 7
  v7 = xor.i32 v1, v6
  ret v7
b5:
  v8 = iconst.i32 3
  v9 = shl.i32 v1, v8
  ret v9
b6:
  v10 = iconst.i32 -1
  ret v10
fn @past
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = load.i8 v0 align 0 range 5
  switch v2 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4] else b5
b1:
  v3 = add.i32 v1, v1
  ret v3
b2:
  v4 = mul.i32 v1, v1
  ret v4
b3:
  v5 = sub.i32 v1, v1
  ret v5
b4:
  v6 = iconst.i32 7
  v7 = xor.i32 v1, v6
  ret v7
b5:
  v8 = iconst.i32 3
  v9 = shl.i32 v1, v8
  ret v9
fn @plain
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = load.i8 v0 align 0
  switch v2 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4] else b5
b1:
  v3 = add.i32 v1, v1
  ret v3
b2:
  v4 = mul.i32 v1, v1
  ret v4
b3:
  v5 = sub.i32 v1, v1
  ret v5
b4:
  v6 = iconst.i32 7
  v7 = xor.i32 v1, v6
  ret v7
b5:
  v8 = iconst.i32 3
  v9 = shl.i32 v1, v8
  ret v9
fn @not
  sig (ptr) -> i8
b0(v0: ptr):
  v1 = iconst.i8 1
  v2 = load.i8 v0 align 0 bool
  v3 = xor.i8 v2, v1
  ret v3
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // `b.hi` (the bound tests) and `uxtb` (`ubfm w, w, #0, #7`).
    assert_eq(elf_text_count(&obj, 0xFF00001F, 0x54000008), 1);
    assert_eq(elf_text_count(&obj, 0xFFFFFC00, 0x53001C00), 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint op(const uint8_t *, int);\nint past(const uint8_t *, int);\nint plain(const uint8_t *, int);\nuint8_t not(const uint8_t *);\nint main(void) {\n  int w[6] = {12, 36, 0, 1, 48, 48};\n  for (uint8_t i = 0; i < 6; i++) {\n    if (i < 5 && op(&i, 6) != (i < 4 ? w[i] : 48)) return 1;\n    if (past(&i, 6) != w[i] || plain(&i, 6) != w[i]) return 2;\n  }\n  uint8_t big = 200;\n  if (plain(&big, 6) != 48) return 3;\n  uint8_t t = 1, f = 0;\n  if (not(&t) != 0 || not(&f) != 1) return 4;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// i128 comparisons on the halves, and shifts by 0, 64 and 127.
@test
fn wide_integer_compares_and_shifts_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @cmp fn global
sym @shifts fn global
fn @cmp
  sig (i64, i64, i64, i64) -> i32
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = wconst.i128 0x40, 0x0
  v5 = zext.i128 v0
  v6 = sext.i128 v1
  v7 = shl.i128 v6, v4
  v8 = or.i128 v7, v5
  v9 = zext.i128 v2
  v10 = sext.i128 v3
  v11 = shl.i128 v10, v4
  v12 = or.i128 v11, v9
  v13 = icmp.slt v8, v12
  v14 = icmp.ult v8, v12
  v15 = icmp.eq v8, v12
  v16 = icmp.sge v8, v12
  v17 = icmp.ule v8, v12
  v18 = zext.i32 v13
  v19 = zext.i32 v14
  v20 = zext.i32 v15
  v21 = zext.i32 v16
  v22 = zext.i32 v17
  v23 = iconst.i32 1
  v24 = iconst.i32 2
  v25 = iconst.i32 3
  v26 = iconst.i32 4
  v27 = shl.i32 v19, v23
  v28 = shl.i32 v20, v24
  v29 = shl.i32 v21, v25
  v30 = shl.i32 v22, v26
  v31 = or.i32 v18, v27
  v32 = or.i32 v31, v28
  v33 = or.i32 v32, v29
  v34 = or.i32 v33, v30
  ret v34
fn @shifts
  sig (i64, i64, i32, ptr) -> void
b0(v0: i64, v1: i64, v2: i32, v3: ptr):
  v4 = wconst.i128 0x40, 0x0
  v5 = zext.i128 v0
  v6 = sext.i128 v1
  v7 = shl.i128 v6, v4
  v8 = or.i128 v7, v5
  v9 = zext.i128 v2
  v10 = shl.i128 v8, v9
  v11 = lshr.i128 v8, v9
  v12 = ashr.i128 v8, v9
  v13 = trunc.i64 v10
  v14 = lshr.i128 v10, v4
  v15 = trunc.i64 v14
  v16 = trunc.i64 v11
  v17 = lshr.i128 v11, v4
  v18 = trunc.i64 v17
  v19 = trunc.i64 v12
  v20 = lshr.i128 v12, v4
  v21 = trunc.i64 v20
  store v13, v3 align 3
  store v15, v3+8 align 3
  store v16, v3+16 align 3
  store v18, v3+24 align 3
  store v19, v3+32 align 3
  store v21, v3+40 align 3
  ret
)";
    let drv = "#include <stdint.h>\ntypedef __int128 i128;\ntypedef unsigned __int128 u128;\nint cmp(int64_t, int64_t, int64_t, int64_t);\nvoid shifts(int64_t, int64_t, int32_t, int64_t *);\nstatic int want(i128 a, i128 b) { return (a < b) | ((u128)a < (u128)b) << 1 | (a == b) << 2 | (a >= b) << 3 | ((u128)a <= (u128)b) << 4; }\nint main(void) {\n  int64_t v[5][2] = {{0, 0}, {5, 0}, {0, -1}, {-1, -1}, {7, 1}};\n  for (int i = 0; i < 5; i++)\n    for (int j = 0; j < 5; j++) {\n      i128 a = (i128)((u128)(uint64_t)v[i][1] << 64 | (uint64_t)v[i][0]);\n      i128 b = (i128)((u128)(uint64_t)v[j][1] << 64 | (uint64_t)v[j][0]);\n      if (cmp(v[i][0], v[i][1], v[j][0], v[j][1]) != want(a, b)) return 1;\n    }\n  int n[4] = {0, 1, 64, 127};\n  for (int k = 0; k < 4; k++) {\n    int64_t o[6];\n    shifts(0x0123456789abcdefLL, (int64_t)0xfedcba9876543210ULL, n[k], o);\n    i128 x = (i128)((u128)0xfedcba9876543210ULL << 64 | 0x0123456789abcdefULL);\n    u128 l = (u128)x << n[k], r = (u128)x >> n[k];\n    i128 s = x >> n[k];\n    if (o[0] != (int64_t)l || o[1] != (int64_t)(l >> 64) || o[2] != (int64_t)r || o[3] != (int64_t)(r >> 64) || o[4] != (int64_t)s || o[5] != (int64_t)((u128)s >> 64)) return 2 + k;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Variadic calls both ways: LIR calls a C function that reads an int, a long long, a double and an int,
// and C calls a LIR function that reads them. A `va_list` slot holds the largest one (AAPCS64's 32 bytes).
@test
fn variadic_calls_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @mix fn global ext
sym @call_mix fn global
sym @lsum fn global
fn @call_mix
  sig () -> i64
b0:
  v0 = iconst.i32 3
  v1 = iconst.i32 -7
  v2 = iconst.i64 1099511627776
  v3 = fconst.f64 0x4004000000000000
  v4 = iconst.i32 40
  v5 = call.i64 @mix(v0, v1, v2, v3, v4) : (i32, ... i32, i64, f64, i32) -> i64
  ret v5
fn @lsum
  sig (i32, ...) -> i64
  slot s0 size 32 align 3
b0(v0: i32):
  v1 = slotaddr s0
  vastart v1
  v2 = vaarg.i32 v1
  v3 = vaarg.i64 v1
  v4 = vaarg.f64 v1
  v5 = vaarg.i32 v1
  vaend v1
  v6 = sext.i64 v2
  v7 = add.i64 v6, v3
  v8 = fptosi.i64 v4
  v9 = add.i64 v7, v8
  v10 = sext.i64 v5
  v11 = add.i64 v9, v10
  v12 = sext.i64 v0
  v13 = mul.i64 v11, v12
  ret v13
)";
    let drv = "#include <stdarg.h>\n#include <stdint.h>\nint64_t call_mix(void);\nint64_t lsum(int, ...);\nint64_t mix(int n, ...) {\n  va_list ap;\n  va_start(ap, n);\n  int a = va_arg(ap, int);\n  long long b = va_arg(ap, long long);\n  double c = va_arg(ap, double);\n  int d = va_arg(ap, int);\n  va_end(ap);\n  return n * (a + b + (long long)c + d);\n}\nint main(void) {\n  int64_t want = 3 * (-7 + ((int64_t)1 << 40) + 2 + 40);\n  if (call_mix() != want) return 1;\n  if (lsum(3, -7, (long long)1 << 40, 2.5, 40) != want) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Variadic arguments past the argument registers: nine integers and nine floats, then an `__int128`, which
// the stack holds at 16-byte alignment (Apple and wasm keep every variadic argument in memory).
@test
fn variadic_arguments_past_the_registers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @lmany fn global
fn @lmany
  sig (i32, ...) -> i64
  slot s0 size 32 align 3
b0(v0: i32):
  v1 = slotaddr s0
  vastart v1
  v2 = vaarg.i64 v1
  v3 = vaarg.i64 v1
  v4 = vaarg.i64 v1
  v5 = vaarg.i64 v1
  v6 = vaarg.i64 v1
  v7 = vaarg.i64 v1
  v8 = vaarg.i64 v1
  v9 = vaarg.i64 v1
  v10 = vaarg.i64 v1
  v11 = vaarg.f64 v1
  v12 = vaarg.f64 v1
  v13 = vaarg.f64 v1
  v14 = vaarg.f64 v1
  v15 = vaarg.f64 v1
  v16 = vaarg.f64 v1
  v17 = vaarg.f64 v1
  v18 = vaarg.f64 v1
  v19 = vaarg.f64 v1
  v20 = vaarg.i128 v1
  vaend v1
  v21 = add.i64 v2, v3
  v22 = add.i64 v21, v4
  v23 = add.i64 v22, v5
  v24 = add.i64 v23, v6
  v25 = add.i64 v24, v7
  v26 = add.i64 v25, v8
  v27 = add.i64 v26, v9
  v28 = add.i64 v27, v10
  v29 = fptosi.i64 v11
  v30 = add.i64 v28, v29
  v31 = fptosi.i64 v12
  v32 = add.i64 v30, v31
  v33 = fptosi.i64 v13
  v34 = add.i64 v32, v33
  v35 = fptosi.i64 v14
  v36 = add.i64 v34, v35
  v37 = fptosi.i64 v15
  v38 = add.i64 v36, v37
  v39 = fptosi.i64 v16
  v40 = add.i64 v38, v39
  v41 = fptosi.i64 v17
  v42 = add.i64 v40, v41
  v43 = fptosi.i64 v18
  v44 = add.i64 v42, v43
  v45 = fptosi.i64 v19
  v46 = add.i64 v44, v45
  v47 = trunc.i64 v20
  v48 = add.i64 v46, v47
  v49 = sext.i64 v0
  v50 = mul.i64 v48, v49
  ret v50
)";
    let drv = "#include <stdint.h>\nint64_t lmany(int, ...);\nint main(void) {\n  __int128 w = (__int128)1 << 70 | 33;\n  int64_t r = lmany(2, 1LL, 2LL, 3LL, 4LL, 5LL, 6LL, 7LL, 8LL, 9LL, 0.5, 1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5, w);\n  return r == 2 * (45 + 36 + 33) ? 0 : 1;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A variadic body that calls only in a rare block, after a body of the same shape (arm64 shrink-wrapping):
// its entry stores the register save area (the standard convention), so it sets its frame up there, which
// the caller's frame relies on. The C side checks its own locals after the calls.
@test
fn a_variadic_body_with_rare_calls_keeps_its_frame_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @poll fn global ext
sym @first fn global
sym @second fn global
fn @first
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1: cold
  v3 = call.i64 @poll() : () -> i64
  ret v3
b2:
  ret v0
fn @second
  sig (i64, ...) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1: cold
  v3 = call.i64 @poll() : () -> i64
  ret v3
b2:
  ret v0
)";
    let drv = "#include <stdint.h>\nint64_t first(int64_t);\nint64_t second(int64_t, ...);\nint64_t poll(void) { return 0; }\nint main(void) {\n  volatile int64_t g[24];\n  for (int i = 0; i < 24; i++) g[i] = i + 1;\n  if (first(5) != 5 || second(7, 1, 2.0) != 7) return 1;\n  for (int i = 0; i < 24; i++) if (g[i] != i + 1) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Function addresses in data (relocations) and indirect calls through them.
@test
fn indirect_calls_through_data_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @twice fn local
sym @thrice fn local
sym @tab data local
sym @apply fn global
fn @twice
  sig (i32) -> i32
b0(v0: i32):
  v1 = add.i32 v0, v0
  ret v1
fn @thrice
  sig (i32) -> i32
b0(v0: i32):
  v1 = add.i32 v0, v0
  v2 = add.i32 v1, v0
  ret v2
fn @apply
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = symaddr @tab
  v3 = iconst.i32 0
  v4 = icmp.eq v0, v3
  br v4, b1, b2
b1:
  v5 = load.ptr v2 align 3
  jmp b3(v5)
b2:
  v6 = load.ptr v2+8 align 3
  jmp b3(v6)
b3(v7: ptr):
  v8 = call.ind.i32 v7(v1) : (i32) -> i32
  ret v8
data @tab size 16 align 3 ro reloc 0 @twice reloc 8 @thrice
)";
    let drv = "int apply(int, int);\nint main(void) { return apply(0, 21) == 42 && apply(1, 5) == 15 ? 0 : 1; }\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Funnel shifts, `x << k | y >> (w - k)` of two values by constants (`lv::rotate_of`: arm64 `extr`, x86-64
// `shld`), of 64 and 32 bits, through `or`, `xor` and `add`, the right-shifted value first or second, one
// that stays live, and one in a loop that reads the loop's old value only through its folded shift, whose
// result goes back to that value (`x64gen::step_reg` gives it the register only when nothing else reads
// it); and the high half of a product whose operand dies in the register `mul` reads on x86-64 (`tri`, a
// triangle number from its 128-bit product's words).
@test
fn funnel_shifts_and_word_products_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @f64 fn global
sym @f32 fn global
sym @fadd fn global
sym @flive fn global
sym @halve fn global
sym @tri fn global
fn @f64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 13
  v3 = iconst.i64 51
  v4 = shl.i64 v0, v2
  v5 = lshr.i64 v1, v3
  v6 = or.i64 v4, v5
  ret v6
fn @f32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 5
  v3 = iconst.i32 27
  v4 = lshr.i32 v1, v2
  v5 = shl.i32 v0, v3
  v6 = xor.i32 v4, v5
  ret v6
fn @fadd
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 63
  v3 = iconst.i64 1
  v4 = shl.i64 v1, v2
  v5 = lshr.i64 v0, v3
  v6 = add.i64 v5, v4
  ret v6
fn @flive
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 40
  v3 = iconst.i64 24
  v4 = shl.i64 v1, v2
  v5 = lshr.i64 v0, v3
  v6 = or.i64 v4, v5
  v7 = add.i64 v6, v0
  v8 = xor.i64 v7, v1
  ret v8
fn @halve
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 63
  jmp b1(v3, v0, v1)
b1(v6: i64, v7: i64, v8: i64):
  v9 = icmp.ult v6, v2
  br v9, b2, b3
b2:
  v10 = lshr.i64 v7, v4
  v11 = shl.i64 v8, v5
  v12 = or.i64 v11, v10
  v13 = lshr.i64 v8, v4
  v14 = add.i64 v6, v4
  jmp b1(v14, v12, v13)
b3:
  v15 = xor.i64 v7, v8
  ret v15
fn @tri
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 63
  v3 = sub.i64 v0, v1
  v4 = mul.i64 v0, v3
  v5 = mulhu.i64 v0, v3
  v6 = lshr.i64 v4, v1
  v7 = shl.i64 v5, v2
  v8 = or.i64 v6, v7
  ret v8
)";
    let drv = M"(#include <stdint.h>
int64_t f64(int64_t, int64_t);
int32_t f32(int32_t, int32_t);
int64_t fadd(int64_t, int64_t);
int64_t flive(int64_t, int64_t);
int64_t halve(int64_t, int64_t, int64_t);
int64_t tri(int64_t);
int main(void) {
  uint64_t x = 0x9e3779b97f4a7c15u, y = 0xc2b2ae3d27d4eb4fu;
  uint32_t a = 0x85ebca6bu, b = 0x27d4eb2fu;
  if ((uint64_t)f64((int64_t)x, (int64_t)y) != (x << 13 | y >> 51)) return 1;
  if ((uint32_t)f32((int32_t)a, (int32_t)b) != (b >> 5 ^ a << 27)) return 2;
  if ((uint64_t)fadd((int64_t)x, (int64_t)y) != (x >> 1) + (y << 63)) return 3;
  if ((uint64_t)flive((int64_t)x, (int64_t)y) != (((y << 40 | x >> 24) + x) ^ y)) return 4;
  unsigned __int128 w = (unsigned __int128)y << 64 | x;
  for (int k = 0; k < 37; k++) w >>= 1;
  if ((uint64_t)halve((int64_t)x, (int64_t)y, 37) != ((uint64_t)w ^ (uint64_t)(w >> 64))) return 7;
  uint64_t n = 0x123456789u;
  if ((uint64_t)tri((int64_t)n) != (uint64_t)((unsigned __int128)n * (n - 1) >> 1)) return 5;
  if (tri(0) != 0 || tri(1) != 0 || tri(10) != 45) return 6;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Super-C's own convention under Microsoft x64 (`w64::classify`'s `sc`): a 16-byte aggregate (a slice)
// passes in two integer registers by position (rcx and rdx, then the next argument in r8) and returns in
// rax and rdx, where C's convention passes and returns it through memory. A function of that convention
// whose address the package takes gets a C entry, a thunk that calls it (`w64::thunks`), which the
// address names; a direct call names the function. The thunk is local to the object that takes the
// address: a unit's own part (`Sym.own`) and its other part each have their own. Only under Microsoft
// x64, and the objects build.
@test
fn slices_pass_in_two_registers_between_super_c_functions_on_windows() {
    let lir = M"(lir ptr 8
sym @sum fn global
sym @take fn global
sym @take2 fn global
sym @call fn global
fn @sum
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, i32) -> l0
b0(v0: ptr, v1: i32, v2: ptr):
  v3 = load.ptr v0 align 3
  v4 = load.i64 v0+8 align 3
  v5 = zext.i64 v1
  v6 = add.i64 v4, v5
  store v3, v2 align 3
  store v6, v2+8 align 3
  ret
fn @take
  sig () -> ptr
b0:
  v0 = symaddr @sum
  ret v0
fn @take2
  sig () -> ptr
b0:
  v0 = symaddr @sum
  ret v0
fn @call
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (ptr, i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i32 3
  store v0, v2 align 3
  store v1, v2+8 align 3
  call @sum(v2, v4, v3) : (l0, i32) -> l0
  v5 = load.i64 v3+8 align 3
  ret v5
)";
    let mut err = String::new();
    let mut p = lparse::parse(lir, &mut err).unwrap();
    let b = &p.bodies[p.syms[p.find_symbol("sum") as usize].def as usize];
    let mut lay = ab::CallLayout::new();
    w64::classify(b, b.sig, 8, true, &mut lay);
    assert(
        lay.locs[0].kind == ab::L_REG && lay.locs[0].n == 2 && lay.locs[1].kind == ab::L_REG,
        "the slice in two registers",
    );
    assert_eq(lay.parts[lay.locs[0].p0 as usize].reg, w64::gp_arg(0));
    assert_eq(lay.parts[lay.locs[0].p0 as usize + 1].reg, w64::gp_arg(1));
    assert_eq(lay.parts[lay.locs[1].p0 as usize].reg, w64::gp_arg(2));
    assert(lay.ret.kind == ab::L_REG && lay.ret.n == 2, "the result in rax and rdx");
    w64::classify(b, b.sig, 8, false, &mut lay);
    assert(lay.locs[0].kind == ab::L_REF_REG && lay.ret.kind == ab::L_SRET, "C passes and returns it in memory");
    let x64 = tgt::axis_index("x86_64", true);
    assert(nat::prepare(&mut p, tgt::axis_index("windows", false), x64, &mut err), err.as_str());
    let th = p.find_symbol("sum.msabi");
    assert(th != NONE && p.syms[th as usize].used && p.syms[th as usize].def != NONE, "a C entry");
    let tk = &p.bodies[p.syms[p.find_symbol("take") as usize].def as usize];
    assert_eq(tk.syms[tk.insts[0].a as usize], th);
    let cl = &p.bodies[p.syms[p.find_symbol("call") as usize].def as usize];
    let sum = p.find_symbol("sum");
    let mut direct = false;
    let mut entry = false;
    for k in 0..cl.syms.len() {
        direct = direct || cl.syms[k] == sum;
        entry = entry || cl.syms[k] == th;
    }
    assert(direct && !entry, "a direct call names the function");
    // The thunk is local: it goes in the object of the code that takes the address, a unit's own.
    let mut u = lparse::parse(lir, &mut err).unwrap();
    let ut = u.find_symbol("take");
    u.syms.index_mut(ut as usize).unit = 0;
    u.syms.index_mut(ut as usize).own = true;
    assert(nat::prepare(&mut u, tgt::axis_index("windows", false), x64, &mut err), err.as_str());
    let uth = u.find_symbol("sum.msabi0");
    assert(uth != NONE && u.syms[uth as usize].unit == 0 && u.syms[uth as usize].own, "in the unit's own object");
    let mut q = lparse::parse(lir, &mut err).unwrap();
    assert(nat::prepare(&mut q, tgt::axis_index("linux", false), x64, &mut err), err.as_str());
    assert(q.find_symbol("sum.msabi") == NONE, "System V needs no entry");
    // Unit 0: `take` in its own part, `take2` in the other.
    let mut r = lparse::parse(lir, &mut err).unwrap();
    for name in ["sum", "take", "take2", "call"] {
        let s = r.find_symbol(name);
        r.syms.index_mut(s as usize).unit = 0;
        r.syms.index_mut(s as usize).own = name != "take2";
    }
    assert(nat::prepare(&mut r, tgt::axis_index("windows", false), x64, &mut err), err.as_str());
    // Named by object, 2 × the unit + 1 for the other part.
    let to = r.find_symbol("sum.msabi0");
    let ti = r.find_symbol("sum.msabi1");
    assert(to != NONE && r.syms[to as usize].own && r.syms[to as usize].unit == 0, "the own part's entry");
    assert(ti != NONE && !r.syms[ti as usize].own && r.syms[ti as usize].unit == 0, "the other part's entry");
    let t1 = &r.bodies[r.syms[r.find_symbol("take") as usize].def as usize];
    let t2 = &r.bodies[r.syms[r.find_symbol("take2") as usize].def as usize];
    assert(t1.syms[t1.insts[0].a as usize] == to && t2.syms[t2.insts[0].a as usize] == ti, "each part names its own");
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Microsoft x64 object");
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the System V object");
}

// A call's aggregate result in registers whose parts the loads right after it read whole, from a slot
// nothing else uses (`place::result_loads`): the loads take the result's registers and the call stores
// nothing; of one part and of two. A slot that a later load reads too keeps the stores, as does one whose
// load folds into its user (x86-64's memory operand, `lv.pfold`). Two loads of one part each keep the
// value. The C side checks each sum.
@test
fn call_results_stay_in_their_registers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @mk fn global noinline
sym @pair fn global noinline
sym @one fn global
sym @two fn global
sym @kept fn global
sym @folded fn global
sym @dup fn global
fn @mk
  layout l0 size 8 align 2 [0 i32, 4 i32]
  sig (i32) -> l0
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 7
  v3 = mul.i32 v0, v2
  store v0, v1 align 2
  store v3, v1+4 align 2
  ret
fn @pair
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 3
  v3 = shl.i64 v0, v2
  store v0, v1 align 3
  store v3, v1+8 align 3
  ret
fn @one
  layout l0 size 8 align 2 [0 i32, 4 i32]
  sig (i32) -> i64
  slot s0 size 8 align 2
b0(v0: i32):
  v1 = slotaddr s0
  call @mk(v0, v1) : (i32) -> l0
  v2 = load.i64 v1 align 2
  v3 = iconst.i64 32
  v4 = lshr.i64 v2, v3
  v5 = add.i64 v2, v4
  ret v5
fn @two
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  call @pair(v0, v1) : (i64) -> l0
  v2 = load.i64 v1 align 3
  v3 = load.i64 v1+8 align 3
  v4 = sub.i64 v3, v2
  ret v4
fn @kept
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  call @pair(v0, v1) : (i64) -> l0
  v2 = load.i64 v1 align 3
  v3 = iconst.i64 0
  v4 = icmp.eq v2, v3
  br v4, b1, b2
b1:
  ret v3
b2:
  v5 = load.i64 v1+8 align 3
  ret v5
fn @folded
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  call @pair(v0, v2) : (i64) -> l0
  v3 = load.i64 v2+8 align 3
  v4 = add.i64 v1, v3
  v5 = load.i64 v2 align 3
  v6 = sub.i64 v4, v5
  ret v6
fn @dup
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  call @pair(v0, v1) : (i64) -> l0
  v2 = load.i64 v1 align 3
  v3 = load.i64 v1 align 3
  v4 = load.i64 v1+8 align 3
  v5 = mul.i64 v2, v4
  v6 = add.i64 v5, v3
  v7 = mul.i64 v6, v3
  ret v7
)";
    let drv = M"(#include <stdint.h>
int64_t one(int32_t);
int64_t two(int64_t);
int64_t kept(int64_t);
int64_t folded(int64_t, int64_t);
int64_t dup(int64_t);
int main(void) {
  uint64_t o = (uint64_t)(uint32_t)5 | (uint64_t)(uint32_t)35 << 32;
  if ((uint64_t)one(5) != o + (o >> 32)) return 1;
  if (two(9) != 72 - 9) return 2;
  if (kept(4) != 32 || kept(0) != 0) return 3;
  if (folded(5, 100) != 100 + 40 - 5) return 4;
  if (dup(5) != (5 * 40 + 5) * 5) return 5;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Small aggregates by value whose fields share an 8-byte chunk, in the form the optimizer gives them
// (`lir::opt`'s `agg_chunk`, `ret_chunks`): each parameter chunk is one load, which takes the chunk's
// register, and each result chunk one store, which the return moves into its register; a float's bits
// share a chunk with an integer. The C side reads each field.
@test
fn aggregate_fields_in_shared_chunks_cross_the_c_abi() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @padd fn global
sym @opt fn global
sym @fi fn global
sym @tri fn global
fn @padd
  layout l0 size 8 align 2 [0 i32, 4 i32]
  sig (l0, l0) -> l0
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = iconst.i64 32
  v4 = load.i64 v0 align 2
  v5 = load.i64 v1 align 2
  v6 = trunc.i32 v4
  v7 = trunc.i32 v5
  v8 = add.i32 v6, v7
  v9 = lshr.i64 v4, v3
  v10 = trunc.i32 v9
  v11 = lshr.i64 v5, v3
  v12 = trunc.i32 v11
  v13 = sub.i32 v10, v12
  v14 = zext.i64 v8
  v15 = zext.i64 v13
  v16 = shl.i64 v15, v3
  v17 = or.i64 v14, v16
  store v17, v2 align 2
  ret
fn @opt
  layout l0 size 8 align 2 [0 i8, 4 i32]
  sig (i32) -> l0
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 5
  v3 = iconst.i64 0
  v4 = iconst.i64 32
  v5 = iconst.i64 1
  v6 = icmp.ugt v0, v2
  br v6, b2, b1
b1:
  store v3, v1 align 0
  ret
b2:
  v7 = zext.i64 v0
  v8 = shl.i64 v7, v4
  v9 = or.i64 v8, v5
  store v9, v1 align 0
  ret
fn @fi
  layout l0 size 8 align 2 [0 f32, 4 i32]
  sig (l0) -> l0
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 32
  v3 = load.i64 v0 align 2
  v4 = trunc.i32 v3
  v5 = bitcast.f32 v4
  v6 = fadd.f32 v5, v5
  v7 = lshr.i64 v3, v2
  v8 = trunc.i32 v7
  v9 = add.i32 v8, v8
  v10 = bitcast.i32 v6
  v11 = zext.i64 v10
  v12 = zext.i64 v9
  v13 = shl.i64 v12, v2
  v14 = or.i64 v11, v13
  store v14, v1 align 2
  ret
fn @tri
  layout l0 size 12 align 2 [0 i32, 4 i32, 8 i32]
  sig (i32) -> l0
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = iconst.i64 32
  v5 = add.i32 v0, v2
  v6 = add.i32 v0, v3
  v7 = zext.i64 v0
  v8 = zext.i64 v5
  v9 = shl.i64 v8, v4
  v10 = or.i64 v7, v9
  store v10, v1 align 2
  store v6, v1+8 align 2
  ret
)";
    let drv = M"(#include <stdint.h>
typedef struct { int32_t x, y; } P;
typedef struct { uint8_t some; uint32_t v; } O;
typedef struct { float f; int32_t i; } FI;
typedef struct { int32_t a, b, c; } T;
P padd(P, P);
O opt(uint32_t);
FI fi(FI);
T tri(int32_t);
int main(void) {
  P p = padd((P){7, -3}, (P){5, 9});
  O s = opt(9), n = opt(2);
  FI f = fi((FI){1.5f, -4});
  T t = tri(-1);
  if (p.x != 12 || p.y != -12) return 1;
  if (s.some != 1 || s.v != 9 || n.some != 0 || n.v != 0) return 2;
  if (f.f != 3.0f || f.i != -8) return 3;
  if (t.a != -1 || t.b != 0 || t.c != 1) return 4;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Aggregates by value both ways: one of two scalars, and one of a single double.
@test
fn aggregates_cross_the_c_abi() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @swap fn global
sym @half fn global
sym @cswap fn global ext
sym @via_c fn global
fn @swap
  layout l0 size 16 align 3 [0 i64, 8 f64]
  sig (l0) -> l0
b0(v0: ptr, v1: ptr):
  v2 = load.i64 v0 align 3
  v3 = load.f64 v0+8 align 3
  v4 = fptosi.i64 v3
  v5 = sitofp.f64 v2
  store v4, v1 align 3
  store v5, v1+8 align 3
  ret
fn @half
  layout l0 size 8 align 3 [0 f64]
  sig (l0) -> l0
b0(v0: ptr, v1: ptr):
  v2 = load.f64 v0 align 3
  v3 = fconst.f64 0x3fe0000000000000
  v4 = fmul.f64 v2, v3
  store v4, v1 align 3
  ret
fn @via_c
  layout l0 size 16 align 3 [0 i64, 8 f64]
  sig (i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = sitofp.f64 v0
  store v0, v1 align 3
  store v3, v1+8 align 3
  call @cswap(v1, v2) : (l0) -> l0
  v4 = load.i64 v2 align 3
  ret v4
)";
    let drv = "#include <stdint.h>\ntypedef struct { int64_t a; double b; } P;\ntypedef struct { double d; } H;\nP swap(P);\nH half(H);\nint64_t via_c(int64_t);\nP cswap(P p) { P r = {(int64_t)p.b + 1, (double)p.a}; return r; }\nint main(void) {\n  P p = {7, 2.5};\n  P q = swap(p);\n  if (q.a != 2 || q.b != 7.0) return 1;\n  H h = {3.0};\n  if (half(h).d != 1.5) return 2;\n  if (via_c(41) != 42) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// `and`s and `or`s of a bit test and a comparison (arm64: `tst` then `ccmp`), the bit test on either side,
// and a chain's result returned in place.
@test
fn chains_that_start_with_a_bit_test_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @pow2 fn global
sym @either fn global
fn @pow2
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = icmp.ne v0, v1
  v4 = sub.i32 v0, v2
  v5 = and.i32 v0, v4
  v6 = icmp.eq v5, v1
  v7 = and.i8 v3, v6
  ret v7
fn @either
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = iconst.i64 7
  v3 = iconst.i64 0
  v4 = iconst.i64 100
  v5 = and.i64 v0, v2
  v6 = icmp.ne v5, v3
  v7 = icmp.sgt v1, v4
  v8 = or.i8 v6, v7
  ret v8
)";
    let drv = "#include <stdint.h>\nuint8_t pow2(uint32_t);\nuint8_t either(int64_t, int64_t);\nint main(void) {\n  if (pow2(0) != 0 || pow2(1) != 1 || pow2(64) != 1 || pow2(96) != 0 || pow2(0x80000000u) != 1) return 1;\n  if (either(8, 5) != 0 || either(9, 5) != 1 || either(8, 101) != 1 || either(16, -5) != 0) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Bit reversals of 8, 16, 32 and 64 bits (arm64 `rbit`, shifted down for the narrow ones).
@test
fn bit_reversals_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @r8 fn global
sym @r16 fn global
sym @r32 fn global
sym @r64 fn global
fn @r8
  sig (i8) -> i8
b0(v0: i8):
  v1 = bitrev.i8 v0
  ret v1
fn @r16
  sig (i16) -> i16
b0(v0: i16):
  v1 = bitrev.i16 v0
  ret v1
fn @r32
  sig (i32) -> i32
b0(v0: i32):
  v1 = bitrev.i32 v0
  ret v1
fn @r64
  sig (i64) -> i64
b0(v0: i64):
  v1 = bitrev.i64 v0
  ret v1
)";
    let drv = "#include <stdint.h>\nuint8_t r8(uint8_t);\nuint16_t r16(uint16_t);\nuint32_t r32(uint32_t);\nuint64_t r64(uint64_t);\nint main(void) {\n  if (r8(0x01) != 0x80 || r8(0x0F) != 0xF0) return 1;\n  if (r16(0x0001) != 0x8000 || r16(0x1234) != 0x2C48) return 2;\n  if (r32(0x12345678u) != 0x1E6A2C48u) return 3;\n  if (r64(1) != 0x8000000000000000ull || r64(0x00000000000000F0ull) != 0x0F00000000000000ull) return 4;\n  return 0;\n}\n";
    if tgt::host_isa() == tgt::axis_index("aarch64", true) {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Loads and stores at an index that is a 32-bit value zero- or sign-extended (arm64 `uxtw`, `sxtw`; a
// negative index), or an 8- or 16-bit parameter zero-extended (Apple arm64: the caller extended it).
@test
fn extended_indexes_address_right() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @ld32 fn global
sym @lds32 fn global
sym @st32 fn global
sym @ld8 fn global
sym @ld16 fn global
fn @ld32
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = zext.i64 v1
  v3 = ptradd v0, v2 * 4
  v4 = load.i32 v3 align 2
  ret v4
fn @lds32
  sig (ptr, i32) -> i64
b0(v0: ptr, v1: i32):
  v2 = sext.i64 v1
  v3 = ptradd v0, v2 * 8
  v4 = load.i64 v3 align 3
  ret v4
fn @st32
  sig (ptr, i32, i16) -> void
b0(v0: ptr, v1: i32, v2: i16):
  v3 = zext.i64 v1
  v4 = ptradd v0, v3 * 2
  store v2, v4 align 1
  ret
fn @ld8
  sig (ptr, i8) -> i32
b0(v0: ptr, v1: i8):
  v2 = zext.i64 v1
  v3 = ptradd v0, v2 * 4
  v4 = load.i32 v3 align 2
  ret v4
fn @ld16
  sig (ptr, i16) -> i32
b0(v0: ptr, v1: i16):
  v2 = zext.i64 v1
  v3 = ptradd v0, v2 * 4
  v4 = load.i32 v3 align 2
  ret v4
)";
    let drv = "#include <stdint.h>\nint32_t ld32(const int32_t *, uint32_t);\nint64_t lds32(const int64_t *, int32_t);\nvoid st32(int16_t *, uint32_t, int16_t);\nint32_t ld8(const int32_t *, uint8_t);\nint32_t ld16(const int32_t *, uint16_t);\nstatic int32_t a[70000];\nstatic int64_t w[9] = {1, 2, 3, 4, 5, 6, 7, 8, 9};\nstatic int16_t h[8];\nint main(void) {\n  for (int i = 0; i < 70000; i++) a[i] = i * 3;\n  if (ld32(a, 65537) != 196611) return 1;\n  if (lds32(w + 4, -3) != 2 || lds32(w + 4, 4) != 9) return 2;\n  st32(h, 5, -7);\n  if (h[5] != -7 || h[4] != 0) return 3;\n  if (ld8(a, 255) != 765) return 4;\n  if (ld16(a, 65535) != 196605) return 5;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// Indirect calls whose target is in a register no argument takes, in one an argument takes (moved first),
// and a sibling one, each reading its arguments right.
@test
fn indirect_calls_through_registers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @via3 fn global
sym @via0 fn global
sym @tail fn global
fn @via3
  sig (i64, i64, ptr) -> i64
b0(v0: i64, v1: i64, v2: ptr):
  v3 = call.ind.i64 v2(v0, v1) : (i64, i64) -> i64
  v4 = iconst.i64 1
  v5 = add.i64 v3, v4
  ret v5
fn @via0
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = call.ind.i64 v0(v2, v1) : (i64, i64) -> i64
  v4 = iconst.i64 2
  v5 = mul.i64 v3, v4
  ret v5
fn @tail
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = call.ind.i64 v0(v2, v1) : (i64, i64) -> i64
  ret v3
)";
    let drv = "#include <stdint.h>\ntypedef int64_t (*F)(int64_t, int64_t);\nint64_t via3(int64_t, int64_t, F);\nint64_t via0(F, int64_t, int64_t);\nint64_t tail(F, int64_t, int64_t);\nstatic int64_t sub(int64_t a, int64_t b) { return a - b; }\nint main(void) {\n  if (via3(10, 3, sub) != 8) return 1;\n  if (via0(sub, 10, 3) != -14) return 2;\n  if (tail(sub, 10, 3) != -7) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_native_with(lir, drv, TAIL), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Sums, minimums, maximums, `and`s, `or`s and `xor`s of a vector's integer lanes (arm64: `addv`, `addp`,
// `smaxv`, `uminv` and the like in v registers; x86-64: halves combined in xmm registers,
// `reduce_halves`): lanes of 1, 2, 4 and 8 bytes, signed and unsigned.
@test
fn vector_reductions_in_registers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @reds fn global
fn @reds
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v0 align 2
  v3 = vop.reduce_add.i32 (v2)
  v4 = vop.reduce_max.s.i32 (v2)
  v5 = vop.reduce_min.i32 (v2)
  v6 = load.v16i8 v0 align 0
  v7 = vop.reduce_add.i8 (v6)
  v8 = vop.reduce_min.s.i8 (v6)
  v9 = vop.reduce_max.i8 (v6)
  v10 = load.v8i16 v0 align 1
  v11 = vop.reduce_add.i16 (v10)
  v12 = load.v2i64 v0 align 3
  v13 = vop.reduce_add.i64 (v12)
  v14 = load.v2i32 v0 align 2
  v15 = vop.reduce_add.i32 (v14)
  v16 = vop.reduce_max.s.i32 (v14)
  v17 = vop.reduce_and.i32 (v2)
  v18 = vop.reduce_or.i8 (v6)
  v19 = vop.reduce_xor.i16 (v10)
  v20 = vop.reduce_xor.i64 (v12)
  store v17, v1+40 align 2
  store v18, v1+44 align 0
  store v19, v1+46 align 1
  store v20, v1+48 align 3
  store v3, v1 align 2
  store v4, v1+4 align 2
  store v5, v1+8 align 2
  store v7, v1+12 align 0
  store v8, v1+13 align 0
  store v9, v1+14 align 0
  store v11, v1+16 align 1
  store v13, v1+24 align 3
  store v15, v1+32 align 2
  store v16, v1+36 align 2
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid reds(const void *, void *);\nint main(void) {\n  int32_t w[4] = {7, -3, 100, -40};\n  unsigned char o[56];\n  reds(w, o);\n  int32_t s, mx, mn; int8_t bs, bmn; uint8_t bmx; int16_t hs; int64_t ds; int32_t ps, pm;\n  memcpy(&s, o, 4); memcpy(&mx, o + 4, 4); memcpy(&mn, o + 8, 4);\n  memcpy(&bs, o + 12, 1); memcpy(&bmn, o + 13, 1); memcpy(&bmx, o + 14, 1);\n  memcpy(&hs, o + 16, 2); memcpy(&ds, o + 24, 8); memcpy(&ps, o + 32, 4); memcpy(&pm, o + 36, 4);\n  if (s != 64 || mx != 100 || mn != 7) return 1;\n  const uint8_t *b = (const uint8_t *)w;\n  int bsum = 0, bmin = 127, bmax = 0;\n  for (int i = 0; i < 16; i++) { bsum += b[i]; if ((int8_t)b[i] < bmin) bmin = (int8_t)b[i]; if (b[i] > bmax) bmax = b[i]; }\n  if (bs != (int8_t)bsum || bmn != bmin || bmx != bmax) return 2;\n  const int16_t *h = (const int16_t *)w;\n  int hsum = 0;\n  for (int i = 0; i < 8; i++) hsum += h[i];\n  if (hs != (int16_t)hsum) return 3;\n  const int64_t *d = (const int64_t *)w;\n  if (ds != (int64_t)((uint64_t)d[0] + (uint64_t)d[1])) return 4;\n  if (ps != 4 || pm != 7) return 5;\n  int32_t ra; uint8_t ro; int16_t rx; int64_t rq;\n  memcpy(&ra, o + 40, 4); memcpy(&ro, o + 44, 1); memcpy(&rx, o + 46, 2); memcpy(&rq, o + 48, 8);\n  if (ra != (w[0] & w[1] & w[2] & w[3])) return 6;\n  uint8_t bo = 0; for (int i = 0; i < 16; i++) bo |= b[i];\n  if (ro != bo) return 7;\n  int16_t hx = 0; for (int i = 0; i < 8; i++) hx ^= h[i];\n  if (rx != hx) return 8;\n  if (rq != (d[0] ^ d[1])) return 9;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A body compiled for AVX2 takes the VEX form of every SSE operation (`x::Code.vex`): beside a 32-byte
// vector in a ymm register the legacy encoding costs a state transition, or a false dependency, on each
// instruction. The scalar sum, the 16-byte sum and their loads have no legacy encoding there; the
// baseline object has them.
@test
fn sse_operations_of_an_avx_body_take_vex_forms() {
    let lir = M"(lir ptr 8
sym @mixed fn global
fn @mixed
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8f32 v0 align 0
  v3 = load.v4f32 v0+32 align 0
  v4 = load.f32 v0+48 align 2
  v5 = load.f32 v0+52 align 2
  v6 = fadd.v8f32 v2, v2
  v7 = fadd.v4f32 v3, v3
  v8 = fadd.f32 v4, v5
  store v6, v1 align 0
  store v7, v1+32 align 0
  store v8, v1+48 align 2
  ret
)";
    // `addss` (F3 0F 58) and `movss` (F3 0F 10, 11), a REX prefix before the escape for xmm8..xmm15.
    for wide in 0..2u32 {
        let mut obj = Vector::<u8>::new();
        assert(
            object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), wide * WIDE, &mut obj),
            "the object",
        );
        let mut legacy: u32 = 0;
        let mut vex: u32 = 0;
        for i in 0..obj.len() - 4 {
            let e = i + 1 + ((obj[i + 1] & 0xF0) == 0x40) as usize;
            legacy += (obj[i] == 0xF3 && obj[e] == 0x0F && (obj[e + 1] == 0x58 || obj[e + 1] == 0x10 || obj[e + 1] == 0x11)) as u32;
            // `add` after a VEX prefix of map 0F: `vaddps` of 32 and of 16 bytes, `vaddss`.
            vex += (obj[i] == 0xC5 && obj[i + 2] == 0x58 || obj[i] == 0xC4 && (obj[i + 1] & 0x1F) == 1 && obj[i + 3] == 0x58) as u32;
        }
        assert_eq(legacy != 0, wide == 0);
        assert_eq(vex, wide * 3);
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(void mixed(const float *, float *);
int main(void) {
  float in[14], o[14];
  for (int k = 0; k < 14; k++) in[k] = k + 1;
  mixed(in, o);
  for (int k = 0; k < 12; k++) if (o[k] != 2 * in[k]) return k + 1;
  return o[12] != in[12] + in[13];
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
}

// The reductions of 32-byte vectors: with AVX2 the upper half combines onto the lower one in a ymm
// register's halves (`reduce_wide`: VEXTRACTF128), then the 16 bytes reduce as an xmm register's; a float
// sum by halves adds lane k + 4 (k + 2 of doubles) onto lane k first. A minimum or maximum of 8-byte lanes
// takes each half's lane by VPCMPGTQ's mask (VPBLENDVB), the sign bits flipped when unsigned. Each gives
// the C result.
@test
fn reductions_of_32_byte_vectors_run() {
    let lir = M"(lir ptr 8
sym @wr fn global
fn @wr
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8i32 v0 align 0
  v3 = vop.reduce_add.i32 (v2)
  v4 = vop.reduce_max.s.i32 (v2)
  v5 = vop.reduce_min.i32 (v2)
  v6 = vop.reduce_and.i32 (v2)
  v7 = load.v32i8 v0 align 0
  v8 = vop.reduce_add.i8 (v7)
  v9 = vop.reduce_max.i8 (v7)
  v10 = vop.reduce_min.s.i8 (v7)
  v11 = vop.reduce_or.i8 (v7)
  v12 = load.v16i16 v0 align 0
  v13 = vop.reduce_add.i16 (v12)
  v14 = vop.reduce_min.s.i16 (v12)
  v15 = vop.reduce_max.i16 (v12)
  v16 = vop.reduce_xor.i16 (v12)
  v17 = load.v4i64 v0 align 0
  v18 = vop.reduce_add.i64 (v17)
  v19 = vop.reduce_xor.i64 (v17)
  v20 = vop.reduce_min.s.i64 (v17)
  v21 = vop.reduce_max.i64 (v17)
  v22 = load.v8f32 v0+32 align 0
  v23 = vop.reduce_add_tree.f32 (v22)
  v24 = load.v4f64 v0+64 align 0
  v25 = vop.reduce_add_tree.f64 (v24)
  v26 = vop.reduce_max.s.i64 (v17)
  v27 = vop.reduce_min.i64 (v17)
  store v3, v1 align 2
  store v4, v1+4 align 2
  store v5, v1+8 align 2
  store v6, v1+12 align 2
  store v8, v1+16 align 0
  store v9, v1+17 align 0
  store v10, v1+18 align 0
  store v11, v1+19 align 0
  store v13, v1+20 align 1
  store v14, v1+22 align 1
  store v15, v1+24 align 1
  store v16, v1+26 align 1
  store v18, v1+32 align 3
  store v19, v1+40 align 3
  store v20, v1+48 align 3
  store v21, v1+56 align 3
  store v23, v1+64 align 2
  store v25, v1+72 align 3
  store v26, v1+80 align 3
  store v27, v1+88 align 3
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), WIDE, &mut obj),
        "the AVX2 object",
    );
    assert(holds_vex3(&obj, 0x19, 1), "vextractf128");
    // VPCMPGTQ (VEX map 0F38, opcode 37) and VPBLENDVB (map 0F3A, opcode 4C), each on registers.
    let mut gt: u32 = 0;
    let mut blend: u32 = 0;
    for i in 0..obj.len() - 4 {
        let c4 = obj[i] == 0xC4 && obj[i + 4] >= 0xC0;
        gt += (c4 && (obj[i + 1] & 0x1F) == 2 && obj[i + 3] == 0x37) as u32;
        blend += (c4 && (obj[i + 1] & 0x1F) == 3 && obj[i + 3] == 0x4C) as u32;
    }
    assert_eq(gt, 4);
    assert_eq(blend, 4);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void wr(const void *, void *);
#define RED(T, n, op, at) { T x[n], r; memcpy(x, in, 32); r = x[0]; for (int k = 1; k < n; k++) r = op; if (memcmp(o + at, &r, sizeof r) != 0) return at + 1; }
int main(void) {
  unsigned char in[96], o[96];
  for (int k = 0; k < 32; k++) in[k] = (unsigned char)(k * 73 + 41);
  float f[8];
  double d[4];
  for (int k = 0; k < 8; k++) f[k] = 0.1f * (float)(k * 5 % 7) - 0.37f;
  for (int k = 0; k < 4; k++) d[k] = 0.1 * (double)(k * 3 % 5) - 0.23;
  memcpy(in + 32, f, 32);
  memcpy(in + 64, d, 32);
  memset(o, 0, sizeof o);
  wr(in, o);
  RED(uint32_t, 8, r + x[k], 0)
  RED(int32_t, 8, x[k] > r ? x[k] : r, 4)
  RED(uint32_t, 8, x[k] < r ? x[k] : r, 8)
  RED(uint32_t, 8, r & x[k], 12)
  RED(uint8_t, 32, (uint8_t)(r + x[k]), 16)
  RED(uint8_t, 32, x[k] > r ? x[k] : r, 17)
  RED(int8_t, 32, x[k] < r ? x[k] : r, 18)
  RED(uint8_t, 32, r | x[k], 19)
  RED(uint16_t, 16, (uint16_t)(r + x[k]), 20)
  RED(int16_t, 16, x[k] < r ? x[k] : r, 22)
  RED(uint16_t, 16, x[k] > r ? x[k] : r, 24)
  RED(uint16_t, 16, r ^ x[k], 26)
  RED(uint64_t, 4, r + x[k], 32)
  RED(uint64_t, 4, r ^ x[k], 40)
  RED(int64_t, 4, x[k] < r ? x[k] : r, 48)
  RED(uint64_t, 4, x[k] > r ? x[k] : r, 56)
  RED(int64_t, 4, x[k] > r ? x[k] : r, 80)
  RED(uint64_t, 4, x[k] < r ? x[k] : r, 88)
  for (int h = 4; h != 0; h /= 2)
    for (int j = 0; j < h; j++) f[j] = f[j] + f[j + h];
  for (int h = 2; h != 0; h /= 2)
    for (int j = 0; j < h; j++) d[j] = d[j] + d[j + h];
  if (memcmp(o + 64, &f[0], 4) != 0) return 65;
  if (memcmp(o + 72, &d[0], 8) != 0) return 73;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_zmm(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// The minimum and maximum of a vector's integer lanes and the lanes' minimum and maximum of two vectors,
// signed and unsigned, of every lane width (x86-64: `pminsw`, `pmaxub`, SSE4.1's and AVX2's `pmin`/`pmax`
// (`pmaxud` in the SSE4.1 object), else a `pcmpgt` mask; 64-bit lanes by one `cmov`), in xmm and in ymm
// registers.
@test
fn vector_minimums_and_maximums_of_every_lane_width_run() {
    let lir = M"(lir ptr 8
sym @mm fn global
fn @mm
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i8 v0 align 0
  v4 = load.v16i8 v1 align 0
  v5 = vop.reduce_min.s.i8 (v3)
  v6 = vop.reduce_max.s.i8 (v3)
  v7 = vop.reduce_min.i8 (v3)
  v8 = vop.reduce_max.i8 (v3)
  v9 = vop.min.s.v16i8 (v3, v4)
  v10 = vop.max.s.v16i8 (v3, v4)
  v11 = vop.min.v16i8 (v3, v4)
  v12 = vop.max.v16i8 (v3, v4)
  v13 = load.v8i16 v0 align 0
  v14 = load.v8i16 v1 align 0
  v15 = vop.reduce_min.s.i16 (v13)
  v16 = vop.reduce_max.s.i16 (v13)
  v17 = vop.reduce_min.i16 (v13)
  v18 = vop.reduce_max.i16 (v13)
  v19 = vop.min.s.v8i16 (v13, v14)
  v20 = vop.max.s.v8i16 (v13, v14)
  v21 = vop.min.v8i16 (v13, v14)
  v22 = vop.max.v8i16 (v13, v14)
  v23 = load.v4i32 v0 align 0
  v24 = load.v4i32 v1 align 0
  v25 = vop.reduce_min.s.i32 (v23)
  v26 = vop.reduce_max.s.i32 (v23)
  v27 = vop.reduce_min.i32 (v23)
  v28 = vop.reduce_max.i32 (v23)
  v29 = vop.min.s.v4i32 (v23, v24)
  v30 = vop.max.s.v4i32 (v23, v24)
  v31 = vop.min.v4i32 (v23, v24)
  v32 = vop.max.v4i32 (v23, v24)
  v33 = load.v2i64 v0 align 0
  v34 = load.v2i64 v1 align 0
  v35 = vop.reduce_min.s.i64 (v33)
  v36 = vop.reduce_max.s.i64 (v33)
  v37 = vop.reduce_min.i64 (v33)
  v38 = vop.reduce_max.i64 (v33)
  store v5, v2+0 align 0
  store v6, v2+8 align 0
  store v7, v2+16 align 0
  store v8, v2+24 align 0
  store v9, v2+128 align 0
  store v10, v2+144 align 0
  store v11, v2+160 align 0
  store v12, v2+176 align 0
  store v15, v2+32 align 0
  store v16, v2+40 align 0
  store v17, v2+48 align 0
  store v18, v2+56 align 0
  store v19, v2+192 align 0
  store v20, v2+208 align 0
  store v21, v2+224 align 0
  store v22, v2+240 align 0
  store v25, v2+64 align 0
  store v26, v2+72 align 0
  store v27, v2+80 align 0
  store v28, v2+88 align 0
  store v29, v2+256 align 0
  store v30, v2+272 align 0
  store v31, v2+288 align 0
  store v32, v2+304 align 0
  store v35, v2+96 align 0
  store v36, v2+104 align 0
  store v37, v2+112 align 0
  store v38, v2+120 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), SSE41, &mut obj),
        "the SSE4.1 object",
    );
    let mut pmaxud = false;
    for x in 0..obj.len() - 3 {
        pmaxud = pmaxud || obj[x] == 0x66 && obj[x + 1] == 0x0F && obj[x + 2] == 0x38 && obj[x + 3] == 0x3F;
    }
    assert(pmaxud, "pmaxud");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid mm(const void *, const void *, void *);\n#define RED(T, n, at) { T x[n]; memcpy(x, a, 16); T lo = x[0], hi = x[0]; for (int i = 1; i < n; i++) { if (x[i] < lo) lo = x[i]; if (x[i] > hi) hi = x[i]; } T r0, r1; memcpy(&r0, o + at, sizeof(T)); memcpy(&r1, o + at + 8, sizeof(T)); if (r0 != lo || r1 != hi) return at / 8 + 1; }\n#define LANE(T, n, at) { T x[n], y[n], r[n]; memcpy(x, a, 16); memcpy(y, b, 16); memcpy(r, o + at, 16); for (int i = 0; i < n; i++) if (r[i] != (x[i] < y[i] ? x[i] : y[i])) return at / 16 + 40; memcpy(r, o + at + 16, 16); for (int i = 0; i < n; i++) if (r[i] != (x[i] > y[i] ? x[i] : y[i])) return at / 16 + 60; }\nint main(void) {\n  unsigned char a[16], b[16], o[320];\n  for (int i = 0; i < 16; i++) { a[i] = (unsigned char)(i * 73 + 129); b[i] = (unsigned char)(i * 151 + 7); }\n  mm(a, b, o);\n  RED(int8_t, 16, 0) RED(uint8_t, 16, 16) RED(int16_t, 8, 32) RED(uint16_t, 8, 48)\n  RED(int32_t, 4, 64) RED(uint32_t, 4, 80) RED(int64_t, 2, 96) RED(uint64_t, 2, 112)\n  LANE(int8_t, 16, 128) LANE(uint8_t, 16, 160) LANE(int16_t, 8, 192) LANE(uint16_t, 8, 224)\n  LANE(int32_t, 4, 256) LANE(uint32_t, 4, 288)\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
    let wide = M"(lir ptr 8
sym @mm fn global
fn @mm
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v32i8 v0 align 0
  v4 = load.v32i8 v1 align 0
  v5 = vop.min.s.v32i8 (v3, v4)
  v6 = vop.max.s.v32i8 (v3, v4)
  v7 = vop.min.v32i8 (v3, v4)
  v8 = vop.max.v32i8 (v3, v4)
  v9 = load.v16i16 v0 align 0
  v10 = load.v16i16 v1 align 0
  v11 = vop.min.s.v16i16 (v9, v10)
  v12 = vop.max.s.v16i16 (v9, v10)
  v13 = vop.min.v16i16 (v9, v10)
  v14 = vop.max.v16i16 (v9, v10)
  v15 = load.v8i32 v0 align 0
  v16 = load.v8i32 v1 align 0
  v17 = vop.min.s.v8i32 (v15, v16)
  v18 = vop.max.s.v8i32 (v15, v16)
  v19 = vop.min.v8i32 (v15, v16)
  v20 = vop.max.v8i32 (v15, v16)
  store v5, v2+0 align 0
  store v6, v2+32 align 0
  store v7, v2+64 align 0
  store v8, v2+96 align 0
  store v11, v2+128 align 0
  store v12, v2+160 align 0
  store v13, v2+192 align 0
  store v14, v2+224 align 0
  store v17, v2+256 align 0
  store v18, v2+288 align 0
  store v19, v2+320 align 0
  store v20, v2+352 align 0
  ret
)";
    let wdrv = "#include <stdint.h>\n#include <string.h>\nvoid mm(const void *, const void *, void *);\n#define LANE(T, n, at) { T x[n], y[n], r[n]; memcpy(x, a, 32); memcpy(y, b, 32); memcpy(r, o + at, 32); for (int i = 0; i < n; i++) if (r[i] != (x[i] < y[i] ? x[i] : y[i])) return at / 32 + 1; memcpy(r, o + at + 32, 32); for (int i = 0; i < n; i++) if (r[i] != (x[i] > y[i] ? x[i] : y[i])) return at / 32 + 20; }\nint main(void) {\n  unsigned char a[32], b[32], o[384];\n  for (int i = 0; i < 32; i++) { a[i] = (unsigned char)(i * 73 + 129); b[i] = (unsigned char)(i * 151 + 7); }\n  mm(a, b, o);\n  LANE(int8_t, 32, 0) LANE(uint8_t, 32, 64) LANE(int16_t, 16, 128) LANE(uint16_t, 16, 192)\n  LANE(int32_t, 8, 256) LANE(uint32_t, 8, 320)\n  return 0;\n}\n";
    assert_eq(run_wide(wide, wdrv), 0);
}

// Whether any lane of an 8-byte lane mask is set (`vop.reduce_or` compared with 0): arm64's UMAXV takes 8
// and 16-bit lanes, two 32-bit lanes another form.
@test
fn any_lane_of_a_narrow_mask_runs() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @anyn fn global
fn @anyn
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = iconst.i32 0
  v3 = load.v8i8 v0 align 0
  v4 = load.v8i8 v1 align 0
  v5 = vcmp.eq.v8i8 v3, v4
  v6 = vcmp.ult.v8i8 v3, v4
  v7 = or.v8i8 v5, v6
  v8 = vop.reduce_or.i8 (v5)
  v9 = iconst.i8 0
  v10 = icmp.ne v8, v9
  v11 = vop.reduce_or.i8 (v7)
  v12 = iconst.i8 0
  v13 = icmp.ne v11, v12
  v14 = load.v4i16 v0 align 0
  v15 = load.v4i16 v1 align 0
  v16 = vcmp.eq.v4i16 v14, v15
  v17 = vcmp.ult.v4i16 v14, v15
  v18 = or.v4i16 v16, v17
  v19 = vop.reduce_or.i16 (v16)
  v20 = iconst.i16 0
  v21 = icmp.ne v19, v20
  v22 = vop.reduce_or.i16 (v18)
  v23 = iconst.i16 0
  v24 = icmp.ne v22, v23
  v25 = load.v2i32 v0 align 0
  v26 = load.v2i32 v1 align 0
  v27 = vcmp.eq.v2i32 v25, v26
  v28 = vcmp.ult.v2i32 v25, v26
  v29 = or.v2i32 v27, v28
  v30 = vop.reduce_or.i32 (v27)
  v31 = iconst.i32 0
  v32 = icmp.ne v30, v31
  v33 = vop.reduce_or.i32 (v29)
  v34 = iconst.i32 0
  v35 = icmp.ne v33, v34
  v36 = zext.i32 v10
  v37 = iconst.i32 0
  v38 = shl.i32 v36, v37
  v39 = or.i32 v2, v38
  v40 = zext.i32 v13
  v41 = iconst.i32 1
  v42 = shl.i32 v40, v41
  v43 = or.i32 v39, v42
  v44 = zext.i32 v21
  v45 = iconst.i32 2
  v46 = shl.i32 v44, v45
  v47 = or.i32 v43, v46
  v48 = zext.i32 v24
  v49 = iconst.i32 3
  v50 = shl.i32 v48, v49
  v51 = or.i32 v47, v50
  v52 = zext.i32 v32
  v53 = iconst.i32 4
  v54 = shl.i32 v52, v53
  v55 = or.i32 v51, v54
  v56 = zext.i32 v35
  v57 = iconst.i32 5
  v58 = shl.i32 v56, v57
  v59 = or.i32 v55, v58
  ret v59
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nint32_t anyn(const void *, const void *);\n#define T(U, at) { U x[8 / sizeof(U)], y[8 / sizeof(U)]; memcpy(x, a, 8); memcpy(y, b, 8); int e = 0, o = 0; for (unsigned i = 0; i < 8 / sizeof(U); i++) { e |= x[i] == y[i]; o |= x[i] < y[i] || x[i] == y[i]; } want |= e << at | o << (at + 1); }\nstatic int check(const unsigned char *a, const unsigned char *b) {\n  int want = 0;\n  T(uint8_t, 0) T(uint16_t, 2) T(uint32_t, 4)\n  return anyn(a, b) == want;\n}\nint main(void) {\n  unsigned char a[8], b[8];\n  for (int i = 0; i < 8; i++) { a[i] = (unsigned char)(i * 37 + 3); b[i] = a[i]; }\n  if (!check(a, b)) return 1;\n  for (int i = 0; i < 8; i++) b[i] = (unsigned char)(a[i] - 1);\n  if (!check(a, b)) return 2;\n  b[7] = a[7];\n  if (!check(a, b)) return 3;\n  b[7] = (unsigned char)(a[7] + 1);\n  if (!check(a, b)) return 4;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_sse41(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Whether any lane of a lane mask is set (`vop.reduce_or` compared with 0) of comparisons of every lane
// width and their `and`, `or` and `xor` (x86-64: `pmovmskb` and `test`, AVX2's `vpmovmskb` for 32 bytes).
@test
fn any_lane_of_a_mask_runs() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @anyl fn global
fn @anyl
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = load.v16i8 v0 align 0
  v5 = load.v16i8 v1 align 0
  v6 = vcmp.eq.v16i8 v4, v5
  v7 = vcmp.sgt.v16i8 v4, v5
  v8 = vcmp.ult.v16i8 v4, v5
  v9 = and.v16i8 v6, v7
  v10 = or.v16i8 v8, v6
  v11 = xor.v16i8 v6, v7
  v12 = vop.reduce_or.i8 (v6)
  v13 = iconst.i8 0
  v14 = icmp.ne v12, v13
  v15 = vop.reduce_or.i8 (v9)
  v16 = iconst.i8 0
  v17 = icmp.ne v15, v16
  v18 = vop.reduce_or.i8 (v10)
  v19 = iconst.i8 0
  v20 = icmp.ne v18, v19
  v21 = vop.reduce_or.i8 (v11)
  v22 = iconst.i8 0
  v23 = icmp.ne v21, v22
  v24 = load.v8i16 v0 align 0
  v25 = load.v8i16 v1 align 0
  v26 = vcmp.eq.v8i16 v24, v25
  v27 = vcmp.sgt.v8i16 v24, v25
  v28 = vcmp.ult.v8i16 v24, v25
  v29 = and.v8i16 v26, v27
  v30 = or.v8i16 v28, v26
  v31 = xor.v8i16 v26, v27
  v32 = vop.reduce_or.i16 (v26)
  v33 = iconst.i16 0
  v34 = icmp.ne v32, v33
  v35 = vop.reduce_or.i16 (v29)
  v36 = iconst.i16 0
  v37 = icmp.ne v35, v36
  v38 = vop.reduce_or.i16 (v30)
  v39 = iconst.i16 0
  v40 = icmp.ne v38, v39
  v41 = vop.reduce_or.i16 (v31)
  v42 = iconst.i16 0
  v43 = icmp.ne v41, v42
  v44 = load.v4i32 v0 align 0
  v45 = load.v4i32 v1 align 0
  v46 = vcmp.eq.v4i32 v44, v45
  v47 = vcmp.sgt.v4i32 v44, v45
  v48 = vcmp.ult.v4i32 v44, v45
  v49 = and.v4i32 v46, v47
  v50 = or.v4i32 v48, v46
  v51 = xor.v4i32 v46, v47
  v52 = vop.reduce_or.i32 (v46)
  v53 = iconst.i32 0
  v54 = icmp.ne v52, v53
  v55 = vop.reduce_or.i32 (v49)
  v56 = iconst.i32 0
  v57 = icmp.ne v55, v56
  v58 = vop.reduce_or.i32 (v50)
  v59 = iconst.i32 0
  v60 = icmp.ne v58, v59
  v61 = vop.reduce_or.i32 (v51)
  v62 = iconst.i32 0
  v63 = icmp.ne v61, v62
  v64 = load.v2i64 v0 align 0
  v65 = load.v2i64 v1 align 0
  v66 = vcmp.eq.v2i64 v64, v65
  v67 = vcmp.sgt.v2i64 v64, v65
  v68 = vcmp.ult.v2i64 v64, v65
  v69 = and.v2i64 v66, v67
  v70 = or.v2i64 v68, v66
  v71 = xor.v2i64 v66, v67
  v72 = vop.reduce_or.i64 (v66)
  v73 = iconst.i64 0
  v74 = icmp.ne v72, v73
  v75 = vop.reduce_or.i64 (v69)
  v76 = iconst.i64 0
  v77 = icmp.ne v75, v76
  v78 = vop.reduce_or.i64 (v70)
  v79 = iconst.i64 0
  v80 = icmp.ne v78, v79
  v81 = vop.reduce_or.i64 (v71)
  v82 = iconst.i64 0
  v83 = icmp.ne v81, v82
  v84 = zext.i32 v14
  v85 = iconst.i32 0
  v86 = shl.i32 v84, v85
  v87 = or.i32 v2, v86
  v88 = zext.i32 v17
  v89 = iconst.i32 1
  v90 = shl.i32 v88, v89
  v91 = or.i32 v87, v90
  v92 = zext.i32 v20
  v93 = iconst.i32 2
  v94 = shl.i32 v92, v93
  v95 = or.i32 v91, v94
  v96 = zext.i32 v23
  v97 = iconst.i32 3
  v98 = shl.i32 v96, v97
  v99 = or.i32 v95, v98
  v100 = zext.i32 v34
  v101 = iconst.i32 4
  v102 = shl.i32 v100, v101
  v103 = or.i32 v99, v102
  v104 = zext.i32 v37
  v105 = iconst.i32 5
  v106 = shl.i32 v104, v105
  v107 = or.i32 v103, v106
  v108 = zext.i32 v40
  v109 = iconst.i32 6
  v110 = shl.i32 v108, v109
  v111 = or.i32 v107, v110
  v112 = zext.i32 v43
  v113 = iconst.i32 7
  v114 = shl.i32 v112, v113
  v115 = or.i32 v111, v114
  v116 = zext.i32 v54
  v117 = iconst.i32 8
  v118 = shl.i32 v116, v117
  v119 = or.i32 v115, v118
  v120 = zext.i32 v57
  v121 = iconst.i32 9
  v122 = shl.i32 v120, v121
  v123 = or.i32 v119, v122
  v124 = zext.i32 v60
  v125 = iconst.i32 10
  v126 = shl.i32 v124, v125
  v127 = or.i32 v123, v126
  v128 = zext.i32 v63
  v129 = iconst.i32 11
  v130 = shl.i32 v128, v129
  v131 = or.i32 v127, v130
  v132 = zext.i32 v74
  v133 = iconst.i32 12
  v134 = shl.i32 v132, v133
  v135 = or.i32 v131, v134
  v136 = zext.i32 v77
  v137 = iconst.i32 13
  v138 = shl.i32 v136, v137
  v139 = or.i32 v135, v138
  v140 = zext.i32 v80
  v141 = iconst.i32 14
  v142 = shl.i32 v140, v141
  v143 = or.i32 v139, v142
  v144 = iconst.i32 32768
  br v83, b1, b2
b1:
  v145 = or.i32 v143, v144
  ret v145
b2:
  ret v143
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nint32_t anyl(const void *, const void *);\n#define T(S, U, at) { S x[16 / sizeof(S)], y[16 / sizeof(S)]; memcpy(x, a, 16); memcpy(y, b, 16); int e = 0, n = 0, o = 0, q = 0; for (unsigned i = 0; i < 16 / sizeof(S); i++) { int eq = x[i] == y[i], gt = x[i] > y[i]; e |= eq; n |= eq && gt; o |= (U)x[i] < (U)y[i] || eq; q |= eq != gt; } want |= e << at | n << (at + 1) | o << (at + 2) | q << (at + 3); }\nstatic int check(const unsigned char *a, const unsigned char *b) {\n  int want = 0;\n  T(int8_t, uint8_t, 0) T(int16_t, uint16_t, 4) T(int32_t, uint32_t, 8) T(int64_t, uint64_t, 12)\n  return anyl(a, b) == want;\n}\nint main(void) {\n  unsigned char a[16], b[16];\n  for (int i = 0; i < 16; i++) { a[i] = (unsigned char)(i * 37 + 3); b[i] = (unsigned char)(i * 37 + 3); }\n  if (!check(a, b)) return 1;\n  for (int i = 0; i < 16; i++) b[i] = (unsigned char)(a[i] + 1);\n  if (!check(a, b)) return 2;\n  b[16 - 1] = a[16 - 1];\n  if (!check(a, b)) return 3;\n  for (int i = 0; i < 16; i++) b[i] = (unsigned char)(a[i] - 1);\n  if (!check(a, b)) return 4;\n  b[0] = 0x80; a[0] = 0x7F;\n  if (!check(a, b)) return 5;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
    let wide = M"(lir ptr 8
sym @anyl fn global
fn @anyl
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = load.v32i8 v0 align 0
  v5 = load.v32i8 v1 align 0
  v6 = vcmp.eq.v32i8 v4, v5
  v7 = vcmp.sgt.v32i8 v4, v5
  v8 = vcmp.ult.v32i8 v4, v5
  v9 = and.v32i8 v6, v7
  v10 = or.v32i8 v8, v6
  v11 = xor.v32i8 v6, v7
  v12 = vop.reduce_or.i8 (v6)
  v13 = iconst.i8 0
  v14 = icmp.ne v12, v13
  v15 = vop.reduce_or.i8 (v9)
  v16 = iconst.i8 0
  v17 = icmp.ne v15, v16
  v18 = vop.reduce_or.i8 (v10)
  v19 = iconst.i8 0
  v20 = icmp.ne v18, v19
  v21 = vop.reduce_or.i8 (v11)
  v22 = iconst.i8 0
  v23 = icmp.ne v21, v22
  v24 = load.v16i16 v0 align 0
  v25 = load.v16i16 v1 align 0
  v26 = vcmp.eq.v16i16 v24, v25
  v27 = vcmp.sgt.v16i16 v24, v25
  v28 = vcmp.ult.v16i16 v24, v25
  v29 = and.v16i16 v26, v27
  v30 = or.v16i16 v28, v26
  v31 = xor.v16i16 v26, v27
  v32 = vop.reduce_or.i16 (v26)
  v33 = iconst.i16 0
  v34 = icmp.ne v32, v33
  v35 = vop.reduce_or.i16 (v29)
  v36 = iconst.i16 0
  v37 = icmp.ne v35, v36
  v38 = vop.reduce_or.i16 (v30)
  v39 = iconst.i16 0
  v40 = icmp.ne v38, v39
  v41 = vop.reduce_or.i16 (v31)
  v42 = iconst.i16 0
  v43 = icmp.ne v41, v42
  v44 = load.v8i32 v0 align 0
  v45 = load.v8i32 v1 align 0
  v46 = vcmp.eq.v8i32 v44, v45
  v47 = vcmp.sgt.v8i32 v44, v45
  v48 = vcmp.ult.v8i32 v44, v45
  v49 = and.v8i32 v46, v47
  v50 = or.v8i32 v48, v46
  v51 = xor.v8i32 v46, v47
  v52 = vop.reduce_or.i32 (v46)
  v53 = iconst.i32 0
  v54 = icmp.ne v52, v53
  v55 = vop.reduce_or.i32 (v49)
  v56 = iconst.i32 0
  v57 = icmp.ne v55, v56
  v58 = vop.reduce_or.i32 (v50)
  v59 = iconst.i32 0
  v60 = icmp.ne v58, v59
  v61 = vop.reduce_or.i32 (v51)
  v62 = iconst.i32 0
  v63 = icmp.ne v61, v62
  v64 = load.v4i64 v0 align 0
  v65 = load.v4i64 v1 align 0
  v66 = vcmp.eq.v4i64 v64, v65
  v67 = vcmp.sgt.v4i64 v64, v65
  v68 = vcmp.ult.v4i64 v64, v65
  v69 = and.v4i64 v66, v67
  v70 = or.v4i64 v68, v66
  v71 = xor.v4i64 v66, v67
  v72 = vop.reduce_or.i64 (v66)
  v73 = iconst.i64 0
  v74 = icmp.ne v72, v73
  v75 = vop.reduce_or.i64 (v69)
  v76 = iconst.i64 0
  v77 = icmp.ne v75, v76
  v78 = vop.reduce_or.i64 (v70)
  v79 = iconst.i64 0
  v80 = icmp.ne v78, v79
  v81 = vop.reduce_or.i64 (v71)
  v82 = iconst.i64 0
  v83 = icmp.ne v81, v82
  v84 = zext.i32 v14
  v85 = iconst.i32 0
  v86 = shl.i32 v84, v85
  v87 = or.i32 v2, v86
  v88 = zext.i32 v17
  v89 = iconst.i32 1
  v90 = shl.i32 v88, v89
  v91 = or.i32 v87, v90
  v92 = zext.i32 v20
  v93 = iconst.i32 2
  v94 = shl.i32 v92, v93
  v95 = or.i32 v91, v94
  v96 = zext.i32 v23
  v97 = iconst.i32 3
  v98 = shl.i32 v96, v97
  v99 = or.i32 v95, v98
  v100 = zext.i32 v34
  v101 = iconst.i32 4
  v102 = shl.i32 v100, v101
  v103 = or.i32 v99, v102
  v104 = zext.i32 v37
  v105 = iconst.i32 5
  v106 = shl.i32 v104, v105
  v107 = or.i32 v103, v106
  v108 = zext.i32 v40
  v109 = iconst.i32 6
  v110 = shl.i32 v108, v109
  v111 = or.i32 v107, v110
  v112 = zext.i32 v43
  v113 = iconst.i32 7
  v114 = shl.i32 v112, v113
  v115 = or.i32 v111, v114
  v116 = zext.i32 v54
  v117 = iconst.i32 8
  v118 = shl.i32 v116, v117
  v119 = or.i32 v115, v118
  v120 = zext.i32 v57
  v121 = iconst.i32 9
  v122 = shl.i32 v120, v121
  v123 = or.i32 v119, v122
  v124 = zext.i32 v60
  v125 = iconst.i32 10
  v126 = shl.i32 v124, v125
  v127 = or.i32 v123, v126
  v128 = zext.i32 v63
  v129 = iconst.i32 11
  v130 = shl.i32 v128, v129
  v131 = or.i32 v127, v130
  v132 = zext.i32 v74
  v133 = iconst.i32 12
  v134 = shl.i32 v132, v133
  v135 = or.i32 v131, v134
  v136 = zext.i32 v77
  v137 = iconst.i32 13
  v138 = shl.i32 v136, v137
  v139 = or.i32 v135, v138
  v140 = zext.i32 v80
  v141 = iconst.i32 14
  v142 = shl.i32 v140, v141
  v143 = or.i32 v139, v142
  v144 = iconst.i32 32768
  br v83, b1, b2
b1:
  v145 = or.i32 v143, v144
  ret v145
b2:
  ret v143
)";
    let wdrv = "#include <stdint.h>\n#include <string.h>\nint32_t anyl(const void *, const void *);\n#define T(S, U, at) { S x[32 / sizeof(S)], y[32 / sizeof(S)]; memcpy(x, a, 32); memcpy(y, b, 32); int e = 0, n = 0, o = 0, q = 0; for (unsigned i = 0; i < 32 / sizeof(S); i++) { int eq = x[i] == y[i], gt = x[i] > y[i]; e |= eq; n |= eq && gt; o |= (U)x[i] < (U)y[i] || eq; q |= eq != gt; } want |= e << at | n << (at + 1) | o << (at + 2) | q << (at + 3); }\nstatic int check(const unsigned char *a, const unsigned char *b) {\n  int want = 0;\n  T(int8_t, uint8_t, 0) T(int16_t, uint16_t, 4) T(int32_t, uint32_t, 8) T(int64_t, uint64_t, 12)\n  return anyl(a, b) == want;\n}\nint main(void) {\n  unsigned char a[32], b[32];\n  for (int i = 0; i < 32; i++) { a[i] = (unsigned char)(i * 37 + 3); b[i] = (unsigned char)(i * 37 + 3); }\n  if (!check(a, b)) return 1;\n  for (int i = 0; i < 32; i++) b[i] = (unsigned char)(a[i] + 1);\n  if (!check(a, b)) return 2;\n  b[32 - 1] = a[32 - 1];\n  if (!check(a, b)) return 3;\n  for (int i = 0; i < 32; i++) b[i] = (unsigned char)(a[i] - 1);\n  if (!check(a, b)) return 4;\n  b[0] = 0x80; a[0] = 0x7F;\n  if (!check(a, b)) return 5;\n  return 0;\n}\n";
    assert_eq(run_wide(wide, wdrv), 0);
}

// A vector difference whose second operand dies there while the first lives on (x86-64: the result may
// take the second's register only for an operation that commutes).
@test
fn a_vector_difference_whose_second_operand_dies_runs() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @vdiff fn global
fn @vdiff
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v2i64 v0 align 3
  v4 = load.v2i64 v1 align 3
  v5 = vop.wrapping_sub.v2i64 (v3, v4)
  v6 = vop.wrapping_add.v2i64 (v3, v5)
  store v6, v2 align 3
  store v5, v2+16 align 3
  ret
)";
    let drv = "#include <stdint.h>\nvoid vdiff(const int64_t *, const int64_t *, int64_t *);\nint main(void) {\n  int64_t a[2] = {1000003, -77}, b[2] = {5, 900000000001}, o[4];\n  vdiff(a, b, o);\n  for (int i = 0; i < 2; i++) { if (o[2 + i] != a[i] - b[i] || o[i] != a[i] + (a[i] - b[i])) return 1 + i; }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A loop's vector accumulator added to a load that dies there, the accumulator first and second (x86-64:
// the sum takes the accumulator's register or the load's, `def_shared` and `def_over`).
@test
fn a_vector_accumulator_and_a_dying_load_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @vsum fn global
fn @vsum
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = wconst.v2i64 0x0, 0x0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v2, v2)
b1(v5: i64, v6: v2i64, v7: v2i64):
  v8 = ptradd v0, v5 * 16
  v9 = load.v2i64 v8 align 3
  v10 = load.v2i64 v8 align 3
  v11 = add.v2i64 v6, v9
  v12 = xor.v2i64 v10, v7
  v13 = add.i64 v5, v4
  v14 = icmp.ult v13, v1
  br v14, b1(v13, v11, v12), b2
b2:
  v15 = vop.reduce_add.i64 (v11)
  v16 = vop.reduce_xor.i64 (v12)
  v17 = add.i64 v15, v16
  ret v17
)";
    let drv = "#include <stdint.h>\nint64_t vsum(const int64_t *, int64_t);\nint main(void) {\n  int64_t a[10];\n  int64_t s = 0, x = 0;\n  for (int i = 0; i < 10; i++) { a[i] = (int64_t)i * 1000003 - 7; s += a[i]; x ^= a[i]; }\n  if (vsum(a, 5) != s + x) return 1;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// Vector shifts of every lane by one constant (a splat of a constant, or a wide constant of equal lanes),
// left, logical and arithmetic, of 2-, 4- and 8-byte lanes (x86-64: SSE2's `psll`, `psrl`, `psra` by an
// immediate; AVX2's for 32 bytes).
@test
fn vector_shifts_by_a_constant_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @sh fn global
fn @sh
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8i16 v0 align 0
  v3 = iconst.i16 5
  v4 = splat.v8i16 v3
  v5 = wconst.v8i16 0x6000600060006, 0x6000600060006
  v6 = shl.v8i16 v2, v4
  v7 = lshr.v8i16 v2, v4
  v8 = shl.v8i16 v2, v5
  v9 = lshr.v8i16 v2, v5
  v10 = ashr.v8i16 v2, v4
  v11 = ashr.v8i16 v2, v5
  v12 = load.v4i32 v0 align 0
  v13 = iconst.i32 13
  v14 = splat.v4i32 v13
  v15 = wconst.v4i32 0xe0000000e, 0xe0000000e
  v16 = shl.v4i32 v12, v14
  v17 = lshr.v4i32 v12, v14
  v18 = shl.v4i32 v12, v15
  v19 = lshr.v4i32 v12, v15
  v20 = ashr.v4i32 v12, v14
  v21 = ashr.v4i32 v12, v15
  v22 = load.v2i64 v0 align 0
  v23 = iconst.i64 37
  v24 = splat.v2i64 v23
  v25 = wconst.v2i64 0x26, 0x26
  v26 = shl.v2i64 v22, v24
  v27 = lshr.v2i64 v22, v24
  v28 = shl.v2i64 v22, v25
  v29 = lshr.v2i64 v22, v25
  store v6, v1+0 align 0
  store v7, v1+16 align 0
  store v8, v1+32 align 0
  store v9, v1+48 align 0
  store v10, v1+64 align 0
  store v11, v1+80 align 0
  store v16, v1+96 align 0
  store v17, v1+112 align 0
  store v18, v1+128 align 0
  store v19, v1+144 align 0
  store v20, v1+160 align 0
  store v21, v1+176 align 0
  store v26, v1+192 align 0
  store v27, v1+208 align 0
  store v28, v1+224 align 0
  store v29, v1+240 align 0
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid sh(const void *, void *);\n#define CHK(S, U, k, n) { S x[16 / sizeof(S)], r[16 / sizeof(S)]; memcpy(x, a, 16); \\\n  for (int j = 0; j < n; j++) { int s = j < 2 || j == 4 ? k : k + 1; int op = j % 2; if (j >= 4) op = 2; \\\n    memcpy(r, o + off, 16); off += 16; \\\n    for (unsigned i = 0; i < 16 / sizeof(S); i++) { S want = op == 0 ? (S)((U)x[i] << s) : op == 1 ? (S)((U)x[i] >> s) : (S)(x[i] >> s); \\\n      if (r[i] != want) return 1 + j; } } }\nint main(void) {\n  unsigned char a[16], o[16 * 16];\n  for (int i = 0; i < 16; i++) a[i] = (unsigned char)(i * 89 + 151);\n  sh(a, o);\n  int off = 0;\n  CHK(int16_t, uint16_t, 5, 6) CHK(int32_t, uint32_t, 13, 6) CHK(int64_t, uint64_t, 37, 4)\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
    let wide = M"(lir ptr 8
sym @sh fn global
fn @sh
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i16 v0 align 0
  v3 = iconst.i16 5
  v4 = splat.v16i16 v3
  v5 = wconst.v16i16 0x6000600060006, 0x6000600060006, 0x6000600060006, 0x6000600060006
  v6 = shl.v16i16 v2, v4
  v7 = lshr.v16i16 v2, v4
  v8 = shl.v16i16 v2, v5
  v9 = lshr.v16i16 v2, v5
  v10 = ashr.v16i16 v2, v4
  v11 = ashr.v16i16 v2, v5
  v12 = load.v8i32 v0 align 0
  v13 = iconst.i32 13
  v14 = splat.v8i32 v13
  v15 = wconst.v8i32 0xe0000000e, 0xe0000000e, 0xe0000000e, 0xe0000000e
  v16 = shl.v8i32 v12, v14
  v17 = lshr.v8i32 v12, v14
  v18 = shl.v8i32 v12, v15
  v19 = lshr.v8i32 v12, v15
  v20 = ashr.v8i32 v12, v14
  v21 = ashr.v8i32 v12, v15
  v22 = load.v4i64 v0 align 0
  v23 = iconst.i64 37
  v24 = splat.v4i64 v23
  v25 = wconst.v4i64 0x26, 0x26, 0x26, 0x26
  v26 = shl.v4i64 v22, v24
  v27 = lshr.v4i64 v22, v24
  v28 = shl.v4i64 v22, v25
  v29 = lshr.v4i64 v22, v25
  store v6, v1+0 align 0
  store v7, v1+32 align 0
  store v8, v1+64 align 0
  store v9, v1+96 align 0
  store v10, v1+128 align 0
  store v11, v1+160 align 0
  store v16, v1+192 align 0
  store v17, v1+224 align 0
  store v18, v1+256 align 0
  store v19, v1+288 align 0
  store v20, v1+320 align 0
  store v21, v1+352 align 0
  store v26, v1+384 align 0
  store v27, v1+416 align 0
  store v28, v1+448 align 0
  store v29, v1+480 align 0
  ret
)";
    let wdrv = "#include <stdint.h>\n#include <string.h>\nvoid sh(const void *, void *);\n#define CHK(S, U, k, n) { S x[32 / sizeof(S)], r[32 / sizeof(S)]; memcpy(x, a, 32); \\\n  for (int j = 0; j < n; j++) { int s = j < 2 || j == 4 ? k : k + 1; int op = j % 2; if (j >= 4) op = 2; \\\n    memcpy(r, o + off, 32); off += 32; \\\n    for (unsigned i = 0; i < 32 / sizeof(S); i++) { S want = op == 0 ? (S)((U)x[i] << s) : op == 1 ? (S)((U)x[i] >> s) : (S)(x[i] >> s); \\\n      if (r[i] != want) return 1 + j; } } }\nint main(void) {\n  unsigned char a[32], o[16 * 32];\n  for (int i = 0; i < 32; i++) a[i] = (unsigned char)(i * 89 + 151);\n  sh(a, o);\n  int off = 0;\n  CHK(int16_t, uint16_t, 5, 6) CHK(int32_t, uint32_t, 13, 6) CHK(int64_t, uint64_t, 37, 4)\n  return 0;\n}\n";
    assert_eq(run_wide(wide, wdrv), 0);
}

// An arm64 table switch from case 0 with one column indexes the table with the scrutinee: `@t32` loads
// `ldr w0, [x16, w0, uxtw #2]` with no copy to x17. The other table switches (`lf` below) run.
@test
fn arm64_table_switches_from_zero_index_with_the_scrutinee() {
    let lir = M"(lir ptr 8
sym @t32 fn global
fn @t32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 11
  v2 = iconst.i32 -7
  v3 = iconst.i32 300
  v4 = iconst.i32 5
  v5 = iconst.i32 0
  switch v0 [0 -> b1(v1), 1 -> b1(v2), 2 -> b1(v3), 3 -> b1(v4)] else b1(v5)
b1(v6: i32):
  ret v6
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the macOS object",
    );
    // ldr w0, [x16, w0, uxtw #2]; no mov w17, w0.
    let ld: [u8; 4] = [0x00, 0x5A, 0x60, 0xB8];
    let mv: [u8; 4] = [0xF1, 0x03, 0x00, 0x2A];
    assert(holds(&obj, ld[0..4]) && !holds(&obj, mv[0..4]), "t32");
    let drv = M"(#include <stdint.h>
int32_t t32(int32_t);
int main(void) {
  static const int32_t w[4] = {11, -7, 300, 5};
  for (int64_t x = -3; x < 8; x++)
    if (t32((int32_t)x) != (x >= 0 && x < 4 ? w[x] : 0)) return 1;
  if (t32(-2147483647 - 1) != 0 || t32(2147483647) != 0) return 2;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Switches whose dense cases all pass constants to one block read the values from a table: signed i8
// cases, i16 cases with a hole the default (elsewhere) takes, two columns (f64, i32), i64 cases from 2^40,
// i32 cases near the top of the unsigned range, f32 values whose holes take the default's, and twelve
// columns of every integer width.
@test
fn switches_whose_cases_pass_constants_read_tables_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @l8 fn global
sym @l16 fn global
sym @l32 fn global
sym @l64 fn global
sym @lu fn global
sym @lf fn global
sym @lm fn global
fn @l8
  sig (i8.s) -> i64
b0(v0: i8):
  v1 = iconst.i64 -3000016
  v2 = iconst.i64 -2000013
  v3 = iconst.i64 -1000010
  v4 = iconst.i64 -7
  v5 = iconst.i64 999996
  v6 = iconst.i64 1999999
  v7 = iconst.i64 3000002
  v8 = iconst.i64 77
  switch v0 [-3 -> b1(v1), -2 -> b1(v2), -1 -> b1(v3), 0 -> b1(v4), 1 -> b1(v5), 2 -> b1(v6), 3 -> b1(v7)] else b1(v8)
b1(v9: i64):
  ret v9
fn @l16
  sig (i16.s) -> i16
b0(v0: i16):
  v1 = iconst.i16 6500
  v2 = iconst.i16 6537
  v3 = iconst.i16 6574
  v4 = iconst.i16 6648
  v5 = iconst.i16 6685
  v6 = iconst.i16 6722
  v7 = iconst.i16 6759
  switch v0 [1000 -> b1(v1), 1001 -> b1(v2), 1002 -> b1(v3), 1004 -> b1(v4), 1005 -> b1(v5), 1006 -> b1(v6), 1007 -> b1(v7)] else b2
b1(v8: i16):
  ret v8
b2:
  v9 = iconst.i16 -1
  v10 = add.i16 v0, v9
  ret v10
fn @l32
  sig (i32) -> f64
b0(v0: i32):
  v1 = fconst.f64 0x4002000000000000
  v2 = iconst.i32 -5
  v3 = fconst.f64 0x4008000000000000
  v4 = iconst.i32 -2
  v5 = fconst.f64 0x400e000000000000
  v6 = iconst.i32 1
  v7 = fconst.f64 0x4012000000000000
  v8 = iconst.i32 4
  v9 = fconst.f64 0x4015000000000000
  v10 = iconst.i32 7
  v11 = fconst.f64 0x4018000000000000
  v12 = iconst.i32 10
  v13 = fconst.f64 0x3fe0000000000000
  v14 = iconst.i32 -7
  switch v0 [5 -> b1(v1, v2), 6 -> b1(v3, v4), 7 -> b1(v5, v6), 8 -> b1(v7, v8), 9 -> b1(v9, v10), 10 -> b1(v11, v12)] else b1(v13, v14)
b1(v15: f64, v16: i32):
  v17 = sitofp.f64 v16
  v18 = fadd.f64 v15, v17
  ret v18
fn @l64
  sig (i64) -> i32
b0(v0: i64):
  v1 = iconst.i32 -9
  v2 = iconst.i32 -8
  v3 = iconst.i32 -5
  v4 = iconst.i32 0
  v5 = iconst.i32 7
  v6 = iconst.i32 16
  v7 = iconst.i32 1234
  switch v0 [1099511627776 -> b1(v1), 1099511627777 -> b1(v2), 1099511627778 -> b1(v3), 1099511627779 -> b1(v4), 1099511627780 -> b1(v5), 1099511627781 -> b1(v6)] else b1(v7)
b1(v8: i32):
  ret v8
fn @lu
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i8 4
  v2 = iconst.i8 2
  v3 = iconst.i8 0
  v4 = iconst.i8 5
  v5 = iconst.i8 3
  v6 = iconst.i8 1
  v7 = iconst.i8 9
  switch v0 [-16 -> b1(v1), -15 -> b1(v2), -14 -> b1(v3), -13 -> b1(v4), -12 -> b1(v5), -11 -> b1(v6)] else b1(v7)
b1(v8: i8):
  ret v8
fn @lf
  sig (i32) -> f32
b0(v0: i32):
  v1 = fconst.f32 0x3f000000
  v2 = fconst.f32 0x3fe00000
  v3 = fconst.f32 0x40880000
  v4 = fconst.f32 0x40b00000
  v5 = fconst.f32 0x41000000
  v6 = fconst.f32 0x41140000
  v7 = fconst.f32 0xc0000000
  switch v0 [0 -> b1(v1), 1 -> b1(v2), 3 -> b1(v3), 4 -> b1(v4), 6 -> b1(v5), 7 -> b1(v6)] else b1(v7)
b1(v8: f32):
  ret v8
fn @lm
  sig (i32) -> i64
b0(v0: i32):
  v1 = iconst.i8 -1
  v2 = iconst.i16 12
  v3 = iconst.i32 25
  v4 = iconst.i64 38
  v5 = iconst.i8 51
  v6 = iconst.i16 -36
  v7 = iconst.i32 -23
  v8 = iconst.i64 -10
  v9 = iconst.i8 3
  v10 = iconst.i16 16
  v11 = iconst.i32 29
  v12 = iconst.i64 42
  v13 = iconst.i8 38
  v14 = iconst.i16 -36
  v15 = iconst.i32 -10
  v16 = iconst.i64 16
  v17 = iconst.i8 42
  v18 = iconst.i16 -32
  v19 = iconst.i32 -6
  v20 = iconst.i64 20
  v21 = iconst.i8 46
  v22 = iconst.i16 -28
  v23 = iconst.i32 -2
  v24 = iconst.i64 24
  v25 = iconst.i8 -23
  v26 = iconst.i16 16
  v27 = iconst.i32 55
  v28 = iconst.i64 -6
  v29 = iconst.i8 33
  v30 = iconst.i16 -28
  v31 = iconst.i32 11
  v32 = iconst.i64 50
  v33 = iconst.i8 -11
  v34 = iconst.i16 28
  v35 = iconst.i32 -33
  v36 = iconst.i64 6
  v37 = iconst.i8 16
  v38 = iconst.i16 -32
  v39 = iconst.i32 20
  v40 = iconst.i64 -28
  v41 = iconst.i8 24
  v42 = iconst.i16 -24
  v43 = iconst.i32 28
  v44 = iconst.i64 -20
  v45 = iconst.i8 32
  v46 = iconst.i16 -16
  v47 = iconst.i32 36
  v48 = iconst.i64 -12
  v49 = iconst.i8 55
  v50 = iconst.i16 20
  v51 = iconst.i32 -15
  v52 = iconst.i64 50
  v53 = iconst.i8 15
  v54 = iconst.i16 -20
  v55 = iconst.i32 45
  v56 = iconst.i64 10
  v57 = iconst.i8 -25
  v58 = iconst.i16 40
  v59 = iconst.i32 5
  v60 = iconst.i64 -30
  v61 = iconst.i8 -6
  v62 = iconst.i16 -5
  v63 = iconst.i32 -4
  v64 = iconst.i64 -3
  v65 = iconst.i8 -2
  v66 = iconst.i16 -1
  v67 = iconst.i32 0
  v68 = iconst.i64 1
  v69 = iconst.i8 2
  v70 = iconst.i16 3
  v71 = iconst.i32 4
  v72 = iconst.i64 5
  switch v0 [0 -> b1(v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12), 1 -> b1(v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24), 2 -> b1(v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36), 3 -> b1(v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48), 4 -> b1(v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60)] else b1(v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72)
b1(v73: i8, v74: i16, v75: i32, v76: i64, v77: i8, v78: i16, v79: i32, v80: i64, v81: i8, v82: i16, v83: i32, v84: i64):
  v85 = sext.i64 v73
  v86 = iconst.i64 1
  v87 = mul.i64 v85, v86
  v88 = sext.i64 v74
  v89 = iconst.i64 2
  v90 = mul.i64 v88, v89
  v91 = add.i64 v87, v90
  v92 = sext.i64 v75
  v93 = iconst.i64 3
  v94 = mul.i64 v92, v93
  v95 = add.i64 v91, v94
  v96 = iconst.i64 4
  v97 = mul.i64 v76, v96
  v98 = add.i64 v95, v97
  v99 = sext.i64 v77
  v100 = iconst.i64 5
  v101 = mul.i64 v99, v100
  v102 = add.i64 v98, v101
  v103 = sext.i64 v78
  v104 = iconst.i64 6
  v105 = mul.i64 v103, v104
  v106 = add.i64 v102, v105
  v107 = sext.i64 v79
  v108 = iconst.i64 7
  v109 = mul.i64 v107, v108
  v110 = add.i64 v106, v109
  v111 = iconst.i64 8
  v112 = mul.i64 v80, v111
  v113 = add.i64 v110, v112
  v114 = sext.i64 v81
  v115 = iconst.i64 9
  v116 = mul.i64 v114, v115
  v117 = add.i64 v113, v116
  v118 = sext.i64 v82
  v119 = iconst.i64 10
  v120 = mul.i64 v118, v119
  v121 = add.i64 v117, v120
  v122 = sext.i64 v83
  v123 = iconst.i64 11
  v124 = mul.i64 v122, v123
  v125 = add.i64 v121, v124
  v126 = iconst.i64 12
  v127 = mul.i64 v84, v126
  v128 = add.i64 v125, v127
  ret v128
)";
    let drv = "#include <stdint.h>\nint64_t l8(int8_t); int16_t l16(int16_t); double l32(int32_t); int32_t l64(int64_t); int8_t lu(int32_t); float lf(int32_t); int64_t lm(int32_t);\nint main(void) {\n  for (int x = -128; x < 128; x++) { int64_t w = 77; switch (x) { case -3: w = -3000016ll; break; case -2: w = -2000013ll; break; case -1: w = -1000010ll; break; case 0: w = -7ll; break; case 1: w = 999996ll; break; case 2: w = 1999999ll; break; case 3: w = 3000002ll; break; } if (l8((int8_t)x) != w) return 1; }\n  for (int x = 990; x < 1012; x++) { int16_t w = (int16_t)(x - 1); switch (x) { case 1000: w = 6500; break; case 1001: w = 6537; break; case 1002: w = 6574; break; case 1004: w = 6648; break; case 1005: w = 6685; break; case 1006: w = 6722; break; case 1007: w = 6759; break; } if (l16((int16_t)x) != w) return 2; }\n  if (l16(-32768) != 32767) return 2;\n  for (int x = -3; x < 14; x++) { double w = 0.5 - 7; switch (x) { case 5: w = 2.25 + -5; break; case 6: w = 3.0 + -2; break; case 7: w = 3.75 + 1; break; case 8: w = 4.5 + 4; break; case 9: w = 5.25 + 7; break; case 10: w = 6.0 + 10; break; } if (l32(x) != w) return 3; }\n  for (int64_t d = -3; d < 9; d++) { int64_t x = 1099511627776ll + d; int32_t w = 1234; if (d >= 0 && d < 6) w = (int32_t)(d * d - 9); if (l64(x) != w) return 4; }\n  if (l64(0) != 1234 || l64(-1) != 1234) return 4;\n  for (int x = -20; x < 4; x++) { int8_t w = 9; switch (x) { case -16: w = 4; break; case -15: w = 2; break; case -14: w = 0; break; case -13: w = 5; break; case -12: w = 3; break; case -11: w = 1; break; } if (lu(x) != w) return 5; }\n  if (lu(2147483647) != 9 || lu(-2147483647 - 1) != 9) return 5;\n  for (int x = -2; x < 10; x++) { float w = -2.0f; switch (x) { case 0: w = 0.5f; break; case 1: w = 1.75f; break; case 3: w = 4.25f; break; case 4: w = 5.5f; break; case 6: w = 8.0f; break; case 7: w = 9.25f; break; } if (lf(x) != w) return 6; }\n  static const int64_t mt[6][12] = { { -1, 12, 25, 38, 51, -36, -23, -10, 3, 16, 29, 42 }, { 38, -36, -10, 16, 42, -32, -6, 20, 46, -28, -2, 24 }, { -23, 16, 55, -6, 33, -28, 11, 50, -11, 28, -33, 6 }, { 16, -32, 20, -28, 24, -24, 28, -20, 32, -16, 36, -12 }, { 55, 20, -15, 50, 15, -20, 45, 10, -25, 40, 5, -30 }, { -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5 } };\n  for (int x = -2; x < 8; x++) { int r = x >= 0 && x < 5 ? x : 5; int64_t w = 0; for (int q = 0; q < 12; q++) w += mt[r][q] * (q + 1); if (lm(x) != w) return 7; }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Dense switches whose cases go to blocks of their own branch through a table: signed i8 cases, i16
// cases with holes whose even cases pass an argument (moves past the table) and whose default passes
// another, i64 cases from 2^40, and 257 i32 cases over 300 entries sharing five blocks.
@test
fn dense_switches_branch_through_tables_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @j8 fn global
sym @j16 fn global
sym @j64 fn global
sym @jbig fn global
fn @j8
  sig (i8.s, i32) -> i32
b0(v0: i8, v1: i32):
  switch v0 [-2 -> b1, -1 -> b2, 0 -> b3, 1 -> b4, 2 -> b5, 3 -> b6] else b7
b1:
  v2 = iconst.i32 1
  v3 = mul.i32 v1, v2
  v4 = iconst.i32 -2
  v5 = add.i32 v3, v4
  ret v5
b2:
  v6 = iconst.i32 2
  v7 = mul.i32 v1, v6
  v8 = iconst.i32 -1
  v9 = add.i32 v7, v8
  ret v9
b3:
  v10 = iconst.i32 3
  v11 = mul.i32 v1, v10
  v12 = iconst.i32 0
  v13 = add.i32 v11, v12
  ret v13
b4:
  v14 = iconst.i32 4
  v15 = mul.i32 v1, v14
  v16 = iconst.i32 1
  v17 = add.i32 v15, v16
  ret v17
b5:
  v18 = iconst.i32 5
  v19 = mul.i32 v1, v18
  v20 = iconst.i32 2
  v21 = add.i32 v19, v20
  ret v21
b6:
  v22 = iconst.i32 6
  v23 = mul.i32 v1, v22
  v24 = iconst.i32 3
  v25 = add.i32 v23, v24
  ret v25
b7:
  v26 = iconst.i32 -99
  ret v26
fn @j16
  sig (i16.s, i32) -> i32
b0(v0: i16, v1: i32):
  v2 = iconst.i32 5
  switch v0 [100 -> b1(v1), 101 -> b3, 102 -> b1(v1), 104 -> b1(v1), 105 -> b4, 106 -> b1(v1), 108 -> b1(v1), 109 -> b5, 110 -> b1(v1)] else b2(v2)
b1(v3: i32):
  v4 = iconst.i32 3
  v5 = mul.i32 v3, v4
  ret v5
b2(v6: i32):
  v7 = sub.i32 v1, v6
  ret v7
b3:
  v8 = iconst.i32 707
  v9 = xor.i32 v1, v8
  ret v9
b4:
  v10 = iconst.i32 735
  v11 = xor.i32 v1, v10
  ret v11
b5:
  v12 = iconst.i32 763
  v13 = xor.i32 v1, v12
  ret v13
fn @j64
  sig (i64) -> i64
b0(v0: i64):
  switch v0 [1099511627776 -> b1, 1099511627777 -> b2, 1099511627778 -> b3, 1099511627779 -> b4, 1099511627780 -> b5, 1099511627781 -> b6] else b7
b1:
  v1 = iconst.i64 0
  v2 = add.i64 v0, v1
  ret v2
b2:
  v3 = iconst.i64 11
  v4 = add.i64 v0, v3
  ret v4
b3:
  v5 = iconst.i64 22
  v6 = add.i64 v0, v5
  ret v6
b4:
  v7 = iconst.i64 33
  v8 = add.i64 v0, v7
  ret v8
b5:
  v9 = iconst.i64 44
  v10 = add.i64 v0, v9
  ret v10
b6:
  v11 = iconst.i64 55
  v12 = add.i64 v0, v11
  ret v12
b7:
  v13 = iconst.i64 -1
  ret v13
fn @jbig
  sig (i32) -> i32
b0(v0: i32):
  switch v0 [1 -> b2, 2 -> b3, 3 -> b4, 4 -> b5, 5 -> b1, 6 -> b2, 8 -> b4, 9 -> b5, 10 -> b1, 11 -> b2, 12 -> b3, 13 -> b4, 15 -> b1, 16 -> b2, 17 -> b3, 18 -> b4, 19 -> b5, 20 -> b1, 22 -> b3, 23 -> b4, 24 -> b5, 25 -> b1, 26 -> b2, 27 -> b3, 29 -> b5, 30 -> b1, 31 -> b2, 32 -> b3, 33 -> b4, 34 -> b5, 36 -> b2, 37 -> b3, 38 -> b4, 39 -> b5, 40 -> b1, 41 -> b2, 43 -> b4, 44 -> b5, 45 -> b1, 46 -> b2, 47 -> b3, 48 -> b4, 50 -> b1, 51 -> b2, 52 -> b3, 53 -> b4, 54 -> b5, 55 -> b1, 57 -> b3, 58 -> b4, 59 -> b5, 60 -> b1, 61 -> b2, 62 -> b3, 64 -> b5, 65 -> b1, 66 -> b2, 67 -> b3, 68 -> b4, 69 -> b5, 71 -> b2, 72 -> b3, 73 -> b4, 74 -> b5, 75 -> b1, 76 -> b2, 78 -> b4, 79 -> b5, 80 -> b1, 81 -> b2, 82 -> b3, 83 -> b4, 85 -> b1, 86 -> b2, 87 -> b3, 88 -> b4, 89 -> b5, 90 -> b1, 92 -> b3, 93 -> b4, 94 -> b5, 95 -> b1, 96 -> b2, 97 -> b3, 99 -> b5, 100 -> b1, 101 -> b2, 102 -> b3, 103 -> b4, 104 -> b5, 106 -> b2, 107 -> b3, 108 -> b4, 109 -> b5, 110 -> b1, 111 -> b2, 113 -> b4, 114 -> b5, 115 -> b1, 116 -> b2, 117 -> b3, 118 -> b4, 120 -> b1, 121 -> b2, 122 -> b3, 123 -> b4, 124 -> b5, 125 -> b1, 127 -> b3, 128 -> b4, 129 -> b5, 130 -> b1, 131 -> b2, 132 -> b3, 134 -> b5, 135 -> b1, 136 -> b2, 137 -> b3, 138 -> b4, 139 -> b5, 141 -> b2, 142 -> b3, 143 -> b4, 144 -> b5, 145 -> b1, 146 -> b2, 148 -> b4, 149 -> b5, 150 -> b1, 151 -> b2, 152 -> b3, 153 -> b4, 155 -> b1, 156 -> b2, 157 -> b3, 158 -> b4, 159 -> b5, 160 -> b1, 162 -> b3, 163 -> b4, 164 -> b5, 165 -> b1, 166 -> b2, 167 -> b3, 169 -> b5, 170 -> b1, 171 -> b2, 172 -> b3, 173 -> b4, 174 -> b5, 176 -> b2, 177 -> b3, 178 -> b4, 179 -> b5, 180 -> b1, 181 -> b2, 183 -> b4, 184 -> b5, 185 -> b1, 186 -> b2, 187 -> b3, 188 -> b4, 190 -> b1, 191 -> b2, 192 -> b3, 193 -> b4, 194 -> b5, 195 -> b1, 197 -> b3, 198 -> b4, 199 -> b5, 200 -> b1, 201 -> b2, 202 -> b3, 204 -> b5, 205 -> b1, 206 -> b2, 207 -> b3, 208 -> b4, 209 -> b5, 211 -> b2, 212 -> b3, 213 -> b4, 214 -> b5, 215 -> b1, 216 -> b2, 218 -> b4, 219 -> b5, 220 -> b1, 221 -> b2, 222 -> b3, 223 -> b4, 225 -> b1, 226 -> b2, 227 -> b3, 228 -> b4, 229 -> b5, 230 -> b1, 232 -> b3, 233 -> b4, 234 -> b5, 235 -> b1, 236 -> b2, 237 -> b3, 239 -> b5, 240 -> b1, 241 -> b2, 242 -> b3, 243 -> b4, 244 -> b5, 246 -> b2, 247 -> b3, 248 -> b4, 249 -> b5, 250 -> b1, 251 -> b2, 253 -> b4, 254 -> b5, 255 -> b1, 256 -> b2, 257 -> b3, 258 -> b4, 260 -> b1, 261 -> b2, 262 -> b3, 263 -> b4, 264 -> b5, 265 -> b1, 267 -> b3, 268 -> b4, 269 -> b5, 270 -> b1, 271 -> b2, 272 -> b3, 274 -> b5, 275 -> b1, 276 -> b2, 277 -> b3, 278 -> b4, 279 -> b5, 281 -> b2, 282 -> b3, 283 -> b4, 284 -> b5, 285 -> b1, 286 -> b2, 288 -> b4, 289 -> b5, 290 -> b1, 291 -> b2, 292 -> b3, 293 -> b4, 295 -> b1, 296 -> b2, 297 -> b3, 298 -> b4, 299 -> b5] else b6
b1:
  v1 = iconst.i32 1
  ret v1
b2:
  v2 = iconst.i32 2
  ret v2
b3:
  v3 = iconst.i32 5
  ret v3
b4:
  v4 = iconst.i32 10
  ret v4
b5:
  v5 = iconst.i32 17
  ret v5
b6:
  v6 = iconst.i32 0
  ret v6
)";
    let drv = "#include <stdint.h>\nint32_t j8(int8_t, int32_t); int32_t j16(int16_t, int32_t); int64_t j64(int64_t); int32_t jbig(int32_t);\nint main(void) {\n  for (int x = -128; x < 128; x++) { int32_t w = x >= -2 && x <= 3 ? 1000 * (x + 3) + x : -99; if (j8((int8_t)x, 1000) != w) return 1; }\n  for (int x = 90; x < 120; x++) { int32_t w; int in = x >= 100 && x <= 110 && x != 103 && x != 107; if (!in) w = 40 - 5; else if (x % 2 == 0) w = 40 * 3; else w = 40 ^ (x * 7); if (j16((int16_t)x, 40) != w) return 2; }\n  if (j16(-32768, 40) != 35 || j16(32767, 40) != 35) return 2;\n  for (int64_t d = -3; d < 9; d++) { int64_t x = 1099511627776ll + d; int64_t w = d >= 0 && d < 6 ? x + d * 11 : -1; if (j64(x) != w) return 3; }\n  if (j64(0) != -1 || j64(-1) != -1) return 3;\n  for (int x = -5; x < 310; x++) { int32_t w = x >= 0 && x < 300 && x % 7 ? (x % 5) * (x % 5) + 1 : 0; if (jbig(x) != w) return 4; }\n  if (jbig(-2147483647 - 1) != 0 || jbig(2147483647) != 0) return 4;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Loops that step pointers (`lir::loops::pointer_ivs`), each step the first read of its pointer after an
// access at offset 0: a pair of 8-byte loads, single 4-byte loads, a pair of stores, single stores,
// 16-byte vectors in pairs and alone, scalar floats loaded and stored, a step down, a step past a pair's immediate (an `add`), and a
// pointer read after its step (an `add`). arm64 steps them in the access (post-indexed `ldp`, `ldr`, `stp`, `str`).
@test
fn loops_that_step_pointers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @pairs fn global
sym @words fn global
sym @scatter fn global
sym @store1 fn global
sym @vsum fn global
sym @back fn global
sym @far fn global
sym @reread fn global
sym @vone fn global
sym @fscale fn global
sym @ffill fn global
fn @pairs
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 16
  v4 = icmp.eq v1, v2
  br v4, b2(v2), b1(v2, v0)
b1(v5: i64, v6: ptr):
  v7 = load.i64 v6 align 3
  v8 = load.i64 v6+8 align 3
  v9 = mul.i64 v7, v8
  v10 = add.i64 v5, v9
  v11 = ptradd v6+16
  v12 = icmp.ne v11, v3
  br v12, b1(v10, v11), b2(v10)
b2(v13: i64):
  ret v13
fn @words
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i32 0
  v3 = ptradd v0, v1 * 4
  v4 = iconst.i64 0
  v5 = icmp.eq v1, v4
  v6 = iconst.i32 31
  br v5, b2(v2), b1(v2, v0)
b1(v7: i32, v8: ptr):
  v9 = load.i32 v8 align 2
  v10 = mul.i32 v7, v6
  v11 = add.i32 v10, v9
  v12 = ptradd v8+4
  v13 = icmp.ne v12, v3
  br v13, b1(v11, v12), b2(v11)
b2(v14: i32):
  ret v14
fn @scatter
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 16
  v4 = icmp.eq v1, v2
  v5 = iconst.i64 1
  br v4, b2, b1(v2, v0)
b1(v6: i64, v7: ptr):
  v8 = sub.i64 v2, v6
  store v6, v7 align 3
  store v8, v7+8 align 3
  v9 = add.i64 v6, v5
  v10 = ptradd v7+16
  v11 = icmp.ne v10, v3
  br v11, b1(v9, v10), b2
b2:
  ret
fn @store1
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 4
  v4 = icmp.eq v1, v2
  v5 = iconst.i32 7
  v6 = iconst.i32 5
  br v4, b2, b1(v6, v0)
b1(v7: i32, v8: ptr):
  store v7, v8 align 2
  v9 = mul.i32 v7, v5
  v10 = ptradd v8+4
  v11 = icmp.ne v10, v3
  br v11, b1(v9, v10), b2
b2:
  ret
fn @vsum
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 32
  v4 = wconst.v4i32 0x0, 0x0
  v5 = icmp.eq v1, v2
  br v5, b2(v4), b1(v4, v0)
b1(v6: v4i32, v7: ptr):
  v8 = load.v4i32 v7 align 2
  v9 = load.v4i32 v7+16 align 2
  v10 = add.v4i32 v6, v8
  v11 = add.v4i32 v10, v9
  v12 = ptradd v7+32
  v13 = icmp.ne v12, v3
  br v13, b1(v11, v12), b2(v11)
b2(v14: v4i32):
  v15 = vop.reduce_add.i32 (v14)
  ret v15
fn @back
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 16
  v4 = ptradd v3-16
  v5 = ptradd v0-16
  v6 = iconst.i64 3
  jmp b1(v2, v4)
b1(v7: i64, v8: ptr):
  v9 = load.i64 v8 align 3
  v10 = load.i64 v8+8 align 3
  v11 = mul.i64 v7, v6
  v12 = add.i64 v11, v9
  v13 = sub.i64 v12, v10
  v14 = ptradd v8-16
  v15 = icmp.ne v14, v5
  br v15, b1(v13, v14), b2(v13)
b2(v16: i64):
  ret v16
fn @far
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 4096
  v4 = icmp.eq v1, v2
  br v4, b2(v2), b1(v2, v0)
b1(v5: i64, v6: ptr):
  v7 = load.i64 v6 align 3
  v8 = load.i64 v6+8 align 3
  v9 = sub.i64 v7, v8
  v10 = add.i64 v5, v9
  v11 = ptradd v6+4096
  v12 = icmp.ne v11, v3
  br v12, b1(v10, v11), b2(v10)
b2(v13: i64):
  ret v13
fn @reread
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 16
  v4 = ptradd v3-16
  jmp b1(v2, v0)
b1(v5: i64, v6: ptr):
  v7 = load.i64 v6 align 3
  v8 = load.i64 v6+8 align 3
  v9 = add.i64 v7, v8
  v10 = add.i64 v5, v9
  v11 = ptradd v6+16
  v12 = icmp.ne v6, v4
  br v12, b1(v10, v11), b2(v10)
b2(v13: i64):
  ret v13
fn @vone
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 16
  v4 = wconst.v4i32 0x0, 0x0
  v5 = icmp.eq v1, v2
  br v5, b2(v4), b1(v4, v0)
b1(v6: v4i32, v7: ptr):
  v8 = load.v4i32 v7 align 2
  v9 = add.v4i32 v6, v8
  v10 = ptradd v7+16
  v11 = icmp.ne v10, v3
  br v11, b1(v9, v10), b2(v9)
b2(v12: v4i32):
  v13 = vop.reduce_add.i32 (v12)
  ret v13
fn @fscale
  sig (ptr, ptr, i64, f64) -> f64
b0(v0: ptr, v1: ptr, v2: i64, v3: f64):
  v4 = iconst.i64 0
  v5 = ptradd v1, v2 * 8
  v6 = fconst.f64 0x0
  v7 = icmp.eq v2, v4
  br v7, b2(v6), b1(v6, v1, v0)
b1(v8: f64, v9: ptr, v10: ptr):
  v11 = load.f64 v9 align 3
  v12 = fmul.f64 v11, v3
  store v12, v10 align 3
  v13 = fadd.f64 v8, v12
  v14 = ptradd v9+8
  v15 = ptradd v10+8
  v16 = icmp.ne v14, v5
  br v16, b1(v13, v14, v15), b2(v13)
b2(v17: f64):
  ret v17
fn @ffill
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = ptradd v0, v2 * 8
  v5 = icmp.eq v2, v3
  br v5, b2, b1(v0)
b1(v6: ptr):
  v7 = load.f64 v1 align 3
  store v7, v6 align 3
  v8 = ptradd v6+8
  v9 = icmp.ne v8, v4
  br v9, b1(v8), b2
b2:
  ret
)";
    let drv = "#include <stdint.h>\nlong long pairs(const long long *, long long);\nint words(const int *, long long);\nvoid scatter(long long *, long long);\nvoid store1(int *, long long);\nint vsum(const int *, long long);\nlong long back(const long long *, long long);\nlong long far(const long long *, long long);\nlong long reread(const long long *, long long);\nint vone(const int *, long long);\ndouble fscale(double *, const double *, long long, double);\nvoid ffill(double *, const double *, long long);\nstatic long long a[2048];\nstatic double fd[64], fo[64];\nstatic long long s[64];\nint main(void) {\n  for (int i = 0; i < 2048; i++) a[i] = (long long)((i * 2654435761u) % 1000u) - 500;\n  const long long ns[4] = {1, 3, 8, 4};\n  for (int k = 0; k < 4; k++) {\n    long long n = ns[k];\n    long long e = 0;\n    for (long long i = 0; i < n; i++) e += a[2 * i] * a[2 * i + 1];\n    if (pairs(a, n) != e) return 1;\n    const int *w = (const int *)a;\n    uint32_t ew = 0;\n    for (long long i = 0; i < 4 * n; i++) ew = ew * 31u + (uint32_t)w[i];\n    if ((uint32_t)words(w, 4 * n) != ew) return 2;\n    scatter(s, n);\n    for (long long i = 0; i < n; i++) if (s[2 * i] != i || s[2 * i + 1] != -i) return 3;\n    int *q = (int *)s;\n    store1(q, 2 * n);\n    uint32_t x = 5;\n    for (long long i = 0; i < 2 * n; i++) { if ((uint32_t)q[i] != x) return 4; x *= 7u; }\n    uint32_t ev = 0;\n    for (long long i = 0; i < 8 * n; i++) ev += (uint32_t)w[i];\n    if ((uint32_t)vsum(w, n) != ev) return 5;\n    long long eb = 0;\n    for (long long i = n - 1; i >= 0; i--) eb = eb * 3 + a[2 * i] - a[2 * i + 1];\n    if (back(a, n) != eb) return 6;\n    long long ef = 0;\n    for (long long i = 0; i < (n < 4 ? n : 4); i++) ef += a[512 * i] - a[512 * i + 1];\n    if (far(a, n < 4 ? n : 4) != ef) return 7;\n    long long er = 0;\n    for (long long i = 0; i < n; i++) er += a[2 * i] + a[2 * i + 1];\n    if (reread(a, n) != er) return 8;\n    uint32_t eo = 0;\n    for (long long i = 0; i < 4 * n; i++) eo += (uint32_t)w[i];\n    if ((uint32_t)vone(w, n) != eo) return 10;\n    for (int i = 0; i < 64; i++) fd[i] = (double)(i * 3 - 50) / 8.0;\n    double ef2 = 0.0;\n    for (long long i = 0; i < 2 * n; i++) ef2 += fd[i] * 1.5;\n    if (fscale(fo, fd, 2 * n, 1.5) != ef2) return 11;\n    for (long long i = 0; i < 2 * n; i++) if (fo[i] != fd[i] * 1.5) return 12;\n    ffill(fo, &fd[5], 3 * n);\n    for (long long i = 0; i < 3 * n; i++) if (fo[i] != fd[5]) return 13;\n  }\n  if (pairs(a, 0) != 0 || words((const int *)a, 0) != 0 || vsum((const int *)a, 0) != 0 || far(a, 0) != 0) return 9;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// Vector products added to or subtracted from an accumulator, the product first or second, of 1-, 2- and
// 4-byte lanes in 8- and 16-byte vectors, the accumulator read again after (arm64: MLA and MLS).
@test
fn vector_products_added_and_subtracted_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @mla fn global
fn @mla
  sig (ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.v8i8 v0 align 0
  v5 = load.v8i8 v1 align 0
  v6 = load.v8i8 v2 align 0
  v7 = mul.v8i8 v5, v6
  v8 = add.v8i8 v4, v7
  v9 = mul.v8i8 v5, v6
  v10 = sub.v8i8 v4, v9
  v11 = mul.v8i8 v5, v6
  v12 = add.v8i8 v11, v4
  v13 = load.v4i16 v0 align 0
  v14 = load.v4i16 v1 align 0
  v15 = load.v4i16 v2 align 0
  v16 = mul.v4i16 v14, v15
  v17 = add.v4i16 v13, v16
  v18 = mul.v4i16 v14, v15
  v19 = sub.v4i16 v13, v18
  v20 = mul.v4i16 v14, v15
  v21 = add.v4i16 v20, v13
  v22 = load.v2i32 v0 align 0
  v23 = load.v2i32 v1 align 0
  v24 = load.v2i32 v2 align 0
  v25 = mul.v2i32 v23, v24
  v26 = add.v2i32 v22, v25
  v27 = mul.v2i32 v23, v24
  v28 = sub.v2i32 v22, v27
  v29 = mul.v2i32 v23, v24
  v30 = add.v2i32 v29, v22
  v31 = load.v16i8 v0 align 0
  v32 = load.v16i8 v1 align 0
  v33 = load.v16i8 v2 align 0
  v34 = mul.v16i8 v32, v33
  v35 = add.v16i8 v31, v34
  v36 = mul.v16i8 v32, v33
  v37 = sub.v16i8 v31, v36
  v38 = mul.v16i8 v32, v33
  v39 = add.v16i8 v38, v31
  v40 = load.v8i16 v0 align 0
  v41 = load.v8i16 v1 align 0
  v42 = load.v8i16 v2 align 0
  v43 = mul.v8i16 v41, v42
  v44 = add.v8i16 v40, v43
  v45 = mul.v8i16 v41, v42
  v46 = sub.v8i16 v40, v45
  v47 = mul.v8i16 v41, v42
  v48 = add.v8i16 v47, v40
  v49 = load.v4i32 v0 align 0
  v50 = load.v4i32 v1 align 0
  v51 = load.v4i32 v2 align 0
  v52 = mul.v4i32 v50, v51
  v53 = add.v4i32 v49, v52
  v54 = mul.v4i32 v50, v51
  v55 = sub.v4i32 v49, v54
  v56 = mul.v4i32 v50, v51
  v57 = add.v4i32 v56, v49
  store v8, v3+0 align 0
  store v10, v3+8 align 0
  store v12, v3+16 align 0
  store v4, v3+24 align 0
  store v17, v3+32 align 0
  store v19, v3+40 align 0
  store v21, v3+48 align 0
  store v13, v3+56 align 0
  store v26, v3+64 align 0
  store v28, v3+72 align 0
  store v30, v3+80 align 0
  store v22, v3+88 align 0
  store v35, v3+96 align 0
  store v37, v3+112 align 0
  store v39, v3+128 align 0
  store v31, v3+144 align 0
  store v44, v3+160 align 0
  store v46, v3+176 align 0
  store v48, v3+192 align 0
  store v40, v3+208 align 0
  store v53, v3+224 align 0
  store v55, v3+240 align 0
  store v57, v3+256 align 0
  store v49, v3+272 align 0
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid mla(const void *, const void *, const void *, void *);\nint main(void) {\n  unsigned char a[16], x[16], y[16], o[288];\n  for (int i = 0; i < 16; i++) { a[i] = (unsigned char)(i * 31 + 7); x[i] = (unsigned char)(i * 17 + 200); y[i] = (unsigned char)(i * 13 + 99); }\n  mla(a, x, y, o);\n  { uint8_t aa[8], xx[8], yy[8], rr[8]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 0, sizeof rr); for (int i = 0; i < 8; i++) if (rr[i] != (uint8_t)(aa[i] + xx[i] * yy[i])) return 1; }\n  { uint8_t aa[8], xx[8], yy[8], rr[8]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 8, sizeof rr); for (int i = 0; i < 8; i++) if (rr[i] != (uint8_t)(aa[i] - xx[i] * yy[i])) return 2; }\n  { uint8_t aa[8], xx[8], yy[8], rr[8]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 16, sizeof rr); for (int i = 0; i < 8; i++) if (rr[i] != (uint8_t)(aa[i] + xx[i] * yy[i])) return 3; }\n  { uint8_t aa[8], xx[8], yy[8], rr[8]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 24, sizeof rr); for (int i = 0; i < 8; i++) if (rr[i] != (uint8_t)(aa[i])) return 4; }\n  { uint16_t aa[4], xx[4], yy[4], rr[4]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 32, sizeof rr); for (int i = 0; i < 4; i++) if (rr[i] != (uint16_t)(aa[i] + xx[i] * yy[i])) return 5; }\n  { uint16_t aa[4], xx[4], yy[4], rr[4]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 40, sizeof rr); for (int i = 0; i < 4; i++) if (rr[i] != (uint16_t)(aa[i] - xx[i] * yy[i])) return 6; }\n  { uint16_t aa[4], xx[4], yy[4], rr[4]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 48, sizeof rr); for (int i = 0; i < 4; i++) if (rr[i] != (uint16_t)(aa[i] + xx[i] * yy[i])) return 7; }\n  { uint16_t aa[4], xx[4], yy[4], rr[4]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 56, sizeof rr); for (int i = 0; i < 4; i++) if (rr[i] != (uint16_t)(aa[i])) return 8; }\n  { uint32_t aa[2], xx[2], yy[2], rr[2]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 64, sizeof rr); for (int i = 0; i < 2; i++) if (rr[i] != (uint32_t)(aa[i] + xx[i] * yy[i])) return 9; }\n  { uint32_t aa[2], xx[2], yy[2], rr[2]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 72, sizeof rr); for (int i = 0; i < 2; i++) if (rr[i] != (uint32_t)(aa[i] - xx[i] * yy[i])) return 10; }\n  { uint32_t aa[2], xx[2], yy[2], rr[2]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 80, sizeof rr); for (int i = 0; i < 2; i++) if (rr[i] != (uint32_t)(aa[i] + xx[i] * yy[i])) return 11; }\n  { uint32_t aa[2], xx[2], yy[2], rr[2]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 88, sizeof rr); for (int i = 0; i < 2; i++) if (rr[i] != (uint32_t)(aa[i])) return 12; }\n  { uint8_t aa[16], xx[16], yy[16], rr[16]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 96, sizeof rr); for (int i = 0; i < 16; i++) if (rr[i] != (uint8_t)(aa[i] + xx[i] * yy[i])) return 13; }\n  { uint8_t aa[16], xx[16], yy[16], rr[16]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 112, sizeof rr); for (int i = 0; i < 16; i++) if (rr[i] != (uint8_t)(aa[i] - xx[i] * yy[i])) return 14; }\n  { uint8_t aa[16], xx[16], yy[16], rr[16]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 128, sizeof rr); for (int i = 0; i < 16; i++) if (rr[i] != (uint8_t)(aa[i] + xx[i] * yy[i])) return 15; }\n  { uint8_t aa[16], xx[16], yy[16], rr[16]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 144, sizeof rr); for (int i = 0; i < 16; i++) if (rr[i] != (uint8_t)(aa[i])) return 16; }\n  { uint16_t aa[8], xx[8], yy[8], rr[8]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 160, sizeof rr); for (int i = 0; i < 8; i++) if (rr[i] != (uint16_t)(aa[i] + xx[i] * yy[i])) return 17; }\n  { uint16_t aa[8], xx[8], yy[8], rr[8]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 176, sizeof rr); for (int i = 0; i < 8; i++) if (rr[i] != (uint16_t)(aa[i] - xx[i] * yy[i])) return 18; }\n  { uint16_t aa[8], xx[8], yy[8], rr[8]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 192, sizeof rr); for (int i = 0; i < 8; i++) if (rr[i] != (uint16_t)(aa[i] + xx[i] * yy[i])) return 19; }\n  { uint16_t aa[8], xx[8], yy[8], rr[8]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 208, sizeof rr); for (int i = 0; i < 8; i++) if (rr[i] != (uint16_t)(aa[i])) return 20; }\n  { uint32_t aa[4], xx[4], yy[4], rr[4]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 224, sizeof rr); for (int i = 0; i < 4; i++) if (rr[i] != (uint32_t)(aa[i] + xx[i] * yy[i])) return 21; }\n  { uint32_t aa[4], xx[4], yy[4], rr[4]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 240, sizeof rr); for (int i = 0; i < 4; i++) if (rr[i] != (uint32_t)(aa[i] - xx[i] * yy[i])) return 22; }\n  { uint32_t aa[4], xx[4], yy[4], rr[4]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 256, sizeof rr); for (int i = 0; i < 4; i++) if (rr[i] != (uint32_t)(aa[i] + xx[i] * yy[i])) return 23; }\n  { uint32_t aa[4], xx[4], yy[4], rr[4]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 272, sizeof rr); for (int i = 0; i < 4; i++) if (rr[i] != (uint32_t)(aa[i])) return 24; }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Narrow results that blocks join (`cls`'s through a switch, from constants and a sum, `pick`'s through a
// branch), which the C driver reads at their width; a loop reads and writes bytes at offsets of one indexed
// address (x86-64 folds it into each access) and counts matches.
@test
fn narrow_joins_and_indexed_accesses_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @cls fn global
sym @pick fn global
sym @cnt fn global
fn @cls
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 200
  v2 = iconst.i8 7
  v3 = iconst.i8 -1
  v4 = add.i8 v0, v1
  switch v0 [1 -> b1(v1), 2 -> b1(v2), 3 -> b1(v3), 4 -> b1(v1)] else b1(v4)
b1(v5: i8):
  ret v5
fn @pick
  sig (i32) -> i16
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  v3 = iconst.i16 40000
  v4 = iconst.i16 -2
  br v2, b1(v3), b1(v4)
b1(v5: i16):
  ret v5
fn @cnt
  sig (ptr, i64, i8) -> i64
b0(v0: ptr, v1: i64, v2: i8):
  v3 = iconst.i64 0
  v4 = iconst.i64 2
  v5 = icmp.eq v1, v3
  br v5, b2(v3), b1(v3, v3)
b1(v6: i64, v7: i64):
  v8 = ptradd v0, v6 * 1
  v9 = load.i8 v8 align 0
  v10 = load.i8 v8+1 align 0
  v11 = icmp.eq v9, v2
  v12 = zext.i64 v11
  v13 = icmp.eq v10, v2
  v14 = zext.i64 v13
  v15 = add.i64 v7, v12
  v16 = add.i64 v15, v14
  store v10, v8 align 0
  v17 = add.i64 v6, v4
  v18 = icmp.ult v17, v1
  br v18, b1(v17, v16), b2(v16)
b2(v19: i64):
  ret v19
)";
    let drv = "#include <stdint.h>\nunsigned char cls(unsigned char);\nunsigned short pick(int);\nint64_t cnt(unsigned char *, int64_t, unsigned char);\nint main(void) {\n  if (cls(1) != 200 || cls(2) != 7 || cls(3) != 255 || cls(4) != 200 || cls(0) != 200 || cls(9) != 209 || cls(100) != 44) return 1;\n  if (pick(0) != 40000 || pick(5) != 65534) return 2;\n  unsigned char s[10] = {3, 9, 9, 3, 9, 1, 3, 3, 0, 9};\n  if (cnt(s, 10, 3) != 4 || cnt(s, 0, 3) != 0) return 3;\n  for (int k = 0; k < 10; k += 2) if (s[k] != s[k + 1]) return 4;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// The parameters of the block after a loop, which an edge before the loop also enters, take the loop's
// parameter registers; the loop leaves through a block of its own, so its steps outlive the loop and hold
// those registers last. Values the block computes next take other registers: the last parameter lives on.
@test
fn a_loop_exit_keeps_the_registers_it_shares_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @lev fn global
fn @lev
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 64
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 2
  v5 = icmp.ugt v0, v1
  br v5, b1(v0, v2, v2), b3(v0, v2, v2)
b1(v6: i64, v7: i64, v8: i64):
  v9 = sub.i64 v6, v3
  v10 = lshr.i64 v9, v4
  v11 = add.i64 v7, v10
  v12 = shl.i64 v10, v3
  v13 = sub.i64 v6, v12
  v14 = add.i64 v8, v3
  v15 = icmp.ugt v13, v1
  br v15, b1(v13, v11, v14), b2
b2:
  jmp b3(v13, v11, v14)
b3(v16: i64, v17: i64, v18: i64):
  v19 = shl.i64 v17, v3
  v20 = lshr.i64 v19, v4
  v21 = and.i64 v19, v1
  v22 = xor.i64 v20, v16
  v23 = add.i64 v22, v21
  v24 = mul.i64 v23, v18
  v25 = add.i64 v24, v18
  ret v25
)";
    let drv = "#include <stdint.h>\nuint64_t lev(uint64_t);\nstatic uint64_t ref(uint64_t bl) {\n  uint64_t k = 0, n = 0;\n  while (bl > 64) { uint64_t t = (bl - 1) >> 2; k += t; bl -= t << 1; n++; }\n  uint64_t a = k << 1;\n  return (((a >> 2) ^ bl) + (a & 64)) * n + n;\n}\nint main(void) {\n  uint64_t xs[6] = {0, 64, 65, 100, 1000, 123456789};\n  for (int i = 0; i < 6; i++) if (lev(xs[i]) != ref(xs[i])) return i + 1;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A branch past a loop that passes only constants to the block after it moves them in a stub past the last
// block (`lv::Live::late`): the block's parameters take registers after the loop. `cnt` counts matches
// (the integer constants on an empty slice), `fsum` adds floats (a float constant).
@test
fn constants_into_a_block_past_a_loop_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @cnt fn global
sym @fsum fn global
fn @cnt
  sig (ptr, i64, i8) -> i64
b0(v0: ptr, v1: i64, v2: i8):
  v3 = iconst.i64 0
  v4 = iconst.i64 7
  v5 = icmp.eq v1, v3
  br v5, b3(v3, v4), b1(v3, v3)
b1(v6: i64, v7: i64):
  v8 = ptradd v0, v6 * 1
  v9 = load.i8 v8 align 0
  v10 = icmp.eq v9, v2
  v11 = zext.i64 v10
  v12 = add.i64 v7, v11
  v13 = iconst.i64 1
  v14 = add.i64 v6, v13
  v15 = icmp.ult v14, v1
  br v15, b1(v14, v12), b2
b2:
  jmp b3(v12, v14)
b3(v16: i64, v17: i64):
  v18 = iconst.i64 1000
  v19 = mul.i64 v17, v18
  v20 = add.i64 v16, v19
  ret v20
fn @fsum
  sig (ptr, i64) -> f64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = fconst.f64 0x4004000000000000
  v4 = icmp.eq v1, v2
  br v4, b3(v3), b1(v2, v3)
b1(v5: i64, v6: f64):
  v7 = ptradd v0, v5 * 8
  v8 = load.f64 v7 align 3
  v9 = fadd.f64 v6, v8
  v10 = iconst.i64 1
  v11 = add.i64 v5, v10
  v12 = icmp.ult v11, v1
  br v12, b1(v11, v9), b2
b2:
  jmp b3(v9)
b3(v13: f64):
  v14 = fconst.f64 0x4000000000000000
  v15 = fmul.f64 v13, v14
  ret v15
)";
    let drv = "#include <stdint.h>\nint64_t cnt(const uint8_t *, int64_t, uint8_t);\ndouble fsum(const double *, int64_t);\nint main(void) {\n  uint8_t s[5] = {4, 1, 4, 4, 9};\n  if (cnt(s, 0, 4) != 7000 || cnt(s, 5, 4) != 5003 || cnt(s, 2, 9) != 2000) return 1;\n  double d[3] = {1.0, 0.5, 4.0};\n  if (fsum(d, 0) != 5.0 || fsum(d, 3) != 16.0) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// `skip`'s branches before and after its loop pass the same constant to the block past the loop, one edge
// record for both (`SHARE`): the branch before the loop moves in a stub (`lv::Live::late`), the one after
// the loop, the block's only other way in, in place.
@test
fn a_shared_edge_past_a_loop_runs() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @skip fn global
fn @skip
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 5
  v5 = icmp.eq v1, v3
  br v5, b4(v4), b1(v3, v3)
b1(v6: i64, v7: i64):
  v8 = ptradd v0, v6 * 8
  v9 = load.i64 v8 align 3
  v10 = add.i64 v7, v9
  v11 = iconst.i64 1
  v12 = add.i64 v6, v11
  v13 = icmp.ult v12, v1
  br v13, b1(v12, v10), b2
b2:
  v14 = icmp.eq v2, v3
  br v14, b4(v4), b3
b3:
  ret v10
b4(v15: i64):
  v16 = iconst.i64 100
  v17 = mul.i64 v15, v16
  ret v17
)";
    let drv = "#include <stdint.h>\nint64_t skip(const int64_t *, int64_t, int64_t);\nint main(void) {\n  int64_t s[3] = {1, 2, 4};\n  if (skip(s, 0, 1) != 500 || skip(s, 3, 0) != 500 || skip(s, 3, 1) != 7) return 1;\n  return 0;\n}\n";
    assert_eq(run_native_with(lir, drv, SHARE), 0);
}

// Switches with a case of 0 (arm64 `cbz`): `last` tests it last, its block next (the default's is cold:
// the branch inverts to it, `cbnz`), `first` tests it first, `byte` on an 8-bit value, `wide` on a 64-bit one.
@test
fn switch_cases_of_zero_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @last fn global
sym @first fn global
sym @byte fn global
sym @wide fn global
fn @last
  sig (i32) -> i32
b0(v0: i32):
  switch v0 [3 -> b2, 0 -> b1] else b3
b1:
  v1 = iconst.i32 10
  ret v1
b2:
  v2 = iconst.i32 20
  ret v2
b3: cold
  v3 = iconst.i32 30
  ret v3
fn @first
  sig (i32) -> i32
b0(v0: i32):
  switch v0 [0 -> b3, 7 -> b2, 9 -> b1] else b1
b1:
  v1 = iconst.i32 1
  ret v1
b2:
  v2 = iconst.i32 2
  ret v2
b3:
  v3 = iconst.i32 3
  ret v3
fn @byte
  sig (i8) -> i32
b0(v0: i8):
  switch v0 [0 -> b1, 5 -> b2] else b3
b1:
  v1 = iconst.i32 1
  ret v1
b2:
  v2 = iconst.i32 2
  ret v2
b3:
  v3 = iconst.i32 3
  ret v3
fn @wide
  sig (i64) -> i32
b0(v0: i64):
  switch v0 [8 -> b2, 0 -> b1] else b3
b1:
  v1 = iconst.i32 1
  ret v1
b2:
  v2 = iconst.i32 2
  ret v2
b3:
  v3 = iconst.i32 3
  ret v3
)";
    let drv = "#include <stdint.h>\nint32_t last(int32_t);\nint32_t first(int32_t);\nint32_t byte(uint8_t);\nint32_t wide(int64_t);\nint main(void) {\n  if (last(0) != 10 || last(3) != 20 || last(1) != 30 || last(-1) != 30) return 1;\n  if (first(0) != 3 || first(7) != 2 || first(9) != 1 || first(4) != 1) return 2;\n  if (byte(0) != 1 || byte(5) != 2 || byte(255) != 3) return 3;\n  if (wide(0) != 1 || wide(8) != 2 || wide(1LL << 32) != 3) return 4;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Float selects on a comparison with +0.0 as one side (x86-64: the mask's other half alone, `andnps` or
// `andps`): `lo` gives 0 below 0, `hi` gives 0 unless above 1, in both widths; a NaN takes the false side.
@test
fn float_selects_of_zero_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @lo fn global
sym @hi fn global
sym @lo64 fn global
fn @lo
  sig (f32) -> f32
b0(v0: f32):
  v1 = fconst.f32 0x0
  v2 = fcmp.olt v0, v1
  v3 = select.f32 v2, v1, v0
  ret v3
fn @hi
  sig (f32) -> f32
b0(v0: f32):
  v1 = fconst.f32 0x0
  v2 = fconst.f32 0x3f800000
  v3 = fcmp.ogt v0, v2
  v4 = select.f32 v3, v0, v1
  ret v4
fn @lo64
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x0
  v2 = fcmp.olt v0, v1
  v3 = select.f64 v2, v1, v0
  ret v3
)";
    let drv = "#include <math.h>\nfloat lo(float);\nfloat hi(float);\ndouble lo64(double);\nint main(void) {\n  if (lo(-2.5f) != 0.0f || signbit(lo(-2.5f)) || lo(0.75f) != 0.75f || !isnan(lo(NAN))) return 1;\n  if (hi(2.5f) != 2.5f || hi(0.5f) != 0.0f || signbit(hi(0.5f)) || hi(NAN) != 0.0f) return 2;\n  if (lo64(-1e300) != 0.0 || lo64(3.0) != 3.0 || !isnan(lo64(NAN))) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Aggregate arguments at addresses in registers load their parts in the call's parallel move. Each
// address arrives in the argument register that the other aggregate's parts take: `pass2`'s first part
// waits until the loads through its register's old value are done, `pass1`'s two loads form a cycle.
@test
fn aggregate_parts_load_through_argument_registers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @two fn global ext
sym @one fn global ext
sym @pass2 fn global
sym @pass1 fn global
fn @pass2
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = call.i64 @two(v1, v0) : (l0, l0) -> i64
  ret v2
fn @pass1
  layout l0 size 8 align 3 [0 i64]
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = call.i64 @one(v1, v0) : (l0, l0) -> i64
  ret v2
)";
    let drv = "#include <stdint.h>\nstruct P { int64_t a, b; };\nstruct Q { int64_t a; };\nint64_t two(struct P x, struct P y) { return x.a + 10 * x.b + 100 * y.a + 1000 * y.b; }\nint64_t one(struct Q x, struct Q y) { return x.a + 10 * y.a; }\nint64_t pass2(struct P *, struct P *);\nint64_t pass1(struct Q *, struct Q *);\nint main(void) {\n  struct P p = {1, 2}, q = {3, 4};\n  if (pass2(&p, &q) != 2143) return 1;\n  struct Q r = {5}, s = {6};\n  if (pass1(&r, &s) != 56) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A loop whose product by a constant is the first addend of a sum (arm64 `madd`, the constant kept in a
// register) parses decimal digits.
@test
fn a_loop_of_products_added_to_runs() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @parse fn global
fn @parse
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  v4 = iconst.i32 10
  v5 = iconst.i8 48
  v6 = iconst.i64 1
  v7 = icmp.eq v1, v2
  br v7, b2(v3), b1(v2, v3)
b1(v8: i64, v9: i32):
  v10 = ptradd v0, v8 * 1
  v11 = load.i8 v10 align 0
  v12 = sub.i8 v11, v5
  v13 = zext.i32 v12
  v14 = mul.i32 v9, v4
  v15 = add.i32 v14, v13
  v16 = add.i64 v8, v6
  v17 = icmp.ult v16, v1
  br v17, b1(v16, v15), b2(v15)
b2(v18: i32):
  ret v18
)";
    let drv = "#include <stdint.h>\nint32_t parse(const char *, int64_t);\nint main(void) {\n  if (parse(\"1234567\", 7) != 1234567) return 1;\n  if (parse(\"\", 0) != 0) return 2;\n  if (parse(\"90\", 2) != 90) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A result in registers whose parts swap the parameters' registers (a cycle the moves break through a
// free register, the result needing no memory), integer and float, and one a return of memory reads.
@test
fn results_that_swap_registers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @order fn global
sym @forder fn global
sym @kept fn global
fn @order
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64, i64) -> l0
b0(v0: i64, v1: i64, v2: ptr):
  v3 = icmp.slt v0, v1
  br v3, b2, b1
b1:
  store v1, v2 align 3
  store v0, v2+8 align 3
  ret
b2:
  store v0, v2 align 3
  store v1, v2+8 align 3
  ret
fn @forder
  layout l0 size 16 align 3 [0 f64, 8 f64]
  sig (f64, f64) -> l0
b0(v0: f64, v1: f64, v2: ptr):
  v3 = fcmp.olt v0, v1
  br v3, b2, b1
b1:
  store v1, v2 align 3
  store v0, v2+8 align 3
  ret
b2:
  store v0, v2 align 3
  store v1, v2+8 align 3
  ret
fn @kept
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64, i64) -> l0
b0(v0: i64, v1: i64, v2: ptr):
  store v1, v2 align 3
  store v0, v2+8 align 3
  v3 = load.i64 v2 align 3
  v4 = add.i64 v3, v0
  store v4, v2+8 align 3
  ret
)";
    let drv = "#include <stdint.h>\ntypedef struct { int64_t a, b; } P;\ntypedef struct { double a, b; } F;\nP order(int64_t, int64_t);\nF forder(double, double);\nP kept(int64_t, int64_t);\nint main(void) {\n  P p = order(9, 4);\n  if (p.a != 4 || p.b != 9) return 1;\n  p = order(-3, 5);\n  if (p.a != -3 || p.b != 5) return 2;\n  F f = forder(2.5, -1.0);\n  if (f.a != -1.0 || f.b != 2.5) return 3;\n  p = kept(3, 10);\n  if (p.a != 10 || p.b != 13) return 4;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// wasm32: a wide constant that only vector shifts read, as their count, is never made: no `v128.const`
// (FD 0C). The shifts give the C results.
@test
fn a_constant_shift_count_makes_no_vector() {
    let lir = M"(lir ptr 4
sym @sh fn global
fn @sh
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.v4i32 v0 align 2
  v2 = wconst.v4i32 0x300000003, 0x300000003
  v3 = ashr.v4i32 v1, v2
  v4 = shl.v4i32 v3, v2
  store v4, v0 align 2
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let vc: [u8; 2] = [0xFD, 0x0C];
    assert(!holds(&obj, vc[0..2]), "no v128.const");
    let drv = "#include <stdint.h>\nvoid sh(int32_t *);\nint main(void) {\n  int32_t a[4] = {-17, 17, 100, -1};\n  sh(a);\n  return !(a[0] == -24 && a[1] == 16 && a[2] == 96 && a[3] == -8);\n}\n";
    let t8 = format("lir ptr 8\n{}", lir.slice(10, lir.len()));
    if cli::has_cc() {
        assert_eq(run_native(&t8, drv), 0);
        assert_eq(run_wasm(&t8, drv), 0);
    }
}

// Float to integer conversions saturate, NaN to 0, as the evaluator defines them. wasm32 converts to 32 and
// 64 bits with `trunc_sat` (`i32.trunc_sat_f64_s` FC 02, `i64.trunc_sat_f64_s` FC 06, `_u` FC 07).
@test
fn float_to_integer_conversions_saturate() {
    let lir = M"(lir ptr 8
sym @conv fn global
fn @conv
  sig (f64, ptr) -> void
b0(v0: f64, v1: ptr):
  v2 = fptosi.i32 v0
  v3 = fptoui.i8 v0
  v4 = fptosi.i64 v0
  v5 = fptoui.i64 v0
  v6 = zext.i64 v2
  v7 = zext.i64 v3
  store v6, v1 align 3
  store v7, v1+8 align 3
  store v4, v1+16 align 3
  store v5, v1+24 align 3
  ret
)";
    let mut obj = Vector::<u8>::new();
    let t4 = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&t4, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let sat: [u8; 6] = [0xFC, 0x02, 0xFC, 0x06, 0xFC, 0x07];
    assert(holds(&obj, sat[0..2]) && holds(&obj, sat[2..4]) && holds(&obj, sat[4..6]), "trunc_sat");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\n#include <math.h>\nvoid conv(double, uint64_t *);\nint main(void) {\n  double in[7] = {NAN, 1e20, -1e20, -0.5, 300.0, 2147483647.5, 1.8e19};\n  uint64_t want[7][4] = {\n    {0, 0, 0, 0},\n    {0x7fffffff, 255, 0x7fffffffffffffffULL, 0xffffffffffffffffULL},\n    {0x80000000, 0, 0x8000000000000000ULL, 0},\n    {0, 0, 0, 0},\n    {300, 255, 300, 300},\n    {0x7fffffff, 255, 2147483647, 2147483647},\n    {0x7fffffff, 255, 0x7fffffffffffffffULL, 18000000000000000000ULL},\n  };\n  for (int i = 0; i < 7; i++) {\n    uint64_t o[4];\n    conv(in[i], o);\n    for (int k = 0; k < 4; k++) if (o[k] != want[i][k]) return 1 + i;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A vector wider than the C side's vector registers (16 bytes here) passes as C declares it, a struct of
// its lanes: through memory (System V: on the stack, the result through rdi; arm64 and Microsoft x64:
// by reference, the result through x8 or rcx). A bare `vector_size(32)` type is no such case: gcc and
// clang return one differently without AVX.
@test
fn wide_vectors_cross_the_c_abi() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @tw fn global\nfn @tw\n  sig (v8f32) -> v8f32\nb0(v0: v8f32):\n  v1 = fadd.v8f32 v0, v0\n  ret v1\n";
    let drv = "typedef struct { _Alignas(32) float l[8]; } v8;\nv8 tw(v8);\nint main(void) {\n  v8 a = {{1, 2, 3, 4, 5, 6, 7, 8}};\n  v8 r = tw(a);\n  for (int i = 0; i < 8; i++) if (r.l[i] != 2 * a.l[i]) return 1;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A program of two modules, `main` and `lib`, that pass arrays, results, a widened f32, enums with payloads and
// borrowed dyn values across modules: built with each module alone native, the calls cross between C and native code
// both ways and must agree with C's ABI.
const MIXED_LIB: str<'static> = M"(pub interface Sh { fn area(self: &Self) i32; }
pub struct Row { pub w: i32 }
extend Row as Sh { pub fn area(self: &Self) i32 { return self.w; } }
@noinline
pub fn bump(mut a: [i32; 4]) i32 { a[0] = 9; return a[0] + a[3]; }
@noinline
pub fn quad(k: i32) [i32; 4] { return [k, k + 1, k + 2, k + 3]; }
@noinline
pub fn halves() [f32; 4] { return [0.5, 1.5, 2.5, 3.5]; }
@noinline
pub fn twice(x: f64) f64 { return 2.0 * x; }
@noinline
pub fn areas(v: &Vector<&dyn Sh>) i32 { return v.at(0).area() + v.at(1).area(); }
@noinline
pub fn pick(o: Option<u64>, d: u64) u64 { return o.unwrap_or(d); }
@noinline
pub fn pickf(o: Option<f64>, d: f64) f64 { return o.unwrap_or(d); }
@noinline
pub fn some(x: f64) Option<f64> { return Option::<f64>::Some(x); }
)";

const MIXED_MAIN: str<'static> = M"(import lib;
fn main() i32 {
    let a: [i32; 4] = [1, 2, 3, 4];
    if lib::bump(a) != 13 || a[0] != 1 { return 1; }
    if lib::quad(5)[3] != 8 || lib::halves()[2] != 2.5 { return 2; }
    let g: fn(f64) f64 = lib::twice;
    let x: f32 = 1.25;
    if g(x) != 2.5 { return 3; }
    let r = lib::Row { w: 3 };
    let q = lib::Row { w: 4 };
    let mut v: Vector<&dyn lib::Sh> = Vector::new();
    v.push(&r);
    v.push(&q);
    if lib::areas(&v) != 7 { return 4; }
    if lib::pick(Option::<u64>::Some(7), 5) != 7 || lib::pick(Option::<u64>::None, 5) != 5 { return 5; }
    if lib::pickf(Option::<f64>::None, 1.5) != 1.5 || lib::some(2.5).unwrap_or(0.0) != 2.5 { return 6; }
    return 0;
}
)";

// C values of `@layout` types pass as the scalars their header's typedefs name: a `double` handle in a
// vector register, an `unsigned long long` one and a pointer one in integer registers, from native code. The
// header's pointer constants (a cast to `void *`, and to a typedef of a pointer) are read too.
@test
fn header_scalars_cross_the_c_abi() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "h.h",
        "typedef double dv;\ntypedef unsigned long long hv;\ntypedef struct node *pv;\n#define VBAD ((void *)-2)\n#define HBAD ((pv)(long long)-1)\ndv mk(double x);\ndouble get(dv v);\ndv half(dv v, hv k, dv w);\nhv inc(hv k, dv v);\npv same(pv x);\n",
    );
    p.mkfile(
        "h.c",
        "#include \"h.h\"\ndv mk(double x) { return x; }\ndouble get(dv v) { return v; }\ndv half(dv v, hv k, dv w) { return v / 2 + k + w; }\nhv inc(hv k, dv v) { return k + (hv)v; }\npv same(pv x) { return x; }\n",
    );
    assert(p.c_lib("hs", "h.c"), "the C library builds");
    p.mkfile(
        "main.spc",
        format(
            "@link(\"-L{} -lhs\")\nextern \"C\" \"h.h\" {{\n    @layout(8, 8)\n    type dv;\n    @layout(8, 8)\n    type hv;\n    @layout(sizeof(usize), sizeof(usize))\n    type pv;\n    fn mk(x: f64) dv;\n    fn get(v: dv) f64;\n    fn half(v: dv, k: hv, w: dv) dv;\n    fn inc(k: hv, v: dv) hv;\n    fn same(x: pv) pv;\n    const VBAD: *mut void;\n    const HBAD: *mut void;\n}}\n\nfn main() i32 {{\n    let k = unsafe inc(unsafe zeroed::<hv>(), unsafe mk(4.0));\n    let r = unsafe get(unsafe half(unsafe mk(3.0), k, unsafe mk(0.25)));\n    let q = unsafe same(unsafe zeroed::<pv>());\n    if r != 5.75 || unsafe *(((&q) as *const pv) as *const usize) != 0 {{\n        return 1;\n    }}\n    if VBAD as usize != usize::MAX - 1 || HBAD as usize != usize::MAX {{\n        return 2;\n    }}\n    return 0;\n}}\n",
            p.dir(),
        ).as_str(),
    );
    assert(cli::superc_in(p.dir(), "build main.spc -o bin").ok(), "the program builds");
    assert_eq(p.run_bin(), 0);
}

// Header structs and unions of `@layout` types pass by value as the C compiler passes them, from native
// code: the header's members give their leaves (`bindgen::c_layout`): a double and an integer, three floats
// (a homogeneous aggregate on arm64), memory past 16 bytes, a union, a nested struct with an array.
@test
fn header_structs_cross_the_c_abi() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "h.h",
        "typedef struct { double a; long long b; } pair;\ntypedef struct { float x, y, z; } v3;\ntypedef struct { int a[6]; } big;\ntypedef union { double d; long long i; } num;\ntypedef struct { pair p; float f[2]; } nest;\npair mkp(double a, long long b);\ndouble sump(pair p);\nv3 mk3(float x, float y, float z);\nfloat dot3(v3 a, v3 b);\nbig mkb(int k);\nint sumb(big g);\nnum mku(long long i);\nlong long getu(num u);\nnest mkn(double a, long long b, float f);\ndouble sumn(nest n);\n",
    );
    p.mkfile(
        "h.c",
        "#include \"h.h\"\npair mkp(double a, long long b) { pair p = { a, b }; return p; }\ndouble sump(pair p) { return p.a + (double)p.b; }\nv3 mk3(float x, float y, float z) { v3 v = { x, y, z }; return v; }\nfloat dot3(v3 a, v3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }\nbig mkb(int k) { big g; for (int i = 0; i < 6; i++) g.a[i] = k + i; return g; }\nint sumb(big g) { int s = 0; for (int i = 0; i < 6; i++) s += g.a[i]; return s; }\nnum mku(long long i) { num u; u.i = i; return u; }\nlong long getu(num u) { return u.i; }\nnest mkn(double a, long long b, float f) { nest n = { { a, b }, { f, 2 * f } }; return n; }\ndouble sumn(nest n) { return n.p.a + (double)n.p.b + n.f[0] + n.f[1]; }\n",
    );
    assert(p.c_lib("hr", "h.c"), "the C library builds");
    p.mkfile(
        "main.spc",
        format(
            "@link(\"-L{} -lhr\")\nextern \"C\" \"h.h\" {{\n    @layout(16, 8)\n    type pair;\n    @layout(12, 4)\n    type v3;\n    @layout(24, 4)\n    type big;\n    @layout(8, 8)\n    type num;\n    @layout(24, 8)\n    type nest;\n    fn mkp(a: f64, b: i64) pair;\n    fn sump(p: pair) f64;\n    fn mk3(x: f32, y: f32, z: f32) v3;\n    fn dot3(a: v3, b: v3) f32;\n    fn mkb(k: i32) big;\n    fn sumb(g: big) i32;\n    fn mku(i: i64) num;\n    fn getu(u: num) i64;\n    fn mkn(a: f64, b: i64, f: f32) nest;\n    fn sumn(n: nest) f64;\n}}\n\nfn main() i32 {{\n    if unsafe sump(unsafe mkp(1.5, 2)) != 3.5 {{\n        return 1;\n    }}\n    if unsafe dot3(unsafe mk3(1.0, 2.0, 3.0), unsafe mk3(4.0, 5.0, 6.0)) != 32.0 {{\n        return 2;\n    }}\n    if unsafe sumb(unsafe mkb(3)) != 33 {{\n        return 3;\n    }}\n    if unsafe getu(unsafe mku(41)) != 41 {{\n        return 4;\n    }}\n    if unsafe sumn(unsafe mkn(1.5, 2, 0.25)) != 4.25 {{\n        return 5;\n    }}\n    return 0;\n}}\n",
            p.dir(),
        ).as_str(),
    );
    assert(cli::superc_in(p.dir(), "build main.spc -o bin").ok(), "the program builds");
    assert_eq(p.run_bin(), 0);
}

// A 128-bit integer that a C function takes, from the slot the LIR copies it into: Microsoft x64 passes
// the slot's address, the slot aligned to 16 bytes for C's `movaps` (`x64gen::Gen::by_address`), so the one
// copy is the LIR's: no `movdqu` copies it again. The C function gets the value on the host and on wasm32.
@test
fn a_c_128_bit_argument_is_one_aligned_copy() {
    let lir = M"(lir ptr 8
sym @pass fn global
sym @take fn global ext
fn @pass
  layout l0 size 16 align 3 [0 i128]
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  store v0, v2 align 3
  store v1, v2+8 align 3
  v3 = call.i64 @take(v2) : (l0) -> i64
  ret v3
)";
    let mut w = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut w),
        "the Microsoft x64 object",
    );
    let (mut lea16, mut movdqu): (u32, u32) = (0, 0);
    for k in 0..w.len() - 4 {
        // LEA rcx, [rsp + d8] (48 8D 4C 24 d8) of a multiple of 16; MOVDQU (F3, a REX or none, 0F 6F or 7F).
        lea16 += (w[k] == 0x48 && w[k + 1] == 0x8D && w[k + 2] == 0x4C && w[k + 3] == 0x24 && w[k + 4] % 16 == 0) as u32;
        let o = k + 1 + ((w[k + 1] & 0xF0) == 0x40) as usize;
        movdqu += (w[k] == 0xF3 && w[o] == 0x0F && (w[o + 1] == 0x6F || w[o + 1] == 0x7F)) as u32;
    }
    assert_eq(lea16, 1);
    assert_eq(movdqu, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t pass(int64_t, int64_t);
int64_t take(__int128 x) { return (int64_t)(x >> 32); }
int main(void) {
  return pass(0x123456789ABCDEFll, 0x7766554433221100ll) != 0x3322110001234567ll;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// std's `i128` and `u128` (an aggregate of one i128 leaf: `abi::int128`) pass as C's `__int128`: AAPCS64
// takes an even register pair (Apple's variant the next two) and 16-byte stack alignment, System V the
// 16-byte stack alignment, Microsoft x64 a pointer to a copy and xmm0 for C's result (rax and rdx for
// Super-C's own convention), wasm32 two i64 and the result through a pointer. The functions take and
// give `__int128` with a C driver on the host and on wasm32, and call C with one.
@test
fn c_128_bit_integers_pass_as_the_c_compiler_passes_them() {
    let lir = M"(lir ptr 8
sym @five fn global
sym @nine fn global
sym @call5 fn global
sym @c5 fn global ext
fn @five
  layout l0 size 16 align 3 [0 i128]
  sig (i64, i64, i64, i64, i64, l0) -> l0
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: ptr, v6: ptr):
  v7 = load.i64 v5 align 3
  v8 = load.i64 v5+8 align 3
  v9 = add.i64 v7, v0
  v10 = add.i64 v8, v4
  store v9, v6 align 3
  store v10, v6+8 align 3
  ret
fn @nine
  layout l0 size 16 align 3 [0 i128]
  sig (i64, i64, i64, i64, i64, i64, i64, i64, i32, l0) -> l0
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i32, v9: ptr, v10: ptr):
  v11 = load.i64 v9 align 3
  v12 = load.i64 v9+8 align 3
  v13 = sext.i64 v8
  v14 = add.i64 v11, v13
  v15 = add.i64 v12, v7
  store v14, v10 align 3
  store v15, v10+8 align 3
  ret
fn @call5
  layout l0 size 16 align 3 [0 i128]
  sig (l0) -> l0
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 1
  v3 = iconst.i64 2
  v4 = iconst.i64 3
  v5 = iconst.i64 4
  v6 = iconst.i64 5
  call @c5(v2, v3, v4, v5, v6, v0, v1) : (i64, i64, i64, i64, i64, l0) -> l0
  ret
)";
    let mut err = String::new();
    let p = lparse::parse(lir, &mut err).unwrap();
    let five = &p.bodies[p.syms[p.find_symbol("five") as usize].def as usize];
    let nine = &p.bodies[p.syms[p.find_symbol("nine") as usize].def as usize];
    let mut lay = ab::CallLayout::new();
    aa::classify(five, five.sig, 8, false, 16, &mut lay);
    assert(lay.locs[5].kind == ab::L_REG && lay.parts[lay.locs[5].p0 as usize].reg == 6, "AAPCS64: x6 and x7");
    aa::classify(five, five.sig, 8, true, 16, &mut lay);
    assert(lay.locs[5].kind == ab::L_REG && lay.parts[lay.locs[5].p0 as usize].reg == 5, "Apple: x5 and x6");
    aa::classify(nine, nine.sig, 8, false, 16, &mut lay);
    assert(lay.locs[9].kind == ab::L_STACK && lay.locs[9].off == 16, "AAPCS64: at 16, past an 8-byte slot");
    aa::classify(nine, nine.sig, 8, true, 16, &mut lay);
    assert(lay.locs[9].kind == ab::L_STACK && lay.locs[9].off == 16, "Apple: at 16, past 4 bytes");
    sv::classify(nine, nine.sig, 8, 16, &mut lay);
    assert(lay.locs[9].kind == ab::L_STACK && lay.locs[9].off == 32, "System V: at 32, past three slots");
    w64::classify(five, five.sig, 8, false, &mut lay);
    let r = lay.parts[lay.ret.p0 as usize];
    assert(
        lay.locs[5].kind == ab::L_REF_STACK && lay.ret.kind == ab::L_REG && r.v && r.size == 16,
        "Microsoft x64: xmm0",
    );
    w64::classify(five, five.sig, 8, true, &mut lay);
    assert(
        lay.ret.kind == ab::L_REG && lay.ret.n == 2 && !lay.parts[lay.ret.p0 as usize].v,
        "Super-C's own: rax and rdx",
    );
    let mut ws = wa::WSig::new();
    wa::classify(five, five.sig, 16, &mut ws);
    assert(ws.params[5].kind == wa::P_I128 && ws.params[5].leaf && ws.sret(), "wasm32: two i64");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
typedef __int128 i128;
typedef long long i64;
i128 five(i64, i64, i64, i64, i64, i128);
i128 nine(i64, i64, i64, i64, i64, i64, i64, i64, int, i128);
i128 call5(i128);
i128 c5(i64 a, i64 b, i64 c, i64 d, i64 e, i128 x) { return x * 3 + a + 10 * b + 100 * c + 1000 * d + 10000 * e; }
static i128 words(uint64_t lo, uint64_t hi) { return (i128)((unsigned __int128)hi << 64 | lo); }
int main(void) {
  i128 x = words(0xFEDCBA9876543210ull, 0x0123456789ABCDEFull);
  if (five(1, 2, 3, 4, 5, x) != words(0xFEDCBA9876543211ull, 0x0123456789ABCDF4ull)) return 1;
  if (nine(1, 2, 3, 4, 5, 6, 7, 8, -9, x) != words(0xFEDCBA9876543207ull, 0x0123456789ABCDF7ull)) return 2;
  if (call5(x) != c5(1, 2, 3, 4, 5, x)) return 3;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A call result the target returns in registers (an `i128`, a struct of two words) goes to its use as the
// words of those registers (`lir::lower::Lower::word_result`): in an optimized build no 16-byte copy moves
// it through memory (System V x86-64's `movdqu` or `movups`, AAPCS64's `ldr` or `str` of a q register).
@test
fn register_results_copy_no_memory() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "[lib]\nname = \"w\"\n");
    p.mkfile(
        "src/lib.spc",
        M"(extern "C" {
    fn ext5(a: i64, x: i128) i128;
    fn exts(a: i64) P;
}

pub struct P {
    pub a: i64,
    pub b: i64,
}

@export("pass5")
pub fn pass5(x: i128) i128 {
    return unsafe ext5(3, x);
}

@export("pps")
pub fn pps(a: i64) P {
    return unsafe exts(a);
}

@export("sum5")
pub fn sum5(x: i128) i64 {
    let r = unsafe ext5(3, x);
    return (r >> 64) as i64 + r as i64;
}
)",
    );
    for arch in ["x86_64", "aarch64"] {
        let r = cli::superc_in(p.dir(), format("build --lib --profile=release --target=linux --arch={}", arch).as_str());
        if !r.ok() {
            r.show();
        }
        assert(r.ok(), arch);
        let o = file_bytes(format("{}/build/release-lib/raw/lib.o", p.dir()).as_str());
        let mut texts = Vector::<(usize, usize)>::new();
        elf_texts(&o, &mut texts);
        assert_eq(texts.len(), 3);
        let mut copies: u32 = 0;
        for t in 0..texts.len() {
            let (at, size) = texts[t];
            for k in at..at + size {
                if arch == "x86_64" && k + 2 < at + size {
                    // movdqu (F3 0F 6F, F3 0F 7F) and movups (0F 10, 0F 11, no prefix).
                    copies += (o[k] == 0xF3 && o[k + 1] == 0x0F && (o[k + 2] == 0x6F || o[k + 2] == 0x7F)) as u32;
                    copies += (o[k] == 0x0F && (o[k + 1] == 0x10 || o[k + 1] == 0x11) && (k == at || o[k - 1] != 0xF3 && o[k - 1] != 0xF2 && o[k - 1] != 0x66)) as u32;
                } else if arch == "aarch64" && (k - at) % 4 == 0 {
                    // LDR and STR of a q register at an unsigned offset, LDUR and STUR of one, LDP and STP
                    // of two.
                    let w = le_at(&o, k, 4) as u32;
                    copies += ((w & 0xFF800000) == 0x3D800000 || (w & 0xFF800C00) == 0x3C800000 || (w & 0xFE000000) == 0xAC000000) as u32;
                }
            }
        }
        assert_eq(copies, 0);
    }
}

// Microsoft x64 returns a 128-bit integer in xmm0 under C's convention (`win64`; functions C reaches): a
// call's result loads take its 8-byte halves
// from the register (`movq`, `psrldq`: `Gen::relay_halves`), the stores of a body's own result put them
// there (`movq`, `punpcklqdq`: `ret_moves`), and a result the body returns as the call gave it stays in xmm0
// (`passes_halves`). No 16-byte access moves either through memory but the copy of the argument the callee
// takes by address. The C driver checks the values on every host.
@test
fn microsoft_x64_takes_128_bit_results_from_xmm0() {
    let head = M"(lir ptr 8
sym @ext5 fn global ext
sym @pass5 fn global used
sym @sum5 fn global used
sym @mk fn global used
)";
    let pass = M"(fn @pass5
  layout l0 size 16 align 3 [0 i128]
  sig (l0) -> l0
  slot s0 size 16 align 3
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 3
  v3 = slotaddr s0
  call @ext5(v2, v0, v3) : (i64, l0) -> l0
  v4 = load.i64 v3 align 3
  v5 = load.i64 v3+8 align 3
  store v4, v1 align 0
  store v5, v1+8 align 0
  ret
)";
    let sum = M"(fn @sum5
  layout l0 size 16 align 3 [0 i128]
  sig (l0) -> i64
  slot s0 size 16 align 3
b0(v0: ptr):
  v1 = iconst.i64 3
  v2 = slotaddr s0
  call @ext5(v1, v0, v2) : (i64, l0) -> l0
  v3 = load.i64 v2 align 3
  v4 = load.i64 v2+8 align 3
  v5 = add.i64 v3, v4
  ret v5
)";
    let mk = M"(fn @mk
  layout l0 size 16 align 3 [0 i128]
  sig (i64, i64) -> l0
b0(v0: i64, v1: i64, v2: ptr):
  v3 = add.i64 v0, v1
  store v3, v2 align 0
  store v1, v2+8 align 0
  ret
)";
    let x64 = tgt::axis_index("x86_64", true);
    // Per function: its 16-byte moves (movdqu), byte shifts (psrldq) and unpacks (punpcklqdq).
    let want: [(str, u32, u32, u32); 3] = [(pass, 2, 0, 0), (sum, 2, 1, 0), (mk, 0, 0, 1)];
    for f in 0..3 {
        let (body, moves, shifts, unpacks) = want[f];
        let mut obj = Vector::<u8>::new();
        let text = format("{}{}", head, body);
        assert(object_of(&text, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Microsoft x64 object");
        let (mut m, mut sh, mut un): (u32, u32, u32) = (0, 0, 0);
        for k in 0..obj.len() - 4 {
            let r = ast_pick_rex(obj[k + 1]);
            m += (obj[k] == 0xF3 && obj[k + 1 + r] == 0x0F && (obj[k + 2 + r] == 0x6F || obj[k + 2 + r] == 0x7F)) as u32;
            sh += (obj[k] == 0x66 && obj[k + 1] == 0x0F && obj[k + 2] == 0x73 && (obj[k + 3] & 0xF8) == 0xD8 && obj[k + 4] == 8) as u32;
            un += (obj[k] == 0x66 && obj[k + 1 + r] == 0x0F && obj[k + 2 + r] == 0x6C) as u32;
        }
        assert_eq(m, moves);
        assert_eq(sh, shifts);
        assert_eq(un, unpacks);
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(typedef __int128 i128;
i128 ext5(long long a, i128 x) { return x * 3 + a; }
i128 pass5(i128 x);
long long sum5(i128 x);
i128 mk(long long a, long long b);
int main(void) {
  i128 x = (i128)0x0123456789ABCDEFll << 64 | (i128)(unsigned long long)0xFEDCBA9876543210ull;
  i128 y = x * 3 + 3;
  if (pass5(x) != y) return 1;
  if (sum5(x) != (long long)((unsigned long long)y + (unsigned long long)(y >> 64))) return 2;
  if (mk(5, -7) != ((i128)-7 << 64 | (i128)(unsigned long long)-2ll)) return 3;
  return 0;
}
)";
    let all = format("{}{}{}{}", head, pass, sum, mk);
    assert_eq(run_native(&all, drv), 0);
}

// 1 when byte `b` is a REX prefix (0x40 to 0x4F), else 0: the opcode follows it.
const fn ast_pick_rex(b: u8) usize {
    return ((b & 0xF0) == 0x40) as usize;
}

// The file offset and size of each code section of ELF object `o` (`.text` and each function's
// `.text.<name>`) into `out`.
fn elf_texts(o: &Vector<u8>, out: &mut Vector<(usize, usize)>) {
    if o.len() < 64 {
        return;
    }
    let shoff = le_at(o, 0x28, 8) as usize;
    let shsize = le_at(o, 0x3A, 2) as usize;
    let strs = le_at(o, shoff + le_at(o, 0x3E, 2) as usize * shsize + 0x18, 8) as usize;
    for k in 0..le_at(o, 0x3C, 2) as usize {
        let sh = shoff + k * shsize;
        let name = strs + le_at(o, sh, 4) as usize;
        if o[name] == b'.' && o[name + 1] == b't' && o[name + 2] == b'e' && o[name + 3] == b'x' && o[name + 4] == b't' && (o[name + 5] == 0 || o[name + 5] == b'.') {
            out.push((le_at(o, sh + 0x18, 8) as usize, le_at(o, sh + 0x20, 8) as usize));
        }
    }
}

// The bytes of the file at `path`, none when it cannot be read.
fn file_bytes(path: str) Vector<u8> {
    let mut out = Vector::<u8>::new();
    let f = stdio::fopen(path, "rb");
    if f == null {
        return out;
    }
    let mut buf: [u8; 4096] = [0; 4096];
    // Each read takes up to 4096 bytes: at most the file's size over 4096 reads, for an object of at most
    // 4 GiB.
    for _ in 0..1u32 << 20 {
        let n = unsafe stdio::fread((&mut buf[0]) as *mut u8, 1, 4096, f);
        for i in 0..n {
            out.push(unsafe buf[i]);
        }
        if n < 4096 {
            break;
        }
    }
    unsafe stdio::fclose(f);
    return out;
}

// std's `i128` and `u128` cross the C ABI as the C compiler's `__int128` passes them, from native code of
// both profiles: after five integers (an even register pair on AAPCS64), on the stack after a 4-byte
// argument (16-byte aligned), as a variadic argument after 4 bytes and alone, and returned; C calls the
// program's `@export` functions back with them.
@test
fn std_128_bit_integers_cross_the_c_abi() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = abi128_project();
    for prof in ["debug", "release"] {
        let r = cli::superc_in(p.dir(), format("build --profile={} main.spc -o bin", prof).as_str());
        if !r.ok() {
            r.show();
        }
        assert(r.ok(), prof);
        assert_eq(p.run_bin(), 0);
    }
}

// `std_128_bit_integers_cross_the_c_abi` through the emitted C (`--emit-c`), which the C compiler builds:
// `Int<128>` and `UInt<128>` are C's `__int128` in every C signature, function types included
// (`Mangler::param_ctype`, `ret_ctype`), converted from and to the limbs at each call, entry and return
// (`SC_C128_*` of `super_rt.h`).
@test
fn std_128_bit_integers_cross_the_c_abi_through_c() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = abi128_project();
    let r = cli::superc_in(p.dir(), "build --emit-c main.spc --out-dir=build");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "the C emits");
    let log = format("{}/.cc", p.dir());
    let rc = cli::cc_tree_link(
        format("{}/build/debug/raw", p.dir()).as_str(),
        format("{}/bin", p.dir()).as_str(),
        "",
        &log,
    );
    if rc != 0 {
        eprintln("{}", cli::read_text(&log).as_str());
    }
    assert_eq(rc, 0);
    assert_eq(p.run_bin(), 0);
}

// The project of the 128-bit C ABI tests: a C library `h` that takes and gives `__int128` (also as
// variadic arguments), calls back two `@export` functions by name and functions through a pointer, gives a
// pointer to one of its own, and takes and gives a struct of two words, and a program that calls it.
fn abi128_project() cli::Proj {
    let p = cli::proj_new();
    p.mkfile(
        "h.c",
        M"(#include <stdarg.h>
typedef __int128 i128;
typedef unsigned __int128 u128;
typedef long long i64;
i128 s5(i64, i64, i64, i64, i64, i128);
u128 s9(i64, i64, i64, i64, i64, i64, i64, i64, int, u128);
i128 c5(i64 a, i64 b, i64 c, i64 d, i64 e, i128 x) { return x * 3 + a + 10 * b + 100 * c + 1000 * d + 10000 * e; }
u128 c9(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f, i64 g, i64 h, int s, u128 x) { return x - (u128)(s + a + h); }
i128 cv(int n, ...) { va_list ap; va_start(ap, n); int k = va_arg(ap, int); i128 x = va_arg(ap, i128); va_end(ap); return x + k + n; }
i128 cw(int n, ...) { va_list ap; va_start(ap, n); i128 x = va_arg(ap, i128); va_end(ap); return x + n; }
int back(i128 x) { return (s5(1, 2, 3, 4, 5, x) == x * 2 + 15) | (s9(1, 2, 3, 4, 5, 6, 7, 8, 9, (u128)x) == (u128)x - 18) << 1; }
typedef u128 (*f9)(i64, i64, i64, i64, i64, i64, i64, i64, int, u128);
u128 via9(f9 f, u128 x) { return f(1, 2, 3, 4, 5, 6, 7, 8, 9, x); }
f9 get_c9(void) { return c9; }
typedef struct { unsigned long long lo, hi; } w2;
i64 wa(i64 a, w2 w) { return a + (i64)w.lo * 3 + (i64)w.hi * 5; }
i64 wb(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f, i64 g, w2 w) { return a + b + c + d + e + f + g + (i64)w.lo * 3 + (i64)w.hi * 5; }
w2 wmk(i64 a) { w2 r = { (unsigned long long)a, (unsigned long long)a * 2 }; return r; }
)",
    );
    assert(p.c_lib("h", "h.c"), "the C library builds");
    p.mkfile(
        "main.spc",
        format(
            M"(@link("-L{} -lh")
extern "C" {{
    fn c5(a: i64, b: i64, c: i64, d: i64, e: i64, x: i128) i128;
    fn c9(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64, s: i32, x: u128) u128;
    fn cv(n: i32, ...) i128;
    fn cw(n: i32, ...) i128;
    fn back(x: i128) i32;
    fn via9(f: fn(i64, i64, i64, i64, i64, i64, i64, i64, i32, u128) u128, x: u128) u128;
    fn get_c9() fn(i64, i64, i64, i64, i64, i64, i64, i64, i32, u128) u128;
    fn wa(a: i64, w: W) i64;
    fn wb(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, w: W) i64;
    fn wmk(a: i64) W;
}}

// A struct of one `i128` passes as C's struct of its two words, not as its `__int128`.
struct W {{
    x: i128,
}}

@export("s5")
fn s5(a: i64, b: i64, c: i64, d: i64, e: i64, x: i128) i128 {{
    return x * 2 + (a + b + c + d + e);
}}

@export("s9")
fn s9(a: i64, _b: i64, _c: i64, _d: i64, _e: i64, _f: i64, _g: i64, h: i64, s: i32, x: u128) u128 {{
    return x - (s as u64 + a as u64 + h as u64);
}}

fn n9(a: i64, _b: i64, _c: i64, _d: i64, _e: i64, _f: i64, _g: i64, h: i64, s: i32, x: u128) u128 {{
    return x - (s as u64 + a as u64 + h as u64);
}}

fn main() i32 {{
    let x: i128 = 0x123456789ABCDEFi128 << 64 | 0xFEDCBA9876543210i128;
    let u = x as u128;
    let seven: i32 = 7;
    if unsafe c5(1, 2, 3, 4, 5, x) != x * 3 + 54321 || unsafe c9(1, 2, 3, 4, 5, 6, 7, 8, 9, u) != u - 18 {{
        return 1;
    }}
    if unsafe cv(1, seven, x) != x + 8 || unsafe cw(1, x) != x + 1 {{
        return 2;
    }}
    // Function values: C calls an `@export` function (4) and a function of the program (8) back through a
    // pointer, and the program calls a C function through one (16).
    let f = unsafe get_c9();
    let mut bad = (unsafe via9(s9, u) != u - 18) as i32 * 4 + (unsafe via9(n9, u) != u - 18) as i32 * 8 + (f(1, 2, 3, 4, 5, 6, 7, 8, 9, u) != u - 18) as i32 * 16;
    // A struct of one `i128` after an odd count of words (AAPCS64's next register, not an even pair), on the
    // stack after a word (8 bytes on, not 16), and returned (Microsoft x64's memory, not xmm0): 32, 64, 128.
    let w = W {{ x: 7i128 << 64 | 11 }};
    bad += (unsafe wa(1, w) != 1 + 33 + 35) as i32 * 32 + (unsafe wb(1, 2, 3, 4, 5, 6, 7, w) != 28 + 33 + 35) as i32 * 64;
    bad += (unsafe wmk(9).x != (18i128 << 64 | 9)) as i32 * 128;
    if bad != 0 {{
        return bad;
    }}
    return 3 - unsafe back(x);
}}
)",
            p.dir(),
        ).as_str(),
    );
    return p;
}

// A header type whose layout bindgen cannot derive (a `long double` member) cannot be checked against its
// `@layout`: the build fails and names it.
@test
fn a_layout_bindgen_cannot_derive_is_an_error() {
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("h.h", "typedef struct { double a; long double b; } pair;\ndouble sum(pair p);\n");
    p.mkfile(
        "main.spc",
        "extern \"C\" \"h.h\" {\n    @layout(16, 8)\n    type pair;\n    fn sum(p: pair) f64;\n}\n\nfn main() i32 {\n    return unsafe sum(unsafe zeroed::<pair>()) as i32;\n}\n",
    );
    let r = cli::superc_in(p.dir(), "build main.spc -o bin");
    assert(
        !r.ok() && r.out_has(
            "'pair' must have 16 bytes aligned to 8 in C ('@layout'), but its layout does not follow from \"h.h\"",
        ),
        "the layout is unchecked",
    );
}

// A native object holds the C header constants it reads, so an edit of the header rebuilds it; a rebuild
// that changes only `main` replays the std modules.
@test
fn header_edits_reach_native_objects() {
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
    p.mkfile("val.h", "#define KVAL 40\n");
    p.mkfile(
        "main.spc",
        "extern \"C\" \"val.h\" {\n    const KVAL: i32;\n}\n\nfn main() i32 {\n    return KVAL + 1;\n}\n",
    );
    assert_eq(cli::superc_in(p.dir(), "run").exit, 41);
    p.mkfile("val.h", "#define KVAL 41\n");
    assert_eq(cli::superc_in(p.dir(), "run").exit, 42);
    p.mkfile(
        "main.spc",
        "extern \"C\" \"val.h\" {\n    const KVAL: i32;\n}\n\nfn main() i32 {\n    return KVAL + 2;\n}\n",
    );
    assert_eq(cli::superc_in(p.dir(), "run").exit, 43);
}

// A header's `static` function has no object that defines it: a call of it is an error that names it.
@test
fn a_call_of_a_header_static_function_is_an_error() {
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("val.h", "static inline int one(void) { return 1; }\n");
    p.mkfile(
        "main.spc",
        "extern \"C\" \"val.h\" {\n    fn one() i32;\n}\n\nfn main() i32 {\n    return unsafe one();\n}\n",
    );
    let r = cli::superc_in(p.dir(), "build main.spc -o bin");
    assert(
        !r.ok() && r.out_has(
            "calls a function no object defines (a C header's `static` function, or an intrinsic the native backend lacks): `one`",
        ),
        "the call is refused",
    );
}

// The native objects under `dir` (`rel` its path below the tree's root), each as its relative path and
// its bytes, in listing order sorted by path.
fn objects(dir: str, rel: str, names: &mut Vector<String>, bodies: &mut Vector<String>) {
    let mut d = fs::read_dir(dir).unwrap();
    while let Some(Ok(e)) = d.next() {
        let path = format("{}/{}", dir, e.name);
        let r = format("{}/{}", rel, e.name);
        if e.kind == Option::<fs::FileKind>::Some(fs::FileKind::Dir) {
            objects(&path, &r, names, bodies);
        } else if e.name.ends_with(".o") {
            names.push(r);
            bodies.push(cli::read_text(&path));
        }
    }
}

// The objects of the build tree of project `p`, sorted by path.
fn tree_objects(p: &cli::Proj) Vector<String> {
    let mut names = Vector::<String>::new();
    let mut bodies = Vector::<String>::new();
    objects(format("{}/build/debug/raw", p.dir()).as_str(), "", &mut names, &mut bodies);
    let mut key = Vector::<u64>::new();
    for k in 0..names.len() {
        key.push(hash(names.at(k)) << 16 | k as u64);
    }
    key.sort();
    let mut out = Vector::<String>::new();
    for k in 0..key.len() {
        let i = (key[k] & 0xFFFF) as usize;
        out.push(format("{}\n{}", names.at(i).as_str(), bodies.at(i).as_str()));
    }
    return out;
}

// Two builds of a program give identical native objects: a clean build twice, and a build that replays
// the emission cache of the modules an undone edit left as they were.
@test
fn native_objects_are_identical_across_builds() {
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
    p.mkfile("main.spc", MIXED_MAIN);
    p.mkfile("lib.spc", MIXED_LIB);
    assert(cli::superc_in(p.dir(), "build").ok(), "the first build");
    let first = tree_objects(&p);
    assert(first.len() >= 3, "the build writes native objects");
    let _ = fs::remove_all(format("{}/build", p.dir()).as_str());
    assert(cli::superc_in(p.dir(), "build").ok(), "the clean build");
    let clean = tree_objects(&p);
    assert(clean.len() == first.len(), "a clean build writes the same objects");
    for k in 0..first.len() {
        assert(clean.at(k).as_str() == first.at(k).as_str(), "a clean build writes the same bytes");
    }
    p.mkfile("lib.spc", format("{}pub fn extra() i32 {{ return 5; }}\n", MIXED_LIB).as_str());
    assert(cli::superc_in(p.dir(), "build").ok(), "the edited build");
    p.mkfile("lib.spc", MIXED_LIB);
    assert(cli::superc_in(p.dir(), "build").ok(), "the build of the undone edit");
    let again = tree_objects(&p);
    assert(again.len() == first.len(), "the cached build writes the same objects");
    for k in 0..first.len() {
        assert(again.at(k).as_str() == first.at(k).as_str(), "the cached build writes the same bytes");
    }
}

// Inline assembly compiles natively: register, immediate, memory and matching operands, a `+` operand,
// named registers (x86-64), a loop on a local label, `%=`, and a clobbered callee-saved register while
// a loop keeps a value in one.
const INLINE_ASM: str<'static> = M"(@arch(aarch64)
fn work(x: i64, y: i64) i64 {
    let mut a: i64 = 0;
    let mut b: i64 = x;
    let mut m: i64 = 0;
    let mut s: i64 = 0;
    let mut n: i64 = 3;
    let mut acc: i64 = 0;
    let mut w: i32 = 0;
    let mut c: i64 = 0;
    unsafe {
        asm("add %0, %1, %2" : "=r"(a) : "r"(x), "r"(y));
        asm("add %0, %1, %2" : "=r"(c) : "r"(x * 3), "r"(y + 1));
        asm("add %0, %0, #%1" : "+r"(b) : "i"(5));
        asm("ldr %0, %1" : "=r"(m) : "m"(y));
        asm("str %1, %0" : "=m"(s) : "r"(a));
        asm("1:\n add %1, %1, #2\n subs %0, %0, #1\n b.ne 1b" : "+r"(n), "+r"(acc) :  : "cc");
        asm("add %w0, %w0, #1 // %=" : "=r"(w) : "0"(41));
        asm("mov x19, #0\n mov x20, #0" :  :  : "x19", "x20", "d8");
    }
    return a + b + m + s + acc + w as i64 + c;
}

@arch(x86_64)
fn work(x: i64, y: i64) i64 {
    let mut a: i64 = 0;
    let mut b: i64 = x;
    let mut m: i64 = 0;
    let mut s: i64 = 0;
    let mut n: i64 = 3;
    let mut acc: i64 = 0;
    let mut w: i32 = 0;
    let mut hi: i64 = 0;
    let mut c: i64 = 0;
    unsafe {
        asm("leaq (%1,%2), %0" : "=r"(a) : "r"(x), "r"(y));
        asm("leaq (%1,%2), %0" : "=r"(c) : "r"(x * 3), "r"(y + 1));
        asm("addq %1, %0" : "+r"(b) : "i"(5));
        asm("movq %1, %0" : "=r"(m) : "m"(y));
        asm("movq %1, %0" : "=m"(s) : "r"(a));
        asm("1:\n addq $2, %1\n decq %0\n jne 1b" : "+r"(n), "+r"(acc) :  : "cc");
        asm("addl $1, %k0 # %=" : "=r"(w) : "0"(41));
        asm("movq %%rax, %%rdx" : "=d"(hi) : "a"(x));
        asm("xorl %%ebx, %%ebx\n xorl %%r12d, %%r12d" :  :  : "rbx", "r12");
    }
    return a + b + m + s + acc + w as i64 + hi - x + c;
}

@arch(wasm32)
fn work(x: i64, y: i64) i64 {
    return 6 * x + 3 * y + 64;
}

fn main() i32 {
    let mut t: i64 = 0;
    let mut i: i64 = 0;
    // The loop keeps `t` and `i` in callee-saved registers across the clobbers.
    while i < 4 {
        t += work(i, 10);
        i += 1;
    }
    // 6x + 3y + 64 per call: 6 * 6 + 4 * 94.
    return (t - 412) as i32;
}
)";

// Calls whose arguments the backends move without a copy, run against the C driver: an aggregate result
// into the caller's memory, from a body that returns nothing (`fwd_sret`, a sibling call), an aggregate
// argument by its address, swapped with a scalar one (`fwd_ref`), constant stack arguments and swapped
// register ones (`swap_many`), stack arguments from the registers the register arguments then take
// (`regs_many`), and a sum of stack parameters (`sum10`, which x86-64 adds from memory).
@test
fn calls_pass_results_and_arguments_in_place() {
    let lir = M"(lir ptr 8
sym @mk fn global ext
sym @take fn global ext
sym @many fn global ext
sym @fwd_sret fn global
sym @fwd_ref fn global
sym @swap_many fn global
sym @regs_many fn global
sym @sum10 fn global
fn @fwd_sret
  layout l0 size 40 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64]
  sig (ptr, i64) -> void
  ref p0 40 noalias
b0(v0: ptr, v1: i64):
  call @mk(v1, v0) : (i64) -> l0
  ret
fn @fwd_ref
  layout l0 size 40 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64]
  sig (i64, ptr) -> i64
  ref p1 40 readonly
b0(v0: i64, v1: ptr):
  v2 = call.i64 @take(v1, v0) : (l0, i64) -> i64
  ret v2
fn @swap_many
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 2
  v5 = call.i64 @many(v1, v0, v2, v2, v2, v2, v2, v2, v3, v4) : (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
  ret v5
fn @regs_many
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = call.i64 @many(v0, v1, v0, v1, v0, v1, v0, v1, v0, v1) : (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
  v3 = add.i64 v2, v0
  ret v3
fn @sum10
  sig (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = add.i64 v0, v1
  v11 = add.i64 v10, v2
  v12 = add.i64 v11, v3
  v13 = add.i64 v12, v4
  v14 = add.i64 v13, v5
  v15 = add.i64 v14, v6
  v16 = sub.i64 v15, v7
  v17 = sub.i64 v16, v8
  v18 = add.i64 v9, v17
  ret v18
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, TAIL, &mut obj), "the System V object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, TAIL, &mut obj), "the Microsoft x64 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
struct B { int64_t a, b, c, d, e; };
struct B mk(int64_t a) { struct B r = {a, a + 1, a + 2, a + 3, a + 4}; return r; }
int64_t take(struct B b, int64_t k) { return b.a * k + b.e; }
int64_t many(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f, int64_t g, int64_t h, int64_t i, int64_t j) {
  return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h + 9 * i + 10 * j;
}
void fwd_sret(struct B *, int64_t);
int64_t fwd_ref(int64_t, const struct B *);
int64_t swap_many(int64_t, int64_t);
int64_t regs_many(int64_t, int64_t);
int64_t sum10(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
int main(void) {
  struct B b = {0, 0, 0, 0, 0};
  fwd_sret(&b, 7);
  if (b.a != 7 || b.c != 9 || b.e != 11) return 1;
  if (fwd_ref(3, &b) != 32 || b.a != 7) return 2;
  if (swap_many(3, 5) != 40) return 3;
  if (regs_many(3, 5) != 228) return 4;
  if (sum10(1, 2, 4, 8, 16, 32, 64, 128, 256, 512) != 127 - 128 - 256 + 512) return 5;
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, TAIL), 0);
    assert_eq(run_native(lir, drv), 0);
}

// An aggregate parameter whose one use is an argument the call takes in registers of the same parts goes
// on in the registers it arrived in: `down` and `step` pass it on to each other in sibling calls (through
// a pointer too), their argument registers swapped, ten million deep in a constant stack (C enters through
// `run`: Microsoft x64 passes C's 16-byte aggregate by reference, Super-C's own convention in registers;
// a call through a pointer takes C's convention there, its aggregate a copy in the caller's frame, so the
// Windows driver goes a thousand deep); `shifty` holds
// its registers over a shift and a division (rcx and rdx on System V), `fswap` its float registers. An
// 8-byte aggregate passed on by its address (`by_addr`) keeps its memory, which the frame holds: no
// sibling call (`peek` writes its own stack before it reads it).
@test
fn aggregate_parameters_pass_on_in_their_registers() {
    let lir = M"(lir ptr 8
sym @fin fn global
sym @step fn global
sym @down fn global
sym @run fn global
sym @eat fn global ext
sym @shifty fn global
sym @fsum fn global ext
sym @fswap fn global
sym @peek fn global ext
sym @by_addr fn global
fn @by_addr
  layout l0 size 8 align 3 [0 i64]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = call.i64 @peek(v0) : (ptr) -> i64
  ret v1
fn @fin
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64, l0) -> i64
b0(v0: i64, v1: ptr):
  v2 = load.i64 v1 align 3
  v3 = load.i64 v1+8 align 3
  v4 = sub.i64 v2, v3
  v5 = add.i64 v4, v0
  ret v5
fn @step
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64, l0) -> i64
b0(v0: i64, v1: ptr):
  v2 = call.i64 @down(v1, v0) : (l0, i64) -> i64
  ret v2
fn @down
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (l0, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v1, v2
  v4 = symaddr @fin
  v5 = symaddr @step
  v6 = select.ptr v3, v4, v5
  v7 = iconst.i64 1
  v8 = sub.i64 v1, v7
  v9 = call.ind.i64 v6(v8, v0) : (i64, l0) -> i64
  ret v9
fn @run
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (l0, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = call.i64 @down(v0, v1) : (l0, i64) -> i64
  ret v2
fn @shifty
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64, i64, l0) -> i64
b0(v0: i64, v1: i64, v2: ptr):
  v3 = shl.i64 v0, v1
  v4 = sdiv.i64 v0, v1
  v5 = add.i64 v3, v4
  v6 = call.i64 @eat(v2, v5) : (l0, i64) -> i64
  ret v6
fn @fswap
  layout l0 size 16 align 3 [0 f64, 8 f64]
  sig (f64, l0) -> f64
b0(v0: f64, v1: ptr):
  v2 = call.f64 @fsum(v1, v0) : (l0, f64) -> f64
  ret v2
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, TAIL, &mut obj), "the System V object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, TAIL, &mut obj), "the Microsoft x64 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
struct P { int64_t a, b; };
struct F { double x, y; };
int64_t run(struct P, int64_t);
int64_t shifty(int64_t, int64_t, struct P);
double fswap(double, struct F);
struct Q { int64_t a; };
int64_t by_addr(struct Q);
int64_t peek(const struct Q *q) {
  volatile int64_t pad[64];
  for (int i = 0; i < 64; i++) pad[i] = -1;
  return q->a + 1 + pad[0] + 1;
}
int64_t eat(struct P p, int64_t v) { return p.a * 3 + p.b * 5 + v; }
double fsum(struct F f, double x) { return f.x * 2 + f.y * 3 + x; }
#ifdef _WIN32
#define DEPTH 1000
#else
#define DEPTH 10000000
#endif
int main(void) {
  struct P p = {7, 100};
  if (run(p, DEPTH) != -94 || run(p, 0) != -94) return 1;
  if (shifty(13, 3, p) != 629) return 2;
  struct F f = {1.5, 2.25};
  if (fswap(0.5, f) != 10.25) return 3;
  struct Q q = {41};
  if (by_addr(q) != 42) return 4;
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, TAIL), 0);
}

@test
fn inline_assembly_compiles_natively() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", INLINE_ASM);
    // The x86-64 forms compile for both of its targets; the link needs their C toolchains.
    for os in ["linux", "windows"] {
        let r = cli::superc_env_in(
            p.dir(),
            "SC_NATIVE_STATS",
            "1",
            format("build --target={} --arch=x86_64 main.spc -o bin", os).as_str(),
        );
        assert(r.out_has("main native"), "main compiles natively for x86-64");
    }
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    assert(cli::superc_in(p.dir(), "build main.spc -o bin").ok(), "the program builds");
    assert_eq(p.run_bin(), 0);
}

// A loop's step takes its parameter's register as a temporary (`def_shared`, `step_into`) where the plan
// gives that register to another value later in the block (here a block counter's sum, `-fblock-counts`):
// the step moves to its home before, and the loop's compare and edge read it there.
const STEP_UNDER_PLAN: str<'static> = M"(const NAMES: [str; 4] = ["rax", "rcx", "rdx", "rbx"];

fn rename(text: str, from: []u8, to: []u8, out: &mut String) {
    let mut i: usize = 0;
    while i < text.len() {
        if text.byte_at(i) != b'%' {
            out.push_byte(text.byte_at(i));
            i += 1;
            continue;
        }
        let mut j = i + 1;
        while j < text.len() && text.byte_at(j) >= b'a' && text.byte_at(j) <= b'z' {
            j += 1;
        }
        let nm = text.slice(i + 1, j);
        let mut r: u8 = 99;
        for q in 0..from.len() {
            if nm == unsafe NAMES[from[q] as usize] {
                r = to[q];
            }
        }
        out.push_byte(b'%');
        out.push_str(if r == 99 { nm } else { unsafe NAMES[r as usize] });
        i = j;
    }
}

fn main() i32 {
    let mut s = String::new();
    let f: [u8; 2] = [0, 1];
    let t: [u8; 2] = [2, 3];
    rename("mov %rax, %rcx; add %rdx, %rax", f[0..2], t[0..2], &mut s);
    return (s.as_str() != "mov %rdx, %rbx; add %rdx, %rdx") as i32;
}
)";

@test
fn a_loop_step_in_its_parameters_register_moves_before_the_plan_takes_it() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", STEP_UNDER_PLAN);
    // The code generators run before the link, which needs the target's C toolchain.
    for t in ["--target=linux --arch=x86_64", "--target=windows --arch=x86_64", "--target=linux --arch=aarch64"] {
        let r = cli::superc_env_in(
            p.dir(),
            "SC_NATIVE_STATS",
            "1",
            format("build --profile=release -fblock-counts {} main.spc -o bin", t).as_str(),
        );
        if !r.out_has("main native") {
            r.show();
        }
        assert(r.out_has("main native"), t);
    }
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    assert(cli::superc_in(p.dir(), "build --profile=release -fblock-counts main.spc -o bin").ok(), "the program builds");
    assert_eq(p.run_bin(), 0);
}

// Without AVX, SSE4.1's `blendvps` of a float `fmin` or `fmax` takes its mask in xmm0 (`float_lanes`), which
// the plan may give a value across the operation (Windows' caller-saved xmm0 to xmm5, `float_reg`): the
// operation then blends with SSE2's logic instead. A reduction of a generated vector program that reached
// that case.
const BLEND_UNDER_PLAN: str<'static> = M"(import string;
import stdlib;

const fn pick<T: Copy>(c: bool, a: T, b: T) T {
    if c {
        return a;
    }
    return b;
}

const fn hmix(h: u64, x: u64) u64 {
    return (h ^ x).wrapping_mul(0x100000001B3);
}

const fn hv_u32<const N: usize>(v: Simd<u32, N>) u64 {
    let mut h: u64 = N as u64;
    for x in v.to_array() {
        h = hmix(h, x as u64);
    }
    return h;
}

const fn hv_u64<const N: usize>(v: Simd<u64, N>) u64 {
    let mut h: u64 = N as u64;
    for x in v.to_array() {
        h = hmix(h, x as u64);
    }
    return h;
}

const fn hc_f32<const N: usize>(v: Simd<f32, N>) u64 {
    return hv_u32(v.is_nan().choose(Simd::<u32, N>::splat(0x7fc00000), v.to_bits()));
}

static mut SINK: usize = 0;

@noinline
fn opr<T>(x: T) T {
    unsafe SINK += 1;
    return x;
}

const fn vk25(a: [u32; 4], b: [u32; 4], c: [u32; 4], s0: u64) u64 {
    let x = Simd::<f32, 4>::from_bits(Simd::<u32, 4>::from_array(a));
    let y = Simd::<f32, 4>::from_bits(Simd::<u32, 4>::from_array(b));
    let z = Simd::<f32, 4>::from_bits(Simd::<u32, 4>::from_array(c));
    let m = s0;
    let _ = m;
    let s = s0 as u64;
    let _ = x;
    let _ = y;
    let _ = z;
    let _ = s;
    return hc_f32(x.clamp(y, z));
}

fn main(args: Vector<str>) i32 {
    let _ = args;
    eprintln("V 25 {}", vk25(opr::<[u32; 4]>([0x7fa00000, 0xbfc00000, 0x427cf8c5, 0x40200000]), opr::<[u32; 4]>([0x380423ef, 0x318d7377, 0xbf800000, 0x00000000]), opr::<[u32; 4]>([0xbf800000, 0x4f000000, 0x3f000000, 0x32e4bb91]), opr::<u64>(17345766232715869312)));
    return 0;
}
)";

@test
fn an_sse41_float_minimum_keeps_a_planned_value_in_xmm0() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", BLEND_UNDER_PLAN);
    let r = cli::superc_env_in(
        p.dir(),
        "SC_NATIVE_STATS",
        "1",
        "build --target=windows --arch=x86_64 --target-feature=x86-64-v2 main.spc -o bin",
    );
    if !r.out_has("main native") {
        r.show();
    }
    assert(r.out_has("main native"), "main compiles natively at x86-64-v2");
}

// Whether the LIR optimizer runs is part of what a project's emission and a module's object are a
// function of: a build that turns it on compiles again rather than taking the last build's tree and
// objects, and one that turns it off again gives the first build's bytes.
@test
fn a_build_that_switches_the_optimizer_compiles_again() {
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"main.spc\"\n");
    p.mkfile(
        "main.spc",
        "fn main(args: Vector<str>) i32 {\n    let mut s: usize = 0;\n    for i in 0..args.len() {\n        s += i * 3;\n    }\n    return s as i32;\n}\n",
    );
    let mut bins = Vector::<String>::new();
    for opt in ["0", "1", "0"] {
        let r = cli::superc_env_in(p.dir(), "SC_LIR_OPT", opt, "build");
        if !r.ok() {
            r.show();
        }
        assert(r.ok(), "the program builds");
        assert_eq(p.run_bin(), 0);
        bins.push(
            loader::read_file(format("{}/bin{}", p.dir(), unsafe str::from_cstr(cli::binext())).as_str()).unwrap(),
        );
    }
    assert(bins[0].as_str() != bins[1].as_str(), "the optimized build compiles again");
    assert(bins[0].as_str() == bins[2].as_str(), "the unoptimized build gives its bytes again");
}

// A load or store whose address is a `ptradd` with an index and no other use reads the index in its
// own address (`Live::fold`): every access width, scaled by its size or by 1, and a vector.
@test
fn indexed_accesses_fold_their_address() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @ld8 fn global
sym @ld16 fn global
sym @ld32 fn global
sym @ld64 fn global
sym @ldf fn global
sym @ldb fn global
sym @st32 fn global
sym @cpv fn global
fn @ld8
  sig (ptr, i64) -> i8
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 1
  v3 = load.i8 v2 align 0
  ret v3
fn @ld16
  sig (ptr, i64) -> i16
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 2
  v3 = load.i16 v2 align 1
  ret v3
fn @ld32
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 4
  v3 = load.i32 v2 align 2
  ret v3
fn @ld64
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 8
  v3 = iconst.i64 1
  v4 = add.i64 v1, v3
  v5 = load.i64 v2 align 3
  v6 = add.i64 v5, v4
  ret v6
fn @ldf
  sig (ptr, i64) -> f64
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 8
  v3 = load.f64 v2 align 3
  ret v3
fn @ldb
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 1
  v3 = load.i64 v2 align 0
  ret v3
fn @st32
  sig (ptr, i64, i32) -> void
b0(v0: ptr, v1: i64, v2: i32):
  v3 = ptradd v0, v1 * 4
  store v2, v3 align 2
  ret
fn @cpv
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = ptradd v1, v2 * 16
  v4 = load.v4i32 v3 align 2
  v5 = ptradd v0, v2 * 16
  store v4, v5 align 2
  ret
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
int8_t ld8(const void *, int64_t);
int16_t ld16(const void *, int64_t);
int32_t ld32(const void *, int64_t);
int64_t ld64(const void *, int64_t);
double ldf(const void *, int64_t);
int64_t ldb(const void *, int64_t);
void st32(void *, int64_t, int32_t);
void cpv(void *, const void *, int64_t);
int main(void) {
  int8_t b[4] = {1, 2, 3, 4};
  int16_t h[4] = {10, 20, 30, 40};
  int32_t w[4] = {100, -200, 300, 400};
  int64_t q[4] = {1000, -2000, 3000, 4000};
  double d[4] = {0.5, 1.5, 2.5, 3.5};
  unsigned char raw[16] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};
  int32_t v[8] = {1, 2, 3, 4, 5, 6, 7, 8}, o[8] = {0};
  if (ld8(b, 1) != 2) return 1;
  if (ld16(h, 2) != 30) return 2;
  if (ld32(w, 1) != -200) return 3;
  if (ld64(q, 3) != 4004) return 4;
  if (ldf(d, 2) != 2.5) return 5;
  int64_t x;
  memcpy(&x, raw + 3, 8);
  if (ldb(raw, 3) != x) return 6;
  st32(w, 3, -7);
  if (w[3] != -7 || w[2] != 300) return 7;
  cpv(o, v, 1);
  if (o[4] != 5 || o[7] != 8 || o[0] != 0) return 8;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Forty loops in one function, each counter stepping in its parameter's register and each loop holding a
// float constant in a register: every loop's registers free at its end, so the last loop has as many as
// the first.
@test
fn many_loops_free_their_registers() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let mut lir = String::from_str(
        "lir ptr 8\nsym @many fn global\nfn @many\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 0\n  v2 = iconst.i64 1\n  v3 = fconst.f64 0x0\n  v4 = fconst.f64 0x3ff8000000000000\n  jmp b1(v1, v1, v3)\n",
    );
    // Loop j: header b(3j+1), body b(3j+2), exit b(3j+3); values from 9j + 5.
    let n: u32 = 40;
    for j in 0..n {
        let h = 3 * j + 1;
        let v = 9 * j + 5;
        lir.format_into("b{}(v{}: i64, v{}: i64, v{}: f64):\n", h, v, v + 1, v + 2);
        lir.format_into("  v{} = icmp.ult v{}, v0\n  br v{}, b{}, b{}\n", v + 3, v, v + 3, h + 1, h + 2);
        lir.format_into("b{}:\n  v{} = iconst.i64 {}\n  v{} = add.i64 v{}, v{}\n", h + 1, v + 4, j, v + 5, v + 1, v);
        lir.format_into("  v{} = add.i64 v{}, v{}\n  v{} = fadd.f64 v{}, v4\n", v + 6, v + 5, v + 4, v + 7, v + 2);
        lir.format_into("  v{} = add.i64 v{}, v2\n  jmp b{}(v{}, v{}, v{})\n", v + 8, v, h, v + 8, v + 6, v + 7);
        if j + 1 < n {
            lir.format_into("b{}:\n  jmp b{}(v1, v{}, v{})\n", h + 2, h + 3, v + 1, v + 2);
        } else {
            lir.format_into(
                "b{}:\n  v{} = fptosi.i64 v{}\n  v{} = add.i64 v{}, v{}\n  ret v{}\n",
                h + 2,
                v + 9,
                v + 2,
                v + 10,
                v + 1,
                v + 9,
                v + 10,
            );
        }
    }
    // Per loop with n = 4: 0 + 1 + 2 + 3 + 4j, and 4 * 1.5 = 6.
    let drv = "#include <stdint.h>\nint64_t many(int64_t);\nint main(void) { return many(4) == 3360 + 240 ? 0 : 1; }\n";
    assert_eq(run_native(&lir, drv), 0);
    assert_eq(run_wasm(&lir, drv), 0);
}

// A vector conversion case of `vector_conversions_and_lane_shifts_run`: LIR types `from` and `to`,
// operation `op`, C lane types `cf` and `ct`, `n` lanes, a lane's input of `i` and its result of `x` (a
// shift's of `x` by `s`).
struct Conv {
    pub from: str<'static>,
    pub to: str<'static>,
    pub op: str<'static>,
    pub cf: str<'static>,
    pub ct: str<'static>,
    pub n: u32,
    pub init: str<'static>,
    pub res: str<'static>,
}

extend Conv as Copy {}

// Vector conversions of each kind the loop vectorizer mixes widths with (`Package.vops`), and shifts of
// each lane by its own amount: in vector registers where the target has the form (x86-64: SSE2 for
// integer widening and narrowing, i32 to f32 and back, f32 to f64 and back, AVX2 for those of 32-byte
// vectors and for the shifts), lane by lane in memory elsewhere. A float to an integer saturates (NaN
// gives 0), as the scalar conversion does.
@test
fn vector_conversions_and_lane_shifts_run() {
    let cases: []Conv = [
        Conv {
            from: "v4i32",
            to: "v4f32",
            op: "sitofp",
            cf: "int32_t",
            ct: "float",
            n: 4,
            init: "(int32_t)(i * 0x9E3779B9u)",
            res: "(float)x",
        },
        Conv {
            from: "v4f32",
            to: "v4i32",
            op: "fptosi",
            cf: "float",
            ct: "int32_t",
            n: 4,
            init: "fl[i % 8]",
            res: "sat32(x)",
        },
        Conv {
            from: "v4i16",
            to: "v4i32",
            op: "sext",
            cf: "int16_t",
            ct: "int32_t",
            n: 4,
            init: "(int16_t)(i * 40503u)",
            res: "(int32_t)x",
        },
        Conv {
            from: "v4i16",
            to: "v4i32",
            op: "zext",
            cf: "int16_t",
            ct: "int32_t",
            n: 4,
            init: "(int16_t)(i * 40503u)",
            res: "(int32_t)(uint16_t)x",
        },
        Conv {
            from: "v2i64",
            to: "v2i32",
            op: "trunc",
            cf: "int64_t",
            ct: "int32_t",
            n: 2,
            init: "(int64_t)(i * 0x9E3779B97F4A7C15u)",
            res: "(int32_t)(uint32_t)x",
        },
        Conv {
            from: "v4i32",
            to: "v4i16",
            op: "trunc",
            cf: "int32_t",
            ct: "int16_t",
            n: 4,
            init: "(int32_t)(i * 0x9E3779B9u)",
            res: "(int16_t)(uint16_t)x",
        },
        Conv {
            from: "v8i16",
            to: "v8i8",
            op: "trunc",
            cf: "int16_t",
            ct: "int8_t",
            n: 8,
            init: "(int16_t)(i * 40503u)",
            res: "(int8_t)(uint8_t)x",
        },
        Conv {
            from: "v8i8",
            to: "v8i16",
            op: "sext",
            cf: "int8_t",
            ct: "int16_t",
            n: 8,
            init: "(int8_t)(i * 157u)",
            res: "(int16_t)x",
        },
        Conv {
            from: "v2i32",
            to: "v2i64",
            op: "zext",
            cf: "int32_t",
            ct: "int64_t",
            n: 2,
            init: "(int32_t)(i * 0x9E3779B9u)",
            res: "(int64_t)(uint32_t)x",
        },
        Conv {
            from: "v2f32",
            to: "v2f64",
            op: "fpext",
            cf: "float",
            ct: "double",
            n: 2,
            init: "fin[i % 8]",
            res: "(double)x",
        },
        Conv {
            from: "v2f64",
            to: "v2f32",
            op: "fptrunc",
            cf: "double",
            ct: "float",
            n: 2,
            init: "(double)fin[i % 8] * 1.000001",
            res: "(float)x",
        },
        Conv {
            from: "v2i64",
            to: "v2f64",
            op: "sitofp",
            cf: "int64_t",
            ct: "double",
            n: 2,
            init: "(int64_t)(i * 0x9E3779B97F4A7C15u)",
            res: "(double)x",
        },
        Conv {
            from: "v4i32",
            to: "v4f32",
            op: "uitofp",
            cf: "int32_t",
            ct: "float",
            n: 4,
            init: "(int32_t)(i * 0x9E3779B9u)",
            res: "(float)(uint32_t)x",
        },
        Conv {
            from: "v4f32",
            to: "v4i32",
            op: "fptoui",
            cf: "float",
            ct: "int32_t",
            n: 4,
            init: "fl[i % 8]",
            res: "(int32_t)satu32(x)",
        },
        Conv {
            from: "v8i32",
            to: "v8f32",
            op: "sitofp",
            cf: "int32_t",
            ct: "float",
            n: 8,
            init: "(int32_t)(i * 0x9E3779B9u)",
            res: "(float)x",
        },
        Conv {
            from: "v8f32",
            to: "v8i32",
            op: "fptosi",
            cf: "float",
            ct: "int32_t",
            n: 8,
            init: "fl[i % 8]",
            res: "sat32(x)",
        },
        Conv {
            from: "v8i16",
            to: "v8i32",
            op: "sext",
            cf: "int16_t",
            ct: "int32_t",
            n: 8,
            init: "(int16_t)(i * 40503u)",
            res: "(int32_t)x",
        },
        Conv {
            from: "v8i16",
            to: "v8i32",
            op: "zext",
            cf: "int16_t",
            ct: "int32_t",
            n: 8,
            init: "(int16_t)(i * 40503u)",
            res: "(int32_t)(uint16_t)x",
        },
        Conv {
            from: "v4i64",
            to: "v4i32",
            op: "trunc",
            cf: "int64_t",
            ct: "int32_t",
            n: 4,
            init: "(int64_t)(i * 0x9E3779B97F4A7C15u)",
            res: "(int32_t)(uint32_t)x",
        },
        Conv {
            from: "v8i32",
            to: "v8i16",
            op: "trunc",
            cf: "int32_t",
            ct: "int16_t",
            n: 8,
            init: "(int32_t)(i * 0x9E3779B9u)",
            res: "(int16_t)(uint16_t)x",
        },
        Conv {
            from: "v16i16",
            to: "v16i8",
            op: "trunc",
            cf: "int16_t",
            ct: "int8_t",
            n: 16,
            init: "(int16_t)(i * 40503u)",
            res: "(int8_t)(uint8_t)x",
        },
        Conv {
            from: "v16i8",
            to: "v16i16",
            op: "sext",
            cf: "int8_t",
            ct: "int16_t",
            n: 16,
            init: "(int8_t)(i * 157u)",
            res: "(int16_t)x",
        },
        Conv {
            from: "v4i32",
            to: "v4i64",
            op: "zext",
            cf: "int32_t",
            ct: "int64_t",
            n: 4,
            init: "(int32_t)(i * 0x9E3779B9u)",
            res: "(int64_t)(uint32_t)x",
        },
        Conv {
            from: "v4f32",
            to: "v4f64",
            op: "fpext",
            cf: "float",
            ct: "double",
            n: 4,
            init: "fin[i % 8]",
            res: "(double)x",
        },
        Conv {
            from: "v4f64",
            to: "v4f32",
            op: "fptrunc",
            cf: "double",
            ct: "float",
            n: 4,
            init: "(double)fin[i % 8] * 1.000001",
            res: "(float)x",
        },
    ];
    let shifts: []Conv = [
        Conv {
            from: "v4i32",
            to: "v4i32",
            op: "shl",
            cf: "int32_t",
            ct: "int32_t",
            n: 4,
            init: "",
            res: "(int32_t)((uint32_t)x << s)",
        },
        Conv {
            from: "v4i32",
            to: "v4i32",
            op: "lshr",
            cf: "int32_t",
            ct: "int32_t",
            n: 4,
            init: "",
            res: "(int32_t)((uint32_t)x >> s)",
        },
        Conv { from: "v4i32", to: "v4i32", op: "ashr", cf: "int32_t", ct: "int32_t", n: 4, init: "", res: "x >> s" },
        Conv {
            from: "v2i64",
            to: "v2i64",
            op: "shl",
            cf: "int64_t",
            ct: "int64_t",
            n: 2,
            init: "",
            res: "(int64_t)((uint64_t)x << s)",
        },
        Conv {
            from: "v2i64",
            to: "v2i64",
            op: "lshr",
            cf: "int64_t",
            ct: "int64_t",
            n: 2,
            init: "",
            res: "(int64_t)((uint64_t)x >> s)",
        },
        Conv { from: "v2i64", to: "v2i64", op: "ashr", cf: "int64_t", ct: "int64_t", n: 2, init: "", res: "x >> s" },
        Conv {
            from: "v8i32",
            to: "v8i32",
            op: "shl",
            cf: "int32_t",
            ct: "int32_t",
            n: 8,
            init: "",
            res: "(int32_t)((uint32_t)x << s)",
        },
        Conv { from: "v8i32", to: "v8i32", op: "ashr", cf: "int32_t", ct: "int32_t", n: 8, init: "", res: "x >> s" },
        Conv {
            from: "v4i64",
            to: "v4i64",
            op: "lshr",
            cf: "int64_t",
            ct: "int64_t",
            n: 4,
            init: "",
            res: "(int64_t)((uint64_t)x >> s)",
        },
    ];
    let mut lir = String::from_str("lir ptr 8\n");
    let mut drv = String::from_str(
        "#include <stdint.h>\n#include <string.h>\n#include <math.h>\nstatic const float fl[8] = {0.0f, -0.5f, 1.5f, 3e9f, -3e9f, NAN, 2147483520.0f, -2147483648.0f};\nstatic const float fin[8] = {0.0f, -0.5f, 1.5f, 3e9f, -3e9f, 1e-40f, 3.4e38f, -7.25f};\nstatic int32_t sat32(float f) { return f != f ? 0 : f >= 2147483648.0f ? INT32_MAX : f < -2147483648.0f ? INT32_MIN : (int32_t)f; }\nstatic uint32_t satu32(float f) { return f != f || f <= -1.0f ? 0 : f >= 4294967296.0f ? UINT32_MAX : (uint32_t)f; }\n",
    );
    let mut body = String::from_str("int main(void) {\n  int r = 0;\n");
    for k in 0..cases.len() {
        let c = cases[k];
        lir.format_into(
            "sym @c{} fn global\nfn @c{}\n  sig (ptr, ptr) -> void\nb0(v0: ptr, v1: ptr):\n  v2 = load.{} v1 align 0\n  v3 = {}.{} v2\n  store v3, v0 align 0\n  ret\n",
            k,
            k,
            c.from,
            c.op,
            c.to,
        );
        drv.format_into("void c{}(void *, const void *);\n", k);
        body.format_into(
            "  {{\n    {} a[64]; {} o[64];\n    for (int i = 0; i < 64; i++) a[i] = {};\n    for (int b = 0; b < 64; b += {}) c{}(o + b, a + b);\n    for (int i = 0; i < 64; i++) {{ {} x = a[i]; {} e = {}; if (memcmp(&e, &o[i], sizeof e) != 0) r = {}; }}\n  }}\n",
            c.cf,
            c.ct,
            c.init,
            c.n,
            k,
            c.cf,
            c.ct,
            c.res,
            k + 1,
        );
    }
    for k in 0..shifts.len() {
        let c = shifts[k];
        let bits = if c.cf == "int32_t" {
            32
        } else {
            64
        };
        lir.format_into(
            "sym @s{} fn global\nfn @s{}\n  sig (ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr):\n  v3 = load.{} v1 align 0\n  v4 = load.{} v2 align 0\n  v5 = {}.{} v3, v4\n  store v5, v0 align 0\n  ret\n",
            k,
            k,
            c.from,
            c.from,
            c.op,
            c.from,
        );
        drv.format_into("void s{}(void *, const void *, const void *);\n", k);
        body.format_into(
            "  {{\n    {} a[64], m[64], o[64];\n    for (int i = 0; i < 64; i++) {{ a[i] = ({})(i * 0x9E3779B97F4A7C15u); m[i] = (i * 7 + 3) % {}; }}\n    for (int b = 0; b < 64; b += {}) s{}(o + b, a + b, m + b);\n    for (int i = 0; i < 64; i++) {{ {} x = a[i]; int s = (int)m[i]; if (({}) != o[i]) r = {}; }}\n  }}\n",
            c.cf,
            c.cf,
            bits,
            c.n,
            k,
            c.cf,
            c.res,
            k + 41,
        );
    }
    body.push_str("  return r;\n}\n");
    drv.push_str(&body);
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the SSE2 object");
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, WIDE, &mut obj), "the AVX2 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(&lir, &drv), 0);
    assert_eq(run_wide(&lir, &drv), 0);
    assert_eq(run_wasm(&lir, &drv), 0);
}

// The little-endian `n`-byte word at byte `at` of `b`.
const fn word_at(b: &Vector<u8>, at: u32, n: u32) u32 {
    let mut w: u32 = 0;
    for k in 0..n {
        w |= b[(at + k) as usize] as u32 << 8 * k;
    }
    return w;
}

// The file offset of the raw data of the COFF section named `name` of object `b`, its size in the high
// half; 0 when there is none.
const fn coff_section(b: &Vector<u8>, name: str) u64 {
    let ns = word_at(b, 2, 2);
    let at = 20 + word_at(b, 16, 2);
    for s in 0..ns {
        let h = at + 40 * s;
        let mut ok = true;
        for k in 0..8u32 {
            let c = if k as usize < name.len() {
                name.byte_at(k as usize)
            } else {
                0u8
            };
            ok = ok && b[(h + k) as usize] == c;
        }
        if ok {
            return word_at(b, h + 16, 4) as u64 << 32 | word_at(b, h + 20, 4) as u64;
        }
    }
    return 0;
}

// A narrow call result comes extended (C's `zeroext`, `signext`): an unsigned one is used as it is on wasm32
// (`@useu`: call, i32.const 300, i32.add, no mask between), a signed one goes back to its bits zero-extended
// (`@uses` masks it). Both give the C results for C callees.
@test
fn narrow_call_results_keep_their_extension() {
    let lir = M"(lir ptr 8
sym @gu fn global
sym @gs fn global
sym @useu fn global
sym @uses fn global
fn @useu
  sig (i32) -> i32
b0(v0: i32):
  v1 = call.i8 @gu(v0) : (i32) -> i8
  v2 = zext.i32 v1
  v3 = iconst.i32 300
  v4 = add.i32 v2, v3
  ret v4
fn @uses
  sig (i32) -> i32
b0(v0: i32):
  v1 = call.i8 @gs(v0) : (i32) -> i8.s
  v2 = zext.i32 v1
  v3 = iconst.i32 300
  v4 = add.i32 v2, v3
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // i32.const 300, i32.add right after the call's index (a 5-byte LEB, its relocation).
    let use_u: [u8; 6] = [0x80, 0x00, 0x41, 0xAC, 0x02, 0x6A];
    let mask: [u8; 8] = [0x80, 0x00, 0x41, 0xFF, 0x01, 0x71, 0x41, 0xAC];
    assert(holds(&obj, use_u[0..6]) && holds(&obj, mask[0..8]), "useu, uses");
    let drv = M"(#include <stdint.h>
uint8_t gu(int32_t x) { return (uint8_t)(x * 37); }
int8_t gs(int32_t x) { return (int8_t)(x * 37); }
int32_t useu(int32_t);
int32_t uses(int32_t);
int main(void) {
  for (int32_t x = 0; x < 20; x++) {
    if (useu(x) != (uint8_t)(x * 37) + 300) return 1;
    if (uses(x) != (uint8_t)(int8_t)(x * 37) + 300) return 2;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A wasm32 local that no access left reads loses its writes (`stack_values`): `@cls`'s byte differences,
// each tested once in a branch, share a local whose write before the first branch stayed a `local.tee`; it
// goes (i32.const 65, i32.sub, i32.const 255, i32.and, i32.const 25, i32.le_u) and so does the local. Each
// gives the C result.
@test
fn locals_nothing_reads_lose_their_writes() {
    let lir = M"(lir ptr 8
sym @cls fn global
fn @cls
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 65
  v2 = sub.i8 v0, v1
  v3 = iconst.i8 25
  v4 = icmp.ule v2, v3
  br v4, b3, b1
b1:
  v5 = iconst.i8 97
  v6 = sub.i8 v0, v5
  v7 = icmp.ule v6, v3
  br v7, b3, b2
b2:
  v8 = iconst.i8 0
  ret v8
b3:
  v9 = iconst.i8 1
  ret v9
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let test: [u8; 11] = [0x41, 0xC1, 0x00, 0x6B, 0x41, 0xFF, 0x01, 0x71, 0x41, 0x19, 0x4D];
    assert(holds(&obj, test[0..11]), "cls");
    let drv = M"(#include <stdint.h>
uint8_t cls(uint8_t);
int main(void) {
  for (int c = 0; c < 256; c++)
    if (cls((uint8_t)c) != ((c >= 65 && c <= 90) || (c >= 97 && c <= 122))) return 1;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A store's value that only it reads is computed after the store's address on wasm32 (`lv::FOLD_SINK`):
// `@make`'s sums (local.get 0, local.get 1, i32.const 1, i32.add, i32.store), `@add`'s sum of two loads.
// `@keep`'s load comes before a store to its address, so it stays there (the old value). A select computes its
// sides and its comparison's operands where it reads them: `@pick` is local.get 1, local.get 2, i32.const 7,
// i32.add, local.get 0, i32.const 1, i32.and, select. `@clamp`'s inner select moves into the outer one's false
// side (local.get 1, local.get 2, local.get 0, ... select, ... select, no local); `@live`'s inner false side
// lives to the outer select (`uses_at`), past a value of its own local. `@deep`'s three sums of
// loads would fold past FOLD_DEPTH, so none moves. All give the C results.
@test
fn store_values_follow_their_addresses() {
    let lir = M"(lir ptr 8
sym @make fn global
sym @add fn global
sym @keep fn global
sym @pick fn global
sym @deep fn global
sym @clamp fn global
sym @live fn global
fn @make
  sig (ptr, i32) -> void
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = add.i32 v1, v2
  v5 = add.i32 v1, v3
  store v1, v0 align 2
  store v4, v0+4 align 2
  store v5, v0+8 align 2
  ret
fn @add
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i32 v1 align 2
  v4 = load.i32 v2 align 2
  v5 = add.i32 v3, v4
  store v5, v0 align 2
  ret
fn @keep
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v0 align 2
  v3 = iconst.i32 5
  store v3, v0 align 2
  store v2, v1 align 2
  ret
fn @pick
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = iconst.i32 1
  v4 = and.i32 v0, v3
  v5 = iconst.i32 0
  v6 = icmp.ne v4, v5
  v7 = iconst.i32 7
  v8 = add.i32 v2, v7
  v9 = select.i32 v6, v1, v8
  ret v9
fn @deep
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = load.i32 v0+4 align 2
  v3 = add.i32 v1, v2
  v4 = load.i32 v0+8 align 2
  v5 = load.i32 v0+12 align 2
  v6 = add.i32 v4, v5
  v7 = load.i32 v0+16 align 2
  v8 = load.i32 v0+20 align 2
  v9 = add.i32 v7, v8
  v10 = iconst.i32 100
  v11 = icmp.ult v9, v10
  v12 = select.i32 v11, v3, v6
  ret v12
fn @clamp
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = icmp.slt v0, v1
  v4 = icmp.sgt v0, v2
  v5 = select.i32 v4, v2, v0
  v6 = select.i32 v3, v1, v5
  ret v6
fn @live
  sig (ptr, i32, i32) -> i32
b0(v0: ptr, v1: i32, v2: i32):
  v3 = iconst.i32 1
  v4 = add.i32 v1, v3
  store v4, v0 align 2
  v5 = mul.i32 v2, v2
  v6 = icmp.sgt v2, v1
  v7 = select.i32 v6, v2, v4
  v8 = icmp.slt v5, v1
  v9 = select.i32 v8, v5, v7
  ret v9
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let make: [u8; 9] = [0x20, 0x00, 0x20, 0x01, 0x41, 0x01, 0x6A, 0x36, 0x02];
    assert(holds(&obj, make[0..9]), "make");
    // local.get 0, local.get 1, i32.load, local.get 2, i32.load, i32.add, i32.store.
    let add: [u8; 14] = [0x20, 0x00, 0x20, 0x01, 0x28, 0x02, 0x00, 0x20, 0x02, 0x28, 0x02, 0x00, 0x6A, 0x36];
    assert(holds(&obj, add[0..14]), "add");
    let pick: [u8; 14] = [0x20, 0x01, 0x20, 0x02, 0x41, 0x07, 0x6A, 0x20, 0x00, 0x41, 0x01, 0x71, 0x1B, 0x0B];
    assert(holds(&obj, pick[0..14]), "pick");
    let clamp: [u8; 7] = [0x00, 0x20, 0x01, 0x20, 0x02, 0x20, 0x00];
    assert(holds(&obj, clamp[0..7]), "clamp");
    let drv = M"(#include <stdint.h>
void make(uint32_t *, uint32_t);
void add(uint32_t *, const uint32_t *, const uint32_t *);
void keep(uint32_t *, uint32_t *);
uint32_t pick(uint32_t, uint32_t, uint32_t);
uint32_t deep(const uint32_t *);
int32_t clamp(int32_t, int32_t, int32_t);
int32_t live(int32_t *, int32_t, int32_t);
int main(void) {
  for (int32_t x = -3; x < 4; x++)
    for (int32_t y = -3; y < 4; y++) {
      int32_t m;
      if (live(&m, x, y) != (y * y < x ? y * y : y > x ? y : x + 1) || m != x + 1) return 7;
    }
  for (int32_t x = -3; x < 4; x++)
    if (clamp(x, -1, 2) != (x < -1 ? -1 : x > 2 ? 2 : x)) return 6;
  for (uint32_t x = 0; x < 4; x++)
    if (pick(x, 3, 10) != ((x & 1) ? 3 : 17)) return 4;
  static const uint32_t d[2][6] = {{1, 2, 3, 4, 50, 49}, {1, 2, 3, 4, 50, 50}};
  if (deep(d[0]) != 3 || deep(d[1]) != 7) return 5;
  uint32_t q[3], x = 40, y = 2, s, a = 9, b = 0;
  make(q, 7);
  if (q[0] != 7 || q[1] != 8 || q[2] != 9) return 1;
  add(&s, &x, &y);
  if (s != 42) return 2;
  keep(&a, &b);
  if (a != 5 || b != 9) return 3;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32 extends a 64-bit operand at its one use in its block (`lv::FOLD_WIDEN`), no local: `@space`'s
// byte count of a shift is local.get 0, i64.extend_i32_u, i64.shr_u; its truncation, which only an `and`
// with a byte reads, is i32.wrap_i64 with no mask (`lv::FOLD_FREE_ZEXT`). `@wide` sign-extends. Both give
// the C results.
@test
fn extensions_to_64_bits_happen_at_their_use() {
    let lir = M"(lir ptr 8
sym @space fn global
sym @wide fn global
fn @space
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i64 63
  v2 = iconst.i64 4294977024
  v3 = iconst.i8 32
  v4 = icmp.ule v0, v3
  v5 = zext.i64 v0
  v6 = and.i64 v5, v1
  v7 = lshr.i64 v2, v6
  v8 = trunc.i8 v7
  v9 = and.i8 v4, v8
  ret v9
fn @wide
  sig (i32, i64) -> i64
b0(v0: i32, v1: i64):
  v2 = iconst.i64 3
  v3 = mul.i64 v1, v2
  v4 = sext.i64 v0
  v5 = add.i64 v3, v4
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // local.get 0, i64.extend_i32_u, i64.shr_u, i32.wrap_i64, i32.and, end.
    let sp: [u8; 7] = [0x20, 0x00, 0xAD, 0x88, 0xA7, 0x71, 0x0B];
    assert(holds(&obj, sp[0..7]), "space");
    // local.get 0, i64.extend_i32_s, i64.add.
    let wd: [u8; 4] = [0x20, 0x00, 0xAC, 0x7C];
    assert(holds(&obj, wd[0..4]), "wide");
    let drv = M"(#include <stdint.h>
uint8_t space(uint8_t);
int64_t wide(int32_t, int64_t);
int main(void) {
  for (int c = 0; c < 256; c++)
    if (space((uint8_t)c) != (c == 32 || c == 9 || c == 10 || c == 13)) return 1;
  static const int32_t xs[4] = {-5, 0, 7, -2147483647 - 1};
  for (int k = 0; k < 4; k++)
    if (wide(xs[k], 1000000000000ll) != 3000000000000ll + xs[k]) return 2;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// An `or` reduction whose uses test it against 0 alone is wasm32's `v128.any_true` (`truth_only`): `@has`
// branches on it through a folded comparison. `@bits` returns the reduction, which keeps every bit. Both
// give the C results.
@test
fn or_reductions_tested_against_zero_ask_whether_a_lane_is_set() {
    let lir = M"(lir ptr 8
sym @has fn global
sym @bits fn global
fn @has
  sig (ptr, i8) -> i32
b0(v0: ptr, v1: i8):
  v2 = splat.v16i8 v1
  v3 = iconst.i8 0
  v4 = load.v16i8 v0 align 0
  v5 = vcmp.eq.v16i8 v4, v2
  v6 = vop.reduce_or.i8 (v5)
  v7 = icmp.eq v6, v3
  br v7, b1, b2
b1:
  v8 = iconst.i32 7
  ret v8
b2:
  v9 = iconst.i32 9
  ret v9
fn @bits
  sig (ptr) -> i8
b0(v0: ptr):
  v1 = load.v16i8 v0 align 0
  v2 = vop.reduce_or.i8 (v1)
  ret v2
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // `@has`: i8x16.eq, v128.any_true.
    let any: [u8; 4] = [0xFD, 0x23, 0xFD, 0x53];
    assert(holds(&obj, any[0..4]), "has");
    let drv = M"(#include <stdint.h>
int32_t has(const uint8_t *, uint8_t);
uint8_t bits(const uint8_t *);
int main(void) {
  uint8_t s[16];
  for (int k = 0; k < 16; k++) s[k] = (uint8_t)(k * 3);
  for (int c = 0; c < 60; c++) {
    int in = 0;
    for (int k = 0; k < 16; k++) in |= s[k] == c;
    if (has(s, (uint8_t)c) != (in ? 9 : 7)) return 1;
  }
  uint8_t o = 0;
  for (int k = 0; k < 16; k++) o |= s[k];
  if (bits(s) != o) return 2;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A loop's back edge with arguments is a `br_if` after its moves on wasm32 when the exit reads none of the
// locals they write (`early_moves`): `@bits` counts set bits, its exit reading the new sum. `@old` exits
// with the parameters' old values (it may not move them first) and `@swap` swaps its two parameters, its
// exit reading the first, which one move writes. `@early` leaves before its loop with 0 for the exit's
// parameter: a `br_if` after that move, though the loop's sum takes the same local (the loop's values are not
// live where it starts). `@pref`'s back edge and exit both qualify (its test reads the old count, so the
// sum keeps a local of its own): the exit, whose argument is in its parameter's local already, branches
// (`br_if 1`), the back edge's move after it. All give the C results.
@test
fn loops_branch_back_after_their_moves_when_the_exit_allows() {
    let lir = M"(lir ptr 8
sym @bits fn global
sym @old fn global
sym @swap fn global
sym @early fn global
sym @pref fn global
fn @bits
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  jmp b1(v0, v1)
b1(v3: i32, v4: i32):
  v5 = and.i32 v3, v2
  v6 = add.i32 v4, v5
  v7 = lshr.i32 v3, v2
  v8 = icmp.ne v7, v1
  br v8, b1(v7, v6), b2
b2:
  ret v6
fn @old
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  jmp b1(v0, v1)
b1(v3: i32, v4: i32):
  v5 = and.i32 v3, v2
  v6 = add.i32 v4, v5
  v7 = lshr.i32 v3, v2
  v8 = icmp.ne v7, v1
  br v8, b1(v7, v6), b2
b2:
  v9 = iconst.i32 1000
  v10 = mul.i32 v4, v9
  v11 = add.i32 v10, v3
  ret v11
fn @swap
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = iconst.i32 1
  jmp b1(v0, v1, v2)
b1(v4: i32, v5: i32, v6: i32):
  v7 = sub.i32 v6, v3
  v8 = icmp.ne v7, v3
  br v8, b1(v5, v4, v7), b2
b2:
  ret v4
fn @early
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 2
  v3 = iconst.i32 1
  v4 = icmp.ult v0, v2
  br v4, b3(v1), b1(v0, v1)
b1(v5: i32, v6: i32):
  v7 = add.i32 v6, v5
  v8 = sub.i32 v5, v3
  v9 = icmp.ugt v8, v3
  br v9, b1(v8, v7), b2
b2:
  jmp b3(v7)
b3(v10: i32):
  v11 = add.i32 v10, v0
  ret v11
fn @pref
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = icmp.eq v1, v2
  br v4, b2(v1), b1(v2)
b1(v5: i32):
  v6 = add.i32 v5, v3
  v7 = icmp.ult v5, v0
  br v7, b1(v6), b2(v6)
b2(v8: i32):
  v9 = add.i32 v8, v1
  ret v9
)";
    let drv = M"(#include <stdint.h>
uint32_t bits(uint32_t);
uint32_t old(uint32_t);
uint32_t swap(uint32_t, uint32_t, uint32_t);
uint32_t early(uint32_t);
uint32_t pref(uint32_t, uint32_t);
int main(void) {
  for (uint32_t n = 0; n < 6; n++)
    for (uint32_t m = 0; m < 3; m++)
      if (pref(n, m) != (m == 0 ? 0 : n + 1 + m)) return 5;
  for (uint32_t n = 0; n < 9; n++)
    if (early(n) != (n < 2 ? 0 : n * (n + 1) / 2 - 1) + n) return 4;
  static const uint32_t v[6] = {1, 2, 3, 0x80000000u, 0xFFFFFFFFu, 0x12345678u};
  for (int i = 0; i < 6; i++) {
    uint32_t x = v[i], s = 0;
    for (;;) {
      uint32_t n = s + (x & 1);
      if ((x >> 1) == 0) {
        if (old(v[i]) != s * 1000 + x) return 2;
        s = n;
        break;
      }
      s = n;
      x >>= 1;
    }
    if (bits(v[i]) != s) return 1;
  }
  for (uint32_t n = 2; n < 8; n++)
    if (swap(7, 9, n) != ((n - 2) % 2 ? 9 : 7)) return 3;
  return 0;
}
)";
    // `@bits`'s back edge is `br_if 0`, its exit after it: the sum (in local 0), which the loop (`loop
    // (result i32)`, the code's end) gives, no `return` and no `unreachable` after it.
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let head: [u8; 2] = [0x03, 0x7F];
    let tail: [u8; 6] = [0x0D, 0x00, 0x20, 0x00, 0x0B, 0x0B];
    assert(holds(&obj, head[0..2]) && holds(&obj, tail[0..6]), "bits");
    // `@early`: i32.lt_u, i32.const 0, local.set 1, br_if 0.
    let early: [u8; 7] = [0x49, 0x41, 0x00, 0x21, 0x01, 0x0D, 0x00];
    assert(holds(&obj, early[0..7]), "early");
    // `@pref`: i32.ge_u, br_if 1, local.get 3, local.set 2, br 0.
    let pref: [u8; 9] = [0x4F, 0x0D, 0x01, 0x20, 0x03, 0x21, 0x02, 0x0C, 0x00];
    assert(holds(&obj, pref[0..9]), "pref");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// Byte swaps of 16, 32 and 64 bits (wasm32 has no instruction: rotates and masks, `byte_swap`) give C's
// `__builtin_bswap16`, `32` and `64`.
@test
fn byte_swaps_of_each_width_run() {
    let lir = M"(lir ptr 8
sym @sw16 fn global
sym @sw32 fn global
sym @sw64 fn global
fn @sw16
  sig (i16) -> i16
b0(v0: i16):
  v1 = bswap.i16 v0
  ret v1
fn @sw32
  sig (i32) -> i32
b0(v0: i32):
  v1 = bswap.i32 v0
  ret v1
fn @sw64
  sig (i64) -> i64
b0(v0: i64):
  v1 = bswap.i64 v0
  ret v1
)";
    let drv = M"(#include <stdint.h>
uint16_t sw16(uint16_t);
uint32_t sw32(uint32_t);
uint64_t sw64(uint64_t);
int main(void) {
  uint64_t x = 0x0123456789ABCDEFull;
  for (int k = 0; k < 64; k++) {
    x = x * 6364136223846793005ull + 1442695040888963407ull;
    if (sw16((uint16_t)x) != __builtin_bswap16((uint16_t)x)) return 1;
    if (sw32((uint32_t)x) != __builtin_bswap32((uint32_t)x)) return 2;
    if (sw64(x) != __builtin_bswap64(x)) return 3;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A select of a value and that value plus 1 is the value plus the condition on wasm32 (`lv::FOLD_SINC`):
// `@up` is local.get 0, local.get 0, local.get 1, i32.lt_u, i32.add; `@down` takes the sum on its false side
// (the condition inverted) and `@up64` widens the condition; `@nz`'s test with 0 adds 1, not the tested
// value, and `@raw`'s condition, any nonzero byte, stays a select. All give the C results.
@test
fn selects_of_a_value_and_its_increment_add_the_condition() {
    let lir = M"(lir ptr 8
sym @up fn global
sym @down fn global
sym @up64 fn global
sym @nz fn global
sym @raw fn global
fn @up
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 1
  v3 = icmp.ult v0, v1
  v4 = add.i32 v0, v2
  v5 = select.i32 v3, v4, v0
  ret v5
fn @down
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 1
  v3 = icmp.slt v0, v1
  v4 = add.i32 v0, v2
  v5 = select.i32 v3, v0, v4
  ret v5
fn @up64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = icmp.ne v0, v1
  v4 = add.i64 v0, v2
  v5 = select.i64 v3, v4, v0
  ret v5
fn @nz
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 1
  v3 = iconst.i32 0
  v4 = icmp.ne v1, v3
  v5 = add.i32 v0, v2
  v6 = select.i32 v4, v5, v0
  ret v6
fn @raw
  sig (i32, i8) -> i32
b0(v0: i32, v1: i8):
  v2 = iconst.i32 1
  v3 = add.i32 v0, v2
  v4 = select.i32 v1, v3, v0
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let up: [u8; 9] = [0x20, 0x00, 0x20, 0x00, 0x20, 0x01, 0x49, 0x6A, 0x0B];
    assert(holds(&obj, up[0..9]), "up");
    let drv = M"(#include <stdint.h>
int32_t up(int32_t, int32_t);
int32_t down(int32_t, int32_t);
int64_t up64(int64_t, int64_t);
int32_t nz(int32_t, int32_t);
int32_t raw(int32_t, int8_t);
int main(void) {
  if (raw(5, 2) != 6 || raw(5, -128) != 6 || raw(5, 0) != 5) return 4;
  static const int32_t v[5] = {-2147483647 - 1, -1, 0, 5, 2147483647};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      int32_t x = v[i], y = v[k];
      if (up(x, y) != ((uint32_t)x < (uint32_t)y ? (int32_t)((uint32_t)x + 1) : x)) return 1;
      if (down(x, y) != (x < y ? x : (int32_t)((uint32_t)x + 1))) return 2;
      if (up64(x, y) != (x != y ? (int64_t)x + 1 : (int64_t)x)) return 3;
      if (nz(x, y) != (y != 0 ? (int32_t)((uint32_t)x + 1) : x)) return 4;
      if (raw(x, (int8_t)k) != (k != 0 ? (int32_t)((uint32_t)x + 1) : x)) return 5;
    }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// Checked sums and differences, unsigned and signed, of 32 and 64 bits, each value or its flag chosen (wasm32
// reads the operands from their locals and writes the value to its own, which may be the second operand's):
// on the edges of each range they give what C's overflow builtins do.
@test
fn checked_sums_and_differences_choose_by_their_flags() {
    let lir = M"(lir ptr 8
sym @au fn global
sym @as fn global
sym @su fn global
sym @ss fn global
fn @au
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 -1
  v3, v4 = addo.u.i32 v0, v1
  v5 = select.i32 v4, v2, v3
  ret v5
fn @as
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 77
  v3, v4 = addo.s.i64 v0, v1
  v5 = select.i64 v4, v2, v3
  ret v5
fn @su
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 5
  v3, v4 = subo.u.i64 v0, v1
  v5 = select.i64 v4, v2, v3
  ret v5
fn @ss
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 9
  v3, v4 = subo.s.i32 v0, v1
  v5 = select.i32 v4, v2, v3
  ret v5
)";
    let drv = M"(#include <stdint.h>
uint32_t au(uint32_t, uint32_t);
int64_t as(int64_t, int64_t);
uint64_t su(uint64_t, uint64_t);
int32_t ss(int32_t, int32_t);
int main(void) {
  static const uint64_t v[8] = {0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF};
  for (int i = 0; i < 8; i++)
    for (int k = 0; k < 8; k++) {
      uint32_t r32;
      uint64_t r64;
      int32_t s32;
      int64_t s64;
      uint32_t a = (uint32_t)v[i], b = (uint32_t)v[k];
      if (au(a, b) != (__builtin_add_overflow(a, b, &r32) ? 0xFFFFFFFF : r32)) return 1;
      if (as((int64_t)v[i], (int64_t)v[k]) != (__builtin_add_overflow((int64_t)v[i], (int64_t)v[k], &s64) ? 77 : s64)) return 2;
      if (su(v[i], v[k]) != (__builtin_sub_overflow(v[i], v[k], &r64) ? 5 : r64)) return 3;
      if (ss((int32_t)a, (int32_t)b) != (__builtin_sub_overflow((int32_t)a, (int32_t)b, &s32) ? 9 : s32)) return 4;
    }
  return 0;
}
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A wasm32 block parameter shares the local of an argument that its block never reads (here `x`, which the
// unlikely blocks laid out after it read), but only while no other parameter took it: `@two`'s parameters get `x` from different
// edges (the first parameter from `b1`, the second from `b3`) and stay apart, as in C.
@test
fn parameters_given_one_argument_on_two_edges_stay_apart() {
    let lir = M"(lir ptr 8
sym @two fn global
fn @two
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 1
  v3 = add.i32 v0, v2
  v4 = iconst.i32 2
  v5 = add.i32 v1, v4
  v6 = icmp.slt v0, v1
  br v6, b1, b2
b1:
  v7 = iconst.i32 5
  jmp b5(v3, v7)
b2: unlikely
  v8 = iconst.i32 100
  v9 = icmp.slt v1, v8
  br v9, b3, b4
b3: unlikely
  jmp b5(v5, v3)
b4: unlikely
  v10 = iconst.i32 7
  v11 = mul.i32 v3, v10
  ret v11
b5(v12: i32, v13: i32):
  v14 = iconst.i32 3
  v15 = mul.i32 v13, v14
  v16 = sub.i32 v12, v15
  ret v16
)";
    let drv = M"(#include <stdint.h>
int32_t two(int32_t, int32_t);
static int32_t want(int32_t a, int32_t b) {
  int32_t x = a + 1, y = b + 2;
  if (a < b) return x - 15;
  if (b < 100) return y - 3 * x;
  return x * 7;
}
int main(void) {
  static const int32_t v[6] = {-3, 0, 4, 9, 150, 1000};
  for (int i = 0; i < 6; i++)
    for (int k = 0; k < 6; k++)
      if (two(v[i], v[k]) != want(v[i], v[k])) return 1;
  return 0;
}
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// The high halves of 64-bit products, unsigned and signed (wasm32: four products of 32-bit halves, the
// unsigned one from its operands as they come), on values with every half all ones, zero or a sign, are
// C's `__int128` products shifted down.
@test
fn high_halves_of_64_bit_products_run() {
    let lir = M"(lir ptr 8
sym @hu fn global
sym @hs fn global
fn @hu
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = mulhu.i64 v0, v1
  ret v2
fn @hs
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = mulhs.i64 v0, v1
  ret v2
)";
    let drv = M"(#include <stdint.h>
uint64_t hu(uint64_t, uint64_t);
int64_t hs(int64_t, int64_t);
static const uint64_t X[8] = {0, 1, 0xFFFFFFFFu, 0x100000000ull, 0xFFFFFFFFFFFFFFFFull, 0x8000000000000000ull, 0x7FFFFFFFFFFFFFFFull, 0x9E3779B97F4A7C15ull};
int main(void) {
  for (int i = 0; i < 8; i++) {
    for (int k = 0; k < 8; k++) {
      unsigned __int128 u = (unsigned __int128)X[i] * X[k];
      __int128 s = (__int128)(int64_t)X[i] * (int64_t)X[k];
      if (hu(X[i], X[k]) != (uint64_t)(u >> 64)) return 1;
      if (hs((int64_t)X[i], (int64_t)X[k]) != (int64_t)(s >> 64)) return 2;
    }
  }
  return 0;
}
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_wasm(lir, drv), 0);
}

// A count of leading zeros that only `clz ^ (width - 1)` reads, the top bit's index (x86-64: `bsr` alone,
// `lv::FOLD_BLEN`), of 32 and 64 bits, gives `2 * width - 1` for 0.
@test
fn top_bit_indexes_run() {
    let lir = M"(lir ptr 8
sym @top32 fn global
sym @top64 fn global
fn @top32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 31
  v2 = clz.i32 v0
  v3 = xor.i32 v2, v1
  ret v3
fn @top64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 63
  v2 = clz.i64 v0
  v3 = xor.i64 v2, v1
  ret v3
)";
    let drv = M"(#include <stdint.h>
int32_t top32(int32_t);
int64_t top64(int64_t);
int main(void) {
  if (top32(0) != 63 || top64(0) != 127) return 1;
  for (int k = 0; k < 64; k++) {
    uint64_t x = (1ull << k) | (k > 3 ? 5ull : 0ull);
    if (top64((int64_t)x) != k) return 2;
    if (k < 32 && top32((int32_t)(uint32_t)x) != k) return 3;
  }
  return 0;
}
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
}

// C's `round` of float lanes (`round_even` with `.num`, which the loop vectorizer makes where the backend has
// the instruction: arm64's FRINTA) rounds halfway away from zero: on halves of both signs, the floats next
// to 0.5 and to 2^23 and 2^52, -0.0, infinities and a NaN, each lane is the C library's `roundf` or `round`.
@test
fn rounded_float_lanes_go_halfway_away_from_zero() {
    let lir = M"(lir ptr 8
sym @rnd fn global
fn @rnd
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 0
  v3 = vop.round_even.num.v4f32 (v2)
  store v3, v1 align 0
  v4 = load.v2f64 v0+16 align 0
  v5 = vop.round_even.num.v2f64 (v4)
  store v5, v1+16 align 0
  ret
)";
    let drv = M"(#include <math.h>
#include <stdint.h>
#include <string.h>
void rnd(const void *, void *);
static const uint32_t F[12] = {0x3F000000u, 0xBF000000u, 0x3FC00000u, 0xC0200000u, 0x3EFFFFFFu, 0xBEFFFFFFu, 0x4AFFFFFFu, 0x4B000000u, 0x80000000u, 0x7F800000u, 0x7FC00000u, 0x40600000u};
static const uint64_t D[8] = {0x3FE0000000000000u, 0xC004000000000000u, 0x3FDFFFFFFFFFFFFFu, 0x432FFFFFFFFFFFFFu, 0xC330000000000000u, 0x8000000000000000u, 0xFFF0000000000000u, 0xC00C000000000000u};
int main(void) {
  for (int r = 0; r < 12; r++) {
    uint8_t in[32], out[32];
    for (int k = 0; k < 4; k++) memcpy(in + 4 * k, &F[(r + k) % 12], 4);
    for (int k = 0; k < 2; k++) memcpy(in + 16 + 8 * k, &D[(r + 3 * k) % 8], 8);
    rnd(in, out);
    for (int k = 0; k < 4; k++) {
      float x, y;
      memcpy(&x, in + 4 * k, 4);
      memcpy(&y, out + 4 * k, 4);
      float w = roundf(x);
      if (memcmp(&y, &w, 4) != 0 && !(isnan(w) && isnan(y))) return 1;
    }
    for (int k = 0; k < 2; k++) {
      double x, y;
      memcpy(&x, in + 16 + 8 * k, 8);
      memcpy(&y, out + 16 + 8 * k, 8);
      double w = round(x);
      if (memcmp(&y, &w, 8) != 0) return 2;
    }
  }
  return 0;
}
)";
    // Only arm64 has the form (`Package.vround_away`).
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("aarch64", true) {
        return;
    }
    assert_eq(run_native(lir, drv), 0);
}

// Vector forms wasm32 computes in SIMD128 registers that the other run tests reach in memory alone: an
// extension of a vector of 8 bytes whose lanes a lane loop computed (wasm32: `i16x8.load8x8_s` from its
// home), a shuffle of two vectors' lanes, a float tree sum, and the NaN-propagating minimum and maximum
// (a NaN operand's bits, the first one's before the second's; -0 below +0) and C's `fmin` (the other
// operand of a NaN, the first of two with its quiet bit set).
@test
fn vector_forms_of_simd128_run() {
    let lir = M"(lir ptr 8
sym @forms fn global
fn @forms
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v8i8 v0 align 0
  v4 = vop.count_ones.v8i8 (v3)
  v5 = sext.v8i16 v4
  store v5, v2 align 0
  v6 = sext.v8i16 v3
  store v6, v2+16 align 0
  v7 = load.v4i32 v0 align 0
  v8 = load.v4i32 v1 align 0
  v9 = vop.shuffle.v4i32 (v7, v8) lanes [3, 6, 5, 0]
  store v9, v2+32 align 0
  v10 = load.v4f32 v0 align 0
  v11 = load.v4f32 v1 align 0
  v12 = vop.reduce_add_tree.f32 (v10)
  store v12, v2+48 align 0
  v13 = vop.minimum.v4f32 (v10, v11)
  store v13, v2+64 align 0
  v14 = vop.maximum.v4f32 (v10, v11)
  store v14, v2+80 align 0
  v15 = vop.min.num.v4f32 (v10, v11)
  store v15, v2+96 align 0
  ret
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
void forms(const void *, const void *, void *);
static const uint32_t F[8] = {0x00000000u, 0x80000000u, 0x3F800000u, 0xC0400000u, 0x7FC00001u, 0xFFA00000u, 0x41200000u, 0x3E800000u};
static int nan32(uint32_t x) { return (x & 0x7FFFFFFFu) > 0x7F800000u; }
static float f32v(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }
static uint32_t b32(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
/* The minimum (`lo`) or maximum: a NaN operand, `x` first; of equal values the one of the side's sign. */
static uint32_t ext(uint32_t x, uint32_t y, int lo) {
  if (nan32(x)) return x;
  if (nan32(y)) return y;
  float a = f32v(x), b = f32v(y);
  if (a == b) return lo ? (x | y) : (x & y);
  return (lo ? a < b : a > b) ? x : y;
}
/* A signaling NaN gives what the scalar instruction gives (arm64's FMINNM: the default NaN); wasm32 has none. */
#ifdef __wasm__
#define WASM 1
#else
#define WASM 0
#endif
static int snan(uint32_t x) { return nan32(x) && (x & 0x00400000u) == 0; }
static uint32_t num(uint32_t x, uint32_t y) {
  if (nan32(x) && nan32(y)) return x | 0x00400000u;
  return ext(nan32(x) ? y : x, nan32(y) ? x : y, 1);
}
int main(void) {
  for (int r = 0; r < 64; r++) {
    uint32_t a[4], b[4], o[28];
    for (int k = 0; k < 4; k++) { a[k] = F[(r + k) % 8]; b[k] = F[(r / 8 + 3 * k) % 8]; }
    if (r % 2 == 1) { a[0] = 0x9E3779B9u * (uint32_t)r; a[1] = 0x80FF7F01u; }
    forms(a, b, o);
    const int8_t *ab = (const int8_t *)a;
    const int16_t *h = (const int16_t *)o;
    for (int k = 0; k < 8; k++) {
      if (h[k] != (int16_t)(int8_t)__builtin_popcount((uint8_t)ab[k])) return 1;
      if (h[8 + k] != (int16_t)ab[k]) return 2;
    }
    if (o[8] != a[3] || o[9] != b[2] || o[10] != b[1] || o[11] != a[0]) return 3;
    float s = (f32v(a[0]) + f32v(a[2])) + (f32v(a[1]) + f32v(a[3]));
    if (o[12] != b32(s) && !(nan32(o[12]) && nan32(b32(s)))) return 4;
    for (int k = 0; k < 4; k++) {
      if (o[16 + k] != ext(a[k], b[k], 1)) return 5;
      if (o[20 + k] != ext(a[k], b[k], 0)) return 6;
      if (o[24 + k] != num(a[k], b[k]) && (WASM || !snan(a[k]) && !snan(b[k]))) return 7;
    }
  }
  return 0;
}
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Swaps of a vector's lanes (`lv::lane_perm`: the 8-byte halves, the lanes within each 8 bytes, both) are
// one shuffle in registers: x86-64's PSHUFD (immediates 0x4E, 0xB1, 0x1B), arm64's EXT and REV64. They run.
@test
fn lane_swaps_run_in_registers() {
    let src = M"(lir ptr 8
sym @sw fn global
fn @sw
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 0
  v3 = vop.swizzle.v4f32 (v2) lanes [2, 3, 0, 1]
  v4 = vop.swizzle.v4f32 (v2) lanes [1, 0, 3, 2]
  v5 = vop.swizzle.v4f32 (v2) lanes [3, 2, 1, 0]
  v6 = load.v2f64 v0 align 0
  v7 = vop.swizzle.v2f64 (v6) lanes [1, 0]
  store v3, v1 align 0
  store v4, v1+16 align 0
  store v5, v1+32 align 0
  store v7, v1+48 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(src, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    // PSHUFD: 66 [REX] 0F 70 /r ib.
    let mut seen: u32 = 0;
    for x in 0..obj.len() - 4 {
        if obj[x] == 0x0F && obj[x + 1] == 0x70 && (obj[x - 1] == 0x66 || obj[x - 2] == 0x66) {
            let ib = obj[x + 3];
            seen |= (ib == 0x4E) as u32 | (ib == 0xB1) as u32 << 1 | (ib == 0x1B) as u32 << 2;
        }
    }
    assert_eq(seen, 7);
    let mut arm = Vector::<u8>::new();
    assert(
        object_of(src, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut arm),
        "the arm64 object",
    );
    // EXT #8 (16 bytes) and REV64 of 4-byte lanes (16 bytes).
    assert(
        elf_text_count(&arm, 0xFFE0FC00, 0x6E004000) >= 2 && elf_text_count(&arm, 0xFFFFFC00, 0x4EA00800) >= 2,
        "EXT and REV64",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <string.h>\nvoid sw(const void *, void *);\nint main(void) {\n  float a[4] = {1, 2, 3, 4}, o[16];\n  double d[2];\n  sw(a, o);\n  float w[12] = {3, 4, 1, 2, 2, 1, 4, 3, 4, 3, 2, 1};\n  if (memcmp(o, w, sizeof w) != 0) return 1;\n  double e[2];\n  memcpy(e, a, 16);\n  memcpy(d, o + 12, 16);\n  return d[0] == e[1] && d[1] == e[0] ? 0 : 2;\n}\n";
    assert_eq(run_native(src, drv), 0);
}

// x86-64: an intrinsic whose instructions write vector registers alone (`floorf`'s ROUNDSS with SSE4.1) is
// no call for the register allocation: the loop around it keeps its pointers and count in scratch
// registers, so the body saves none and sets no frame up (its first instruction no push). It runs.
@test
fn vector_intrinsics_in_a_loop_are_no_calls() {
    let src = M"(lir ptr 8
sym @floorf fn global
sym @fl fn global
fn @fl
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 4
  v8 = load.f32 v7 align 2
  v9 = call.f32 @floorf(v8) : (f32) -> f32
  v10 = ptradd v0, v5 * 4
  store v9, v10 align 2
  v11 = add.i64 v5, v4
  jmp b1(v11)
b3:
  ret
)";
    let mut win = Vector::<u8>::new();
    assert(
        object_of(src, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), SSE41 | OMIT_FP, &mut win),
        "the Microsoft x64 object",
    );
    let at = (coff_section(&win, ".text") as u32) as usize;
    let first = win[at];
    assert(first != 0x53 && first != 0x55 && first != 0x56 && first != 0x57 && first != 0x41, "no register saved");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <math.h>\nvoid fl(float *, const float *, long long);\nint main(void) {\n  float a[9], d[9];\n  for (int k = 0; k < 9; k++) a[k] = (float)k * 0.75f - 3.1f;\n  fl(d, a, 9);\n  for (int k = 0; k < 9; k++) if (d[k] != floorf(a[k])) return k + 1;\n  return 0;\n}\n";
    assert_eq(run_native(src, drv), 0);
    assert_eq(run_sse41(src, drv), 0);
}

// x86-64: a parameter live across intrinsics that write vector registers alone (`fabs`), in a body that
// calls nothing else: it takes no home in a register the intrinsics write (Microsoft x64's xmm0, where it
// arrives). Each object builds, and it runs.
@test
fn a_value_across_vector_intrinsics_keeps_a_home_they_do_not_write() {
    let src = M"(lir ptr 8
sym @fabs fn global
sym @past fn global
fn @past
  sig (f64) -> i8
b0(v0: f64):
  v1 = fconst.f64 0x0
  v2 = fconst.f64 0x3690000000000000
  v3 = call.f64 @fabs(v0) : (f64) -> f64
  v4 = fconst.f64 0x47effffff0000000
  v5 = fcmp.oge v3, v4
  br v5, b4, b1
b1:
  v6 = fcmp.une v0, v1
  br v6, b2, b3(v6)
b2:
  v7 = call.f64 @fabs(v0) : (f64) -> f64
  v8 = fcmp.ole v7, v2
  ret v8
b3(v9: i8):
  ret v9
b4:
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(src, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Microsoft x64 object",
    );
    assert(
        object_of(src, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the System V object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int8_t past(double);
int main(void) {
  return past(1.0) == 0 && past(-1e39) == 1 && past(1e-46) == 1 && past(0.0) == 0 && past(3e38) == 0 ? 0 : 1;
}
)";
    assert_eq(run_native(src, drv), 0);
}

// x86-64: a 64-bit product and its high half of the same operands are one `mul` (rdx:rax). Under
// Microsoft x64 the arguments arrive in rcx, rdx, r8 and r9, so the `mul` moves what rax and rdx hold
// aside: it holds rdx:rax, the two registers they move to and its operands (`need`). A saturating 128-bit
// product; both objects build.
@test
fn a_paired_product_has_room_for_the_values_it_moves_aside() {
    let lir = M"(lir ptr 8
sym @sat fn global
fn @sat
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (ptr, ptr) -> l0
  ref p0 16 readonly
  ref p1 16 readonly
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = iconst.i64 0
  v4 = load.i64 v0 align 3 tbaa 4
  v5 = load.i64 v0+8 align 3 tbaa 4
  v6 = load.i64 v1 align 3 tbaa 4
  v7 = load.i64 v1+8 align 3 tbaa 4
  v8 = mul.i64 v4, v6
  v9 = mulhu.i64 v4, v6
  v10 = mul.i64 v4, v7
  v11 = mulhu.i64 v4, v7
  v12, v13 = addo.u.i64 v10, v9
  v14 = zext.i64 v13
  v15 = add.i64 v11, v14
  v16 = mul.i64 v5, v6
  v17 = mulhu.i64 v5, v6
  v18, v19 = addo.u.i64 v12, v16
  v20 = zext.i64 v19
  v21 = add.i64 v15, v17
  v22 = add.i64 v21, v20
  v23 = icmp.ult v18, v12
  v24 = icmp.ult v22, v15
  v25 = icmp.eq v22, v15
  v26 = select.i8 v25, v23, v24
  v27 = zext.i64 v26
  v28 = mul.i64 v5, v7
  v29 = mulhu.i64 v5, v7
  v30, v31 = addo.u.i64 v28, v22
  v32 = zext.i64 v31
  v33 = add.i64 v29, v32
  v34 = add.i64 v33, v27
  v35 = icmp.ne v30, v3
  v36 = icmp.ne v34, v3
  v37 = or.i8 v35, v36
  br v37, b1, b2
b1:
  v38 = iconst.i64 -1
  store v38, v2 align 0
  store v38, v2+8 align 0
  ret
b2:
  store v8, v2 align 0
  store v18, v2+8 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), TAIL | OMIT_FP, &mut obj),
        "the Microsoft x64 object",
    );
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), TAIL | OMIT_FP, &mut obj),
        "the System V object",
    );
}

// x86-64: code that ends in a call that does not return (a panic) has no epilogue after it, in a body that
// only panics and after a shrink-wrapped rare panic; under Microsoft x64 a trap follows such a last call, so
// its return address stays in the function for the unwinder. The division still runs.
@test
fn code_that_ends_in_a_panic_has_no_epilogue() {
    let src = M"(lir ptr 8
sym @p fn global
sym @q fn global
fn @p
  sig (i64) -> i64
b0(v0: i64):
  panic "no value"
fn @q
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b2, b1
b1:
  v4 = udiv.i32 v0, v1
  ret v4
b2: cold
  panic "attempt to divide by zero"
)";
    let x64 = tgt::axis_index("x86_64", true);
    // With and without a frame pointer: after each call (E8 rel32) no `leave`, `pop rbp`, `add rsp` or `ret`.
    for opts in [0u32, OMIT_FP] {
        let mut obj = Vector::<u8>::new();
        assert(object_of(src, tgt::axis_index("linux", false), x64, opts, &mut obj), "the x86-64 object");
        let mut epi = false;
        for x in 0..obj.len() - 8 {
            let e = obj[x + 5];
            epi = epi || obj[x] == 0xE8 && word_at(&obj, x as u32 + 1, 4) == 0 && (e == 0xC9 || e == 0x5D || e == 0xC3 || e == 0x48 && obj[x + 6] == 0x83 && obj[x + 7] == 0xC4);
        }
        assert(!epi, "no epilogue after a panic");
    }
    let mut win = Vector::<u8>::new();
    assert(object_of(src, tgt::axis_index("windows", false), x64, 0, &mut win), "the Microsoft x64 object");
    let t = coff_section(&win, ".text");
    let (n, at) = ((t >> 32) as u32, t as u32);
    // Each call (E8 rel32) is followed by a trap or by the shrink-wrapped stub's `sub rsp`.
    let mut calls: u32 = 0;
    let mut trapped: u32 = 0;
    for x in at..at + n - 5 {
        if win[x as usize] == 0xE8 && word_at(&win, x + 1, 4) == 0 {
            calls += 1;
            trapped += (win[(x + 5) as usize] == 0xCC) as u32;
        }
    }
    assert(calls >= 2 && trapped >= 2, "a trap after each last call");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\n#include <stdlib.h>\nint32_t q(int32_t, int32_t);\nvoid __sc_panic(const char *m) { (void)m; exit(7); }\nint main(void) {\n  if (q(17, 5) != 3) return 1;\n  q(1, 0);\n  return 2;\n}\n";
    assert_eq(run_native(src, drv), 7);
}

// A load whose address dies at it takes the address's register (`def_over`): under Microsoft x64, whose
// caller-saved registers (but the scratch r10 and r11) are rax, rcx, rdx, r8 and r9, a 128-bit sum of two
// aggregates C's convention (`used`) passes by reference into a third (four words loaded through two dying
// pointers next to the live result's) needs no spill, so the body keeps no frame (no `sub rsp`, 48 83 EC).
@test
fn a_load_takes_its_dying_addresss_register() {
    let lir = M"(lir ptr 8
sym @add2 fn global used
fn @add2
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (l0, l0) -> l0
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i64 v0 align 3
  v4 = load.i64 v0+8 align 3
  v5 = load.i64 v1 align 3
  v6 = load.i64 v1+8 align 3
  v7, v8 = addo.u.i64 v3, v5
  v9, v10 = addo.u.i64 v4, v6
  v11 = zext.i64 v8
  v12, v13 = addo.u.i64 v9, v11
  store v7, v2 align 3
  store v12, v2+8 align 3
  ret
)";
    let mut win = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), OMIT_FP, &mut win),
        "the object",
    );
    let t = coff_section(&win, ".text");
    let (n, at) = ((t >> 32) as u32, t as u32);
    let mut frame = false;
    for x in at..at + n - 3 {
        frame = frame || win[x as usize] == 0x48 && win[(x + 1) as usize] == 0x83 && win[(x + 2) as usize] == 0xEC;
    }
    assert(!frame, "no frame");
}

// Microsoft x64 passes an aggregate of 40 bytes by reference: the address the LIR passes goes as it is (the
// LIR copies a by-value argument the callee may write). A read-only referent's (`@copyref`) is the caller's,
// so the call is a sibling jump, the whole body (sibling calls on, no frame pointer); a slot of the frame
// (`@local`) keeps the frame and a call. One of 6 bytes (`@smallref`), within the 8 the backend copies
// (`Package.arg_copy`), passes as the address of a copy in the frame: a call.
@test
fn microsoft_x64_passes_an_aggregates_address_as_it_is() {
    let src = M"(lir ptr 8
sym @copyref fn global
sym @smallref fn global
sym @local fn global
sym @take fn global noinline
sym @take6 fn global noinline
fn @copyref
  layout l0 size 40 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64]
  sig (ptr) -> i64
  ref p0 40 readonly
b0(v0: ptr):
  v1 = call.i64 @take(v0) : (l0) -> i64
  ret v1
fn @smallref
  layout l0 size 6 align 1 [0 i16, 2 i16, 4 i16]
  sig (ptr) -> i64
  ref p0 6 readonly
b0(v0: ptr):
  v1 = call.i64 @take6(v0) : (l0) -> i64
  ret v1
fn @local
  layout l0 size 40 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64]
  sig (i64) -> i64
  slot s0 size 40 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  store v0, v1+8 align 3
  store v0, v1+16 align 3
  store v0, v1+24 align 3
  store v0, v1+32 align 3
  v2 = call.i64 @take(v1) : (l0) -> i64
  ret v2
fn @take
  layout l0 size 40 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+32 align 3
  v3 = add.i64 v1, v2
  ret v3
fn @take6
  layout l0 size 6 align 1 [0 i16, 2 i16, 4 i16]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = load.i16 v0 align 1
  v2 = zext.i64 v1
  ret v2
)";
    let mut win = Vector::<u8>::new();
    assert(
        object_of(src, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), OMIT_FP | TAIL, &mut win),
        "the Microsoft x64 object",
    );
    let t = coff_section(&win, ".text");
    let (n, at) = ((t >> 32) as u32, t as u32);
    // `@copyref` first: `jmp rel32` (E9) at its start; `@smallref`'s and `@local`'s calls (E8 rel32) after.
    assert(n > 5 && win[at as usize] == 0xE9, "a sibling jump is the whole of copyref");
    let mut calls: u32 = 0;
    for x in at..at + n - 5 {
        calls += (win[x as usize] == 0xE8 && word_at(&win, x + 1, 4) == 0) as u32;
    }
    assert(calls == 2, "smallref and local call");
}

// Shrink-wrapped under Microsoft x64: the warm code, which keeps no frame, has no function table entry
// (an entry's absence is a leaf's rule); the framed code after it has one from the prologue the edge into
// it runs before it, which its unwind information holds, as a whole function's. The rare path leaves
// through its own epilogue: no edge goes back to the warm code.
@test
fn shrink_wrapped_windows_code_has_its_unwind_entries() {
    let src = M"(lir ptr 8
sym @g fn global
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 100
  v2 = icmp.ugt v0, v1
  br v2, b2, b1
b1:
  v3 = add.i64 v0, v0
  ret v3
b2: unlikely
  v4 = call.i64 @g(v0) : (i64) -> i64
  v5 = add.i64 v4, v0
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(src, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut obj), "object");
    let pd = coff_section(&obj, ".pdata");
    let xd = coff_section(&obj, ".xdata");
    assert_eq(pd >> 32, 12);
    let p = pd as u32;
    let x = xd as u32;
    // (start, end, unwind information): the framed code past the warm code, its prologue first.
    assert(word_at(&obj, p, 4) > 0, "an entry past the warm code");
    assert(word_at(&obj, x + word_at(&obj, p + 8, 4) + 1, 1) > 0, "the prologue");
}

// Only a single-use right operand can become an SSE memory operand. A write between the load and
// arithmetic must keep the old value; a left operand must keep subtraction and division order.
@test
fn scalar_float_loads_fold_into_the_right_operand() {
    let ops: []str = ["fadd", "fsub", "fmul", "fdiv"];
    let types: []str = ["f32", "f64"];
    let ctypes: []str = ["float", "double"];
    let results: []str = ["10", "6", "16", "4"];
    let mut lir = String::from_str("lir ptr 8\n");
    let mut drv = String::new();
    let mut main = String::from_str("int main(void) {\n");
    for t in 0..types.len() {
        for op in 0..ops.len() {
            lir.format_into(
                "sym @f{}{} fn global\nfn @f{}{}\n  sig (ptr, {}) -> {}\nb0(v0: ptr, v1: {}):\n  v2 = load.{} v0 align 0\n  v3 = {}.{} v1, v2\n  ret v3\n",
                t,
                op,
                t,
                op,
                types[t],
                types[t],
                types[t],
                types[t],
                ops[op],
                types[t],
            );
            drv.format_into("{} f{}{}({} *, {});\n", ctypes[t], t, op, ctypes[t], ctypes[t]);
            main.format_into(
                "  {{ {} x = 2; if (f{}{}(&x, 8) != {}) return {}; }}\n",
                ctypes[t],
                t,
                op,
                results[op],
                1 + t * 4 + op,
            );
        }
    }
    lir.push_str(
        M"(sym @left fn global
sym @write fn global
fn @left
  sig (ptr, f64) -> f64
b0(v0: ptr, v1: f64):
  v2 = load.f64 v0 align 0
  v3 = fsub.f64 v2, v1
  ret v3
fn @write
  sig (ptr, f64) -> f64
b0(v0: ptr, v1: f64):
  v2 = load.f64 v0 align 0
  store v1, v0 align 0
  v3 = fdiv.f64 v1, v2
  ret v3
)",
    );
    drv.push_str("double left(double *, double);\ndouble write(double *, double);\n");
    main.push_str("  double x = 2; if (left(&x, 8) != -6 || write(&x, 8) != 4 || x != 8) return 9;\n  return 0;\n}\n");
    drv.push_str(&main);
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(&lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "x64 object",
    );
    let section = coff_section(&obj, ".text");
    let start = section as u32;
    let end = start + (section >> 32) as u32;
    let mut folded: u32 = 0;
    for i in start..end.saturating_sub(4) {
        if obj[i as usize] != 0xF2 && obj[i as usize] != 0xF3 {
            continue;
        }
        let mut j = i + 1;
        if obj[j as usize] >= 0x40 && obj[j as usize] <= 0x4F {
            j += 1;
        }
        let op = obj[(j + 1) as usize];
        if obj[j as usize] == 0x0F && (op == 0x58 || op == 0x59 || op == 0x5C || op == 0x5E) && (obj[(j + 2) as usize] & 0xC0) != 0xC0 {
            folded += 1;
        }
    }
    assert_eq(folded, 8);
    if cli::has_cc() {
        assert_eq(run_native(&lir, &drv), 0);
    }
}

// Reversed accesses separated by integer arithmetic pair even when the loaded values live in the
// next block. A store between loads must keep the second load after that store.
@test
fn separated_reversed_accesses_pair_without_crossing_memory() {
    let lir = M"(lir ptr 8
sym @pair fn global
sym @barrier fn global
fn @pair
  sig (ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = load.f64 v0+8 align 3
  v4 = add.i64 v2, v2
  v5 = load.f64 v0 align 3
  jmp b1
b1:
  store v3, v1+8 align 3
  v6 = add.i64 v4, v2
  store v5, v1 align 3
  ret v6
fn @barrier
  sig (ptr, f64) -> f64
b0(v0: ptr, v1: f64):
  v2 = load.f64 v0+8 align 3
  store v1, v0 align 3
  v3 = load.f64 v0 align 3
  v4 = fsub.f64 v2, v3
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "arm64 object",
    );
    let sh = word_at(&obj, 40, 4);
    let mut loads: u32 = 0;
    let mut stores: u32 = 0;
    for s in 0..word_at(&obj, 60, 2) {
        let h = sh + s * word_at(&obj, 58, 2);
        if (word_at(&obj, h + 8, 4) & 4) == 0 {
            continue;
        }
        let at = word_at(&obj, h + 24, 4);
        for i in 0..word_at(&obj, h + 32, 4) / 4 {
            let w = word_at(&obj, at + 4 * i, 4);
            // Offset-mode LDP/STP of doubles through a general base, excluding frame saves.
            if (w >> 5 & 31) != 31 && (w >> 5 & 31) != 29 {
                loads += ((w & 0xFFC00000) == 0x6D400000) as u32;
                stores += ((w & 0xFFC00000) == 0x6D000000) as u32;
            }
        }
    }
    assert_eq(loads, 1);
    assert_eq(stores, 1);
    if cli::has_cc() {
        assert_eq(
            run_native(
                lir,
                M"(#include <stdint.h>
int64_t pair(double *, double *, int64_t);
double barrier(double *, double);
int main(void) {
  double a[2] = {2, 8}, b[2] = {0, 0};
  if (pair(a, b, 7) != 21 || b[0] != 2 || b[1] != 8) return 1;
  if (barrier(a, 3) != 5 || a[0] != 3) return 2;
  return 0;
}
)",
            ),
            0,
        );
    }
}

// Long-lived homes must leave room for operands and a distinct result, including multi-instruction
// vector operations. The first sixteen values have more uses, so the arithmetic operands spill.
@test
fn xmm_homes_leave_room_for_instruction_temporaries() {
    let types: []str = ["f32", "f64", "v4i32"];
    let mut lir = String::from_str("lir ptr 8\n");
    let mut drv = String::from_str("#include <stdint.h>\n");
    let mut main = String::from_str("int main(void) {\n");
    for ty in 0..types.len() {
        for op in 0..3 {
            if ty == 2 && op != 0 {
                continue;
            }
            lir.format_into(
                "sym @f{}{} fn global\nfn @f{}{}\n  sig (ptr, ptr) -> void\nb0(v0: ptr, v1: ptr):\n",
                ty,
                op,
                ty,
                op,
            );
            for k in 0..20 {
                lir.format_into("  v{} = load.{} v0+{} align 0\n", 2 + k, types[ty], k * 16);
            }
            lir.push_str("  jmp b1\nb1:\n");
            if ty == 2 {
                lir.push_str("  v22 = mulhs.v4i32 v18, v19\n  store v22, v1+320 align 0\n");
            } else if op == 0 {
                lir.format_into("  v22 = fadd.{} v18, v19\n  store v22, v1+320 align 0\n", types[ty]);
            } else if op == 1 {
                lir.format_into("  v22 = fma.{} v18, v19, v20\n  store v22, v1+320 align 0\n", types[ty]);
            } else {
                lir.format_into(
                    "  v22 = fcmp.olt v18, v19\n  v23 = select.{} v22, v20, v21\n  store v23, v1+320 align 0\n",
                    types[ty],
                );
            }
            lir.push_str("  jmp b2\nb2:\n");
            for k in 0..20 {
                for _ in 0..(if k < 16 {
                    3
                } else {
                    1
                }) {
                    lir.format_into("  store v{}, v1+{} align 0\n", k + 2, k * 16);
                }
            }
            lir.push_str("  ret\n");
            // FMA emission is checked on both x64 ABIs without requiring FMA3 on the test host.
            if op == 1 {
                continue;
            }
            let ct = if ty == 0 {
                "float"
            } else if ty == 1 {
                "double"
            } else {
                "int32_t"
            };
            let stride = if ty == 1 {
                2
            } else {
                4
            };
            drv.format_into("void f{}{}({} *, {} *);\n", ty, op, ct, ct);
            main.format_into(
                "  {{ {} a[84], b[84] = {{0}}; for (int i = 0; i < 84; ++i) a[i] = i + 1; f{}{}(a, b);\n",
                ct,
                ty,
                op,
            );
            main.format_into("    for (int i = 0; i < 20; ++i) if (b[i*{}] != a[i*{}]) return 1;\n", stride, stride);
            if ty == 2 {
                main.push_str("    for (int i = 80; i < 84; ++i) if (b[i] != 0) return 2;\n");
            } else if op == 0 {
                main.format_into("    if (b[20*{}] != a[16*{}] + a[17*{}]) return 3;\n", stride, stride, stride);
            } else {
                main.format_into("    if (b[20*{}] != a[18*{}]) return 4;\n", stride, stride);
            }
            main.push_str("  }\n");
        }
    }
    main.push_str("  return 0;\n}\n");
    drv.push_str(&main);
    for os in ["windows", "linux"] {
        let mut obj = Vector::<u8>::new();
        assert(
            object_of(&lir, tgt::axis_index(os, false), tgt::axis_index("x86_64", true), 0, &mut obj),
            "xmm pressure object",
        );
    }
    if cli::has_cc() {
        assert_eq(run_native(&lir, &drv), 0);
    }
}

// Values loaded before a branch remain live across either a bypass edge or a loop with many heavier
// values. Stores check each old value independently, so a wrong spill cannot hide in a checksum.
@test
fn split_register_homes_survive_bypass_edges_and_loops() {
    let mut lir = String::from_str(
        "lir ptr 8\nsym @f fn global\nfn @f\n  sig (ptr, ptr, i64) -> void\nb0(v0: ptr, v1: ptr, v2: i64):\n",
    );
    for k in 0..32 {
        lir.format_into("  v{} = load.i64 v0+{} align 3\n", 3 + k, k * 8);
    }
    lir.push_str("  v35 = iconst.i64 0\n  v36 = icmp.eq v2, v35\n  br v36, b3, b1\nb1:\n");
    for k in 0..32 {
        lir.format_into("  v{} = load.i64 v0+{} align 3\n", 37 + k, (32 + k) * 8);
    }
    lir.push_str("  jmp b2(v2)\nb2(v69: i64):\n");
    for k in 0..32 {
        lir.format_into("  v{} = add.i64 v{}, v69\n  store v{}, v1+{} align 3\n", 70 + k, 37 + k, 70 + k, (32 + k) * 8);
    }
    lir.push_str(
        "  v102 = iconst.i64 1\n  v103 = sub.i64 v69, v102\n  v104 = icmp.ne v103, v35\n  br v104, b2(v103), b3\nb3:\n",
    );
    for k in 0..32 {
        // Reverse reads force different next-use distances under register pressure.
        lir.format_into("  store v{}, v1+{} align 3\n", 34 - k, (31 - k) * 8);
    }
    lir.push_str("  ret\n");
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(&lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "x64 pressure object",
    );
    if cli::has_cc() {
        assert_eq(
            run_native(
                &lir,
                M"(#include <stdint.h>
void f(uint64_t *, uint64_t *, uint64_t);
int main(void) {
  uint64_t a[64], b[64];
  for (int i = 0; i < 64; ++i) a[i] = (uint64_t)i * UINT64_C(0x9E3779B97F4A7C15);
  for (int n = 0; n < 4; ++n) {
    for (int i = 0; i < 64; ++i) b[i] = 0;
    f(a, b, (uint64_t)n);
    for (int i = 0; i < 32; ++i) if (a[i] != b[i]) return 1;
    for (int i = 32; i < 64; ++i) if (b[i] != (n ? a[i] + 1 : 0)) return 2;
  }
  return 0;
}
)",
            ),
            0,
        );
    }
}

// A loop counter that register pressure leaves in the stack, read only by its decrement (a preemption
// tick's shape) and stored before a branch in the loop, keeps the decrement in its own slot
// (`place::step_slot`): the back edge copies no slot to another (arm64: no `ldr` of w16 or x16 from sp).
// It gives the C results.
@test
fn spilled_loop_parameters_take_their_steps_in_their_own_slots() {
    let mut lir = String::from_str(
        "lir ptr 8\nsym @f fn global\nfn @f\n  sig (ptr, i32) -> i64\nb0(v0: ptr, v1: i32):\n",
    );
    for k in 0..32 {
        lir.format_into("  v{} = load.i64 v0+{} align 3\n", 2 + k, k * 8);
    }
    lir.push_str(
        "  v34 = iconst.i32 0\n  v35 = iconst.i32 1\n  v36 = iconst.i64 0\n  jmp b1(v1, v36)\nb1(v37: i32, v38: i64):\n  v39 = sub.i32 v37, v35\n  v40 = icmp.eq v39, v34\n  br v40, b6, b2\nb2:\n",
    );
    // Each loaded value is read four times per iteration: all are heavier than the counter and its decrement,
    // which a branch makes the loop store (`b3` and `b4` do not keep the register state).
    let mut x: u32 = 38;
    for r in 0..4u32 {
        if r == 2 {
            lir.format_into(
                "  v105 = iconst.i64 1\n  v106 = and.i64 v{}, v105\n  v107 = icmp.eq v106, v36\n  br v107, b3, b4\nb3:\n",
                x,
            );
        }
        let v = if r < 2 {
            41 + r * 32
        } else {
            108 + (r - 2) * 32
        };
        for k in 0..32u32 {
            lir.format_into(
                "  v{} = {}.i64 v{}, v{}\n",
                v + k,
                if r % 2 == 0 {
                    "add"
                } else {
                    "xor"
                },
                x,
                2 + k,
            );
            x = v + k;
        }
    }
    lir.format_into("  jmp b5(v{})\nb4:\n  jmp b5(v104)\nb5(v172: i64):\n  jmp b1(v39, v172)\nb6:\n  ret v38\n", x);
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(&lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the object",
    );
    assert_eq(elf_text_count(&obj, 0xBFC003FF, 0xB94003F0), 0);
    if cli::has_cc() {
        assert_eq(
            run_native(
                &lir,
                M"(#include <stdint.h>
uint64_t f(const uint64_t *, uint32_t);
int main(void) {
  uint64_t a[32];
  for (int i = 0; i < 32; ++i) a[i] = (uint64_t)(i + 1) * UINT64_C(0x9E3779B97F4A7C15);
  for (uint32_t n = 1; n < 6; ++n) {
    uint64_t acc = 0;
    for (uint32_t c = n; c - 1 != 0; --c)
      for (int r = 0; r < 2 && (r == 0 || (acc & 1) == 0); ++r) {
        for (int i = 0; i < 32; ++i) acc += a[i];
        for (int i = 0; i < 32; ++i) acc ^= a[i];
      }
    if (f(a, n) != acc) return (int)n;
  }
  return 0;
}
)",
            ),
            0,
        );
    }
}

// Stack parameters of a body that keeps no frame are read through sp (`a64gen` `sp_args`): a leaf's ten
// integers, a leaf's aggregate past the argument registers; a body that calls, and one whose values
// outlive a call, set up a frame and read them through x29 (`fp_args`).
@test
fn stack_parameters_of_frameless_bodies_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @sum10 fn global
sym @agg9 fn global
sym @call10 fn global
sym @keep10 fn global
sym @bump fn global ext
fn @sum10
  sig (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = iconst.i64 3
  v11 = mul.i64 v8, v10
  v12 = add.i64 v0, v1
  v13 = add.i64 v12, v7
  v14 = add.i64 v13, v11
  v15 = sub.i64 v14, v9
  ret v15
fn @agg9
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64, i64, i64, i64, i64, i64, i64, i64, l0) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: ptr):
  v9 = load.i64 v8 align 3
  v10 = load.i64 v8+8 align 3
  v11 = sub.i64 v9, v10
  v12 = add.i64 v11, v7
  ret v12
fn @call10
  sig (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = call.i64 @bump(v9) : (i64) -> i64
  v11 = add.i64 v10, v8
  ret v11
fn @keep10
  sig (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = call.i64 @bump(v0) : (i64) -> i64
  v11 = add.i64 v10, v8
  v12 = sub.i64 v11, v9
  ret v12
)";
    let drv = M"(#include <stdint.h>
struct P { int64_t a, b; };
int64_t sum10(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
int64_t agg9(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, struct P);
int64_t call10(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
int64_t keep10(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
int64_t bump(int64_t x) { volatile int64_t pad[32]; for (int i = 0; i < 32; i++) pad[i] = x; return pad[5] + 1; }
int main(void) {
  if (sum10(1, 2, 3, 4, 5, 6, 7, 8, 1000, 20000) != 1 + 2 + 8 + 3000 - 20000) return 1;
  struct P p = {700, 50};
  if (agg9(1, 2, 3, 4, 5, 6, 7, 8, p) != 658) return 2;
  if (call10(1, 2, 3, 4, 5, 6, 7, 8, 300, 4000) != 4301) return 3;
  if (keep10(1, 2, 3, 4, 5, 6, 7, 8, 300, 4000) != 2 + 300 - 4000) return 4;
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, OMIT_FP), 0);
    assert_eq(run_native(lir, drv), 0);
}

// Left shifts of zero extensions: when the shift moves every bit the extension clears out of the result,
// it shifts the narrow value's register (`lv::FOLD_ZSHL`), whose bits above the value are not 0 (the
// values are truncations); a shift that leaves some of them keeps the extension.
@test
fn shifts_of_zero_extensions_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @hi32 fn global
sym @hi40 fn global
sym @b24 fn global
sym @h8 fn global
fn @hi32
  sig (i64) -> i64
b0(v0: i64):
  v1 = trunc.i32 v0
  v2 = zext.i64 v1
  v3 = iconst.i64 32
  v4 = shl.i64 v2, v3
  ret v4
fn @hi40
  sig (i64) -> i64
b0(v0: i64):
  v1 = trunc.i32 v0
  v2 = zext.i64 v1
  v3 = iconst.i64 40
  v4 = shl.i64 v2, v3
  ret v4
fn @b24
  sig (i32) -> i32
b0(v0: i32):
  v1 = trunc.i8 v0
  v2 = zext.i32 v1
  v3 = iconst.i32 24
  v4 = shl.i32 v2, v3
  ret v4
fn @h8
  sig (i64) -> i64
b0(v0: i64):
  v1 = trunc.i16 v0
  v2 = zext.i64 v1
  v3 = iconst.i64 8
  v4 = shl.i64 v2, v3
  ret v4
)";
    let drv = M"(#include <stdint.h>
uint64_t hi32(uint64_t);
uint64_t hi40(uint64_t);
uint32_t b24(uint32_t);
uint64_t h8(uint64_t);
int main(void) {
  uint64_t xs[4] = {0, 0x123456789ABCDEF0u, 0xFFFFFFFFFFFFFFFFu, 0x80000001FFFF7F80u};
  for (int i = 0; i < 4; i++) {
    uint64_t x = xs[i];
    if (hi32(x) != (uint64_t)(uint32_t)x << 32) return 1;
    if (hi40(x) != (uint64_t)(uint32_t)x << 40) return 2;
    if (b24((uint32_t)x) != (uint32_t)(uint8_t)x << 24) return 3;
    if (h8(x) != (uint64_t)(uint16_t)x << 8) return 4;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Narrow integer parameters and their zero extensions: wasm keeps every narrow integer zero-extended in an
// i32 local, so an unsigned parameter, which the caller extends, needs no mask and its extension is no
// copy (`lv::FOLD_FREE_ZEXT`); a signed one, which the caller sign-extends, is masked at the entry. The C
// driver passes values whose bits above the narrow type are set where the type is signed.
@test
fn narrow_parameters_extend_once_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @usum fn global
sym @ssum fn global
sym @mix fn global
fn @usum
  sig (i8, i16) -> i32
b0(v0: i8, v1: i16):
  v2 = zext.i32 v0
  v3 = zext.i32 v1
  v4 = add.i32 v2, v3
  ret v4
fn @ssum
  sig (i8.s, i16.s) -> i32
b0(v0: i8, v1: i16):
  v2 = zext.i32 v0
  v3 = zext.i32 v1
  v4 = add.i32 v2, v3
  ret v4
fn @mix
  sig (i8, i8.s) -> i32
b0(v0: i8, v1: i8):
  v2 = zext.i16 v0
  v3 = zext.i32 v2
  v4 = sext.i32 v1
  v5 = mul.i32 v3, v4
  v6 = zext.i32 v1
  v7 = add.i32 v5, v6
  ret v7
)";
    let drv = M"(#include <stdint.h>
int32_t usum(uint8_t, uint16_t);
int32_t ssum(int8_t, int16_t);
int32_t mix(uint8_t, int8_t);
int main(void) {
  if (usum(200, 60000) != 60200) return 1;
  if (ssum(-1, -2) != 255 + 65534) return 2;
  if (mix(250, -3) != 250 * -3 + 253) return 3;
  if (mix(7, 100) != 800) return 4;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A thread-local variable's address in an executable on x86-64 Linux is the thread pointer plus an offset
// the link sets (local-exec: `mov fs:[0]` and a `lea`), with no call of `__tls_get_addr`. On arm64 the
// getter keeps x1..x15, so the values a loop carries in a body that calls nothing else stay in them: no
// callee-saved register is saved.
@test
fn thread_local_addresses_take_no_call_in_an_executable() {
    let lir = M"(lir ptr 8
sym @t tls global
sym @spread fn global
fn @spread
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = symaddr @t
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3, v3, v3, v3, v3)
b1(v5: i64, v6: i64, v7: i64, v8: i64, v9: i64, v10: i64):
  v11 = icmp.ult v5, v1
  br v11, b2, b3
b2:
  v12 = load.i64 v0+0 align 3
  v13 = load.i64 v0+8 align 3
  v14 = load.i64 v0+16 align 3
  v15 = load.i64 v0+24 align 3
  v16 = load.i64 v0+32 align 3
  v17 = add.i64 v6, v12
  v18 = add.i64 v7, v13
  v19 = add.i64 v8, v14
  v20 = add.i64 v9, v15
  v21 = add.i64 v10, v16
  v22 = add.i64 v5, v4
  jmp b1(v22, v17, v18, v19, v20, v21)
b3:
  v23 = load.i64 v2 align 3
  v24 = add.i64 v23, v6
  v25 = add.i64 v24, v7
  v26 = add.i64 v25, v8
  v27 = add.i64 v26, v9
  v28 = add.i64 v27, v10
  store v28, v2 align 3
  ret v28
data @t size 8 align 3
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    // mov r64, fs:[0]: the segment prefix, REX.W, the load, a ModRM of an absolute address, the SIB of none.
    // The address is rematerialized at each use (the load and the store after the loop): no register or
    // slot holds it across the loop.
    let mut fs0: u32 = 0;
    for i in 0..obj.len() - 4 {
        fs0 += (obj[i] == 0x64 && (obj[i + 1] & 0xFB) == 0x48 && obj[i + 2] == 0x8B && (obj[i + 3] & 0xC7) == 0x04 && obj[i + 4] == 0x25) as u32;
    }
    assert(
        fs0 == 2 && !unsafe str::from_raw(obj.as_ptr(), obj.len()).contains("__tls_get_addr"),
        "local-exec addresses",
    );
    let oses: [str; 2] = ["macos", "linux"];
    for os in oses {
        assert(
            object_of(lir, tgt::axis_index(os, false), tgt::axis_index("aarch64", true), 0, &mut obj),
            "the arm64 object",
        );
        // No store of a pair from x19..x28 (stp, signed offset or pre-index).
        for i in 0..obj.len() / 4 {
            let w = obj[4 * i] as u32 | obj[4 * i + 1] as u32 << 8 | obj[4 * i + 2] as u32 << 16 | obj[4 * i + 3] as u32 << 24;
            let stp = (w & 0xFFC00000) == 0xA9000000 || (w & 0xFFC00000) == 0xA9800000;
            assert(!(stp && (w & 31) >= 19 && (w & 31) <= 28), os);
        }
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t spread(const int64_t *, int64_t);
int main(void) {
  int64_t a[5] = {1, 2, 3, 4, 5};
  if (spread(a, 2) != 30) return 1;
  if (spread(a, 1) != 45) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Two loads of 8 bytes through one address, the second of the bytes before the first, and of two types of
// one access kind (`i64`, `ptr`), pair into one `ldp` on arm64, the first loaded into the second register.
@test
fn loads_of_descending_offsets_pair() {
    let lir = M"(lir ptr 8
sym @diff fn global
fn @diff
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0+8 align 3
  v2 = load.ptr v0 align 3
  v3 = load.i64 v2 align 3
  v4 = sub.i64 v3, v1
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // LDP (64-bit, signed offset).
    let mut n: u32 = 0;
    for i in 0..obj.len() / 4 {
        let w = obj[4 * i] as u32 | obj[4 * i + 1] as u32 << 8 | obj[4 * i + 2] as u32 << 16 | obj[4 * i + 3] as u32 << 24;
        n += ((w & 0xFFC00000) == 0xA9400000) as u32;
    }
    assert_eq(n, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
struct S { const int64_t *p; int64_t n; };
int64_t diff(const struct S *);
int main(void) {
  int64_t a[1] = {100};
  struct S s = {a, 30};
  return diff(&s) == 70 ? 0 : 1;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// An aggregate parameter a call takes on in the registers it arrives in keeps its parts when a
// thread-local address before the call runs a getter that writes x0 (arm64) or calls `__tls_get_addr`.
@test
fn aggregates_passed_on_survive_a_thread_local_address() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @t tls global
sym @g fn global
sym @f fn global
fn @f
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = symaddr @t
  v2 = load.i64 v1 align 3
  v3 = iconst.i64 1
  v4 = add.i64 v2, v3
  store v4, v1 align 3
  v5 = call.i64 @g(v0) : (l0) -> i64
  ret v5
data @t size 8 align 3
)";
    let drv = M"(#include <stdint.h>
struct S { const int64_t *p; int64_t n; };
int64_t f(struct S);
int64_t g(struct S s) { return s.p[0] + s.n; }
int main(void) {
  int64_t a[1] = {40};
  struct S s = {a, 2};
  if (f(s) != 42) return 1;
  if (f(s) != 42) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A sum of lanes 0 and 1 of a float vector of two lanes, each read once, adds them pairwise on arm64
// (`faddp`, `lv::FOLD_LANE_PAIR`) in either order, with the vector in its register; a lane read twice
// stays a lane read.
@test
fn sums_of_two_lanes_add_them_pairwise() {
    let lir = M"(lir ptr 8
sym @pair32 fn global
sym @pair64 fn global
sym @twice fn global
fn @pair32
  sig (ptr) -> f32
b0(v0: ptr):
  v1 = load.v2f32 v0 align 2
  v2 = vextract.1.f32 v1
  v3 = vextract.0.f32 v1
  v4 = fadd.f32 v2, v3
  ret v4
fn @pair64
  sig (ptr) -> f64
b0(v0: ptr):
  v1 = load.v2f64 v0 align 3
  v2 = vextract.0.f64 v1
  v3 = vextract.1.f64 v1
  v4 = fadd.f64 v2, v3
  ret v4
fn @twice
  sig (ptr) -> f32
b0(v0: ptr):
  v1 = load.v2f32 v0 align 2
  v2 = vextract.0.f32 v1
  v3 = vextract.1.f32 v1
  v4 = fadd.f32 v2, v3
  v5 = fadd.f32 v4, v2
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // FADDP (scalar) of 2S and of 2D.
    let mut n: u32 = 0;
    for i in 0..obj.len() / 4 {
        let w = obj[4 * i] as u32 | obj[4 * i + 1] as u32 << 8 | obj[4 * i + 2] as u32 << 16 | obj[4 * i + 3] as u32 << 24;
        n += ((w & 0xFFBFFC00) == 0x7E30D800) as u32;
    }
    assert_eq(n, 2);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
float pair32(const float *);
double pair64(const double *);
float twice(const float *);
int main(void) {
  float f[2] = {1.5f, 2.25f};
  double d[2] = {-3.5, 0.125};
  if (pair32(f) != 3.75f) return 1;
  if (pair64(d) != -3.375) return 2;
  if (twice(f) != 5.25f) return 3;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// x86-64 with SSE4.1: a product of 32-bit lanes by a constant reads it from the constant data (`pmulld x,
// [rip + k]`); a load of a call's 64-byte result, which comes back in memory, is the memory operand of the
// `add` that reads it; a slot copied to the stack as a by-value argument is read at its offset from rsp
// (no `lea r11`).
@test
fn x86_64_products_results_and_arguments_read_memory() {
    let lir = M"(lir ptr 8
sym @pm fn global
sym @mk fn global
sym @use fn global
sym @chain fn global
fn @pm
  sig (ptr, i32) -> void
b0(v0: ptr, v1: i32):
  v2 = splat.v4i32 v1
  v3 = wconst.v4i32 0x200000001, 0x400000003
  v4 = mul.v4i32 v2, v3
  store v4, v0 align 2
  ret
fn @mk
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  store v0, v1 align 3
  store v0, v1+56 align 3
  ret
fn @use
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (l0) -> l0
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 64
  memcpy v1, v0, v2
  ret
fn @chain
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (i64) -> i64
  slot s0 size 64 align 3
  slot s1 size 64 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  call @mk(v0, v1) : (i64) -> l0
  call @use(v1, v2) : (l0) -> l0
  v3 = load.i64 v2 align 3
  v4 = load.i64 v2+56 align 3
  v5 = add.i64 v3, v4
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), SSE41, &mut obj),
        "the object",
    );
    let (at, n) = elf_text(&obj);
    let t = obj[at..at + n];
    let mut pmulld_rip = false;
    let mut add_mem = false;
    let mut lea_r11 = false;
    for k in 0..t.len() - 4 {
        // 66 [REX] 0F 38 40 with ModRM mod 00, r/m 101: `pmulld` of a RIP-relative operand.
        let o = if (t[k + 1] & 0xF0) == 0x40 {
            k + 2
        } else {
            k + 1
        };
        if o + 3 < t.len() && t[k] == 0x66 && t[o] == 0x0F && t[o + 1] == 0x38 && t[o + 2] == 0x40 {
            pmulld_rip = pmulld_rip || (t[o + 3] & 0xC7) == 0x05;
        }
        // REX.W 03 /r with an rsp-based operand (ModRM r/m 100, SIB 24): `add r64, [rsp + d]`.
        add_mem = add_mem || (t[k] & 0xF8) == 0x48 && t[k + 1] == 0x03 && (t[k + 2] & 0xC7) != 0x04 && (t[k + 2] & 0x07) == 0x04 && (t[k + 2] & 0xC0) != 0xC0 && t[k + 3] == 0x24;
        // 4C 8D /r with reg r11 (ModRM reg 011): `lea r11, [m]`.
        lea_r11 = lea_r11 || t[k] == 0x4C && t[k + 1] == 0x8D && (t[k + 2] & 0x38) == 0x18;
    }
    assert(pmulld_rip && add_mem && !lea_r11, "pmulld of a constant, add of the result's memory, no lea r11");
}

// x86-64 with SSE4.1: the `or` of 16-byte differences tested against 0 is `ptest` of the register (no copy
// of it to memory), and a vector constant that one lane operation reads is its memory operand (`pxor x,
// [rip + k]`, the constant aligned in read-only data).
@test
fn a_vector_difference_tests_with_ptest_and_reads_its_constant() {
    let lir = M"(lir ptr 8
sym @diff fn global
fn @diff
  sig (ptr) -> i8
b0(v0: ptr):
  v1 = load.v16i8 v0 align 0
  v2 = load.v16i8 v0+16 align 0
  v3 = wconst.v16i8 0x6f6c6c6568, 0x6c6c6568
  v4 = xor.v16i8 v1, v3
  v5 = xor.v16i8 v2, v1
  v6 = or.v16i8 v4, v5
  v7 = vop.reduce_or.i8 (v6)
  v8 = iconst.i8 0
  v9 = icmp.ne v7, v8
  ret v9
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), SSE41, &mut obj),
        "the object",
    );
    let (at, n) = elf_text(&obj);
    let t = obj[at..at + n];
    let mut ptest = false;
    let mut stored = false;
    let mut pxor_rip = false;
    for k in 0..t.len() - 4 {
        // 66 [REX] 0F 38 17: `ptest`; 66 [REX] 0F 7F or F3 [REX] 0F 7F: a vector store; 66 [REX] 0F EF with
        // ModRM mod 00, r/m 101: `pxor` of a RIP-relative operand.
        let o = if (t[k + 1] & 0xF0) == 0x40 {
            k + 2
        } else {
            k + 1
        };
        if o + 3 < t.len() && t[o] == 0x0F {
            ptest = ptest || t[k] == 0x66 && t[o + 1] == 0x38 && t[o + 2] == 0x17;
            stored = stored || (t[k] == 0x66 || t[k] == 0xF3) && t[o + 1] == 0x7F;
            pxor_rip = pxor_rip || t[k] == 0x66 && t[o + 1] == 0xEF && (t[o + 2] & 0xC7) == 0x05;
        }
    }
    assert(ptest && !stored && pxor_rip, "ptest, no store, pxor of a constant");
}

// arm64: a vector constant of two different words loads from read-only data (`adrp`, `ldr q`), not two
// built words and an `ins`; an inline copy of 64 bytes moves 32 at a time (`ldp q` and `stp q`); a body that
// passes its own aggregate result to a call of the same result right before its return jumps to the
// callee and saves no register for the return it does not emit (x86-64 too).
@test
fn arm64_constants_load_copies_pair_and_results_pass_on() {
    let lir = M"(lir ptr 8
sym @k fn global
sym @cp fn global
sym @make fn global
sym @fwd fn global
fn @k
  sig (ptr) -> void
b0(v0: ptr):
  v1 = wconst.v2i64 0x1234567890, 0xabcdef0123
  store v1, v0 align 0
  ret
fn @cp
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 64
  memcpy v0, v1, v2
  ret
fn @make
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  store v0, v1 align 3
  ret
fn @fwd
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 1
  v3 = add.i64 v0, v2
  call @make(v3, v1) : (i64) -> l0
  ret
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), TAIL, &mut a64), "arm64");
    // LDR Qt, [Xn, #imm] (0x3DC00000), INS Vd.D[1] (0x4E181C00), LDP and STP of q registers (signed offset:
    // 0xAD400000, 0xAD000000), BL (0x94000000).
    assert(
        elf_text_count(&a64, 0xFFC00000, 0x3DC00000) >= 1 && elf_text_count(&a64, 0xFFFFFC00, 0x4E181C00) == 0,
        "a constant load",
    );
    assert(
        elf_text_count(&a64, 0xFFC00000, 0xAD400000) == 2 && elf_text_count(&a64, 0xFFC00000, 0xAD000000) == 2,
        "q pairs",
    );
    assert(elf_text_count(&a64, 0xFC000000, 0x94000000) == 0, "a jump to make");
    // STR Xt, [Xn, #imm] (0xF9000000): `make`'s store alone, no save of x8.
    assert(elf_text_count(&a64, 0xFFC00000, 0xF9000000) == 1, "no save of the result pointer");
    let mut x = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), TAIL, &mut x), "x86-64");
    let (xt, xn) = elf_text(&x);
    let t = x[xt..xt + xn];
    let mut call = false;
    let mut save = false;
    for k in 0..t.len() {
        call = call || t[k] == 0xE8;
        // `mov [rsp], rdi`: 48 89 3C 24.
        save = save || k + 4 <= t.len() && t[k] == 0x48 && t[k + 1] == 0x89 && t[k + 2] == 0x3C && t[k + 3] == 0x24;
    }
    assert(!call && !save, "no call and no save of rdi");
}

// arm64: a parameter that lives past a call in a callee-saved register, passed first to that call before
// any other instruction runs, is read where it arrived: no `mov x0, x19` after `mov x19, x0`. Not in a loop
// header the entry falls into without code, nor in an entry block a branch enters: a later iteration's x0
// holds another value.
@test
fn arm64_a_parameter_passes_from_the_register_it_arrived_in() {
    let lir = M"(lir ptr 8
sym @h fn global
sym @t fn global
sym @arg fn global
sym @agg fn global
sym @loop fn global
sym @head fn global
fn @arg
  sig (ptr) -> void
b0(v0: ptr):
  call @h(v0) : (ptr) -> void
  v1 = iconst.i64 7
  store v1, v0 align 3
  ret
fn @agg
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (ptr) -> void
b0(v0: ptr):
  call @t(v0) : (l0) -> void
  v1 = iconst.i64 7
  store v1, v0 align 3
  ret
fn @loop
  sig (ptr) -> void
b0(v0: ptr):
  jmp b1
b1:
  call @h(v0) : (ptr) -> void
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 0
  v3 = icmp.ne v1, v2
  br v3, b1, b2
b2:
  ret
fn @head
  sig (ptr) -> void
b0(v0: ptr):
  call @h(v0) : (ptr) -> void
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 0
  v3 = icmp.ne v1, v2
  br v3, b0(v0), b1
b1:
  ret
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), TAIL, &mut a64), "arm64");
    // MOV X19, X0 (ORR X19, XZR, X0: 0xAA0003F3) in each body, MOV X0, X19 (0xAA1303E0) in the loops alone.
    assert(
        elf_text_count(&a64, 0xFFFFFFFF, 0xAA0003F3) == 4 && elf_text_count(&a64, 0xFFFFFFFF, 0xAA1303E0) == 2,
        "the arrival register passes",
    );
}

// arm64: an equality of four 8-byte pairs is one chain of conditional comparisons (`cmp` and three `ccmp`),
// no `cset` and `and` before its end.
@test
fn arm64_compares_four_pairs_in_one_chain() {
    let lir = M"(lir ptr 8
sym @eq4 fn global
fn @eq4
  sig (ptr, ptr) -> i8
b0(v0: ptr, v1: ptr):
  v2 = load.i64 v0 align 3
  v3 = load.i64 v1 align 3
  v4 = load.i64 v0+8 align 3
  v5 = load.i64 v1+8 align 3
  v6 = load.i64 v0+16 align 3
  v7 = load.i64 v1+16 align 3
  v8 = load.i64 v0+24 align 3
  v9 = load.i64 v1+24 align 3
  v10 = icmp.eq v2, v3
  v11 = icmp.eq v4, v5
  v12 = icmp.eq v6, v7
  v13 = icmp.eq v8, v9
  v14 = and.i8 v10, v11
  v15 = and.i8 v14, v12
  v16 = and.i8 v15, v13
  ret v16
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    // CCMP (register, 64-bit): 0xFA400000; CSET is CSINC (0x1A800400 family): one.
    assert_eq(elf_text_count(&a64, 0xFFE00C10, 0xFA400000), 3);
    assert_eq(elf_text_count(&a64, 0x7FE00C00, 0x1A800400), 1);
}

// arm64: an unsigned or equality comparison with a constant whose negation of the register's width is
// below 4096 (`x != 0xFFFFFFFF`, `x <u 2^64 - 2`) is `cmn` with that negation, no constant in a register;
// the flags give each condition's answer at its edges.
@test
fn a_constant_of_small_negation_compares_with_cmn() {
    let src = M"(lir ptr 8
sym @ne_all fn global
sym @below fn global
fn @ne_all
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 -1
  v2 = icmp.ne v0, v1
  v3 = zext.i32 v2
  ret v3
fn @below
  sig (i64) -> i32
b0(v0: i64):
  v1 = iconst.i64 -2
  v2 = icmp.ult v0, v1
  v3 = zext.i32 v2
  ret v3
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(src, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // `cmn wN, #1` (ADDS wzr, wN, #1) and `cmn xN, #2` (ADDS xzr, xN, #2).
    let (mut w1, mut x2) = (false, false);
    for x in 0..obj.len() / 4 {
        let w = word_at(&obj, x as u32 * 4, 4);
        w1 = w1 || (w & 0xFFFFFC1F) == 0x3100041F;
        x2 = x2 || (w & 0xFFFFFC1F) == 0xB100081F;
    }
    assert(w1 && x2, "cmn with the constants' negations");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint32_t ne_all(uint32_t);\nint32_t below(uint64_t);\nint main(void) {\n  if (ne_all(0xFFFFFFFFu) != 0 || ne_all(0) != 1 || ne_all(0xFFFFFFFEu) != 1) return 1;\n  if (below(UINT64_MAX - 2) != 1 || below(UINT64_MAX - 1) != 0 || below(UINT64_MAX) != 0 || below(0) != 1) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(src, drv), 0);
}

// arm64: a slot's address at offset 0 plus a scaled register index takes sp as its base (`add` of an
// extended register, or the access's register offset), no copy of sp into a register (`add xN, sp, #0`);
// the element written is the one read.
@test
fn an_indexed_slot_access_bases_on_sp() {
    let src = M"(lir ptr 8
sym @pick fn global
sym @put fn global
fn @put
  sig (i64, i32) -> i32
  slot s0 size 64 align 2
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = iconst.i64 15
  v4 = and.i64 v0, v3
  v5 = ptradd v2, v4 * 4
  store v1, v5 align 2
  v6 = load.i32 v2 align 2
  ret v6
fn @pick
  sig (i64, i32) -> i32
  slot s0 size 64 align 2
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = iconst.i64 15
  v4 = and.i64 v0, v3
  v5 = ptradd v2, v4 * 4
  store v1, v5 align 2
  v6 = load.i32 v5 align 2
  ret v6
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(src, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    let mut copies: u32 = 0;
    let mut on_sp: u32 = 0;
    let mut folded: u32 = 0;
    for x in 0..obj.len() / 4 {
        let w = word_at(&obj, x as u32 * 4, 4);
        // Not the frame pointer's own `mov x29, sp`.
        copies += ((w & 0xFFFFFFE0) == 0x910003E0 && (w & 31) != 29) as u32;
        // `add xN, sp, xM, uxtx #2`, or a W register's STR or LDR (register) with base sp.
        on_sp += ((w & 0xFFE0FFE0) == 0x8B206BE0) as u32;
        folded += ((w & 0xFFA003E0) == 0xB82003E0) as u32;
    }
    assert(copies == 0 && on_sp != 0 && folded != 0, "the index addresses through sp");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint32_t pick(int64_t, int32_t);\nint32_t put(int64_t, int32_t);\nint main(void) {\n  if (pick(3, 7) != 7 || pick(19, -2) != -2) return 1;\n  if (put(16, 5) != 5) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(src, drv), 0);
}

// arm64, with sibling calls: a body whose only call outside its rare blocks is right before the return of
// its result (a sibling call's shape) sets its frame up on the rare path alone: the warm path ends in the sibling call's
// `b` with no `stp x29, x30` before it. Both paths run.
@test
fn a_tail_call_leaves_the_warm_path_without_a_frame() {
    let src = M"(lir ptr 8
sym @g fn global
sym @slow fn global
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1: unlikely
  call @slow() : () -> void
  jmp b2
b2:
  v3 = call.i64 @g(v0) : (i64) -> i64
  ret v3
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(src, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), TAIL, &mut obj),
        "the arm64 object",
    );
    let mut jump = NONE;
    let mut frame = NONE;
    for x in 0..obj.len() / 4 {
        let w = word_at(&obj, x as u32 * 4, 4);
        if (w & 0xFC000000) == 0x14000000 && jump == NONE {
            jump = x as u32;
        }
        // `stp x29, x30, [sp, #imm]` or `[sp, #imm]!` of any immediate.
        if (w & 0xFF407FFF) == 0xA9007BFD && frame == NONE {
            frame = x as u32;
        }
    }
    assert(jump != NONE && (frame == NONE || jump < frame), "the warm path jumps before any frame");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t f(int64_t);\nstatic int slowed;\nvoid slow(void) { slowed = 1; }\nint64_t g(int64_t x) { return x + 3; }\nint main(void) {\n  if (f(4) != 7 || slowed) return 1;\n  if (f(0) != 3 || !slowed) return 2;\n  return 0;\n}\n";
    assert_eq(run_native_with(src, drv, TAIL), 0);
}

// More 16-byte vectors live at once than v registers (34 loads, each read by a bitcast after all of them):
// a spilled one reloads into a v register for its bitcast (`Gen::reg`), not into a general register.
@test
fn a_spilled_vector_reloads_into_a_vector_register() {
    let lir = "lir ptr 8\nsym @spilled fn global\nfn @spilled\n  sig (ptr, ptr) -> void\nb0(v0: ptr, v1: ptr):\n  v2 = load.v4i32 v0+0 align 2\n  v3 = load.v4i32 v0+16 align 2\n  v4 = load.v4i32 v0+32 align 2\n  v5 = load.v4i32 v0+48 align 2\n  v6 = load.v4i32 v0+64 align 2\n  v7 = load.v4i32 v0+80 align 2\n  v8 = load.v4i32 v0+96 align 2\n  v9 = load.v4i32 v0+112 align 2\n  v10 = load.v4i32 v0+128 align 2\n  v11 = load.v4i32 v0+144 align 2\n  v12 = load.v4i32 v0+160 align 2\n  v13 = load.v4i32 v0+176 align 2\n  v14 = load.v4i32 v0+192 align 2\n  v15 = load.v4i32 v0+208 align 2\n  v16 = load.v4i32 v0+224 align 2\n  v17 = load.v4i32 v0+240 align 2\n  v18 = load.v4i32 v0+256 align 2\n  v19 = load.v4i32 v0+272 align 2\n  v20 = load.v4i32 v0+288 align 2\n  v21 = load.v4i32 v0+304 align 2\n  v22 = load.v4i32 v0+320 align 2\n  v23 = load.v4i32 v0+336 align 2\n  v24 = load.v4i32 v0+352 align 2\n  v25 = load.v4i32 v0+368 align 2\n  v26 = load.v4i32 v0+384 align 2\n  v27 = load.v4i32 v0+400 align 2\n  v28 = load.v4i32 v0+416 align 2\n  v29 = load.v4i32 v0+432 align 2\n  v30 = load.v4i32 v0+448 align 2\n  v31 = load.v4i32 v0+464 align 2\n  v32 = load.v4i32 v0+480 align 2\n  v33 = load.v4i32 v0+496 align 2\n  v34 = load.v4i32 v0+512 align 2\n  v35 = load.v4i32 v0+528 align 2\n  v36 = bitcast.v8i16 v2\n  v37 = bitcast.v8i16 v3\n  v38 = bitcast.v8i16 v4\n  v39 = bitcast.v8i16 v5\n  v40 = bitcast.v8i16 v6\n  v41 = bitcast.v8i16 v7\n  v42 = bitcast.v8i16 v8\n  v43 = bitcast.v8i16 v9\n  v44 = bitcast.v8i16 v10\n  v45 = bitcast.v8i16 v11\n  v46 = bitcast.v8i16 v12\n  v47 = bitcast.v8i16 v13\n  v48 = bitcast.v8i16 v14\n  v49 = bitcast.v8i16 v15\n  v50 = bitcast.v8i16 v16\n  v51 = bitcast.v8i16 v17\n  v52 = bitcast.v8i16 v18\n  v53 = bitcast.v8i16 v19\n  v54 = bitcast.v8i16 v20\n  v55 = bitcast.v8i16 v21\n  v56 = bitcast.v8i16 v22\n  v57 = bitcast.v8i16 v23\n  v58 = bitcast.v8i16 v24\n  v59 = bitcast.v8i16 v25\n  v60 = bitcast.v8i16 v26\n  v61 = bitcast.v8i16 v27\n  v62 = bitcast.v8i16 v28\n  v63 = bitcast.v8i16 v29\n  v64 = bitcast.v8i16 v30\n  v65 = bitcast.v8i16 v31\n  v66 = bitcast.v8i16 v32\n  v67 = bitcast.v8i16 v33\n  v68 = bitcast.v8i16 v34\n  v69 = bitcast.v8i16 v35\n  v70 = add.v8i16 v36, v37\n  v71 = add.v8i16 v70, v38\n  v72 = add.v8i16 v71, v39\n  v73 = add.v8i16 v72, v40\n  v74 = add.v8i16 v73, v41\n  v75 = add.v8i16 v74, v42\n  v76 = add.v8i16 v75, v43\n  v77 = add.v8i16 v76, v44\n  v78 = add.v8i16 v77, v45\n  v79 = add.v8i16 v78, v46\n  v80 = add.v8i16 v79, v47\n  v81 = add.v8i16 v80, v48\n  v82 = add.v8i16 v81, v49\n  v83 = add.v8i16 v82, v50\n  v84 = add.v8i16 v83, v51\n  v85 = add.v8i16 v84, v52\n  v86 = add.v8i16 v85, v53\n  v87 = add.v8i16 v86, v54\n  v88 = add.v8i16 v87, v55\n  v89 = add.v8i16 v88, v56\n  v90 = add.v8i16 v89, v57\n  v91 = add.v8i16 v90, v58\n  v92 = add.v8i16 v91, v59\n  v93 = add.v8i16 v92, v60\n  v94 = add.v8i16 v93, v61\n  v95 = add.v8i16 v94, v62\n  v96 = add.v8i16 v95, v63\n  v97 = add.v8i16 v96, v64\n  v98 = add.v8i16 v97, v65\n  v99 = add.v8i16 v98, v66\n  v100 = add.v8i16 v99, v67\n  v101 = add.v8i16 v100, v68\n  v102 = add.v8i16 v101, v69\n  store v102, v1 align 1\n  ret\n";
    let drv = "#include <stdint.h>\nvoid spilled(const int32_t *, int16_t *);\nint main(void) {\n  int32_t a[136];\n  int16_t got[8], want[8] = {0};\n  for (int k = 0; k < 136; k++) a[k] = k * 2654435761u;\n  for (int k = 0; k < 34; k++) for (int j = 0; j < 8; j++) want[j] = (int16_t)(want[j] + ((const int16_t *)&a[4 * k])[j]);\n  spilled(a, got);\n  for (int j = 0; j < 8; j++) if (got[j] != want[j]) return 1 + j;\n  return 0;\n}\n";
    // The other generators compile it too (the object alone).
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    obj.clear();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
}

// x86-64 with AVX: a bit cast of a 32-byte vector whose operand stays live copies all 32 bytes
// (`vmovaps ymm`, VEX.256 0F 28), not the low 16 of the legacy `movaps` (0F 28, a register ModRM), which
// left the upper lanes of `x | y` stale in `x == y ? x | y : y` (std's `f32::minimum`).
@test
fn a_bit_cast_of_a_32_byte_vector_copies_every_lane() {
    let lir = M"(lir ptr 8
sym @eqor fn global
fn @eqor
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8f32 v0 align 2
  v3 = load.v8f32 v1 align 2
  v4 = bitcast.v8i32 v2
  v5 = bitcast.v8i32 v3
  v6 = or.v8i32 v4, v5
  v7 = bitcast.v8f32 v6
  v8 = vcmp.oeq.v8i32 v2, v3
  v9 = vsel.v8f32 v8, v7, v3
  store v9, v0 align 2
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), WIDE, &mut obj),
        "the object",
    );
    let mut legacy = false;
    for at in 0..obj.len() - 3 {
        legacy = legacy || obj[at] == 0x0F && obj[at + 1] == 0x28 && obj[at + 2] >= 0xC0;
    }
    assert(!legacy, "no 16-byte register copy");
}

// Whether `obj` holds a 4-byte little-endian word `w` with `w & mask == want`.
const fn holds_word(obj: &Vector<u8>, mask: u32, want: u32) bool {
    let mut k: usize = 0;
    while k + 4 <= obj.len() {
        let w = obj[k] as u32 | obj[k + 1] as u32 << 8 | obj[k + 2] as u32 << 16 | obj[k + 3] as u32 << 24;
        if (w & mask) == want {
            return true;
        }
        k += 4;
    }
    return false;
}

// The lanes of two vectors in a row from a lane of the first (`lv::lane_slide`, a recurrence's vectors): in
// registers, arm64's EXT (of 16 and of 8 bytes, no lane load or store), x86-64's PSLLDQ, PSRLDQ and POR
// (PALIGNR with SSE4.1); each lane as the driver computes it.
@test
fn vectors_in_a_row_from_a_lane_slide_in_registers() {
    let lir = M"(lir ptr 8
sym @slide fn global
fn @slide
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4i32 v1 align 2
  v4 = load.v4i32 v2 align 2
  v5 = vop.shuffle.v4i32 (v3, v4) lanes [3, 4, 5, 6]
  store v5, v0 align 2
  v6 = load.v8i16 v1 align 1
  v7 = load.v8i16 v2 align 1
  v8 = vop.shuffle.v8i16 (v6, v7) lanes [1, 2, 3, 4, 5, 6, 7, 8]
  store v8, v0+16 align 1
  v9 = load.v2i32 v1 align 2
  v10 = load.v2i32 v2 align 2
  v11 = vop.shuffle.v2i32 (v9, v10) lanes [1, 2]
  store v11, v0+32 align 2
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid slide(uint8_t *, const uint8_t *, const uint8_t *);\nint main(void) {\n  uint8_t a[16], b[16], out[40], want[40];\n  for (int k = 0; k < 16; k++) { a[k] = (uint8_t)(k + 1); b[k] = (uint8_t)(101 + k); }\n  uint8_t ab[32];\n  memcpy(ab, a, 16); memcpy(ab + 16, b, 16);\n  memcpy(want, ab + 12, 16);\n  memcpy(want + 16, ab + 2, 16);\n  uint8_t c[16];\n  memcpy(c, a, 8); memcpy(c + 8, b, 8);\n  memcpy(want + 32, c + 4, 8);\n  slide(out, a, b);\n  for (int k = 0; k < 40; k++) if (out[k] != want[k]) return 1 + k;\n  return 0;\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // EXT Vd.16B, Vn.16B, Vm.16B, #12 and Vd.8B, .., #4.
    assert(holds_word(&obj, 0xFFE0FC00, 0x6E006000) && holds_word(&obj, 0xFFE0FC00, 0x2E002000), "EXT");
    obj.clear();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    // The byte shifts (0F 73) and POR (0F EB).
    let shift: [u8; 2] = [0x0F, 0x73];
    let por: [u8; 2] = [0x0F, 0xEB];
    assert(holds(&obj, shift[0..2]) && holds(&obj, por[0..2]), "PSRLDQ, PSLLDQ, POR");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
}

// Shuffles of three vectors by constant lanes (`lir::loops`' groups of every third element) and of two
// beyond a slide or a reversal: in registers, arm64's TBL and TBX of index tables, x86-64's PSHUFB and POR,
// wasm32's two `i8x16.shuffle`; each lane as the driver computes it.
@test
fn shuffles_of_three_vectors_in_registers() {
    let lir = M"(lir ptr 8
sym @perm fn global
fn @perm
  sig (ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.v16i8 v1 align 0
  v5 = load.v16i8 v2 align 0
  v6 = load.v16i8 v3 align 0
  v7 = vop.shuffle.v16i8 (v4, v5, v6) lanes [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45]
  store v7, v0 align 0
  v8 = vop.shuffle.v16i8 (v4, v5, v6) lanes [21, 37, 6, 22, 38, 7, 23, 39, 8, 24, 40, 9, 25, 41, 10, 26]
  store v8, v0+16 align 0
  v9 = load.v4i32 v1 align 0
  v10 = load.v4i32 v2 align 0
  v11 = load.v4i32 v3 align 0
  v12 = vop.shuffle.v4i32 (v9, v10, v11) lanes [1, 4, 7, 10]
  store v12, v0+32 align 0
  v13 = load.v8i8 v1 align 0
  v14 = load.v8i8 v2 align 0
  v15 = load.v8i8 v3 align 0
  v16 = vop.shuffle.v8i8 (v13, v14, v15) lanes [2, 5, 8, 11, 14, 17, 20, 23]
  store v16, v0+48 align 0
  v17 = load.v8i16 v1 align 0
  v18 = load.v8i16 v2 align 0
  v19 = vop.shuffle.v8i16 (v17, v18) lanes [0, 8, 1, 9, 2, 10, 3, 11]
  store v19, v0+56 align 0
  ret
)";
    let drv = M"(#include <stdint.h>
void perm(uint8_t *, const uint8_t *, const uint8_t *, const uint8_t *);
/* Lane k of `want + at` is lane idx[k] of the vectors of `nb` bytes at a, b and c in a row. */
static void model(uint8_t *want, int at, const uint8_t *const v[3], int nb, int eb, const int *idx, int cnt) {
  int n = nb / eb;
  for (int k = 0; k < cnt; k++) for (int y = 0; y < eb; y++) want[at + k * eb + y] = v[idx[k] / n][idx[k] % n * eb + y];
}
int main(void) {
  uint8_t a[16], b[16], c[16], out[72], want[72];
  for (int k = 0; k < 16; k++) { a[k] = (uint8_t)(k + 1); b[k] = (uint8_t)(101 + k); c[k] = (uint8_t)(201 + k); }
  const uint8_t *const v[3] = {a, b, c};
  static const int e3[16] = {0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45};
  static const int z1[16] = {21, 37, 6, 22, 38, 7, 23, 39, 8, 24, 40, 9, 25, 41, 10, 26};
  static const int w4[4] = {1, 4, 7, 10};
  static const int b8[8] = {2, 5, 8, 11, 14, 17, 20, 23};
  static const int t2[8] = {0, 8, 1, 9, 2, 10, 3, 11};
  model(want, 0, v, 16, 1, e3, 16);
  model(want, 16, v, 16, 1, z1, 16);
  model(want, 32, v, 16, 4, w4, 4);
  model(want, 48, v, 8, 1, b8, 8);
  model(want, 56, v, 16, 2, t2, 8);
  perm(out, a, b, c);
  for (int k = 0; k < 72; k++) if (out[k] != want[k]) return 1 + k;
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // TBL Vd.16B, {Vn.16B}, Vm.16B and TBX of 16 and of 8 bytes.
    assert(holds_word(&obj, 0xFFE0FC00, 0x4E000000) && holds_word(&obj, 0xFFE0FC00, 0x4E001000), "TBL, TBX");
    assert(holds_word(&obj, 0xFFE0FC00, 0x0E001000), "TBX of 8 bytes");
    obj.clear();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    // PSHUFB (66 0F 38 00) and POR (0F EB).
    let pshufb: [u8; 3] = [0x0F, 0x38, 0x00];
    let por: [u8; 2] = [0x0F, 0xEB];
    assert(holds(&obj, pshufb[0..3]) && holds(&obj, por[0..2]), "PSHUFB, POR");
    obj.clear();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // `i8x16.shuffle` (FD 0D), no lane loads: `i8x16.extract_lane_u` (FD 16) absent.
    let shuf: [u8; 2] = [0xFD, 0x0D];
    let ext: [u8; 2] = [0xFD, 0x16];
    assert(holds(&obj, shuf[0..2]) && !holds(&obj, ext[0..2]), "i8x16.shuffle");
    assert_eq(run_wasm(lir, drv), 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
}

// A loop's sum (`h = (h ^ a[k]) * K`, the parameter's register shared by its chain, `step_chain`) read past
// the loop, beside more values kept across calls than registers: the chain's last value has its own register
// or slot there, not the parameter's caller-saved one that a call's arguments write (x86-64).
@test
fn a_step_chain_read_past_its_loop_keeps_its_value() {
    let lir = "lir ptr 8\nsym @chain fn global\nsym @g fn global noinline\nfn @g\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 3\n  v3 = mul.i64 v0, v2\n  v4 = add.i64 v3, v1\n  ret v4\nfn @chain\n  sig (ptr, i64, i64) -> i64\nb0(v0: ptr, v1: i64, v2: i64):\n  v3 = iconst.i64 0\n  v4 = iconst.i64 1\n  v5 = iconst.i64 1099511628211\n  v6 = iconst.i64 50\n  v7 = iconst.i64 3\n  v8 = mul.i64 v2, v7\n  v9 = iconst.i64 5\n  v10 = mul.i64 v2, v9\n  v11 = iconst.i64 7\n  v12 = mul.i64 v2, v11\n  v13 = iconst.i64 9\n  v14 = mul.i64 v2, v13\n  v15 = iconst.i64 11\n  v16 = mul.i64 v2, v15\n  v17 = iconst.i64 13\n  v18 = mul.i64 v2, v17\n  v19 = iconst.i64 15\n  v20 = mul.i64 v2, v19\n  v21 = iconst.i64 17\n  v22 = mul.i64 v2, v21\n  v23 = iconst.i64 19\n  v24 = mul.i64 v2, v23\n  v25 = iconst.i64 21\n  v26 = mul.i64 v2, v25\n  v27 = iconst.i64 23\n  v28 = mul.i64 v2, v27\n  v29 = iconst.i64 25\n  v30 = mul.i64 v2, v29\n  jmp b1(v2, v3, v3, v3, v3, v3, v3, v3, v3, v3, v3)\nb1(v31: i64, v32: i64, v33: i64, v34: i64, v35: i64, v36: i64, v37: i64, v38: i64, v39: i64, v40: i64, v41: i64):\n  v42 = icmp.uge v32, v1\n  br v42, b4, b2\nb2:\n  v43 = ptradd v0, v32 * 8\n  v44 = load.i64 v43 align 3\n  v45 = xor.i64 v31, v44\n  v46 = mul.i64 v45, v5\n  v47 = add.i64 v34, v8\n  v48 = add.i64 v35, v10\n  v49 = add.i64 v36, v12\n  v50 = add.i64 v37, v14\n  v51 = add.i64 v38, v16\n  v52 = add.i64 v39, v18\n  v53 = add.i64 v40, v20\n  v54 = add.i64 v41, v22\n  v55 = add.i64 v32, v4\n  v56 = icmp.ult v55, v6\n  br v56, b1(v46, v55, v33, v47, v48, v49, v50, v51, v52, v53, v54), b3\nb3:\n  v57 = call.i64 @g(v1, v2) : (i64, i64) -> i64\n  v58 = xor.i64 v57, v8\n  v59 = xor.i64 v58, v10\n  v60 = xor.i64 v59, v12\n  v61 = xor.i64 v60, v14\n  v62 = xor.i64 v61, v16\n  v63 = xor.i64 v62, v18\n  v64 = xor.i64 v63, v20\n  v65 = xor.i64 v64, v22\n  v66 = xor.i64 v65, v24\n  v67 = xor.i64 v66, v26\n  v68 = xor.i64 v67, v28\n  v69 = xor.i64 v68, v30\n  v70 = call.i64 @g(v69, v46) : (i64, i64) -> i64\n  v71 = add.i64 v70, v8\n  v72 = add.i64 v71, v10\n  v73 = add.i64 v72, v12\n  v74 = add.i64 v73, v14\n  v75 = add.i64 v74, v16\n  v76 = add.i64 v75, v18\n  v77 = add.i64 v76, v20\n  v78 = add.i64 v77, v22\n  v79 = add.i64 v78, v24\n  v80 = add.i64 v79, v26\n  v81 = add.i64 v80, v28\n  v82 = add.i64 v81, v30\n  v83 = xor.i64 v82, v46\n  v84 = add.i64 v83, v55\n  v85 = xor.i64 v84, v47\n  v86 = xor.i64 v85, v48\n  v87 = xor.i64 v86, v49\n  v88 = xor.i64 v87, v50\n  v89 = xor.i64 v88, v51\n  v90 = xor.i64 v89, v52\n  v91 = xor.i64 v90, v53\n  v92 = xor.i64 v91, v54\n  ret v92\nb4:\n  v93 = iconst.i64 -1\n  ret v93\n";
    let drv = "#include <stdint.h>\nint64_t chain(const uint64_t *, int64_t, int64_t);\nstatic uint64_t model(const uint64_t *a, uint64_t len, uint64_t s) {\n  uint64_t p[12]; p[0] = s * 3ULL; p[1] = s * 5ULL; p[2] = s * 7ULL; p[3] = s * 9ULL; p[4] = s * 11ULL; p[5] = s * 13ULL; p[6] = s * 15ULL; p[7] = s * 17ULL; p[8] = s * 19ULL; p[9] = s * 21ULL; p[10] = s * 23ULL; p[11] = s * 25ULL;\n  uint64_t h = s, q = 0, sa[8] = {0};\n  for (uint64_t k = 0; k < 50; k++) { if (k >= len) return (uint64_t)-1; h = (h ^ a[k]) * 1099511628211ULL; for (int j = 0; j < 8; j++) sa[j] += p[j % 12]; }\n  q = 50;\n  uint64_t x = len * 3 + s;\n  for (int k = 0; k < 12; k++) x ^= p[k];\n  uint64_t y = x * 3 + h;\n  for (int k = 0; k < 12; k++) y += p[k];\n  uint64_t r = (y ^ h) + q;\n  for (int j = 0; j < 8; j++) r ^= sa[j];\n  return r;\n}\nint main(void) {\n  uint64_t a[64];\n  for (int k = 0; k < 64; k++) a[k] = (uint64_t)k * 2654435761u;\n  for (int64_t s = 0; s < 4; s++) if ((uint64_t)chain(a, 64, s) != model(a, 64, s)) return 1 + (int)s;\n  return 0;\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
}

// Whether `obj` holds a 256-bit VEX instruction of map 0F3A with prefix 66 (C4, map 3, L 1, pp 01), opcode
// `op`, of registers (ModRM mod 3) and immediate `imm`.
const fn holds_vex3(obj: &Vector<u8>, op: u8, imm: u8) bool {
    for i in 0..obj.len() - 5 {
        if obj[i] == 0xC4 && (obj[i + 1] & 0x1F) == 3 && (obj[i + 2] & 0x07) == 0x05 && obj[i + 3] == op && obj[i + 4] >= 0xC0 && obj[i + 5] == imm {
            return true;
        }
    }
    return false;
}

// The lanes of two 32-byte vectors in a row (`lv::lane_slide`) stay in ymm registers under AVX2: VPERM2I128
// puts the first's high half below the second's low half, VPALIGNR takes each half's bytes from those and
// the first's (from byte 6 or 16) or the second's (from byte 28).
@test
fn vectors_in_a_row_from_a_32_byte_lane_slide_in_registers() {
    let lir = M"(lir ptr 8
sym @slide fn global
fn @slide
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v8i32 v1 align 2
  v4 = load.v8i32 v2 align 2
  v5 = vop.shuffle.v8i32 (v3, v4) lanes [7, 8, 9, 10, 11, 12, 13, 14]
  store v5, v0 align 2
  v6 = vop.shuffle.v8i32 (v3, v4) lanes [4, 5, 6, 7, 8, 9, 10, 11]
  store v6, v0+32 align 2
  v7 = load.v16i16 v1 align 1
  v8 = load.v16i16 v2 align 1
  v9 = vop.shuffle.v16i16 (v7, v8) lanes [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
  store v9, v0+64 align 1
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid slide(uint8_t *, const uint8_t *, const uint8_t *);\nint main(void) {\n  uint8_t a[32], b[32], ab[64], out[96], want[96];\n  for (int k = 0; k < 32; k++) { a[k] = (uint8_t)(k + 1); b[k] = (uint8_t)(101 + k); }\n  memcpy(ab, a, 32); memcpy(ab + 32, b, 32);\n  memcpy(want, ab + 28, 32);\n  memcpy(want + 32, ab + 16, 32);\n  memcpy(want + 64, ab + 6, 32);\n  slide(out, a, b);\n  for (int k = 0; k < 96; k++) if (out[k] != want[k]) return 1 + k;\n  return 0;\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), WIDE, &mut obj),
        "the x86-64 object",
    );
    assert(holds_vex3(&obj, 0x46, 0x21), "VPERM2I128");
    assert(holds_vex3(&obj, 0x0F, 12) && holds_vex3(&obj, 0x0F, 16) && holds_vex3(&obj, 0x0F, 6), "VPALIGNR");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_wide(lir, drv), 0);
}

// A branch to a block whose parameters share registers with a loop's (`b4` passes them back to `b1`, `b2`
// passes it `v8`) moves before the branch only when the other path reads none of those registers: the
// other path of `b3` (`b5`, laid out after `b4`) reads the loop's `v8`, so the move of 1 into `v15` waits
// for the branch (`early_moves`).
@test
fn moves_into_a_merge_keep_the_other_paths_values() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 5
  v4 = iconst.i64 7
  v5 = iconst.i64 3
  jmp b1(v1, v1, v4)
b1(v6: i64, v7: i64, v8: i64):
  v9 = icmp.ult v6, v0
  br v9, b2, b6
b2:
  v10 = and.i64 v6, v5
  v11 = icmp.ne v10, v5
  br v11, b3, b4(v7, v8)
b3:
  v12 = and.i64 v6, v2
  v13 = icmp.eq v12, v1
  br v13, b5, b4(v7, v2)
b4(v14: i64, v15: i64):
  v16 = add.i64 v6, v2
  jmp b1(v16, v14, v15)
b5:
  v17 = mul.i64 v7, v3
  v18 = add.i64 v17, v8
  v19 = add.i64 v6, v2
  jmp b1(v19, v18, v8)
b6:
  v20 = mul.i64 v7, v3
  v21 = add.i64 v20, v8
  ret v21
)";
    let drv = "#include <stdint.h>\nint64_t f(int64_t);\nstatic int64_t g(int64_t n) {\n  int64_t x = 0, y = 7;\n  for (int64_t i = 0; i < n; i++) {\n    if ((i & 3) == 3) { } else if (i & 1) { y = 1; } else { x = x * 5 + y; }\n  }\n  return x * 5 + y;\n}\nint main(void) {\n  for (int64_t n = 0; n < 40; n++) if (f(n) != g(n)) return 1 + (int)n;\n  return 0;\n}\n";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
}

// Four values in caller-saved registers live past a call in a rare block: arm64 saves them around it
// two per `stp` and brings them back two per `ldp`, from the stack pointer when the offsets fit 7 bits
// (`near`), else from x17 set to the run of saved bytes (`far`, whose 4096-byte slot lies below it).
@test
fn a_rare_calls_saved_registers_go_in_pairs() {
    let mut lir = String::from(
        "lir ptr 8\nsym @bump fn global noinline\nsym @fill fn global noinline\nsym @near fn global\nsym @far fn global\nfn @bump\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 1\n  v2 = add.i64 v0, v1\n  ret v2\nfn @fill\n  sig (ptr) -> void\nb0(v0: ptr):\n  v1 = iconst.i64 9\n  store v1, v0 align 3\n  ret\n",
    );
    for f in 0..2u32 {
        let far = f == 1;
        if far {
            lir.push_str("fn @far\n  sig (ptr, i64) -> i64\n  slot s0 size 4096 align 3\n");
        } else {
            lir.push_str("fn @near\n  sig (ptr, i64) -> i64\n");
        }
        lir.push_str(
            "b0(v0: ptr, v1: i64):\n  v2 = load.i64 v0 align 3\n  v3 = load.i64 v0+8 align 3\n  v4 = load.i64 v0+16 align 3\n  v5 = load.i64 v0+24 align 3\n  v6 = iconst.i64 0\n  v7 = icmp.eq v1, v6\n  br v7, b1, b2(v1)\nb1: unlikely\n",
        );
        if far {
            lir.push_str("  v8 = slotaddr s0\n  call @fill(v8) : (ptr) -> void\n  v9 = load.i64 v8 align 3\n");
        } else {
            lir.push_str("  v8 = iconst.i64 8\n  v9 = call.i64 @bump(v8) : (i64) -> i64\n");
        }
        lir.push_str(
            "  jmp b2(v9)\nb2(v10: i64):\n  v11 = add.i64 v2, v3\n  v12 = add.i64 v11, v4\n  v13 = add.i64 v12, v5\n  v14 = add.i64 v13, v10\n  ret v14\n",
        );
    }
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    assert(
        object_of(&lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Linux x86-64 object",
    );
    assert(object_of(&lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    // `stp xa, xb, [sp, #off]` and `ldp` of x0..x15: two pairs in `near`.
    assert_eq(elf_text_count(&obj, 0xFFC043F0, 0xA90003E0), 2);
    assert_eq(elf_text_count(&obj, 0xFFC043F0, 0xA94003E0), 2);
    // The same from x17: two pairs in `far`.
    assert_eq(elf_text_count(&obj, 0xFFC043F0, 0xA9000220), 2);
    assert_eq(elf_text_count(&obj, 0xFFC043F0, 0xA9400220), 2);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t near(const int64_t *, int64_t);\nint64_t far(const int64_t *, int64_t);\nint main(void) {\n  int64_t a[4] = {1, 20, 300, 4000};\n  if (near(a, 5) != 4326) return 1;\n  if (near(a, 0) != 4330) return 2;\n  if (far(a, 5) != 4326) return 3;\n  if (far(a, 0) != 4330) return 4;\n  return 0;\n}\n";
    assert_eq(run_native(&lir, drv), 0);
}

// A call in a rare block saves the caller-saved registers whose values a path from it reads, not the
// ones their ranges alone keep there: `b1` joins `b3`, which lies inside the ranges of `v5` and `v6`
// (`b4`, laid out after it, reads them), so both are in registers at the call; no path from `b1` reads
// them. It stores through `v0` after the call. arm64 saves that one register, so no pair.
@test
fn a_rare_call_saves_only_the_values_read_after_it() {
    let lir = M"(lir ptr 8
sym @bump fn global noinline
sym @pick fn global
fn @bump
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = add.i64 v0, v1
  ret v2
fn @pick
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = load.i64 v0 align 3
  v4 = load.i64 v0+8 align 3
  v5 = load.i64 v0+16 align 3
  v6 = load.i64 v0+24 align 3
  v7 = iconst.i64 0
  v8 = icmp.eq v1, v7
  br v8, b2, b1
b1: unlikely
  v9 = iconst.i64 8
  v10 = call.i64 @bump(v9) : (i64) -> i64
  store v10, v0 align 3
  jmp b3
b2:
  v11 = add.i64 v3, v4
  store v11, v0 align 3
  v12 = icmp.ne v2, v7
  br v12, b4, b3
b3:
  v13 = iconst.i64 1
  ret v13
b4:
  v14 = add.i64 v5, v6
  ret v14
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Linux x86-64 object",
    );
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the Linux arm64 object",
    );
    // `stp xa, xb, [sp, #off]` and `ldp` of x0..x15: none. `str xa, [sp, #off]` and `ldr`: one each.
    assert_eq(elf_text_count(&obj, 0xFFC043F0, 0xA90003E0), 0);
    assert_eq(elf_text_count(&obj, 0xFFC043F0, 0xA94003E0), 0);
    assert_eq(elf_text_count(&obj, 0xFFC003F0, 0xF90003E0), 1);
    assert_eq(elf_text_count(&obj, 0xFFC003F0, 0xF94003E0), 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t pick(int64_t *, int64_t, int64_t);\nint main(void) {\n  int64_t a[4] = {1, 20, 300, 4000};\n  int64_t r = pick(a, 0, 0);\n  if (r != 1 || a[0] != 21) return 1;\n  a[0] = 1;\n  r = pick(a, 0, 1);\n  if (r != 4300 || a[0] != 21) return 2;\n  a[0] = 1;\n  r = pick(a, 1, 1);\n  return !(r == 1 && a[0] == 9);\n}\n";
    assert_eq(run_native(lir, drv), 0);
}
// A 256-bit value in a vector scratch home that lives across a call in a rare block is saved around the
// call whole: a save of its low 16 bytes alone loses lanes 4 to 7. Under Microsoft x64 a callee-saved
// home of it is saved too (the callee keeps only its low 16 bytes): a `vmovdqu` of a ymm register to the
// stack and back (VEX C5, L=1 F3 0F 7F and 6F, an rsp-based address).
@test
fn a_rare_call_saves_a_256_bit_value_whole() {
    let lir = M"(lir ptr 8
sym @bump fn global noinline
sym @twice fn global
sym @twice_always fn global
fn @bump
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = add.i64 v0, v1
  ret v2
fn @twice
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = load.v8f32 v0 align 2
  v3 = iconst.i64 0
  v4 = icmp.ne v1, v3
  br v4, b1, b2
b1: unlikely
  v5 = call.i64 @bump(v1) : (i64) -> i64
  store v5, v0+32 align 3
  jmp b2
b2:
  v6 = fadd.v8f32 v2, v2
  store v6, v0 align 2
  ret
fn @twice_always
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = load.v8f32 v0 align 2
  v3 = call.i64 @bump(v1) : (i64) -> i64
  store v3, v0+32 align 3
  v4 = fadd.v8f32 v2, v2
  store v4, v0 align 2
  ret
)";
    let mut wo = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), WIDE, &mut wo),
        "the Microsoft x64 object",
    );
    let mut saves = 0u32;
    let mut loads = 0u32;
    for at in 0..wo.len() - 4 {
        let ymm = wo[at] == 0xC5 && (wo[at + 1] & 0x7F) == 0x7E && (wo[at + 3] & 0xC7) != 0xC4 && (wo[at + 3] & 7) == 4 && wo[at + 4] == 0x24;
        saves += (ymm && wo[at + 2] == 0x7F) as u32;
        loads += (ymm && wo[at + 2] == 0x6F) as u32;
    }
    assert(saves >= 1 && loads >= 1, "the ymm home saved whole");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nstruct s { float l[8]; int64_t n; };\nvoid twice(struct s *, int64_t);\nvoid twice_always(struct s *, int64_t);\nint main(void) {\n  struct s v;\n  for (int i = 0; i < 8; i++) v.l[i] = (float)(i + 1);\n  v.n = 0;\n  twice(&v, 5);\n  if (v.n != 6) return 1;\n  for (int i = 0; i < 8; i++) if (v.l[i] != (float)(2 * (i + 1))) return 2 + i;\n  twice_always(&v, 9);\n  if (v.n != 10) return 10;\n  for (int i = 0; i < 8; i++) if (v.l[i] != (float)(4 * (i + 1))) return 11 + i;\n  return 0;\n}\n";
    assert_eq(run_wide(lir, drv), 0);
}

// A 64-bit extension of a 32-bit value that only comparisons with a register and address sums read takes
// no register of its own (`lv::FOLD_XUSE`): arm64 compares and adds the narrow register extended (`cmp
// x, w, uxtw`, `add x, x, w, uxtw #2`), and a load that takes the sum extends its index. `at` bounds an
// index and reads the element; `bump` reads it, adds 1 and writes it back, so its address is a value.
@test
fn an_extended_index_a_bound_compares_takes_no_copy() {
    let lir = M"(lir ptr 8
sym @at fn global
sym @bump fn global
fn @at
  sig (ptr, i32, i64) -> i32
b0(v0: ptr, v1: i32, v2: i64):
  v3 = zext.i64 v1
  v4 = icmp.ult v3, v2
  br v4, b1, b2
b1:
  v5 = ptradd v0, v3 * 4
  v6 = load.i32 v5 align 2
  ret v6
b2:
  v7 = iconst.i32 0
  ret v7
fn @bump
  sig (ptr, i32, i64) -> i32
b0(v0: ptr, v1: i32, v2: i64):
  v3 = zext.i64 v1
  v4 = icmp.ult v3, v2
  br v4, b1, b2
b1:
  v5 = ptradd v0, v3 * 4
  v6 = load.i32 v5 align 2
  v7 = iconst.i32 1
  v8 = add.i32 v6, v7
  store v8, v5 align 2
  ret v8
b2:
  v9 = iconst.i32 0
  ret v9
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Linux x86-64 object",
    );
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the Linux arm64 object",
    );
    // `cmp xn, wm, uxtw` in both; `ldr wt, [xn, wm, uxtw #2]` in `at`; `add xd, xn, wm, uxtw #2` in `bump`.
    assert_eq(elf_text_count(&obj, 0xFFE0FC1F, 0xEB20401F), 2);
    assert_eq(elf_text_count(&obj, 0xFFE0FC00, 0xB8605800), 1);
    assert_eq(elf_text_count(&obj, 0xFFE0FC00, 0x8B204800), 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint32_t at(const int32_t *, uint32_t, int64_t);\nint32_t bump(int32_t *, uint32_t, int64_t);\nint main(void) {\n  int32_t a[4] = {10, 20, 30, 40};\n  if (at(a, 2, 4) != 30 || at(a, 3, 4) != 40 || at(a, 4, 4) != 0 || at(a, 0xFFFFFFFFu, 4) != 0) return 1;\n  if (bump(a, 1, 4) != 21 || a[1] != 21 || bump(a, 7, 4) != 0 || a[3] != 40) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A branch whose taken edge enters the block that follows, its moves made before the branch, falls into
// that block: the other edge alone branches, and no jump follows the branch. `sums`' entry passes the
// loop its first index and a sum of 0, or leaves when the index is past the bound; the loop's exit is
// the same block, laid out after the loop.
@test
fn a_branch_into_the_next_block_after_its_moves_falls_through() {
    let lir = M"(lir ptr 8
sym @sums fn global
fn @sums
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = icmp.ult v1, v2
  br v5, b1(v1, v3), b2
b1(v6: i64, v7: i64):
  v8 = add.i64 v7, v6
  store v8, v0 align 3
  v9 = add.i64 v6, v4
  v10 = icmp.ult v9, v2
  br v10, b1(v9, v8), b2
b2:
  ret v2
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Linux x86-64 object",
    );
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the Linux arm64 object",
    );
    // No `b`.
    assert_eq(elf_text_count(&obj, 0xFC000000, 0x14000000), 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t sums(int64_t *, int64_t, int64_t);\nint main(void) {\n  int64_t out = -1;\n  if (sums(&out, 5, 4) != 4 || out != -1) return 1;\n  if (sums(&out, 0, 4) != 4 || out != 6) return 2;\n  if (sums(&out, 3, 5) != 5 || out != 7) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A block the layout puts after the block it jumps to (`b5`, after the return's block `b6`) reads a value
// that is live into that block (the result's pointer, which the return gives back), and is not rare: the
// value's range runs to the later block's end (`Live::rare_entries`, for every such edge), so it keeps
// its register to the jump. `@scaled` returns what the C driver expects on each path; it compiles for
// every native target.
@test
fn a_value_read_in_a_block_laid_out_after_its_successor_lives_to_the_jump() {
    let lir = M"(lir ptr 8
sym @scaled fn global
fn @scaled
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i8, 17 i8, 18 i8, 19 i8, 20 i8]
  sig (l0, i32) -> l0
b0(v0: ptr, v1: i32, v2: ptr):
  v3 = iconst.i8 1
  v4 = iconst.i8 0
  v5 = iconst.i64 0
  v6 = iconst.i64 24
  v7 = load.i8 v0+16 align 0
  v8 = icmp.ne v7, v3
  br v8, b2(v8), b1
b1:
  v9 = load.i8 v0+20 align 0 bool
  jmp b2(v9)
b2(v10: i8):
  br v10, b5, b3
b3:
  v11 = load.i8 v0+18 align 0
  v12 = zext.i32 v11
  v13 = icmp.ult v12, v1
  br v13, b4(v12), b4(v1)
b4(v14: i32):
  v15 = trunc.i8 v14
  store v3, v2+16 align 0
  v16 = load.i8 v0+17 align 0
  store v16, v2+17 align 0
  store v15, v2+18 align 0
  store v4, v2+19 align 0
  store v5, v2 align 3
  store v5, v2+8 align 3
  store v4, v2+20 align 0
  jmp b6
b5:
  memcpy.overlap v2, v0, v6
  jmp b6
b6:
  ret
)";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("macos", false), a64, 0, &mut obj), "the macOS arm64 object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
typedef struct { int64_t lo, hi; uint8_t st, deg, m, rng, tog; } P;
P scaled(P, uint32_t);
int main(void) {
  P a = {3, 4, 1, 2, 9, 1, 0}, b = {3, 4, 2, 2, 9, 1, 0}, c = {3, 4, 1, 2, 9, 1, 1};
  P r = scaled(a, 5);
  if (r.st != 1 || r.deg != 2 || r.m != 5 || r.rng != 0 || r.lo != 0 || r.hi != 0 || r.tog != 0) return 1;
  r = scaled(a, 12);
  if (r.m != 9) return 2;
  r = scaled(b, 5);
  if (r.st != 2 || r.m != 9 || r.lo != 3 || r.hi != 4 || r.rng != 1) return 3;
  r = scaled(c, 5);
  if (r.st != 1 || r.m != 9 || r.tog != 1 || r.lo != 3) return 4;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A sum of bytes that lives past its block, read by unsigned comparisons in two blocks and by an
// extension: it is extended once, in its own register at the first reader in its block, and the readers
// after take it as it is. arm64 has one `uxtb` (53001C00 under the registers); x86-64 compiles it too. It
// gives the C results.
@test
fn a_narrow_value_in_its_register_is_extended_once() {
    let lir = M"(lir ptr 8
sym @cls fn global
fn @cls
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = load.i8 v0+1 align 0
  v3 = add.i8 v1, v2
  v4 = iconst.i8 7
  v5 = icmp.ult v3, v4
  br v5, b1, b2
b1:
  v6 = iconst.i8 3
  v7 = icmp.ugt v3, v6
  br v7, b3, b2
b2:
  v8 = iconst.i64 100
  ret v8
b3:
  v9 = zext.i64 v3
  ret v9
)";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    let mut ext: u32 = 0;
    let mut at: usize = 0;
    while at + 4 <= obj.len() {
        let w = obj[at] as u32 | obj[at + 1] as u32 << 8 | obj[at + 2] as u32 << 16 | obj[at + 3] as u32 << 24;
        ext += ((w & 0xFFFFFC00) == 0x53001C00) as u32;
        at += 4;
    }
    assert_eq(ext, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t cls(const uint8_t *);
int main(void) {
  uint8_t a[2] = {2, 3}, b[2] = {1, 1}, c[2] = {200, 61}, d[2] = {250, 4};
  if (cls(a) != 5) return 1;
  if (cls(b) != 100) return 2;
  if (cls(c) != 5) return 3;
  if (cls(d) != 100) return 4;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// An overflow flag that lives past its block, a call after it in that block, holds a register of the plan
// from its block's start: the sum that sets it writes that register (`seg_take` binds a flag at its
// definition), so the branch in the next block reads the flag, not what a temporary held before the call. `@chk` gives the C results; it
// compiles for every native target.
@test
fn a_flag_that_lives_across_a_call_is_set_in_its_register() {
    let lir = M"(lir ptr 8
sym @twice fn global
sym @chk fn global
fn @chk
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2, v3 = addo.s.i64 v0, v1
  v4 = call.i64 @twice(v2) : (i64) -> i64
  jmp b1
b1:
  br v3, b2, b3
b2:
  v5 = iconst.i64 -1
  ret v5
b3:
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("macos", false), a64, 0, &mut obj), "the macOS arm64 object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t chk(int64_t, int64_t);
int64_t twice(int64_t x) { volatile int64_t junk[8] = {1, 1, 1, 1, 1, 1, 1, 1}; return x * 2 + junk[3] - 1; }
int main(void) {
  if (chk(3, 4) != 14) return 1;
  if (chk(INT64_MAX, 1) != -1) return 2;
  if (chk(-5, 5) != 0) return 3;
  if (chk(INT64_MIN, -1) != -1) return 4;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// The 32-bit words of object `obj` that are `val` under `mask`: an arm64 instruction's count.
const fn a64_words(obj: &Vector<u8>, mask: u32, val: u32) u32 {
    let mut n: u32 = 0;
    let mut at: usize = 0;
    while at + 4 <= obj.len() {
        let w = obj[at] as u32 | obj[at + 1] as u32 << 8 | obj[at + 2] as u32 << 16 | obj[at + 3] as u32 << 24;
        n += ((w & mask) == val) as u32;
        at += 4;
    }
    return n;
}

// A loop that steps a pointer and sums into accumulators holds each of them in one register around the
// back edge: the step and the sum write over the value they replace (`lv::over_inst`, `lv::Live.three`).
// arm64 then steps the pointer in its last access (a post-indexed `ldp` and `ldrb`) and accumulates in
// place (`uadalp` over the accumulator): the two vector copies are the accumulators' first values.
// `@u8sum` sums bytes: 32 at a time, then one at a time; it compiles for every native target.
@test
fn a_loops_pointer_and_accumulators_keep_their_registers() {
    let lir = M"(lir ptr 8
sym @u8sum fn global
fn @u8sum
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 -32
  v3 = and.i64 v1, v2
  v4 = iconst.i64 0
  v5 = iconst.i32 0
  v6 = ptradd v0, v1 * 1
  v7 = icmp.ne v3, v4
  br v7, b1, b4(v0, v5)
b1:
  v8 = wconst.v4i32 0x0, 0x0
  v9 = ptradd v0, v3 * 1
  jmp b2(v8, v8, v0)
b2(v10: v4i32, v11: v4i32, v12: ptr):
  v13 = load.v16i8 v12 align 0
  v14 = load.v16i8 v12+16 align 0
  v15 = vsumw.v4i32 v10, v13
  v16 = vsumw.v4i32 v11, v14
  v17 = ptradd v12+32
  v18 = icmp.ult v17, v9
  br v18, b2(v15, v16, v17), b3
b3:
  v19 = add.v4i32 v15, v16
  v20 = vop.reduce_add.i32 (v19)
  jmp b4(v9, v20)
b4(v21: ptr, v22: i32):
  v23 = icmp.ult v21, v6
  br v23, b5(v21, v22), b6(v22)
b5(v24: ptr, v25: i32):
  v26 = load.i8 v24 align 0
  v27 = zext.i32 v26
  v28 = add.i32 v25, v27
  v29 = ptradd v24+1
  v30 = icmp.ult v29, v6
  br v30, b5(v29, v28), b6(v28)
b6(v31: i32):
  ret v31
)";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    // LDP post-indexed; LDRB post-indexed; ORR Vd.16B, Vn.16B, Vn.16B (a vector copy).
    let pairs = a64_words(&obj, 0xFFC00000, 0xACC00000);
    let bytes = a64_words(&obj, 0xFFE00C00, 0x38400400);
    let copies = a64_words(&obj, 0xFFE0FC00, 0x4EA01C00);
    assert_eq(pairs, 1);
    assert_eq(bytes, 1);
    assert_eq(copies, 2);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int32_t u8sum(const uint8_t *, int64_t);
int main(void) {
  static uint8_t a[1000];
  static const int64_t ns[6] = {0, 5, 32, 77, 96, 1000};
  for (int i = 0; i < 1000; i++) a[i] = (uint8_t)(i * 7 + 3);
  for (int k = 0; k < 6; k++) {
    int32_t want = 0;
    for (int64_t i = 0; i < ns[k]; i++) want += a[i];
    if (u8sum(a, ns[k]) != want) return k + 1;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Values stay in the registers they are in. `@slsum`: the parts of a slice passed in registers, which the
// entry's loads take, stay there (`lv::Live.part_in`), and nothing is stored. `@keep`: a cast of a pointer
// that ends there takes its register, though the plan held it (no other value of the plan takes it in the
// block: `lv::Live.solo`); the second load of the pair moves to the result register, which the address
// that ended there leaves without a store. `@dm`: the sum is made in the result register, which a
// parameter that ended before held. `@ix`: an indexed pointer sum that lives on takes the register of an
// operand that ends there. arm64 then copies three registers: the loop's stepped pointer, read after its
// step, and the sum into the result register (`@slsum`); the loaded word into it (`@keep`).
@test
fn values_stay_in_the_registers_they_are_in() {
    let lir = M"(lir ptr 8
sym @slsum fn global
sym @keep fn global
sym @dm fn global
sym @ix fn global
fn @slsum
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> i32
b0(v0: ptr):
  v1 = load.ptr v0 align 0
  v2 = load.i64 v0+8 align 0
  v3 = iconst.i32 0
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = icmp.eq v2, v4
  br v6, b3, b1(v1, v2, v3)
b1(v7: ptr, v8: i64, v9: i32):
  v10 = ptradd v7+4
  v11 = sub.i64 v8, v5
  v12 = load.i32 v7 align 2
  v13 = add.i32 v9, v12
  v14 = icmp.eq v11, v4
  br v14, b2(v13), b1(v10, v11, v13)
b2(v15: i32):
  ret v15
b3:
  ret v3
fn @keep
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.ptr v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = iconst.i64 0
  v5 = icmp.ne v3, v4
  br v5, b1, b2
b1:
  v6 = ptrtoint.i64 v2
  store v6, v1 align 3
  ret v3
b2:
  ret v4
fn @dm
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b2, b1
b1:
  v4 = udiv.i32 v0, v1
  v5 = urem.i32 v0, v1
  v6 = add.i32 v4, v5
  ret v6
b2:
  ret v2
fn @ix
  sig (ptr, i64) -> ptr
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 8
  jmp b1
b1:
  ret v2
)";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    // ORR Xd/Wd, zr, Xm/Wm (a register copy); STR Xt, [sp, #imm].
    let copies = a64_words(&obj, 0x7FE0FFE0, 0x2A0003E0);
    let stores = a64_words(&obj, 0xFFC003E0, 0xF90003E0);
    assert_eq(copies, 3);
    assert_eq(stores, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
struct sl { const int32_t *p; int64_t n; };
int32_t slsum(struct sl);
int64_t keep(void **, uint64_t *);
int32_t dm(uint32_t, uint32_t);
const int64_t *ix(const int64_t *, int64_t);
int main(void) {
  static const int32_t w[5] = {3, 5, 7, 11, 13};
  struct sl s = {w, 5}, e = {w, 0};
  if (slsum(s) != 39 || slsum(e) != 0) return 1;
  void *q[2] = {(void *)w, (void *)(uintptr_t)9};
  uint64_t out = 0;
  if (keep(q, &out) != 9 || out != (uint64_t)(uintptr_t)w) return 2;
  q[1] = 0;
  out = 1;
  if (keep(q, &out) != 0 || out != 1) return 3;
  if (dm(47, 5) != 11 || dm(47, 0) != 0) return 4;
  static const int64_t v[3] = {4, 0, 21};
  if (ix(v, 2) != v + 2 || ix(v + 1, 0) != v + 1) return 5;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A reference to an element of one of two tables, made on each side of a branch and read past it: the
// indexed address is made in the register of the block parameter that takes its reference, which a value
// read on both sides held before (no read of it is left on that side), and the 32-bit index is extended
// and multiplied by the element size in the one sum (arm64: `umaddl`). arm64 copies no register.
@test
fn a_reference_to_an_element_is_made_in_its_register() {
    let lir = M"(lir ptr 8
sym @elt fn global
fn @elt
  sig (ptr, i32, i32) -> i64
b0(v0: ptr, v1: i32, v2: i32):
  v3 = load.ptr v0 align 3
  v4 = zext.i64 v1
  v5 = icmp.ult v1, v2
  br v5, b1, b2
b1:
  v6 = load.ptr v3 align 3
  v7 = ptradd v6, v4 * 24
  v8 = ptradd v7 nonnull
  jmp b3(v8)
b2:
  v9 = load.ptr v3+8 align 3
  v10 = ptradd v9, v4 * 24
  v11 = ptradd v10 nonnull
  jmp b3(v11)
b3(v12: ptr):
  v13 = load.i64 v12+8 align 3
  ret v13
)";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    // ORR Xd/Wd, zr, Xm/Wm (a register copy); UMADDL.
    assert_eq(a64_words(&obj, 0x7FE0FFE0, 0x2A0003E0), 0);
    assert_eq(a64_words(&obj, 0xFFE08000, 0x9BA00000), 2);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
struct e { int64_t a, b, c; };
struct t { const struct e *lo, *hi; };
int64_t elt(const struct t *const *, uint32_t, uint32_t);
int main(void) {
  static const struct e lo[3] = {{1, 2, 3}, {4, 5, 6}, {7, 8, 9}};
  static const struct e hi[3] = {{10, 20, 30}, {40, 50, 60}, {70, 80, 90}};
  static const struct t t = {lo, hi};
  const struct t *p = &t;
  if (elt(&p, 0, 3) != 2 || elt(&p, 2, 3) != 8) return 1;
  if (elt(&p, 1, 1) != 50 || elt(&p, 2, 0) != 80) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// The `mov r64, r64` instructions in x86-64 object `obj` (REX.W 89 /r with two registers).
const fn x64_copies(obj: &Vector<u8>) u32 {
    let mut n: u32 = 0;
    let mut at: usize = 0;
    while at + 3 <= obj.len() {
        let rex = obj[at];
        n += ((rex == 0x48 || rex == 0x49 || rex == 0x4C || rex == 0x4D) && obj[at + 1] == 0x89 && obj[at + 2] >= 0xC0) as u32;
        at += 1;
    }
    return n;
}

// On x86-64 a result that lives on takes the register of an operand that ends at its instruction when
// the instruction may be written over that operand (`lv::Live.two`), and the emitter writes it there
// (`def_over` names the operand). A binary search keeps its two bounds in one register each around the
// loop: the selects are written over the side that is the old bound (the true side with the condition
// inverted), so the back edge copies nothing; the one copy is the length before the loop. `@find` gives
// the C result.
@test
fn an_x86_64_binary_search_keeps_its_bounds_in_place() {
    let lir = M"(lir ptr 8
sym @find fn global
fn @find
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = icmp.eq v1, v3
  br v5, b2(v3), b1(v3, v1)
b1(v6: i64, v7: i64):
  v8 = sub.i64 v7, v6
  v9 = lshr.i64 v8, v4
  v10 = add.i64 v6, v9
  v11 = ptradd v0, v10 * 8
  v12 = load.i64 v11 align 3
  v13 = icmp.ult v12, v2
  v14 = add.i64 v10, v4
  v15 = select.i64 v13, v14, v6
  v16 = select.i64 v13, v7, v10
  v17 = icmp.ult v15, v16
  br v17, b1(v15, v16), b2(v15)
b2(v18: i64):
  ret v18
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("windows", false), x64, OMIT_FP, &mut obj), "the Windows object");
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the Linux object");
    assert_eq(x64_copies(&obj), 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t find(const uint64_t *, int64_t, uint64_t);
int main(void) {
  static const uint64_t w[7] = {1, 3, 5, 7, 9, 11, 13};
  for (int64_t k = 0; k <= 14; k++) {
    int64_t want = 0;
    while (want < 7 && w[want] < (uint64_t)k) want++;
    if (find(w, 7, (uint64_t)k) != want) return (int)k + 1;
  }
  if (find(w, 0, 5) != 0) return 20;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// The `movaps xmm, xmm` instructions in x86-64 object `obj` (0F 28 /r with two registers).
const fn x64_vcopies(obj: &Vector<u8>) u32 {
    let mut n: u32 = 0;
    let mut at: usize = 0;
    while at + 3 <= obj.len() {
        n += (obj[at] == 0x0F && obj[at + 1] == 0x28 && obj[at + 2] >= 0xC0) as u32;
        at += 1;
    }
    return n;
}

// On x86-64 the emitters write a result over the operand that holds the plan's register: a sum over its
// second operand (`@addb`: `swaps`), an indexed pointer sum over its index (`@lea`: one `lea` reads both
// operands before it writes, `def_read`), a vector select over its false side, the accumulator of a
// maximum (`@vmax`). Two register copies are left (the product into the result register, the count
// before its shift) and four vector copies (the selects' temporaries). They give the C results.
@test
fn x86_64_emitters_write_over_the_operand_in_the_plans_register() {
    let lir = M"(lir ptr 8
sym @addb fn global
sym @lea fn global
sym @vmax fn global
fn @addb
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+8 align 3
  jmp b1
b1:
  v3 = add.i64 v1, v2
  jmp b2
b2:
  v4 = mul.i64 v3, v1
  ret v4
fn @lea
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.ptr v0 align 3
  v2 = load.i64 v0+8 align 3
  jmp b1
b1:
  v3 = ptradd v1, v2 * 8
  jmp b2
b2:
  store v3, v0 align 3
  v4 = load.i64 v1 align 3
  ret v4
fn @vmax
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = wconst.v4i32 0x0, 0x0
  v3 = ptradd v0, v1 * 16
  jmp b1(v2, v0)
b1(v4: v4i32, v5: ptr):
  v6 = load.v4i32 v5 align 2
  v7 = vcmp.sgt.v4i32 v6, v4
  v8 = vsel.v4i32 v7, v6, v4
  v9 = ptradd v5+16
  v10 = icmp.ult v9, v3
  br v10, b1(v8, v9), b2
b2:
  v11 = vop.reduce_max.s.i32 (v8)
  ret v11
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("windows", false), x64, OMIT_FP, &mut obj), "the Windows object");
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the Linux object");
    assert_eq(x64_copies(&obj), 2);
    assert_eq(x64_vcopies(&obj), 4);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t addb(const int64_t *);
int64_t lea(void **);
int32_t vmax(const int32_t *, int64_t);
int main(void) {
  static const int64_t a[2] = {3, 4};
  if (addb(a) != 21) return 1;
  static const int64_t w[3] = {7, 9, 11};
  void *q[2] = {(void *)w, (void *)(uintptr_t)2};
  if (lea(q) != 7 || q[0] != (void *)(w + 2)) return 2;
  static const int32_t v[12] = {1, 2, 3, 4, 9, 0, 70, 1, 5, 6, 2, 3};
  if (vmax(v, 3) != 70) return 3;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A conversion that keeps its operand's bits (a truncation, a pointer made an integer, a zero extension of
// a load) reads its operand's register: no copy, also when the operand lives on. A truncation's reader
// ignores the bits above it and a zero extension's reads zeros there, past calls too, where the value
// waits in a callee-saved register or in its home. The functions give the C results on the host.
@test
fn a_conversion_reads_its_operands_register() {
    let views = M"(fn @views
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i32 v0 align 2
  v3 = zext.i64 v2
  v4 = trunc.i32 v1
  v5 = add.i32 v4, v2
  v6 = zext.i64 v5
  v7 = add.i64 v6, v3
  v8 = add.i64 v7, v1
  v9 = ptrtoint.i64 v0
  v10 = add.i64 v8, v9
  v11 = load.i64 v0+8 align 3
  v12 = add.i64 v10, v11
  ret v12
)";
    let one = format("lir ptr 8\nsym @views fn global\n{}", views);
    let linux = tgt::axis_index("linux", false);
    let mut o = Vector::<u8>::new();
    assert(object_of(&one, linux, tgt::axis_index("aarch64", true), 0, &mut o), "the arm64 object");
    // No `mov xd, xm` and no `mov wd, wm`.
    assert_eq(elf_text_count(&o, 0xFFE0FFE0, 0xAA0003E0), 0);
    assert_eq(elf_text_count(&o, 0xFFE0FFE0, 0x2A0003E0), 0);
    let mut x = Vector::<u8>::new();
    assert(object_of(&one, linux, tgt::axis_index("x86_64", true), 0, &mut x), "the x86-64 object");
    // `mov eax, [rdi]; lea ecx, [rsi + rax]`: the sum reads the parameter's low half and the load.
    // `lea rax, [rcx + rdi]`: the pointer's register is the integer's.
    let sum: [u8; 5] = [0x8B, 0x07, 0x8D, 0x0C, 0x06];
    let ptr: [u8; 4] = [0x48, 0x8D, 0x04, 0x39];
    assert(holds(&x, sum[0..5]) && holds(&x, ptr[0..4]), "x86-64: the operands' registers");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let past = M"(fn @past
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i32 v0 align 2
  v3 = zext.i64 v2
  v4 = trunc.i32 v1
  v5 = call.i64 @leaf(v1) : (i64) -> i64
  v6 = zext.i64 v4
  v7 = add.i64 v5, v6
  v8 = add.i64 v7, v3
  v9 = trunc.i8 v1
  v10 = zext.i64 v9
  v11 = add.i64 v8, v10
  v12 = call.i64 @leaf(v11) : (i64) -> i64
  v13 = add.i64 v12, v3
  v14 = load.i8 v0 align 0
  v15 = zext.i64 v14
  v16 = add.i64 v13, v15
  v17 = trunc.i16 v1
  v18 = zext.i64 v17
  v19 = add.i64 v16, v18
  v20 = call.i64 @leaf(v19) : (i64) -> i64
  v21 = zext.i32 v14
  v22 = zext.i64 v21
  v23 = add.i64 v20, v22
  v24 = add.i64 v23, v1
  ret v24
)";
    let lir = format("lir ptr 8\nsym @views fn global\nsym @past fn global\nsym @leaf fn global ext\n{}{}", views, past);
    let drv = M"(#include <stdint.h>
uint64_t views(void *, uint64_t);
uint64_t past(void *, uint64_t);
uint64_t leaf(uint64_t x) { return x * 3 + 1; }
int main(void) {
  uint64_t m[2] = {UINT64_C(0xFFFFFFF0FFFFFFF5), 7};
  uint64_t n = UINT64_C(0xFFFFFFFF80000081);
  uint32_t w = (uint32_t)m[0];
  uint8_t c = (uint8_t)m[0];
  if (views(m, n) != (uint64_t)(uint32_t)((uint32_t)n + w) + w + n + (uint64_t)(uintptr_t)m + m[1]) return 1;
  uint64_t a = leaf(n) + (uint32_t)n + w + (uint8_t)n;
  uint64_t b = leaf(a) + w + c + (uint16_t)n;
  if (past(m, n) != leaf(b) + c + n) return 2;
  return 0;
}
)";
    assert_eq(run_native(&lir, drv), 0);
}

// A branch on a register whose value an edge passes to a parameter that takes that register (a zero
// extension of the tested load): the argument is in its home, so that edge's other move runs before the
// branch, which falls through into the next block. No jump over a block of moves.
@test
fn a_tested_register_passed_in_its_home_keeps_the_moves_before_the_branch() {
    let lir = M"(lir ptr 8
sym @find fn global
fn @find
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i16 v0+10 align 1
  v3 = zext.i64 v2
  v4 = iconst.i16 0
  v5 = icmp.eq v2, v4
  v6 = iconst.i64 0
  br v5, b2(v6, v3), b1
b1:
  v7 = mul.i64 v3, v1
  v8 = load.i64 v0+16 align 3
  v9 = add.i64 v7, v8
  jmp b2(v9, v3)
b2(v10: i64, v11: i64):
  v12 = add.i64 v10, v11
  ret v12
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut o),
        "the arm64 object",
    );
    // One `cbz` or `cbnz`, no `b`.
    assert_eq(elf_text_count(&o, 0x7E000000, 0x34000000), 1);
    assert_eq(elf_text_count(&o, 0xFC000000, 0x14000000), 0);
}

// A branch on a call's `bool` result (`i8.b`: 0 or 1) tests its low bit in one instruction, whatever the
// callee left above it; a result that may be any byte is tested as a byte. The functions give the C
// results on the host.
@test
fn a_bool_result_is_tested_by_its_low_bit() {
    let lir = M"(lir ptr 8
sym @flag fn global
sym @byte fn global
sym @pass fn global
sym @pred fn global ext
sym @code fn global ext
fn @flag
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i8 @pred(v0) : (i64) -> i8.b
  v2 = iconst.i64 10
  v3 = iconst.i64 20
  br v1, b1, b2
b1:
  ret v2
b2:
  ret v3
fn @byte
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i8 @code(v0) : (i64) -> i8
  v2 = iconst.i64 10
  v3 = iconst.i64 20
  br v1, b1, b2
b1:
  ret v2
b2:
  ret v3
fn @pass
  sig (i64) -> i8
b0(v0: i64):
  v1 = call.i8 @pred(v0) : (i64) -> i8.b
  ret v1
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut o),
        "the arm64 object",
    );
    // One `tbz` or `tbnz` of bit 0 of w0 (the `bool`), one `tst w0, #0xff` (the byte).
    assert_eq(elf_text_count(&o, 0x7EF8001F, 0x36000000), 1);
    assert_eq(elf_text_count(&o, 0xFFFFFFFF, 0x72001C1F), 1);
    // A body that returns a byte jumps to the callee whose `bool` result it returns (`Package.tail`): two
    // calls are left on each target.
    o.truncate(0);
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), TAIL, &mut o),
        "the arm64 object",
    );
    assert_eq(elf_text_count(&o, 0xFC000000, 0x94000000), 2);
    let mut x = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), TAIL, &mut x),
        "the x86-64 object",
    );
    let (off, size) = elf_text(&x);
    let mut calls: u32 = 0;
    for at in off..off + size - 4 {
        calls += (x[at] == 0xE8 && x[at + 1] == 0 && x[at + 2] == 0 && x[at + 3] == 0 && x[at + 4] == 0) as u32;
    }
    assert_eq(calls, 2);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdbool.h>
#include <stdint.h>
uint64_t flag(uint64_t);
uint64_t byte(uint64_t);
uint8_t pass(uint64_t);
bool pred(uint64_t x) { return x > 5; }
uint8_t code(uint64_t x) { return (uint8_t)(x * 2); }
int main(void) {
  if (flag(9) != 10 || flag(3) != 20) return 1;
  if (byte(1) != 10 || byte(0) != 20 || byte(128) != 20) return 2;
  if (pass(9) != 1 || pass(3) != 0) return 3;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_native_with(lir, drv, TAIL), 0);
}

// Two selects of a block on one folded comparison compare once: the second reads the flags the first
// left, though a load is between them. The function gives the C results on the host.
@test
fn selects_on_one_comparison_compare_once() {
    let lir = M"(lir ptr 8
sym @pick fn global
fn @pick
  sig (i64, i64, ptr, i64) -> i64
b0(v0: i64, v1: i64, v2: ptr, v3: i64):
  v4 = icmp.slt v0, v1
  v5 = select.i64 v4, v0, v1
  v6 = load.i64 v2 align 3
  v7 = select.i64 v4, v6, v3
  v8 = add.i64 v5, v7
  ret v8
)";
    let linux = tgt::axis_index("linux", false);
    let mut o = Vector::<u8>::new();
    assert(object_of(lir, linux, tgt::axis_index("aarch64", true), 0, &mut o), "the arm64 object");
    // One `cmp` of two registers, two `csel`.
    assert_eq(elf_text_count(&o, 0x7F20001F, 0x6B00001F), 1);
    assert_eq(elf_text_count(&o, 0x7FE00C00, 0x1A800000), 2);
    let mut x = Vector::<u8>::new();
    assert(object_of(lir, linux, tgt::axis_index("x86_64", true), 0, &mut x), "the x86-64 object");
    // One 64-bit `cmp` of two registers (REX.W 39 or 3B).
    let (off, size) = elf_text(&x);
    let mut cmps: u32 = 0;
    for at in off..off + size - 1 {
        cmps += (x[at] == 0x48 && (x[at + 1] == 0x39 || x[at + 1] == 0x3B)) as u32;
    }
    assert_eq(cmps, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t pick(int64_t, int64_t, int64_t *, int64_t);
int main(void) {
  int64_t m = 100;
  if (pick(1, 5, &m, 7) != 101) return 1;
  if (pick(5, 1, &m, 7) != 8) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// An `and` or `or` of a comparison and a value that is 0 or 1 (a `bool` load) is one conditional select
// on the comparison's flags on arm64: the value where they let it decide, else 0 or 1; no flag is set
// into a register. A chain of comparisons joins the same way. The functions give the C results on the host.
@test
fn a_comparison_joins_a_flag_in_one_select() {
    let lir = M"(lir ptr 8
sym @either fn global
sym @both fn global
sym @any fn global
fn @either
  sig (i64, i64, ptr) -> i8.b
b0(v0: i64, v1: i64, v2: ptr):
  v3 = load.i8 v2 align 0 bool
  v4 = icmp.eq v0, v1
  v5 = or.i8 v4, v3
  ret v5
fn @both
  sig (i64, i64, ptr) -> i8.b
b0(v0: i64, v1: i64, v2: ptr):
  v3 = load.i8 v2 align 0 bool
  v4 = icmp.eq v0, v1
  v5 = and.i8 v3, v4
  ret v5
fn @any
  sig (i64, i64, i64, ptr) -> i8.b
b0(v0: i64, v1: i64, v2: i64, v3: ptr):
  v4 = load.i8 v3 align 0 bool
  v5 = icmp.eq v0, v1
  v6 = icmp.eq v0, v2
  v7 = or.i8 v5, v6
  v8 = or.i8 v7, v4
  ret v8
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut o),
        "the arm64 object",
    );
    // No `cset` (csinc of the zero register twice), two `csinc` and one `csel` with the zero register, and
    // one `ccmp`.
    assert_eq(elf_text_count(&o, 0x7FFF0FE0, 0x1A9F07E0), 0);
    assert_eq(elf_text_count(&o, 0x7FFF0C00, 0x1A9F0400), 2);
    assert_eq(elf_text_count(&o, 0x7FFF0C00, 0x1A9F0000), 1);
    assert_eq(elf_text_count(&o, 0x7FE00C10, 0x7A400000), 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdbool.h>
#include <stdint.h>
bool either(uint64_t, uint64_t, bool *);
bool both(uint64_t, uint64_t, bool *);
bool any(uint64_t, uint64_t, uint64_t, bool *);
int main(void) {
  bool t = true, f = false;
  if (!either(1, 1, &f) || !either(1, 2, &t) || either(1, 2, &f)) return 1;
  if (!both(1, 1, &t) || both(1, 1, &f) || both(1, 2, &t)) return 2;
  if (!any(1, 1, 2, &f) || !any(1, 2, 1, &f) || !any(1, 2, 3, &t) || any(1, 2, 3, &f)) return 3;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// An indirect call's target that lives past the call in the argument register it arrived in (a call in a
// rare block saves that home around itself) is read before the argument moves write that register:
// never from the register after them. The function gives the C results on the host.
@test
fn an_indirect_calls_target_is_read_before_the_arguments_overwrite_it() {
    let lir = M"(lir ptr 8
sym @walk fn global
fn @walk
  sig (ptr, i64, ptr) -> i64
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = icmp.eq v1, v3
  br v4, b1, b2
b1: unlikely
  v5 = call.ind.i64 v2(v0, v1, v1) : (ptr, i64, i64) -> i64
  v6 = call.ind.i64 v2(v0, v5, v1) : (ptr, i64, i64) -> i64
  ret v6
b2:
  ret v1
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut o),
        "the arm64 object",
    );
    // No `mov x16, x2`: x2 holds the third argument by then.
    assert_eq(elf_text_count(&o, 0xFFFFFFFF, 0xAA0203F0), 0);
    let mut x = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x),
        "the x86-64 object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t walk(void *, int64_t, int64_t (*)(void *, int64_t, int64_t));
static int64_t add3(void *c, int64_t a, int64_t b) { return *(int64_t *)c + a + 2 * b; }
int main(void) {
  int64_t k = 100;
  if (walk(&k, 0, add3) != 200) return 1;
  if (walk(&k, 5, add3) != 5) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// The functions (type FUNC) of ELF object `o`: each one's offset in its section and its size.
fn elf_funcs(o: &Vector<u8>) Vector<(usize, usize)> {
    let mut fs_ = Vector::<(usize, usize)>::new();
    let shoff = le_at(o, 0x28, 8) as usize;
    let shsize = le_at(o, 0x3A, 2) as usize;
    for k in 0..le_at(o, 0x3C, 2) as usize {
        let sh = shoff + k * shsize;
        if le_at(o, sh + 4, 4) != 2 {
            continue;
        }
        let off = le_at(o, sh + 0x18, 8) as usize;
        for y in 0..le_at(o, sh + 0x20, 8) as usize / 24 {
            if (o[off + y * 24 + 4] & 0xF) == 2 {
                fs_.push((le_at(o, off + y * 24 + 8, 8) as usize, le_at(o, off + y * 24 + 16, 8) as usize));
            }
        }
    }
    return fs_;
}

// The alignment of the `.text` section of ELF object `o`.
const fn elf_text_align(o: &Vector<u8>) usize {
    let shoff = le_at(o, 0x28, 8) as usize;
    let shsize = le_at(o, 0x3A, 2) as usize;
    let strs = le_at(o, shoff + le_at(o, 0x3E, 2) as usize * shsize + 0x18, 8) as usize;
    for k in 0..le_at(o, 0x3C, 2) as usize {
        let sh = shoff + k * shsize;
        let name = strs + le_at(o, sh, 4) as usize;
        if o[name] == b'.' && o[name + 1] == b't' && o[name + 2] == b'e' && o[name + 3] == b'x' && o[name + 4] == b't' && o[name + 5] == 0 {
            return le_at(o, sh + 0x30, 8) as usize;
        }
    }
    return 0;
}

// The text of `n` functions `f0`, `f1`, ...: function k multiplies `first + k` times, then runs a loop
// that calls `leaf` (`call`) or only adds.
fn loops_text(n: u32, first: u32, call: bool) String {
    let mut text = String::from("lir ptr 8\nsym @leaf fn global ext\n");
    for k in 0..n {
        text.format_into("sym @f{} fn global\n", k);
    }
    for k in 0..n {
        let m = first + k;
        text.format_into("fn @f{}\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n", k);
        for q in 0..m {
            // The product so far: v0, then the value before.
            text.format_into("  v{} = mul.i64 v{}, v1\n", 2 + q, (1 + q) * (q != 0) as u32);
        }
        let a = (1 + m) * (m != 0) as u32;
        let z = 2 + m;
        text.format_into("  v{} = iconst.i64 0\n  v{} = icmp.eq v1, v{}\n", z, z + 1, z);
        text.format_into("  br v{}, b2(v{}), b1(v{}, v{})\n", z + 1, a, a, z);
        text.format_into("b1(v{}: i64, v{}: i64):\n", z + 2, z + 3);
        // The loop's value: `leaf`'s result, or a product mixed with its high bits (3 more instructions).
        let d = if call {
            text.format_into("  v{} = call.i64 @leaf(v{}) : (i64) -> i64\n", z + 4, z + 2);
            0u32
        } else {
            text.format_into("  v{} = mul.i64 v{}, v1\n", z + 4, z + 2);
            text.format_into("  v{} = iconst.i64 7\n", z + 5);
            text.format_into("  v{} = lshr.i64 v{}, v{}\n", z + 6, z + 4, z + 5);
            text.format_into("  v{} = xor.i64 v{}, v{}\n", z + 7, z + 6, z + 4);
            3u32
        };
        let y = z + d;
        text.format_into("  v{} = add.i64 v{}, v{}\n", y + 5, y + 4, z + 3);
        text.format_into("  v{} = iconst.i64 1\n", y + 6);
        text.format_into("  v{} = add.i64 v{}, v{}\n", y + 7, z + 3, y + 6);
        text.format_into("  v{} = icmp.ult v{}, v1\n", y + 8, y + 7);
        text.format_into("  br v{}, b1(v{}, v{}), b2(v{})\n", y + 8, y + 5, y + 7, y + 5);
        text.format_into("b2(v{}: i64):\n  ret v{}\n", y + 9, y + 9);
    }
    return text;
}

// An x86-64 function of an ELF object takes the alignment (16, 32 or 64 bytes) and the fill bytes before
// it that keep each of its loops of at most 64 bytes that hold a call inside one 64-byte line, and itself
// when it has at most 64 bytes (`Package.fit_lines`): a boundary between two lines there costs up to a
// third of that code's time. Six functions with one such loop each, after 0 to 5 multiplications: every
// loop begins at a 16-byte boundary and ends in its line, and at least one function is not where 16 bytes
// of alignment alone put it. A loop without a call asks nothing: functions of more than 64 bytes with one
// keep 16 bytes.
@test
fn x86_64_loops_with_a_call_that_fit_a_line_stay_inside_one() {
    let text = loops_text(6, 0, true);
    let mut o = Vector::<u8>::new();
    assert(
        object_of(&text, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), LINES, &mut o),
        "the x86-64 object",
    );
    let (t, _) = elf_text(&o);
    let fs_ = elf_funcs(&o);
    assert_eq(fs_.len(), 6);
    let mut moved: u32 = 0;
    for k in 0..6usize {
        let (at, size) = fs_[k];
        assert_eq(at % 16, 0);
        moved += (at % 64 != 0) as u32;
        // The loop's branch: the one short conditional jump back to a 16-byte boundary.
        let mut loops: u32 = 0;
        for j in at..at + size - 1 {
            let d = o[t + j + 1] as usize;
            if (o[t + j] & 0xF0) != 0x70 || d < 0x80 || j + 2 + d < 256 + at || (j + 2 + d - 256) % 16 != 0 {
                continue;
            }
            let head = j + 2 + d - 256;
            loops += 1;
            assert(j + 2 - head > 16 && j + 2 - head <= 64, "the loop fits a line and not 16 bytes");
            assert(head % 64 + (j + 2 - head) <= 64, "the loop is inside one line");
        }
        assert_eq(loops, 1);
    }
    assert(moved != 0, "a function starts off a line's first byte");
    let plain = loops_text(4, 16, false);
    let mut p = Vector::<u8>::new();
    assert(
        object_of(&plain, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), LINES, &mut p),
        "the x86-64 object of the loops without a call",
    );
    let ps = elf_funcs(&p);
    assert_eq(ps.len(), 4);
    let (pt, _) = elf_text(&p);
    let mut cut: u32 = 0;
    for k in 0..4usize {
        let (at, size) = ps[k];
        assert(size > 64, "a function of more than a line");
        // Its loop's branch, as above: a loop of more than 16 bytes may hold a boundary.
        for j in at..at + size - 1 {
            let d = p[pt + j + 1] as usize;
            if (p[pt + j] & 0xF0) == 0x70 && d >= 0x80 && j + 2 + d >= 256 + at && (j + 2 + d - 256) % 16 == 0 {
                let head = j + 2 + d - 256;
                assert(j + 2 - head > 16 && j + 2 - head <= 64, "the loop fits a line and not 16 bytes");
                cut += (head % 64 + (j + 2 - head) > 64) as u32;
            }
        }
    }
    assert_eq(elf_text_align(&p), 16);
    assert(cut != 0, "a loop without a call holds a line boundary");
}

// A call that takes an aggregate from the stores into its slot reads each stored value, also one that
// is a view of another (an integer read as a pointer): a call in a rare block before it saves the
// register that holds that value. `grow` writes the caller-saved registers.
@test
fn a_relayed_view_lives_past_a_rare_call() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @take fn global ext
sym @grow fn global ext
sym @pass fn global
fn @pass
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (i64, i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = add.i64 v0, v1
  v4 = inttoptr.ptr v3
  v5 = iconst.i64 0
  v6 = icmp.eq v2, v5
  br v6, b1, b2
b1: unlikely
  v7 = call.i64 @grow(v2) : (i64) -> i64
  jmp b2
b2:
  v8 = slotaddr s0
  store v4, v8 align 3
  store v1, v8+8 align 3
  v9 = call.i64 @take(v8, v2) : (l0, i64) -> i64
  ret v9
)";
    let drv = M"(#include <stdint.h>
struct pair { void *p; int64_t n; };
int64_t pass(int64_t, int64_t, int64_t);
int64_t take(struct pair s, int64_t k) { return (int64_t)s.p * 3 + s.n + k; }
__attribute__((noinline)) int64_t grow(int64_t x) {
#if defined(__aarch64__)
  __asm__ volatile("mov x1, #0\nmov x2, #0\nmov x3, #0\nmov x4, #0\nmov x5, #0\nmov x6, #0\nmov x7, #0\nmov x9, #0\nmov x10, #0\nmov x11, #0\nmov x12, #0\nmov x13, #0\nmov x14, #0\nmov x15, #0" : : : "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x9", "x10", "x11", "x12", "x13", "x14", "x15");
#elif defined(__x86_64__)
  __asm__ volatile("xor %%ecx, %%ecx\nxor %%edx, %%edx\nxor %%esi, %%esi\nxor %%edi, %%edi\nxor %%r8d, %%r8d\nxor %%r9d, %%r9d\nxor %%r10d, %%r10d\nxor %%r11d, %%r11d" : : : "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "cc");
#endif
  return x + 1;
}
int main(void) {
  if (pass(5, 6, 2) != 11 * 3 + 6 + 2) return 1;
  if (pass(5, 6, 0) != 11 * 3 + 6) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A copy of 100 bytes whose regions may overlap (`memcpy.overlap`: an aggregate assignment) is inline on
// arm64 and x86-64: every chunk loaded before the first store, so it is right for a source before the
// destination, after it, and the same; one of 200 bytes calls `memmove`. Copies of 128 bytes to and from
// a slot at frame offset 928 pass the reach of arm64's pair forms (1008) at their fourth pair: its
// chunks go one by one (`far` reads and writes those 32 bytes through a pointer too, so a wrong offset
// shows). The functions give the C results on the host.
@test
fn an_overlapping_copy_of_100_bytes_is_inline() {
    let head = "lir ptr 8\nsym @assign fn global\nsym @far fn global\n";
    let far = M"(fn @far
  sig (ptr, ptr) -> void
  slot s0 size 928 align 4
  slot s1 size 128 align 4
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 128
  v3 = slotaddr s1
  memcpy.overlap v3, v1, v2
  v4 = slotaddr s1
  v5 = ptradd v4+96
  v6 = iconst.i64 32
  memcpy.overlap v0, v5, v6
  memcpy.overlap v5, v1, v6
  v7 = slotaddr s1
  v8 = ptradd v0+32
  memcpy.overlap v8, v7, v2
  ret
)";
    let assign = "fn @assign\n  sig (ptr, ptr) -> void\nb0(v0: ptr, v1: ptr):\n  v2 = iconst.i64 100\n  memcpy.overlap v0, v1, v2\n  ret\n";
    let long = "fn @assign\n  sig (ptr, ptr) -> void\nb0(v0: ptr, v1: ptr):\n  v2 = iconst.i64 200\n  memcpy.overlap v0, v1, v2\n  ret\n";
    let linux = tgt::axis_index("linux", false);
    let name: [u8; 7] = [b'm', b'e', b'm', b'm', b'o', b'v', b'e'];
    for isa in [tgt::axis_index("aarch64", true), tgt::axis_index("x86_64", true)] {
        let mut o = Vector::<u8>::new();
        assert(object_of(format("{}{}{}", head, assign, far).as_str(), linux, isa, 0, &mut o), "the object of the copy");
        assert(!holds(&o, name[0..7]), "the copy calls no routine");
        let mut g = Vector::<u8>::new();
        assert(
            object_of(format("{}{}{}", head, long, far).as_str(), linux, isa, 0, &mut g),
            "the object of the long copy",
        );
        assert(holds(&g, name[0..7]), "the long copy calls memmove");
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void assign(void *, void *);
void far(void *, void *);
int main(void) {
  unsigned char a[228], b[100], c[228];
  unsigned char f[128], g[160];
  for (int i = 0; i < 128; i++) f[i] = (unsigned char)(i * 11 + 5);
  far(g, f);
  if (memcmp(g, f + 96, 32) != 0) return 5;
  if (memcmp(g + 32, f, 96) != 0 || memcmp(g + 128, f, 32) != 0) return 6;
  for (int i = 0; i < 228; i++) a[i] = c[i] = (unsigned char)(i * 7 + 3);
  assign(a + 64, a + 64);
  if (memcmp(a, c, 228) != 0) return 1;
  assign(b, a + 5);
  if (memcmp(b, c + 5, 100) != 0) return 2;
  assign(a + 20, a);
  if (memcmp(a + 20, c, 100) != 0 || memcmp(a, c, 20) != 0 || memcmp(a + 120, c + 120, 108) != 0) return 3;
  memcpy(a, c, 228);
  assign(a, a + 9);
  if (memcmp(a, c + 9, 100) != 0 || memcmp(a + 100, c + 100, 128) != 0) return 4;
  return 0;
}
)";
    assert_eq(run_native(format("{}{}{}", head, assign, far).as_str(), drv), 0);
}

// A loop's accumulators that step through intrinsics keep their registers. arm64: a `vbslq` whose mask
// lives on writes its result over the operand that ends there (`bif`, `bit`), and the minimum that operand
// is, made in a register of its own, takes the accumulator's (`chain_home`): the loop copies no vector
// register. x86-64: a result made in a register of its own that the next intrinsic writes the step over
// takes the accumulator's too. Both give the C results.
@test
fn accumulators_stepped_through_intrinsics_keep_their_registers() {
    let a64 = M"(lir ptr 8
sym @vmaxq_f32 fn global
sym @vceqq_f32 fn global
sym @vminnmq_f32 fn global
sym @vmaxnmq_f32 fn global
sym @vbslq_f32 fn global
sym @mm fn global
fn @mm
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 4
  v5 = load.v4f32 v2 align 0
  v6 = load.v4f32 v2+16 align 0
  jmp b1(v3, v5, v6)
b1(v7: i64, v8: v4f32, v9: v4f32):
  v10 = ptradd v0, v7 * 4
  v11 = load.v4f32 v10 align 0
  v12 = call.v4f32 @vmaxq_f32(v8, v8) : (v4f32, v4f32) -> v4f32
  v13 = call.v4i32 @vceqq_f32(v11, v11) : (v4f32, v4f32) -> v4i32
  v14 = call.v4f32 @vminnmq_f32(v12, v11) : (v4f32, v4f32) -> v4f32
  v15 = call.v4f32 @vbslq_f32(v13, v14, v12) : (v4i32, v4f32, v4f32) -> v4f32
  v16 = call.v4f32 @vmaxq_f32(v9, v9) : (v4f32, v4f32) -> v4f32
  v17 = call.v4f32 @vmaxnmq_f32(v16, v11) : (v4f32, v4f32) -> v4f32
  v18 = call.v4f32 @vbslq_f32(v13, v17, v16) : (v4i32, v4f32, v4f32) -> v4f32
  v19 = add.i64 v7, v4
  v20 = icmp.ult v19, v1
  br v20, b1(v19, v15, v18), b2(v15, v18)
b2(v21: v4f32, v22: v4f32):
  store v21, v2 align 0
  store v22, v2+16 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(a64, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    // Vector register copies (`mov vd.16b, vn.16b`: ORR of a register with itself).
    let mut copies: u32 = 0;
    for r in 0..32u32 {
        copies += elf_text_count(&obj, 0xFFFFFFE0, 0x4EA01C00 | r << 16 | r << 5);
    }
    assert_eq(copies, 0);
    // `bif` (6EE01C00) for both selects, no `bsl` (6E601C00).
    assert_eq(elf_text_count(&obj, 0xFFE0FC00, 0x6EE01C00), 2);
    assert_eq(elf_text_count(&obj, 0xFFE0FC00, 0x6E601C00), 0);
    let x64 = M"(lir ptr 8
sym @_mm_min_ps fn global
sym @_mm_max_ps fn global
sym @_mm_add_ps fn global
sym @_mm_sub_ps fn global
sym @mm fn global
fn @mm
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 4
  v5 = load.v4f32 v2 align 0
  v6 = load.v4f32 v2+16 align 0
  jmp b1(v3, v5, v6)
b1(v7: i64, v8: v4f32, v9: v4f32):
  v10 = ptradd v0, v7 * 4
  v11 = load.v4f32 v10 align 0
  v12 = call.v4f32 @_mm_min_ps(v11, v8) : (v4f32, v4f32) -> v4f32
  v13 = call.v4f32 @_mm_add_ps(v12, v11) : (v4f32, v4f32) -> v4f32
  v14 = call.v4f32 @_mm_max_ps(v11, v9) : (v4f32, v4f32) -> v4f32
  v15 = call.v4f32 @_mm_sub_ps(v14, v11) : (v4f32, v4f32) -> v4f32
  v16 = add.i64 v7, v4
  v17 = icmp.ult v16, v1
  br v17, b1(v16, v13, v15), b2(v13, v15)
b2(v18: v4f32, v19: v4f32):
  store v18, v2 align 0
  store v19, v2+16 align 0
  ret
)";
    assert(object_of(x64, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let drv = M"(#include <math.h>
#include <string.h>
void mm(const float *, long, float *);
int main(void) {
  float x[16], acc[8], lo[4], hi[4];
  for (int k = 0; k < 16; k++) x[k] = (float)((k * 37) % 23) - 11.0f;
  for (int k = 0; k < 4; k++) { acc[k] = lo[k] = 100.0f; acc[4 + k] = hi[k] = -100.0f; }
  mm(x, 16, acc);
  for (int k = 0; k < 16; k++) {
#if defined(__aarch64__)
    lo[k % 4] = fminf(lo[k % 4], x[k]);
    hi[k % 4] = fmaxf(hi[k % 4], x[k]);
#else
    lo[k % 4] = (x[k] < lo[k % 4] ? x[k] : lo[k % 4]) + x[k];
    hi[k % 4] = (x[k] > hi[k % 4] ? x[k] : hi[k % 4]) - x[k];
#endif
  }
  return memcmp(acc, lo, 16) != 0 ? 1 : memcmp(acc + 4, hi, 16) != 0 ? 2 : 0;
}
)";
    if cli::has_cc() && tgt::host_isa() == tgt::axis_index("aarch64", true) {
        assert_eq(run_native(a64, drv), 0);
    }
    if cli::has_cc() && tgt::host_isa() == tgt::axis_index("x86_64", true) {
        assert_eq(run_native(x64, drv), 0);
    }
}

// A shuffle of a group of three loads that takes one field (lanes `r`, `r + 3`, ..; `lv::FOLD_LD3`): arm64
// loads the group with LD3 and moves the field out, the loads folded (bytes, 2- and 4-byte lanes, 16 and 8
// bytes). With a store between the loads and the shuffles (`gw`, over the group), the loads stay and TBL
// picks the lanes.
@test
fn groups_of_three_load_with_ld3() {
    let lir = M"(lir ptr 8
sym @g8 fn global
sym @g16 fn global
sym @g32 fn global
sym @gw fn global
fn @g8
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v1 align 0
  v3 = load.v16i8 v1+16 align 0
  v4 = load.v16i8 v1+32 align 0
  v5 = vop.shuffle.v16i8 (v2, v3, v4) lanes [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45]
  v6 = vop.shuffle.v16i8 (v2, v3, v4) lanes [1, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 34, 37, 40, 43, 46]
  v7 = vop.shuffle.v16i8 (v2, v3, v4) lanes [2, 5, 8, 11, 14, 17, 20, 23, 26, 29, 32, 35, 38, 41, 44, 47]
  store v5, v0+0 align 0
  store v6, v0+16 align 0
  store v7, v0+32 align 0
  ret
fn @g16
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8i16 v1 align 0
  v3 = load.v8i16 v1+16 align 0
  v4 = load.v8i16 v1+32 align 0
  v5 = vop.shuffle.v8i16 (v2, v3, v4) lanes [0, 3, 6, 9, 12, 15, 18, 21]
  v6 = vop.shuffle.v8i16 (v2, v3, v4) lanes [1, 4, 7, 10, 13, 16, 19, 22]
  v7 = vop.shuffle.v8i16 (v2, v3, v4) lanes [2, 5, 8, 11, 14, 17, 20, 23]
  store v5, v0+0 align 0
  store v6, v0+16 align 0
  store v7, v0+32 align 0
  ret
fn @g32
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v2i32 v1 align 0
  v3 = load.v2i32 v1+8 align 0
  v4 = load.v2i32 v1+16 align 0
  v5 = vop.shuffle.v2i32 (v2, v3, v4) lanes [0, 3]
  v6 = vop.shuffle.v2i32 (v2, v3, v4) lanes [1, 4]
  v7 = vop.shuffle.v2i32 (v2, v3, v4) lanes [2, 5]
  store v5, v0+0 align 0
  store v6, v0+8 align 0
  store v7, v0+16 align 0
  ret
fn @gw
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v1 align 0
  v3 = load.v16i8 v1+16 align 0
  v4 = load.v16i8 v1+32 align 0
  store v3, v1 align 0
  v5 = vop.shuffle.v16i8 (v2, v3, v4) lanes [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45]
  v6 = vop.shuffle.v16i8 (v2, v3, v4) lanes [1, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 34, 37, 40, 43, 46]
  v7 = vop.shuffle.v16i8 (v2, v3, v4) lanes [2, 5, 8, 11, 14, 17, 20, 23, 26, 29, 32, 35, 38, 41, 44, 47]
  store v5, v0+0 align 0
  store v6, v0+16 align 0
  store v7, v0+32 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    // LD3 (multiple structures, no offset): three per group in g8, g16, g32; TBL or TBX in gw alone.
    assert_eq(elf_text_count(&obj, 0xBFFFF000, 0x0C404000), 9);
    assert(elf_text_count(&obj, 0xBFE08C00, 0x0E000000) >= 3, "gw's table lookups");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void g8(void *, const void *);
void g16(void *, const void *);
void g32(void *, const void *);
void gw(void *, void *);
int main(void) {
  uint8_t in[48], out[64];
  for (int i = 0; i < 48; i++) in[i] = (uint8_t)(i * 37 + 5);
  g8(out, in);
  for (int r = 0; r < 3; r++) for (int m = 0; m < 16; m++) if (out[16 * r + m] != in[3 * m + r]) return 1;
  uint16_t h[24], ho[24];
  memcpy(h, in, 48);
  g16(ho, h);
  for (int r = 0; r < 3; r++) for (int m = 0; m < 8; m++) if (ho[8 * r + m] != h[3 * m + r]) return 2;
  uint32_t w[6], wo[6];
  memcpy(w, in, 24);
  g32(wo, w);
  for (int r = 0; r < 3; r++) for (int m = 0; m < 2; m++) if (wo[2 * r + m] != w[3 * m + r]) return 3;
  // gw writes its second vector over its first before the shuffles, which take the values loaded before.
  uint8_t g[48];
  memcpy(g, in, 48);
  gw(out, g);
  for (int r = 0; r < 3; r++) for (int m = 0; m < 16; m++) if (out[16 * r + m] != in[3 * m + r]) return 4;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Whether object `o` holds the NUL-terminated name `nm` (its string table).
fn holds_name(o: &Vector<u8>, nm: str) bool {
    let mut z = Vector::<u8>::new();
    for i in 0..nm.len() {
        z.push(nm.byte_at(i));
    }
    z.push(0);
    return holds(o, z[0..z.len()]);
}

// arm64 with LSE and RCPC chosen at run time (`Package.copy_flags`, level 1): a body whose
// read-modify-writes, compare-and-swaps or acquire loads they change compiles twice, `<name>.l1` with them
// and `<name>.base` without, and a stub that reads the level byte `__sc_simd_lv` branches to one; a body
// without such atomics compiles once. Both copies give the same results, the byte at 0 and at 1.
@test
fn lse_atomics_choose_their_copy_at_run_time() {
    let lir = M"(lir ptr 8
sym @bump fn global
sym @swap_in fn global
sym @peek fn global
sym @plain fn global
fn @bump
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = armw.add.i64 v1, v0 seq_cst
  v3 = armw.or.i64 v1, v0 acq_rel
  v4 = add.i64 v2, v3
  ret v4
fn @swap_in
  sig (ptr, i64, i64) -> i8
b0(v0: ptr, v1: i64, v2: i64):
  v3 = acas v0, v1, v2 seq_cst seq_cst
  ret v3
fn @peek
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = aload.i64 v0 acquire
  ret v1
fn @plain
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = aload.i64 v0 relaxed
  ret v1
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), LSE_RT, &mut obj),
        "the object",
    );
    for nm in ["bump.l1", "bump.base", "swap_in.l1", "swap_in.base", "peek.l1", "peek.base"] {
        assert(holds_name(&obj, nm), nm);
    }
    assert(!holds_name(&obj, "plain.l1") && !holds_name(&obj, "plain.base"), "no copy of plain");
    // LDADD, LDSET (any order), CAS, LDAPR in the copies; LDAXR, LDAR in the bodies without LSE.
    assert_eq(elf_text_count(&obj, 0x3F20FC00, 0x38200000), 1);
    assert_eq(elf_text_count(&obj, 0x3F20FC00, 0x38203000), 1);
    assert_eq(elf_text_count(&obj, 0x3FA07C00, 0x08A07C00), 1);
    assert_eq(elf_text_count(&obj, 0x3FFFFC00, 0x38BFC000), 1);
    assert(elf_text_count(&obj, 0x3FFFFC00, 0x085FFC00) >= 3, "the exclusive loads");
    // Each stub branches to both bodies (`B` with its relocation): each function has its own section.
    assert_eq(elf_text_count(&obj, 0xFFFFFFFF, 0x14000000), 6);
    let mut plain = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut plain),
        "the object",
    );
    assert(!holds_name(&plain, "bump.l1"), "no copy without the level");
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("aarch64", true) {
        return; // the driver runs on arm64
    }
    let drv = M"(#include <stdint.h>
unsigned char __sc_simd_lv;
int64_t bump(int64_t *, int64_t);
_Bool swap_in(int64_t *, int64_t, int64_t);
int64_t peek(int64_t *);
int64_t plain(int64_t *);
int main(void) {
  for (int lv = 0; lv < 2; lv++) {
    __sc_simd_lv = (unsigned char)lv;
    int64_t x = 5;
    if (bump(&x, 6) != 5 + 11 || x != (11 | 6)) return 1 + 10 * lv;
    if (!swap_in(&x, 15, 40) || x != 40) return 2 + 10 * lv;
    if (swap_in(&x, 15, 41) || x != 40) return 3 + 10 * lv;
    if (peek(&x) != 40 || plain(&x) != 40) return 4 + 10 * lv;
  }
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, LSE_RT), 0);
}

// arm64 Linux's second run-time level adds CSSC (`Package.copy_flags`): a body copies at each level
// whose flags change its code beyond the copy below. A count of set bits gets a CSSC copy alone
// (`cnt.l2`, CNT), atomics an LSE one alone (`bump.l1`), a body with both one per level (`both.l1` with
// LSE, `both.l2` with CSSC's CTZ too), a body with neither none. The stub picks the highest copy the
// level byte reaches: the results agree at levels 0 to 2 where the CPU has the level's features.
@test
fn cssc_copies_take_the_second_level() {
    let lir = M"(lir ptr 8
sym @cnt fn global
sym @bump fn global
sym @both fn global
sym @plain fn global
fn @cnt
  sig (i64) -> i64
b0(v0: i64):
  v1 = popcnt.i64 v0
  ret v1
fn @bump
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = armw.add.i64 v1, v0 seq_cst
  ret v2
fn @both
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = armw.add.i64 v1, v0 seq_cst
  v3 = ctz.i64 v2
  ret v3
fn @plain
  sig (i64) -> i64
b0(v0: i64):
  v1 = add.i64 v0, v0
  ret v1
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), CSSC_RT, &mut obj),
        "the object",
    );
    for nm in ["cnt.l2", "cnt.base", "bump.l1", "bump.base", "both.l1", "both.l2", "both.base"] {
        assert(holds_name(&obj, nm), nm);
    }
    for nm in ["cnt.l1", "bump.l2", "plain.l1", "plain.l2", "plain.base"] {
        assert(!holds_name(&obj, nm), nm);
    }
    // CNT and CTZ of a general register (FEAT_CSSC), in the level 2 copies alone.
    assert_eq(elf_text_count(&obj, 0xFFFFFC00, 0xDAC01C00), 1);
    assert_eq(elf_text_count(&obj, 0xFFFFFC00, 0xDAC01800), 1);
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("aarch64", true) {
        return; // the driver runs on arm64
    }
    let drv = M"(#include <stdint.h>
#ifdef __linux__
#include <sys/auxv.h>
#else
#include <sys/sysctl.h>
#endif
unsigned char __sc_simd_lv;
int64_t cnt(int64_t);
int64_t bump(int64_t *, int64_t);
int64_t both(int64_t *, int64_t);
int64_t plain(int64_t);
int main(void) {
  int top = 2;
#ifdef __linux__
  unsigned long h = getauxval(AT_HWCAP), h2 = getauxval(AT_HWCAP2);
  if ((h & (1UL << 8)) == 0 || (h & (1UL << 15)) == 0) top = 0;
  else if ((h2 & (1UL << 34)) == 0) top = 1;
#else
  int v = 0;
  size_t n = sizeof v;
  if (sysctlbyname("hw.optional.arm.FEAT_CSSC", &v, &n, 0, 0) != 0 || v == 0) top = 1;
#endif
  for (int lv = 0; lv <= top; lv++) {
    __sc_simd_lv = (unsigned char)lv;
    int64_t x = 8;
    if (cnt(0x1234567890ABCDEF) != 32 || cnt(0) != 0) return 1 + 10 * lv;
    if (bump(&x, 5) != 8 || x != 13) return 2 + 10 * lv;
    if (both(&x, 3) != 0 || x != 16) return 3 + 10 * lv;
    if (both(&x, 0) != 4 || plain(21) != 42) return 4 + 10 * lv;
  }
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, CSSC_RT), 0);
}

// x86-64-v3's scalar instructions at run time (`Package.copy_flags`): a body whose count of set bits
// (POPCNT), leading or trailing zeros (LZCNT, TZCNT), lowest set bit cleared (BLSR) or fused product
// (VFMADD) they change gets a copy `<name>.l1` and a `<name>.base`, picked by the level byte; a body they
// do not change (a sum, a variable shift BMI2 alone would change) none, nor a large one they change only
// outside its loop. Both give the same results.
@test
fn x86_scalar_copies_take_the_v3_level() {
    let lir = M"(lir ptr 8
sym @pc fn global
sym @lz fn global
sym @clr fn global
sym @fm fn global
sym @sh fn global
fn @pc
  sig (i64) -> i64
b0(v0: i64):
  v1 = popcnt.i64 v0
  ret v1
fn @lz
  sig (i64) -> i64
b0(v0: i64):
  v1 = clz.i64 v0
  ret v1
fn @clr
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = sub.i64 v0, v1
  v3 = and.i64 v0, v2
  ret v3
fn @fm
  sig (f64, f64, f64) -> f64
b0(v0: f64, v1: f64, v2: f64):
  v3 = fma.f64 v0, v1, v2
  ret v3
fn @sh
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = shl.i64 v0, v1
  ret v2
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), V3_RT, &mut obj),
        "the object",
    );
    for nm in ["pc.l1", "pc.base", "lz.l1", "lz.base", "clr.l1", "clr.base", "fm.l1", "fm.base"] {
        assert(holds_name(&obj, nm), nm);
    }
    assert(!holds_name(&obj, "sh.l1") && !holds_name(&obj, "sh.base"), "no copy of a shift");
    // A body of more than `place::COPY_SMALL` instructions: a count outside its loop pays no copy of the
    // whole; two in its loop (one count per 64 of its instructions) do.
    let mut big = String::from_str("lir ptr 8\nsym @flat fn global\nsym @hot fn global\nsym @nest fn global\n");
    for nm in ["flat", "hot"] {
        big.format_into("fn @{}\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 0\n  jmp b1(v0, v1)\n", nm);
        big.push_str("b1(v2: i64, v3: i64):\n");
        let mut v: u32 = 4;
        if nm == "hot" {
            big.push_str("  v4 = popcnt.i64 v2\n  v5 = popcnt.i64 v4\n");
            v = 6;
        } else {
            big.push_str("  v4 = add.i64 v2, v2\n  v5 = add.i64 v4, v2\n");
            v = 6;
        }
        // Seventy sums, then the loop's step and test.
        for _ in 0..70 {
            big.format_into("  v{} = add.i64 v{}, v2\n", v, v - 1);
            v += 1;
        }
        big.format_into("  v{} = iconst.i64 1\n  v{} = add.i64 v3, v{}\n  v{} = iconst.i64 9\n", v, v + 1, v, v + 2);
        big.format_into(
            "  v{} = icmp.ult v{}, v{}\n  br v{}, b1(v{}, v{}), b2(v{})\n",
            v + 3,
            v + 1,
            v + 2,
            v + 3,
            v - 1,
            v + 1,
            v - 1,
        );
        if nm == "flat" {
            big.format_into("b2(v{}: i64):\n  v{} = popcnt.i64 v{}\n  ret v{}\n", v + 4, v + 5, v + 4, v + 5);
        } else {
            big.format_into("b2(v{}: i64):\n  ret v{}\n", v + 4, v + 4);
        }
    }
    // A loop of 120 sums around a loop of one count: the inner loop alone pays (the outer one, with it,
    // saves less than one instruction in `place::COPY_GAIN`).
    big.push_str("fn @nest\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 0\n  jmp b1(v0, v1)\n");
    big.push_str("b1(v2: i64, v3: i64):\n  v4 = add.i64 v2, v2\n");
    let mut v: u32 = 5;
    for _ in 0..120 {
        big.format_into("  v{} = add.i64 v{}, v2\n", v, v - 1);
        v += 1;
    }
    big.format_into("  v{} = iconst.i64 0\n  jmp b2(v{}, v{})\n", v, v - 1, v);
    big.format_into("b2(v{}: i64, v{}: i64):\n  v{} = popcnt.i64 v{}\n", v + 1, v + 2, v + 3, v + 1);
    big.format_into("  v{} = iconst.i64 1\n  v{} = add.i64 v{}, v{}\n", v + 4, v + 5, v + 2, v + 4);
    big.format_into("  v{} = add.i64 v{}, v{}\n  v{} = iconst.i64 9\n", v + 6, v + 1, v + 3, v + 7);
    big.format_into("  v{} = icmp.ult v{}, v{}\n  br v{}, b2(v{}, v{}), b3\n", v + 8, v + 5, v + 7, v + 8, v + 6, v + 5);
    big.format_into("b3:\n  v{} = add.i64 v3, v{}\n  v{} = icmp.ult v{}, v{}\n", v + 9, v + 4, v + 10, v + 9, v + 7);
    big.format_into("  br v{}, b1(v{}, v{}), b4\nb4:\n  ret v{}\n", v + 10, v - 1, v + 9, v - 1);
    let mut bo = Vector::<u8>::new();
    assert(
        object_of(&big, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), V3_RT, &mut bo),
        big.as_str(),
    );
    assert(!holds_name(&bo, "flat.l1"), "no copy for a count outside the loop");
    assert(holds_name(&bo, "hot.l1"), "a copy for a count in the loop");
    assert(holds_name(&bo, "nest.l1"), "a copy for a count in the inner loop");
    let mut none = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut none), "the object");
    assert(!holds_name(&none, "pc.l1"), "no copy without the level");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
unsigned char __sc_simd_lv;
int64_t pc(int64_t);
int64_t lz(int64_t);
int64_t clr(int64_t);
double fm(double, double, double);
int64_t sh(int64_t, int64_t);
int main(void) {
  for (int lv = 0; lv < 2; lv++) {
    __sc_simd_lv = (unsigned char)lv;
    if (pc(0x1234567890ABCDEF) != 32 || pc(0) != 0) return 1 + 10 * lv;
    if (lz(1) != 63 || lz(-1) != 0) return 2 + 10 * lv;
    if (clr(12) != 8 || clr(0) != 0) return 3 + 10 * lv;
    if (fm(0.1, 10.0, -1.0) != 5.551115123125783e-17 || sh(3, 4) != 48) return 4 + 10 * lv;
  }
  return 0;
}
)";
    assert_eq(run_v3(lir, drv), 0);
}

// In a body compiled for AVX, every SSE operation is VEX-encoded (`x64::Code.vex`): a legacy one in a body
// that holds a 32-byte vector would wait on the dirty upper halves (Intel's SSE-AVX transition). Here the
// scalar product and sum, the integer compare (`vpcmpeqd`, no EVEX form of its shape) and the 16-byte moves
// of `mix`, and `flat`'s `mulsd`, which holds no 32-byte vector.
@test
fn bodies_compiled_for_avx_encode_sse_as_vex() {
    let lir = M"(lir ptr 8
sym @mix fn global
sym @flat fn global
fn @mix
  sig (ptr, f64, f64) -> f64
b0(v0: ptr, v1: f64, v2: f64):
  v3 = load.v8f32 v0 align 0
  v4 = fadd.v8f32 v3, v3
  store v4, v0 align 0
  v5 = load.v4i32 v0+32 align 0
  v6 = load.v4i32 v0+48 align 0
  v7 = vcmp.eq.v4i32 v5, v6
  store v7, v0+32 align 0
  v8 = fmul.f64 v1, v2
  v9 = fadd.f64 v8, v1
  ret v9
fn @flat
  sig (f64, f64) -> f64
b0(v0: f64, v1: f64):
  v2 = fmul.f64 v0, v1
  ret v2
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), WIDE, &mut obj),
        "the object",
    );
    // vmulsd (C5 xB 59), vaddsd (C5 xB 58), vpcmpeqd (C5 x9 76); no legacy mulsd (F2 0F 59).
    let legacy_mulsd: [u8; 3] = [0xF2, 0x0F, 0x59];
    assert(!holds(&obj, legacy_mulsd[0..3]), "no legacy mulsd");
    // A 2-byte VEX prefix (C5, then R vvvv L pp) or a 3-byte one of map 0F (C4, then RXB m-mmmm, W vvvv L pp),
    // 128 bits: the two vmulsd and vaddsd (F2: pp 3), vpcmpeqd (66: pp 1).
    let mut vex: u32 = 0;
    for i in 0..obj.len() - 3 {
        let (pp, op) = if obj[i] == 0xC5 {
            (obj[i + 1] & 7, obj[i + 2])
        } else if obj[i] == 0xC4 && (obj[i + 1] & 0x1F) == 1 {
            (obj[i + 2] & 7, obj[i + 3])
        } else {
            (0xFFu8, 0u8)
        };
        vex += (pp == 3 && (op == 0x58 || op == 0x59) || pp == 1 && op == 0x76) as u32;
    }
    assert(vex >= 4, "vmulsd twice, vaddsd and vpcmpeqd");
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("x86_64", true) {
        return; // the driver runs on x86-64
    }
    let drv = M"(#include <string.h>
double mix(void *, double, double);
double flat(double, double);
int main(void) {
  float f[8]; int w[8];
  unsigned char buf[64];
  for (int i = 0; i < 8; i++) f[i] = (float)i + 0.5f;
  for (int i = 0; i < 4; i++) { w[i] = i; w[4 + i] = i == 2 ? 2 : 7; }
  memcpy(buf, f, 32); memcpy(buf + 32, w, 32);
  if (mix(buf, 3.0, 4.0) != 15.0) return 1;
  memcpy(f, buf, 32); memcpy(w, buf + 32, 16);
  for (int i = 0; i < 8; i++) if (f[i] != 2.0f * ((float)i + 0.5f)) return 2;
  for (int i = 0; i < 4; i++) if (w[i] != (i == 2 ? -1 : 0)) return 3;
  return flat(2.0, 3.0) == 6.0 ? 0 : 4;
}
)";
    assert_eq(run_native_with(lir, drv, WIDE), 0);
}

// A legacy SSE instruction that reads xmm0 as a fixed operand (`blendvps`, `sha256rnds2`) in a template
// whose first argument, a loop's accumulator, dies at the call while its result lives on: the template's
// xmm0 keeps its name (`intrin::vfixed`), the accumulator moves into it.
@test
fn a_fixed_xmm0_operand_keeps_its_register() {
    let lir = M"(lir ptr 8
sym @_mm_blendv_ps fn global
sym @_mm_sha256rnds2_epu32 fn global
sym @pick fn global
sym @rounds fn global
fn @pick
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 4
  v5 = load.v4f32 v2 align 0
  v6 = load.v4f32 v2+16 align 0
  jmp b1(v3, v5)
b1(v7: i64, v8: v4f32):
  v9 = ptradd v0, v7 * 4
  v10 = load.v4f32 v9 align 0
  v11 = call.v4f32 @_mm_blendv_ps(v8, v10, v6) : (v4f32, v4f32, v4f32) -> v4f32
  v12 = add.i64 v7, v4
  v13 = icmp.ult v12, v1
  br v13, b1(v12, v11), b2(v11)
b2(v14: v4f32):
  store v14, v2 align 0
  ret
fn @rounds
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 2
  v5 = load.v2i64 v2 align 0
  v6 = load.v2i64 v2+16 align 0
  jmp b1(v3, v5)
b1(v7: i64, v8: v2i64):
  v9 = ptradd v0, v7 * 8
  v10 = load.v2i64 v9 align 0
  v11 = call.v2i64 @_mm_sha256rnds2_epu32(v8, v10, v6) : (v2i64, v2i64, v2i64) -> v2i64
  v12 = add.i64 v7, v4
  v13 = icmp.ult v12, v1
  br v13, b1(v12, v11), b2(v11)
b2(v14: v2i64):
  store v14, v2 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), SSE41, &mut obj),
        "the object",
    );
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("x86_64", true) {
        return; // the driver runs `pick` on x86-64
    }
    let drv = M"(#include <string.h>
void pick(const float *, long, float *);
void rounds(const void *, long, void *);
int main(void) {
  float x[16], acc[8], want[4];
  for (int k = 0; k < 16; k++) x[k] = (float)(k * 3 - 20);
  for (int k = 0; k < 4; k++) { acc[k] = want[k] = 100.0f + k; acc[4 + k] = (k & 1) ? -1.0f : 1.0f; }
  pick(x, 16, acc);
  for (int k = 0; k < 16; k++) if (k % 4 & 1) want[k % 4] = x[k];
  return memcmp(acc, want, 16) != 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A template that names its general registers only as addresses (`vmaskmovps (%rdi), ..`) reads each
// pointer where it is (`intrin::gp_addresses`, `grename`) and writes no general register: in a loop the
// pointers, the count and the index stay in scratch registers, with no callee-saved register pushed and no
// frame (before: each call wrote the caller-saved registers).
@test
fn address_templates_read_their_pointers_where_they_are() {
    let lir = M"(lir ptr 8
sym @_mm_maskload_ps fn global
sym @_mm_maskstore_ps fn global
sym @twice fn global
fn @twice
  sig (ptr, ptr, ptr, i64) -> void
  cpu 32 917504 9 1028 0 319 1
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 4
  v6 = load.v2i64 v2 align 0
  jmp b1(v4)
b1(v7: i64):
  v8 = ptradd v0, v7 * 4
  v9 = call.v4f32 @_mm_maskload_ps(v8, v6) : (ptr, v2i64) -> v4f32
  v10 = fadd.v4f32 v9, v9
  v11 = ptradd v1, v7 * 4
  call @_mm_maskstore_ps(v11, v6, v10) : (ptr, v2i64, v4f32) -> void
  v12 = add.i64 v7, v5
  v13 = icmp.ult v12, v3
  br v13, b1(v12), b2
b2:
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // `push %r12`; `sub $n, %rsp`.
    let push: [u8; 2] = [0x41, 0x54];
    let frame: [u8; 3] = [0x48, 0x83, 0xEC];
    assert(!holds(&obj, push[0..2]), "no callee-saved register");
    assert(!holds(&obj, frame[0..3]), "no frame");
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("x86_64", true) || !detect::has(cpu::Feature::Avx) {
        return; // the driver runs `twice` on x86-64 with AVX
    }
    let drv = M"(void twice(const float *, float *, const int *, long);
int main(void) {
  float a[16], o[16];
  int m[4] = {-1, 0, -1, 0};
  for (int k = 0; k < 16; k++) { a[k] = (float)(k * 3 - 7); o[k] = 99.0f; }
  twice(a, o, m, 16);
  for (int k = 0; k < 16; k++) if (o[k] != (k % 2 == 0 ? 2.0f * a[k] : 99.0f)) return k + 1;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// An x86-64 interleave or deinterleave of SSE2 writes over its first operand's register when that operand
// dies there: of the two interleaves of `x` and `y` only the first copies `x` (one `movaps`; before: one
// per interleave and one per deinterleave). The C driver checks the lanes on x86-64, and those of an AVX2
// deinterleave of one vector with itself, whose shifts read the second operand before the result takes
// the first's register.
// Masked loads and stores through a pointer whose mask is a lane comparison's bits, or a lane mask's, run
// through SVE predicates (`lv::FOLD_PRED`): PTRUE, the comparison (CMPHI, FCMGT) or CMPNE of the lane mask,
// then LD1 or ST1. Each vector ends past its last active lane in a page the driver protects, which an access
// of the whole vector would fault on; the inactive lanes of a load are 0 (`head4`, `head16`) or the
// fallback's (`keep8`, by BIF), a store leaves the memory under them (`put2`, `putpos`). A select of the
// lanes the predicate holds is SEL by it (`minlow`: the comparison's lane mask, which no NEON comparison
// makes then; `pick8`: the lane mask).
@test
fn masked_accesses_run_through_sve_predicates() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @head4 fn global
sym @keep8 fn global
sym @head16 fn global
sym @put2 fn global
sym @putpos fn global
sym @minlow fn global
sym @pick8 fn global
fn @head4
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = trunc.i32 v2
  v4 = splat.v4i32 v3
  v5 = wconst.v4i32 0x100000000, 0x300000002
  v6 = vcmp.ult.v4i32 v5, v4
  v7 = wconst.v4i32 0x200000001, 0x800000004
  v8 = and.v4i32 v6, v7
  v9 = vop.reduce_add.i32 (v8)
  v10 = trunc.i8 v9
  v11 = wconst.v4i32 0x0, 0x0
  v12 = vop.load_masked_ptr.v4i32 (v0, v10, v11)
  v13 = add.v4i32 v12, v12
  store v13, v1 align 4
  ret
fn @keep8
  sig (ptr, ptr, i8) -> void
b0(v0: ptr, v1: ptr, v2: i8):
  v3 = splat.v8i8 v2
  v4 = wconst.v8i8 0x0706050403020100
  v5 = vcmp.ult.v8i8 v4, v3
  v6 = wconst.v8i8 0x8040201008040201
  v7 = and.v8i8 v5, v6
  v8 = vop.reduce_add.i8 (v7)
  v9 = vop.load_masked_ptr.v8i8 (v0, v8, v3)
  store v9, v1 align 3
  ret
fn @head16
  sig (ptr, ptr, i8) -> void
b0(v0: ptr, v1: ptr, v2: i8):
  v3 = splat.v16i8 v2
  v4 = wconst.v16i8 0x0706050403020100, 0x0f0e0d0c0b0a0908
  v5 = vop.lt.i16 (v4, v3)
  v6 = wconst.v16i8 0x0, 0x0
  v7 = vop.load_masked_ptr.v16i8 (v0, v5, v6)
  store v7, v1 align 4
  ret
fn @put2
  sig (ptr, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64):
  v3 = splat.v2i64 v1
  v4 = wconst.v2i64 0x0, 0x1
  v5 = vcmp.ult.v2i64 v4, v3
  v6 = wconst.v2i64 0x1, 0x2
  v7 = and.v2i64 v5, v6
  v8 = vop.reduce_add.i64 (v7)
  v9 = trunc.i8 v8
  v10 = splat.v2i64 v2
  vop.store_masked_ptr (v0, v9, v10)
  ret
fn @putpos
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v1 align 4
  v3 = wconst.v4f32 0x0, 0x0
  v4 = vop.gt.i8 (v2, v3)
  vop.store_masked_ptr (v0, v4, v2)
  ret
fn @minlow
  sig (ptr, ptr, i16) -> void
b0(v0: ptr, v1: ptr, v2: i16):
  v3 = splat.v8i16 v2
  v4 = wconst.v8i16 0x3000200010000, 0x7000600050004
  v5 = vop.lt.i8 (v4, v3)
  v6 = wconst.v8i16 0x0, 0x0
  v7 = vop.load_masked_ptr.v8i16 (v0, v5, v6)
  v8 = load.v8i16 v1 align 4
  v9 = vop.min.v8i16 (v7, v8)
  v10 = vcmp.ult.v8i16 v4, v3
  v11 = vsel.v8i16 v10, v9, v8
  store v11, v1 align 4
  ret
fn @pick8
  sig (ptr, ptr, i8) -> void
b0(v0: ptr, v1: ptr, v2: i8):
  v3 = splat.v8i8 v2
  v4 = wconst.v8i8 0x0706050403020100
  v5 = vcmp.ult.v8i8 v4, v3
  v6 = wconst.v8i8 0x8040201008040201
  v7 = and.v8i8 v5, v6
  v8 = vop.reduce_add.i8 (v7)
  v9 = wconst.v8i8 0x0
  v10 = vop.load_masked_ptr.v8i8 (v0, v8, v9)
  v11 = add.v8i8 v10, v10
  v12 = vsel.v8i8 v5, v11, v3
  store v12, v1 align 3
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\n#ifdef _WIN32\n#include <windows.h>\n#else\n#include <sys/mman.h>\n#include <unistd.h>\n#endif\nvoid head4(const int32_t *, int32_t *, int64_t);\nvoid keep8(const uint8_t *, uint8_t *, uint8_t);\nvoid head16(const uint8_t *, uint8_t *, uint8_t);\nvoid put2(int64_t *, int64_t, int64_t);\nvoid putpos(float *, const float *);\nvoid minlow(const uint16_t *, uint16_t *, uint16_t);\nvoid pick8(const uint8_t *, uint8_t *, uint8_t);\nint main(void) {\n#ifdef _WIN32\n  SYSTEM_INFO si;\n  GetSystemInfo(&si);\n  long pg = (long)si.dwPageSize;\n  DWORD was;\n  uint8_t *m = VirtualAlloc(0, 2 * pg, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);\n  if (m == 0 || !VirtualProtect(m + pg, pg, PAGE_NOACCESS, &was)) return 1;\n#else\n  long pg = sysconf(_SC_PAGESIZE);\n  uint8_t *m = mmap(0, 2 * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);\n  if (m == MAP_FAILED || mprotect(m + pg, pg, PROT_NONE) != 0) return 1;\n#endif\n  uint8_t *end = m + pg;\n  for (int r = 0; r < 4; r++) {\n    int32_t *a = (int32_t *)end - r, out[4];\n    for (int k = 0; k < r; k++) a[k] = 10 * k + 1;\n    head4(a, out, r);\n    for (int k = 0; k < 4; k++) if (out[k] != (k < r ? 2 * (10 * k + 1) : 0)) return 2;\n  }\n  for (int r = 0; r < 8; r++) {\n    uint8_t *a = end - r, out[8];\n    for (int k = 0; k < r; k++) a[k] = (uint8_t)(100 + k);\n    keep8(a, out, (uint8_t)r);\n    for (int k = 0; k < 8; k++) if (out[k] != (k < r ? 100 + k : r)) return 3;\n  }\n  for (int r = 0; r < 16; r++) {\n    uint8_t *a = end - r, out[16];\n    for (int k = 0; k < r; k++) a[k] = (uint8_t)(50 + k);\n    head16(a, out, (uint8_t)r);\n    for (int k = 0; k < 16; k++) if (out[k] != (k < r ? 50 + k : 0)) return 4;\n  }\n  for (int r = 0; r < 3; r++) {\n    int64_t *a = (int64_t *)end - 2;\n    a[0] = a[1] = -1;\n    put2((int64_t *)end - r, r, 77);\n    for (int k = 0; k < 2; k++) if (a[k] != (k >= 2 - r ? 77 : -1)) return 5;\n  }\n  float src[4] = {1.5f, 2.5f, -1.0f, 0.0f};\n  float *d = (float *)end - 2;\n  d[0] = d[1] = -9.0f;\n  putpos(d, src);\n  if (d[0] != 1.5f || d[1] != 2.5f) return 6;\n  for (int r = 0; r < 8; r++) {\n    uint16_t *a = (uint16_t *)end - r, acc[8];\n    for (int k = 0; k < 8; k++) acc[k] = (uint16_t)(30 + k);\n    for (int k = 0; k < r; k++) a[k] = (uint16_t)(k % 2 ? 5 : 90);\n    minlow(a, acc, (uint16_t)r);\n    for (int k = 0; k < 8; k++) if (acc[k] != (k < r && k % 2 ? 5 : 30 + k)) return 7;\n  }\n  for (int r = 0; r < 8; r++) {\n    uint8_t *a = end - r, out[8];\n    for (int k = 0; k < r; k++) a[k] = (uint8_t)(20 + k);\n    pick8(a, out, (uint8_t)r);\n    for (int k = 0; k < 8; k++) if (out[k] != (k < r ? 2 * (20 + k) : r)) return 8;\n  }\n  return 0;\n}\n";
    // SEL z.T, p0, z.T, z.T, once in each of `minlow` and `pick8`; no CMHI v.8H.
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), VPRED, &mut obj),
        "the object",
    );
    let mut sels: u32 = 0;
    let mut cmhi: u32 = 0;
    for k in 0..obj.len() / 4 {
        let w = le_at(&obj, 4 * k, 4) as u32;
        sels += ((w & 0xFF20FC00) == 0x0520C000) as u32;
        cmhi += ((w & 0xFFE0FC00) == 0x6E603400) as u32;
    }
    assert_eq(sels, 2);
    assert_eq(cmhi, 0);
    assert_eq(run_sve(lir, drv), 0);
    assert_eq(run_native(lir, drv), 0);
}

// A body compiled without SVE runs masked accesses marked to run only where the processor has it (`.pred`)
// through SVE predicates, under the start-up's byte `__sc_sve` (`sys.sve`: ADRP, LDR of its address, LDRB);
// the driver sets the byte as the start-up does (HWCAP_SVE on Linux, 0 elsewhere), and the byte-lane load
// and store stop at the guard page past the active lanes.
@test
fn predicated_accesses_run_under_the_start_up_sve_byte() {
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("aarch64", true) {
        return; // a C driver links it; `sys.sve` is arm64's
    }
    let lir = M"(lir ptr 8
sym @twice fn global
fn @twice
  sig (ptr, i8) -> i32
b0(v0: ptr, v1: i8):
  v2 = sys.sve.i8
  v3 = iconst.i8 0
  v4 = icmp.ne v2, v3
  br v4, b1, b2
b1:
  v5 = splat.v16i8 v1
  v6 = wconst.v16i8 0x0706050403020100, 0x0f0e0d0c0b0a0908
  v7 = vop.lt.i16 (v6, v5)
  v8 = wconst.v16i8 0x0, 0x0
  v9 = vop.load_masked_ptr.pred.v16i8 (v0, v7, v8)
  v10 = add.v16i8 v9, v9
  vop.store_masked_ptr.pred (v0, v7, v10)
  v11 = iconst.i32 1
  ret v11
b2:
  v12 = iconst.i32 0
  ret v12
)";
    let drv = "#include <stdint.h>\n#ifdef _WIN32\n#include <windows.h>\n#else\n#include <sys/mman.h>\n#include <unistd.h>\n#endif\n#ifdef __linux__\n#include <sys/auxv.h>\n#endif\nunsigned char __sc_sve;\nint32_t twice(uint8_t *, uint8_t);\nint main(void) {\n#ifdef __linux__\n  __sc_sve = (getauxval(AT_HWCAP) >> 22) & 1;\n#endif\n#ifdef _WIN32\n  SYSTEM_INFO si;\n  GetSystemInfo(&si);\n  long pg = (long)si.dwPageSize;\n  DWORD was;\n  uint8_t *m = VirtualAlloc(0, 2 * pg, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);\n  if (m == 0 || !VirtualProtect(m + pg, pg, PAGE_NOACCESS, &was)) return 1;\n#else\n  long pg = sysconf(_SC_PAGESIZE);\n  uint8_t *m = mmap(0, 2 * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);\n  if (m == MAP_FAILED || mprotect(m + pg, pg, PROT_NONE) != 0) return 1;\n#endif\n  uint8_t *end = m + pg;\n  for (int r = 0; r < 16; r++) {\n    uint8_t *a = end - r;\n    for (int k = 0; k < r; k++) a[k] = (uint8_t)(20 + k);\n    if (twice(a, (uint8_t)r) != __sc_sve) return 2;\n    for (int k = 0; k < r; k++) if (a[k] != (__sc_sve ? 2 * (20 + k) : 20 + k)) return 3;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

@test
fn interleaves_write_over_their_dying_first_operand() {
    let lir = M"(lir ptr 8
sym @mix fn global
fn @mix
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i8 v1 align 0
  v4 = load.v16i8 v2 align 0
  v5 = vziplo.v16i8 v3, v4
  v6 = vziphi.v16i8 v3, v4
  store v5, v0 align 0
  v7 = ptradd v0+16
  store v6, v7 align 0
  v8 = load.v4i32 v1 align 0
  v9 = load.v4i32 v2 align 0
  v10 = vunzip.v4i32 v8, v9
  v11 = ptradd v0+32
  store v10, v11 align 0
  ret
sym @same fn global
fn @same
  sig (ptr, ptr) -> void
  cpu 32 917504 9 1028 0 319 1
b0(v0: ptr, v1: ptr):
  v2 = load.v16i16 v1 align 0
  v3 = vunzip.v16i16 v2, v2
  store v3, v0 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // `movaps` between registers: 0F 28 and a ModRM byte of mod 3.
    let mut copies: usize = 0;
    for at in 0..obj.len() - 2 {
        if obj[at] == 0x0F && obj[at + 1] == 0x28 && obj[at + 2] >= 0xC0 {
            copies += 1;
        }
    }
    assert_eq(copies, 1);
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("x86_64", true) || !detect::has(cpu::Feature::Avx2) {
        return; // the driver runs `mix` and `same` on x86-64 with AVX2
    }
    let drv = M"(void mix(unsigned char *, const unsigned char *, const unsigned char *);
void same(short *, const short *);
int main(void) {
  unsigned char x[16], y[16], o[48];
  short h[16], e[16];
  for (int k = 0; k < 16; k++) { x[k] = (unsigned char)k; y[k] = (unsigned char)(100 + k); h[k] = (short)(k * 1000 - 7000); }
  mix(o, x, y);
  for (int k = 0; k < 32; k++) if (o[k] != (k % 2 ? y[k / 2] : x[k / 2])) return k + 1;
  for (int k = 0; k < 4; k++) for (int b = 0; b < 4; b++)
    if (o[32 + 4 * k + b] != (k < 2 ? x : y)[8 * (k % 2) + b]) return 40 + k;
  same(e, h);
  for (int k = 0; k < 16; k++) if (e[k] != h[2 * (k % 8)]) return 50 + k;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// An intrinsic's template reads a constant argument as an immediate of its instructions: no general
// register takes it, and the intrinsic writes vector registers alone. x86-64, in a body of 32-byte
// registers (`Body.cpu`): the templates compute in ymm registers (VROUNDPS with its immediate), the sum by
// halves takes the upper half first (VEXTRACTF128), and the body has no frame. arm64: a store's template
// reads its vector where it is (no copy to v0), and a general temporary of a loop claims no callee-saved
// vector register (no d8 and d9 pair in the prologue). Both give the C results.
@test
fn intrinsics_take_immediates_and_registers_as_they_are() {
    let x64 = M"(lir ptr 8
sym @_mm256_andnot_ps fn global
sym @_mm256_round_ps fn global
sym @_mm256_min_ps fn global
sym @roots fn global
fn @roots
  sig (ptr, i64, ptr) -> f32
  cpu 32 917504 9 1028 0 319 1
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 8
  v5 = fconst.f32 0x80000000
  v6 = splat.v8f32 v5
  v7 = fconst.f32 0x0
  v8 = splat.v8f32 v7
  v9 = iconst.i32 9
  jmp b1(v3, v8)
b1(v10: i64, v11: v8f32):
  v12 = ptradd v0, v10 * 4
  v13 = load.v8f32 v12 align 0
  v14 = call.v8f32 @_mm256_andnot_ps(v6, v13) : (v8f32, v8f32) -> v8f32
  v15 = call.v8f32 @_mm256_round_ps(v14, v9) : (v8f32, i32) -> v8f32
  v16 = call.v8f32 @_mm256_min_ps(v15, v13) : (v8f32, v8f32) -> v8f32
  v17 = fadd.v8f32 v11, v16
  v18 = ptradd v2, v10 * 4
  store v15, v18 align 0
  v19 = add.i64 v10, v4
  v20 = icmp.ult v19, v1
  br v20, b1(v19, v17), b2(v17)
b2(v21: v8f32):
  v22 = vop.reduce_add_tree.f32 (v21)
  ret v22
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(x64, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    assert(holds_vex3(&obj, 0x08, 9), "vroundps with its immediate");
    assert(holds_vex3(&obj, 0x19, 1), "vextractf128");
    // `mov $9, %edi`; `sub $n, %rsp`.
    let imm: [u8; 5] = [0xBF, 9, 0, 0, 0];
    let frame: [u8; 3] = [0x48, 0x83, 0xEC];
    assert(!holds(&obj, imm[0..5]), "the immediate in no register");
    assert(!holds(&obj, frame[0..3]), "no frame");
    let a64 = M"(lir ptr 8
sym @vst1q_lane_f32 fn global
sym @lanes fn global
fn @lanes
  sig (ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i32 2
  v5 = iconst.i64 4
  jmp b1(v3, v3)
b1(v6: i64, v7: i64):
  v8 = ptradd v1, v6 * 4
  v9 = load.v4f32 v8 align 0
  v10 = ptradd v0, v6 * 4
  call @vst1q_lane_f32(v10, v9, v4) : (ptr, v4f32, i32) -> void
  v11 = add.i64 v7, v6
  v12 = add.i64 v6, v5
  v13 = icmp.ult v12, v2
  br v13, b1(v12, v11), b2(v11)
b2(v14: i64):
  ret v14
)";
    assert(object_of(a64, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    // `st1 { v.s }[2], [x]` once; no `mov w1, #2`, no `mov v0.16b, vn.16b`, no `stp d9, d8, [sp, #-16]!`.
    assert_eq(elf_text_count(&obj, 0xFFFFFC00, 0x4D008000), 1);
    assert_eq(elf_text_count(&obj, 0xFFFFFFFF, 0x52800041), 0);
    let mut copies: u32 = 0;
    for r in 1..32u32 {
        copies += elf_text_count(&obj, 0xFFFFFFFF, 0x4EA01C00 | r << 16 | r << 5);
    }
    assert_eq(copies, 0);
    assert_eq(elf_text_count(&obj, 0xFFFFFFFF, 0x6DBF23E9), 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <math.h>
#include <string.h>
float roots(const float *, long, float *);
long lanes(float *, const float *, long);
int main(void) {
  float x[24], o[24], w[24], acc[8], y[16], z[16];
  for (int k = 0; k < 24; k++) x[k] = (float)((k * 37) % 23) * 0.75f - 8.0f;
  for (int k = 0; k < 8; k++) acc[k] = 0.0f;
  for (int k = 0; k < 24; k++) {
    w[k] = floorf(fabsf(x[k]));
    acc[k % 8] += w[k] < x[k] ? w[k] : x[k];
  }
  for (int h = 4; h != 0; h /= 2)
    for (int j = 0; j < h; j++) acc[j] += acc[j + h];
#if defined(__x86_64__)
  if (roots(x, 24, o) != acc[0] || memcmp(o, w, sizeof o) != 0) return 1;
#else
  for (int k = 0; k < 16; k++) { y[k] = -1.0f; z[k] = k % 4 == 0 ? x[k + 2] : -1.0f; }
  if (lanes(y, x, 16) != 0 + 4 + 8 + 12 || memcmp(y, z, sizeof y) != 0) return 2;
#endif
  return 0;
}
)";
    if tgt::host_isa() == tgt::axis_index("aarch64", true) {
        assert_eq(run_native(a64, drv), 0);
    }
    assert_eq(run_x64_feature(x64, drv, "avx2", 0), 0);
}

// Under Microsoft x64 a frame aligned past 16 bytes keeps its bottom in a callee-saved register the body
// leaves alone (the unwind information's frame register): a body with such a slot and more values across
// a call than callee-saved registers still compiles.
@test
fn an_over_aligned_windows_frame_keeps_a_register_for_itself() {
    let lir = M"(lir ptr 8
sym @ext fn global
sym @busy fn global
fn @busy
  sig (i64, i64, i64, i64) -> i64
  slot s0 size 32 align 5
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = add.i64 v0, v1
  v5 = add.i64 v1, v2
  v6 = add.i64 v2, v3
  v7 = add.i64 v3, v0
  v8 = slotaddr s0
  store v4, v8 align 3
  v9 = call.i64 @ext(v8) : (ptr) -> i64
  v10 = add.i64 v9, v0
  v11 = add.i64 v10, v1
  v12 = add.i64 v11, v2
  v13 = add.i64 v12, v3
  v14 = add.i64 v13, v4
  v15 = add.i64 v14, v5
  v16 = add.i64 v15, v6
  v17 = add.i64 v16, v7
  ret v17
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Microsoft x64 object",
    );
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the System V object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t busy(int64_t, int64_t, int64_t, int64_t);
int64_t ext(int64_t *p) { return ((uintptr_t)p % 32 != 0) * 1000 + *p; }
int main(void) {
  return busy(1, 2, 3, 4) != (1 + 2) + (1 + 2 + 3 + 4) + ((1 + 2) + (2 + 3) + (3 + 4) + (4 + 1));
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Under Microsoft x64, an intrinsic's result that lives on takes a register its template does not name:
// when that is one of the callee-saved xmm6..xmm13, the prologue saves it (MOVDQU to the stack).
@test
fn a_template_result_in_a_callee_saved_register_is_saved() {
    let lir = M"(lir ptr 8
sym @_mm_add_ps fn global
sym @_mm_mul_ps fn global
sym @_mm_sub_ps fn global
sym @_mm_min_ps fn global
sym @_mm_max_ps fn global
sym @k fn global
fn @k
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 0
  v3 = load.v4f32 v0+16 align 0
  v4 = call.v4f32 @_mm_add_ps(v2, v3) : (v4f32, v4f32) -> v4f32
  v5 = call.v4f32 @_mm_mul_ps(v2, v3) : (v4f32, v4f32) -> v4f32
  v6 = call.v4f32 @_mm_sub_ps(v2, v3) : (v4f32, v4f32) -> v4f32
  v7 = call.v4f32 @_mm_min_ps(v2, v3) : (v4f32, v4f32) -> v4f32
  v8 = call.v4f32 @_mm_max_ps(v2, v3) : (v4f32, v4f32) -> v4f32
  v9 = call.v4f32 @_mm_add_ps(v4, v5) : (v4f32, v4f32) -> v4f32
  v10 = call.v4f32 @_mm_add_ps(v6, v7) : (v4f32, v4f32) -> v4f32
  v11 = call.v4f32 @_mm_add_ps(v8, v9) : (v4f32, v4f32) -> v4f32
  v12 = call.v4f32 @_mm_add_ps(v10, v11) : (v4f32, v4f32) -> v4f32
  store v12, v1 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the object",
    );
    // Each of xmm6..xmm13 a ModRM names as a register operand (mod 3) of a packed-single operation
    // (0F 28 MOVAPS, 0F 58 ADDPS, 0F 59 MULPS, 0F 5C SUBPS, 0F 5D MINPS, 0F 5F MAXPS; REX for xmm8 and up)
    // has its MOVDQU to the stack (F3 [REX] 0F 7F, ModRM of the register with a SIB byte of rsp).
    let mut used: u32 = 0;
    let mut saved: u32 = 0;
    for i in 1..obj.len() - 5 {
        let op = obj[i + 1];
        if obj[i] == 0x0F && (op == 0x28 || op == 0x58 || op == 0x59 || op == 0x5C || op == 0x5D || op == 0x5F) && obj[i + 2] >= 0xC0 {
            let rex = if (obj[i - 1] & 0xF0) == 0x40 {
                obj[i - 1]
            } else {
                0u8
            };
            let r = (obj[i + 2] >> 3 & 7) as u32 + (rex >> 2 & 1) as u32 * 8;
            let m = (obj[i + 2] & 7) as u32 + (rex & 1) as u32 * 8;
            used |= 1u32 << r | 1u32 << m;
        }
        if obj[i] == 0x0F && op == 0x7F && (obj[i + 2] & 7) == 4 && obj[i + 2] < 0xC0 && obj[i + 3] == 0x24 {
            let rex = if (obj[i - 1] & 0xF0) == 0x40 {
                obj[i - 1]
            } else {
                0u8
            };
            let f3 = obj[i - 1] == 0xF3 || rex != 0 && i >= 2 && obj[i - 2] == 0xF3;
            if f3 {
                saved |= 1u32 << (obj[i + 2] >> 3 & 7) as u32 + (rex >> 2 & 1) as u32 * 8;
            }
        }
    }
    assert((used & 0x3FC0) != 0, "a callee-saved register holds a result");
    assert_eq(used & 0x3FC0 & ~saved, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <string.h>
void k(const float *, float *);
int main(void) {
  float x[8], o[4], w[4];
  for (int i = 0; i < 8; i++) x[i] = (float)((i * 5) % 7) - 2.5f;
  k(x, o);
  for (int i = 0; i < 4; i++) {
    float a = x[i], b = x[4 + i];
    w[i] = ((a - b) + (a < b ? a : b)) + ((a > b ? a : b) + ((a + b) + (a * b)));
  }
  return memcmp(o, w, sizeof o) != 0;
}
)";
    if tgt::host_isa() == tgt::axis_index("x86_64", true) {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A cast between two vectors of one size is a view of its operand (`lv::FOLD_VIEW`): its readers read
// the operand's register, also where the operand lives on, so arm64 copies no vector register. Sizes of
// one register and of several (x86-64 with and without AVX2) give the C results.
@test
fn a_vector_cast_reads_its_operands_register() {
    let lir = M"(lir ptr 8
sym @cast fn global
sym @cast4 fn global
fn @cast
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 0
  v3 = bitcast.v16i8 v2
  v4 = add.v16i8 v3, v3
  store v4, v1 align 0
  v5 = fadd.v4f32 v2, v2
  v6 = bitcast.v4i32 v5
  v7 = bitcast.v2i64 v6
  v8 = add.v2i64 v7, v7
  store v8, v1+16 align 0
  store v5, v1+32 align 0
  ret
fn @cast4
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8f64 v0 align 0
  v3 = bitcast.v16i32 v2
  v4 = add.v16i32 v3, v3
  store v4, v1 align 0
  v5 = fadd.v8f64 v2, v2
  store v5, v1+64 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    // Vector register copies (`mov vd.16b, vn.16b`: ORR of a register with itself).
    let mut copies: u32 = 0;
    for r in 0..32u32 {
        copies += elf_text_count(&obj, 0xFFFFFFE0, 0x4EA01C00 | r << 16 | r << 5);
    }
    assert_eq(copies, 0);
    let drv = M"(#include <stdint.h>
#include <string.h>
void cast(const void *, void *);
void cast4(const void *, void *);
int main(void) {
  float f[4] = {1.5f, -2.25f, 1e30f, 0.0f};
  uint8_t fb[16], o[48], w[48];
  memcpy(fb, f, 16);
  cast(f, o);
  for (int k = 0; k < 16; k++) w[k] = (uint8_t)(fb[k] + fb[k]);
  float g[4];
  for (int k = 0; k < 4; k++) g[k] = f[k] + f[k];
  uint64_t q[2];
  memcpy(q, g, 16);
  for (int k = 0; k < 2; k++) q[k] += q[k];
  memcpy(w + 16, q, 16);
  memcpy(w + 32, g, 16);
  if (memcmp(o, w, 48) != 0) return 1;
  double d[8];
  for (int k = 0; k < 8; k++) d[k] = (double)(k - 3) * 1.25;
  uint32_t di[16], wi[16];
  memcpy(di, d, 64);
  uint8_t o4[128], w4[128];
  cast4(d, o4);
  for (int k = 0; k < 16; k++) wi[k] = di[k] + di[k];
  memcpy(w4, wi, 64);
  double e[8];
  for (int k = 0; k < 8; k++) e[k] = d[k] + d[k];
  memcpy(w4 + 64, e, 64);
  if (memcmp(o4, w4, 128) != 0) return 2;
  return 0;
}
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// The functions of `min_forms` for forms `forms` and vector types `tys` (their bytes `nbs`, the words of
// their -0.0 lanes `zs`): each loads vectors at its first two operands and stores their minimum, then their
// maximum, at the third.
fn min_forms(forms: []str, tys: []str, nbs: []u32, zs: []str) String {
    let mut t = String::from_str("lir ptr 8\n");
    for f in 0..forms.len() {
        for q in 0..tys.len() {
            let (p, ty) = (forms[f], tys[q]);
            t.format_into(
                "sym @{}_{} fn global\nfn @{}_{}\n  sig (ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr):\n  v3 = load.{} v0 align 0\n  v4 = load.{} v1 align 0\n",
                p,
                ty,
                p,
                ty,
                ty,
                ty,
            );
            if p == "q" {
                // arm64: of both operands quieted.
                t.format_into(
                    "  v5 = vop.max.num.{} (v3, v3)\n  v6 = vop.max.num.{} (v4, v4)\n  v7 = vop.min.num.first.{} (v5, v6)\n  v8 = vop.max.num.first.{} (v5, v6)\n",
                    ty,
                    ty,
                    ty,
                    ty,
                );
            } else if p == "f" {
                // x86-64: of the first quieted.
                t.format_into(
                    "  v5 = wconst.{} {}\n  v6 = fadd.{} v3, v5\n  v7 = vop.min.num.first.{} (v6, v4)\n  v8 = vop.max.num.first.{} (v6, v4)\n",
                    ty,
                    zs[q],
                    ty,
                    ty,
                    ty,
                );
            } else if p == "nq" {
                // arm64: of a number and the second quieted.
                t.format_into(
                    "  v5 = vop.max.num.{} (v4, v4)\n  v6 = iconst.i64 0\n  v7 = vop.min.num.number.first.{} (v3, v5)\n  v8 = vop.max.num.number.first.{} (v3, v5)\n",
                    ty,
                    ty,
                    ty,
                );
            } else {
                // `e`: the minimumNumber's own (wasm32); `n` (x86-64) and `en` (wasm32): of a number.
                let op = if p == "e" {
                    ""
                } else if p == "n" {
                    ".num.number"
                } else {
                    ".number"
                };
                t.format_into(
                    "  v5 = iconst.i64 0\n  v6 = iconst.i64 0\n  v7 = vop.min{}.{} (v3, v4)\n  v8 = vop.max{}.{} (v3, v4)\n",
                    op,
                    ty,
                    op,
                    ty,
                );
            }
            t.format_into("  store v7, v2 align 0\n  store v8, v2+{} align 0\n  ret\n", nbs[q]);
        }
    }
    return t;
}

// A float minimumNumber and maximumNumber as the lowering and the optimizer make them (`lir::lower`
// `min_num`, `lir::opt` `float_known`) give the operation's bits on every target, over both zeros,
// infinities, a subnormal and quiet and signaling NaNs in either operand: arm64's of quieted operands,
// x86-64's of a quieted first operand (two NaNs give it: `.first`), wasm32's own; and of a first operand
// that holds numbers alone (`.number`), where x86-64 and wasm32 blend no lane for it.
@test
fn a_minimum_number_gives_its_bits_on_every_target() {
    let forms: [str; 6] = ["q", "f", "e", "nq", "n", "en"];
    let tys: [str; 3] = ["v4f32", "v2f64", "v8f32"];
    let nbs: [u32; 3] = [16, 16, 32];
    let z4 = "0x8000000080000000, 0x8000000080000000";
    let zs: [str; 3] = [
        z4,
        "0x8000000000000000, 0x8000000000000000",
        "0x8000000080000000, 0x8000000080000000, 0x8000000080000000, 0x8000000080000000",
    ];
    let lir = min_forms(forms[0..6], tys[0..3], nbs[0..3], zs[0..3]);
    // x86-64 with SSE2: a number first operand takes no unordered comparison (CMPPS 3); the minimumNumber
    // of any operands takes one, and with SSE4.1 a BLENDVPS.
    let x64 = tgt::axis_index("x86_64", true);
    let linux = tgt::axis_index("linux", false);
    for k in 0..3u32 {
        let one: [str; 1] = [
            if k == 0 {
                "n"
            } else {
                "f"
            },
        ];
        let opts: u32 = if k == 2 {
            SSE41
        } else {
            0
        };
        let text = min_forms(one[0..1], tys[0..1], nbs[0..1], zs[0..1]);
        let mut obj = Vector::<u8>::new();
        assert(object_of(&text, linux, x64, opts, &mut obj), "the x86-64 object");
        let mut unord = false;
        for x in 0..obj.len() - 4 {
            unord = unord || obj[x] == 0x0F && obj[x + 1] == 0xC2 && obj[x + 3] == 0x03;
        }
        assert_eq(unord, k != 0);
        let bps: [u8; 3] = [0x0F, 0x38, 0x14];
        assert_eq(holds(&obj, bps[0..3]), k == 2);
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <string.h>
#include <stdint.h>
typedef void (*fn3)(const void *, const void *, void *);
#define D(p) void p##_v4f32(const void *, const void *, void *); void p##_v2f64(const void *, const void *, void *); void p##_v8f32(const void *, const void *, void *);
D(q) D(f) D(e) D(nq) D(n) D(en)
#if defined(__aarch64__)
#define G(t) q_##t
#define N(t) nq_##t
#elif defined(__x86_64__)
#define G(t) f_##t
#define N(t) n_##t
#else
#define G(t) e_##t
#define N(t) en_##t
#endif
/* The minimumNumber (the maximumNumber when max) of encodings a and b: a NaN gives the other operand, two
   give a quieted, -0 is below +0. */
static uint64_t ref(uint64_t a, uint64_t b, int max, int dbl) {
  uint64_t mag = dbl ? 0x7fffffffffffffffull : 0x7fffffffull, inf = dbl ? 0x7ff0000000000000ull : 0x7f800000ull;
  int an = (a & mag) > inf, bn = (b & mag) > inf;
  if (an && bn) return a | (dbl ? 1ull << 51 : 1ull << 22);
  if (an) return b;
  if (bn) return a;
  double x, y;
  if (dbl) { memcpy(&x, &a, 8); memcpy(&y, &b, 8); }
  else { float fx, fy; uint32_t a4 = (uint32_t)a, b4 = (uint32_t)b; memcpy(&fx, &a4, 4); memcpy(&fy, &b4, 4); x = fx; y = fy; }
  if (x == y) return max ? a & b : a | b;
  return (max ? x > y : x < y) ? a : b;
}
static const uint32_t S4[12] = {0x3f800000, 0xbf800000, 0, 0x80000000, 0x7f800000, 0xff800000, 0x40600000, 0x00000001, 0x7fc00000, 0x7f800001, 0xffc01234, 0x7fa00023};
static const uint64_t S8[12] = {0x3ff0000000000000ull, 0xbff0000000000000ull, 0, 0x8000000000000000ull, 0x7ff0000000000000ull, 0xfff0000000000000ull, 0x400c000000000000ull, 1, 0x7ff8000000000000ull, 0x7ff0000000000001ull, 0xfff8000000001234ull, 0x7ff4000000000023ull};
/* f over every pair of the values (the first operand's among the eight numbers when numbers). */
static int check(fn3 f, int lanes, int dbl, int numbers) {
  int es = dbl ? 8 : 4;
  for (int i = 0; i < 12; i++) for (int j = 0; j < 12; j++) {
    uint64_t a[8], b[8];
    unsigned char A[32], B[32], O[64];
    for (int k = 0; k < lanes; k++) {
      int ia = (i + k) % (numbers ? 8 : 12), ib = (j + 5 * k) % 12;
      a[k] = dbl ? S8[ia] : S4[ia];
      b[k] = dbl ? S8[ib] : S4[ib];
      memcpy(A + k * es, &a[k], es);
      memcpy(B + k * es, &b[k], es);
    }
    f(A, B, O);
    for (int k = 0; k < lanes; k++) {
      uint64_t lo = ref(a[k], b[k], 0, dbl), hi = ref(a[k], b[k], 1, dbl);
      if (memcmp(O + k * es, &lo, es) != 0 || memcmp(O + (lanes + k) * es, &hi, es) != 0) return 1;
    }
  }
  return 0;
}
int main(void) {
  if (check(G(v4f32), 4, 0, 0)) return 1;
  if (check(G(v2f64), 2, 1, 0)) return 2;
  if (check(G(v8f32), 8, 0, 0)) return 3;
  if (check(N(v4f32), 4, 0, 1)) return 4;
  if (check(N(v2f64), 2, 1, 1)) return 5;
  if (check(N(v8f32), 8, 0, 1)) return 6;
  return 0;
}
)";
    assert_eq(run_native(&lir, drv), 0);
    assert_eq(run_sse41(&lir, drv), 0);
    assert_eq(run_wide(&lir, drv), 0);
    assert_eq(run_wasm(&lir, drv), 0);
}

// A body compiled for more processor features than the build's (`Body.cpu`, the text's `cpu` line: a
// run-time copy of vector code, a `@target_feature` function) computes with its own registers and
// instructions: x86-64 holds its 32-byte vectors in ymm registers (VADDPS, VZEROUPPER before it returns)
// beside a body of the build's features, which adds 16-byte parts (ADDPS).
@test
fn a_body_for_more_features_computes_in_its_own_registers() {
    let lir = M"(lir ptr 8
sym @wide fn global
sym @base fn global
fn @wide
  sig (ptr, ptr) -> void
  cpu 32 917504 9 1028 0 319 1
b0(v0: ptr, v1: ptr):
  v2 = load.v8f32 v0 align 0
  v3 = load.v8f32 v1 align 0
  v4 = fadd.v8f32 v2, v3
  v5 = fmul.v8f32 v4, v2
  store v5, v1 align 0
  ret
fn @base
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 0
  v3 = load.v4f32 v1 align 0
  v4 = fadd.v4f32 v2, v3
  v5 = fmul.v4f32 v4, v2
  store v5, v1 align 0
  v6 = load.v4f32 v0+16 align 0
  v7 = load.v4f32 v1+16 align 0
  v8 = fadd.v4f32 v6, v7
  v9 = fmul.v4f32 v8, v6
  store v9, v1+16 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // VEX's two-byte form with the 256-bit length (bit 2 of its second byte) and opcode 58; the legacy
    // ADDPS (0F 58) not after a VEX prefix.
    let mut wide: u32 = 0;
    let mut parts: u32 = 0;
    for x in 2..obj.len() - 2 {
        wide += (obj[x] == 0xC5 && (obj[x + 1] & 4) != 0 && obj[x + 2] == 0x58) as u32;
        parts += (obj[x] == 0x0F && obj[x + 1] == 0x58 && obj[x - 1] != 0xC5 && obj[x - 2] != 0xC5 && obj[x - 2] != 0xC4) as u32;
    }
    assert_eq(wide, 1);
    assert_eq(parts, 2);
    let zu: [u8; 3] = [0xC5, 0xF8, 0x77];
    assert(holds(&obj, zu[0..3]), "vzeroupper");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <string.h>
void wide(const float *, float *);
void base(const float *, float *);
int main(void) {
  float x[8], y[8], z[8];
  for (int k = 0; k < 8; k++) {
    x[k] = (float)(k * 5 % 7) - 3.0f;
    y[k] = z[k] = (float)(k * 3 % 5) - 2.0f;
  }
  wide(x, y);
  base(x, z);
  return memcmp(y, z, 32) != 0;
}
)";
    assert_eq(run_x64_feature(lir, drv, "avx2", 0), 0);
}

// x86-64 with AVX2 computes these in registers: a comparison of 32-byte vectors into a bitmask (the lane
// masks, then VMOVMSKPS, VMOVMSKPD or VPMOVMSKB), the halves of a 32-byte vector and two halves joined
// (VEXTRACTF128, VINSERTF128), an access through a pointer under a constant mask of the first lanes
// (VBLENDPS with the fallback; the store from the register's parts), an unchecked gather of every lane
// (VGATHERDPS, VPGATHERQQ: three in the object, none in the baseline one) and a sum of bytes (PSADBW).
// arm64 reads and writes lane 0 of a masked access by LD1 and ST1 of the one lane. Every target gives the
// C results.
@test
fn vector_masks_halves_and_masked_accesses_run() {
    let lir = M"(lir ptr 8
sym @bits fn global
sym @halves fn global
sym @front fn global
sym @gath fn global
sym @bsum fn global
fn @bits
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v8f32 v0 align 0
  v4 = load.v8f32 v1 align 0
  v5 = vop.gt.i8 (v3, v4)
  v6 = zext.i32 v5
  store v6, v2 align 2
  v7 = load.v32i8 v0 align 0
  v8 = load.v32i8 v1 align 0
  v9 = vop.eq.i32 (v7, v8)
  store v9, v2+4 align 2
  v10 = load.v16i16 v0 align 0
  v11 = load.v16i16 v1 align 0
  v12 = vop.lt.s.i16 (v10, v11)
  v13 = zext.i32 v12
  store v13, v2+8 align 2
  v14 = load.v4i64 v0 align 0
  v15 = load.v4i64 v1 align 0
  v16 = vop.ge.i8 (v14, v15)
  v17 = zext.i32 v16
  store v17, v2+12 align 2
  ret
fn @halves
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8i32 v0 align 0
  v3 = vop.low_half.v4i32 (v2)
  v4 = vop.high_half.v4i32 (v2)
  v5 = vop.concat.v8i32 (v4, v3)
  store v5, v1 align 0
  v6 = add.v4i32 v3, v4
  store v6, v1+32 align 0
  ret
fn @front
  sig (ptr, ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr, v4: ptr):
  v5 = load.v8f32 v2 align 0
  v6 = iconst.i8 31
  v7 = vop.load_masked_ptr.v8f32 (v0, v6, v5)
  v8 = fadd.v8f32 v7, v7
  store v8, v1 align 0
  v9 = iconst.i8 127
  vop.store_masked_ptr (v3, v9, v8)
  v10 = load.v4f32 v2 align 0
  v11 = iconst.i8 7
  v12 = vop.load_masked_ptr.v4f32 (v0, v11, v10)
  store v12, v1+32 align 0
  v13 = iconst.i8 1
  v14 = vop.load_masked_ptr.v4f32 (v0, v13, v10)
  store v14, v1+48 align 0
  v15 = iconst.i8 3
  v16 = vop.load_masked_ptr.v4f32 (v0, v15, v10)
  store v16, v1+64 align 0
  vop.store_masked_ptr (v4, v11, v16)
  ret
fn @gath
  sig (ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.v8i32 v1 align 0
  v5 = iconst.i8 -1
  v6 = load.v8f32 v2 align 0
  v7 = vop.gather_unchecked.v8f32 (v0, v4, v5, v6)
  store v7, v2 align 0
  v8 = load.v4i32 v1+32 align 0
  v9 = iconst.i8 15
  v10 = load.v4f32 v2+32 align 0
  v11 = vop.gather_unchecked.v4f32 (v0, v8, v9, v10)
  store v11, v2+32 align 0
  v12 = load.v4i64 v1+48 align 0
  v13 = load.v4i64 v2+48 align 0
  v14 = vop.gather_unchecked.v4i64 (v3, v12, v9, v13)
  store v14, v2+48 align 0
  ret
fn @bsum
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = vop.reduce_add.i8 (v2)
  v4 = zext.i32 v3
  store v4, v1 align 2
  v5 = load.v32i8 v0 align 0
  v6 = vop.reduce_add.i8 (v5)
  v7 = zext.i32 v6
  store v7, v1+4 align 2
  ret
)";
    let mut gathers: [u32; 2] = [0; 2];
    for wide in 0..2usize {
        let mut obj = Vector::<u8>::new();
        assert(
            object_of(
                lir,
                tgt::axis_index("linux", false),
                tgt::axis_index("x86_64", true),
                wide as u32 * WIDE,
                &mut obj,
            ),
            "the object",
        );
        // VEX map 0F38, opcodes 90 to 93: the gathers.
        for i in 0..obj.len() - 4 {
            gathers[wide] += (obj[i] == 0xC4 && (obj[i + 1] & 0x1F) == 2 && obj[i + 3] >= 0x90 && obj[i + 3] <= 0x93) as u32;
        }
    }
    assert_eq(gathers[0], 0);
    assert_eq(gathers[1], 3);
    // arm64: lane 0 of a masked access loads and stores at the pointer itself (LD1 and ST1 of one 4-byte
    // lane), with no general register between.
    let mut a64 = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64),
        "the arm64 object",
    );
    assert(elf_text_count(&a64, 0xFFFFFC00, 0x0D408000) != 0, "LD1 of lane 0");
    assert(elf_text_count(&a64, 0xFFFFFC00, 0x0D008000) != 0, "ST1 of lane 0");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void bits(const void *, const void *, uint32_t *);
void halves(const int32_t *, int32_t *);
void front(const float *, float *, const float *, float *, float *);
void gath(const void *, const void *, void *, const void *);
void bsum(const uint8_t *, uint32_t *);
struct slice { const void *p; uint64_t n; };
int main(void) {
  uint8_t a[32], b[32];
  for (int k = 0; k < 32; k++) { a[k] = (uint8_t)(k * 37 + 11); b[k] = k % 3 ? (uint8_t)(k * 29 + 5) : a[k]; }
  for (int k = 28; k < 32; k++) b[k] = a[k];
  b[31] ^= 0x80;
  uint32_t m[4], w[4] = {0, 0, 0, 0};
  bits(a, b, m);
  float fa[8], fb[8];
  int16_t sa[16], sb[16];
  uint64_t qa[4], qb[4];
  memcpy(fa, a, 32); memcpy(fb, b, 32);
  memcpy(sa, a, 32); memcpy(sb, b, 32);
  memcpy(qa, a, 32); memcpy(qb, b, 32);
  for (int k = 0; k < 8; k++) w[0] |= (uint32_t)(fa[k] > fb[k]) << k;
  for (int k = 0; k < 32; k++) w[1] |= (uint32_t)(a[k] == b[k]) << k;
  for (int k = 0; k < 16; k++) w[2] |= (uint32_t)(sa[k] < sb[k]) << k;
  for (int k = 0; k < 4; k++) w[3] |= (uint32_t)(qa[k] >= qb[k]) << k;
  for (int k = 0; k < 4; k++) if (m[k] != w[k]) return 1 + k;
  int32_t h[8], ho[12];
  for (int k = 0; k < 8; k++) h[k] = 100 + 7 * k;
  halves(h, ho);
  for (int k = 0; k < 4; k++) if (ho[k] != h[4 + k] || ho[4 + k] != h[k] || ho[8 + k] != h[k] + h[4 + k]) return 10 + k;
  float in[16], fall[8], o[20], o2[8], o3[4];
  for (int k = 0; k < 16; k++) in[k] = k + 1;
  for (int k = 0; k < 8; k++) { fall[k] = -(k + 1); o2[k] = 100 + k; }
  for (int k = 0; k < 4; k++) o3[k] = 200 + k;
  front(in, o, fall, o2, o3);
  for (int k = 0; k < 8; k++) if (o[k] != 2 * (k < 5 ? in[k] : fall[k])) return 20 + k;
  for (int k = 0; k < 8; k++) if (o2[k] != (k < 7 ? o[k] : 107)) return 30 + k;
  for (int k = 0; k < 4; k++) {
    if (o[8 + k] != (k < 3 ? in[k] : fall[k]) || o[12 + k] != (k < 1 ? in[k] : fall[k])) return 40 + k;
    if (o[16 + k] != (k < 2 ? in[k] : fall[k]) || o3[k] != (k < 3 ? o[16 + k] : 203)) return 50 + k;
  }
  float tab[64];
  int64_t tab8[64];
  for (int k = 0; k < 64; k++) { tab[k] = 3 * k + 0.5f; tab8[k] = 1000 - 9 * k; }
  struct slice st = {tab, 64}, s8 = {tab8, 64};
  struct { uint32_t i[12]; uint64_t q[4]; } ix;
  for (int k = 0; k < 12; k++) ix.i[k] = (uint32_t)(k * 23 + 5) % 64;
  for (int k = 0; k < 4; k++) ix.q[k] = (uint64_t)(61 - 17 * k);
  struct { float f[12]; int64_t q[4]; } go;
  memset(&go, 0, sizeof go);
  gath(&st, &ix, &go, &s8);
  for (int k = 0; k < 12; k++) if (go.f[k] != tab[ix.i[k]]) return 60 + k;
  for (int k = 0; k < 4; k++) if (go.q[k] != tab8[ix.q[k]]) return 80 + k;
  uint32_t bs[2], s16 = 0, s32 = 0;
  bsum(a, bs);
  for (int k = 0; k < 32; k++) { s32 += a[k]; if (k < 16) s16 += a[k]; }
  return bs[0] != (s16 & 255) || bs[1] != (s32 & 255) ? 90 : 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
}

// x86-64: an intrinsic's argument that a register holds stays there when that register is the name of
// another argument which itself stays in its own register. Under Microsoft x64 `@mm`'s loads take xmm0,
// xmm1 and xmm2: the minimum reads its first argument in xmm1, the template's name of its second, and
// writes over it, so the body holds no move between vector registers. It gives the C result.
@test
fn an_intrinsic_argument_stays_in_another_arguments_name() {
    let lir = M"(lir ptr 8
sym @_mm_min_epu8 fn global
sym @_mm_max_epu8 fn global
sym @mm fn global
fn @mm
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v2i64 v0 align 0
  v3 = load.v2i64 v0+16 align 0
  v4 = load.v2i64 v0+32 align 0
  v5 = call.v2i64 @_mm_min_epu8(v3, v4) : (v2i64, v2i64) -> v2i64
  v6 = call.v2i64 @_mm_max_epu8(v2, v5) : (v2i64, v2i64) -> v2i64
  store v6, v1 align 0
  ret
)";
    for os in ["windows", "linux"] {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index(os, false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
        let mut moves: u32 = 0;
        for i in 0..obj.len() - 2 {
            moves += (obj[i] == 0x0F && (obj[i + 1] == 0x28 || obj[i + 1] == 0x6F) && obj[i + 2] >= 0xC0) as u32;
        }
        assert_eq(moves, 0);
    }
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("x86_64", true) {
        return; // a C driver links it, on a host that runs it
    }
    let drv = M"(#include <stdint.h>
void mm(const uint8_t *, uint8_t *);
int main(void) {
  uint8_t in[48], out[16];
  for (int k = 0; k < 48; k++) in[k] = (uint8_t)(k * 37 + 11);
  mm(in, out);
  for (int k = 0; k < 16; k++) {
    uint8_t m = in[16 + k] < in[32 + k] ? in[16 + k] : in[32 + k];
    if (out[k] != (in[k] > m ? in[k] : m)) return 1 + k;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// arm64, the same rule: `@mm`'s vectors arrive in v0, v1 and v2. The minimum reads its first argument in
// v1, the template's name of its second, which stays in v2, and writes over it; the maximum then reads v0
// and v1 as they are. The body copies no vector register. It gives the C result.
@test
fn an_arm64_intrinsic_argument_stays_in_another_arguments_name() {
    let lir = M"(lir ptr 8
sym @vminq_f32 fn global
sym @vmaxq_f32 fn global
sym @mm fn global
fn @mm
  sig (v4f32, v4f32, v4f32) -> v4f32
b0(v0: v4f32, v1: v4f32, v2: v4f32):
  v3 = call.v4f32 @vminq_f32(v1, v2) : (v4f32, v4f32) -> v4f32
  v4 = call.v4f32 @vmaxq_f32(v0, v3) : (v4f32, v4f32) -> v4f32
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    // Vector register copies (`mov vd.16b, vn.16b`: ORR of a register with itself).
    let mut copies: u32 = 0;
    for r in 0..32u32 {
        copies += elf_text_count(&obj, 0xFFFFFFE0, 0x4EA01C00 | r << 16 | r << 5);
    }
    assert_eq(copies, 0);
    // `fmin v1, v1, v2` (4EA2F421), then `fmax v0, v0, v1` (4E21F400).
    assert_eq(elf_text_count(&obj, 0xFFFFFFFF, 0x4EA2F421), 1);
    assert_eq(elf_text_count(&obj, 0xFFFFFFFF, 0x4E21F400), 1);
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("aarch64", true) {
        return; // a C driver links it, on a host that runs it
    }
    let drv = M"(#include <arm_neon.h>
float32x4_t mm(float32x4_t, float32x4_t, float32x4_t);
int main(void) {
  float a[4] = {1.0f, -2.0f, 7.5f, 0.25f}, b[4] = {3.0f, -9.0f, 8.0f, 0.5f}, c[4] = {2.0f, -1.0f, 9.0f, 0.125f};
  float o[4];
  vst1q_f32(o, mm(vld1q_f32(a), vld1q_f32(b), vld1q_f32(c)));
  for (int k = 0; k < 4; k++) {
    float m = b[k] < c[k] ? b[k] : c[k];
    if (o[k] != (a[k] > m ? a[k] : m)) return 1 + k;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// x86-64 with AVX: a lane select under a lane mask (a comparison's) is one blend, `vblendvps` of float
// lanes and `vpblendvb` of integer ones (VEX.66.0F3A 4A and 4C); under any other mask it selects bits
// (`vpand`). The body gives the C results.
@test
fn an_avx_select_under_a_lane_mask_is_one_blend() {
    let lir = M"(lir ptr 8
sym @pick fn global
fn @pick
  sig (ptr, ptr, ptr) -> void
  cpu 32 917504 9 1028 0 319 1
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v8f32 v0 align 0
  v4 = load.v8f32 v1 align 0
  v5 = vcmp.ogt.v8i32 v3, v4
  v6 = vsel.v8f32 v5, v3, v4
  store v6, v2 align 0
  v7 = load.v16i8 v0+32 align 0
  v8 = load.v16i8 v1+32 align 0
  v9 = vcmp.eq.v16i8 v7, v8
  v10 = load.v16i8 v0+48 align 0
  v11 = vsel.v16i8 v9, v10, v8
  store v11, v2+32 align 0
  v12 = vsel.v16i8 v10, v7, v8
  store v12, v2+48 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // VEX's three-byte form of map 0F3A (the low 5 bits of its second byte: 3), then the opcode.
    let mut floats: u32 = 0;
    let mut bytes: u32 = 0;
    for x in 0..obj.len() - 3 {
        let map3 = obj[x] == 0xC4 && (obj[x + 1] & 0x1F) == 3;
        floats += (map3 && obj[x + 3] == 0x4A) as u32;
        bytes += (map3 && obj[x + 3] == 0x4C) as u32;
    }
    assert_eq(floats, 1);
    assert_eq(bytes, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void pick(const void *, const void *, void *);
int main(void) {
  float a[16], b[16], o[16];
  uint8_t *x = (uint8_t *)a, *y = (uint8_t *)b, *z = (uint8_t *)o;
  for (int k = 0; k < 8; k++) {
    a[k] = (float)(k * 5 % 7) - 3.0f;
    b[k] = (float)(k * 3 % 5) - 2.0f;
  }
  for (int k = 32; k < 64; k++) {
    x[k] = (uint8_t)(k * 37 + 11);
    y[k] = (k % 3) ? (uint8_t)(k * 29 + 5) : x[k];
  }
  pick(a, b, o);
  for (int k = 0; k < 8; k++)
    if (o[k] != (a[k] > b[k] ? a[k] : b[k])) return 1 + k;
  for (int k = 32; k < 48; k++)
    if (z[k] != (x[k] == y[k] ? x[k + 16] : y[k])) return 1 + k;
  for (int k = 48; k < 64; k++)
    if (z[k] != (uint8_t)((x[k - 16] & x[k]) | (y[k - 16] & ~x[k]))) return 1 + k;
  return 0;
}
)";
    assert_eq(run_x64_feature(lir, drv, "avx2", 0), 0);
}

// x86-64: a float's splat and an interleave write over an operand that dies there: the four elements of
// `@four`, each loaded, spread and interleaved in pairs, then the pairs, take no move between vector
// registers (`movaps`, `movdqa`). It gives the C result.
@test
fn x64_splats_and_interleaves_write_over_a_dying_operand() {
    let lir = M"(lir ptr 8
sym @four fn global
fn @four
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.f32 v0 align 2
  v3 = splat.v4f32 v2
  v4 = load.f32 v0+12 align 2
  v5 = splat.v4f32 v4
  v6 = bitcast.v4i32 v3
  v7 = bitcast.v4i32 v5
  v8 = vziplo.v4i32 v6, v7
  v9 = load.f32 v0+4 align 2
  v10 = splat.v4f32 v9
  v11 = load.f32 v0+8 align 2
  v12 = splat.v4f32 v11
  v13 = bitcast.v4i32 v10
  v14 = bitcast.v4i32 v12
  v15 = vziplo.v4i32 v13, v14
  v16 = bitcast.v2i64 v8
  v17 = bitcast.v2i64 v15
  v18 = vziplo.v2i64 v16, v17
  store v18, v1 align 0
  ret
)";
    for os in ["windows", "linux"] {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index(os, false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
        let mut moves: u32 = 0;
        for i in 0..obj.len() - 2 {
            moves += (obj[i] == 0x0F && (obj[i + 1] == 0x28 || obj[i + 1] == 0x6F) && obj[i + 2] >= 0xC0) as u32;
        }
        assert_eq(moves, 0);
    }
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("x86_64", true) {
        return; // a C driver links it, on a host that runs it
    }
    let drv = M"(void four(const float *, float *);
int main(void) {
  float in[4] = {1.5f, -2.0f, 3.25f, 7.0f}, out[4];
  four(in, out);
  return !(out[0] == 1.5f && out[1] == 7.0f && out[2] == -2.0f && out[3] == 3.25f);
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// x86-64: outside a loop, a temporary takes a callee-saved register the body saves already and that holds
// nothing, before a value moves to its slot. `@g`'s loop holds one of its sums in rbx (the arguments and
// the other loop values hold the caller-saved registers); after the loop the third address goes there,
// and one value alone moves to the stack and back (the sum, for a comparison's byte register). It gives
// the C results.
@test
fn x64_temporaries_after_a_loop_take_its_saved_registers() {
    let lir = M"(lir ptr 8
sym @g fn global
fn @g
  sig (ptr, ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4, v4, v4, v4)
b1(v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = ptradd v0, v6 * 8
  v11 = load.i64 v10 align 3
  v12 = add.i64 v7, v11
  v13 = ptradd v1, v6 * 8
  v14 = load.i64 v13 align 3
  v15 = add.i64 v8, v14
  v16 = ptradd v2, v6 * 8
  v17 = load.i64 v16 align 3
  v18 = add.i64 v9, v17
  v19 = add.i64 v6, v5
  v20 = icmp.ult v19, v3
  br v20, b1(v19, v12, v15, v18), b2(v12, v15, v18)
b2(v21: i64, v22: i64, v23: i64):
  v24 = add.i64 v21, v22
  v25 = add.i64 v24, v23
  v26 = ptradd v0, v3 * 1
  v27 = ptradd v1, v3 * 1
  v28 = ptradd v2, v3 * 1
  v29 = icmp.ule v26, v27
  v30 = icmp.ule v27, v28
  v31 = icmp.ule v28, v26
  v32 = or.i8 v29, v30
  v33 = and.i8 v32, v31
  v34 = zext.i64 v33
  v35 = add.i64 v25, v34
  v36 = load.i64 v0 align 3
  v37 = add.i64 v35, v36
  v38 = load.i64 v1 align 3
  v39 = add.i64 v37, v38
  v40 = load.i64 v2 align 3
  v41 = add.i64 v39, v40
  v42 = add.i64 v41, v3
  ret v42
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // `mov` between a general register and a slot (89 or 8B, the operand at rsp: a SIB byte 24).
    let mut slots: u32 = 0;
    for i in 0..obj.len() - 2 {
        slots += ((obj[i] == 0x89 || obj[i] == 0x8B) && obj[i + 1] < 0xC0 && (obj[i + 1] & 7) == 4 && obj[i + 2] == 0x24) as u32;
    }
    assert(slots <= 2, "one value moves to its slot and back");
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("x86_64", true) {
        return; // a C driver links it, on a host that runs it
    }
    let drv = M"(#include <stdint.h>
int64_t g(const int64_t *, const int64_t *, const int64_t *, int64_t);
int main(void) {
  int64_t x[12];
  for (int k = 0; k < 12; k++) x[k] = k + 1;
  if (g(x, x + 4, x + 8, 4) != 78 + 0 + 1 + 5 + 9 + 4) return 1;
  if (g(x + 4, x + 8, x, 4) != 78 + 1 + 5 + 9 + 1 + 4) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// x86-64: a vector sum that commutes writes over the loop's accumulator whichever operand it is: `@acc`'s
// sums take the load first and the accumulator second, and its loop holds no move between vector
// registers (`movaps`, `movdqa`, `movdqu`, or their VEX forms). It gives the C result.
@test
fn x64_vector_accumulators_take_either_operand() {
    let lir = M"(lir ptr 8
sym @acc fn global
fn @acc
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 8
  v4 = load.v4i32 v0 align 2
  v5 = load.v4i32 v0+16 align 2
  jmp b1(v2, v4, v5)
b1(v6: i64, v7: v4i32, v8: v4i32):
  v9 = ptradd v0, v6 * 4
  v10 = load.v4i32 v9 align 2
  v11 = add.v4i32 v10, v7
  v12 = load.v4i32 v9+16 align 2
  v13 = add.v4i32 v12, v8
  v14 = add.i64 v6, v3
  v15 = icmp.ult v14, v1
  br v15, b1(v14, v11, v13), b2
b2:
  v16 = add.v4i32 v13, v11
  v17 = vop.reduce_add.i32 (v16)
  ret v17
)";
    for wide in 0..2u32 {
        let mut obj = Vector::<u8>::new();
        assert(
            object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), wide * WIDE, &mut obj),
            "the object",
        );
        let mut moves: u32 = 0;
        for i in 0..obj.len() - 3 {
            let reg = obj[i + 2] >= 0xC0;
            moves += (obj[i] == 0x0F && (obj[i + 1] == 0x28 || obj[i + 1] == 0x6F) && reg) as u32;
            moves += (obj[i] == 0xC5 && (obj[i + 2] == 0x28 || obj[i + 2] == 0x6F) && obj[i + 3] >= 0xC0) as u32;
        }
        assert_eq(moves, 0);
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int32_t acc(const int32_t *, int64_t);
int main(void) {
  static int32_t a[40];
  int32_t want = 0;
  for (int i = 0; i < 40; i++) a[i] = (i * 37) % 23 - 11;
  for (int i = 0; i < 8; i++) want += a[i];
  for (int i = 0; i < 40; i++) want += a[i];
  return acc(a, 40) != want;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
}

// Microsoft x64: a callee keeps the low 16 bytes of xmm6..xmm15 only, and an AVX body zeroes the upper
// halves before each call (VZEROUPPER). A 32-byte value that lives across a rare block's call in one of
// those registers is stored whole before the call and loaded after it (VMOVDQU of a ymm register at the
// stack pointer). `@keep` gives the C result on the path with the call and on the path without it.
@test
fn wide_vectors_survive_a_rare_blocks_call() {
    let lir = M"(lir ptr 8
sym @ext fn global
sym @keep fn global
fn @keep
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = load.v8f32 v0 align 0
  v4 = fadd.v8f32 v3, v3
  v5 = iconst.i64 0
  v6 = icmp.ne v2, v5
  br v6, b1, b2
b1: unlikely
  v7 = call.i64 @ext(v2) : (i64) -> i64
  jmp b2
b2:
  v8 = fadd.v8f32 v4, v3
  store v8, v1 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), WIDE, &mut obj),
        "the Microsoft x64 object",
    );
    // VEX.256.F3.0F 7F (a store) and 6F (a load) with a base of rsp.
    let mut saves: u32 = 0;
    let mut loads: u32 = 0;
    for i in 0..obj.len() - 5 {
        let ymm_sp = obj[i] == 0xC5 && (obj[i + 1] & 0x7F) == 0x7E && (obj[i + 3] & 0x07) == 4 && obj[i + 4] == 0x24;
        saves += (ymm_sp && obj[i + 2] == 0x7F) as u32;
        loads += (ymm_sp && obj[i + 2] == 0x6F) as u32;
    }
    assert(saves != 0 && loads != 0, "a ymm register saved around the call");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(long long ext(long long x) { return x + 1; }
void keep(const float *, float *, long long);
int main(void) {
  float in[8], o[8];
  for (int k = 0; k < 8; k++) in[k] = k + 1;
  for (int call = 0; call < 2; call++) {
    for (int k = 0; k < 8; k++) o[k] = 0;
    keep(in, o, call);
    for (int k = 0; k < 8; k++) if (o[k] != 3 * in[k]) return 1 + 8 * call + k;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
}

// A `compress_store` whose slice, start and mask live past it in registers of their own: the lane loop's
// temporaries, those three and the count fit the registers an instruction may take (arm64: the length's
// temporary is free again before the count is defined). It gives the C result for each mask.
@test
fn compress_store_with_live_operands_fits_its_registers() {
    let lir = M"(lir ptr 8
sym @cs fn global
fn @cs
  sig (ptr, i64, i64, ptr) -> i64
b0(v0: ptr, v1: i64, v2: i64, v3: ptr):
  v4 = load.v2f32 v3 align 0
  v5 = iconst.i64 1
  v6 = add.i64 v1, v5
  v7 = trunc.i8 v2
  v8 = load.ptr v0 align 3
  v9 = vop.compress_store.i64 (v8, v6, v7, v4)
  v10 = add.i64 v9, v6
  v11 = zext.i64 v7
  v12 = add.i64 v10, v11
  v13 = load.i64 v8+8 align 3
  v14 = add.i64 v12, v13
  ret v14
)";
    for isa in ["aarch64", "x86_64"] {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index(isa, true), 0, &mut obj), isa);
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
struct sl { float *p; uint64_t n; };
long long cs(struct sl **, long long, long long, const float *);
// The runtime's trap of a store past the slice: no call here reaches it.
void __sc_vec_bounds(uint64_t w, uint64_t i, uint64_t n) { __builtin_trap(); }
int main(void) {
  float v[2] = {5, 7};
  for (long long m = 0; m < 4; m++) {
    float out[8] = {0, 0, 0, 0, 0, 0, 0, 0};
    struct sl s = {out, 8}, *ps = &s;
    long long n = (m & 1) + (m >> 1);
    if (cs(&ps, 2, m, v) != n + 3 + m + 8) return 1 + (int)m;
    float a = m & 1 ? 5 : m & 2 ? 7 : 0, b = m == 3 ? 7 : 0;
    if (out[3] != a || out[4] != b || out[2] != 0 || out[5] != 0) return 10 + (int)m;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A scalar into lane 0 of a vector of zeros: arm64 moves it with one FMOV, from a v register (`fmov s, s`)
// or a general one (`fmov s, w`), which clears the lanes above. Every target gives the C result.
@test
fn a_scalar_into_lane_0_of_zeros_is_one_move() {
    let lir = M"(lir ptr 8
sym @z fn global
fn @z
  sig (ptr, ptr, i32) -> void
b0(v0: ptr, v1: ptr, v2: i32):
  v3 = fconst.f32 0x0
  v4 = splat.v4f32 v3
  v5 = load.f32 v0 align 2
  v6 = vinsert.0.v4f32 v4, v5
  store v6, v1 align 0
  v7 = iconst.i32 0
  v8 = splat.v4i32 v7
  v9 = vinsert.0.v4i32 v8, v2
  store v9, v1+16 align 0
  ret
)";
    let mut a64 = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64),
        "the arm64 object",
    );
    assert_eq(elf_text_count(&a64, 0xFFFFFC00, 0x1E204000), 1);
    // No INS of a lane, from a v register (6E000400) or a general one (4E001C00).
    assert_eq(elf_text_count(&a64, 0xFFE08400, 0x6E000400), 0);
    assert_eq(elf_text_count(&a64, 0xFFE0FC00, 0x4E001C00), 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void z(const float *, void *, int32_t);
int main(void) {
  float in = 2.5f;
  struct { float f[4]; int32_t i[4]; } o;
  memset(&o, 0xff, sizeof o);
  z(&in, &o, 7);
  for (int k = 0; k < 4; k++) if (o.f[k] != (k ? 0 : 2.5f) || o.i[k] != (k ? 0 : 7)) return 1 + k;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// The 32-bit words of object `o` at 4-byte offsets that equal `w`.
const fn word_count(o: &Vector<u8>, w: u32) u32 {
    let mut n: u32 = 0;
    for k in 0..o.len() / 4 {
        n += (le_at(o, 4 * k, 4) as u32 == w) as u32;
    }
    return n;
}

// A constant-time body runs with PSTATE.DIT on: at its entry it saves DIT, sets it unless it is set and
// waits for it (ISB); at its return it clears it unless it was set. On Linux the start-up's byte
// `__sc_dit` (HWCAP_DIT) guards both, a CBZ past each; macOS sets it on every CPU. The plain body and an
// x86-64 object have none of it. On an arm64 host the body reads DIT on, its caller off before and after,
// and on Linux nothing changes when the byte is 0.
@test
fn a_constant_time_body_runs_with_dit_on() {
    let lir = M"(lir ptr 8
sym @ct fn global
sym @plain fn global
sym @probe fn global
fn @ct
  sig (i64) -> i64
  ct
b0(v0: i64):
  v1 = call.i64 @probe() : () -> i64
  v2 = add.i64 v1, v0
  ret v2
fn @plain
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @probe() : () -> i64
  v2 = add.i64 v1, v0
  ret v2
)";
    let mrs: u32 = 0xD53B42B0;
    let set: u32 = 0xD503415F;
    let clear: u32 = 0xD503405F;
    let isb: u32 = 0xD5033FDF;
    let a64 = tgt::axis_index("aarch64", true);
    let mut lin = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), a64, DIT, &mut lin), "the Linux object");
    for w in [mrs, set, clear, isb] {
        assert_eq(word_count(&lin, w), 1);
    }
    // CBZ w16 past MRS, STR, TBNZ, MSR and ISB; past LDR, TBNZ and MSR. TBNZ x16 #24 past MSR and ISB; past MSR.
    assert_eq(word_count(&lin, 0x340000D0), 1);
    assert_eq(word_count(&lin, 0x34000090), 1);
    assert_eq(word_count(&lin, 0x37C00070), 1);
    assert_eq(word_count(&lin, 0x37C00050), 1);
    let mut mac = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("macos", false), a64, DIT, &mut mac), "the macOS object");
    for w in [mrs, set, clear, isb] {
        assert_eq(word_count(&mac, w), 1);
    }
    assert_eq(word_count(&mac, 0x340000D0) + word_count(&mac, 0x34000090), 0);
    let mut off = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut off), "the object without DIT");
    assert_eq(word_count(&off, mrs) + word_count(&off, set), 0);
    if !cli::has_cc() || tgt::host_isa() != a64 {
        return; // the driver runs on arm64
    }
    let drv = M"(#include <stdint.h>
#ifdef __linux__
#include <sys/auxv.h>
unsigned char __sc_dit;
#endif
int64_t ct(int64_t);
int64_t plain(int64_t);
int64_t probe(void) {
  uint64_t v;
  __asm__ volatile("mrs %0, S3_3_C4_C2_5" : "=r"(v));
  return (int64_t)(v >> 24 & 1);
}
int main(void) {
  int64_t want = 1;
#ifdef __linux__
  want = (getauxval(AT_HWCAP) >> 24) & 1;
  __sc_dit = (unsigned char)want;
#endif
  if (probe() != 0 || plain(0) != 0) return 1;
  if (ct(0) != want) return 2;
  if (probe() != 0) return 3;
#ifdef __linux__
  __sc_dit = 0;
  if (ct(0) != 0 || probe() != 0) return 4;
#endif
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, DIT), 0);
}

// Fills of constant sizes: zero, a constant byte and a run-time byte, at offsets the pair forms reach and
// at offsets they do not, of sizes past and between the 32- and 16-byte chunks (`mem_block`).
@test
fn fills_of_constant_sizes_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @fz128 fn global
sym @fc44 fn global
sym @fv100 fn global
sym @fv56 fn global
sym @fc24 fn global
fn @fz128
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i8 0
  v2 = iconst.i64 128
  memset v0, v1, v2
  ret
fn @fc44
  sig (ptr) -> void
b0(v0: ptr):
  v1 = ptradd v0+4
  v2 = iconst.i8 -85
  v3 = iconst.i64 44
  memset v1, v2, v3
  ret
fn @fv100
  sig (ptr, i8) -> void
b0(v0: ptr, v1: i8):
  v2 = iconst.i64 100
  memset v0, v1, v2
  ret
fn @fv56
  sig (ptr, i8) -> void
b0(v0: ptr, v1: i8):
  v2 = ptradd v0+8
  v3 = iconst.i64 56
  memset v2, v1, v3
  ret
fn @fc24
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i8 90
  v2 = iconst.i64 24
  memset v0, v1, v2
  ret
)";
    let drv = M"(#include <stdint.h>
void fz128(uint8_t *);
void fc44(uint8_t *);
void fv100(uint8_t *, int8_t);
void fv56(uint8_t *, int8_t);
void fc24(uint8_t *);
static uint8_t m[160];
static void init(void) { for (int i = 0; i < 160; i++) m[i] = 7; }
static int check(int lo, int hi, uint8_t v) {
  for (int i = 0; i < 160; i++) if (m[i] != (i >= lo && i < hi ? v : 7)) return 1;
  return 0;
}
int main(void) {
  init(); fz128(m + 16); if (check(16, 144, 0)) return 1;
  init(); fc44(m + 16); if (check(20, 64, 0xAB)) return 2;
  init(); fv100(m + 16, (int8_t)0xC3); if (check(16, 116, 0xC3)) return 3;
  init(); fv56(m + 16, 0x11); if (check(24, 80, 0x11)) return 4;
  init(); fc24(m + 16); if (check(16, 40, 0x5A)) return 5;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}
