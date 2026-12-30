// Shared native codegen test helpers and runners for tests/codegen/native_test/.
import lir::ir as *;
import lir::parse as lparse;
import lir::verify as verify;
import target::native as nat;
import target::table as tgt;
import codegen::obj as ob;
import tests::cli_harness as cli;
import tests::codegen::lir_harness as lh;
import std::platform::fs;
import std::platform::process;
import stdio;
import stdlib;

// The package options a test may set (`object_of`): sibling calls (`Package.tail`), 32-byte vectors
// (`Package.vector`: x86-64's ymm registers with AVX2), binary16 instructions (`Package.half`: arithmetic
// on macOS arm64, whose every processor has FEAT_FP16, else conversions), 64-byte vectors (x86-64's zmm
// registers with AVX-512), `popcnt`, SSE4.1's roundings (`Package.sse41`), arm64's LSE atomics and RCpc
// acquire loads (`Package.lse`, `Package.rcpc`); equal edges of a body sharing one record, as the
// optimizer's rewrites may leave them (`SHARE`); no frame pointer kept (`Package.omit_fp`); a fused
// multiply-add (`Package.fma`: x86-64's FMA3); x86-64's `lzcnt` (`Package.lzcnt`); loops at 16-byte
// boundaries in functions placed by their lines (`Package.align_loops`, `Package.fit_lines`); arm64's
// FEAT_CSSC (`Cpu.cssc`); x86-64's BMI1, BMI2 and MOVBE together (`Cpu.bmi1`, `Cpu.bmi2`, `Cpu.movbe`);
// the dot products of bytes and of signed 2-byte lanes (`Cpu.vec_dot`); arm64's SVE predicates
// (`Cpu.vpred`); and functions in sections of their own (`Package.split`).
pub(module) const TAIL: u32 = 1;
pub(module) const WIDE: u32 = 2;
pub(module) const HALF: u32 = 4;
pub(module) const Z512: u32 = 8;
pub(module) const POPCNT: u32 = 16;
pub(module) const SSE41: u32 = 32;
pub(module) const LSE: u32 = 64;
pub(module) const RCPC: u32 = 128;
pub(module) const SHARE: u32 = 256;
pub(module) const OMIT_FP: u32 = 512;
pub(module) const FMA: u32 = 1024;
pub(module) const LZCNT: u32 = 2048;
pub(module) const LINES: u32 = 4096;
pub(module) const CSSC: u32 = 8192;
pub(module) const BMI: u32 = 16384;
pub(module) const DOT: u32 = 32768;
pub(module) const RELAXED: u32 = 65536;
pub(module) const LSE_RT: u32 = 131072;
pub(module) const DIT: u32 = 262144;
pub(module) const CSSC_RT: u32 = 524288;
pub(module) const V3_RT: u32 = 1048576;
pub(module) const VPRED: u32 = 2097152;
pub(module) const SPLIT: u32 = 4194304;
pub(module) const VNNI: u32 = 8388608;

// Compile LIR `text` natively on the host, link it with C `driver` and run it; the exit code, or -1 when
// a step failed (the failure on stderr). 0 on a host without a native backend.
pub(module) fn run_native(text: str, driver: str) i32 {
    return run_native_with(text, driver, 0);
}

// `run_native` with package options `opts` (TAIL, WIDE, HALF, Z512, POPCNT).
// When `SC_TEST_ROSETTA=1` is set on macOS arm64, target-neutral tests also compile through the SysV
// x86-64 native backend (`x64mir`/`greedy_ra`/`x64gen`) into a Mach-O x86-64 object and run under
// Rosetta 2 (`arch -x86_64`).
pub(module) fn run_native_with(text: str, driver: str, opts: u32) i32 {
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return 0;
    }
    let rc = run_lir(text, driver, tgt::host_os(), tgt::host_isa(), unsafe str::from_cstr(cli::cc_name()), "", opts);
    if rc != 0 {
        return rc;
    }
    if rosetta_enabled() && rosetta_eligible(text, driver, opts) {
        return run_rosetta_with(text, driver, opts);
    }
    return 0;
}

pub(module) fn rosetta_enabled() bool {
    if tgt::host_os() != tgt::axis_index("macos", false) || tgt::host_isa() != tgt::axis_index("aarch64", true) {
        return false;
    }
    let e = stdlib::getenv("SC_TEST_ROSETTA");
    if e == null {
        return false;
    }
    let s = unsafe str::from_cstr(e);
    return s.len() != 0 && s != "0";
}

pub(module) const fn rosetta_eligible(text: str, driver: str, opts: u32) bool {
    let unsupported = HALF | WIDE | Z512 | POPCNT | LSE | RCPC | FMA | LZCNT | CSSC | BMI | DOT | RELAXED | LSE_RT | DIT | CSSC_RT | V3_RT | VPRED | VNNI;
    if (opts & unsupported) != 0 {
        return false;
    }
    if text.contains(" tls") || text.contains("\tasm ") || text.contains("  asm ") || text.contains("sys.") || text.contains(
        "section \"",
    ) || text.contains("bitrev.") {
        return false;
    }
    if driver.contains("__aarch64__") || driver.contains("__x86_64__") || driver.contains("__linux__") || driver.contains(
        "arm_neon.h",
    ) {
        return false;
    }
    return true;
}

// Compile LIR `text` through the SysV x86-64 native backend into a Mach-O x86-64 object, link with
// `cc -arch x86_64`, and run under Rosetta 2 (`arch -x86_64`). 0 when `SC_TEST_ROSETTA` is unset.
pub(module) fn run_rosetta_with(text: str, driver: str, opts: u32) i32 {
    if !rosetta_enabled() {
        return 0;
    }
    let cc = format("{} -arch x86_64", unsafe str::from_cstr(cli::cc_name()));
    return run_lir(
        text,
        driver,
        tgt::axis_index("macos", false),
        tgt::axis_index("x86_64", true),
        &cc,
        "arch -x86_64 ",
        opts,
    );
}

// `run_native` with 32-byte vectors on an x86-64 host: the driver's `main` (`int main(void) {`) returns 0
// first on a processor without AVX2. 0 on another host.
pub(module) fn run_wide(text: str, driver: str) i32 {
    return run_x64_feature(text, driver, "avx2", WIDE);
}

// `run_native` with `popcnt` on an x86-64 host: the driver's `main` returns 0 first on a processor without
// it. 0 on another host.
pub(module) fn run_popcnt(text: str, driver: str) i32 {
    return run_x64_feature(text, driver, "popcnt", POPCNT);
}

// `run_native` with SSE4.1 on an x86-64 host (or macOS arm64 under `SC_TEST_ROSETTA=1`), as `run_popcnt`.
pub(module) fn run_sse41(text: str, driver: str) i32 {
    if rosetta_enabled() && rosetta_eligible(text, driver, SSE41) {
        return run_rosetta_with(text, driver, SSE41);
    }
    return run_x64_feature(text, driver, "sse4.1", SSE41);
}

// `run_native` with SVE predicates (`Cpu.vpred`) on an arm64 Linux host: the driver's `main` returns 0 first
// on a processor without SVE (`getauxval(AT_HWCAP)`'s HWCAP_SVE). 0 on another host, which has no SVE
// outside streaming mode (macOS) or no runner for it.
pub(module) fn run_sve(text: str, driver: str) i32 {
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
pub(module) fn run_x64_feature(text: str, driver: str, name: str, opt: u32) i32 {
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
pub(module) fn run_fma(text: str, driver: str) i32 {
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
pub(module) fn run_bmi(text: str, driver: str) i32 {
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
pub(module) fn run_v3(text: str, driver: str) i32 {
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

// `run_native` with 64-byte vectors on an x86-64 host: under the emulator command `SC_SDE` names (Intel
// SDE, as CI's AVX-512 lane runs), else the driver's `main` returns 0 first on a processor without
// AVX-512 BW. 0 on another host.
pub(module) fn run_zmm(text: str, driver: str) i32 {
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

pub(module) fn run_wasm_with(text: str, driver: str, opts: u32) i32 {
    let sdk = stdlib::get_env("WASI_SDK_PATH").unwrap_or(String::new());
    if sdk.len() == 0 {
        return 0;
    }
    let t = if text.starts_with("lir ptr 4\n") {
        String::from_str(text)
    } else {
        assert(text.starts_with("lir ptr 8\n"), "the text's header");
        format("lir ptr 4\n{}", text.slice(10, text.len()))
    };
    let cc = format("\"{}/bin/clang\" --target=wasm32-wasip1", sdk.as_str());
    return run_lir(
        &t,
        driver,
        tgt::axis_index("wasm", false),
        tgt::axis_index("wasm32", true),
        &cc,
        "wasmtime run ",
        opts,
    );
}

// `run_native` for wasm32, its pointers 4 bytes in place of the text's 8: the wasi-sdk's clang links,
// wasmtime runs. 0 without WASI_SDK_PATH.
pub(module) fn run_wasm(text: str, driver: str) i32 {
    return run_wasm_with(text, driver, 0);
}

// `run_wasm` with relaxed SIMD (`Cpu.relaxed`); 0 without WASI_SDK_PATH.
pub(module) fn run_wasm_relaxed(text: str, driver: str) i32 {
    return run_wasm_with(text, driver, RELAXED);
}

// Compile LIR `text` for `(os, isa)` into object `obj`, with package options `opts` (TAIL, WIDE, HALF, Z512, POPCNT);
// whether it did (the failure on stderr).
pub(module) fn object_of(text: str, os: i32, isa: i32, opts: u32, obj: &mut Vector<u8>) bool {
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
    p.split = if (opts & SPLIT) != 0 {
        ob::SPLIT_FUNCS
    } else {
        0u8
    };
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
    p.cpu.vnni = (opts & VNNI) != 0;
    p.cpu.dot_sum = (opts & (DOT | VNNI)) != 0;
    p.cpu.vec_dot = if (opts & (DOT | VNNI)) != 0 || p.cpu.vtbl {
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
            lh::share_edges(p.bodies.index_mut(d));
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
    // The thunks `prepare` adds compile too. For Mach-O x86-64 Rosetta verification, prepare with
    // Linux SysV x86-64 ABI and write Mach-O x86-64.
    let x64_macho = os == tgt::axis_index("macos", false) && isa == tgt::axis_index("x86_64", true);
    let prep_os = if x64_macho {
        tgt::axis_index("linux", false)
    } else {
        os
    };
    if !nat::prepare(&mut p, prep_os, isa, &mut err) {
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
    let ok = if x64_macho {
        nat::object_x64_macho(&p, fs_[0..fs_.len()], ds[0..ds.len()], "", obj, &mut err)
    } else {
        nat::object(&p, os, isa, fs_[0..fs_.len()], ds[0..ds.len()], "", obj, &mut err)
    };
    if !ok {
        eprint("native: {}\n", err.as_str());
        return false;
    }
    return true;
}

// `text` with each function symbol of the package that `driver` names marked `used`: C reaches it by name,
// so it takes the C convention (Microsoft x64 passes an aggregate of 9 to 16 bytes by reference, where
// Super-C's own convention takes two registers: `x64gen::sc_conv`).
pub(module) fn c_reached(text: str, driver: str) String {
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
pub(module) const fn names(c: str, name: str) bool {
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

pub(module) const fn ident_byte(c: u8) bool {
    return c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' || c == b'_';
}

// Compile LIR `text` for `(os, isa)` (with package options `opts`), link it with C `driver` by C compiler
// command `cc` and run the program through command prefix `runner`; the exit code, or -1 when a step
// failed (the failure on stderr).
pub(module) fn run_lir(text: str, driver: str, os: i32, isa: i32, cc: str, runner: str, opts: u32) i32 {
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

// How many 32-bit words of the `.text` section of ELF object `o` have bits `mask` equal to `want`.
pub(module) const fn elf_text_count(o: &Vector<u8>, mask: u32, want: u32) u32 {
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

// `elf_text_count` over every text section (`elf_texts`: `.text` and `.text.<name>`).
pub(module) fn elf_texts_count(o: &Vector<u8>, mask: u32, want: u32) u32 {
    let mut texts = Vector::<(usize, usize)>::new();
    elf_texts(o, &mut texts);
    let mut n: u32 = 0;
    for k in 0..texts.len() {
        let (at, size) = texts[k];
        for w in 0..size / 4 {
            n += ((le_at(o, at + w * 4, 4) as u32 & mask) == want) as u32;
        }
    }
    return n;
}

// The file offset and size of the `.text` section of ELF object `o`.
pub(module) const fn elf_text(o: &Vector<u8>) (usize, usize) {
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
pub(module) const fn elf_rodata_rels(o: &Vector<u8>) (u32, u32) {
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
pub(module) const fn le_at(o: &Vector<u8>, at: usize, n: usize) u64 {
    let mut v: u64 = 0;
    for k in 0..n {
        v |= o[at + k] as u64 << (8 * k) as u64;
    }
    return v;
}

// Whether `bytes` holds `seq` at some offset.
pub(module) const fn holds(bytes: &Vector<u8>, seq: []u8) bool {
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

// Whether `bytes` holds an x86-64 `movaps` between two registers (0F 28, a register ModRM byte).
pub(module) const fn movaps_rr(bytes: &Vector<u8>) bool {
    for at in 0..bytes.len() - 2 {
        if bytes[at] == 0x0F && bytes[at + 1] == 0x28 && bytes[at + 2] >= 0xC0 {
            return true;
        }
    }
    return false;
}

// Whether `bytes` holds an x86-64 64-bit `mov` between a register and `[rsp + d]` (REX.W 89 or 8B, a
// ModRM byte with a SIB byte of rsp alone).
pub(module) const fn rsp_moves(bytes: &Vector<u8>) bool {
    for at in 0..bytes.len() - 3 {
        let r = bytes[at];
        let m = bytes[at + 2];
        if (r & 0xF8) == 0x48 && (bytes[at + 1] == 0x89 || bytes[at + 1] == 0x8B) && m < 0xC0 && (m & 7) == 4 && bytes[at + 3] == 0x24 {
            return true;
        }
    }
    return false;
}

// Whether `bytes` holds an x86-64 64-bit copy between two registers (REX.W 89 or 8B, a register ModRM
// byte) but the frame's `mov rbp, rsp`.
pub(module) const fn reg_copies(bytes: &Vector<u8>) bool {
    for at in 0..bytes.len() - 2 {
        let m = bytes[at + 2];
        if (bytes[at] & 0xFA) == 0x48 && (bytes[at + 1] == 0x89 || bytes[at + 1] == 0x8B) && m >= 0xC0 && !(bytes[at] == 0x48 && bytes[at + 1] == 0x89 && m == 0xE5) {
            return true;
        }
    }
    return false;
}

// The file offset and size of each code section of ELF object `o` (`.text` and each function's
// `.text.<name>`) into `out`.
pub(module) fn elf_texts(o: &Vector<u8>, out: &mut Vector<(usize, usize)>) {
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

// The little-endian `n`-byte word at byte `at` of `b`.
pub(module) const fn word_at(b: &Vector<u8>, at: u32, n: u32) u32 {
    let mut w: u32 = 0;
    for k in 0..n {
        w |= b[(at + k) as usize] as u32 << 8 * k;
    }
    return w;
}

// The file offset of the raw data of the COFF section named `name` of object `b`, its size in the high
// half; 0 when there is none.
pub(module) const fn coff_section(b: &Vector<u8>, name: str) u64 {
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

// Whether `obj` holds a 4-byte little-endian word `w` with `w & mask == want`.
pub(module) const fn holds_word(obj: &Vector<u8>, mask: u32, want: u32) bool {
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

// Whether `obj` holds a 256-bit VEX instruction of map 0F3A with prefix 66 (C4, map 3, L 1, pp 01), opcode
// `op`, of registers (ModRM mod 3) and immediate `imm`.
pub(module) const fn holds_vex3(obj: &Vector<u8>, op: u8, imm: u8) bool {
    for i in 0..obj.len() - 5 {
        if obj[i] == 0xC4 && (obj[i + 1] & 0x1F) == 3 && (obj[i + 2] & 0x07) == 0x05 && obj[i + 3] == op && obj[i + 4] >= 0xC0 && obj[i + 5] == imm {
            return true;
        }
    }
    return false;
}

// The 32-bit words of object `obj` that are `val` under `mask`: an arm64 instruction's count.
pub(module) const fn a64_words(obj: &Vector<u8>, mask: u32, val: u32) u32 {
    let mut n: u32 = 0;
    let mut at: usize = 0;
    while at + 4 <= obj.len() {
        let w = obj[at] as u32 | obj[at + 1] as u32 << 8 | obj[at + 2] as u32 << 16 | obj[at + 3] as u32 << 24;
        n += ((w & mask) == val) as u32;
        at += 4;
    }
    return n;
}

// The `mov r64, r64` instructions in x86-64 object `obj` (REX.W 89 /r with two registers).
pub(module) const fn x64_copies(obj: &Vector<u8>) u32 {
    let mut n: u32 = 0;
    let mut at: usize = 0;
    while at + 3 <= obj.len() {
        let rex = obj[at];
        n += ((rex == 0x48 || rex == 0x49 || rex == 0x4C || rex == 0x4D) && obj[at + 1] == 0x89 && obj[at + 2] >= 0xC0) as u32;
        at += 1;
    }
    return n;
}

// The functions (type FUNC) of ELF object `o`: each one's offset in its section and its size.
pub(module) fn elf_funcs(o: &Vector<u8>) Vector<(usize, usize)> {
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

// Whether object `o` holds the NUL-terminated name `nm` (its string table).
pub(module) fn holds_name(o: &Vector<u8>, nm: str) bool {
    let mut z = Vector::<u8>::new();
    for i in 0..nm.len() {
        z.push(nm.byte_at(i));
    }
    z.push(0);
    return holds(o, z[0..z.len()]);
}
