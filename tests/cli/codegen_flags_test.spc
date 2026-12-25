// The optimization levels and code-generation flags on the command line (`-O<level>`, `-f<flag>`,
// `-fno-<flag>`): each reaches the build, changes its code, and keeps what the program prints.
import tests::cli_harness as cli;
import tests::platform::platform_harness as ph;

// A program each flag changes: a counted loop (unrolling), a loop with bounds checks (versioning), a loop
// with a branch on a parameter (unswitching), a reduction over a slice (vectorization), a loop that
// writes floats through a struct's pointer and reads its integer length through a raw pointer, which
// only the type tags keep apart (strict aliasing; a `&Buf` is read-only without them), a small and a
// mid-sized callee (inlining), leaf functions (the frame pointer), slots (the stack protector) and float
// arithmetic whose rewrites stay exact (the float flags).
const PROGRAM: str = M"(import stdio;

@noinline
fn sum4(a: []i64) i64 {
    let mut s: i64 = 0;
    for i in 0..4usize {
        s += a[i] * (i as i64 + 1);
    }
    return s;
}

@noinline
fn dot(a: []i64, b: []i64, n: usize) i64 {
    let mut s: i64 = 0;
    for i in 0..n {
        s += a[i] * b[i];
    }
    return s;
}

@noinline
fn scale(a: []mut i64, n: usize, neg: bool) {
    for i in 0..n {
        if neg {
            a[i] = -a[i];
        } else {
            a[i] = a[i] * 3;
        }
    }
}

fn tiny(x: i64) i64 {
    return x + 1;
}

fn mid(x: i64, y: i64) i64 {
    let a = x * 7 + y;
    let b = a ^ (x >> 3);
    let c = b * 11 - y * 5;
    let d = c + (a & 1023);
    return d * 3 + (b | 7) - (c >> 2);
}

@noinline
fn fold(a: []i64) i64 {
    let mut s: i64 = 0;
    for i in 0..a.len() {
        s += a[i];
    }
    return s;
}

struct Buf {
    pub data: *mut f64,
    pub n: usize,
}

@noinline
fn spread(b: *const Buf, x: f64) {
    let mut i: usize = 0;
    while i < unsafe (*b).n {
        unsafe (*b).data[i] = x * i as f64;
        i += 1;
    }
}

@noinline
fn mix(x: f64, y: f64) f64 {
    return x * y + x / 6.0;
}

fn main() i32 {
    let mut a: [i64; 5] = [1, 2, 3, 4, 5];
    let b: [i64; 5] = [5, 4, 3, 2, 1];
    scale(a, 5, true);
    scale(a, 3, false);
    let mut f: [f64; 4] = [0.0, 0.0, 0.0, 0.0];
    let buf = Buf { data: &mut f[0], n: 4 };
    spread(&buf, 1.5);
    let _ = unsafe stdio::printf(
        "%d %d %d %d %.1f %d %.1f\n",
        sum4(a) as i32,
        dot(a, b, 5) as i32,
        tiny(a[4]) as i32,
        mid(a[0], a[1]) as i32,
        mix(f[2], 5.0),
        fold(a) as i32,
        f[3],
    );
    return 0;
}
)";

// Build `main.spc` of project `p` with `flags` (and optional `SC_LIR_PRINT=<lir_fn>`) into `<dir>/prog`
// (one file name: a Mach-O signature holds it); its binary bytes, runtime output, and build output.
fn built_lir(p: &cli::Proj, flags: str, dir: str, lir_fn: str) (String, String, cli::CliResult) {
    let root = p.dir();
    p.mkfile(format("{}/.keep", dir).as_str(), "");
    let args = format("build --no-lint -fno-prove {} main.spc -o {}/prog", flags, dir);
    let b = if lir_fn.len() != 0 {
        cli::superc_env_in(root, "SC_LIR_PRINT", lir_fn, &args)
    } else {
        cli::superc_in(root, &args)
    };
    assert(b.ok(), flags);
    let exe = format("{}/{}/prog{}", root, dir, unsafe str::from_cstr(cli::binext()));
    let r = cli::exe_env_in(&exe, root, "SC_NONE", "", "");
    assert(r.ok(), flags);
    return (ph::read_text(&exe), String::from_str(unsafe str::from_cstr(r.out)), b);
}

fn built(p: &cli::Proj, flags: str, dir: str) (String, String) {
    let (bin, out, _) = built_lir(p, flags, dir, "");
    return (bin, out);
}

// Each optimization level builds distinct code and prints the same; at `-O3` turning one flag off (or
// the protector / float rewrites on) changes the code and produces the expected pass effect; on ELF
// `-fno-plt` calls through address slots. Shares one project so `-O0`, `-O2`, and `-O3` build once.
@test
fn levels_and_flags_reach_the_build() {
    let p = cli::proj_new();
    p.mkfile("main.spc", PROGRAM);
    let levels: []str = ["-O0", "-O1", "-O2", "-O3", "-Os", "-Oz"];
    let mut bins = Vector::<String>::new();
    let mut want = String::new();
    for k in 0..levels.len() {
        let (bin, out, b) = built_lir(
            &p,
            levels[k],
            format("b{}", k).as_str(),
            if k == 3 {
                "__sc_user_main"
            } else {
                ""
            },
        );
        if k == 0 {
            assert(out.as_str().contains("-58 -79 -4 3891 15.5 -27 4.5"), out.as_str());
            want = out;
        } else {
            assert(out.as_str() == want.as_str(), levels[k]);
        }
        if k == 3 {
            assert(!b.out_has("tiny") && !b.out_has("mid"), "-O3 inlines both tiny and mid");
        }
        bins.push(bin);
    }
    for i in 0..bins.len() {
        for j in i + 1..bins.len() {
            assert(bins.at(i).as_str() != bins.at(j).as_str(), levels[j]);
        }
    }

    // Reuse `-O2` (index 2) to verify `-fno-plt` on ELF vs other formats.
    let (noplt, noplt_out) = built(&p, "-O2 -fno-plt", "noplt");
    assert(noplt_out.as_str() == want.as_str(), "-fno-plt");
    assert(noplt.as_str() != bins.at(2).as_str() == (PLATFORM == Platform::Linux), "-fno-plt");

    // Reuse `-O3` (index 3) as the base for every single-flag toggle.
    let base = bins.at(3).as_str();
    let flags: []str = [
        "-fno-omit-frame-pointer",
        "-fno-inline",
        "-fno-inline-functions",
        "-fno-unroll-loops",
        "-fno-unswitch-loops",
        "-fno-version-loops-for-bounds",
        "-fno-vectorize",
        "-fno-strict-aliasing",
        "-fstack-protector-strong",
        "-ffast-math",
        "-freciprocal-math",
    ];
    for k in 0..flags.len() {
        let lir_fn = if flags[k] == "-fno-inline" || flags[k] == "-fno-inline-functions" {
            "__sc_user_main"
        } else if flags[k] == "-fno-vectorize" {
            "fold"
        } else if flags[k] == "-ffast-math" || flags[k] == "-freciprocal-math" {
            "mix"
        } else {
            ""
        };
        let (bin, out, b) = built_lir(&p, format("-O3 {}", flags[k]).as_str(), format("f{}", k).as_str(), lir_fn);
        assert(out.as_str() == want.as_str(), flags[k]);
        assert(bin.as_str() != base, flags[k]);
        if flags[k] == "-fno-inline" {
            assert(b.out_has("tiny") && b.out_has("mid"), "-fno-inline keeps both calls");
        } else if flags[k] == "-fno-inline-functions" {
            assert(!b.out_has("tiny") && b.out_has("mid"), "-fno-inline-functions inlines tiny but keeps mid");
        } else if flags[k] == "-fno-vectorize" {
            assert(!b.out_has("vop."), "-fno-vectorize keeps fold scalar");
        } else if flags[k] == "-freciprocal-math" {
            assert(!b.out_has("fdiv.f64") && b.out_has("fmul.f64"), "-freciprocal-math replaces fdiv with fmul");
        } else if flags[k] == "-ffast-math" {
            assert(!b.out_has("fdiv.f64"), "-ffast-math eliminates fdiv");
        }
    }
    // The last flag wins: on, then off again, is the base.
    let (same, _) = built(&p, "-O3 -fno-unroll-loops -funroll-loops", "again");
    assert(same.as_str() == base, "-funroll-loops after -fno-unroll-loops");
}

// A function whose stack memory overflows past its slots stops at its return under a stack protector;
// without an overflow it runs as before.
@test
fn the_stack_protector_stops_an_overflow() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import stdio;
import stdlib;

@noinline
fn smash(n: usize) u64 {
    let mut buf: [u8; 16] = [0u8; 16];
    let p = ((&mut buf) as *mut [u8; 16]) as *mut u8;
    for i in 0..n {
        unsafe *(p + i) = 0x41;
    }
    return unsafe *p;
}

fn main() i32 {
    let n = unsafe stdlib::atoi(stdlib::getenv("N")) as usize;
    let _ = unsafe stdio::printf("%d\n", smash(n) as i32);
    return 0;
}
)",
    );
    let root = p.dir();
    let b = cli::superc_in(root, "build -O2 -fstack-protector-strong main.spc -o guarded");
    assert(b.ok(), "build");
    let exe = format("{}/guarded{}", root, unsafe str::from_cstr(cli::binext()));
    let fine = cli::exe_env_in(&exe, root, "N", "8", "");
    assert(fine.ok() && fine.out_has("65"), "no overflow");
    // The canary's check aborts; without it the overwritten frame record or return address ends the run
    // with a fault instead.
    let smashed = cli::exe_env_in(&exe, root, "N", "64", "");
    if !cli::aborted(smashed.exit) {
        eprintln("the overflow ended with exit {}", smashed.exit);
    }
    assert(cli::aborted(smashed.exit), "the overflow stops at the canary check");
}

// `-march` names the CPU as `--target-cpu` does: an unknown one is refused by the same check.
@test
fn march_is_target_cpu() {
    let p = cli::proj_new();
    p.mkfile("main.spc", "fn main() i32 {\n    return 0;\n}\n");
    let r = cli::superc_in(p.dir(), "build -march=no-such-cpu main.spc -o b");
    assert(r.exit != 0 && r.out_has("unknown target CPU 'no-such-cpu'"), "-march");
}

// `-mcpu` is an alias for `--target-cpu` and accepts `native` on the host architecture while rejecting
// cross-architecture `native` and unknown CPU names.
@test
fn mcpu_and_native_target_cpu() {
    let p = cli::proj_new();
    p.mkfile("main.spc", "fn main() i32 {\n    return 0;\n}\n");
    let bad = cli::superc_in(p.dir(), "build -mcpu=no-such-cpu main.spc -o b");
    assert(bad.exit != 0 && bad.out_has("unknown target CPU 'no-such-cpu'"), "-mcpu unknown");
    let nat = cli::superc_in(p.dir(), "build -mcpu=native main.spc -o b_nat");
    assert(nat.ok(), "-mcpu=native");
    let cross = cli::superc_in(p.dir(), "build --target=wasm --arch=wasm32 -mcpu=native main.spc -o b_wasm");
    assert(
        cross.exit != 0 && cross.out_has("target CPU 'native' requires the host instruction set"),
        "-mcpu=native cross",
    );
}
