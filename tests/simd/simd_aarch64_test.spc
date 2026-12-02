// Vector code on aarch64 (Neon in every build): the C of a program without vectors does not depend on
// the optional features; vector operations lower to the instructions of their backend entries; a float
// tree reduction adds halves, not adjacent pairs; the operations of `std::simd::aarch64` match scalar
// models and need their features; every memory binding of ffi/arm_neon.spc states its range; and
// `std::cpu::detect` reports the machine's features. The host checks run on an aarch64 host only.
import tests::harness as h;
import tests::cli_harness as cli;
import driver_shim as shim;
import std::cpu;
import std::cpu::detect as detect;
import std::parallel::thread as thread;
import std::simd::aarch64 as a64;

fn aarch64_host() bool {
    return unsafe shim::sc_host_arch() == 1 && !h::simd_lane();
}

// The emitted tree of `p`'s `main.spc` built with `flags`: its manifest (every output file's content
// hash) and main.c.
fn emitted_in(p: &cli::Proj, flags: str) String {
    let r = p.compile_flags(flags, "main.spc");
    assert(r.ok(), flags);
    let root = p.dir();
    let mut t = cli::read_text(format("{}/build/debug/raw/__sc_manifest", root).as_str());
    t.push_str(cli::read_text(format("{}/build/debug/raw/main.c", root).as_str()).as_str());
    return t;
}

@test
fn a_program_without_vectors_emits_the_same_c() {
    if !aarch64_host() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "fn main(args: Vector<str>) i32 {\n    let v = [1, 2, 3];\n    return unsafe v[args.len() % 3] - 2;\n}\n",
    );
    let a = emitted_in(&p, "");
    assert(
        a.len() != 0 && a.as_str() == emitted_in(&p, "--target-feature=+i8mm,+bf16").as_str(),
        "the features change nothing",
    );
}

// The in-process harness loads the backend and plans its entries as a build does, so its C checks see
// the code an aarch64 build runs (including when vectors are named only through an aliased import).
@test
fn harness_c_calls_the_backend_entries() {
    if !aarch64_host() {
        return;
    }
    let c = h::compile_c(
        "fn main(args: Vector<str>) i32 {\n    let v = f32x4::splat(args.len() as f32);\n    return (v + v).get(0) as i32 - 2;\n}\n",
    );
    assert(c.ok());
    assert(c.code_has("__sc_si_aarch64__add_f32x4("), "a vector operation calls its entry");
    let a = h::compile_c(
        "import std::simd as v;\nfn main(args: Vector<str>) i32 {\n    let a = [args.len() as f32; 4];\n    return v::reduce_add_tree(v::load::<f32, 4>(a, 0) + v::load::<f32, 4>(a, 0)) as i32 - 8;\n}\n",
    );
    assert(a.ok());
    assert(a.code_has("__sc_si_aarch64__add_f32x4("), "an aliased module calls its entry");
}

const RELEASE: [str; 2] = ["--profile=release", "--emit-c"];

// The kernels of one program: each its own `@noinline` function, called from `main` on arguments built
// from the run-time value `n`. One build and one assembly compile serve every check.
struct Kernels {
    pub labels: Vector<String>,
    pub want: Vector<Vector<String>>,
    pub avoid: Vector<Vector<String>>,
    pub decls: String,
    pub calls: String,
}

extend Kernels {
    fn new() Kernels {
        return Kernels {
            labels: Vector::<String>::new(),
            want: Vector::<Vector<String>>::new(),
            avoid: Vector::<Vector<String>>::new(),
            decls: String::new(),
            calls: String::new(),
        };
    }

    // Kernel `k` (`src`, called as `args`) lowers to instructions holding each of `want` and none of
    // `avoid` (`=name`: that mnemonic exactly).
    fn add(self: &mut Kernels, label: str, src: str, args: str, want: []str, avoid: []str) {
        let name = format("k{}", self.labels.len());
        self.decls.format_into(
            "@noinline\n{}",
            String::from_str(src).replace("fn k(", format("fn {}(", &name).as_str()).as_str(),
        );
        self.calls.format_into("    t = t + ({}{}) as i32;\n", name.as_str(), args.slice(1, args.len()));
        self.labels.push(String::from_str(label));
        let mut w = Vector::<String>::new();
        for x in want {
            w.push(String::from_str(x));
        }
        self.want.push(w);
        let mut a = Vector::<String>::new();
        for x in avoid {
            a.push(String::from_str(x));
        }
        self.avoid.push(a);
    }

    // Build the program under the release profile and check every kernel: its C calls an entry (the
    // instructions come from it, not from a lane loop the C compiler vectorized), and its assembly.
    fn run(self: &Kernels) {
        let src = format(
            "import std::simd;\n{}fn main(args: Vector<str>) i32 {{\n    let n = args.len();\n    let mut t: i32 = 0;\n{}    return t;\n}}\n",
            self.decls.as_str(),
            self.calls.as_str(),
        );
        let ops: []str = RELEASE;
        let b = h::diff_build(&src, ops);
        if !b.built {
            eprintln("{}", b.diag.as_str());
        }
        assert(b.built, "the kernels build");
        let c = cli::read_text(format("{}/build/release/raw/main.c", b.proj.dir()).as_str());
        let mut code = String::new();
        let e = h::asm_text(&b, ops, "main__k0", &mut code);
        assert(e.len() == 0, e.as_str());
        let mut failed = false;
        for i in 0..self.labels.len() {
            let fname = format("main__k{}", i);
            let label = self.labels.at(i).as_str();
            if !fn_body(&c, &fname).contains("__sc_si_aarch64__") {
                eprintln("{}: no entry call in the C of {}", label, fname.as_str());
                failed = true;
            }
            for w in 0..self.want.at(i).len() {
                let d = h::asm_match(&code, &fname, [self.want.at(i).at(w).as_str()], []);
                if d.len() != 0 {
                    eprintln("{}: {}", label, d.as_str());
                    failed = true;
                }
            }
            for a in 0..self.avoid.at(i).len() {
                let d = h::asm_match(&code, &fname, [], [self.avoid.at(i).at(a).as_str()]);
                if d.len() != 0 {
                    eprintln("{}: {}", label, d.as_str());
                    failed = true;
                }
            }
        }
        assert(!failed, "every kernel lowers to its instructions");
    }
}

// The definition of C function `name` in `c`: from the line that opens it to its closing brace at
// column 0; empty when `c` does not define it.
fn fn_body<'a>(c: str<'a>, name: str) str<'a> {
    let head = format(" {}(", name);
    let mut at: usize = 0;
    loop {
        let k = c.slice(at, c.len()).find(&head);
        if k < 0 {
            return "";
        }
        let st = at + k as usize;
        let rest = c.slice(st, c.len());
        let eol = rest.find("\n");
        if eol > 0 && rest.slice(0, eol as usize).ends_with("{") {
            let end = rest.find("\n}\n");
            return if end > 0 {
                rest.slice(0, end as usize)
            } else {
                ""
            };
        }
        at = st + head.len();
    }
}

// Each kernel lowers to its Neon instructions with no call left: a required kernel that falls back to
// lane loops fails.
@test
fn operations_lower_to_their_instructions() {
    if !cli::has_cc() {
        return; // it reads the C compiler's assembly
    }
    if !aarch64_host() {
        return;
    }
    let mut ks = Kernels::new();
    ks.add(
        "lane-wise add",
        "fn k(a: f32x4, b: f32x4) f32x4 {\n    return a + b;\n}\n",
        "k(f32x4::splat(n as f32), f32x4::splat(1.0)).get(0)",
        ["fadd"],
        ["=bl"],
    );
    // A 64-bit vector takes the `d` form of its entry.
    ks.add(
        "a 64-bit add",
        "fn k(a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<f32, 2> {\n    return a + b;\n}\n",
        "k(Simd::<f32, 2>::splat(n as f32), Simd::<f32, 2>::splat(1.0)).get(0)",
        ["fadd"],
        ["=bl"],
    );
    ks.add(
        "fma",
        "fn k(a: f32x4, b: f32x4) f32x4 {\n    return a.fma(b, a);\n}\n",
        "k(f32x4::splat(n as f32), f32x4::splat(1.0)).get(0)",
        ["fmla"],
        ["=bl"],
    );
    // A comparison whose one use is a choice stays in lanes: no mask in between.
    ks.add(
        "count of a comparison",
        "fn k(a: u8x64, b: u8x64) usize {\n    return a.equal(b).count();\n}\n",
        "k(u8x64::splat(n as u8), u8x64::splat(1))",
        ["cmeq", "addv"],
        ["=bl", "cnt"],
    );
    ks.add(
        "a choice of narrower lanes",
        "fn k(a: f32x16, b: f32x16, p: u8x16, q: u8x16) u8x16 {\n    return a.less_than(b).choose(p, q);\n}\n",
        "k(f32x16::splat(n as f32), f32x16::splat(1.0), u8x16::splat(2), u8x16::splat(3)).get(0)",
        ["fcmgt", "uzp1"],
        ["=bl", "addv"],
    );
    ks.add(
        "compress_store",
        "fn k(v: f32x16, t: f32x16) usize {\n    let mut a = [0.0f32; 32];\n    return simd::compress_store(a, 1, v.greater_than(t), v) + a[3] as usize;\n}\n",
        "k(f32x16::splat(n as f32), f32x16::splat(0.5))",
        ["tbl"],
        [],
    );
    ks.add(
        "gather's index check",
        "fn k(s: []f32, x: u32x16) f32 {\n    return simd::reduce_add_tree(simd::gather(s, x, Mask::<16>::splat(true), f32x16::splat(0.0)));\n}\n",
        "k([1.0f32; 64], u32x16::splat(n as u32)) as usize",
        ["cmhi", "umaxv"],
        [],
    );
    ks.add(
        "compress",
        "fn k(m: u64, a: i32x4, b: i32x4) i32x4 {\n    return simd::compress(Mask::<4>::from_bits_truncate(m), a, b);\n}\n",
        "k(n as u64, i32x4::splat(n as i32), i32x4::splat(1)).get(0)",
        ["tbl"],
        ["=bl"],
    );
    ks.add(
        "compare and choose",
        "fn k(a: i8x16, b: i8x16, c: i8x16) i8x16 {\n    return a.less_than(b).choose(c, a);\n}\n",
        "k(i8x16::splat(n as i8), i8x16::splat(1), i8x16::splat(2)).get(0)",
        ["cmgt"],
        ["=bl", "addv"],
    );
    ks.add(
        "compare to a mask",
        "fn k(a: u8x16, b: u8x16) u32 {\n    return a.equal(b).count() as u32;\n}\n",
        "k(u8x16::splat(n as u8), u8x16::splat(1))",
        ["cmeq", "addv"],
        ["=bl"],
    );
    ks.add(
        "any of a comparison",
        "fn k(a: i32x4, b: i32x4) bool {\n    return a.less_than(b).any();\n}\n",
        "k(i32x4::splat(n as i32), i32x4::splat(1))",
        ["cmgt", "umaxv"],
        ["=bl", "addv"],
    );
    ks.add(
        "all of a comparison",
        "fn k(a: u16x8, b: u16x8) bool {\n    return a.equal(b).all();\n}\n",
        "k(u16x8::splat(n as u16), u16x8::splat(1))",
        ["cmeq", "uminv|umaxv"],
        ["=bl", "addv"],
    );
    ks.add(
        "a run-time index",
        "fn k(a: u8x16, b: u8x16) u8x16 {\n    return simd::swizzle_or_zero(a, b);\n}\n",
        "k(u8x16::splat(n as u8), u8x16::splat(1)).get(0)",
        ["tbl"],
        ["=bl"],
    );
    // `sdot` where the build has `dotprod` (every macOS build, `SC_SIMD_FEATURES`), else the widened
    // products.
    let dot = "fn k(a: i8x16, b: i8x16) i32 {\n    return simd::dot::<i32>(a, b);\n}\n";
    let dargs = "k(i8x16::splat(n as i8), i8x16::splat(1))";
    let more = stdlib::getenv("SC_SIMD_FEATURES");
    if PLATFORM == Platform::MacOS || more != null && unsafe str::from_cstr(more).contains("dotprod") {
        ks.add("a dot product", dot, dargs, ["sdot", "addv"], ["=bl"]);
    } else {
        ks.add("a dot product", dot, dargs, ["smull", "addv"], ["=bl", "sdot"]);
    }
    ks.add(
        "a load",
        "fn k(s: []f32) f32x4 {\n    return simd::load::<f32, 4>(s, 0) + f32x4::splat(1.0);\n}\n",
        "k([n as f32; 4]).get(0)",
        ["ldr", "fadd"],
        [],
    );
    ks.add(
        "a min_num reduction",
        "fn k(a: f32x4, b: f32x4) f32 {\n    return simd::reduce_min_num(a + b);\n}\n",
        "k(f32x4::splat(n as f32), f32x4::splat(1.0))",
        ["fminnmv"],
        ["=bl"],
    );
    ks.add(
        "a tree sum",
        "fn k(a: f32x4) f32 {\n    return simd::reduce_add_tree(a);\n}\n",
        "k(f32x4::splat(n as f32))",
        ["fadd"],
        ["=bl"],
    );
    ks.run();
}

// A vector of 16 bytes or less is a C vector under the planner: its lanes have no address of their
// own, so a lane borrow, a constant's pointer to a lane and the byte moves address through the vector.
fn register_vectors_address_their_lanes_run(b: &mut h::ExitBatch) {
    b.add(
        "lane addresses",
        "import std::simd;\nstatic mut V: f32x4 = f32x4::from_array([1.0, 2.0, 3.0, 4.0]);\nconst A: f32x4 = f32x4::from_array([1.0, 2.0, 3.0, 4.0]);\nconst R: &f32 = &A[2];\nfn bump(x: &mut f32) {\n    *x = *x + 10.0;\n}\nfn main(args: Vector<str>) i32 {\n    let n = args.len() as f32;\n    let mut v = f32x4::splat(n);\n    bump(&mut v[2]);\n    unsafe bump(&mut V[1]);\n    let w = simd::concat(Simd::<f32, 2>::splat(n), Simd::<f32, 2>::splat(2.0));\n    let h = (u8x16::splat(n as u8) + u8x16::splat(1)).high_half();\n    assert(v[2] == 11.0 && unsafe V[1] == 12.0 && *R == 3.0 && w[3] == 2.0 && h[7] == 2, \"lanes\");\n    return 0;\n}\n",
        0,
    );
}

// A call of an operation whose feature the build lacks is an error naming the feature and its flag.
@test
fn arch_operations_need_their_feature() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "import std::simd::aarch64 as a64;\nfn main() i32 {\n    let a = u8x16::splat(1);\n    return a64::vmmla_u32(u32x4::splat(0), a, a).get(0) as i32 + a64::table_lookup(a, a).get(0) as i32 - 9;\n}\n",
    );
    let r = p.compile_flags("--arch=aarch64 --target=linux", "main.spc");
    assert(
        !r.ok() && r.out_has(
            "`vmmla_u32` needs `+i8mm`: use it in a function whose `@target_feature` enables it, or inside `unsafe` after a run-time check",
        ),
        "i8mm",
    );
    assert(!r.out_has("`table_lookup` needs"), "neon is there");
    assert(p.compile_flags("--arch=aarch64 --target=linux --target-feature=+i8mm", "main.spc").ok(), "with the feature");
}

// Every load and store binding states the bytes it reads or writes.
@test
fn neon_memory_bindings_state_their_range() {
    let text = cli::read_text("ffi/arm_neon.spc");
    let mut prev = String::new();
    let mut n: u32 = 0;
    for line in text.as_str().lines() {
        let t = line.trim();
        if t.starts_with("pub fn vld") || t.starts_with("pub fn vst") {
            n += 1;
            let want = pick(t.starts_with("pub fn vld"), "@reads(ptr, ", "@writes(ptr, ");
            if !prev.as_str().starts_with(want) {
                eprintln("{}: {}", t, prev.as_str());
            }
            assert(prev.as_str().starts_with(want), "a memory binding states its range");
        }
        prev = String::from_str(t);
    }
    assert(n >= 40, "the loads and stores");
}

// `std::cpu::detect`: the OS query alone (`detected`) reports every feature of the build on an aarch64
// machine, and `dotprod` and `lse` on macOS arm64; `features` is that and the build's set, the same on
// each call; a C constructor that asks before `main` gets the answer `main` gets (`dotprod` and
// `avx2`, so on either instruction set one of them can be present).
@test
fn detection_reports_the_machine() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile("pre.h", "int pre_dotprod(void);\nint pre_avx2(void);\n");
    p.mkfile(
        "pre.c",
        format(
            "#include \"pre.h\"\nint sc_cpu_has(int feature);\nstatic int g = -1, h = -1;\n__attribute__((constructor)) static void pre(void) {{ g = sc_cpu_has({}); h = sc_cpu_has({}); }}\nint pre_dotprod(void) {{ return g; }}\nint pre_avx2(void) {{ return h; }}\n",
            cpu::Feature::Dotprod as i32,
            cpu::Feature::Avx2 as i32,
        ).as_str(),
    );
    assert(p.c_lib("pre", "pre.c"), "the C library builds");
    let mut src = format("import std::cpu;\nimport std::cpu::detect as detect;\n@link(\"-L{} -lpre\")\n", p.dir());
    src.push_str(
        M"(extern "C" "pre.h" {
    fn pre_dotprod() i32;
    fn pre_avx2() i32;
}
fn main() i32 {
    let f = detect::features();
    let s = detect::static_features();
    let d = detect::detected();
    if f.bits[0] != (d.bits[0] | s.bits[0]) || detect::features().bits[0] != f.bits[0] || ARCH == Arch::AArch64 && !(d.has(cpu::Feature::Neon) && d.contains(s)) {
        return 1;
    }
    if unsafe pre_dotprod() != detect::has(cpu::Feature::Dotprod) as i32 || unsafe pre_avx2() != detect::has(cpu::Feature::Avx2) as i32 {
        return 2;
    }
    if PLATFORM == Platform::MacOS && ARCH == Arch::AArch64 && !(d.has(cpu::Feature::Dotprod) && d.has(cpu::Feature::Lse)) {
        return 3;
    }
    if !s.has(cpu::Feature::Neon) && ARCH == Arch::AArch64 || s.has(cpu::Feature::Sve) {
        return 4;
    }
    return 0;
}
)",
    );
    p.mkfile("main.spc", &src);
    assert_eq(build_run(&p, ""), 0);
}

// Two threads that ask at once get one non-zero answer. The constructor answered before `main`, so they
// race on the published answer and on fresh OS queries, not on the first detection.
@test
fn concurrent_queries_agree() {
    if cli::on_windows() || cli::on_wasm() || h::simd_lane() {
        return;
    }
    let t = thread::spawn(
        fn() (u64, u64) {
            return (detect::features().bits[0], detect::detected().bits[0]);
        },
    );
    let (bf, bd) = (detect::features().bits[0], detect::detected().bits[0]);
    let (af, ad) = t.join();
    assert(bf != 0 && af == bf && ad == bd, "concurrent CPU queries agree and report baseline bits");
}

// Build `main.spc` of project `p` with `flags` and run it: its exit code (-1: no build), and its output
// on stderr when it fails.
fn build_run(p: &cli::Proj, flags: str) i32 {
    let root = p.dir();
    let b = p.run_raw(format("build \"{}/main.spc\" -o \"{}/app\" {}", root, root, flags).as_str());
    if !b.ok() {
        b.show();
        return -1;
    }
    let mut cmd = format("\"{}/app\"", root);
    let mut out = format("{}/.app_out", root);
    let mut err = format("{}/.app_err", root);
    let rc = cli::run_io(cmd.cstr(), null, out.cstr(), err.cstr());
    if rc != 0 {
        eprintln("{}{}", cli::read_text(&out).as_str(), cli::read_text(&err).as_str());
    }
    return rc;
}

const fn pick<T>(c: bool, a: T, b: T) T {
    if c {
        return a;
    }
    return b;
}

@arch(aarch64)
fn a64_next(seed: &mut u64) u64 {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    return *seed >> 24;
}

@arch(aarch64)
const fn a64_ror(x: u32, n: u32) u32 {
    return x >> n | x << 32 - n;
}

@arch(aarch64)
const fn a64_crc(c0: u32, data: u64, bytes: u64, poly: u32) u32 {
    let mut c = c0;
    for i in 0..bytes * 8 {
        let bit = (data >> i & 1) as u32;
        c = if ((c ^ bit) & 1) != 0 {
            c >> 1 ^ poly
        } else {
            c >> 1
        };
    }
    return c;
}

@arch(aarch64)
const fn a64_sat(v: i64, w: u32) i64 {
    let hi = (1i64 << w - 1) - 1;
    return v.min(hi).max(-hi - 1);
}

@arch(aarch64)
fn a64_wv(w: &[u32; 20], k: usize) u32x4 {
    return u32x4::from_array([unsafe w[k], unsafe w[k + 1], unsafe w[k + 2], unsafe w[k + 3]]);
}

@arch(aarch64)
const fn a64_pick_u8(c: bool, v: u8) u8 {
    if c {
        return v;
    }
    return 0;
}

@arch(aarch64)
fn check_a64_neon() {
    let mut seed: u64 = 1;
    for _ in 0..64 {
        let mut a8 = [0u8; 16];
        let mut b8 = [0u8; 16];
        for i in 0..16usize {
            unsafe a8[i] = a64_next(&mut seed) as u8;
            unsafe b8[i] = a64_next(&mut seed) as u8;
        }
        let ua = u8x16::from_array(a8);
        let ub = u8x16::from_array(b8);
        let ix = ub & u8x16::splat(127);
        let mut big = [0u8; 64];
        for i in 0..64usize {
            unsafe big[i] = a64_next(&mut seed) as u8;
        }
        let mut b32 = [0u8; 32];
        for i in 0..32usize {
            unsafe b32[i] = unsafe big[i + 32];
        }
        let t2 = Simd::<u8, 32>::from_array(b32);
        let t4 = Simd::<u8, 64>::from_array(big);
        let mut t3 = [0u8; 48];
        for i in 0..48usize {
            unsafe t3[i] = unsafe big[i];
        }
        let l1 = a64::table_lookup(ua, ix);
        let l2 = a64::table_lookup_2(t2, ix);
        let l3 = a64::table_lookup_3(t3, ix);
        let l4 = a64::table_lookup_4(t4, ix);
        for i in 0..16usize {
            let k = ix[i] as usize;
            assert(
                l1[i] == a64_pick_u8(k < 16, ua[k % 16]) && l2[i] == a64_pick_u8(k < 32, t2[k % 32]) && l3[i] == a64_pick_u8(
                    k < 48,
                    unsafe t3[k % 48],
                ) && l4[i] == a64_pick_u8(k < 64, t4[k % 64]),
                "table_lookup matches model",
            );
        }
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::Dotprod])
fn check_a64_dotprod() {
    let mut seed: u64 = 2;
    for _ in 0..64 {
        let mut a8 = [0u8; 16];
        let mut b8 = [0u8; 16];
        for i in 0..16usize {
            unsafe a8[i] = a64_next(&mut seed) as u8;
            unsafe b8[i] = a64_next(&mut seed) as u8;
        }
        let ua = u8x16::from_array(a8);
        let ub = u8x16::from_array(b8);
        let sa = ua.cast::<i8>();
        let sb = ub.cast::<i8>();
        let acc = i32x4::from_array(
            [
                a64_next(&mut seed) as i32,
                a64_next(&mut seed) as i32,
                a64_next(&mut seed) as i32,
                a64_next(&mut seed) as i32,
            ],
        );
        let d = a64::vdot_i32(sa, sb, acc);
        let du = a64::vdot_u32(ua, ub, acc.cast::<u32>());
        for i in 0..4usize {
            let mut s = acc[i];
            let mut su = acc[i] as u32;
            for k in 0..4usize {
                s = s.wrapping_add(sa[4 * i + k] as i32 * sb[4 * i + k] as i32);
                su = su.wrapping_add(ua[4 * i + k] as u32 * ub[4 * i + k] as u32);
            }
            assert(d[i] == s && du[i] == su, "vdot matches model");
        }
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::Rdm])
fn check_a64_rdm() {
    let mut seed: u64 = 3;
    for _ in 0..64 {
        let x16 = i16x8::from_array(
            [
                a64_next(&mut seed) as i16,
                a64_next(&mut seed) as i16,
                a64_next(&mut seed) as i16,
                -32768,
                32767,
                a64_next(&mut seed) as i16,
                1,
                -1,
            ],
        );
        let y16 = i16x8::from_array(
            [
                a64_next(&mut seed) as i16,
                -32768,
                a64_next(&mut seed) as i16,
                -32768,
                32767,
                a64_next(&mut seed) as i16,
                a64_next(&mut seed) as i16,
                3,
            ],
        );
        let z16 = i16x8::from_array(
            [
                a64_next(&mut seed) as i16,
                -32768,
                a64_next(&mut seed) as i16,
                32767,
                -32768,
                a64_next(&mut seed) as i16,
                a64_next(&mut seed) as i16,
                5,
            ],
        );
        let ah = a64::vqrdmlah_i16(x16, y16, z16);
        let sh = a64::vqrdmlsh_i16(x16, y16, z16);
        for i in 0..8usize {
            let p = 2 * y16[i] as i64 * z16[i] as i64;
            let base = x16[i] as i64 << 16;
            assert(
                ah[i] as i64 == a64_sat(base + p + (1 << 15) >> 16, 16) && sh[i] as i64 == a64_sat(
                    base - p + (1 << 15) >> 16,
                    16,
                ),
                "vqrdmlah/vqrdmlsh i16 match model",
            );
        }
        let x32 = i32x4::from_array([a64_next(&mut seed) as i32, -2147483648, 2147483647, a64_next(&mut seed) as i32]);
        let y32 = i32x4::from_array([a64_next(&mut seed) as i32, -2147483648, a64_next(&mut seed) as i32, 2147483647]);
        let z32 = i32x4::from_array([a64_next(&mut seed) as i32, -2147483648, a64_next(&mut seed) as i32, -2147483648]);
        let a32 = a64::vqrdmlah_i32(x32, y32, z32);
        let s32 = a64::vqrdmlsh_i32(x32, y32, z32);
        for i in 0..4usize {
            let p = y32[i] as i64 * z32[i] as i64;
            let base = x32[i] as i64 << 31;
            assert(
                a32[i] as i64 == a64_sat(base + p + (1 << 30) >> 31, 32) && s32[i] as i64 == a64_sat(
                    base - p + (1 << 30) >> 31,
                    32,
                ),
                "vqrdmlah/vqrdmlsh i32 match model",
            );
        }
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::Aes])
fn check_a64_aes() {
    let mut seed: u64 = 4;
    for _ in 0..64 {
        let mut a8 = [0u8; 16];
        let mut b8 = [0u8; 16];
        let mut c8 = [0u8; 16];
        for i in 0..16usize {
            unsafe a8[i] = a64_next(&mut seed) as u8;
            unsafe b8[i] = a64_next(&mut seed) as u8;
            unsafe c8[i] = a64_next(&mut seed) as u8;
        }
        let ua = u8x16::from_array(a8);
        let ub = u8x16::from_array(b8);
        let uc = u8x16::from_array(c8);
        let e = a64::aese(ua, ub);
        assert(
            a64::aesd(e, u8x16::splat(0)).equal(ua ^ ub).all() && a64::aesimc(a64::aesmc(uc)).equal(uc).all(),
            "aes round-trip matches model",
        );
    }
    let mc = a64::aesmc(u8x16::from_array([0xdb, 0x13, 0x53, 0x45, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]));
    assert(
        mc[0] == 0x8e && mc[1] == 0x4d && mc[2] == 0xa1 && mc[3] == 0xbc && a64::aese(u8x16::splat(0), u8x16::splat(0))[5] == 0x63,
        "aes known vectors",
    );
}

@arch(aarch64)
@target_feature([cpu::Feature::Sha2])
fn check_a64_sha2() {
    let mut seed: u64 = 5;
    for _ in 0..64 {
        let mut w = [0u32; 20];
        for i in 0..16usize {
            unsafe w[i] = a64_next(&mut seed) as u32;
        }
        for t in 16..20usize {
            let s0 = a64_ror(unsafe w[t - 15], 7) ^ a64_ror(unsafe w[t - 15], 18) ^ unsafe w[t - 15] >> 3;
            let s1 = a64_ror(unsafe w[t - 2], 17) ^ a64_ror(unsafe w[t - 2], 19) ^ unsafe w[t - 2] >> 10;
            unsafe w[t] = s1.wrapping_add(unsafe w[t - 7]).wrapping_add(s0).wrapping_add(unsafe w[t - 16]);
        }
        let w4 = a64::sha256su1(a64::sha256su0(a64_wv(&w, 0), a64_wv(&w, 4)), a64_wv(&w, 8), a64_wv(&w, 12));
        assert(w4.equal(a64_wv(&w, 16)).all(), "sha256su0/su1 match model");
        let mut st = [0u32; 8];
        for i in 0..8usize {
            unsafe st[i] = a64_next(&mut seed) as u32;
        }
        let abcd = u32x4::from_array([st[0], st[1], st[2], st[3]]);
        let efgh = u32x4::from_array([st[4], st[5], st[6], st[7]]);
        let wk = a64_wv(&w, 0);
        let h0 = a64::sha256h(abcd, efgh, wk);
        let h1 = a64::sha256h2(efgh, abcd, wk);
        for r in 0..4usize {
            let e0 = st[4];
            let a0 = st[0];
            let s1 = a64_ror(e0, 6) ^ a64_ror(e0, 11) ^ a64_ror(e0, 25);
            let ch = e0 & st[5] ^ ~e0 & st[6];
            let t1 = st[7].wrapping_add(s1).wrapping_add(ch).wrapping_add(wk[r]);
            let s0 = a64_ror(a0, 2) ^ a64_ror(a0, 13) ^ a64_ror(a0, 22);
            let maj = a0 & st[1] ^ a0 & st[2] ^ st[1] & st[2];
            for k in [7usize, 6, 5, 4, 3, 2, 1] {
                unsafe st[k] = unsafe st[k - 1];
            }
            st[4] = st[4].wrapping_add(t1);
            st[0] = t1.wrapping_add(s0).wrapping_add(maj);
        }
        assert(
            h0.equal(u32x4::from_array([st[0], st[1], st[2], st[3]])).all() && h1.equal(
                u32x4::from_array([st[4], st[5], st[6], st[7]]),
            ).all(),
            "sha256h/h2 match model",
        );
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::Sha3])
fn check_a64_sha3() {
    let mut seed: u64 = 6;
    for _ in 0..64 {
        let mut a8 = [0u8; 16];
        let mut b8 = [0u8; 16];
        let mut c8 = [0u8; 16];
        for i in 0..16usize {
            unsafe a8[i] = a64_next(&mut seed) as u8;
            unsafe b8[i] = a64_next(&mut seed) as u8;
            unsafe c8[i] = a64_next(&mut seed) as u8;
        }
        let ua = u8x16::from_array(a8);
        let ub = u8x16::from_array(b8);
        let uc = u8x16::from_array(c8);
        let x64 = u64x2::from_array(
            [a64_next(&mut seed) << 20 ^ a64_next(&mut seed), a64_next(&mut seed) << 20 ^ a64_next(&mut seed)],
        );
        let y64 = u64x2::from_array(
            [a64_next(&mut seed) << 20 ^ a64_next(&mut seed), a64_next(&mut seed) << 20 ^ a64_next(&mut seed)],
        );
        let r1 = a64::rax1(x64, y64);
        let xr = a64::xar::<13>(x64, y64);
        for i in 0..2usize {
            assert(
                r1[i] == (x64[i] ^ (y64[i] << 1 | y64[i] >> 63)) && xr[i] == ((x64[i] ^ y64[i]) >> 13 | (x64[i] ^ y64[i]) << 51),
                "rax1/xar match model",
            );
        }
        assert(
            a64::eor3(ua, ub, uc).equal(ua ^ ub ^ uc).all() && a64::bcax(ua, ub, uc).equal(ua ^ ub & ~uc).all(),
            "eor3/bcax match model",
        );
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::Crc])
fn check_a64_crc() {
    let mut seed: u64 = 7;
    for _ in 0..64 {
        let c0 = a64_next(&mut seed) as u32;
        let dv = a64_next(&mut seed) << 20 ^ a64_next(&mut seed);
        assert(
            a64::crc32b(c0, dv as u8) == a64_crc(c0, dv, 1, 0xEDB88320) && a64::crc32h(c0, dv as u16) == a64_crc(
                c0,
                dv,
                2,
                0xEDB88320,
            ) && a64::crc32w(c0, dv as u32) == a64_crc(c0, dv, 4, 0xEDB88320) && a64::crc32x(c0, dv) == a64_crc(
                c0,
                dv,
                8,
                0xEDB88320,
            ),
            "crc32 matches model",
        );
        assert(
            a64::crc32cb(c0, dv as u8) == a64_crc(c0, dv, 1, 0x82F63B78) && a64::crc32ch(c0, dv as u16) == a64_crc(
                c0,
                dv,
                2,
                0x82F63B78,
            ) && a64::crc32cw(c0, dv as u32) == a64_crc(c0, dv, 4, 0x82F63B78) && a64::crc32cx(c0, dv) == a64_crc(
                c0,
                dv,
                8,
                0x82F63B78,
            ),
            "crc32c matches model",
        );
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::I8mm])
fn check_a64_i8mm() {
    let mut seed: u64 = 8;
    for _ in 0..64 {
        let mut a8 = [0u8; 16];
        let mut b8 = [0u8; 16];
        for i in 0..16usize {
            unsafe a8[i] = a64_next(&mut seed) as u8;
            unsafe b8[i] = a64_next(&mut seed) as u8;
        }
        let ua = u8x16::from_array(a8);
        let ub = u8x16::from_array(b8);
        let sa = ua.cast::<i8>();
        let sb = ub.cast::<i8>();
        let acc = i32x4::from_array(
            [
                a64_next(&mut seed) as i32,
                a64_next(&mut seed) as i32,
                a64_next(&mut seed) as i32,
                a64_next(&mut seed) as i32,
            ],
        );
        let m = a64::vmmla_i32(acc, sa, sb);
        let mu = a64::vmmla_u32(acc.cast::<u32>(), ua, ub);
        let us = a64::vusmmla_i32(acc, ua, sb);
        for i in 0..2usize {
            for j in 0..2usize {
                let mut s = acc[2 * i + j];
                let mut su = acc[2 * i + j] as u32;
                let mut ss = acc[2 * i + j];
                for k in 0..8usize {
                    s = s.wrapping_add(sa[8 * i + k] as i32 * sb[8 * j + k] as i32);
                    su = su.wrapping_add(ua[8 * i + k] as u32 * ub[8 * j + k] as u32);
                    ss = ss.wrapping_add(ua[8 * i + k] as i32 * sb[8 * j + k] as i32);
                }
                assert(m[2 * i + j] == s && mu[2 * i + j] == su && us[2 * i + j] == ss, "vmmla matches model");
            }
        }
    }
}

// Each `std::simd::aarch64` feature family runs in-process behind its own `detect::has` guard, so
// baseline Neon and every present feature are always tested with zero pre-check SIGILL risk.
@arch(aarch64)
@test
fn arch_operations_match_scalar_models() {
    check_a64_neon();
    if detect::has(cpu::Feature::Dotprod) {
        unsafe check_a64_dotprod();
    }
    if detect::has(cpu::Feature::Rdm) {
        unsafe check_a64_rdm();
    }
    if detect::has(cpu::Feature::Aes) {
        unsafe check_a64_aes();
    }
    if detect::has(cpu::Feature::Sha2) {
        unsafe check_a64_sha2();
    }
    if detect::has(cpu::Feature::Sha3) {
        unsafe check_a64_sha3();
    }
    if detect::has(cpu::Feature::Crc) {
        unsafe check_a64_crc();
    }
    if detect::has(cpu::Feature::I8mm) {
        unsafe check_a64_i8mm();
    }
}

const A_CHOOSE_THROUGH_COPIES_READS_LANE_MASKS_SRC: str = "@noinline\nfn canon(a: [u64; 2]) Simd<u64, 2> {\n    let x = Simd::<f64, 2>::from_bits(Simd::<u64, 2>::from_array(a));\n    let v = x.min_num(x);\n    return v.is_nan().choose(Simd::<u64, 2>::splat(1), v.to_bits());\n}\nfn main() i32 {\n    let c = canon([0xfff8000000000001, 0x3ff0000000000000]);\n    return !(c[0] == 1 && c[1] == 0x3ff0000000000000) as i32;\n}\n";

// A comparison bound through a chain of copies (the inlined `is_nan`'s result, then the caller's
// temporary) still gives its `choose` the lane masks it wrote, not a never-written mask local.
@test
fn a_choose_through_copies_reads_lane_masks() {
    let c = h::compile_c_arch(A_CHOOSE_THROUGH_COPIES_READS_LANE_MASKS_SRC, 1);
    assert(c.ok(), "the program builds");
    let b = fn_body(unsafe str::from_cstr(c.code), "main__canon");
    assert(b.contains("__sc_ml") && !b.contains("mask_to_lanes"), "the choose reads the comparison's lane masks");
}

fn a_choose_through_copies_reads_lane_masks_run(b: &mut h::ExitBatch) {
    b.add("choose through copies", A_CHOOSE_THROUGH_COPIES_READS_LANE_MASKS_SRC, 0);
}

const A_CHOOSE_AFTER_CALLS_READS_LANE_MASKS_SRC: str = "@noinline\nfn big() f32x4 {\n    return f32x4::splat(9.0);\n}\n@noinline\nfn pick(x: f32x4) f32x4 {\n    return choose(x.greater_than(f32x4::splat(1.0)), big(), choose(x.less_than(f32x4::splat(-1.0)), f32x4::splat(0.0), x));\n}\nfn main() i32 {\n    let r = pick(f32x4::from_array([2.0, -2.0, 0.5, -0.5]));\n    return !(r.get(0) == 9.0 && r.get(1) == 0.0 && r.get(2) == 0.5 && r.get(3) == -0.5) as i32;\n}\n";

// A comparison whose `choose` follows after calls (`big()`, `splat(..)`: each ends its block, and an
// inlined body leaves dead blocks beside the path) keeps its lane masks: the C neither packs them
// into mask bits nor unpacks them again.
@test
fn a_choose_after_calls_reads_lane_masks() {
    // The comparison's masks live across the call of `big`, in a later block.
    let c = h::compile_c_arch(A_CHOOSE_AFTER_CALLS_READS_LANE_MASKS_SRC, 1);
    assert(c.ok(), "the program builds");
    let b = fn_body(unsafe str::from_cstr(c.code), "main__pick");
    assert(b.len() != 0, "pick is emitted");
    assert(
        !b.contains("lanes_to_mask") && !b.contains("mask_to_lanes"),
        "no mask bits between the comparison and its choose",
    );
}

fn a_choose_after_calls_reads_lane_masks_run(b: &mut h::ExitBatch) {
    b.add("choose after calls", A_CHOOSE_AFTER_CALLS_READS_LANE_MASKS_SRC, 0);
}

const HALVES_AND_CONCAT_COPY_CHUNKS_SRC: str = "import std::simd;\n@noinline\nfn mix(a: [u32; 8], b: [u8; 64]) u32 {\n    let v = Simd::<u32, 8>::from_array(a);\n    let w = Simd::<u8, 64>::from_array(b);\n    let c = simd::concat(v.high_half(), v.low_half());\n    let e = simd::concat(v, c);\n    let h = w.high_half().low_half();\n    return c[0] + c[7] + e[15] + h[0] as u32;\n}\nfn main() i32 {\n    let mut b: [u8; 64] = [0; 64];\n    let s: []mut u8 = b;\n    for i in 0..s.len() {\n        s[i] = i as u8;\n    }\n    return (mix([1, 2, 3, 4, 5, 6, 7, 8], b) != 45) as i32;\n}\n";

// Over vectors that name their 16-byte chunks, a half and `concat` copy whole chunks, never a lane loop:
// GCC builds a half that a lane loop copies out of the chunks' union one lane at a time (16 lane
// inserts in each narrowing `Cast` entry of a `choose` of bytes by `f32` lanes).
@test
fn halves_and_concat_copy_chunks() {
    let c = h::compile_c_arch(HALVES_AND_CONCAT_COPY_CHUNKS_SRC, 1);
    assert(c.ok(), "the program builds");
    let b = fn_body(unsafe str::from_cstr(c.code), "main__mix");
    assert(b.len() != 0, "mix is emitted");
    assert(!b.contains("__sc_i +"), "no half or concat lane loop");
    assert(b.contains(".c[2];") && b.contains(".c[3] = "), "the halves and concat copy chunks");
}

fn halves_and_concat_copy_chunks_run(b: &mut h::ExitBatch) {
    b.add("halves and concat", HALVES_AND_CONCAT_COPY_CHUNKS_SRC, 0);
}

const A_GATHER_READS_ITS_LOADED_INDEXES_FROM_THE_SLICE_SRC: str = "import std::simd;\n@noinline\nfn g(x: []f32, idx: []u32) f32x4 {\n    return unsafe simd::gather_unchecked(x, simd::load::<u32, 4>(idx, 0), Mask::<4>::splat(true), f32x4::splat(0.0));\n}\n@noinline\nfn c(x: []f32, idx: []u32) f32x4 {\n    return simd::gather(x, simd::load::<u32, 4>(idx, 0), Mask::<4>::splat(true), f32x4::splat(0.0));\n}\n@noinline\nfn w(x: []f32, idx: []mut u32) f32x4 {\n    let v = simd::load::<u32, 4>(idx, 0);\n    idx[0] = 0;\n    return unsafe simd::gather_unchecked(x, v, Mask::<4>::splat(true), f32x4::splat(0.0));\n}\nfn main() i32 {\n    let x: [f32; 4] = [10.0, 11.0, 12.0, 13.0];\n    let mut i: [u32; 4] = [3, 2, 1, 0];\n    let a = g(x, i);\n    let b = c(x, i);\n    let d = w(x, i);\n    return !(a[0] == 13.0 && a[3] == 10.0 && b[1] == 12.0 && d[0] == 13.0 && i[0] == 0) as i32;\n}\n";

// A gather whose index vector a slice load gave, with nothing between that writes memory, reads its
// indexes from the slice in its lane loop (a C compiler keeping the vector in registers extracts and
// widens each lane); a write between keeps the loaded vector, whose indexes the write cannot change.
@test
fn a_gather_reads_its_loaded_indexes_from_the_slice() {
    let cc = h::compile_c_arch(A_GATHER_READS_ITS_LOADED_INDEXES_FROM_THE_SLICE_SRC, 1);
    assert(cc.ok(), "the program builds");
    let code = unsafe str::from_cstr(cc.code);
    assert(fn_body(code, "main__g").contains(".ptr[idx.ptr["), "the unchecked gather reads the slice");
    assert(fn_body(code, "main__c").contains(".ptr[idx.ptr["), "the checked gather reads the slice");
    assert(!fn_body(code, "main__w").contains(".ptr[idx.ptr["), "a write between keeps the vector");
}

fn a_gather_reads_its_loaded_indexes_from_the_slice_run(b: &mut h::ExitBatch) {
    b.add("gathers", A_GATHER_READS_ITS_LOADED_INDEXES_FROM_THE_SLICE_SRC, 0);
}

// The programs of the lane-mask and chunk tests above run on an aarch64 host, one build for all.
@test
fn aarch64_programs_run() {
    if !aarch64_host() {
        return;
    }
    let mut b = h::ExitBatch::new();
    register_vectors_address_their_lanes_run(&mut b);
    a_choose_through_copies_reads_lane_masks_run(&mut b);
    a_choose_after_calls_reads_lane_masks_run(&mut b);
    halves_and_concat_copy_chunks_run(&mut b);
    a_gather_reads_its_loaded_indexes_from_the_slice_run(&mut b);
    b.run();
}
