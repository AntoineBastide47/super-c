// End-to-end CLI tests for `super-c inspect` across x86_64, aarch64, and wasm32 targets.
import std::platform::fs as fs;
import tests::cli_harness as cli;

const INSPECT_SRC: str = M"(pub fn clamp(x: i64, lo: i64, hi: i64) i64 {
    if x < lo {
        return lo;
    }
    if x > hi {
        return hi;
    }
    return x;
}

fn priv_double(x: i64) i64 {
    return x + x;
}

pub fn main() i32 {
    let mut sum: i64 = 0;
    for i in 0..16 {
        sum += clamp(priv_double(i) - 5, 0, 20);
    }
    if sum > 0 {
        return 0;
    }
    return 1;
}
)";

@test
fn inspect_json_cross_arch_and_filters() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", INSPECT_SRC);
    let root = p.dir();

    // JSON mode defaults to LIR + Opt LIR + Assembly in one pass, filtered to user functions.
    let rx = cli::superc_in(root, "inspect --json -O2 --target=linux --arch=x86_64 main.spc");
    assert(rx.ok(), "inspect --json x86_64 succeeds");
    assert(rx.out_has("\"target\":\"linux\""), "json records linux target");
    assert(rx.out_has("\"arch\":\"x86_64\""), "json records x86_64 arch");
    assert(rx.out_has("\"lir\":{\"text\":"), "json includes unoptimized LIR stage");
    assert(rx.out_has("\"optLir\":{\"text\":"), "json includes optimized LIR stage");
    assert(rx.out_has("\"asm\":{\"text\":"), "json includes asm stage");
    assert(rx.out_has("\"lines\":["), "json includes source-line maps");
    assert(rx.out_has("clamp"), "user function clamp present");
    assert(rx.out_has("ret"), "x86_64 disassembly includes ret");

    // Cross-architecture ARM64 without linker or sysroot.
    let ra = cli::superc_in(root, "inspect --json -O2 --target=macos --arch=aarch64 main.spc");
    assert(ra.ok(), "inspect --json aarch64 succeeds");
    assert(ra.out_has("\"target\":\"macos\""), "json records macos target");
    assert(ra.out_has("\"arch\":\"aarch64\""), "json records aarch64 arch");
    assert(ra.out_has("clamp"), "aarch64 disassembly includes clamp");
    assert(ra.out_has("ret"), "aarch64 disassembly includes ret");

    // Cross-architecture Wasm32 without linker or sysroot.
    let rw = cli::superc_in(root, "inspect --json -O2 --target=wasm --arch=wasm32 main.spc");
    assert(rw.ok(), "inspect --json wasm32 succeeds");
    assert(rw.out_has("\"target\":\"wasm\""), "json records wasm target");
    assert(rw.out_has("\"arch\":\"wasm32\""), "json records wasm32 arch");
    assert(rw.out_has("clamp"), "wasm32 disassembly includes clamp");

    // Function filter (`--fn=clamp` matches private root function `clamp_` as well as `clamp`).
    let rf = cli::superc_in(root, "inspect --asm --fn=clamp -O2 --target=linux --arch=x86_64 main.spc");
    assert(rf.ok(), "inspect --fn=clamp succeeds");
    assert(rf.out_has("clamp"), "filtered output contains clamp");
    assert(!rf.out_has("main:"), "filtered output excludes main");
    assert(!rx.out_has("__sc_user_main"), "user main is displayed as main, not __sc_user_main");

    // Explicit multi-stage text mode emits section headers, and private inlined helpers are pruned post-opt.
    let rt = cli::superc_in(root, "inspect --lir --opt-lir -O2 --target=linux --arch=x86_64 main.spc");
    assert(rt.ok(), "inspect --lir --opt-lir text mode succeeds");
    assert(rt.out_has("=== LIR ==="), "text mode prints LIR banner");
    assert(rt.out_has("=== Optimized LIR (-O2) ==="), "text mode prints Optimized LIR banner");
    let opt_pos = rt.text().find("=== Optimized LIR (-O2) ===");
    assert(opt_pos >= 0, "opt-lir banner found");
    let pre_txt = rt.text().slice(0, opt_pos as usize);
    let post_txt = rt.text().slice(opt_pos as usize, rt.text().len());
    assert(pre_txt.contains("fn @priv_double"), "private helper present in pre-opt LIR");
    assert(!post_txt.contains("fn @priv_double"), "inlined private helper pruned from post-opt LIR");

    // Custom optimization flags (-O0 vs -O2) both succeed and produce distinct assembly.
    let r0 = cli::superc_in(root, "inspect --asm --fn=clamp -O0 --target=linux --arch=x86_64 main.spc");
    assert(r0.ok(), "inspect -O0 succeeds");
    assert(r0.text() != rf.text(), "-O0 and -O2 produce different assembly");

    // `--std` includes standard library functions in addition to user functions.
    let rstd = cli::superc_in(root, "inspect --asm --std -O2 --target=linux --arch=x86_64 main.spc");
    assert(rstd.ok(), "inspect --std succeeds");
    assert(rstd.text().len() > rf.text().len(), "--std output is larger than single-function output");
}

const PRINT_SSO_SRC: str = M"(@noinline
pub fn lit_println() i32 {
    println("Hello World!");
    return 0;
}

@noinline
pub fn lit_nul() i32 {
    println("a\0b");
    return 0;
}

@noinline
pub fn lit_braces() i32 {
    println("{{ok}}");
    return 0;
}

@noinline
pub fn sso_println() i32 {
    let mut s = String::new();
    s.push_str("Hello World!");
    s.println();
    return 0;
}

@noinline
pub fn sso_len() i32 {
    let mut s = String::new();
    s.push_str("Hello World!");
    return s.len() as i32;
}

@noinline
pub fn dyn_append(s: &mut String, t: str) {
    s.push_str(t);
}

@noinline
pub fn dyn_lit_append(s: &mut String) {
    s.push_str(", ");
}

pub fn main() i32 {
    let mut s = String::new();
    dyn_append(&mut s, "hi");
    dyn_lit_append(&mut s);
    return lit_println() + lit_nul() + lit_braces() + sso_println() + sso_len() + s.len() as i32;
}
)";

fn fn_section(all: str, name: str) String {
    let hdr = format("fn @{}", name);
    let pos = all.find(&hdr);
    assert(pos >= 0, "expected function header in opt-lir");
    let start = pos as usize;
    let tail = all.slice(start + hdr.len(), all.len());
    let next_fn = tail.find("\nfn @");
    let next_data = tail.find("\ndata ");
    let mut end = all.len();
    if next_fn >= 0 {
        end = end.min(start + hdr.len() + next_fn as usize);
    }
    if next_data >= 0 {
        end = end.min(start + hdr.len() + next_data as usize);
    }
    return String::from_str(all.slice(start, end));
}

@test
fn inspect_literal_print_fast_path_and_string_sso_folding() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", PRINT_SSO_SRC);
    let root = p.dir();

    let r = cli::superc_in(root, "inspect --opt-lir -O2 --target=linux --arch=x86_64 main.spc");
    assert(r.ok(), "inspect --opt-lir succeeds");
    let text = r.text();

    let lp = fn_section(text, "lit_println");
    assert(lp.as_str().contains("@puts("), "literal println lowers directly to puts");
    assert(!lp.as_str().contains("String__push_bytes"), "literal println skips String buffer");
    assert(!lp.as_str().contains("sc_lk_free_sized"), "literal println has no free path");

    let ln = fn_section(text, "lit_nul");
    assert(ln.as_str().contains("@fwrite("), "NUL-containing println uses fwrite");
    assert(ln.as_str().contains("@putchar("), "NUL-containing println appends newline via putchar");
    assert(!ln.as_str().contains("@puts("), "NUL-containing println must not truncate at puts");

    let lb = fn_section(text, "lit_braces");
    assert(lb.as_str().contains("@puts("), "escaped-brace literal println lowers to puts");
    assert(!lb.as_str().contains("String__push_bytes"), "escaped-brace literal println skips String buffer");

    let sp = fn_section(text, "sso_println");
    assert(!sp.as_str().contains("String__push_bytes"), "fresh SSO String::push_str inlines push_bytes");
    assert(!sp.as_str().contains("String__grow_for"), "fresh SSO String::push_str folds grow_for");
    assert(!sp.as_str().contains("sc_lk_free_sized"), "fresh SSO String::println eliminates heap drop");
    assert(sp.as_str().contains("@fwrite("), "SSO String::println writes directly via fwrite");

    let sl = fn_section(text, "sso_len");
    assert(sl.as_str().contains("iconst.i32 12"), "fresh SSO String length folds to constant 12");
    assert(!sl.as_str().contains("String__push_bytes"), "SSO length eliminates push_bytes");
    assert(!sl.as_str().contains("sc_lk_free_sized"), "SSO length eliminates drop");

    let da = fn_section(text, "dyn_append");
    assert(da.as_str().contains("@String__push_bytes("), "dynamic String::push_str stays out of line");

    let dl = fn_section(text, "dyn_lit_append");
    assert(dl.as_str().contains("@String__push_bytes("), "literal append onto unknown String stays out of line");
    assert(text.contains("data @.str."), "opt-lir includes referenced data definitions");

    let ra = cli::superc_in(root, "inspect --asm -O2 --target=linux --arch=x86_64 --fn=lit_println main.spc");
    assert(ra.ok(), "inspect --asm for lit_println succeeds");
    assert(ra.out_has(".str."), "asm emits referenced string data label");
    assert(ra.out_has(".asciz  \"Hello World!\""), "asm emits .asciz string directive like Godbolt");

    p.mkfile(
        "folded.spc",
        "pub fn main() i32 {\n    let name = \"Super-C\";\n    println(\"Hello from {} in WebAssembly!\", name);\n    return 0;\n}\n",
    );
    let rf = cli::superc_in(root, "inspect --asm --profile=release --target=macos --arch=aarch64 folded.spc");
    assert(rf.ok(), "inspect --asm for folded println succeeds");
    assert(rf.out_has("Hello from Super-C in WebAssembly!\\n"), "asm emits folded print string");
    assert(!rf.out_has("\"Super-C\""), "asm omits dead folded fragment Super-C");
    assert(!rf.out_has("\"Hello from \""), "asm omits dead folded prefix fragment");
    assert(!rf.out_has("\" in WebAssembly!\""), "asm omits dead folded suffix fragment");

    p.mkfile(
        "dedup_cp.spc",
        "pub fn test(n: i32) i32 {\n    let name = \"Super-C\";\n    println(\"Hello from {} in WebAssembly!\", name);\n    let mut sum: i64 = 0;\n    for i in 1..=n {\n        sum += i;\n    }\n    println(\"Sum 1..=10 = {}\", sum);\n    return 0;\n}\n\npub fn main() i32 {\n    return test(0);\n}\n",
    );
    let rcp = cli::superc_in(root, "inspect --asm --profile=release --target=macos --arch=aarch64 dedup_cp.spc");
    assert(rcp.ok(), "inspect --asm for dedup + dead cp clone succeeds");
    assert(!rcp.out_has("test.cp1:"), "dead inlined IPA-CP clone test.cp1 is pruned");
    assert(!rcp.out_has(".pstr."), "folded print strings intern as deduplicated .str.* symbols");
    let needle = "\"Hello from Super-C in WebAssembly!\\n\"";
    let mut hits: usize = 0;
    let mut pos: usize = 0;
    let out_s = rcp.text();
    while pos < out_s.len() {
        let rest = out_s.slice(pos, out_s.len());
        let f = rest.find(needle);
        if f < 0 {
            break;
        }
        hits += 1;
        pos += f as usize + needle.len();
    }
    assert(hits == 1, "folded print string shared by test and main is emitted once");

    let rj = cli::superc_in(root, "inspect --json --profile=release --target=macos --arch=aarch64 dedup_cp.spc");
    assert(rj.ok(), "inspect --json --profile=release succeeds");
    assert(rj.out_has("\"asm\":"), "json output contains asm stage");
    let jtxt = rj.text();
    let asm_at = jtxt.find("\"asm\":");
    assert(asm_at >= 0, "asm key found in json");
    let asm_tail = jtxt.slice(asm_at as usize, jtxt.len());
    let lns_at = asm_tail.find("\"lines\":[");
    assert(lns_at >= 0, "asm lines array present in json");
    let lns_tail = asm_tail.slice(lns_at as usize + 9, asm_tail.len());
    let lns_end = lns_tail.find("]");
    assert(lns_end > 0, "asm lines array closes");
    let lns_body = lns_tail.slice(0, lns_end as usize);
    let mut has_nonzero = false;
    for bi in 0..lns_body.len() {
        let ch = lns_body[bi];
        if ch >= b'1' && ch <= b'9' {
            has_nonzero = true;
            break;
        }
    }
    assert(has_nonzero, "release inspect asm preserves non-zero Super-C source lines");
}

const SIMD_FFI_SRC: str = M"(import std::simd;

pub fn main() i32 {
    let a: f32x4 = [1.0, 2.0, 3.0, 4.0];
    let b: f32x4 = [10.0, 20.0, 30.0, 40.0];
    let dot = simd::reduce_add_ordered(a * b);
    println("dot = {}", dot);
    return 0;
}
)";

@test
fn inspect_excludes_ffi_and_shrinks_sc_cpu() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", SIMD_FFI_SRC);
    let root = p.dir();

    let ru = cli::superc_in(root, "inspect --opt-lir --profile=release --target=windows --arch=x86_64 main.spc");
    assert(ru.ok(), "inspect simd on windows x86_64 succeeds");
    assert(ru.out_has("fn @main"), "user main present");
    assert(!ru.out_has("sc_cpu"), "ffi/sc_cpu functions are excluded from default user inspect");

    let rq = cli::superc_in(
        root,
        "inspect --opt-lir --std --fn=sc_cpu__query --profile=release --target=windows --arch=x86_64 main.spc",
    );
    assert(rq.ok(), "inspect --std --fn=sc_cpu__query succeeds");
    assert(!rq.out_has("fn @sc_cpu__query"), "inlined private sc_cpu__query is pruned");

    let rd = cli::superc_in(
        root,
        "inspect --opt-lir --std --fn=sc_cpu__detect --profile=release --target=windows --arch=x86_64 main.spc",
    );
    assert(rd.ok(), "inspect --std --fn=sc_cpu__detect succeeds");
    let dt = rd.text();
    assert(dt.contains("fn @sc_cpu__detect"), "sc_cpu__detect present with --std");
    let mut memset_count: u32 = 0;
    let mut mpos: usize = 0;
    while mpos < dt.len() {
        let hit = dt.slice(mpos, dt.len()).find("memset ");
        if hit < 0 {
            break;
        }
        memset_count += 1;
        mpos += hit as usize + 7;
    }
    assert_eq(memset_count, 1u32);
    let mut cpuid_count: u32 = 0;
    let mut pos: usize = 0;
    while pos < dt.len() {
        let hit = dt.slice(pos, dt.len()).find("sys.cpuid ");
        if hit < 0 {
            break;
        }
        cpuid_count += 1;
        pos += hit as usize + 10;
    }
    assert(cpuid_count <= 7, "redundant cpuid(0,0) queries are deduplicated");
}

@test
fn inspect_uses_and_preserves_cache_parity() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", INSPECT_SRC);
    let root = p.dir();
    let cdir = format("{}/sc_cache", root);

    let r1 = cli::superc_env_in(root, "SC_CACHE_DIR", &cdir, "inspect --asm -O2 --target=linux --arch=x86_64 main.spc");
    assert(r1.ok(), "cold cached inspect succeeds");
    assert(r1.out_has("clamp"), "cold inspect emits user clamp");
    assert(r1.out_has("main:"), "cold inspect emits user main");

    let idir = format("{}/.inspect/linux-x86_64", cdir.as_str());
    let p_tuc = format("{}/.tu_cache", idir.as_str());
    let p_nat = format("{}/__sc_native", idir.as_str());
    let p_oc = format("{}/.opt_cache/index", idir.as_str());
    assert(fs::stat(&p_tuc).is_ok(), "inspect writes .tu_cache");
    assert(fs::stat(&p_nat).is_ok(), "inspect writes __sc_native");
    assert(fs::stat(&p_oc).is_ok(), "inspect writes .opt_cache/index");
    let p_prove = format("{}/.prove", cdir.as_str());
    let mut pd = fs::read_dir(&p_prove).unwrap();
    let mut prove_files: usize = 0;
    while let Some(Ok(_)) = pd.next() {
        prove_files += 1;
    }
    assert(prove_files > 0, "inspect populates shared .prove cache");

    let r2 = cli::superc_env_in(root, "SC_CACHE_DIR", &cdir, "inspect --asm -O2 --target=linux --arch=x86_64 main.spc");
    assert(r2.ok(), "warm cached inspect succeeds");
    assert_eq(r1.text(), r2.text());

    let rs1 = cli::superc_env_in(
        root,
        "SC_CACHE_DIR",
        &cdir,
        "inspect --asm --std --fn=clamp -O2 --target=linux --arch=x86_64 main.spc",
    );
    let rs2 = cli::superc_env_in(
        root,
        "SC_CACHE_DIR",
        &cdir,
        "inspect --asm --std --fn=clamp -O2 --target=linux --arch=x86_64 main.spc",
    );
    assert(rs1.ok() && rs2.ok(), "inspect --std with cache succeeds");
    assert_eq(rs1.text(), rs2.text());
}

const COALESCE_REFLECT_SRC: str = M"(struct User {
    pub id: u64,
    pub name: str<'static>,
    pub active: bool,
}

fn dump_layout<T>(val: &T) {
    let info = Reflect::type_info::<T>();
    println("{} ({} bytes):", info.name, info.size);
    inline for f in Reflect::fields(val) {
        println("  field '{}' (offset {}, {} bytes)", f.name, f.offset, f.size);
    }
}

pub fn main() i32 {
    let u = User { id: 7, name: "Ada", active: true };
    dump_layout(&u);
    return 0;
}
)";

@test
fn inspect_reflect_print_coalescing() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", COALESCE_REFLECT_SRC);
    let root = p.dir();

    let r = cli::superc_in(root, "inspect --opt-lir -O2 --fn=main main.spc");
    assert(r.ok(), "inspect --opt-lir on reflection dump_layout succeeds");
    let text = r.text();
    let fm = fn_section(text, "main");
    let mut n_write: u32 = 0;
    let mut pos: usize = 0;
    while pos < fm.len() {
        let hit = fm.as_str().slice(pos, fm.len()).find("call @sugar_write_out(");
        if hit < 0 {
            break;
        }
        n_write += 1;
        pos += hit as usize + 22;
    }
    assert_eq(n_write, 1u32);
    assert(fm.as_str().contains("iconst.i64 124"), fm.as_str());

    let rb = p.native_build("-O2", "main.spc");
    assert(rb.ok(), "build -O2 reflection dump_layout succeeds");
    let rr = p.run_bin_env("");
    assert(rr.ok(), "running built reflection dump_layout succeeds");
    assert_eq(
        rr.text(),
        "User (32 bytes):\n  field 'id' (offset 0, 8 bytes)\n  field 'name' (offset 8, 16 bytes)\n  field 'active' (offset 24, 1 bytes)\n",
    );
}
