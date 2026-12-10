// First-class SoA & AoSoA negative diagnostics, borrow-checker rules, cross-module field
// visibility, LSP column completion, and `-O3 --opt-report` SIMD vectorization.
import tests::harness as h;
import tests::cli_harness as cli;
import lsp::json as json;
import module::loader as loader;

const SOA_HDR: str = M"(import std::collections::soa as *;
@derive(Copy)
struct P {
    pub x: f32,
    pub y: f32,
}
extend P {
    pub fn bump(self: &mut Self) {
        self.x += 1.0;
    }
}
struct E {
    pub name: String,
}
)";

@test
fn soa_virtual_element_and_aosoa_diagnostics() {
    let mut b = cli::Batch::new(SOA_HDR, "fn main() i32 {\n    return 0;\n}\n");
    b.add(
        "address of SoA virtual element",
        M"(fn f() {
    let mut s = SoA::<P>::new();
    s.push(P { x: 1.0, y: 2.0 });
    let _r = &s[0];
}
)",
        "cannot take a reference to a virtual",
    );
    b.add(
        "mutable address of AoSoA virtual element",
        M"(fn f() {
    let mut a = AoSoA::<P, 8>::new();
    a.push(P { x: 1.0, y: 2.0 });
    let _r = &mut a[0];
}
)",
        "cannot take a reference to a virtual",
    );
    b.add(
        "address of SoA for-loop binder",
        M"(fn f() {
    let mut s = SoA::<P>::new();
    s.push(P { x: 1.0, y: 2.0 });
    for p in &mut s {
        let _r = &mut p;
    }
}
)",
        "cannot take a reference to a virtual",
    );
    b.add(
        "mut self method on SoA virtual element",
        M"(fn f() {
    let mut s = SoA::<P>::new();
    s.push(P { x: 1.0, y: 2.0 });
    s[0].bump();
}
)",
        "&mut self",
    );
    b.add(
        "flat column slice on AoSoA rejected",
        M"(fn f() {
    let mut a = AoSoA::<P, 8>::new();
    a.push(P { x: 1.0, y: 2.0 });
    let _xs = a.x;
}
)",
        "cannot project flat column slice",
    );
    b.add(
        "non-Copy SoA whole-element gather",
        M"(fn f() {
    let mut s = SoA::<E>::new();
    s.push(E { name: String::from("a") });
    let _e = s[0];
}
)",
        "Copy",
    );
    b.add(
        "non-Copy SoA for-loop whole-element read",
        M"(fn f() {
    let mut s = SoA::<E>::new();
    s.push(E { name: String::from("a") });
    for e in &s {
        let _c = e;
    }
}
)",
        "Copy",
    );
    b.add("AoSoA non-power-of-two width 3", M"(fn f() {
    let _a = AoSoA::<P, 3>::new();
}
)", "power of two");
    b.add("AoSoA zero width", M"(fn f() {
    let _a = AoSoA::<P, 0>::new();
}
)", "power of two");
    b.add("SoA of non-struct primitive", M"(fn f() {
    let _s = SoA::<i32>::new();
}
)", "struct");
    b.add(
        "mutate through immutable SoASlice",
        M"(fn f() {
    let mut s = SoA::<P>::new();
    s.push(P { x: 1.0, y: 2.0 });
    let sl = s.as_slice();
    sl[0].x = 2.0;
}
)",
        "cannot assign",
    );
    b.add(
        "mutate through immutable SoA for-loop",
        M"(fn f() {
    let mut s = SoA::<P>::new();
    s.push(P { x: 1.0, y: 2.0 });
    for p in &s {
        p.x = 2.0;
    }
}
)",
        "cannot assign",
    );
    h::expect_build_errs(b);
}

@test
fn soa_borrowck_rules() {
    let mut b = cli::Batch::new(SOA_HDR, "fn main() i32 {\n    return 0;\n}\n");
    b.add(
        "push while holding column slice",
        M"(fn f() i32 {
    let mut s = SoA::<P>::new();
    s.push(P { x: 1.0, y: 2.0 });
    let xs = &s.x;
    s.push(P { x: 3.0, y: 4.0 });
    return if xs[0] > 0.0 { 0 } else { 1 };
}
)",
        "borrow",
    );
    b.add(
        "overlapping mut and shared borrow of same column",
        M"(fn f() {
    let mut s = SoA::<P>::new();
    s.push(P { x: 1.0, y: 2.0 });
    let xm = &mut s.x;
    let xr = &s.x;
    xm[0] = xr[0] + 1.0;
}
)",
        "borrow",
    );
    h::expect_build_errs(b);
}

@test
fn soa_cross_module_private_field_rejected() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/secret.spc",
        M"(@derive(Copy)
pub struct Hidden {
    pub vis: f32,
    secret: f32,
}
pub fn make() Hidden {
    return Hidden { vis: 1.0, secret: 2.0 };
}
)",
    );
    p.mkfile(
        "src/main.spc",
        M"(import std::collections::soa as *;
import secret as sec;
fn main() i32 {
    let mut s = SoA::<sec::Hidden>::new();
    s.push(sec::make());
    let _x = s.secret;
    return 0;
}
)",
    );
    let r = cli::superc_in(p.dir(), "build");
    assert(!r.ok(), "private column field access across module must fail");
    assert(r.out_has("private"), "error mentions private field");
    p.free();
}

fn lsp_frame(out: &mut String, body: &String) {
    out.format_into("Content-Length: {}\r\n\r\n", body.len());
    out.push_string(body);
}

@test
fn soa_lsp_column_completion() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    let src_clean = M"(import std::collections::soa as *;
@derive(Copy)
struct Particle {
    pub x: f32,
    pub y: f32,
}
fn main() i32 {
    let mut s = SoA::<Particle>::new();
    s.push(Particle { x: 1.0, y: 2.0 });
    return if s.x[0] > 0.0 { 0 } else { 1 };
}
)";
    let src_dot = M"(import std::collections::soa as *;
@derive(Copy)
struct Particle {
    pub x: f32,
    pub y: f32,
}
fn main() i32 {
    let mut s = SoA::<Particle>::new();
    s.push(Particle { x: 1.0, y: 2.0 });
    let _xs = s.
    return 0;
}
)";
    p.mkfile("src/main.spc", src_clean);
    let root = p.dir();
    let mut ses = String::new();
    let mut b = String::from_str(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":\"file://",
    );
    b.push_str(root);
    b.push_str("\",\"capabilities\":{}}}");
    lsp_frame(&mut ses, &b);

    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\",\"languageId\":\"super-c\",\"version\":1,\"text\":");
    json::dump_escaped(src_clean, &mut b);
    b.push_str("}}}");
    lsp_frame(&mut ses, &b);

    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\",\"version\":2},\"contentChanges\":[{\"text\":");
    json::dump_escaped(src_dot, &mut b);
    b.push_str("}]}}");
    lsp_frame(&mut ses, &b);

    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/completion\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\"},\"position\":{\"line\":9,\"character\":16}}}");
    lsp_frame(&mut ses, &b);

    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"shutdown\",\"params\":null}");
    lsp_frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
    lsp_frame(&mut ses, &b);

    p.mkfile("session.bin", &ses);
    let mut cmd = String::new();
    cmd.push_str("\"");
    cmd.push_str(cli::superc_path());
    cmd.push_str("\" lsp");
    let mut inp = String::from_str(root);
    inp.push_str("/session.bin");
    let mut outp = String::from_str(root);
    outp.push_str("/out.txt");
    let mut errp = String::from_str(root);
    errp.push_str("/err.txt");
    assert(cli::run_io(cmd.cstr(), inp.cstr(), outp.cstr(), errp.cstr()) == 0, "lsp exited cleanly");
    let out = loader::read_file(&outp).unwrap();
    let txt = out.as_str();
    assert(txt.contains("\"label\":\"x\""), "SoA completion offers column x");
    assert(txt.contains("\"label\":\"y\""), "SoA completion offers column y");
    assert(!txt.contains("__gen_"), "LSP never leaks synthesized struct names");
    p.free();
}

@test
fn soa_and_aosoa_opt_report_vectorizes() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        M"(import std::collections::soa as *;
@derive(Copy)
struct Particle {
    pub x: f32,
    pub y: f32,
    pub z: f32,
    pub vx: f32,
    pub vy: f32,
    pub vz: f32,
}
@noinline
fn step_soa(s: &mut SoA<Particle>, dt: f32) {
    for p in s {
        p.x += p.vx * dt;
        p.y += p.vy * dt;
        p.z += p.vz * dt;
    }
}
@noinline
fn step_slice(mut s: SoASliceMut<Particle>, dt: f32) {
    for p in &mut s {
        p.x += p.vx * dt;
        p.y += p.vy * dt;
        p.z += p.vz * dt;
    }
}
@noinline
fn step_aosoa(a: &mut AoSoA<Particle, 8>, dt: f32) {
    for p in a {
        p.x += p.vx * dt;
        p.y += p.vy * dt;
        p.z += p.vz * dt;
    }
}
@noinline
fn step_local(n: usize, dt: f32) f32 {
    let mut s = SoA::<Particle>::with_capacity(n);
    for i in 0usize..n {
        s.push(Particle { x: i as f32, y: 0.0, z: 1.0, vx: 1.0, vy: 2.0, vz: 3.0 });
    }
    for p in &mut s {
        p.x += p.vx * dt;
        p.y += p.vy * dt;
        p.z += p.vz * dt;
    }
    let mut acc: f32 = 0.0;
    for p in &s {
        acc += p.x + p.y + p.z;
    }
    return acc;
}
fn main() i32 {
    let mut s = SoA::<Particle>::with_capacity(64);
    let mut a = AoSoA::<Particle, 8>::with_capacity(64);
    for i in 0usize..64 {
        let pt = Particle { x: i as f32, y: 0.0, z: 1.0, vx: 1.0, vy: 2.0, vz: 3.0 };
        s.push(pt);
        a.push(pt);
    }
    step_soa(&mut s, 0.25);
    step_soa(&mut s, 0.5);
    step_slice(s[0usize..64usize], 0.25);
    step_slice(s[0usize..64usize], 0.5);
    step_aosoa(&mut a, 0.25);
    step_aosoa(&mut a, 0.5);
    let t = step_local(64, 0.25) + step_local(32, 0.5);
    return if s[10].x > 10.0 && a[10].x > 10.0 && t > 0.0 { 0 } else { 1 };
}
)",
    );
    let rep = format("{}/opt.jsonl", p.dir());
    let r = p.native_build(format("-O3 --opt-report={}", rep.as_str()).as_str(), "");
    assert(r.ok(), "O3 opt-report build succeeds");
    let run = p.run_bin();
    assert_eq(run, 0);
    let txt = cli::read_text(&rep);
    let s = txt.as_str();
    assert(
        s.contains("\"pass\":\"vectorize\",\"status\":\"applied\",\"function\":\"main__step_soa\""),
        "step_soa (6 columns) vectorizes without overlap-check bailout",
    );
    assert(
        s.contains("\"pass\":\"vectorize\",\"status\":\"applied\",\"function\":\"main__step_slice\""),
        "step_slice (6 columns) vectorizes without overlap-check bailout",
    );
    assert(
        s.contains("\"pass\":\"vectorize\",\"status\":\"applied\",\"function\":\"main__step_aosoa\""),
        "step_aosoa (6 columns) vectorizes",
    );
    assert(
        s.contains("\"pass\":\"vectorize\",\"status\":\"applied\",\"function\":\"main__step_local\""),
        "step_local vectorizes",
    );
    assert(
        !s.contains("\"pass\":\"bounds_check\",\"status\":\"kept\",\"function\":\"main__step_soa\""),
        "step_soa has 0 kept bounds",
    );
    assert(
        !s.contains("\"pass\":\"bounds_check\",\"status\":\"kept\",\"function\":\"main__step_slice\""),
        "step_slice has 0 kept bounds",
    );
    assert(
        !s.contains("\"pass\":\"bounds_check\",\"status\":\"kept\",\"function\":\"main__step_aosoa\""),
        "step_aosoa has 0 kept bounds",
    );
    p.free();
}
