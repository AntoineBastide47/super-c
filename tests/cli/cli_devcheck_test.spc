// The compiler's own verification gates, driven through a real build: SC_FACTS_CHECK (semantic
// tables frozen after typecheck), SC_LAYOUT (pool types satisfy the C layout invariants), and
// SC_CORE_IR (inlined bodies re-verify, proven bounds checks re-prove). A gate reports what it finds
// and does not fail the build: on a valid program all three run together, find nothing, and leave a
// working binary.
import tests::cli_harness as cli;

const PROG: str = "struct Pt { pub x: i32, pub y: i32 }\nenum Shape { Dot, Seg(i32), Box { w: i32, h: i32 } }\nextend Pt { fn sum(self: &Pt) i32 { return self.x + self.y; } }\nfn area(s: &Shape) i32 {\n    return switch s {\n        Dot => 0,\n        Seg(n) => *n,\n        Box { w, h } => *w * *h,\n    };\n}\nfn main() i32 {\n    let mut v = Vector::<i32>::new();\n    for i in 0..8 { v.push(i * i); }\n    let mut t = 0;\n    for i in 0..v.len() { t += v[i]; }\n    let p = Pt { x: 3, y: 4 };\n    let s = Shape::Box { w: 2, h: 5 };\n    return t + p.sum() + area(&s) - 157;\n}\n";

@test
fn verification_gates_accept_a_valid_build() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", PROG);
    let root = p.dir();
    let r = cli::superc_env_in(root, "SC_FACTS_CHECK", "1 SC_LAYOUT=1 SC_CORE_IR=1", "build");
    assert(r.ok(), "all three gates accept a valid build");
    assert(!r.out_has("changed semantic type-check tables"), "SC_FACTS_CHECK found no mutation");
    assert(r.out_shows("modules, no table changed"), "SC_FACTS_CHECK ran and found nothing");
    assert(!r.out_has("invariant violation"), "SC_LAYOUT found no violation");
    assert(r.out_shows(" 0 violations"), "SC_LAYOUT ran and found nothing");
    assert(!r.out_has("SC_CORE_IR:"), "SC_CORE_IR found no violation");
    assert(r.out_shows("core-ir check: ") && !r.out_has("core-ir check: 0 bodies"), "SC_CORE_IR re-verified bodies");
    if !cli::on_wasm() {
        let exe = format("{}/app{}", root, unsafe str::from_cstr(cli::binext()));
        assert_eq(cli::exe_env_in(&exe, root, "SC_NONE", "", "").exit, 0);
    }
}
