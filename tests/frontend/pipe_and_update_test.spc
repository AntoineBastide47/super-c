// Tests for pipe operator `|>`, struct update `..base`, `std::patch` (`Patch<T>`, `Projected<T>`),
// and formatter preservation for both new forms.
import tests::harness as h;
import fmt::builder as fbld;

@test
fn pipe_operator_runs() {
    let mut b = h::ExitBatch::new();
    b.add(
        "pipe bare, multi-arg, chained, precedence, and iter pipeline",
        M"(import std::iter;
fn double(x: i32) i32 { return x * 2; }
fn scale(x: i32, f: i32) i32 { return x * f; }
fn clamp(x: i32, lo: i32, hi: i32) i32 {
    if x < lo { return lo; }
    if x > hi { return hi; }
    return x;
}
fn id<T>(x: T) T { return x; }
fn main() i32 {
    let a = 14 |> scale(3) |> clamp(0, 100);
    if a != 42 { return 1; }
    let b = 2 + 3 |> double |> id::<i32>;
    if b != 10 { return 2; }
    let c = -5 |> scale(3) |> clamp(0, 100);
    if c != 0 { return 3; }
    let mut v = Vector::<i32>::new();
    v.push(1);
    v.push(2);
    v.push(3);
    v.push(4);
    let sum = v.iter()
        |> iter::map(|x: &i32| *x * 10)
        |> iter::filter(|x: &i32| *x >= 20)
        |> iter::fold(0i32, |acc: i32, x: i32| acc + x);
    if sum != 90 { return 4; }
    return 0;
}
)",
        0,
    );
    b.run();
}

@test
fn struct_update_runs() {
    let mut b = h::ExitBatch::new();
    b.add(
        "Copy struct update, owning field move/drop, generic inference, and full copy",
        M"(struct Config {
    pub host: str<'static>,
    pub port: u16,
    pub tls: bool,
}
struct Account {
    pub handle: String,
    pub plan: String,
    pub seats: i32,
}
struct Pair<A, B> {
    pub first: A,
    pub second: B,
}
fn main() i32 {
    let base = Config { host: "localhost", port: 80, tls: false };
    let prod = Config { port: 443, tls: true, ..base };
    if prod.host != "localhost" || prod.port != 443 || !prod.tls { return 1; }
    let clone_cfg = Config { ..prod };
    if clone_cfg.port != 443 { return 2; }

    let ada = Account {
        handle: String::from_str("ada_lovelace_heap_string_over_23_bytes"),
        plan: String::from_str("free_plan_heap_string_over_23_bytes"),
        seats: 1,
    };
    let upgraded = Account {
        plan: String::from_str("pro_plan_heap_string_over_23_bytes"),
        seats: 5,
        ..ada
    };
    if upgraded.handle.as_str() != "ada_lovelace_heap_string_over_23_bytes" { return 3; }
    if upgraded.plan.as_str() != "pro_plan_heap_string_over_23_bytes" { return 4; }
    if upgraded.seats != 5 { return 5; }

    let p = Pair::<i32, bool> { first: 10, second: false };
    let q = Pair { second: true, ..p };
    if q.first != 10 || !q.second { return 6; }
    return 0;
}
)",
        0,
    );
    b.run();
}

@test
fn struct_update_errors() {
    h::expect_err_msg(
        "struct update rejected on union",
        M"(union U { pub a: i32, pub b: f32 }
fn main() i32 {
    let u = U { a: 1 };
    let _v = U { b: 2.0, ..u };
    return 0;
}
)",
        "only supported on structs",
    );
    h::expect_err_msg(
        "struct update rejected on mismatched base type",
        M"(struct A { pub x: i32 }
struct B { pub x: i32 }
fn main() i32 {
    let b = B { x: 1 };
    let _a = A { ..b };
    return 0;
}
)",
        "mismatched types",
    );
    h::expect_err_msg(
        "struct update rejected on custom Free type",
        M"(struct Res { pub id: i32 }
extend Res as Free { fn free(self: &mut Self) {} }
fn main() i32 {
    let r = Res { id: 1 };
    let _s = Res { id: 2, ..r };
    return 0;
}
)",
        "custom Free implementation",
    );
}

@test
fn std_patch_and_projected() {
    let mut b = h::ExitBatch::new();
    b.add(
        "Patch<T> empty, apply, apply_ref, merge, and Projected<T>",
        M"(import std::patch as *;

struct User {
    @reflect(project)
    pub id: i32,
    pub name: String,
    @reflect(project)
    pub seats: i32,
}

struct Point {
    pub x: i32,
    pub y: i32,
}

fn main() i32 {
    let mut u = User {
        id: 7,
        name: String::from_str("ada_original_heap_string_long_enough"),
        seats: 1,
    };
    let mut p = Patch::<User>::empty();
    if !p.is_empty() { return 1; }
    p.seats = Some(5);
    if p.is_empty() { return 2; }
    let mut p2 = Patch::<User>::empty();
    p2.name = Some(String::from_str("ada_updated_heap_string_long_enough"));
    p.merge(p2);
    p.apply(&mut u);
    if u.id != 7 || u.seats != 5 { return 3; }
    if u.name.as_str() != "ada_updated_heap_string_long_enough" { return 4; }

    let proj = Projected::<User>::from_ref(&u);
    if proj.id != 7 || proj.seats != 5 { return 5; }

    let mut pt = Point { x: 1, y: 2 };
    let mut pp = Patch::<Point>::empty();
    pp.x = Some(40);
    apply_ref(&pp, &mut pt);
    if pt.x != 40 || pt.y != 2 { return 6; }
    return 0;
}
)",
        0,
    );
    b.run();
}

@test
fn fmt_preserves_pipe_and_struct_update() {
    let src = "fn f(a: i32, b: i32) i32 {\n    return a |> scale(b) |> clamp(0, 100);\n}\n\nfn g(base: S) S {\n    return S { x: 1, ..base };\n}\n";
    let pa = h::parse_ast_for_fmt(src);
    assert_eq(pa.errors, 0);
    let mut out = String::new();
    fbld::format_program(&pa.ast, src, 120, &mut out);
    assert_eq(out.as_str(), src);
}
