// CLI tests for modules, generics, extends, interfaces, and reflection.
import tests::cli::cli_test::helpers as *;
import tests::cli_harness as cli;
import tests::harness as h;
import stdio;
import stdlib;
import module::loader as loader;
import std::parallel::runtime as prt;
import std::parallel::sync as psync;

struct Cmd {
    pub b: [char; 2048],
}

// A method a plain extend defines in one module and an overlapping plain extend of the same type
// defines again in another is a duplicate definition, reported once every module is checked, at the
// module that extends another module's type (a std definition comes first), naming the other.
// Disjoint extends in two modules each define the name.
@test
fn duplicate_items_across_modules() {
    let p = cli::proj_new();
    let root = p.dir();
    p.mkfile(
        "lib.spc",
        "pub struct P {\n    pub a: i32,\n}\n\nextend P {\n    pub fn get(self: &P) i32 {\n        return self.a;\n    }\n}\n",
    );
    p.mkfile(
        "main.spc",
        "import lib;\n\nextend lib::P {\n    pub fn get(self: &lib::P) i32 {\n        return 2;\n    }\n}\n\nfn main() i32 {\n    let p = lib::P { a: 1 };\n    return p.get();\n}\n",
    );
    let r = p.compile("main.spc");
    assert(r.exit != 0, "a duplicate across modules fails");
    assert(
        r.out_shows(
            format(
                "error: duplicate definition of 'get' for 'lib::P': module 'lib' also defines it\n--> {}/main.spc:4:12",
                root,
            ).as_str(),
        ),
    );
    assert(r.out_shows(format("= note: the other definition is here\n--> {}/lib.spc:6:12", root).as_str()));
    p.mkfile(
        "sdup.spc",
        "extend String {\n    pub fn capacity(self: &String) usize {\n        return 7;\n    }\n}\n\nfn main() i32 {\n    return 0;\n}\n",
    );
    let s = p.compile("sdup.spc");
    assert(s.exit != 0, "a duplicate of a std method fails");
    assert(
        s.out_shows(
            format(
                "error: duplicate definition of 'capacity' for 'String': module '__std::string' also defines it\n--> {}/sdup.spc:2:12",
                root,
            ).as_str(),
        ),
    );
    p.mkfile(
        "gen.spc",
        "pub struct W<T> {\n    pub v: T,\n}\n\nextend W<u8> {\n    pub fn get(self: &Self) i32 {\n        return 1;\n    }\n}\n",
    );
    p.mkfile(
        "use.spc",
        "import gen;\n\nextend gen::W<i32> {\n    pub fn get(self: &Self) i32 {\n        return 2;\n    }\n}\n\nfn main() i32 {\n    let a = gen::W::<u8> { v: 1 };\n    let b = gen::W::<i32> { v: 1 };\n    return a.get() * 10 + b.get() - 12;\n}\n",
    );
    let u = p.native_build("", "use.spc");
    assert(u.ok());
    assert_eq(p.run_bin(), 0);
}

// A second module's enums used across the boundary: value return, payload-less match, payload construction
// and match. Drives the multi-file build/ tree (subdirs) through cc + run.
@test
fn cross_module_enum() {
    let p = cli::proj_new();
    p.mkfile(
        "lib/lib.spc",
        M"(pub enum Color { Red, Green = 5, Blue }
pub enum Box { Empty, Filled(i32) }
pub fn red() Color { return Color::Red; }
)",
    );
    p.mkfile(
        "xm.spc",
        M"(import lib::lib;
extern "C" { fn exit(code: i32) void; }
fn color_code(c: lib::lib::Color) i32 { return switch c { Red => 1, Green => 2, Blue => 3, }; }
fn box_amt(b: lib::lib::Box) i32 { return switch b { Filled(n) => n, Empty => -1, }; }
fn main() i32 { let c = lib::lib::red(); let b = lib::lib::Box::Filled(20);
  unsafe exit(color_code(c) + box_amt(b)); return 0; }
)",
    );
    let r = p.native_build("", "xm.spc");
    assert(r.ok(), "the program compiles");
    assert_eq(p.run_bin(), 21);
}

@test
fn reflection_tail() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(enum Shape { Dot, Pair(i32, i64), Tri { a: u8, b: i32, c: i64 }, }
struct PP { pub x: i32, pub y: i32, }
fn width<V>(x: &V) usize { let _ = x; return sizeof(V); }
fn payload_widths<T>(e: &T) usize {
  let mut s: usize = 0;
  inline for v in Reflect::variants(e) {
    if v.is_active { inline for p in Reflect::payloads(v) { s += width(&p.value); } }
  }
  return s;
}
const fn reset<V: Default>(v: &mut V) { *v = V::default(); }
const fn cmut() i32 {
  let mut p = PP { x: 5, y: 6 };
  inline for f in Reflect::fields(&mut p) { if f.index == 1 { reset(&mut f.value); } }
  return p.x * 10 + p.y;
}
static_assert(cmut() == 50, "ctfe mut projection");
const fn cvars() i64 {
  let s = Shape::Pair(3, 4);
  let mut t: i64 = 0;
  inline for v in Reflect::variants(&s) { if v.is_active && v.payload == 2 { t += v.tag as i64 + 100; } }
  return t;
}
static_assert(cvars() == 101, "ctfe variants");
fn main() i32 {
  let s1 = Shape::Dot;
  let s2 = Shape::Pair(1, 2);
  let s3 = Shape::Tri { a: 1, b: 2, c: 3 };
  if payload_widths(&s1) != 0 { return 1; }
  if payload_widths(&s2) != 12 { return 2; }
  if payload_widths(&s3) != 13 { return 3; }
  let p2 = PP { x: 3, y: 4 };
  let ti = Reflect::type_info::<PP>();
  let mut n: usize = 0;
  inline for i in 0..ti.fields.len { n += 1; }
  if n != 2 { return 4; }
  let mut off1: usize = 99;
  inline for f in Reflect::fields(&p2) { if f.index == 1 { off1 = f.offset; } let _ = f.kind; let _ = f.size; }
  if off1 != 4 { return 5; }
  print("tail ok\n");
  return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok());
    let rr = p.run_bin_env("");
    assert(rr.ok());
    assert(rr.out_shows("tail ok"), "payloads, CTFE mutation, and binder metadata all hold");
    // Three-module obligation chain: the diagnostic lands at the binding call, two hops out.
    let p2 = cli::proj_new();
    p2.mkfile(
        "hop.spc",
        M"(pub interface Pretty { fn m(self: &Self) i64; }
extend i32 as Pretty { pub fn m(self: &i32) i64 { return (*self) as i64 + 0; } }
pub fn render<V: Pretty>(v: &V) i64 { return v.m(); }
pub fn dump_all<T>(v: &T) i64 { let mut s: i64 = 0; inline for f in Reflect::fields(v) { s += render(&f.value); } return s; }
)",
    );
    p2.mkfile("hop2.spc", M"(import hop;
pub fn wrap<T>(v: &T) i64 { return hop::dump_all(v); }
)");
    p2.mkfile(
        "main.spc",
        M"(import hop2;
struct Bad { pub a: i32, pub b: bool, }
fn main() i32 { let b = Bad { a: 1, b: true }; let _ = hop2::wrap(&b); return 0; }
)",
    );
    p2.expect_fail("main.spc", "does not satisfy a bound the callee's reflection loop requires");
}

// An 18-module recursive call cycle hands the bound up one module per discharge pass, so the
// diagnostic needs more passes than a fixed pass cap of 16 allowed; the cycle offers the same
// bounds again on every pass, and the passes still end.
@test
fn reflect_bound_chain_past_sixteen_hops() {
    let p = cli::proj_new();
    p.mkfile(
        "m18.spc",
        M"(import m1;
pub interface Pretty { fn m(self: &Self) i64; }
extend i32 as Pretty { pub fn m(self: &i32) i64 { return *self; } }
pub fn render<V: Pretty>(v: &V) i64 { return v.m(); }
pub fn w18<T>(v: &T, n: i32) i64 { if n > 0 { return m1::w1(v, n - 1); } let mut s: i64 = 0; inline for f in Reflect::fields(v) { s += render(&f.value); } return s; }
)",
    );
    for k in 1..18 {
        let name = format("m{}.spc", k);
        let text = format(
            "import m{};\npub fn w{}<T>(v: &T, n: i32) i64 {{ return m{}::w{}(v, n); }}\n",
            k + 1,
            k,
            k + 1,
            k + 1,
        );
        p.mkfile(&name, &text);
    }
    p.mkfile(
        "main.spc",
        M"(import m1;
struct Bad { pub a: i32, pub b: bool, }
fn main() i32 { let b = Bad { a: 1, b: true }; let _ = m1::w1(&b, 1); return 0; }
)",
    );
    p.expect_fail("main.spc", "does not satisfy a bound the callee's reflection loop requires");
    // A cycle that wraps the type argument once per turn hands up a new bound on every pass: the
    // limit on a module's bounds ends the passes with an error.
    let p2 = cli::proj_new();
    p2.mkfile(
        "m1.spc",
        M"(import m2;
pub struct W<T> { pub a: i32, }
pub fn w1<T>(v: &T, n: i32) i64 { let _ = v; if n > 0 { let w = W::<T> { a: 1 }; return m2::w2(&w, n - 1); } return 0; }
)",
    );
    p2.mkfile(
        "m2.spc",
        M"(import m1;
pub interface Pretty { fn m(self: &Self) i64; }
extend i32 as Pretty { pub fn m(self: &i32) i64 { return *self; } }
pub fn render<V: Pretty>(v: &V) i64 { return v.m(); }
pub fn w2<T>(v: &T, n: i32) i64 { let mut s: i64 = m1::w1(v, n); inline for f in Reflect::fields(v) { s += render(&f.value); } return s; }
)",
    );
    p2.mkfile(
        "main.spc",
        M"(import m1;
struct Good { pub a: i32, }
fn main() i32 { let g = Good { a: 1 }; let _ = m1::w1(&g, 1); return 0; }
)",
    );
    p2.expect_fail("main.spc", "a generic function reaches itself with a growing type argument");
}

@test
fn growing_instantiation_is_reported() {
    // Without reflection: a generic function or type that reaches itself with a growing type
    // argument is refused once the instantiations nest past the bound, never by exhausting the stack.
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(struct W<T> { pub v: T }
fn f<T>(x: T, n: i32) i32 { if n > 0 { return f::<W<T>>(W::<T> { v: x }, n - 1); } return n; }
fn main() i32 { return f::<i32>(1, 3); }
)",
    );
    p.expect_fail("main.spc", "generic instantiation nests deeper than 256 levels");
    let q = cli::proj_new();
    q.mkfile(
        "main.spc",
        M"(struct W<T> { pub v: T, pub n: Option<Box<W<W<T>>>> }
fn main() i32 { let w = W::<i32> { v: 1, n: Option::<Box<W<W<i32>>>>::None }; return w.v - 1; }
)",
    );
    // The chain is refused inside std's Option/Box bodies, but the error names the user's type.
    let rq = q.compile("main.spc");
    assert(rq.exit != 0, "the growing type fails the build");
    assert(rq.out_has("generic instantiation nests deeper than 256 levels"), "the depth error is reported");
    assert(rq.out_has("main.spc:1:10"), "the error is located at the user's type parameter");
    assert(!rq.out_has("option.spc"), "the error is not located in std");
}

fn reflect_enum_variants(b: &mut h::ExitBatch) {
    b.add(
        "reflect enum variants",
        M"(enum Shape { Dot, Line(i64), Label(str), Pair(i32, i32), }
fn main() i32 {
  let a = Shape::Dot;
  let b = Shape::Line(42);
  let c = Shape::Label("hi");
  let d = Shape::Pair(1, 2);
  let sa = reflect_variant_string(&a);
  let sb = reflect_variant_string(&b);
  let sc = reflect_variant_string(&c);
  let sd = reflect_variant_string(&d);
  let ok = sa.as_str() == "Dot" && sb.as_str() == "Line(42)" && sc.as_str() == "Label(hi)" && sd.as_str() == "Pair(1, 2)";
  if !ok { return 1; }
  return 0;
}
)",
        0,
    );
}

fn reflect_derives(b: &mut h::ExitBatch) {
    b.add(
        "reflect derives",
        M"(struct Point { pub x: i32, pub y: u8, }
struct Nested { pub p: Point, pub n: i64, }
extend Point as Format { pub fn fmt(self: &Point) String { return reflect_string(self); } }
extend Point as Eq {}
extend Point as Hash {}
extend Nested as Eq {}
extend Nested as Hash {}
fn main() i32 {
  let p = Point { x: 7, y: 3 };
  let s = reflect_string(&p);
  let ok = s.as_str() == "Point { x: 7, y: 3 }";
  s.free();
  if !ok { return 1; }
  let nv = Nested { p: Point { x: 1, y: 2 }, n: 9 };
  let s2 = reflect_string(&nv);
  let ok2 = s2.as_str() == "Nested { p: Point { x: 1, y: 2 }, n: 9 }";
  s2.free();
  if !ok2 { return 2; }
  let q = Point { x: 7, y: 3 };
  let r = Point { x: 7, y: 4 };
  if hash(&p) != hash(&q) { return 3; }
  if hash(&p) == hash(&r) { return 4; }
  if hash(&nv) == 0 { return 5; }
  return 0;
}
)",
        0,
    );
}

@test
fn derive_and_interface_defaults() {
    let p = cli::proj_new();
    p.mkfile(
        "lib.spc",
        M"(pub interface Pretty {
  fn pp(self: &Self) String { return reflect_string(self); }
}
@derive(Format, Eq, Hash)
pub struct Point { pub x: i32, pub y: i32, }
)",
    );
    p.mkfile(
        "main.spc",
        M"(import lib;
@derive(Format, Eq, Hash)
enum Shape { Dot, Line(i32), Pair(i32, i64), }
@derive(Format, lib::Pretty)
struct Duo<A: Format, B: Format> { pub a: A, pub b: B, }
fn main() i32 {
  let p = lib::Point { x: 1, y: 2 };
  let s = p.fmt();
  let ok = s.as_str() == "Point { x: 1, y: 2 }";
  s.free();
  if !ok { return 1; }
  let d = Shape::Dot;
  let l = Shape::Line(42);
  let l2 = Shape::Line(42);
  let l3 = Shape::Line(43);
  let pr = Shape::Pair(3, 4);
  let sv = pr.fmt();
  let ok2 = sv.as_str() == "Pair(3, 4)";
  sv.free();
  if !ok2 { return 2; }
  let sd = d.fmt();
  let ok3 = sd.as_str() == "Dot";
  sd.free();
  if !ok3 { return 3; }
  if hash(&l) != hash(&l2) { return 4; }
  if hash(&l) == hash(&l3) { return 5; }
  if hash(&d) == hash(&pr) { return 6; }
  let q = Duo::<i32, str> { a: 7, b: "hi" };
  let qs = q.fmt();
  let qp = q.pp();
  let ok4 = qs.as_str() == "Duo { a: 7, b: hi }" && qp.as_str() == qs.as_str();
  qs.free();
  qp.free();
  if !ok4 { return 7; }
  let p2 = lib::Point { x: 1, y: 2 };
  if hash(&p) != hash(&p2) { return 8; }
  print("ok\n");
  return 0;
}
)",
    );
    assert(p.native_build("", "main.spc").ok());
    let rr = p.run_bin_env("");
    assert(rr.ok());
    assert(rr.out_shows("ok"), "@derive conformances inherit the reflection defaults across modules");

    // A field that lacks the required bound names itself at the conformance, not in the emitted C.
    let bad = cli::proj_new();
    bad.mkfile(
        "main.spc",
        M"(struct NoFmt { pub p: *const u8, }
@derive(Format)
struct Bad { pub a: i32, pub b: NoFmt, }
fn main() i32 { let b = Bad { a: 1, b: NoFmt { p: null } }; let s = b.fmt(); s.free(); return 0; }
)",
    );
    let br = bad.compile("main.spc");
    assert(br.exit != 0, "unsatisfied derived bound rejects the build");
    assert(br.out_has("does not satisfy a bound required by the interface's default method 'fmt'"));
    assert(br.out_has("field 'b' of 'Bad' is 'NoFmt'"), "the offending field names itself");
}

// The per-field bound check reads a tuple struct's member types in the struct's own module: a
// conformance declared in another module still sees the member that lacks the bound.
@test
fn derived_bound_checks_foreign_tuple_members() {
    let p = cli::proj_new();
    p.mkfile("lib.spc", "pub struct NoFmt {\n    pub p: *const u8,\n}\n\npub struct Pair(i32, NoFmt);\n");
    p.mkfile("main.spc", "import lib;\n\nextend lib::Pair as Format {}\n\nfn main() i32 {\n    return 0;\n}\n");
    let r = p.compile("main.spc");
    assert(r.exit != 0, "the unsatisfied bound rejects the build");
    assert(r.out_has("does not satisfy a bound required by the interface's default method 'fmt'"));
    assert(r.out_has("field 1 of 'Pair' is 'NoFmt'"), "the offending member names itself");
}

// A generic alias of another module expands in the importer's positions, and an importer's alias over
// it nests one level deeper.
@test
fn generic_alias_across_modules() {
    let p = cli::proj_new();
    p.mkfile(
        "lib.spc",
        M"(pub struct Pair<A, B> { pub a: A, pub b: B }
pub type Q1<T> = Pair<T, T>;
pub type Q2<T> = Q1<Q1<T>>;
pub fn mk(x: i32) Q2<i32> {
    return Pair::<Q1<i32>, Q1<i32>> { a: Pair::<i32, i32> { a: x, b: 2 }, b: Pair::<i32, i32> { a: 3, b: 4 } };
}
pub fn mk2() Q2<Q1<u8>> {
    let p = Pair::<u8, u8> { a: 1u8, b: 2u8 };
    let q = Pair::<Q1<u8>, Q1<u8>> { a: p, b: p };
    return Pair::<Q2<u8>, Q2<u8>> { a: q, b: q };
}
)",
    );
    p.mkfile(
        "main.spc",
        M"(import lib;
extern "C" { fn exit(code: i32) void; }
type Q3<T> = lib::Q2<lib::Q1<T>>;
struct W { pub q: lib::Q2<i64> }
fn get<U: Copy>(q: lib::Q2<U>) U { return q.b.a; }
fn main() i32 {
    let q: lib::Q2<i32> = lib::mk(1);
    let w = W { q: lib::Pair::<lib::Q1<i64>, lib::Q1<i64>> { a: lib::Pair::<i64, i64> { a: 5, b: 6 }, b: lib::Pair::<i64, i64> { a: 7, b: 8 } } };
    let z: Q3<u8> = lib::mk2();
    unsafe exit(q.a.a + get(q) + w.q.b.a as i32 + get(w.q) as i32 + z.b.a.b as i32); return 0;
}
)",
    );
    assert(p.native_build("", "main.spc").ok(), "the program builds");
    assert_eq(p.run_bin(), 1 + 3 + 7 + 7 + 2);
}

@test
fn format_args_via_conformance() {
    let p = cli::proj_new();
    p.mkfile("lib.spc", M"(@derive(Format, Eq, Hash)
pub struct Point { pub x: i32, pub y: i32, }
)");
    p.mkfile(
        "main.spc",
        M"(import lib;
@derive(Format)
enum Shape { Dot, Pair(i32, i64), }
@derive(Format)
struct Duo<A: Format, B: Format> { pub a: A, pub b: B, }
fn mk() lib::Point { return lib::Point { x: 9, y: 8 }; }
fn show(v: &dyn Format) String { return v.fmt(); }
const fn ph() u64 { let p = lib::Point { x: 1, y: 2 }; return hash(&p); }
static_assert(ph() != 0, "derived hash folds at compile time");
fn main() i32 {
  let p = lib::Point { x: 1, y: 2 };
  print("{}\n", p);
  let r = &p;
  print("ref {}\n", r);
  print("rv {}\n", mk());
  let s = Shape::Pair(3, 4);
  print("{} {}\n", s, Shape::Dot);
  let d = Duo::<i32, str> { a: 7, b: "hi" };
  print("{}\n", d);
  let m = format("in format: {}", p);
  print("{}\n", m.as_str());
  m.free();
  print("{:>24}\n", p);
  let ds = show(&p);
  print("dyn {}\n", ds.as_str());
  ds.free();
  return 0;
}
)",
    );
    assert(p.native_build("", "main.spc").ok());
    let rr = p.run_bin_env("");
    assert(rr.ok());
    assert(rr.out_shows("Point { x: 1, y: 2 }"), "a conforming value formats through its own fmt");
    assert(rr.out_shows("ref Point { x: 1, y: 2 }"), "references format as their pointee");
    assert(rr.out_shows("rv Point { x: 9, y: 8 }"), "an rvalue is materialized and freed");
    assert(rr.out_shows("Pair(3, 4) Dot"), "derived enums format directly");
    assert(rr.out_shows("Duo { a: 7, b: hi }"), "generic instances format directly");
    assert(rr.out_shows("in format: Point { x: 1, y: 2 }"), "format() takes conforming values too");
    assert(rr.out_shows("    Point { x: 1, y: 2 }"), "width padding applies to the rendered form");
    assert(rr.out_shows("dyn Point { x: 1, y: 2 }"), "dyn dispatch reaches the inherited default");
}

@test
fn reflect_metadata() {
    // Instance-symbol assertions pin the NON-inlined emission.
    let _env1 = cli::set_env("SC_INLINE", "0");
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(@reflect(entity, version = 3)
struct Player {
  @reflect(render, label = "Speed", max = 100)
  pub speed: i32,
  pub internal: i64,
  @reflect(render)
  pub hp: u8,
}
@reflect(entity)
enum Mode { Off, @reflect(hidden)
On, }
fn touch<V>(x: &V) usize { let _ = x; return sizeof(V); }
fn render_all<T>(v: &T) i64 {
  let mut acc: i64 = 0;
  inline for f in Reflect::fields(v) {
    if f.has_meta("render") {
      acc = acc + f.meta_int("max") + f.meta_str("label").len() as i64 + touch(&f.value) as i64;
    }
  }
  return acc;
}
const fn cfold() i64 {
  let p = Player { speed: 1, internal: 2, hp: 3 };
  return render_all(&p);
}
static_assert(cfold() == 110, "meta binder reads fold in CTFE");
const fn cmeta() bool {
  let ti = Reflect::type_info::<Player>();
  if !ti.has_meta("entity") { return false; }
  switch ti.fields.get(0).meta("label") {
    Some(m) => { return m.kind == MetaKind::Str && m.s == "Speed"; },
    None => { return false; },
  }
}
static_assert(cmeta(), "descriptor metadata folds in CTFE");
extern "C" {
    fn __sc_reflect_types(n: *mut usize) *const *const void;
}
fn main() i32 {
  let p = Player { speed: 1, internal: 2, hp: 3 };
  if render_all(&p) != 110 { return 1; }
  let ti = Reflect::type_info::<Player>();
  switch ti.fields.get(0).meta("max") {
    Some(m) => { if m.kind != MetaKind::Int || m.i != 100 { return 2; } },
    None => { return 3; },
  }
  if ti.fields.get(1).has_meta("render") { return 4; }
  let tm = Reflect::type_info::<Mode>();
  switch tm.variant("On") {
    Some(v) => { if !v.has_meta("hidden") { return 5; } },
    None => { return 6; },
  }
  let mut n: usize = 0;
  let arr = unsafe __sc_reflect_types(&mut n);
  if n != 2 { return 7; }
  let mut entities: usize = 0;
  for i in 0..n {
    let t = unsafe &*((unsafe arr[i]) as *const TypeInfo);
    if t.has_meta("entity") { entities = entities + 1; }
  }
  if entities != 2 { return 8; }
  print("ok\n");
  return 0;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(p.gen_has("main__inst.c", "touch__i32("), "the tagged copies call their callee");
    assert(!p.gen_has("main__inst.c", "touch__i64("), "the untagged copy's call is never emitted");
    assert(p.gen_has("main__inst.c", "sc_typeinfo_Player"), "the tagged type exports its descriptor");
    assert(p.native_build("", "main.spc").ok());
    let rr = p.run_bin_env("");
    assert(rr.ok());
    assert(rr.out_shows("ok"), "metadata reads, folding, and the registry all agree");
}

@test
fn std_reflection_defaults() {
    let p = cli::proj_new();
    p.mkfile("lib.spc", M"(@derive(Eq, Hash, Format)
pub struct Key { pub a: i32, pub b: u8, }
)");
    p.mkfile(
        "main.spc",
        M"(import lib;
@derive(Eq, Ord, Clone, Default)
struct Point { pub x: i32, pub y: i32, }
@derive(Eq, Ord)
enum Shape { Dot, Line(i32), Pair(i32, i64), }
@derive(Eq, Clone, Default)
struct Bag { pub v: Vector<i32>, pub n: i32, }
fn main() i32 {
  let a = Point { x: 1, y: 2 };
  let b = Point { x: 1, y: 2 };
  let c = Point { x: 1, y: 3 };
  if !a.eq(&b) || a.eq(&c) || !a.ne(&c) { return 1; }
  if a == c || !(a == b) || !(a < c) || c < a { return 2; }
  if a.cmp(&b) != 0 || a.cmp(&c) >= 0 || c.cmp(&a) <= 0 { return 3; }
  let d = Point::default();
  if d.x != 0 || d.y != 0 { return 4; }
  let e = a.clone();
  if !e.eq(&a) { return 5; }
  let s1 = Shape::Line(42);
  let s2 = Shape::Line(42);
  let s3 = Shape::Line(43);
  let s4 = Shape::Pair(1, 2);
  if !s1.eq(&s2) || s1.eq(&s3) || s1.eq(&s4) { return 6; }
  if !(s1 == s2) || s1 == s3 { return 7; }
  if s1.cmp(&s2) != 0 || s1.cmp(&s3) >= 0 || s4.cmp(&s1) <= 0 { return 8; }
  let mut bag = Bag::default();
  bag.v.push(9);
  bag.n = 5;
  let bag2 = bag.clone();
  if !bag2.eq(&bag) || bag2.v.len() != 1 { return 9; }
  let mut m = Map::<lib::Key, i64>::new();
  m.insert(lib::Key { a: 1, b: 2 }, 10);
  let hit = lib::Key { a: 1, b: 2 };
  let miss = lib::Key { a: 1, b: 9 };
  switch m.get(&hit) {
    Some(v) => { if *v != 10 { return 10; } },
    None => { return 11; },
  }
  if m.get(&miss).is_some() { return 12; }
  print("{}\n", hit);
  print("ok\n");
  return 0;
}
)",
    );
    assert(p.native_build("", "main.spc").ok());
    let rr = p.run_bin_env("");
    assert(rr.ok());
    assert(rr.out_shows("Key { a: 1, b: 2 }"), "a derived cross-module key formats through {}");
    assert(rr.out_shows("ok"), "Eq/Ord/Clone/Default derive through the std interface defaults");
}

fn paired_reflection_and_construction(b: &mut h::ExitBatch) {
    b.add(
        "paired reflection and construction",
        M"(struct P { pub x: i32, pub v: Vector<i32>, }
enum E { A, B(i32), C(i32, i64), }
enum Color { Red = 3, Green = 7, }
fn eqf<V: Eq>(a: &V, b: &V) bool { return a.eq(b); }
fn cmpf<V: Ord>(a: &V, b: &V) i32 { return a.cmp(b); }
fn setc<V: Clone>(dst: &mut V, src: &V) { *dst = src.clone(); }
fn setd<V: Default>(dst: &mut V) { *dst = V::default(); }
fn req<T>(a: &T, b: &T) bool {
  inline for f in Reflect::fields(a, b) { if !eqf(&f.value, &f.other) { return false; } }
  return true;
}
fn rcmp<T>(a: &T, b: &T) i32 {
  inline for f in Reflect::fields(a, b) { let c = cmpf(&f.value, &f.other); if c != 0 { return c; } }
  return 0;
}
fn rclone<T>(src: &T) T {
  let mut out = unsafe Reflect::zeroed::<T>();
  inline for f in Reflect::fields(&mut out, src) { setc(&mut f.value, &f.other); }
  return out;
}
fn rdefault<T>() T {
  let mut out = unsafe Reflect::zeroed::<T>();
  inline for f in Reflect::fields(&mut out) { setd(&mut f.value); }
  return out;
}
fn veq<T>(a: &T, b: &T) bool {
  let mut r = true;
  inline for v in Reflect::variants(a, b) {
    if v.is_active {
      if !v.other_active { r = false; }
      else { inline for pp in Reflect::payloads(v) { if !eqf(&pp.value, &pp.other) { r = false; } } }
    }
  }
  return r;
}
fn vtag<T>(e: &T) i32 {
  let mut t: i32 = 0;
  inline for v in Reflect::variants(e) { if v.is_active { t = v.tag; } }
  return t;
}
const fn creq() bool {
  let a = P2 { x: 4, y: 5 };
  let b = P2 { x: 4, y: 5 };
  return req(&a, &b);
}
struct P2 { pub x: i32, pub y: i64, }
static_assert(creq(), "paired fields fold at compile time");
fn main() i32 {
  let mut va = Vector::<i32>::new();
  va.push(1);
  let mut vb = Vector::<i32>::new();
  vb.push(1);
  let a = P { x: 9, v: va };
  let b = P { x: 9, v: vb };
  if !req(&a, &b) { return 1; }
  let c = rclone(&a);
  if !req(&c, &a) { return 2; }
  if c.v.len() != 1 { return 3; }
  let d = rdefault::<P>();
  if d.x != 0 || d.v.len() != 0 { return 4; }
  let p1 = P2 { x: 1, y: 2 };
  let p2 = P2 { x: 1, y: 3 };
  if rcmp(&p1, &p2) >= 0 { return 5; }
  if rcmp(&p2, &p1) <= 0 { return 6; }
  if rcmp(&p1, &p1) != 0 { return 7; }
  let ea = E::C(1, 2);
  let eb = E::C(1, 2);
  let ec = E::C(1, 3);
  let ed = E::B(1);
  if !veq(&ea, &eb) { return 8; }
  if veq(&ea, &ec) { return 9; }
  if veq(&ea, &ed) { return 10; }
  let ca = Color::Red;
  let cb = Color::Red;
  let cc = Color::Green;
  if !veq(&ca, &cb) { return 11; }
  if veq(&ca, &cc) { return 12; }
  if vtag(&cc) != 7 { return 13; }
  return 0;
}
)",
        0,
    );
}

@test
fn fields_projection_extended() {
    let p = cli::proj_new();
    p.mkfile(
        "lib.spc",
        M"(pub interface Pretty { fn pretty(self: &Self) i64; }
extend i32 as Pretty { pub fn pretty(self: &i32) i64 { return (*self) as i64 + 0; } }
pub fn render<V: Pretty>(v: &V) i64 { return v.pretty(); }
pub fn dump_all<T>(v: &T) i64 {
  let mut s: i64 = 0;
  inline for f in Reflect::fields(v) { s += render(&f.value); }
  return s;
}
)",
    );
    p.mkfile(
        "main.spc",
        M"(import lib;
import string as cstr;
struct A { pub x: i32, pub y: u8, }
struct B { pub s: i64, pub t: bool, }
fn zero_into<V>(dst: &mut V) { unsafe cstr::memset(dst as *mut V, 0, sizeof(V)); }
fn clear_all<T>(v: &mut T) {
  inline for f in Reflect::fields(v) { zero_into(&mut f.value); }
}
fn pairw<U, V>(u: &U, v: &V) usize { let _ = u; let _ = v; return sizeof(U) * 100 + sizeof(V); }
fn cross<T1, T2>(a: &T1, b: &T2) usize {
  let mut s: usize = 0;
  inline for f in Reflect::fields(a) { inline for g in Reflect::fields(b) { s += pairw(&f.value, &g.value); } }
  return s;
}
const fn cfields() usize {
  let a = A { x: 1, y: 2 };
  let mut n: usize = 0;
  inline for f in Reflect::fields(&a) { n += f.name.len(); }
  return n;
}
static_assert(cfields() == 2, "ctfe fields");
struct OnlyInt { pub v: i32, }
fn main() i32 {
  let mut a = A { x: 7, y: 3 };
  clear_all(&mut a);
  if a.x != 0 || a.y != 0 { return 1; }
  let a2 = A { x: 1, y: 2 };
  let b = B { s: 3, t: true };
  if cross(&a2, &b) != 1018 { return 2; }
  let oi = OnlyInt { v: 9 };
  if lib::dump_all(&oi) != 9 { return 3; }
  print("extended ok\n");
  return 0;
}
)",
    );
    assert(p.native_build("", "main.spc").ok());
    let rr = p.run_bin_env("");
    assert(rr.ok());
    assert(rr.out_shows("extended ok"), "mut projections, cross product, CTFE, and cross-module all hold");
}

@test
fn fields_projection_serializer() {
    let _env2 = cli::set_env("SC_INLINE", "0");
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(struct Inner { pub a: u16, }
struct Mixed { pub p: Inner, pub q: i64, pub r: bool, }
fn width<V>(v: &V) usize { let _ = v; return sizeof(V); }
fn dump<T>(v: &T) usize {
  let mut s: usize = 0;
  inline for f in Reflect::fields(v) {
    print("[{}]{}:{} ", f.index, f.name, width(&f.value));
    s += width(&f.value);
  }
  print("\n");
  return s;
}
fn main() i32 {
  let m = Mixed { p: Inner { a: 1 }, q: 2, r: true };
  if dump(&m) != sizeof(Inner) + 9 { return 1; }
  let i = Inner { a: 3 };
  if dump(&i) != 2 { return 2; }
  return 0;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(p.gen_has("main__inst.c", "width__i64"), "the projection fanned out to each field type");
    assert(p.gen_has("main__inst.c", "width__bool"), "including the last field");
    assert(p.native_build("", "main.spc").ok());
    let rr = p.run_bin_env("");
    assert(rr.ok());
    assert(rr.out_shows("[1]q:8"), "names, indices, and per-field types line up");
}

@test
fn type_info_reflection() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(struct Point { pub x: i32, pub y: u8, }
enum Color { Red, Green, Blue = 7, }
fn kindof<T>() TypeTag { return Reflect::type_info::<T>().kind; }
const TI: TypeInfo = Reflect::type_info::<Point>();
static_assert(TI.size == 8, "point size");
fn main() i32 {
  if TI.fields.len != 2 { return 1; }
  let f1 = TI.fields.get(1);
  if f1.offset != 4 || f1.size != 1 { return 2; }
  print("{}.{}\n", TI.name, f1.name);
  let ci = Reflect::type_info::<Color>();
  if ci.variants.len != 3 || ci.variants.get(2).tag != 7 { return 3; }
  print("{}={}\n", ci.variants.get(2).name, ci.variants.get(2).tag);
  if kindof::<Color>() != TypeTag::Enum { return 4; }
  if kindof::<[]u8>() != TypeTag::Slice { return 5; }
  if kindof::<*const i32>() != TypeTag::Pointer { return 6; }
  if kindof::<str>() != TypeTag::Str { return 7; }
  if kindof::<(i32, bool)>() != TypeTag::Tuple { return 8; }
  switch TI.field("x") {
    Some(f) => { if f.kind != TypeTag::Int { return 9; } },
    None => { return 10; },
  }
  switch Reflect::type_info::<Shape>().variant("Line") {
    Some(v) => { if v.payload != 2 { return 11; } },
    None => { return 12; },
  }
  switch ci.variant_by_tag(7) {
    Some(v) => { print("tag7={}\n", v.name); },
    None => { return 13; },
  }
  let ai = Reflect::type_info::<[u16; 4]>();
  if ai.len != 4 || ai.elem != TypeTag::Uint { return 14; }
  return 0;
}
enum Shape { Dot, Line(i32, i32), }
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(p.gen_has("main__inst.c", "TypeInfo TI"), "the const descriptor materialized as static data");
    assert(p.gen_has("main.c", "__sc_ti"), "a runtime call site emitted its block-scope descriptor");
    assert(p.native_build("", "main.spc").ok());
    let rr = p.run_bin_env("");
    assert(rr.ok());
    assert(rr.out_shows("Point.y"), "struct and field names are readable at runtime");
    assert(rr.out_shows("Blue=7"), "variant names carry their declared tag");
    assert(rr.out_shows("tag7=Blue"), "variant_by_tag reverses a declared value");
}

// The reflection registry TU: `@reflect` roots that no body names still get their descriptor
// aggregates defined, land in `__sc_registry.c` sorted by symbol, register through one entry
// point, and a removed root leaves the table (runtime lookup counts the survivors).
@test
fn reflect_registry_add_remove() {
    let p = cli::proj_new();
    let two = "@reflect(entity)\nstruct Zeta { pub a: i32 }\n@reflect(entity)\nstruct Alpha { pub b: i32 }\nextern \"C\" {\n    fn __sc_reflect_types(n: *mut usize) *const *const void;\n}\nfn main() i32 {\n    let mut n: usize = 0;\n    let _ = unsafe __sc_reflect_types(&mut n);\n    let z = Zeta { a: 1 };\n    let al = Alpha { b: 2 };\n    return n as i32 + z.a + al.b - 5;\n}\n";
    p.mkfile("main.spc", two);
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(
        p.gen_has("__sc_registry.c", "{ &sc_typeinfo_Alpha, &sc_typeinfo_Zeta }"),
        "the registry table lists the roots sorted by symbol",
    );
    assert(p.gen_has("main__inst.c", "sc_typeinfo_Zeta"), "a root is defined in its owner's instance shard");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    assert_eq(p.run_bin(), 0);
    p.mkfile(
        "main.spc",
        "struct Zeta { pub a: i32 }\n@reflect(entity)\nstruct Alpha { pub b: i32 }\nextern \"C\" {\n    fn __sc_reflect_types(n: *mut usize) *const *const void;\n}\nfn main() i32 {\n    let mut n: usize = 0;\n    let _ = unsafe __sc_reflect_types(&mut n);\n    let z = Zeta { a: 1 };\n    let al = Alpha { b: 2 };\n    return n as i32 + z.a + al.b - 4;\n}\n",
    );
    let r2 = p.compile("main.spc");
    assert(r2.ok());
    assert(p.gen_has("__sc_registry.c", "{ &sc_typeinfo_Alpha }"), "a removed root leaves the table");
    let cc2 = p.native_build("", "main.spc");
    assert(cc2.ok());
    assert_eq(p.run_bin(), 0);
}

// Auto-derived Free: structs and enums whose members own memory get a SYNTHESIZED per-TU free
// (`<T>__free__d`): fields, nested aggregates, enum payloads and container elements all free
// without an impl being written; partial moves out of derived values are rejected exactly like
// explicit Free types (replace() is the take idiom).
@test
fn auto_derive_free() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "struct Plain {\n    pub s: String,\n    pub n: i32,\n}\n\nstruct Nested {\n    pub p: Plain,\n    pub tag: String,\n}\n\nenum Ev {\n    None,\n    Named(String),\n}\n\nfn main() i32 {\n    let a = Plain { s: String::from_str(\"plain owning field, long past the sso budget\"), n: 1 };\n    let b = Nested {\n        p: Plain { s: String::from_str(\"nested owning field, long past the sso\"), n: 2 },\n        tag: String::from_str(\"nested tag string, also long past the sso\"),\n    };\n    let e = Ev::Named(String::from_str(\"enum payload string, long past the sso\"));\n    let mut v = Vector::<Plain>::new();\n    v.push(Plain { s: String::from_str(\"vector element string, long past sso\"), n: 3 });\n    let k = a.n + b.p.n + v.len() as i32;\n    let ok = switch &e {\n        Named(sx) => sx.len() > 0,\n        _ => false,\n    };\n    return k + (ok as i32) - 5;\n}\n",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(p.gen_has("main__inst.c", "void Plain__free__d(Plain *const self)"), "struct free synthesized");
    assert(p.gen_has("main__inst.c", "Plain__free__d(&self->p);"), "nested derive composes");
    assert(p.gen_has("main__inst.c", "String__free(&self->payload.Named._0);"), "enum payload freed per variant");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    let lk = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(lk.ok());
    assert(!lk.out_has("super-c leaks"), "derived aggregates are leak-free");

    // Partial moves out of a derived value are rejected (same rule as explicit Free impls).
    p.mkfile(
        "take.spc",
        "struct Plain {\n    pub s: String,\n}\n\nfn main() i32 {\n    let a = Plain { s: String::from_str(\"x\") };\n    let t = a.s;\n    return (t.len() - t.len()) as i32;\n}\n",
    );
    let r2 = p.compile("take.spc");
    assert(r2.exit != 0, "partial move out of a derived value is rejected");
    assert(r2.out_has("cannot move a field out of a value implementing Free"));
}

@test
fn auto_derive_free_in_generic_drop() {
    let p = cli::proj_new();
    p.mkfile(
        "owned.spc",
        M"(extern "C" { fn putchar(c: i32) i32; }
pub struct Trace { pub text: String, pub tag: i32 }
extend Trace as Free {
    pub fn free(self: &mut Trace) {
        unsafe putchar(self.tag);
        self.text.free();
    }
}
pub fn trace(tag: i32) Trace {
    return Trace { text: String::from_str("heap allocation beyond the small string capacity"), tag: tag };
}
pub struct Record { pub trace: Trace }
pub enum Event { Empty, Live(Trace) }
pub struct Wrapper<T> { pub value: T }
)",
    );
    p.mkfile(
        "main.spc",
        M"(import owned;
fn main() i32 {
    {
        let _value = Option::<owned::Record>::Some(owned::Record { trace: owned::trace(83) });
    }
    {
        let _value = Option::<owned::Event>::Some(owned::Event::Live(owned::trace(69)));
    }
    {
        let _value = Option::<owned::Wrapper<owned::Trace>>::Some(
            owned::Wrapper::<owned::Trace> { value: owned::trace(71) });
    }
    return 0;
}
)",
    );
    let compiled = p.native_build("", "main.spc");
    assert(compiled.ok());
    let run = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(run.ok());
    assert(run.out_shows("SEG"));
}

// Cross-module language features: a public const, a public type alias used as a type, qualified struct
// construction, and a local extension method on an imported type.
@test
fn module_features() {
    let p = cli::proj_new();
    p.mkfile(
        "lib/lib.spc",
        M"(pub struct Vec2 { pub x: i32, pub y: i32 }
pub type V = Vec2;
pub const BASE: i32 = 100;
pub fn mk(a: i32, b: i32) Vec2 { return Vec2 { x: a, y: b }; }
)",
    );
    p.mkfile(
        "feat.spc",
        M"(import lib::lib;
extern "C" { fn exit(code: i32) void; }
extend lib::lib::Vec2 { fn sum(self: &lib::lib::Vec2) i32 { return self.x + self.y; } }
fn main() i32 {
  let v: lib::lib::V = lib::lib::Vec2 { x: 5, y: 7 };
  let w = lib::lib::mk(1, 2);
  unsafe exit(v.sum() + w.sum() + lib::lib::BASE); return 0; }
)",
    );
    let r = p.native_build("", "feat.spc");
    assert(r.ok(), "the program compiles");
    assert_eq(p.run_bin(), 115);
}

// A public `static mut` global: extern-declared in its header, defined once, readable/assignable across
// modules (both through the owning module's functions and directly by path).
@test
fn cross_module_static_mut() {
    let p = cli::proj_new();
    p.mkfile("state.spc", M"(pub static mut hits: i64 = 0;
pub fn record() { unsafe hits += 1; }
)");
    p.mkfile(
        "main.spc",
        M"(import state;
fn main() i32 {
  state::record();
  state::record();
  unsafe state::hits += 3;
  return (unsafe state::hits - 5) as i32;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok());
    assert_eq(p.run_bin(), 0);
}

// A constant addressing another module's constant: the owner defines it and its header declares it
// to the addressing module's constant data.
@test
fn cross_module_constant_reference() {
    let p = cli::proj_new();
    p.mkfile("tbl.spc", M"(pub const T: [i32; 3] = [4, 5, 6];
pub const U: i32 = 9;
)");
    p.mkfile(
        "main.spc",
        M"(import tbl;
const PT: &i32 = &tbl::T[2];
const PU: &&i32 = &&tbl::U;
fn main() i32 {
  return *PT + **PU - 15;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok());
    assert_eq(p.run_bin(), 0);
}

@test
fn cross_module_generic_by_value() {
    let p = cli::proj_new();
    p.mkfile(
        "opt/opt.spc",
        M"(pub enum Opt<T> { Some(T), None }
extend<T: Copy> Opt<T> {
  pub fn unwrap_or(self: &Opt<T>, d: T) T { return switch self { Some(v) => *v, None => d, }; }
  pub fn map<U>(self: &Opt<T>, f: fn(T) U) Opt<U> {
    return switch self { Some(v) => Opt::<U>::Some(f(*v)), None => Opt::<U>::None, }; }
}
)",
    );
    p.mkfile(
        "genbv.spc",
        M"(import opt::opt;
extern "C" { fn exit(code: i32) void; }
struct Bar { pub x: i32 }
fn bx(b: Bar) i32 { return b.x; }
fn main() i32 {
  let o = opt::opt::Opt::<Bar>::Some(Bar { x: 30 });
  let a = o.unwrap_or(Bar { x: 0 }).x;
  let m = o.map(bx).unwrap_or(0);
  unsafe exit(a + m); return 0; }
)",
    );
    let r = p.compile("genbv.spc");
    assert(r.ok(), "the program compiles");
    assert(
        p.gen_has("__sc_t/opt__Opt__genbv__Bar.h", "struct opt__Opt__genbv__Bar {"),
        "instance full-monomorphized in its own definition header",
    );
    let cc = p.native_build("", "genbv.spc");
    assert(cc.ok(), "the program builds");
    assert_eq(p.run_bin(), 60);
}

// A cross-module generic instance whose bounded extend calls a BOUND METHOD on the element; the bound call
// dispatches through the subst (T -> Bar) to the concrete Bar__clone.
@test
fn cross_module_generic_bound_dispatch() {
    let p = cli::proj_new();
    p.mkfile(
        "bx/bx.spc",
        M"(pub interface Clone { fn clone(self: &Self) Self; }
pub struct Bx<T> { pub v: T }
extend<T: Clone> Bx<T> {
  pub fn dup(self: &Bx<T>) Bx<T> { return Bx::<T> { v: self.v.clone() }; }
}
)",
    );
    p.mkfile(
        "genbd.spc",
        M"(import bx::bx;
extern "C" { fn exit(code: i32) void; }
struct Bar { pub x: i32 }
extend Bar as bx::bx::Clone { fn clone(self: &Self) Bar { return Bar { x: self.x }; } }
fn main() i32 {
  let b = bx::bx::Bx::<Bar> { v: Bar { x: 21 } };
  let d = b.dup();
  unsafe exit(d.v.x + b.v.x); return 0; }
)",
    );
    let r = p.native_build("", "genbd.spc");
    assert(r.ok(), "the program compiles");
    assert_eq(p.run_bin(), 42);
}

// @emit_macro on a generic type emits reusable C DECLARE/DEFINE templates into its header; Super-C's own
// instances stay full-monomorphized; a plain-C consumer can instantiate the template; rejected on non-generics.
@test
fn emit_macro_export() {
    let p = cli::proj_new();
    p.mkfile(
        "emac.spc",
        M"(extern "C" { fn exit(code: i32) void; }
@emit_macro
pub struct Pair<T> { pub a: T, pub b: T }
extend<T: Copy> Pair<T> { pub fn pick(self: &Pair<T>, second: bool) T { if second { return self.b; } return self.a; } }
fn main() i32 { let p = Pair::<i32> { a: 3, b: 4 }; unsafe exit(p.pick(true) + p.a); return 0; }
)",
    );
    let r = p.compile("emac.spc");
    assert(r.ok(), "the program compiles");
    assert(p.gen_has("__sc_fwd.h", "PAIR_DECLARE("), "@emit_macro emits DECLARE template");
    assert(p.gen_has("__sc_fwd.h", "PAIR_DEFINE("), "@emit_macro emits DEFINE template");
    let cc = p.native_build("", "emac.spc");
    assert(cc.ok(), "the program builds");
    assert_eq(p.run_bin(), 7);

    if cli::has_cc() {
        // A plain-C consumer instantiates the template over its own C type (no Super-C compiler involved).
        p.mkfile(
            "cuser.c",
            M"(#include "emac.h"
typedef struct { int n; } CT;
PAIR_DECLARE(CT, CT, Pair__CT)
PAIR_DEFINE(CT, CT, Pair__CT)
_Noreturn void __sc_panic(const char *__m) { (void)__m; abort(); }
int main(void) { Pair__CT p = { .a = { 5 }, .b = { 9 } };
  return Pair__CT__pick(&p, 1).n == 9 ? 0 : 1; }
)",
        );
        let mut cc2 = Cmd {};
        unsafe stdio::snprintf(
            &mut cc2.b[0],
            2048,
            // The consumer defines the runtime trap the header's checks call, which a Super-C program takes from
            // std/rt/base.spc.
            "%s -std=c11 -Wall -Wextra -Werror -funsigned-char -ffp-contract=off -I\"%s/build/debug/raw\" \"%s/cuser.c\" -o \"%s/cbin%s\"".ptr() as *const char,
            cli::cc_name(),
            p.rootp(),
            p.rootp(),
            p.rootp(),
            cli::binext(),
        );
        assert_eq(cli::run_quiet(&cc2.b[0]), 0);
        let mut cr = Cmd {};
        unsafe stdio::snprintf(&mut cr.b[0], 2048, "\"%s/cbin%s\"".ptr() as *const char, p.rootp(), cli::binext());
        assert_eq(cli::run_quiet(&cr.b[0]), 0);
    }

    // The attribute is rejected on a non-generic type.
    p.mkfile("bad.spc", "@emit_macro\npub struct Plain { pub a: i32 }\nfn main() i32 { return 0; }\n");
    let bad = p.compile("bad.spc");
    assert(bad.exit != 0, "@emit_macro on a non-generic is rejected");
    assert(bad.out_has("generic struct or enum"), "the rejection names the constraint");
}

// Cross-module re-homed generic instances must discover by-value nested generic fields before emission:
// Outer<Bar> contains Inner<Bar> by value; both must be re-homed and emitted in dependency order.
@test
fn cross_module_nested_rehomed_instance() {
    let p = cli::proj_new();
    p.mkfile(
        "lib/lib.spc",
        M"(pub struct Inner<T> { pub value: T }
pub struct Outer<T> { pub inner: Inner<T> }
extend<T: Copy> Outer<T> { pub fn get(self: &Self) T { return self.inner.value; } }
)",
    );
    p.mkfile(
        "main.spc",
        M"(import lib::lib;
extern "C" { fn exit(code: i32) void; }
struct Bar { pub x: i32 }
fn main() i32 {
  let o = lib::lib::Outer::<Bar> { inner: lib::lib::Inner::<Bar> { value: Bar { x: 42 } } };
  unsafe exit(o.get().x); return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "the program compiles");
    assert_eq(p.run_bin(), 42);
}

// A pub interface in one module, implemented over a local type and consumed by a bounded generic in another:
// the bound resolves across the import, the extend satisfies it, and the bounded call dispatches.
@test
fn cross_module_interface() {
    let p = cli::proj_new();
    p.mkfile("shapes.spc", "pub interface Area { fn area(self: *mut Self) i32; }\n");
    p.mkfile(
        "main.spc",
        M"(import shapes;
extern "C" { fn exit(code: i32) void; }
struct Sq { pub s: i32 }
extend Sq as shapes::Area { fn area(self: *mut Self) i32 { return unsafe ((*self).s * (*self).s); } }
fn total<T: shapes::Area>(x: &mut T) i32 { return x.area(); }
fn main() i32 { let mut q = Sq { s: 6 }; unsafe exit(total(&mut q)); return 0; }
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "the program compiles");
    assert_eq(p.run_bin(), 36);
}

// Cross-module trait objects: a pub interface (with a default) erased over a foreign type AND a local type
// in another module; both modules erase; the foreign default's synthesized tag exports for the user TU.
@test
fn cross_module_dyn() {
    let p = cli::proj_new();
    p.mkfile(
        "shapes.spc",
        M"(pub interface Shape {
    fn area(self: &Self) i32;
    fn tag(self: &Self) i32 { return 7; }
}
pub struct Circle { pub r: i32 }
extend Circle as Shape {
    pub fn area(self: &Circle) i32 { return 3 * self.r * self.r; }
}
pub fn local_view(s: &dyn Shape) i32 { return s.area(); }
)",
    );
    p.mkfile(
        "main.spc",
        M"(import shapes;
extern "C" { fn exit(code: i32) void; }
struct Sq { pub s: i32 }
extend Sq as shapes::Shape {
    pub fn area(self: &Sq) i32 { return self.s * self.s; }
    pub fn tag(self: &Sq) i32 { return 4; }
}
fn total(a: &dyn shapes::Shape, b: &dyn shapes::Shape) i32 { return a.area() + b.area(); }
fn main() i32 {
    let c = shapes::Circle { r: 1 };
    let q = Sq { s: 2 };
    let d: &dyn shapes::Shape = &c;
    let t = total(&c, &q);
    let u = shapes::local_view(&q);
    let w = d.tag() + q.tag();
    unsafe exit(t + u + w + d.area()); return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "the program compiles");
    assert_eq(p.run_bin(), 25);
}

// An array length an instance folds out of range is an error at the instance: the length as written, the
// bindings it folded with, and the site that demanded the instance. A concrete type that holds such a
// length is reported where it is used. No C is emitted for it and no internal refusal follows. `f` takes
// a run-time argument: a constant call would evaluate `N - 5` and report its usize overflow first.
@test
fn instance_array_length_out_of_range() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(struct S<const N: usize> { pub d: [u8; N - 5], pub x: i32 }
struct W<const N: usize> { pub d: [u8; N * 2] }
fn f<const N: usize>(k: i32) [i32; N - 5] { let r: [i32; N - 5] = [k; N - 5]; return r; }
fn inner<const N: usize>() usize { return sizeof([u8; N - 5]); }
fn outer<const M: usize>() usize { return inner::<{M + 1}>(); }
fn big<const K: usize>() usize { return sizeof(W<K>); }
fn main(args: Vector<str>) i32 {
    let a = f::<3>(args.len() as i32);
    let n = sizeof(S<3>) + sizeof(W<3000000000>) + outer::<1>() + big::<5000000000>();
    return n as i32;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.exit != 0, "the build fails");
    // The concrete use, then each instance's length and demand site.
    assert(r.out_shows("error: array length -2 is negative"), "the concrete use");
    assert(r.out_shows("main.spc:8:5\n"), "at the binding in main");
    assert(r.out_shows("error: array length N - 5 is negative (-2) for N = 3"), "the field and the binding");
    assert(r.out_shows("main.spc:1:35\n"), "at the field");
    assert(r.out_shows("= note: in the instantiation of 'S' demanded here"), "the aggregate's note");
    assert(r.out_shows("main.spc:9:13\n"), "at its sizeof");
    assert(
        r.out_shows(
            "error: array length 2 * N is 6000000000 for N = 3000000000, past the maximum array length 4294967295",
        ),
        "an overflowing length",
    );
    assert(r.out_shows("main.spc:3:45\n"), "at the generic binding");
    assert(r.out_shows("= note: in the instantiation of 'f' demanded here"), "the function's note");
    assert(r.out_shows("main.spc:8:13\n"), "at its call");
    assert(r.out_shows("error: array length N - 5 is negative (-3) for N = 2"), "a nested instance");
    assert(r.out_shows("main.spc:4:43\n"), "at its sizeof");
    assert(r.out_shows("= note: in the instantiation of 'inner' demanded here"), "the nested note");
    assert(r.out_shows("main.spc:5:43\n"), "at the call in the generic caller");
    // A generic caller's argument past 2^32 folds too.
    assert(
        r.out_shows(
            "error: array length 2 * N is 10000000000 for N = 5000000000, past the maximum array length 4294967295",
        ),
        "a length past 2^32 through a generic caller",
    );
    assert(!r.out_has("internal"), "no internal refusal");
}

// Import forms + mangling: an alias import, a glob import, two modules with a same-named public function
// (module mangling keeps them distinct), and a module named like a C stdlib header (string).
@test
fn module_imports() {
    let p = cli::proj_new();
    p.mkfile("string.spc", "pub fn tag() i32 { return 10; }\n");
    p.mkfile("math.spc", "pub fn tag() i32 { return 20; }\n");
    p.mkfile("deep.spc", "pub fn dtag() i32 { return 100; }\npub struct D { pub v: i32 }\n");
    p.mkfile("facade.spc", "import deep;\n");
    p.mkfile(
        "main.spc",
        M"(import string as s;
import math as *;
import facade as *;
extern "C" { fn exit(code: i32) void; }
fn main() i32 {
  let d = D { v: deep::dtag() / 10 };
  unsafe exit(s::tag() + tag() + dtag() + d.v); return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "the program compiles");
    assert_eq(p.run_bin(), 140);
}

// `--jobs=N` bounds the task pool the frontend runs on: the load's job count is the pool's worker
// count, set before its first task.
@platform(!wasm)
@test
fn load_jobs_bound_the_worker_pool() {
    loader::set_load_jobs(3);
    let wg = psync::WaitGroup::new();
    wg.add(1);
    let w = wg.clone();
    launch || {
        w.done();
    };
    wg.wait();
    assert_eq(prt::worker_count(), 3usize);
    loader::set_load_jobs(1);
    prt::shutdown();
}

@platform(!windows)
extern "C" "sys/stat.h" {
    fn chmod(path: *const char, mode: stdlib::mode_t) i32;
}

// An import resolves to a module in a directory that exists but does not list (search permission
// without read permission): the import lookup opens the file instead of taking the directory for
// missing. A root user lists every directory, so the test cannot fail there.
@platform(!windows)
@test
fn import_resolves_under_an_unlistable_directory() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("lib/lib.spc", "pub fn seven() i32 {\n    return 7;\n}\n");
    p.mkfile("main.spc", "import lib;\n\nfn main() i32 {\n    return lib::seven() - 7;\n}\n");
    let mut d = format("{}/lib", p.dir());
    assert(unsafe chmod(d.cstr(), 0o111) == 0, "the directory loses its read permission");
    let r = p.compile("main.spc");
    // The scratch cleanup lists the directory.
    let _ = unsafe chmod(d.cstr(), 0o755);
    assert(r.ok(), "the import resolves");
}

// Only the root module's `main` is the program entry. A `main` in another module, of any signature,
// and a method named `main` are ordinary functions with their module's symbols: the modules link,
// and the root calls each.
@test
fn non_root_main_is_ordinary() {
    let p = cli::proj_new();
    p.mkfile(
        "other.spc",
        "pub fn main() i32 {\n    return 41;\n}\n\npub fn twice(k: i32) i32 {\n    return main() - 41 + 2 * k;\n}\n\npub struct A {\n    pub v: i32,\n}\n\nextend A {\n    pub fn main(self: &A, k: i32) i32 {\n        return self.v + k;\n    }\n}\n",
    );
    p.mkfile("third.spc", "pub fn main(k: i32) i32 {\n    return k;\n}\n");
    p.mkfile(
        "main.spc",
        "import other;\nimport third;\n\nfn main() i32 {\n    let a = other::A { v: 3 };\n    return other::main() + other::twice(3) + a.main(-3) + third::main(-47);\n}\n",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "the program compiles");
    assert_eq(p.run_bin(), 0);
}

// A module's prefix never spells a prelude C symbol: module `str`, whose `len` would be the prelude's
// `str__len`, and module `Vector::i32`, whose `push` would be `Vector__i32__push` once another `i32`
// module keeps its full path, take one more `_` after the prefix's first segment.
@test
fn module_prefixes_stay_apart_from_prelude_symbols() {
    let p = cli::proj_new();
    p.mkfile("str.spc", "@noinline\npub fn len(x: i32) i32 {\n    return x;\n}\n");
    p.mkfile("Vector/i32.spc", "@noinline\npub fn push(x: i32) i32 {\n    return x + 1;\n}\n");
    p.mkfile("other/i32.spc", "@noinline\npub fn push(x: i32) i32 {\n    return x + 2;\n}\n");
    p.mkfile(
        "main.spc",
        "import str as su;\nimport Vector::i32 as vi;\nimport other::i32 as oi;\nfn main(args: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(args[0].len() as i32);\n    return su::len(v[0]) + vi::push(0) + oi::push(0) - args[0].len() as i32 - 3;\n}\n",
    );
    assert(p.compile("main.spc").ok(), "the program compiles");
    assert(p.gen_has("Vector/i32.c", "Vector___i32__push("), "the full prefix takes the escape");
    assert(p.native_build("", "main.spc").ok(), "the native build links");
    assert_eq(p.run_bin(), 0);
    if cli::has_cc() {
        assert(p.cc_build("").ok(), "the emitted C compiles and links");
        assert_eq(p.run_bin(), 0);
    }
}

// A constant evaluated during the type check calls another module's operators: their by-reference
// parameter types are provisional ids of THAT module's pool, which the lowering must read there.
@test
fn constant_calls_another_modules_by_reference_operators() {
    let p = cli::proj_new();
    p.mkfile(
        "y.spc",
        "pub struct W { pub v: i64 }\nextend W {\n    pub fn add(self: &W, other: &W) W { return W { v: self.v + other.v }; }\n    pub fn mul(self: &W, other: &i64) W { return W { v: self.v * *other }; }\n}\n",
    );
    p.mkfile(
        "main.spc",
        "import y;\nconst X: i32 = -3;\nconst K: y::W = y::W { v: 1 } + y::W { v: 2 };\nconst M: y::W = y::W { v: 5 } * 3;\nconst N: y::W = y::W { v: 2 } * X;\nfn main() i32 {\n    let x: i32 = 4;\n    return (K.v + M.v + N.v + (y::W { v: 1 } * x).v) as i32;\n}\n",
    );
    assert(p.native_build("", "main.spc").ok(), "the program compiles");
    assert_eq(p.run_bin(), 16);
}

// A glob-imported name shadows a prelude name, as a declaration does: `dot` (a std::simd function) and
// `String` (a prelude type) come from the imported module.
@test
fn glob_import_shadows_prelude() {
    let p = cli::proj_new();
    p.mkfile("geom.spc", "pub struct String { pub n: i32 }\npub fn dot(a: i32, b: i32) i32 { return a * b; }\n");
    p.mkfile(
        "main.spc",
        M"(import geom as *;
extern "C" { fn exit(code: i32) void; }
fn main() i32 {
  let s = String { n: 2 };
  unsafe exit(dot(3, 4) + s.n);
  return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "the program compiles");
    assert_eq(p.run_bin(), 14);
}

// A type in scope wins over a module qualifier the import did not name: `import m::qq as *;` brings the
// alias `qq`, so `qq::one()` calls the aliased type's function, not an item of module `qq`; an explicit
// `as` alias still names the module.
@test
fn glob_imported_type_wins_over_module_qualifier() {
    let p = cli::proj_new();
    p.mkfile(
        "m/qq.spc",
        "pub struct Q { pub w: i32 }\npub type qq = Q;\nextend Q { pub fn one() Q { return Q { w: 1 }; } }\npub fn two() i32 { return 2; }\n",
    );
    p.mkfile(
        "main.spc",
        M"(import m::qq as *;
import m::qq as mq;
extern "C" { fn exit(code: i32) void; }
fn main() i32 {
  let q = qq::one();
  unsafe exit(q.w + mq::two() * 10);
  return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "the program compiles");
    assert_eq(p.run_bin(), 21);
}

// Glob imports search each imported module's transitive imports before the next glob import: `pick`
// comes from `c`, which `a` imports, not from `b`; `c` sits in both closures, and `only_b` is found
// past it.
@test
fn glob_import_searches_each_closure_in_order() {
    let p = cli::proj_new();
    p.mkfile("c.spc", "pub fn pick() i32 { return 3; }\n");
    p.mkfile("a.spc", "import c;\npub fn from_a() i32 { return c::pick(); }\n");
    p.mkfile("b.spc", "import c;\npub fn pick() i32 { return 2; }\npub fn only_b() i32 { return c::pick() * 10; }\n");
    p.mkfile(
        "main.spc",
        M"(import a as *;
import b as *;
extern "C" { fn exit(code: i32) void; }
fn main() i32 {
  unsafe exit(pick() + only_b());
  return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "the program compiles");
    assert_eq(p.run_bin(), 33);
}

// Cross-module interface DEFAULT methods: the interface (with bodied defaults) lives in its own module,
// conformances elsewhere (type's home, a local extension of an imported type, and a builtin target `i32`).
@test
fn cross_module_defaults() {
    let p = cli::proj_new();
    p.mkfile(
        "shapes.spc",
        M"(pub interface Shape {
  fn area(self: &Self) i32;
  fn double_area(self: &Self) i32 { return self.area() * 2; }
  fn describe(self: &Self) i32 { return self.double_area() + 1; }
}
)",
    );
    p.mkfile(
        "circle.spc",
        M"(import shapes;
pub struct Circle { pub r: i32 }
extend Circle as shapes::Shape {
  pub fn area(self: &Circle) i32 { return self.r * self.r * 3; }
}
)",
    );
    p.mkfile("point.spc", "pub struct Point { pub x: i32 }\n");
    p.mkfile(
        "main.spc",
        M"(import circle;
import shapes;
import point;
extend point::Point as shapes::Shape {
  pub fn area(self: &point::Point) i32 { return self.x; }
}
extend i32 as shapes::Shape {
  pub fn area(self: &i32) i32 { return *self; }
}
fn dyn_describe(sh: &dyn shapes::Shape) i32 { return sh.describe(); }
extern "C" { fn exit(code: i32) void; }
fn main() i32 {
  let c = circle::Circle { r: 2 };
  let p = point::Point { x: 5 };
  let n: i32 = 4;
  unsafe exit(c.describe() + dyn_describe(&c) + p.describe() + n.describe()); return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "the program compiles");
    assert_eq(p.run_bin(), 70);
}

// Mutually-recursive modules: import cycles are legal; mutual fn calls and mutual POINTER-linked types work;
// a mutual BY-VALUE embedding is the one impossible shape (infinite size) and gets its own diagnostic.
@test
fn module_cycles() {
    let p = cli::proj_new();
    p.mkfile(
        "a.spc",
        M"(import b;
pub struct AN { pub v: i32, pub link: *mut b::BN }
pub fn even(n: i32) i32 { if n == 0 { return 1; } return b::odd(n - 1); }
)",
    );
    p.mkfile(
        "b.spc",
        M"(import a;
pub struct BN { pub v: i32, pub link: *mut a::AN }
pub fn odd(n: i32) i32 { if n == 0 { return 0; } return a::even(n - 1); }
)",
    );
    p.mkfile(
        "main.spc",
        M"(import a;
import b;
extern "C" { fn exit(code: i32) void; }
fn main() i32 {
  let mut an = a::AN { v: 30, link: null };
  let mut bn = b::BN { v: 2, link: (&mut an) as *mut a::AN };
  let linked = unsafe (*bn.link).v + bn.v;
  unsafe exit(linked + a::even(10) * 10); return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "the program compiles");
    assert_eq(p.run_bin(), 42);

    // A mutual by-value embedding is infinite size.
    let bad = cli::proj_new();
    bad.mkfile("main.spc", "import a;\nfn main() i32 { return 0; }\n");
    bad.mkfile("a.spc", "import b;\npub struct A { pub x: b::B }\n");
    bad.mkfile("b.spc", "import a;\npub struct B { pub y: a::A }\n");
    bad.expect_fail("main.spc", "infinite size");
}

// Module-layer negative paths: missing modules and using a non-public type/const/field across modules.
@test
fn module_errors() {
    // A missing module stops the compile before any located error: alone.
    let miss = cli::proj_new();
    miss.mkfile("main.spc", "import nope::nope;\nfn main() i32 { return 0; }\n");
    miss.expect_fail("main.spc", "main.spc:1: error: cannot open module 'nope::nope'");
    // The error names the importing file and the line of its import, also below the root.
    miss.mkfile("main.spc", "import util;\nfn main() i32 { return util::u(); }\n");
    miss.mkfile("util.spc", "// util\n\nimport gone;\npub fn u() i32 { return 0; }\n");
    miss.expect_fail("main.spc", "util.spc:3: error: cannot open module 'gone'");

    // Each case imports its own library directory.
    let p = cli::proj_new();
    p.mkfile("l1/lib.spc", "enum Secret { A, B }\npub fn ok() i32 { return 1; }\n");
    p.mkfile("l2/lib.spc", "const K: i32 = 9;\n");
    p.mkfile("l3/lib.spc", "pub struct P { x: i32 }\npub fn mk() P { return P { x: 5 }; }\n");
    let mut b = cli::Batch::new("", "");
    b.add(
        "a private type",
        "import l1::lib;\nfn use_it(p: l1::lib::Secret) i32 { return 0; }\nfn main() i32 { return 0; }\n",
        "no visible type",
    );
    b.add("a private constant", "import l2::lib;\nfn main() i32 { return l2::lib::K; }\n", "no visible");
    b.add("a private field", "import l3::lib;\nfn main() i32 { let p = l3::lib::mk(); return p.x; }\n", "is private");
    p.expect_batch(b);
}

// The module every module-qualified path test imports: public and private constants, a type with a
// public and a private associated constant, an enum, an enum constant and an alias of a builtin.
const QUAL_MOD: str = M"(pub const B: u64 = 3;
const P: u64 = 4;
pub const S8: u8 = 2;
pub struct Foo { pub a: i32 }
extend Foo {
    pub const K: u64 = 5;
    const Q: u64 = 6;
}
pub enum D { X, Y = 7 }
pub const DK: D = D::Y;
pub type U = u64;
)";

// The declarations ahead of `main` in every module-qualified path test.
const QUAL_PRE: str = M"(import m;
struct W<const N: u64> { pub x: i32 }
extend<const N: u64> W<N> { pub fn n(self: &Self) u64 { return N; } }
struct F<const E: m::D> { pub x: i32 }
extend<const E: m::D> F<E> { pub fn n(self: &Self) i32 { return E as i32; } }
fn g<const N: u64>() u64 { return N; }
fn g8<const N: u8>() u8 { return N; }
)";

// Add to `b` (whose programs start with QUAL_PRE) the case of `main` running `body` (line 9) with
// exactly one error, `want`, at main.spc:`at`.
fn qual_fails(b: &mut cli::Batch, body: str, want: str, at: str) {
    let src = format("fn main() i32 {{\n    {}\n    return 0;\n}}\n", body);
    b.add_at(body, &src, format("error: {}\n--> ", want).as_str(), at);
}

// A constant a module qualifies is a const argument exactly as its unqualified spelling: a public
// constant (`W<m::B>`, `W<{m::B}>`), an associated constant (`W<m::Foo::K>`), a builtin limit through
// an alias (`W<m::U::MAX>`), a variant and an enum constant for an enum parameter, in a type and in a
// turbofish, typed by the parameter, folded by the constant evaluator, and one instance with its
// literal spelling. A private constant, a missing or private associated constant and a type past its
// segment are errors at the segment; a module-qualified path in a type position names a type.
@test
fn module_qualified_const_arguments() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile("m.spc", QUAL_MOD);
    p.mkfile(
        "main.spc",
        format(
            "{}{}",
            QUAL_PRE,
            M"(fn same(a: W<3>, b: W<5>, c: W<18446744073709551615>) u64 { return a.n() + b.n() + c.n() / 1000000000000; }
static_assert(g::<m::B>() == 3 && g::<m::Foo::K>() == 5 && g::<{m::B + m::Foo::K}>() == 8 && g::<m::U::MAX>() == 18446744073709551615);
fn main() i32 {
    let a: W<m::B> = W::<{m::B}> { x: 1 };
    let b: W<m::Foo::K> = W::<{m::Foo::K}> { x: 2 };
    let c: W<m::U::MAX> = W::<18446744073709551615> { x: 3 };
    let f: F<m::D::Y> = F::<{m::D::Y}> { x: 4 };
    let k: F<m::DK> = f;
    print("{} {} {} {} {} {}\n", same(a, b, c), k.n(), g8::<m::S8>(), g::<m::Foo::K>() + g::<m::B>(), g::<{m::U::MAX}>(), a.x + b.x + c.x + k.x);
    return 0;
}
)",
        ).as_str(),
    );
    assert(p.compile("main.spc").ok(), "the program compiles");
    assert(p.cc_build("-pedantic-errors ").ok(), "the emitted C compiles and links");
    let r = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(r.ok(), "the program runs clean");
    assert(r.out_shows("18446752 7 2 8 18446744073709551615 10\n"), "each qualified constant has its value");

    let mut b = cli::Batch::new(QUAL_PRE, "");
    b.one = true;
    qual_fails(&mut b, "let w: W<m::P> = W { x: 1 };", "no visible type or constant 'P' in the imported module", "9:17");
    qual_fails(&mut b, "let w = g::<m::P>();", "no visible type or constant 'P' in the imported module", "9:20");
    qual_fails(&mut b, "let w: W<{m::P}> = W { x: 1 };", "no visible item 'P' in module 'm'", "9:18");
    qual_fails(&mut b, "let w: W<m::Foo::Q> = W { x: 1 };", "no associated constant 'Q' on 'm::Foo'", "9:22");
    qual_fails(&mut b, "let w = g::<m::Foo::Z>();", "no associated constant 'Z' on 'm::Foo'", "9:25");
    qual_fails(&mut b, "let w = g::<{m::Foo::Q}>();", "no associated constant 'Q' on 'm::Foo'", "9:26");
    qual_fails(&mut b, "let w = F::<m::D::Q> { x: 1 };", "no variant or associated constant 'Q' on 'm::D'", "9:23");
    qual_fails(&mut b, "let w = g8::<m::B>();", "mismatched types: expected 'u8', found 'u64'", "9:18");
    qual_fails(
        &mut b,
        "let w = g8::<m::U::MAX>();",
        "const generic argument 18446744073709551615 is out of range for 'u8'",
        "9:18",
    );
    qual_fails(&mut b, "let w: W<m::Foo>;", "expected a constant for const parameter 'N', found type 'Foo'", "9:14");
    qual_fails(
        &mut b,
        "let w: *const Vector<m::B>;",
        "expected a type for generic parameter 'T', found a constant",
        "9:26",
    );
    qual_fails(&mut b, "let w: W<m::D::Y>;", "mismatched types: expected 'u64', found 'D'", "9:14");
    qual_fails(&mut b, "let z: m::Foo::U = m::Foo { a: 1 };", "no type 'U' in 'm::Foo'", "9:20");
    qual_fails(&mut b, "let z: m::Foo::K = 5;", "expected a type, found constant 'm::Foo::K'", "9:12");
    qual_fails(&mut b, "let z: m::U::MAX = 5;", "expected a type, found constant 'm::U::MAX'", "9:12");
    qual_fails(&mut b, "let z: m::D::Y = m::D::Y;", "expected a type, found variant 'm::D::Y'", "9:12");
    qual_fails(&mut b, "let z = 3 as m::U::MAX;", "expected a type, found constant 'm::U::MAX'", "9:18");
    p.expect_batch(b);
}

// A generic body is emitted in whichever TU instantiates it, so everything it names has to be reachable
// from there. Its module's PRIVATE items are not: a const is `static` in its own TU (folded at the use
// site now) and so is a plain function (given external linkage and a header prototype now). A `str` value
// it passes (`panic("..")`) needs that type's LAYOUT, which this TU's header only forward-declares
// unless the include set follows the owner's.
@test
fn generic_body_reaches_its_own_module() {
    let p = cli::proj_new();
    p.mkfile(
        "lib.spc",
        "fn helper(x: i32) i32 {\n    return x + 1;\n}\n\nconst BUMP: i32 = 2;\n\npub fn pick<T>(v: T, n: i32, take: bool) i32 {\n    if !take {\n        panic(\"nope\");\n    }\n    return helper(n) + BUMP;\n}\n",
    );
    p.mkfile("main.spc", "import lib as lib;\n\nfn main() i32 {\n    return lib::pick(0, 1, true) - 4;\n}\n");
    let r = p.native_build("", "main.spc");
    assert(r.ok());
    assert_eq(p.run_bin(), 0);
}

// A const-sized array in an imported module: lowering that type to learn its layout happens while the
// IMPORTING module is checked, before the owner is, so a length that names a const has nothing to fold to
// yet. That is not the program's fault, and the diagnostic belonged to the owner's file anyway.
@test
fn imported_const_sized_array() {
    let p = cli::proj_new();
    p.mkfile(
        "lib.spc",
        "pub struct Head {\n    pub p: *mut u8,\n    pub n: usize,\n}\n\nconst CAP: usize = sizeof(Head) - 1;\n\npub struct Small {\n    pub d: [u8; CAP],\n    pub n: u8,\n}\n\npub union Repr {\n    pub big: Head,\n    pub small: Small,\n}\n\npub struct Val {\n    pub r: Repr,\n}\n\nextend Val {\n    pub const fn make(k: u8) Val {\n        return Val { r: Repr { small: Small { d: [0; CAP], n: k } } };\n    }\n    pub const fn get(self: &Val) u8 {\n        return self.r.small.n;\n    }\n}\n",
    );
    p.mkfile(
        "main.spc",
        "import lib as lib;\n\nconst V: lib::Val = lib::Val::make(7);\n\nfn main() i32 {\n    return V.get() as i32 - 7 + (sizeof(lib::Val) as i32) - (sizeof(usize) as i32) * 2;\n}\n",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok());
    assert_eq(p.run_bin(), 0);
}

// `format` is rewritten at typecheck into `sugar_fmt_*` shim calls, so it folds under CTFE like
// ordinary code and its template diagnostics are compile errors of the checker, not of codegen.
@test
fn format_desugar_and_fold() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(@derive(Format)
pub struct P { pub x: i32, pub y: i32, }
const fn cf() usize {
  let s = format("x = {} y = {}", 42, "hi");
  return s.len();
}
const CL: usize = cf();
fn main() i32 {
  static_assert(cf() == 13, "format folds in a const fn");
  static_assert(CL == 13, "and in a const initializer");
  let a = format("{:x}|{:>4}|{:.2}|{}", 255, 7, 1.5, P { x: 1, y: 2 });
  println("{}", a.as_str());
  let n: usize = 3;
  let b = format("{{{}}}", n);
  println("{}", b.as_str());
  a.free();
  b.free();
  return 0;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(!p.gen_has("main.c", "= cf()"), "the const initializer folded to its value");
    // The empty-string shim inlines; the value shims stay calls.
    assert(p.gen_has("main.c", "sugar_fmt_hex_i"), "runtime sites thread the desugar shims");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    let rr = p.run_bin_env("");
    assert(rr.ok());
    assert(rr.out_shows("ff|   7|1.50|P { x: 1, y: 2 }"), "hex, width, precision, and Format dispatch");
    assert(rr.out_shows("{3}"), "escaped braces around a placeholder");
    p.mkfile("main.spc", "fn main() i32 { let s = format(\"{} {}\", 1); s.free(); return 0; }\n");
    let e = p.compile("main.spc");
    assert(e.exit != 0, "placeholder/argument mismatch rejects the build");
    assert(e.out_has("more `{}` placeholders than arguments"), "and says which way");
}

// A per-instantiation guard a call violates rejects the build, naming the type argument.
@test
fn a_violated_instance_guard_rejects_the_build() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(enum E { A, B, }
fn only_structs<T>(v: &T) usize {
  static_assert(Reflect::type_info::<T>().kind == TypeTag::Struct, "only_structs takes a struct");
  let _ = v;
  return sizeof(T);
}
fn main() i32 {
  let e = E::A;
  let _ = only_structs(&e);
  return 0;
}
)",
    );
    let e = p.compile("main.spc");
    assert(e.exit != 0, "a violated per-instantiation guard rejects the build");
    assert(e.out_has("static assertion failed: only_structs takes a struct"), "with the guard's message");
    assert(e.out_has("in the instantiation where T = E"), "naming the type argument");
}

// Payload-less enums project through `variants` in CTFE (tags are the declared constants),
// `payloads` folds, and a binder `meta_str` comparison in a binder-const `if` elides the untaken
// copies, so a generic touched only under an untaken guard is never instantiated.
@test
fn tagless_variants_and_meta_elision() {
    let _env5 = cli::set_env("SC_INLINE", "0");
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(enum Color { Red = 3, Green = 7, }
const fn ctag() i32 {
  let c = Color::Green;
  let mut t: i32 = 0;
  inline for v in Reflect::variants(&c) {
    if v.is_active { t = v.tag; }
  }
  return t;
}
static_assert(ctag() == 7, "tagless variants fold with declared constants");
const fn ceq() bool {
  let a = Color::Red;
  let b = Color::Red;
  let c = Color::Green;
  return reflect_variant_eq(&a, &b) && !reflect_variant_eq(&a, &c);
}
static_assert(ceq(), "tagless paired variants fold");
enum Sh { Dot, Pair(i32, i64), }
const fn psum() i64 {
  let s = Sh::Pair(3, 4);
  let mut acc: i64 = 0;
  inline for v in Reflect::variants(&s) {
    if v.is_active {
      inline for q in Reflect::payloads(v) { acc = acc + q.value as i64; }
    }
  }
  return acc;
}
static_assert(psum() == 7, "payload projection folds");
struct P {
  @reflect(group = "physics")
  pub a: i32,
  @reflect(group = "render")
  pub b: i64,
  pub c: u8,
}
fn touch<V>(x: &V) usize { let _ = x; return sizeof(V); }
fn phys<T>(v: &T) i64 {
  let mut acc: i64 = 0;
  inline for f in Reflect::fields(v) {
    if f.meta_str("group") == "physics" { acc = acc + touch(&f.value) as i64; }
    if f.meta_str("group") != "render" { acc = acc + 1; }
  }
  return acc;
}
fn main() i32 {
  if ctag() != 7 || !ceq() || psum() != 7 { return 1; }
  let pv = P { a: 1, b: 2, c: 3 };
  if phys(&pv) != 6 { return 2; }
  print("ok\n");
  return 0;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(p.gen_has("main__inst.c", "touch__i32("), "the taken guard calls its callee");
    assert(!p.gen_has("main__inst.c", "touch__i64("), "an untaken meta_str guard's call is never emitted");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    let rr = p.run_bin_env("");
    assert(rr.ok());
    assert(rr.out_shows("ok"), "tagless tags, payload folds, and guard elision agree at runtime");
}

// A const-generic expression whose value leaves its type under an instantiation is a located error at the
// expression, naming the bindings, not a backend failure.
@test
fn const_generic_overflow_is_an_error() {
    let p = cli::proj_new();
    let mut b = cli::Batch::new("", "");
    // No case is a backend failure.
    b.forbid("internal");
    b.add(
        "an i64 product through a call",
        "fn g<const M: i64>() i64 {\n    return M;\n}\n\nfn f<const N: i64>() i64 {\n    return g::<{N * 2}>();\n}\n\nfn main() i32 {\n    return f::<5000000000000000000>() as i32;\n}\n",
        "error: const expression {2 * N} overflows i64 for N = 5000000000000000000",
    );
    // The written `N * 2` overflows before the `+ 1`: the step is the error, at its own span.
    b.add(
        "the step of a type argument",
        "struct B<const M: i64> {\n    pub x: i32,\n}\n\nfn f<const N: i64>() i32 {\n    let b = B::<{N * 2 + 1}> { x: 1 };\n    return b.x;\n}\n\nfn main() i32 {\n    return f::<5000000000000000000>();\n}\n",
        "error: const expression {N * 2} overflows i64 for N = 5000000000000000000",
    );
    // A form computes exactly: a constant past i64 is legal where written (a negative K brings the
    // value back into i64) and the instance whose value leaves i64 is the error.
    b.add(
        "a form whose constant leaves i64",
        "fn f<const N: i64>() i64 {\n    return N;\n}\n\nfn h<const K: i64>() i64 {\n    return f::<{K + 9000000000000000000 + 9000000000000000000}>();\n}\n\nfn main() i32 {\n    return h::<1>() as i32;\n}\n",
        "error: const expression {K + 18000000000000000000} overflows i64 for K = 1",
    );
    // Division by -1 of a form whose constant is i64::MIN: the negated constant is 2^63.
    b.add(
        "a division by -1 of i64 MIN",
        "fn f<const N: i64>() i64 {\n    return N;\n}\n\nfn h<const K: i64>() i64 {\n    return f::<{(K - 9223372036854775807 - 1) / -1}>();\n}\n\nfn main() i32 {\n    return h::<0>() as i32;\n}\n",
        "error: const expression {-K + 9223372036854775808} overflows i64 for K = 0",
    );
    b.add(
        "a negation of i64 MIN",
        "fn f<const N: i64>() i64 {\n    return N;\n}\n\nfn h<const K: i64>() i64 {\n    return f::<{K / -1}>();\n}\n\nfn main() i32 {\n    return h::<{0 - 9223372036854775807 - 1}>() as i32;\n}\n",
        "error: const expression {-K} overflows i64 for K = -9223372036854775808",
    );
    b.add(
        "a signature's form",
        "struct B<const M: i64> {\n    pub x: i32,\n}\n\nfn g<const M: i64>() B<{M + 9000000000000000000}> {\n    return B::<{M + 9000000000000000000}> { x: 1 };\n}\n\nfn h<const K: i64>() i32 {\n    let b = g::<{K + 9000000000000000000}>();\n    return b.x;\n}\n\nfn main() i32 {\n    return h::<1>();\n}\n",
        "error: const expression {M + 9000000000000000000} overflows i64 for M = 9000000000000000001",
    );
    // A form computes in its parameters' type: a u8 form and a u64 one leave theirs, and a u8
    // parameter that inference binds through a u64 position takes the value only when it fits.
    b.add(
        "a u8 form",
        "fn g<const M: u8>() u8 {\n    return M;\n}\n\nfn f<const N: u8>() u8 {\n    return g::<{N + 1}>();\n}\n\nfn main() i32 {\n    return f::<255>() as i32;\n}\n",
        "error: const expression {N + 1} overflows u8 for N = 255",
    );
    b.add(
        "a u64 form",
        "fn g<const M: u64>() u64 {\n    return M;\n}\n\nfn f<const N: u64>() u64 {\n    return g::<{N - 1}>();\n}\n\nfn main() i32 {\n    return f::<0>() as i32;\n}\n",
        "error: const expression {N - 1} overflows u64 for N = 0",
    );
    b.add(
        "a u8 parameter bound through a u64 position",
        "struct B<const M: u64> {\n    pub x: i32,\n}\n\nfn g<const K: u8>(b: B<K>) i32 {\n    return b.x;\n}\n\nfn h<const Q: u64>() i32 {\n    let b = B::<Q> { x: 0 };\n    return g(b);\n}\n\nfn main() i32 {\n    return h::<300>();\n}\n",
        "error: const expression {Q} overflows u8 for Q = 300",
    );
    p.expect_batch(b);
}

// A const-generic expression computes step by step in its type, as the written expression does at
// run time: an instantiation under which a step overflows is an error at that step, although the
// canonical form (`{N * 2 - N}` is `N`) would fit. A division the form floors must truncate to the
// same value, a shift that loses bits overflows, and an alias's steps belong to its user.
@test
fn const_generic_steps_follow_the_written_expression() {
    let p = cli::proj_new();
    p.mkfile(
        "steps.spc",
        "struct F<const N: u64> {\n    pub v: i32,\n}\n\nextend<const N: u64> F<N> {\n    fn n(self: &Self) u64 {\n        return N;\n    }\n}\n\nfn g<const N: u64>() u64 {\n    let x = F::<{N * 2 - N}> { v: 1 };\n    return x.n();\n}\n\nfn main() i32 {\n    return g::<18446744073709551615>() as i32;\n}\n",
    );
    let r = p.compile("steps.spc");
    assert(r.exit != 0, "the step overflows");
    assert(
        r.out_has("error: const expression {N * 2} overflows u64 for N = 18446744073709551615\n--> "),
        "the step names its expression and binding",
    );
    assert(r.out_has("steps.spc:12:18"), "at the step");
    assert(r.out_has("in the instantiation of 'g' demanded here\n--> "), "the note names the demand");
    assert(r.out_has("steps.spc:17:12"), "at the demand");
    let mut b = cli::Batch::new("", "");
    b.add_at(
        "a field's array length",
        "struct S<const N: u8> {\n    pub a: [u8; N * 2 - N],\n}\n\nfn main() i32 {\n    let s = S::<200> { a: [0; 200] };\n    return s.a[0];\n}\n",
        "error: const expression {N * 2} overflows u8 for N = 200\n--> ",
        "2:17",
    );
    // A method's steps are its own instantiation's: F<u64::MAX> is fine until `bad` is called.
    const METHODS: str = "struct F<const N: u64> {\n    pub v: i32,\n}\n\nextend<const N: u64> F<N> {\n    fn good(self: &Self) u64 {\n        return N;\n    }\n\n    fn bad(self: &Self) u64 {\n        let y = F::<{N * 2 - N}> { v: 2 };\n        return y.good();\n    }\n}\n\nfn main() i32 {\n    let f = F::<18446744073709551615> { v: 1 };\n    return (f.good() - 18446744073709551615) as i32;\n}\n";
    p.mkfile("good.spc", METHODS);
    assert(p.compile("good.spc").ok(), "an instance whose failing method is never called");
    let mut bad = String::from_str(METHODS);
    bad.push_str("\nfn use_bad() u64 {\n    let b = F::<18446744073709551615> { v: 1 };\n    return b.bad();\n}\n");
    bad = bad.replace("return (f.good() - 18446744073709551615)", "return (use_bad() - f.good())");
    b.add_at(
        "a called method's own instantiation",
        &bad,
        "error: const expression {N * 2} overflows u64 for N = 18446744073709551615\n--> ",
        "11:22",
    );
    b.add_at(
        "a negative quotient",
        "struct G<const N: i64> {\n    pub v: i32,\n}\n\nfn q<const N: i64>() G<{(N - 10) / 4 + 100}> {\n    return G::<{(N - 10) / 4 + 100}> { v: 3 };\n}\n\nfn main() i32 {\n    return q::<1>().v;\n}\n",
        "error: const expression {(N - 10) / 4} truncates the negative quotient -9 / 4 for N = 1: a const-generic division needs a dividend that is not negative or a divisor that divides it\n--> ",
        "5:25",
    );
    b.add_at(
        "a shift",
        "struct F<const N: u64> {\n    pub v: i32,\n}\n\nfn s<const N: u64>() i32 {\n    let z = F::<{(N << 1) >> 1}> { v: 4 };\n    return z.v;\n}\n\nfn main() i32 {\n    return s::<18446744073709551615>();\n}\n",
        "error: const expression {N << 1} overflows u64 for N = 18446744073709551615\n--> ",
        "6:19",
    );
    b.add_at(
        "an alias's argument",
        "struct F<const N: u64> {\n    pub v: i32,\n}\n\ntype A<const M: u64> = F<{M * 2 - M}>;\n\nfn f<const N: u64>() i32 {\n    let x = A::<N> { v: 1 };\n    return x.v;\n}\n\nfn main() i32 {\n    return f::<18446744073709551615>();\n}\n",
        "error: const expression {M * 2} overflows u64 for N = 18446744073709551615\n--> ",
        "5:27",
    );
    b.add_at(
        "a nested alias",
        "struct F<const N: u64> {\n    pub v: i32,\n}\n\ntype A<const M: u64> = F<{M - 5}>;\n\ntype B<const K: u64> = A<{K + 10}>;\n\nfn f<const N: u64>() i32 {\n    let x = B::<N> { v: 1 };\n    return x.v;\n}\n\nfn main() i32 {\n    return f::<18446744073709551610>();\n}\n",
        "error: const expression {K + 10} overflows u64 for N = 18446744073709551610\n--> ",
        "7:27",
    );
    // The constant evaluator runs an instantiation only when its steps hold, and a layout needs the
    // written member types to compute.
    p.mkfile(
        "ctfe.spc",
        "struct F<const N: u64> {\n    pub v: i32,\n}\n\nextend<const N: u64> F<N> {\n    fn n(self: &Self) u64 {\n        return N;\n    }\n}\n\nfn h<const N: u64>() u64 {\n    let y = F::<{N * 2 - N}> { v: 1 };\n    return y.n();\n}\n\nstatic_assert(h::<9>() == 9);\nstatic_assert(h::<18446744073709551615>() == 18446744073709551615);\n\nfn main() i32 {\n    return 0;\n}\n",
    );
    let rc = p.compile("ctfe.spc");
    assert(rc.exit != 0, "expected nonzero exit on a bad program");
    assert(
        rc.out_has(
            "error: static assertion cannot be evaluated: arithmetic overflow in a const-generic expression\n--> ",
        ),
        "diagnostic missing expected text",
    );
    assert(rc.out_has("ctfe.spc:17:15"), "diagnostic at the expected location");
    assert(!rc.out_has("ctfe.spc:16:"), "the valid instantiation evaluates");
    p.mkfile(
        "layout.spc",
        "struct T<const N: u8> {\n    pub a: [u8; N + 1],\n}\n\nstatic_assert(sizeof(T<254>) == 255);\nstatic_assert(sizeof(T<255>) == 256);\n\nfn main() i32 {\n    return 0;\n}\n",
    );
    let rl = p.compile("layout.spc");
    assert(
        rl.out_has("error: static assertion cannot be evaluated: the condition does not fold to a constant\n--> "),
        "the overflowing layout does not fold",
    );
    assert(rl.out_has("layout.spc:6:15"), "at the overflowing instance");
    assert(!rl.out_has("layout.spc:5:"), "the fitting instance lays out");
    p.expect_batch(b);
}

// Every instance checks what its generic body asserts about it: a constant index into a symbolic
// length stays below the instance's length, and an interface default body's steps hold under the
// arguments of the conformance that supplies it, the conformance's own arguments included.
@test
fn instances_check_indexes_and_default_bodies() {
    let p = cli::proj_new();
    let mut b = cli::Batch::new("", "");
    b.add(
        "a constant index past a symbolic array",
        "struct S<const N: usize> {\n    pub a: [u8; N],\n}\n\nextend<const N: usize> S<N> {\n    fn third(self: &Self) u8 {\n        return self.a[2];\n    }\n}\n\nfn main() i32 {\n    let s = S::<2> { a: [1, 2] };\n    return s.third() as i32;\n}\n",
        "error: index 2 is out of bounds for an array of length 2 for N = 2",
    );
    b.add(
        "an index past a const-generic array in a constant",
        "fn g<const N: usize>(a: [u8; N]) u8 {\n    return a[2];\n}\n\nconst C: u8 = g::<2>([1, 2]);\n\nfn main() i32 {\n    return C as i32;\n}\n",
        "error: constant 'C' cannot be evaluated at compile time: an index past the end of a const-generic array",
    );
    b.add(
        "an interface default body's step",
        "struct U<const M: u64> {\n    pub v: u64,\n}\n\ninterface I<const K: u64> {\n    fn d(self: &Self) u64 {\n        let u = U::<{K - 1}> { v: 3 };\n        return u.v + K;\n    }\n}\n\nstruct F {\n    pub x: u64,\n}\n\nextend F as I<0> {}\n\nfn main() i32 {\n    let f = F { x: 0 };\n    return f.d() as i32;\n}\n",
        "error: const expression {K - 1} overflows u64 for K = 0",
    );
    b.add(
        "a conformance's arguments",
        "struct U<const M: u64> {\n    pub v: u64,\n}\n\ninterface I<const K: u64> {\n    fn d(self: &Self) u64 {\n        let u = U::<{K - 1}> { v: 3 };\n        return u.v + K;\n    }\n}\n\nstruct G<const N: u64> {\n    pub x: u64,\n}\n\nextend<const N: u64> G<{N + 1}> as I<{N * 2}> {}\n\nfn main() i32 {\n    let g = G::<18446744073709551615> { x: 0 };\n    return g.d() as i32;\n}\n",
        "error: const expression {2 * N} overflows u64 for N = 18446744073709551614",
    );
    p.expect_batch(b);
}

@test
fn exit_cases_02() {
    let mut b = h::ExitBatch::new();
    reflect_enum_variants(&mut b);
    reflect_derives(&mut b);
    paired_reflection_and_construction(&mut b);
    loop_in_a_cancellable_task_gets_a_safepoint(&mut b);
    b.run();
}
