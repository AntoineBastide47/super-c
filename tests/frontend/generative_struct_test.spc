// Generative structs and struct-literal `inline for` reflection: field generation, `if` guards,
// `extend` methods, paired `Reflect::fields`, lifetimes, const generics, owning RAII drops,
// generic functions, nested/tuple/empty/non-generic forms, `@derive`, diagnostics, cross-module
// visibility, formatter idempotence, and LSP hover/completion.
import tests::harness as h;
import tests::cli_harness as cli;
import fmt::builder as fbld;
import lsp::json as json;
import module::loader as loader;

fn basic_partial_fields_borrow_and_pattern(b: &mut h::ExitBatch) {
    b.add(
        "basic generative struct: literal, mutation, split &mut borrows, pattern match",
        M"(struct Point {
    pub x: i32,
    pub y: i32,
}
struct Partial<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}
fn bump(a: &mut Option<i32>, b: &mut Option<i32>) {
    *a = Some(10);
    *b = Some(32);
}
fn main() i32 {
    let mut p = Partial::<Point> { x: Some(1), y: None };
    bump(&mut p.x, &mut p.y);
    let sum = switch p {
        Partial { x, y } => x.unwrap_or(0) + y.unwrap_or(0),
    };
    return if sum == 42 { 0 } else { 1 };
}
)",
        0,
    );
}

fn extend_methods_and_paired_fields(b: &mut h::ExitBatch) {
    b.add(
        "extend methods with struct-literal inline for and paired Reflect::fields",
        M"(struct Point {
    pub x: i32,
    pub y: i32,
}
struct Partial<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}
extend<T> Partial<T> {
    pub fn empty() Self {
        return Self {
            inline for f in Reflect::fields_of::<T>() {
                f.name: None,
            }
        };
    }
    pub fn from_val(v: T) Self {
        return Self {
            inline for f in Reflect::fields(&v) {
                f.name: Some(f.value),
            }
        };
    }
    pub fn apply(self: &Self, dst: &mut T) {
        inline for f in Reflect::fields(self, dst) {
            switch f.value {
                Some(v) => {
                    f.other = v;
                },
                None => {},
            }
        }
    }
}
fn main() i32 {
    let mut pt = Point { x: 1, y: 2 };
    let mut patch = Partial::<Point>::empty();
    patch.x = Some(40);
    patch.apply(&mut pt);
    if pt.x != 40 || pt.y != 2 {
        return 1;
    }
    let full = Partial::<Point>::from_val(Point { x: 7, y: 8 });
    full.apply(&mut pt);
    return if pt.x == 7 && pt.y == 8 { 0 } else { 2 };
}
)",
        0,
    );
}

fn mixed_fixed_fields_and_if_guards(b: &mut h::ExitBatch) {
    b.add(
        "mixed fixed + generated fields and if/else guards over field metadata",
        M"(struct Item {
    @reflect(skip)
    pub id: i32,
    @reflect(opt = true, prio = 2, tag = "hi")
    pub score: i32,
    pub big: i64,
    secret: i32,
}
struct Filtered<T> {
    pub version: i32,
    inline for f in Reflect::fields_of::<T>() {
        if f.has_meta("skip") {
        } else if f.has_meta("opt") && f.meta_bool("opt") && f.meta_int("prio") == 2 && f.meta_str("tag") == "hi" {
            pub f.name: Option<f.type>,
        } else if f.is_pub && f.size == 8 && f.index == 2 && f.name == "big" {
            pub f.name: f.type,
        }
    }
    pub tail: i32,
}
fn main() i32 {
    let v = Filtered::<Item> { version: 3, score: Some(10), big: 29, tail: 0 };
    let total = v.version + v.score.unwrap_or(0) + (v.big as i32) + v.tail;
    return if total == 42 { 0 } else { 1 };
}
)",
        0,
    );
}

fn const_generics_and_lifetimes(b: &mut h::ExitBatch) {
    b.add(
        "const generics ([f.type; N]) and lifetimes (&'a f.type)",
        M"(struct Pair {
    pub a: i32,
    pub b: i64,
}
struct Batched<T, const N: usize> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: [f.type; N],
    }
}
struct Refs<'a, T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: &'a f.type,
    }
}
fn make_refs<'a>(p: &'a Pair) Refs<'a, Pair> {
    return Refs::<'a, Pair> { a: &p.a, b: &p.b };
}
fn main() i32 {
    let batch = Batched::<Pair, 3> { a: [1, 2, 3], b: [10, 20, 30] };
    let p = Pair { a: 12, b: 30 };
    let r = make_refs(&p);
    let s1 = batch.a[0] + batch.a[1] + batch.a[2] + (batch.b[2] as i32);
    let s2 = *r.a + (*r.b as i32);
    return if s1 == 36 && s2 == 42 { 0 } else { 1 };
}
)",
        0,
    );
}

fn owning_fields_and_raii_drop(b: &mut h::ExitBatch) {
    b.add(
        "owning String/Vector generated fields drop cleanly without leaks",
        M"(struct Record {
    pub name: String,
    pub nums: Vector<i32>,
}
struct Partial<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}
extend<T> Partial<T> {
    pub fn empty() Self {
        return Self {
            inline for f in Reflect::fields_of::<T>() {
                f.name: None,
            }
        };
    }
    pub fn apply_take(self: &mut Self, dst: &mut T) {
        inline for f in Reflect::fields(self, dst) {
            switch f.value.take() {
                Some(v) => {
                    f.other = v;
                },
                None => {},
            }
        }
    }
}
fn main() i32 {
    let mut rec = Record { name: String::from("old"), nums: Vector::<i32>::new() };
    rec.nums.push(1);
    let mut patch = Partial::<Record>::empty();
    patch.name = Some(String::from("new-name"));
    let mut v = Vector::<i32>::new();
    v.push(10);
    v.push(32);
    patch.nums = Some(v);
    patch.apply_take(&mut rec);
    return if rec.name.as_str() == "new-name" && rec.nums.len() == 2 && rec.nums[0] + rec.nums[1] == 42 {
        0
    } else {
        1
    };
}
)",
        0,
    );
}

fn generic_functions_over_generative_structs(b: &mut h::ExitBatch) {
    b.add(
        "generic functions taking and returning generative structs",
        M"(struct Point {
    pub x: i32,
    pub y: i32,
}
struct Flag {
    pub ok: bool,
    pub code: i32,
}
struct Partial<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}
extend<T> Partial<T> {
    pub fn empty() Self {
        return Self {
            inline for f in Reflect::fields_of::<T>() {
                f.name: None,
            }
        };
    }
    pub fn apply(self: &Self, dst: &mut T) {
        inline for f in Reflect::fields(self, dst) {
            switch f.value {
                Some(v) => {
                    f.other = v;
                },
                None => {},
            }
        }
    }
}
fn make_empty<T>() Partial<T> {
    return Partial::<T>::empty();
}
fn apply_any<T>(p: &Partial<T>, dst: &mut T) {
    p.apply(dst);
}
fn main() i32 {
    let mut pt = Point { x: 1, y: 2 };
    let mut pp = make_empty::<Point>();
    pp.x = Some(40);
    apply_any(&pp, &mut pt);

    let mut fl = Flag { ok: false, code: 0 };
    let mut pf = make_empty::<Flag>();
    pf.ok = Some(true);
    pf.code = Some(2);
    apply_any(&pf, &mut fl);

    return if pt.x == 40 && pt.y == 2 && fl.ok && fl.code == 2 { 0 } else { 1 };
}
)",
        0,
    );
}

fn nested_tuple_empty_and_non_generic(b: &mut h::ExitBatch) {
    b.add(
        "nested generative structs, tuples, zero-field structs, non-generic generative struct",
        M"(struct Point {
    pub x: i32,
    pub y: i32,
}
struct Empty {}
struct Partial<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}
struct PointOpt {
    inline for f in Reflect::fields_of::<Point>() {
        pub f.name: Option<f.type>,
    }
}
fn main() i32 {
    static_assert(sizeof(Partial<Empty>) == 0);
    static_assert(sizeof(PointOpt) == sizeof(Partial<Point>));
    let nested = Partial::<Partial<Point>> { x: Some(Some(15)), y: Some(None) };
    let tup = Partial::<(i32, i64)> { _0: Some(20), _1: Some(7) };
    let _e = Partial::<Empty> {};
    let po = PointOpt { x: Some(5), y: None };
    let a = switch nested.x {
        Some(inner) => inner.unwrap_or(0),
        None => 0,
    };
    let b = tup._0.unwrap_or(0) + (tup._1.unwrap_or(0) as i32);
    let c = po.x.unwrap_or(0);
    return if a + b + c == 47 { 0 } else { 1 };
}
)",
        0,
    );
}

fn derive_on_generative_struct(b: &mut h::ExitBatch) {
    b.add(
        "@derive(Eq, Clone, Format) on a generative struct",
        M"(struct Pair {
    pub a: i32,
    pub b: String,
}
@derive(Eq, Clone, Format)
struct Partial<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}
fn main() i32 {
    let p1 = Partial::<Pair> { a: Some(7), b: Some(String::from("ok")) };
    let p2 = p1.clone();
    let p3 = Partial::<Pair> { a: Some(8), b: None };
    if !(p1 == p2) || p1 == p3 {
        return 1;
    }
    let s = format("{}", p1);
    return if s.len() > 0 { 0 } else { 2 };
}
)",
        0,
    );
}

fn struct_literal_inline_for_on_regular_struct(b: &mut h::ExitBatch) {
    b.add(
        "struct-literal inline for on a regular struct in free fn and extend method",
        M"(struct Vec2 {
    pub x: i32,
    pub y: i32,
}
extend Vec2 {
    pub fn doubled(self: &Self) Vec2 {
        return Vec2 {
            inline for f in Reflect::fields(self) {
                f.name: f.value * 2,
            }
        };
    }
}
fn copy_plus_one(v: &Vec2) Vec2 {
    return Vec2 {
        inline for f in Reflect::fields(v) {
            if f.name == "x" {
                f.name: f.value + 1,
            } else {
                f.name: f.value + 2,
            }
        }
    };
}
fn main() i32 {
    let v = Vec2 { x: 10, y: 15 };
    let d = v.doubled();
    let c = copy_plus_one(&d);
    return if c.x == 21 && c.y == 32 { 0 } else { 1 };
}
)",
        0,
    );
}

@test
fn exit_cases_00() {
    let mut b = h::ExitBatch::new();
    basic_partial_fields_borrow_and_pattern(&mut b);
    extend_methods_and_paired_fields(&mut b);
    mixed_fixed_fields_and_if_guards(&mut b);
    const_generics_and_lifetimes(&mut b);
    owning_fields_and_raii_drop(&mut b);
    generic_functions_over_generative_structs(&mut b);
    nested_tuple_empty_and_non_generic(&mut b);
    derive_on_generative_struct(&mut b);
    struct_literal_inline_for_on_regular_struct(&mut b);
    b.run();
}

@test
fn negative_diagnostics() {
    h::expect_err_msg(
        "non-struct primitive rejected in fields_of",
        M"(struct Partial<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}
fn main() i32 {
    let _p = Partial::<i32> {};
    return 0;
}
)",
        "struct",
    );
    h::expect_err_msg(
        "enum rejected in fields_of",
        M"(enum Color { Red, Blue }
struct Partial<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}
fn main() i32 {
    let _p = Partial::<Color> {};
    return 0;
}
)",
        "struct",
    );
    h::expect_err_msg(
        "union rejected in fields_of",
        M"(union Bits { a: i32, b: f32 }
struct Partial<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}
fn main() i32 {
    let _p = Partial::<Bits> {};
    return 0;
}
)",
        "struct",
    );
    h::expect_err_msg(
        "duplicate field collision between fixed and generated field",
        M"(struct Point { pub x: i32, pub y: i32 }
struct Dup<T> {
    pub x: i32,
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}
fn main() i32 {
    let _d = Dup::<Point> { x: 1, y: None };
    return 0;
}
)",
        "duplicate",
    );
    h::expect_err_msg(
        "duplicate field collision across two inline for blocks",
        M"(struct Point { pub x: i32 }
struct Dup2<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: f.type,
    }
    inline for g in Reflect::fields_of::<T>() {
        pub g.name: g.type,
    }
}
fn main() i32 {
    let _d = Dup2::<Point> { x: 1 };
    return 0;
}
)",
        "duplicate",
    );
    h::expect_err_msg(
        "cycle through generative struct rejected",
        M"(struct Partial<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}
struct Bad {
    pub inner: Partial<Bad>,
}
fn main() i32 {
    let _b: Bad = Bad { inner: Partial::<Bad> { inner: None } };
    return 0;
}
)",
        "infinite size",
    );
    h::expect_err_msg(
        "direct self-recursive generative struct rejected",
        M"(struct SelfRec {
    inline for f in Reflect::fields_of::<SelfRec>() {
        pub f.name: f.type,
    }
}
fn main() i32 { return 0; }
)",
        "recursive",
    );
    h::expect_err_msg(
        "inline for disallowed inside union",
        M"(struct Point { pub x: i32 }
union BadU<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: f.type,
    }
}
fn main() i32 { return 0; }
)",
        "only allowed in a non-extern struct",
    );
    h::expect_err_msg(
        "inline for disallowed inside extern C struct",
        M"(struct Point { pub x: i32 }
extern "C" {
    struct BadExt {
        inline for f in Reflect::fields_of::<Point>() {
            pub f.name: f.type,
        }
    }
}
fn main() i32 { return 0; }
)",
        "only allowed in a non-extern struct",
    );
    h::expect_err_msg(
        "f.type outside struct inline for rejected",
        M"(fn main() i32 {
    let f = 1;
    let _x: f.type = 0;
    return 0;
}
)",
        "inline for",
    );
    h::expect_err_msg(
        "Reflect::fields_of as runtime expression rejected",
        M"(struct Point { pub x: i32 }
fn main() i32 {
    let _ = Reflect::fields_of::<Point>();
    return 0;
}
)",
        "fields_of",
    );
    h::expect_err_msg(
        "bare fields_of outside std rejected",
        M"(struct Point { pub x: i32 }
struct Bad {
    inline for f in fields_of::<Point>() {
        pub f.name: f.type,
    }
}
fn main() i32 { return 0; }
)",
        "fields_of",
    );
    h::expect_err_msg(
        "moving owning generated field out of Free struct rejected by borrowck",
        M"(struct Rec { pub s: String }
struct Wrap<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: f.type,
    }
}
fn take(s: String) {}
fn main() i32 {
    let w = Wrap::<Rec> { s: String::from("hi") };
    take(w.s);
    return 0;
}
)",
        "cannot move a field",
    );
    h::expect_err_msg(
        "use after move on owning generated struct rejected by borrowck",
        M"(struct Rec { pub s: String }
struct Wrap<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: f.type,
    }
}
fn take_w(w: Wrap<Rec>) {}
fn main() i32 {
    let w = Wrap::<Rec> { s: String::from("hi") };
    take_w(w);
    take_w(w);
    return 0;
}
)",
        "moved",
    );
}

@test
fn cross_module_visibility() {
    let p = cli::proj_new();
    p.mkfile("a.spc", M"(pub struct Secret {
    pub open: i32,
    hidden: i32,
}
)");
    p.mkfile(
        "b.spc",
        M"(pub struct Wrap<T> {
    secret_tag: i32,
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}
extend<T> Wrap<T> {
    pub fn empty() Self {
        return Self {
            secret_tag: 7,
            inline for f in Reflect::fields_of::<T>() {
                f.name: None,
            }
        };
    }
}
)",
    );
    p.mkfile(
        "ok_main.spc",
        M"(import a;
import b;
fn main() i32 {
    let mut w = b::Wrap::<a::Secret>::empty();
    w.open = Some(42);
    return if w.open.unwrap_or(0) == 42 { 0 } else { 1 };
}
)",
    );
    assert(p.compile("ok_main.spc").ok(), "public generated field is accessible across modules");

    p.mkfile(
        "bad_src_priv.spc",
        M"(import a;
import b;
fn main() i32 {
    let w = b::Wrap::<a::Secret>::empty();
    let _ = w.hidden;
    return 0;
}
)",
    );
    let r1 = p.compile("bad_src_priv.spc");
    assert(!r1.ok(), "private source field stays private on generated struct");
    assert(r1.text().contains("private"), "diagnostic names private field");

    p.mkfile(
        "bad_tmpl_priv.spc",
        M"(import a;
import b;
fn main() i32 {
    let w = b::Wrap::<a::Secret>::empty();
    let _ = w.secret_tag;
    return 0;
}
)",
    );
    let r2 = p.compile("bad_tmpl_priv.spc");
    assert(!r2.ok(), "private fixed template field stays private");
    assert(r2.text().contains("private"), "diagnostic names private template field");
}

@test
fn formatter_generative_structs() {
    let src = "struct Partial<T>{inline for f in Reflect::fields_of::<T>(){if f.is_pub{pub f.name:Option<f.type>,}else{f.name:f.type,}}}\nextend<T> Partial<T>{pub fn empty()Self{return Self{inline for f in Reflect::fields_of::<T>(){f.name:None,}};}}\n";
    let pa = h::parse_ast_for_fmt(src);
    assert(pa.errors == 0, "generative struct source parses for formatter");
    let mut out = String::new();
    fbld::format_program(&pa.ast, src, 120, &mut out);
    let got = out.as_str();
    assert(got.contains("inline for f in Reflect::fields_of::<T>() {"), "formatted keeps inline for header");
    assert(got.contains("pub f.name: Option<f.type>,"), "formatted keeps f.name and f.type");
    assert(got.contains("f.name: None,"), "formatted keeps struct-literal f.name");
    assert(!h::parse_has_error(got), "formatted output parses cleanly");
    let pa2 = h::parse_ast_for_fmt(got);
    assert(pa2.errors == 0, "re-parse succeeds");
    let mut out2 = String::new();
    fbld::format_program(&pa2.ast, got, 120, &mut out2);
    assert(out2.as_str() == got, "formatting generative structs is idempotent");
}

fn lsp_frame(out: &mut String, body: &String) {
    out.format_into("Content-Length: {}\r\n\r\n", body.len());
    out.push_string(body);
}

@test
fn lsp_hover_and_completion() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    let src_clean = M"(struct Point {
    pub x: i32,
    pub y: i32,
}
struct Partial<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}
fn main() i32 {
    let p = Partial::<Point> { x: Some(1), y: None };
    return p.x.unwrap_or(0);
}
)";
    let src_dot = M"(struct Point {
    pub x: i32,
    pub y: i32,
}
struct Partial<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}
fn main() i32 {
    let p = Partial::<Point> { x: Some(1), y: None };
    let _a = p.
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

    // Hover on `fields_of` (line 5, col 30).
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\"},\"position\":{\"line\":5,\"character\":30}}}");
    lsp_frame(&mut ses, &b);

    // Hover on `f.type` (line 6, col 29).
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\"},\"position\":{\"line\":6,\"character\":29}}}");
    lsp_frame(&mut ses, &b);

    // didChange to `p.` and request member completion (line 11, col 15).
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
        "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/completion\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\"},\"position\":{\"line\":11,\"character\":15}}}");
    lsp_frame(&mut ses, &b);

    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"shutdown\",\"params\":null}");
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
    assert(txt.contains("fields_of"), "hover documents Reflect::fields_of");
    assert(txt.contains("f.type"), "hover documents f.type field binder");
    assert(txt.contains("\"label\":\"x\""), "member completion offers generated field x");
    assert(txt.contains("\"label\":\"y\""), "member completion offers generated field y");
    assert(!txt.contains("__gen_"), "LSP never leaks internal synthesized struct names");
}
