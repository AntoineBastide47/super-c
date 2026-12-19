import tests::harness as h;
import ast::ast as ast;
import fmt::builder as fbld;
import lsp::features as lfeat;
import module::loader as loader;

fn m2_concrete_and_custom_attrs(b: &mut h::ExitBatch) {
    b.add(
        "m2 concrete getters filtered by custom attrs + attr reads in body",
        M"(@attribute(targets = [Field])
struct Getter {}

@attribute(targets = [Field])
struct DefaultVal {
    val: i32,
}

@attribute(targets = [Field], repeatable = true)
struct Tag {
    k: i32,
}

struct Config {
    @Getter
    @DefaultVal(val = 8080)
    @Tag(k = 1)
    @Tag(k = 2)
    pub port: i32,
    @Getter
    @DefaultVal(val = 30)
    pub timeout: i32,
    secret: i32,
}

extend Config {
    pub fn raw_secret(self: &Self) i32 {
        return self.secret;
    }

    inline for f in Reflect::fields_of::<Config>() {
        if f.has_attr::<Getter>() {
            pub fn f.name(self: &Self) f.type {
                let v = self.(f.name);
                if v != 0 {
                    return v;
                }
                if let Some(d) = f.attr::<DefaultVal>() {
                    return d.val;
                }
                return 0;
            }
        }
    }
}

extend Config {
    inline for f in Reflect::fields_of::<Config>() {
        if f.has_attr::<Tag>() {
            pub fn tag_sum(self: &Self) i32 {
                let ts = f.attrs::<Tag>();
                let mut s: i32 = 0;
                for i in 0..ts.len() {
                    s += ts[i].k;
                }
                return s;
            }
        }
    }
}

fn main() i32 {
    let c = Config { port: 0, timeout: 45, secret: 99 };
    // Generated getter falls back to @DefaultVal(val = 8080) when 0
    if c.port() != 8080 {
        return 1;
    }
    // Field read and generated method coexist
    if c.port != 0 {
        return 2;
    }
    if c.timeout() != 45 {
        return 3;
    }
    // Regular method in same generative extend still works
    if c.raw_secret() != 99 {
        return 4;
    }
    // Repeatable f.attrs::<Tag>() inside generated method body
    if c.tag_sum() != 3 {
        return 5;
    }
    return 0;
}
)",
        0,
    );
}

fn m2_generic_builder_and_wrapper(b: &mut h::ExitBatch) {
    b.add(
        "m2 generic generative struct + generative extend builder chaining + plain generic wrapper",
        M"(struct Point {
    pub x: i32,
    pub y: i32,
}

struct Builder<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}

extend<T> Builder<T> {
    pub fn empty() Builder<T> {
        return Builder::<T> {
            inline for f in Reflect::fields_of::<T>() {
                f.name: None,
            }
        };
    }

    inline for f in Reflect::fields_of::<T>() {
        pub fn f.name(self: &mut Self, v: f.type) &mut Self {
            self.(f.name) = Some(v);
            return self;
        }
    }

    pub fn build(self: &Self) T {
        return T {
            inline for f in Reflect::fields_of::<T>() {
                f.name: self.(f.name).unwrap(),
            }
        };
    }
}

struct Wrapper<T> {
    pub inner: T,
}

extend<T> Wrapper<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub fn f.name(self: &Self) f.type {
            return self.inner.(f.name);
        }
    }
}

fn main() i32 {
    let mut b = Builder::<Point>::empty();
    b.x(10).y(32);
    let p = b.build();
    if p.x != 10 || p.y != 32 {
        return 1;
    }
    let w = Wrapper::<Point> { inner: p };
    if w.x() != 10 || w.y() != 32 {
        return 2;
    }
    return 0;
}
)",
        0,
    );
}

fn m2_interface_conformance(b: &mut h::ExitBatch) {
    b.add(
        "m2 generative extend interface conformance direct, generic bound, and dyn",
        M"(interface HasCoords {
    fn x(self: &Self) i32;
    fn y(self: &Self) i32;
}

struct Vec2 {
    x: i32,
    y: i32,
}

extend Vec2 as HasCoords {
    inline for f in Reflect::fields_of::<Vec2>() {
        fn f.name(self: &Self) f.type {
            return self.(f.name);
        }
    }
}

fn sum_generic<C: HasCoords>(c: &C) i32 {
    return c.x() + c.y();
}

fn sum_dyn(c: &dyn HasCoords) i32 {
    return c.x() + c.y();
}

fn main() i32 {
    let v = Vec2 { x: 17, y: 25 };
    if v.x() != 17 || v.y() != 25 {
        return 1;
    }
    if sum_generic(&v) != 42 {
        return 2;
    }
    let d: &dyn HasCoords = &v;
    if sum_dyn(d) != 42 {
        return 3;
    }
    return 0;
}
)",
        0,
    );
}

@test
fn m2_runtime_batch() {
    let mut b = h::ExitBatch::new();
    m2_concrete_and_custom_attrs(&mut b);
    m2_generic_builder_and_wrapper(&mut b);
    m2_interface_conformance(&mut b);
    b.run();
}

@test
fn m2_diagnostics() {
    // Filtered-out field has no generated getter
    h::expect_err_msg(
        "filtered field has no generated method",
        "@attribute(targets = [Field])\nstruct Pub {}\nstruct S { @Pub a: i32, b: i32 }\nextend S {\n    inline for f in Reflect::fields_of::<S>() {\n        if f.has_attr::<Pub>() {\n            pub fn f.name(self: &Self) f.type { return self.(f.name); }\n        }\n    }\n}\nfn main() i32 { let s = S { a: 1, b: 2 }; return s.b(); }\n",
        "not a function",
    );

    // Duplicate generated method name rejected
    h::expect_err_msg(
        "duplicate generated method rejected",
        "struct S { a: i32, b: i32 }\nextend S {\n    inline for f in Reflect::fields_of::<S>() {\n        pub fn same(self: &Self) i32 { return self.(f.name); }\n    }\n}\nfn main() i32 { return 0; }\n",
        "duplicate method 'same'",
    );

    // Calling &mut self generated method on immutable receiver rejected
    h::expect_err_msg(
        "mut self generated method on immutable binding rejected",
        "struct S { a: i32 }\nextend S {\n    inline for f in Reflect::fields_of::<S>() {\n        pub fn f.name(self: &mut Self, v: f.type) { self.(f.name) = v; }\n    }\n}\nfn main() i32 { let s = S { a: 1 }; s.a(2); return 0; }\n",
        "immutable",
    );

    // Incomplete interface conformance via generative extend rejected
    h::expect_err_msg(
        "incomplete generative conformance rejected",
        "interface I { fn x(self: &Self) i32; fn z(self: &Self) i32; }\nstruct P { x: i32 }\nextend P as I {\n    inline for f in Reflect::fields_of::<P>() {\n        fn f.name(self: &Self) f.type { return self.(f.name); }\n    }\n}\nfn main() i32 { return 0; }\n",
        "missing method 'z'",
    );
}

@test
fn m2_formatter_idempotence() {
    let src = M"(struct User {
    id: i32,
    age: i32,
}

extend User {
    inline for f in Reflect::fields_of::<User>() {
        if f.is_pub {
            pub fn f.name(self: &Self) f.type {
                return self.(f.name);
            }
        }
    }
}
)";
    let p1 = h::parse_ast_for_fmt(src);
    let mut f1 = String::new();
    let _ = fbld::format_program(&p1.ast, src, 100, &mut f1);
    let p2 = h::parse_ast_for_fmt(&f1);
    let mut f2 = String::new();
    let _ = fbld::format_program(&p2.ast, &f1, 100, &mut f2);
    assert(f1.as_str() == f2.as_str(), "fmt is idempotent on generative extend");
    assert(f1.as_str().contains("inline for f in Reflect::fields_of::<User>()"), "inline for preserved");
    assert(f1.as_str().contains("pub fn f.name(self: &Self) f.type"), "fn f.name preserved");
    assert(f1.as_str().contains("return self.(f.name);"), "self.(f.name) preserved");
}

@test
fn m2_lsp_member_completions() {
    let src = M"(@attribute(targets = [Field])
struct Getter {}

struct User {
    @Getter
    id: i32,
    secret: i32,
}

extend User {
    inline for f in Reflect::fields_of::<User>() {
        if f.has_attr::<Getter>() {
            pub fn f.name(self: &Self) f.type {
                return self.(f.name);
            }
        }
    }
}

fn main() i32 {
    let u = User { id: 7, secret: 1 };
    return u.id();
}
)";
    let mut c = h::compile_ast(src, h::STAGE_TYPECHECK);
    assert(c.errors == 0, "LSP M2 sample compiles");
    let uidx = c.pkg.modules.len() - 1;
    let a = replace(&mut c.ast, ast::Ast::new(0));
    let _ = replace(c.pkg.modules[uidx].ast.get_mut(), a);
    // Find offset of `id` in `return u.id();`
    let needle = "return u.";
    let pos = src.find(needle);
    assert(pos >= 0, "found dot site");
    let dot_off = (pos as usize + needle.len()) as u32;
    let items = lfeat::complete_member(&c.pkg, uidx, dot_off);
    let mut saw_id_method = false;
    let mut saw_secret_method = false;
    for i in 0..items.len() {
        let it = items.at(i);
        if it.label.as_str() == "id" && it.kind == 2 {
            saw_id_method = true;
        }
        if it.label.as_str() == "secret" && it.kind == 2 {
            saw_secret_method = true;
        }
    }
    assert(saw_id_method, "LSP completes generated method 'id'");
    assert(!saw_secret_method, "LSP excludes filtered-out method 'secret'");
}
