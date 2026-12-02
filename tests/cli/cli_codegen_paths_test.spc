// Lowering and emission paths reached only by specific program shapes: long `else if` chains in C,
// cross-module struct-array const header includes, and same-named types in two modules sharing a
// default interface body. Each builds through the compiler.
import tests::cli_harness as cli;

@test
fn long_statement_else_if_chain_builds() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    // A 300-arm `else if` chain whose arms fall through and whose tests need statements first (the
    // inlined call) nests one region per arm past the renderer's nesting bound: the body takes the
    // flat goto layout and builds.
    let p = cli::proj_new();
    let mut src = String::from_str("fn f(x: i32) i32 {\n    let mut y = 0;\n    if g(x) == 0 { y = 1; }");
    for i in 1..300 {
        src.push_str(" else if g(x) == ");
        src.push_u64(i as u64);
        src.push_str(" { y = 2; }");
    }
    src.push_str("\n    return y;\n}\nfn g(x: i32) i32 { return x * 3; }\nfn main() i32 { return f(0) - 1; }\n");
    p.mkfile("main.spc", &src);
    assert(p.compile("main.spc").ok());
    assert(p.cc_build("").ok());
    assert_eq(p.run_bin(), 0);
}

// A constant that is an array of a module's own struct is declared `extern` in that module's
// prototype header. A module that calls into it includes that header, so the header must include
// the struct's type header: C rejects an array of an incomplete element type.
@test
fn struct_array_const_header_includes_its_element_type() {
    let p = cli::proj_new();
    p.mkfile(
        "a.spc",
        "struct S {\n    pub x: i32,\n}\nconst T: [S; 2] = [S { x: 1 }, S { x: 2 }];\n@noinline\npub fn get(i: usize) i32 {\n    return unsafe T[i].x;\n}\n",
    );
    p.mkfile("main.spc", "import a;\nfn main(args: Vector<str>) i32 {\n    return a::get(args.len()) - 2;\n}\n");
    assert(p.compile_flags_env("", "main.spc", "SC_UNITY_MAX=0").ok(), "emits C headers");
    assert(p.gen_has("a.h", "#include \"__sc_t/a__S.h\""), "the prototype header includes the element struct header");
    if cli::has_cc() {
        assert(p.cc_build("").ok(), "the C compiler accepts the array extern");
        assert_eq(p.run_bin(), 0);
    }
}

// A default interface body emits one copy per conforming type, named after the type: two modules that
// each conform a type of one name get two symbols, not one copy called with both types.
@test
fn default_bodies_of_same_named_types_in_two_modules_stay_apart() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/twice.spc",
        "pub interface Twice {\n    fn one(self: &Self) i32;\n    fn two(self: &Self) i32 {\n        return self.one() * 2;\n    }\n}\n",
    );
    p.mkfile(
        "src/a.spc",
        "import twice;\npub struct T {\n    pub n: i32,\n}\nextend T as twice::Twice {\n    pub fn one(self: &T) i32 {\n        return self.n + 1;\n    }\n}\npub fn run(n: i32) i32 {\n    let t = T { n: n };\n    return t.two();\n}\n",
    );
    p.mkfile(
        "src/b.spc",
        "import twice;\npub struct T {\n    pub n: i32,\n}\nextend T as twice::Twice {\n    pub fn one(self: &T) i32 {\n        return self.n + 10;\n    }\n}\npub fn run(n: i32) i32 {\n    let t = T { n: n };\n    return t.two();\n}\n",
    );
    p.mkfile(
        "src/main.spc",
        "import a;\nimport b;\nfn main() i32 {\n    if a::run(3) != 8 {\n        return 1;\n    }\n    if b::run(4) != 28 {\n        return 2;\n    }\n    return 0;\n}\n",
    );
    let r = cli::superc_in(p.dir(), "run");
    assert_eq(r.exit, 0);
}
