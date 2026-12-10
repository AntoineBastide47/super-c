// Canonical (document) formatter tests: goldens for spacing/indent/width breaking/comments/@fmt.skip,
// idempotence (fmt(fmt(x)) == fmt(x)) baked into every golden, and the semantic oracle: the emitted
// C of an ugly program and of its formatted form must be byte-identical.
import fmt::builder as fbld;
import ast::ast as *;
import tests::harness as h;
import tests::cli_harness as cli;
import module::loader as loader;
import string as cstring;

// Parse + format at `width`. Asserts the source parses (goldens are full programs).
fn fmt_of(src: str, width: i32) String {
    let pa = h::parse_ast_for_fmt(src);
    assert(pa.errors == 0, "golden source does not parse");
    let mut out = String::new();
    fbld::format_program(&pa.ast, src, width, &mut out);
    return out;
}

fn expect_fmt_w(src: str, want: str, width: i32) {
    let out = fmt_of(src, width);
    let got = out.as_str();
    assert(got == want, "formatted output mismatch");
    // Idempotence and parse preservation for every golden.
    assert(!h::parse_has_error(got), "formatted output does not parse");
    let again = fmt_of(got, width);
    let got2 = again.as_str();
    assert(got2 == got, "formatting is not idempotent");
}

fn expect_fmt(src: str, want: str) {
    expect_fmt_w(src, want, 120);
}

@test
fn golden_for_modifiers() {
    expect_fmt("fn f(){inline for i in 0..4{g(i);}}", "fn f() {\n    inline for i in 0..4 {\n        g(i);\n    }\n}\n");
    expect_fmt(
        "fn f(){parallel for i in 0..n(){g(i);}}",
        "fn f() {\n    parallel for i in 0..n() {\n        g(i);\n    }\n}\n",
    );
}

// Contract clauses print one condition per line after the signature or the loop header, and the
// body's brace on a line of its own.
@test
fn golden_contracts() {
    expect_fmt(
        "fn f(a: u32, m: u32) u32 requires m > 0, a < m ensures |r| r < m decreases a {\nwhile a < m invariant a <= m {}\nreturn a;\n}\n",
        "fn f(a: u32, m: u32) u32\n    requires m > 0\n    requires a < m\n    ensures |r| r < m\n    decreases a\n{\n    while a < m\n        invariant a <= m\n    {}\n    return a;\n}\n",
    ); // A loop's measure follows its invariants; an interface's method without a body ends its clauses
    // with the `;`.
    expect_fmt(
        "fn g(n: u32) {\nlet mut k = n;\nwhile k > 0 invariant k <= n decreases k { k -= 1; }\n}\ninterface I { fn h(self: &Self, x: u32) u32 requires x > 0 ensures |r| r < x; }\n",
        "fn g(n: u32) {\n    let mut k = n;\n    while k > 0\n        invariant k <= n\n        decreases k\n    {\n        k -= 1;\n    }\n}\ninterface I {\n    fn h(self: &Self, x: u32) u32\n        requires x > 0\n        ensures |r| r < x;\n}\n",
    );
    // Ghost fields keep their place among the fields, and a struct of only ghost fields keeps them.
    expect_fmt(
        "struct C invariant self.n as int == self.k { n: u32, ghost k: int, m: u8 }\nstruct G { ghost a: int }\n",
        "struct C\n    invariant self.n as int == self.k\n{\n    n: u32,\n    ghost k: int,\n    m: u8,\n}\nstruct G {\n    ghost a: int,\n}\n",
    );
    // A comment between two clauses keeps its place: after the clause on its line, or on a line of its own.
    expect_fmt(
        "fn f(a: u32) u32 requires a > 0 // why\n// the result\nensures |r| r < a {\nreturn a - 1;\n}\n",
        "fn f(a: u32) u32\n    requires a > 0 // why\n    // the result\n    ensures |r| r < a\n{\n    return a - 1;\n}\n",
    );
    // A static's invariants follow its value, one per line.
    expect_fmt(
        "static mut H: u32 = 3 invariant H > 1, H < 9;\n",
        "static mut H: u32 = 3\n    invariant H > 1\n    invariant H < 9;\n",
    );
    // A `panics if` is a clause of its own.
    expect_fmt(
        "fn at(xs: []u32, i: usize) u32 requires xs.len() > 0 panics if i >= xs.len() { return xs[i]; }\n",
        "fn at(xs: []u32, i: usize) u32\n    requires xs.len() > 0\n    panics if i >= xs.len()\n{\n    return xs[i];\n}\n",
    );
    // A lemma proved by evaluation: its empty body follows its clauses.
    expect_fmt(
        "@prove_exhaustive\nfn inv(x: u8) requires x < 4 ensures T[x as usize] < 4 {}\n",
        "@prove_exhaustive\nfn inv(x: u8)\n    requires x < 4\n    ensures T[x as usize] < 4\n{}\n",
    );
    // A constant-time function keeps its attribute.
    expect_fmt(
        "@constant_time fn f(a: Secret<u32>) Secret<u32> { return a; }\n",
        "@constant_time\nfn f(a: Secret<u32>) Secret<u32> {\n    return a;\n}\n",
    );
    // Ghost code: a spec function, a lemma and an `assert .. by`.
    expect_fmt(
        "pub spec fn s(n: nat) int decreases n { return n; }\nlemma l(n: nat) ensures s(n) >= 0 { assert s(n) == n by { }; }\n",
        "pub spec fn s(n: nat) int\n    decreases n\n{\n    return n;\n}\nlemma l(n: nat)\n    ensures s(n) >= 0\n{\n    assert s(n) == n by {};\n}\n",
    );
    // A trusted spec function without a body, quantifiers (a block on one line when it fits, else
    // its condition on a line of its own), `==>` (right associative), `old` and ghost statements.
    expect_fmt(
        "@trusted\nspec fn ax(x: int) int ensures |r| r > x;\nfn f(xs: []u32, v: &mut Vector<u32>) u32 requires   forall i in 0..xs.len() {xs[i] > 0} ensures |r| exists i in 0..=xs.len()-1 { xs[i]==r } ensures v.len() == old(v.len()) && (xs.len() > 1 ==> (xs[0] > 0 ==> true)) {\nghost let mut seen: int = 0;\nghost seen = seen + 1;\nfor i in 0..xs.len() invariant forall k in 0..i { xs[k] > 0 } {}\nreturn xs[0];\n}\nfn g(xs: []u32, ys: []u32) bool requires forall i in 0..xs.len() { xs[i] > 0 && ys[i] > 0 && xs[i] + ys[i] < 1000000 && xs[i] * 2 < ys[i] * 3 + 77777 } { return true; }\n",
        "@trusted\nspec fn ax(x: int) int\n    ensures |r| r > x;\nfn f(xs: []u32, v: &mut Vector<u32>) u32\n    requires forall i in 0..xs.len() { xs[i] > 0 }\n    ensures |r| exists i in 0..=xs.len() - 1 { xs[i] == r }\n    ensures v.len() == old(v.len()) && (xs.len() > 1 ==> xs[0] > 0 ==> true)\n{\n    ghost let mut seen: int = 0;\n    ghost seen = seen + 1;\n    for i in 0..xs.len()\n        invariant forall k in 0..i { xs[k] > 0 }\n    {}\n    return xs[0];\n}\nfn g(xs: []u32, ys: []u32) bool\n    requires forall i in 0..xs.len() {\n        xs[i] > 0 && ys[i] > 0 && xs[i] + ys[i] < 1000000 && xs[i] * 2 < ys[i] * 3 + 77777\n    }\n{\n    return true;\n}\n",
    );
    // A struct's invariants: clauses between its name and its fields, as a function's.
    expect_fmt(
        "pub struct B<T> invariant self.n <= self.c, self.c < 9 {n: u32, c: u32, x: T}\nstruct E invariant self.a > 0 {a: u8}\n",
        "pub struct B<T>\n    invariant self.n <= self.c\n    invariant self.c < 9\n{\n    n: u32,\n    c: u32,\n    x: T,\n}\nstruct E\n    invariant self.a > 0\n{\n    a: u8,\n}\n",
    );
    // A `==>` whose left operand is another keeps its parentheses.
    expect_fmt(
        "fn h(a: bool, b: bool) bool { return (a ==> b) ==> a; }\n",
        "fn h(a: bool, b: bool) bool {\n    return (a ==> b) ==> a;\n}\n",
    );
    // Pattern types, `as?`, and the `..` of a payload pattern, which stays `..`.
    expect_fmt(
        "fn f(x: u32   is 1..,s: S is Rect{..}, o: Option<u32> is Some( _ ), c: S is S::C(..)) u8 is -5..=-1 {\n    let y = x as?   u32 is 2..;\n    return switch s { Rect { w, .. } => 1, C(..) => 2, _ => 3 };\n}\n",
        "fn f(x: u32 is 1.., s: S is Rect { .. }, o: Option<u32> is Some(_), c: S is S::C(..)) u8 is -5..=-1 {\n    let y = x as? u32 is 2..;\n    return switch s {\n        Rect { w: w, .. } => 1,\n        C(..) => 2,\n        _ => 3,\n    };\n}\n",
    );
}

@test
fn golden_visibility_levels() {
    expect_fmt(
        "pub(package)   struct S{pub a:i32,pub(module) b:i32,c:i32}\npub(module) fn f(){}\nextend S{pub(package) fn g(self:&Self)i32{return self.a;}}\n",
        "pub(package) struct S {\n    pub a: i32,\n    pub(module) b: i32,\n    c: i32,\n}\npub(module) fn f() {}\nextend S {\n    pub(package) fn g(self: &Self) i32 {\n        return self.a;\n    }\n}\n",
    );
}

@test
fn golden_reflect() {
    // `@reflect` prints as attribute trivia at type AND field positions, verbatim.
    expect_fmt(
        "@reflect(entity)\nstruct P {\n    @reflect(render, max = 100)\n    x: i32,\n}\n",
        "@reflect(entity)\nstruct P {\n    @reflect(render, max = 100)\n    x: i32,\n}\n",
    );
}

// A const parameter's default keeps the form of a const argument: a literal, or a braced expression
// whose braces it needs to parse again.
@test
fn golden_const_defaults() {
    expect_fmt(
        "struct S<const N: usize = 3, const M: usize = { N+1 }> {x:[u8;N],}\n",
        "struct S<const N: usize = 3, const M: usize = {N + 1}> {\n    x: [u8; N],\n}\n",
    );
}

// A constant-expression attribute argument prints as an expression, the rest of the attribute line
// verbatim; an `@fmt.skip` declaration keeps its argument text.
@test
fn golden_attribute_expression() {
    expect_fmt(
        "const N: u32 = 8;\n@inline @align(  N*2 )\nstruct P{x:i32,}\n@fmt.skip\n@align(N*2)\nstruct Q{x:i32,}\n",
        "const N: u32 = 8;\n@inline @align(N * 2)\nstruct P {\n    x: i32,\n}\n@fmt.skip\n@align(N*2)\nstruct Q{x:i32,}\n",
    );
    expect_fmt("@align(16)\nstruct P{x:i32,}\n", "@align(16)\nstruct P {\n    x: i32,\n}\n");
    // Both spellings of a C-facing attribute print as written.
    expect_fmt(
        "@cold\n@inline\nfn f(){}\nconst N: u32 = 8;\n@align(  N*2 )\nstruct P{x:i32,}\n",
        "@cold\n@inline\nfn f() {}\nconst N: u32 = 8;\n@align(N * 2)\nstruct P {\n    x: i32,\n}\n",
    );
}

@test
fn golden_derive() {
    // `@derive` prints as attribute trivia, verbatim; the synthesized extends never reach the
    // formatter's AST.
    expect_fmt("@derive(Format,Hash)\nstruct P{x:i32,}", "@derive(Format,Hash)\nstruct P {\n    x: i32,\n}\n");
}

// A braced const-generic argument keeps its braces whatever expression it holds: `F<E::A>` and
// `F<K>` would read as types.
@test
fn golden_braced_const_arguments() {
    expect_fmt(
        "fn f() F<{E::A}, {K}> { return g::<{E::B}, {K}, {-K}>(); }",
        "fn f() F<{E::A}, {K}> {\n    return g::<{E::B}, {K}, {-K}>();\n}\n",
    );
}

// A qualified constant of a written instance reads bare in a type argument, and each spelling prints as
// written: bare stays bare, braced keeps its braces.
@test
fn golden_bare_instance_constant_arguments() {
    expect_fmt(
        "fn f() F<W::<u8>::K, {W::<i32>::K}> { return g::<W::<u8>::K, { W::<u16>::K }>(); }",
        "fn f() F<W::<u8>::K, {W::<i32>::K}> {\n    return g::<W::<u8>::K, {W::<u16>::K}>();\n}\n",
    );
}

@test
fn golden_brace_in_member_comment() {
    // A leading member comment containing `{` must survive: the block-opener scan skips comments.
    expect_fmt(
        "extend P {\n    // a `{}` example\n    fn f(self: &Self) i32 {\n        return 1;\n    }\n}\n",
        "extend P {\n    // a `{}` example\n    fn f(self: &Self) i32 {\n        return 1;\n    }\n}\n",
    );
}

@test
fn golden_struct_lifetimes() {
    // Every struct form keeps its lifetime parameters: unit, tuple and braced.
    expect_fmt(
        "struct U<'a>;\nstruct T<'a>(&'a i32);\nstruct B<'a> {\n    r: &'a i32,\n}\n",
        "struct U<'a>;\nstruct T<'a>(&'a i32);\nstruct B<'a> {\n    r: &'a i32,\n}\n",
    );
}

@test
fn golden_unsafe_fn() {
    expect_fmt(
        "pub unsafe fn f(p:*const i32)i32{return unsafe *p;}",
        "pub unsafe fn f(p: *const i32) i32 {\n    return unsafe *p;\n}\n",
    );
}

// `unsafe extend`: the CONFORMANCE is what is unsafe, so the marker sits on the extend rather than on any
// item inside it. Printing it back is what keeps a marked conformance from being silently laundered into an
// unmarked one by a format pass.
@test
fn golden_unsafe_extend() {
    expect_fmt("unsafe extend<T>Box<T>as Sync{}", "unsafe extend<T> Box<T> as Sync {}\n");
}

// An extend that declares only lifetimes prints them: dropping `<'a>` leaves `Lexer<'a>` naming an
// undeclared lifetime.
@test
fn golden_extend_lifetimes() {
    expect_fmt("struct L<'a>{s:&'a u8}\nextend<'a>L<'a>{}", "struct L<'a> {\n    s: &'a u8,\n}\nextend<'a> L<'a> {}\n");
}

// A turbofish struct literal takes postfix operators. In a paren-free condition a struct literal
// outside every delimiter keeps its parentheses: the condition grammar reads its `{` as the body.
@test
fn golden_struct_literal_postfix_and_conditions() {
    expect_fmt(
        "fn f()i32{let a=G::<i32>{v:1}.v;let b=m::H{a:[1,2]}.a[1];let c=G::<i32>{v:2}.get();return a+b+c;}",
        "fn f() i32 {\n    let a = G::<i32> { v: 1 }.v;\n    let b = m::H { a: [1, 2] }.a[1];\n    let c = G::<i32> { v: 2 }.get();\n    return a + b + c;\n}\n",
    );
    expect_fmt(
        "fn f(){if (G::<i32>{v:2}).v==2&&g([S{a:1}][0].a){}while (S{a:1}).a>0{}for i in 0..(S{a:2}).a{}switch (S{a:1}).a{_=>{},}if let Some(x)=(S{a:1}).o{}}",
        "fn f() {\n    if (G::<i32> { v: 2 }).v == 2 && g([S { a: 1 }][0].a) {}\n    while (S { a: 1 }).a > 0 {}\n    for i in 0..(S { a: 2 }).a {}\n    switch (S { a: 1 }).a {\n        _ => {},\n    }\n    if let Some(x) = (S { a: 1 }).o {}\n}\n",
    );
}

// A turbofish keeps its place in a struct literal path: after the enum of a variant, or after the
// last segment.
@test
fn golden_struct_literal_turbofish_place() {
    expect_fmt(
        "fn f(){let a=Q::<i16>::V{a:1};let b=m::Q::<i16>::V{a:1};let c=m::P::<u8>{a:1};}",
        "fn f() {\n    let a = Q::<i16>::V { a: 1 };\n    let b = m::Q::<i16>::V { a: 1 };\n    let c = m::P::<u8> { a: 1 };\n}\n",
    );
}

// A method call keeps its turbofish after the method name, as a path keeps it after the function.
@test
fn golden_method_call_turbofish() {
    expect_fmt(
        "fn f(x:X,w:W)i32{let a=x.gen::<u8,{N+1}>(3);return w.a.b::<'static,Vector<i32>>().c+X::g::<u8>(&x)+a;}",
        "fn f(x: X, w: W) i32 {\n    let a = x.gen::<u8, {N + 1}>(3);\n    return w.a.b::<'static, Vector<i32>>().c + X::g::<u8>(&x) + a;\n}\n",
    );
}

// A block `defer` ends its statement: a `;` after the block would not parse.
@test
fn golden_defer_block() {
    expect_fmt("fn f(){defer{g();}defer g();}", "fn f() {\n    defer {\n        g();\n    }\n    defer g();\n}\n");
}

@test
fn golden_param_groups() {
    // A `a, b: T` group (shared ty node) round-trips as written; separately-typed params never merge,
    // even when the types read the same: the formatter preserves the author's form both ways.
    expect_fmt(
        "fn f(a,b:*const void,n:usize)i32{return 0;}",
        "fn f(a, b: *const void, n: usize) i32 {\n    return 0;\n}\n",
    );
    expect_fmt("fn g(x:i32,a,mut b,c:f32,y:f32){}", "fn g(x: i32, a, mut b, c: f32, y: f32) {}\n");
    expect_fmt("fn h(a:f32,b:f32){}", "fn h(a: f32, b: f32) {}\n");
}

@test
fn golden_spacing() {
    expect_fmt(
        "fn t(){let v:Vector<i32> =Vector::<i32>::new();}",
        "fn t() {\n    let v: Vector<i32> = Vector::<i32>::new();\n}\n",
    );
    expect_fmt(
        "fn t(a:i32,b:i32,c:i32,d:i32)i32{if a<b&&c>d{return -1;}return 0;}",
        "fn t(a: i32, b: i32, c: i32, d: i32) i32 {\n    if a < b && c > d {\n        return -1;\n    }\n    return 0;\n}\n",
    );
    expect_fmt(
        "struct V{p:*mut i32}extend V{fn at(self:&V,index:usize)&i32{return &unsafe self.p[index];}}",
        "struct V {\n    p: *mut i32,\n}\nextend V {\n    fn at(self: &V, index: usize) &i32 {\n        return &unsafe self.p[index];\n    }\n}\n",
    );
    expect_fmt(
        "fn t(cap:usize)usize{return (cap*sizeof(i64))as usize;}",
        "fn t(cap: usize) usize {\n    return (cap * sizeof(i64)) as usize;\n}\n",
    );
    expect_fmt("fn f(x:i32)(u64,usize){return (0,0);}", "fn f(x: i32) (u64, usize) {\n    return (0, 0);\n}\n");
}

@test
fn golden_parens() {
    // The parser drops parentheses; precedence re-inserts exactly the needed ones.
    expect_fmt(
        "fn t(a:i32,b:i32,c:i32)i32{return (a+b)*c;}",
        "fn t(a: i32, b: i32, c: i32) i32 {\n    return (a + b) * c;\n}\n",
    );
    expect_fmt(
        "fn t(a:i32,b:i32,c:i32)i32{return a+b*c;}",
        "fn t(a: i32, b: i32, c: i32) i32 {\n    return a + b * c;\n}\n",
    );
    expect_fmt("fn t(p:*mut i32)i32{return (*p)+1;}", "fn t(p: *mut i32) i32 {\n    return *p + 1;\n}\n");
}

@test
fn golden_width_break() {
    // A call that does not fit breaks with one argument per line and a trailing comma.
    expect_fmt_w(
        "fn t(){takes_many(first_argument,second_argument,third_argument);}",
        "fn t() {\n    takes_many(\n        first_argument,\n        second_argument,\n        third_argument,\n    );\n}\n",
        40,
    );
    // The same call at a comfortable width stays flat.
    expect_fmt_w(
        "fn t(){takes_many(first_argument,second_argument,third_argument);}",
        "fn t() {\n    takes_many(first_argument, second_argument, third_argument);\n}\n",
        120,
    );
}

@test
fn golden_comments() {
    expect_fmt(
        "// lead\nfn t(){let x=1;// tail\nlet y=2;}",
        "// lead\nfn t() {\n    let x = 1; // tail\n    let y = 2;\n}\n",
    );
    expect_fmt("/// doc line\nfn f(){}", "/// doc line\nfn f() {}\n");
    expect_fmt("fn f(){\n// dangling\n}", "fn f() {\n    // dangling\n}\n");
    expect_fmt("fn f(){let a=1;\n\n\n\nlet b=2;}", "fn f() {\n    let a = 1;\n\n    let b = 2;\n}\n");
}

// A comment inside an EXPRESSION list (struct literal, call arguments, array, tuple) has only one shape
// that works: the list broken, one element per line; printed flat, a line comment would swallow the rest
// of the line including the closing delimiter. Before this, such comments had nowhere to go and the
// whole-file comment count refused to write the file at all. A list with no comment must still print flat.
@test
fn golden_comments_in_expression_lists() {
    expect_fmt(
        "struct W{pub a:i32,pub b:i32}\nfn f()W{return W{a:1,// why\nb:2};}",
        "struct W {\n    pub a: i32,\n    pub b: i32,\n}\nfn f() W {\n    return W {\n        a: 1, // why\n        b: 2,\n    };\n}\n",
    );
    expect_fmt(
        "fn g(a:i32,b:i32)i32{return a;}\nfn f()i32{return g(1,\n// lead\n2);}",
        "fn g(a: i32, b: i32) i32 {\n    return a;\n}\nfn f() i32 {\n    return g(\n        1,\n        // lead\n        2,\n    );\n}\n",
    );
    expect_fmt(
        "fn f()i32{let a=[1,2,// tail\n];return a[0];}",
        "fn f() i32 {\n    let a = [\n        1,\n        2, // tail\n    ];\n    return a[0];\n}\n",
    );
    // No comment: the flat shape is unchanged.
    expect_fmt(
        "struct W{pub a:i32}\nfn f()W{return W{a:1};}",
        "struct W {\n    pub a: i32,\n}\nfn f() W {\n    return W { a: 1 };\n}\n",
    );
}

// `select` prints from the pieces the parser kept, not from the source text: the `.recv()`/`.send(v)`/
// `timeout(d)` call is taken apart at parse time, so the formatter has to put it back. Arms are one per
// line with no separator (unlike `switch`), and a comment between them lands where it was written.
@test
fn golden_select() {
    expect_fmt(
        "fn f(rx:i32,tx:i32){select{v=rx.recv()=>{}\n// why\ntx.send(1)=>{}\ndefault=>{}}}",
        "fn f(rx: i32, tx: i32) {\n    select {\n        v = rx.recv() => {}\n        // why\n        tx.send(1) => {}\n        default => {}\n    }\n}\n",
    );
    expect_fmt(
        "fn f(rx:i32){select{  v = rx . recv ( )   => { let a=1; }\n  timeout( 5 )=>{} }}",
        "fn f(rx: i32) {\n    select {\n        v = rx.recv() => {\n            let a = 1;\n        }\n        timeout(5) => {}\n    }\n}\n",
    );
}

// A closure spells its params either way (`fn(x: i32) {}` / `|x: i32| {}`) but only the `fn` form has a
// return-type slot, so normalising everything to `||` DELETED a declared return type: the formatter
// rewrote working source into source that does not compile. A closure that declares one keeps the `fn`
// spelling; one that does not still normalises.
@test
fn golden_closure_return_type() {
    expect_fmt(
        "fn f()i64{let g=fn()i64{return 7;};return g();}",
        "fn f() i64 {\n    let g = fn() i64 {\n        return 7;\n    };\n    return g();\n}\n",
    );
    expect_fmt(
        "fn f(){let g=fn(x:i64,y:i64)i64{return x+y;};g(1,2);}",
        "fn f() {\n    let g = fn(x: i64, y: i64) i64 {\n        return x + y;\n    };\n    g(1, 2);\n}\n",
    );
    expect_fmt("fn f(){let g=fn(x:i64){};g(1);}", "fn f() {\n    let g = |x: i64| {};\n    g(1);\n}\n");
}

@test
fn golden_fmt_skip() {
    expect_fmt(
        "@fmt.skip\nfn weird(  a:i32 )i32{ return   a; }\nfn n(a:i32)i32{return a;}",
        "@fmt.skip\nfn weird(  a:i32 )i32{ return   a; }\nfn n(a: i32) i32 {\n    return a;\n}\n",
    );
    // Comments inside a skipped item print with its text and count as printed; a comment marker
    // inside a string literal is not a comment.
    let src = "// head\n@fmt.skip\nfn weird(  a:i32 )i32{\n    // inner\n    let s = \"// no\"; return   a; /* tail */ }\n";
    expect_fmt(src, src);
    let pa = h::parse_ast_for_fmt(src);
    let mut out = String::new();
    assert_eq(fbld::format_program(&pa.ast, src, 120, &mut out), 3);
}

@test
fn emitted_c_identical() {
    let ugly = "struct Pair{pub a:i32,pub b:i32}\nextend Pair{fn sum(self:&Self)i32{return self.a+self.b;}}\nfn main()i32{\nlet p=Pair{a:1,b:2,};\nlet mut t=0;\nfor i in 0..10{t=t+p.sum()*i;}\nreturn t&0;\n}";
    let f = fmt_of(ugly, 120);
    let c1 = h::compile_c(ugly);
    let c2 = h::compile_c(&f);
    assert(c1.ok(), "ugly variant does not compile");
    assert(c2.ok(), "formatted variant does not compile");
    assert(unsafe cstring::strcmp(c1.code, c2.code) == 0, "emitted C differs between ugly and formatted variants");
}

@test
fn golden_const_fn() {
    expect_fmt("pub   const   fn sq(a:i32)i32{return a*a;}", "pub const fn sq(a: i32) i32 {\n    return a * a;\n}\n");
    expect_fmt(
        "extend Pt{const fn zero()Pt{return Pt{x:0,y:0};}}\nstruct Pt{x:i32,y:i32}",
        "extend Pt {\n    const fn zero() Pt {\n        return Pt { x: 0, y: 0 };\n    }\n}\nstruct Pt {\n    x: i32,\n    y: i32,\n}\n",
    );
}

@test
fn golden_lifetimes() {
    // Lifetime params print merged back into the one `<...>`, lifetimes first; `&'a T` keeps its
    // annotation and `&'a mut T` keeps lifetime-before-mut. (The formatter must round-trip this
    // BEFORE any src/std source uses it: otherwise fmt would silently delete annotations.)
    expect_fmt("struct Ref<'a>{pub p:&'a i32}", "struct Ref<'a> {\n    pub p: &'a i32,\n}\n");
    expect_fmt("fn borrow<'a>(x:&'a i32)&'a i32{return x;}", "fn borrow<'a>(x: &'a i32) &'a i32 {\n    return x;\n}\n");
    expect_fmt("fn m<'a>(x:&'a mut i32){*x=1;}", "fn m<'a>(x: &'a mut i32) {\n    *x = 1;\n}\n");
    expect_fmt(
        "fn two<'a,'b:'a,T>(x:&'a T,y:&'b T)&'a T where T:'a{return x;}",
        "fn two<'a, 'b: 'a, T>(x: &'a T, y: &'b T) &'a T where T: 'a {\n    return x;\n}\n",
    );
    // higher-ranked bound: the `for<..>` prefix must survive, or fmt would silently drop the ranking.
    expect_fmt(
        "fn apply<F:for<'a>fn(&'a i32)i32>(f:F,x:&i32)i32{return f(x);}",
        "fn apply<F: for<'a> fn(&'a i32) i32>(f: F, x: &i32) i32 {\n    return f(x);\n}\n",
    );
    // A lifetime-parameterised associated type (GAT).
    expect_fmt("interface Lend{type Item<'a>;}", "interface Lend {\n    type Item<'a>;\n}\n");
    // Slice lifetime sugar keeps lifetime-before-mut, as `&'a mut T` does.
    expect_fmt(
        "fn s<'a>(x:[]'a u8,y:[]'a mut u8)[]'static str<'static>{return NAMES;}",
        "fn s<'a>(x: []'a u8, y: []'a mut u8) []'static str<'static> {\n    return NAMES;\n}\n",
    );
}

// `&dyn T` / `&mut dyn T` fold the borrow into the dyn node as its qualifier, so the printer must
// restore the `&` (with `mut`); a bare `dyn T` (as under `Box<dyn T>`) carries no borrow. Dropping
// the `&` would silently change `&dyn A` into an owned `dyn A`.
// Tuple-struct members are bare TYPE nodes, not NODE_FIELD; the printer must render each type
// directly. Reading them as fields spelled garbage (a mis-cast node id).
@test
fn golden_tuple_struct() {
    expect_fmt("struct Rgb(i32,i32,i32);", "struct Rgb(i32, i32, i32);\n");
    expect_fmt("pub struct Boxed<T>(T);", "pub struct Boxed<T>(T);\n");
}

@test
fn golden_dyn_reference() {
    expect_fmt(
        "interface A{fn f(self:&Self)i32;}\nfn s(v:&dyn A)i32{return v.f();}\nfn m(v:&mut dyn A)i32{return v.f();}\nfn b(v:Box<dyn A>)i32{return v.f();}",
        "interface A {\n    fn f(self: &Self) i32;\n}\nfn s(v: &dyn A) i32 {\n    return v.f();\n}\nfn m(v: &mut dyn A) i32 {\n    return v.f();\n}\nfn b(v: Box<dyn A>) i32 {\n    return v.f();\n}\n",
    );
}

// A `mut` binding inside a pattern is semantics, not style: the printer works from the pattern's
// span, and a span that started at the identifier silently REWROTE `Some(mut x)` to `Some(x)`:
// formatting then changed what the program means.
@test
fn golden_pattern_mut_binding() {
    expect_fmt(
        "fn f(o: i32) i32 { switch o { 1 => { return 1; }, _ => { return 0; }, } }\nenum O { N, S(i32), }\nfn g(o: O) i32 { return switch o { S(mut x) => { x = x + 1; x }, N => { 0 }, }; }",
        "fn f(o: i32) i32 {\n    switch o {\n        1 => {\n            return 1;\n        },\n        _ => {\n            return 0;\n        },\n    }\n}\nenum O {\n    N,\n    S(i32),\n}\nfn g(o: O) i32 {\n    return switch o {\n        S(mut x) => {\n            x = x + 1;\n            x\n        },\n        N => {\n            0\n        },\n    };\n}\n",
    );
}

// Inline assembly: the operand list (outputs, inputs, clobbers) is passed through verbatim, each
// section separated by a colon; empty sections keep their colons. Covers the asm-operand formatter.
@test
fn asm_statement_formatting() {
    // Inline assembly operands (outputs, inputs, clobbers) pass through verbatim, colon-separated;
    // empty sections keep their colons. Canonical form is stable and covers the asm-operand formatter.
    let SRC: str = "fn add_one(x: i32) i32 {\n    let mut out: i32 = 0;\n    asm(\"addl $1, %0\" : \"=r\"(out) : \"r\"(x));\n    return out;\n}\nfn barrier() {\n    asm(\"\" :  :  : \"memory\");\n}\n";
    expect_fmt(SRC, SRC);
}

// `if let` / `while let` parse to a match (in a synthesized loop for `while let`); the formatter prints the
// written form, including labels, else chains and the expression position, never the desugared switch.
@test
fn golden_if_let_while_let() {
    expect_fmt(
        "fn f(o:Option<i32>){'a: while   let Some(x)=g(){ // n\nh(x);}\nwhile let Some(y) = g() { h(y); }\nif let Some(y)=o{h(y);}else if let None=o{h(0);}else{h(1);}\nlet w=if let Some(q)=o{q}else{0};\nif c(){h(2);}else if let Some(z)=o{h(z);}\n}",
        "fn f(o: Option<i32>) {\n    'a: while let Some(x) = g() {\n        // n\n        h(x);\n    }\n    while let Some(y) = g() {\n        h(y);\n    }\n    if let Some(y) = o {\n        h(y);\n    } else if let None = o {\n        h(0);\n    } else {\n        h(1);\n    }\n    let w = if let Some(q) = o {\n        q\n    } else {\n        0\n    };\n    if c() {\n        h(2);\n    } else if let Some(z) = o {\n        h(z);\n    }\n}\n",
    );
}

// Vector and mask types are generic type paths: the canonical form changes nothing.
@test
fn golden_vectors() {
    expect_fmt(
        "fn f(v: Simd<f32, 4>, m: Mask<4>) f32x4 {\n    let w: f32x4 = [v[0], v[1], 2.0, 3.0];\n    let n = !m & Mask::<4>::splat(true);\n    return w;\n}\n",
        "fn f(v: Simd<f32, 4>, m: Mask<4>) f32x4 {\n    let w: f32x4 = [v[0], v[1], 2.0, 3.0];\n    let n = !m & Mask::<4>::splat(true);\n    return w;\n}\n",
    );
}

@test
fn golden_if_expression_as_range_bound() {
    // The parentheses stay: `a..if c { x } else { y }` would read as a range ending at `if` with a body.
    expect_fmt(
        "fn f(a:usize,b:usize){for i in a..(if b>2{b}else{2}){g(i);}let x=(if b>2{b}else{2})..a;}",
        "fn f(a: usize, b: usize) {\n    for i in a..(if b > 2 {\n        b\n    } else {\n        2\n    }) {\n        g(i);\n    }\n    let x = (if b > 2 {\n        b\n    } else {\n        2\n    })..a;\n}\n",
    );
}

@test
fn golden_range_bounds_the_parser_refuses() {
    // `loop` and a leading `[` cannot start a range end either: the parentheses stay.
    expect_fmt(
        "fn f(a:usize,b:usize){let r=a..(loop{break b;});let s=a..([1,2][0]);}",
        "fn f(a: usize, b: usize) {\n    let r = a..(loop{break b;});\n    let s = a..([1, 2][0]);\n}\n",
    );
}

@test
fn golden_range_bound_starting_with_an_if() {
    // The bound is parenthesized as a whole when its first token is the `if`: a call or an operator after it.
    expect_fmt(
        "fn f(a:usize,b:usize){let r=a..(if b>2{b}else{2}).len();let s=a..(if b>2{b}else{2})+1;}",
        "fn f(a: usize, b: usize) {\n    let r = a..(if b > 2 {\n        b\n    } else {\n        2\n    }.len());\n    let s = a..(if b > 2 {\n        b\n    } else {\n        2\n    } + 1);\n}\n",
    );
}

// The newer forms print as written: a statement `switch` without `;`, a value block's last expression
// without `;` (its value), `return (a, b);` and `return a, b;`, and a statement block's last expression
// with its `;`. A file of comments only prints them from its first column.
@test
fn golden_newer_forms() {
    expect_fmt(
        "enum E { A, B }\nfn f(e: E) (i32, i32) {\n    let v = if true { 1 } else { 2 };\n    switch e { A => { v; }, B => {}, }\n    let k = { let q = 3; q };\n    if v > k { return v,k; }\n    return (v, k);\n}\n",
        "enum E {\n    A,\n    B,\n}\nfn f(e: E) (i32, i32) {\n    let v = if true {\n        1\n    } else {\n        2\n    };\n    switch e {\n        A => {\n            v;\n        },\n        B => {},\n    }\n    let k = {\n        let q = 3;\n        q\n    };\n    if v > k {\n        return v, k;\n    }\n    return (v, k);\n}\n",
    );
    expect_fmt("// a\n\n// b\n", "// a\n\n// b\n");
    expect_fmt(
        "pub struct Ptrs<T> {\n    inline for f in Reflect::fields_of::<T>() {\n        // col ptr\n        @owned\n        pub f.name: *mut f.type,\n    }\n}\n",
        "pub struct Ptrs<T> {\n    inline for f in Reflect::fields_of::<T>() {\n        // col ptr\n        @owned\n        pub f.name: *mut f.type,\n    }\n}\n",
    );
}

// `fmt -s` removes the turbofish lists and `let` annotations a body does not need, and keeps each one
// whose removal changes a type: the annotation that types a literal, the turbofish of a literal
// argument. The program means the same after it.
@test
fn simplify_removes_what_bodies_do_not_need() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "fn id<T>(x: T) T {\n    return x;\n}\nfn main() i32 {\n    let mut v: Vector<u8> = Vector::<u8>::new();\n    let x: u8 = 3;\n    v.push(x);\n    let n: usize = v.len();\n    let s = id::<u8>(x);\n    let t = id::<u16>(5);\n    let o: Option<i32> = Option::<i32>::None;\n    let q: i32 = 9;\n    return n as i32 + s as i32 + t as i32 + o.unwrap_or(0) + q - 18;\n}\n",
    );
    let mut mp = String::from_str(p.dir());
    mp.push_str("/main.spc");
    let mut args = String::from_str("fmt -s \"");
    args.push_str(&mp);
    args.push_str("\"");
    assert(p.run_raw(&args).ok());
    let got = loader::read_file(&mp).unwrap();
    assert(
        got.as_str() == "fn id<T>(x: T) T {\n    return x;\n}\nfn main() i32 {\n    let mut v = Vector::new();\n    let x: u8 = 3;\n    v.push(x);\n    let n = v.len();\n    let s = id(x);\n    let t = id::<u16>(5);\n    let o = Option::None;\n    let q = 9;\n    return n as i32 + s as i32 + t as i32 + o.unwrap_or(0) + q - 18;\n}\n",
        "fmt -s keeps exactly what fixes a type",
    );
    assert(p.compile("main.spc").ok());
}
