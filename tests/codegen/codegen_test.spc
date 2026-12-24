// Codegen coverage driven in-process through tests::harness: the C shapes that are a contract (plain
// single-file names, pointer spellings, attributes, includes, exports) by substring, everything else by
// the behavior of a built program.
import tests::harness as h;

const BROAD: str = "struct Point { pub x: i32, }\nextend Point { fn get(self: &Point) i32 { return self.x; } }\n@noinline\nfn add(a: i32, b: i32) i32 { return a + b; }\nfn main() i32 {\n  let p: Point = Point { x: 1, };\n  let y: i32 = p.get();\n  let z: i32 = add(1, 2);\n  if (true) { let w: i32 = 0; }\n  while (false) { }\n  return y + z;\n}\n";

const CONTROL: str = "fn classify(c: u8) i32 { return switch c { 0 => 1, n => 2, _ => 0, }; }\nfn sum(xs: [i32; 3]) i32 {\n  let mut total: i32 = 0;\n  for x in xs { total = total + x; }\n  return total;\n}\n";

const RANGES: str = "fn f() i32 {\n  let mut s: i32 = 0;\n  for i in 0..10 { s = s + i; }\n  for i in 1..=5 { s = s + i; }\n  for i in ..4 { s = s + 1; }\n  for i in 100.. { if i >= 103 { break; } s = s + i; }\n  while s < 0 { s = s + 1; }\n  return s;\n}\nfn main() i32 { return f() - 367; }\n";

const SWITCH_RANGES: str = "fn classify(n: i32) i32 {\n  return switch n {\n    10..20 => 1,\n    20..=30 => 2,\n    ..5 => 3,\n    99.. => 4,\n    _ => 0,\n  };\n}\n";

const REFS: str = "struct P { pub x: i32, }\nfn reads(r: &P) i32 { return r.x; }\nfn writes(w: &mut P) { w.x = 1; }\nfn raw_c(pc: *const i32) i32 { return unsafe *pc; }\nfn raw_m(pm: *mut i32) { unsafe *pm = 1; }\n";

const STR: str = "fn f(s: str) usize { return s.len(); }\nfn main() i32 { let g: str = \"hi\"; return f(g) as i32; }\n";

// The streaming backend reconstructs structured C (if/else, native switch, while) from Core IR and
// forwards return slots, instead of the raw block/goto CFG. These assertions pin the readable shape.
const STRUCT: str = "@noinline\nfn f(n: i32) i32 { if n > 0 { return 1; } return 0; }\n@noinline\nfn g(n: i32) i32 { let mut s: i32 = 0; let mut i: i32 = 0; while i < n { s = s + i; i = i + 1; } return s; }\nfn main() i32 { return f(1) + g(3) - 4; }\n";

// These pin the structured SHAPES the backend produces, plus behavior. (The whole-program goto
// reduction is measured separately.)
const SUGAR: str = "struct S { pub n: i32 }\nextend S { fn bump(self: &mut S, v: i32) { self.n = self.n + v; } }\nfn sugar(s: S, v: i32) S { let mut r = s; r.bump(v); return r; }\nfn main() i32 { let a = sugar(S { n: 1 }, 2); return a.n - 3; }\n";
const ENUM_SRC: str = "enum C { Red, Green, Blue }\n@noinline\nfn f(c: C) i32 { return switch c { Red => 1, Green => 2, Blue => 3, }; }\nfn main() i32 { return f(C::Green) - 2; }\n";
const EARLY_SRC: str = "@noinline\nfn e(n: i32) i32 { let mut i: i32 = 0; while i < n { if i == 5 { return i; } i = i + 1; } return -1; }\nfn main() i32 { return e(10) - 5; }\n";
const DEADL_SRC: str = "fn dead() i32 { let unused: i32 = 9; return 0; }\nfn main() i32 { return dead(); }\n";
const IRRED_SRC: str = "@noinline\nfn f(n: i32) i32 { let mut s: i32 = 0; 'outer: for i in 0..n { for j in 0..n { if i + j == 3 { break 'outer; } s = s + 1; } } return s; }\nfn main() i32 { return f(3) - 5; }\n";

@test
fn structured_backend() {
    let cs = h::compile_c_user(STRUCT);
    assert(cs.ok(), "STRUCT compiles");
    let sf = h::c_fn(unsafe str::from_cstr(cs.code), "int32_t f(");
    let sg = h::c_fn(unsafe str::from_cstr(cs.code), "int32_t g(");
    assert(sf.contains("if ("), "branches emit structured if");
    assert(sf.contains("return 1LL;"), "an early return forwards its value");
    assert(sg.contains("while (i < n)"), "loops emit a structured while");

    // sugar_fmt_str: one call, then a direct forwarded return of the owning value.
    let csu = h::compile_c_user(SUGAR);
    assert(csu.ok(), "SUGAR compiles");
    assert(
        h::c_fn(unsafe str::from_cstr(csu.code), "sugar(").contains("return s;"),
        "the owning parameter is coalesced and returned directly",
    );

    // A discriminant match lowers to a native C switch, not a goto chain.
    let ce = h::compile_c_user(ENUM_SRC);
    assert(ce.ok(), "ENUM compiles");
    let ef = h::c_fn(unsafe str::from_cstr(ce.code), "int32_t f(");
    assert(ef.contains("switch ("), "discriminant match is a native switch");
    assert(ef.contains("case 1:"), "switch case on the tag");

    // An early return inside a loop stays fully structured (a while plus an inner if).
    let cea = h::compile_c_user(EARLY_SRC);
    assert(cea.ok(), "EARLY compiles");
    assert(
        h::c_fn(unsafe str::from_cstr(cea.code), "int32_t e(").contains("while (i < n)"),
        "early-return-in-loop is structured",
    );

    // A root module's items keep their bare C names (a module prefixes its own), so the collision
    // checks build together in one root program: parameters named after a type, an enum constant,
    // and a mangled generic call symbol must not hide those symbols.
    let COLLIDES: str = "struct Node { pub v: i32 }\nfn take(Node: i32, n: Node) i32 { return Node + n.v; }\nenum C { Red, Green }\nfn pick(C_Red: i32) C { return C::Red; }\nfn id<T>(x: T) T { return x; }\nfn collide(id__i32: i32) i32 { return id::<i32>(7) + id__i32; }\nfn main() i32 { return (take(2, Node { v: 3 }) - 5) + (pick(1) as i32) + (collide(1) - 8); }\n";
    h::expect_exit("variables named after types, enum constants, and mangled symbols stay correct", COLLIDES, 0);

    // A user item cannot spell a generated symbol (`id__i32_1` beside the instance `id__i32`): the
    // name is reserved, so no item collides with an instance.
    let GCOLLIDE2: str = "fn id<T>(x: T) T { return x; }\nfn id__i32_1(x: i32) i32 { return x + 1; }\nfn collide(id__i32: i32) i32 { return id::<i32>(7) + id__i32_1(id__i32); }\nfn main() i32 { return collide(1) - 9; }\n";
    h::expect_err_msg("an item named like an instance symbol", GCOLLIDE2, "the name 'id__i32_1' is reserved");

    // A labeled multi-level break is not simple: the body uses the goto layout as its fallback.
    let ci = h::compile_c_user(IRRED_SRC);
    assert(ci.ok(), "IRRED compiles");
    assert(
        h::c_fn(unsafe str::from_cstr(ci.code), "int32_t f(").contains("goto "),
        "labeled multi-level control uses the goto fallback",
    );
}

fn structured_backend_cases(b: &mut h::ExitBatch) {
    b.add("structured straight-line + branch + loop behave", STRUCT, 0);
    b.add("owning-value forwarding behaves", SUGAR, 0);
    b.add("native switch behaves", ENUM_SRC, 0);
    b.add("early-return-in-loop behaves", EARLY_SRC, 0);
    b.add("dropping the dead store preserves behavior", DEADL_SRC, 0);
    b.add("the goto-fallback body still behaves", IRRED_SRC, 0);
}

@test
fn broad() {
    // A single-file program keeps plain C names for its functions and types.
    let c = h::compile_c(BROAD);
    assert(c.ok(), "BROAD compiles");
    assert(c.code_has("int32_t add("), "function");
    assert(c.code_has("struct Point"), "struct decl");
    assert(c.code_has("int32_t x;"), "struct field");
}

fn broad_cases(b: &mut h::ExitBatch) {
    b.add(
        "a method call, an associated constructor and a struct literal behave",
        "struct Point { pub x: i32, }\nextend Point { fn get(self: &Point) i32 { return self.x; } fn new(x: i32) Point { return Point { x: x }; } }\nfn add(a: i32, b: i32) i32 { return a + b; }\nfn main() i32 {\n  let p = Point { x: 1 };\n  let q = Point::new(5);\n  return p.get() + q.get() + add(1, 2) - 9;\n}\n",
        0,
    );
}

@test
fn control() {
    let c = h::compile_c_user(CONTROL);
    assert(c.ok(), "CONTROL compiles");
    let code = unsafe str::from_cstr(c.code);
    let cl = h::c_fn(code, "int32_t classify(");
    let sm = h::c_fn(code, "int32_t sum(");
    assert(sm.contains("for (size_t "), "a for over an array lowers to a counted C for");
    assert(cl.contains("if ("), "switch lowered to if");
    assert(cl.contains(" == "), "switch literal test");
}

fn control_cases(b: &mut h::ExitBatch) {
    let mut run = String::from_str(CONTROL);
    run.push_str("fn main() i32 { return classify(0) * 100 + classify(7) * 10 + sum([1, 2, 3]) - 126; }\n");
    b.add("the switch picks its arm and the for sums every element", &run, 0);
}

@test
fn ranges() {
    // Range loops lower to head/body/step blocks; the arithmetic is the observable contract.
    let c = h::compile_c_user(RANGES);
    assert(c.ok(), "RANGES compiles");
    let f = h::c_fn(unsafe str::from_cstr(c.code), "int32_t f(");
    assert(f.contains("< 10LL"), "exclusive bound test");
    assert(f.contains("<= 5LL"), "inclusive bound test");
    assert(f.contains("< 4LL"), "open-start counts from zero");
    assert(f.contains(">= 103LL"), "bare if lowers");
    assert(f.contains("< 0LL"), "bare while lowers");
}

fn ranges_cases(b: &mut h::ExitBatch) {
    b.add("every range form iterates its extent", RANGES, 0);
}

fn switch_ranges(b: &mut h::ExitBatch) {
    // Each arm takes exactly its range: both ends of the exclusive and inclusive arms, the open ends.
    let mut run = String::from_str(SWITCH_RANGES);
    run.push_str(
        "fn main() i32 {\n  let ins = classify(10) == 1 && classify(19) == 1 && classify(20) == 2 && classify(30) == 2 && classify(4) == 3 && classify(99) == 4;\n  let outs = classify(9) == 0 && classify(31) == 0 && classify(5) == 0 && classify(98) == 0;\n  return if ins && outs { 0 } else { 1 };\n}\n",
    );
    b.add("every arm covers its range and nothing else", &run, 0);
}

fn pointer_arith(b: &mut h::ExitBatch) {
    // A pointer offset and a pointer difference count elements, not bytes.
    b.add(
        "pointer offset and difference",
        "fn main() i32 {\n  let a: [i32; 4] = [1, 2, 3, 4];\n  let p: *const i32 = &a[0];\n  let q: *const i32 = &a[3];\n  let second = unsafe *(p + 1);\n  let gap = unsafe (q - p);\n  return second + gap as i32 - 5;\n}\n",
        0,
    );
}

// An ordered raw-pointer comparison compares addresses as integers (C defines `<` only within one
// object); equality stays a pointer comparison.
@test
fn pointer_compare() {
    let c = h::compile_c_user(
        "fn f_ord(p: *const i32, q: *mut i32) bool { return p < q; }\nfn f_assert(p: *const i32, q: *const i32) { assert(p <= q, \"o\"); }\nfn f_eq(p: *const i32, q: *const i32) bool { return p == q; }\nfn f_int(a: usize, b: usize) bool { return a < b; }\n",
    );
    assert(c.ok(), "pointer_compare compiles");
    let code = unsafe str::from_cstr(c.code);
    assert(h::c_fn(code, "f_ord(").contains("((uintptr_t)p < (uintptr_t)q)"), "ordered");
    assert(h::c_fn(code, "f_assert(").contains("if ((uintptr_t)p > (uintptr_t)q)"), "negated in an assert");
    assert(h::c_fn(code, "f_eq(").contains("(p == q)"), "equality");
    assert(!h::c_fn(code, "f_int(").contains("uintptr_t"), "integer order");
}

// The temporaries of a contract the build does not check are `int` values (`Vector::push`'s
// `max_len`): they have no C storage, and `void _6;` is no C.
@test
fn skipped_contract_temporaries_declare_nothing() {
    h::expect_c_absent(
        "Vector::push",
        "fn main() i32 {\n    let mut v = Vector::<u32>::new();\n    v.push(1);\n    return v.len() as i32 - 1;\n}\n",
        "  void _",
    );
}

// A bare `*T` is `*const T`: a shared borrow converts to it, it spells `const T *` in C, and it never
// converts to `*mut T`.
@test
fn bare_pointer_is_const() {
    h::expect_c("bare pointer spelling", "fn f(p: *i32) i32 { return unsafe *p; }\n", "const int32_t *p");
    h::expect_err_msg(
        "bare pointer to *mut",
        "fn m(p: *mut i32) {}\nfn f(p: *i32) { m(p); }\n",
        "expected '*mut i32', found '*const i32'",
    );
}

@test
fn references() {
    let c = h::compile_c_user(REFS);
    assert(c.ok(), "REFS compiles");
    assert(c.code_has("reads(const P *"), "&T is const pointee");
    assert(c.code_has("writes(P *"), "&mut T is mutable pointee");
    assert(!c.code_has("writes(const P"), "&mut T is not const");
    assert(c.code_has("raw_c(const int32_t *"), "*const T is const pointee");
    assert(c.code_has("raw_m(int32_t *"), "*mut T is mutable pointee");
    assert(!c.code_has("raw_m(const int32_t"), "*mut T is not const");
}

// A function that copies an array parameter on entry reads the caller's array through a plain pointer, so no
// `&mut` or `[]mut` parameter of it is `restrict` (a write through one to those bytes would be undefined).
@test
fn array_parameter_clears_restrict() {
    let src = "fn f(a: [u8; 4], r: &mut u8, v: []mut u8) u8 { *r = a[0]; v[0] = a[1]; return a[2]; }\nfn g(r: &mut u8, v: []mut u8) u8 { *r = 1; v[0] = 2; return *r; }\n";
    let c = h::compile_c(src);
    assert(c.ok(), "array_parameter_clears_restrict compiles");
    assert(
        c.code_has("g__r(uint8_t *restrict r, uint8_t *restrict "),
        "a function with no array parameter keeps restrict",
    );
    assert(
        c.code_has("f__r(uint8_t const __sc_ap1[4], uint8_t *r, uint8_t *__sc_sp3, size_t __sc_sn3)"),
        "an array parameter clears restrict on a &mut parameter and a split view",
    );
}

// A closure that captures a `restrict` parameter by reference stores its address, a pointer to a
// `restrict`-qualified object, in an environment member without the qualifier: through `void *`, which C
// converts without a qualifier warning.
@test
fn a_captured_restrict_parameter_converts_through_void() {
    let src = "struct P {\n    n: u64,\n}\nfn walk<F: fn(u64)>(k: u64, f: F) {\n    for i in 0..k {\n        f(i);\n    }\n}\nfn add(p: &mut P, k: u64) {\n    walk(k, |i: u64| {\n        p.n += i;\n    });\n}\n";
    let c = h::compile_c(src);
    assert(c.ok(), "a_captured_restrict_parameter_converts_through_void compiles");
    assert(c.code_has("add(P *restrict p, uint64_t k)"), "the parameter stays restrict");
    assert(c.code_has(".p = (void *)&p }"), "its address converts through void *");
}

@test
fn externs() {
    let c = h::compile_c(
        "extern \"C\" {\n  fn putchar(c: i32) i32;\n  @unsafe(safe) fn abs(x: i32) i32;\n  @unsafe(safe) fn labs(x: i64) i64;\n  fn printf(fmt: *const char, ...) i32;\n  fn f_u8(s: *const u8) i32;\n}\nextern \"C\" \"pthread.h\" { @layout(sizeof(usize), sizeof(usize)) type pthread_t; fn pthread_self() pthread_t; }\nextern \"C\" \"./lib.h\" { fn answer() i32; }\n@noinline\nfn id_c64(z: c64) c64 { return z; }\n@noinline\nfn id_c32(w: c32) c32 { return w; }\nfn main() i32 {\n  let r: i32 = unsafe putchar(72);\n  let _ = unsafe pthread_self();\n  let _ = unsafe answer();\n  let a = abs(-3) + labs(-4) as i32;\n  let f: char = '%';\n  unsafe printf(&f, 1, 2, 3);\n  unsafe printf(\"%s\\n\", \"hi\");\n  let _ = unsafe f_u8(\"hi\");\n  let s: str = \"zq9\";\n  let _ = id_c64(3.0);\n  let _ = id_c32(1.0);\n  return r - 72 + a - 7 + s.len() as i32 - 3;\n}\n",
    );
    assert(c.ok(), "externs compiles");
    assert(!c.code_has("(putchar)("), "extern prototype suppressed");
    assert(c.code_has("putchar(72"), "extern call site");
    assert(c.code_has("#include <pthread.h>"), "extern system header include");
    assert(c.code_has("#include \"./lib.h\""), "extern local header include");
    assert(c.code_has("abs(-3)"), "an i32 constant is an int literal");
    assert(c.code_has("labs(-4LL)"), "an i64 constant keeps its suffix");
    assert(c.code_has("(int32_t)1LL, (int32_t)2LL, (int32_t)3LL)"), "variadic call passes all args");
    assert(c.code_has("(const char *)\"%s\\n\""), "string literal -> bare C string in fmt position");
    assert(c.code_has("(const uint8_t *)\"hi\""), "string literal -> *const u8 adds cast");
    assert(c.code_has("(str){ (const uint8_t *)\"zq9\""), "string literal stays str view by default");
    assert(c.code_has("double _Complex"), "complex builtin renders to _Complex");
    assert(c.code_has("float _Complex"), "c32 renders to float _Complex");
}

fn str(b: &mut h::ExitBatch) {
    b.add("a str literal, a str parameter and len()", STR, 2);
}

fn alias_extend(b: &mut h::ExitBatch) {
    // Methods on an alias of a builtin: an associated constructor, a `Self` receiver, a chained call.
    b.add(
        "alias methods",
        "pub type Token = u64;\nextend Token {\n  pub fn new(v: u32) Token { return v as u64; }\n  pub fn start(self: Self) u32 { return self as u32; }\n  pub fn next(self: Self) Token { return Token::new(self.start() + 1); }\n}\nfn main() i32 { let t = Token::new(3); let u = t.next(); return u.start() as i32 - 4; }\n",
        0,
    );
}

// Matches on enum values whose variant the compiler sees: an immutable `let` of a variant, a variant
// scrutinee (with a guard), an inlined callee's argument, a destructuring `let`, and a struct field,
// tuple member or payload of a value it saw built.
const KNOWN_VARIANT: str = "enum S { Dot, Circle(i32), Rect { w: i32, h: i32 }, }\nstruct P { pub s: S, }\nfn area(s: S) i32 { return switch s { Dot => 0, Circle(r) => r, Rect { w: w, h: h } => w * h, }; }\nfn f() i32 {\n  let s = S::Circle(3);\n  let a = switch s { Dot => 0, Circle(r) => r, Rect { w: w, h: h } => w * h, };\n  let b = switch S::Circle(4) { Rect { w: w, h: h } if w > 1 => w * h, Circle(r) => r, _ => 0, };\n  let p = P { s: S::Circle(6) };\n  let c = switch p.s { Rect { w: w, h: h } => w * h, _ => 7, };\n  let t = (S::Dot, S::Circle(8));\n  let d = switch t.1 { Circle(r) => r, _ => 0, };\n  let o = Option::<S>::Some(S::Circle(9));\n  let e = switch o { Some(x) => switch x { Circle(r) => r, _ => 0, }, None => 0, };\n  let g = switch o { Some(Circle(r)) => r, _ => 0, };\n  let (u, v) = (S::Dot, S::Circle(10));\n  let k = switch v { Circle(r) => r, _ => 0, } + switch u { Dot => 1, _ => 0, };\n  return a + b + c + d + e + g + k + area(S::Circle(5));\n}\nfn main() i32 { return f() - 56; }\n";

// Values whose variant a write through `&mut` changes before the match (a call, an inlined call, a
// reference, a field, a payload binding, a `let mut` pattern, a loop): each match takes the arm of
// the value it reads, not of the variant the value was built with.
const KNOWN_REWRITE: str = "enum S { Dot, Circle(i32), Rect { w: i32, h: i32 }, }\nstruct P { pub s: S, }\nfn area(s: S) i32 { return switch s { Dot => 1, Circle(r) => r, Rect { w: w, h: h } => w * h, }; }\nfn flip(s: &mut S) { *s = S::Rect { w: 2, h: 3 }; }\n@noinline\nfn flip_call(s: &mut S) { *s = S::Dot; }\nfn main() i32 {\n  let mut a = S::Circle(1);\n  flip(&mut a);\n  let ka = switch a { Circle(r) => r, Rect { w: w, h: h } => w * h, Dot => 0, };\n  let mut b = S::Circle(1);\n  flip_call(&mut b);\n  let kb = switch b { Circle(r) => r, Dot => 10, _ => 0, };\n  let mut c = S::Circle(1);\n  let r = &mut c;\n  *r = S::Rect { w: 4, h: 5 };\n  let kc = area(c);\n  let mut p = P { s: S::Circle(1) };\n  flip(&mut p.s);\n  let kp = switch p.s { Circle(r) => r, Rect { w: w, h: h } => w + h, Dot => 0, };\n  let mut q = P { s: S::Circle(1) };\n  let qs = &mut q.s;\n  *qs = S::Dot;\n  let kq = switch q.s { Circle(r) => r, Dot => 7, _ => 0, };\n  let mut o = Option::<S>::Some(S::Circle(1));\n  switch &mut o { Some(x) => { *x = S::Rect { w: 1, h: 9 }; }, None => {}, }\n  let ko = switch o { Some(Circle(r)) => r, Some(Rect { w: w, h: h }) => w * h, _ => 0, };\n  let mut (m, n) = (S::Circle(1), 2);\n  flip(&mut m);\n  let km = switch m { Circle(r) => r, _ => 11, } + n;\n  let mut t = S::Circle(1);\n  let mut kt = 0;\n  for i in 0..3 {\n    kt += switch t { Circle(r) => r, Dot => 100, Rect { w: w, h: h } => w * h * 1000, };\n    if i == 0 { t = S::Dot; } else { flip(&mut t); }\n  }\n  let ok = ka == 6 && kb == 10 && kc == 20 && kp == 5 && kq == 7 && ko == 9 && km == 13 && kt == 6101;\n  return if ok { 0 } else { 1 };\n}\n";

fn enums(b: &mut h::ExitBatch) {
    b.add("each known variant takes its arm", KNOWN_VARIANT, 0);
    b.add("a value rewritten through &mut takes its new arm", KNOWN_REWRITE, 0);
    b.add(
        "plain and tagged enums: construction, matching, explicit discriminants",
        "enum Color { Red, Green, Blue, }\nenum Shape { Dot, Circle(i32), }\nenum Code { Ok = 0, Bad = 404, }\nfn col(c: Color) i32 { return switch c { Red => 1, Green => 2, Blue => 3, }; }\nfn area(s: Shape) i32 { return switch s { Dot => 0, Circle(r) => r * r, }; }\nfn main() i32 {\n  let ok = col(Color::Green) == 2 && area(Shape::Circle(3)) == 9 && area(Shape::Dot) == 0 && Code::Bad as i32 == 404 && Code::Ok as i32 == 0;\n  return if ok { 0 } else { 1 };\n}\n",
        0,
    );
}

const IF_EXPRESSION_SRC: str = "fn f(n: i32) i32 { let x: i32 = if n > 0 { 1 } else { 2 }; return x; }\n";

@test
fn if_expression() {
    let c = h::compile_c_user(IF_EXPRESSION_SRC);
    assert(c.ok(), "IF_EXPRESSION_SRC compiles");
    let f = h::c_fn(unsafe str::from_cstr(c.code), "int32_t f(");
    assert(f.contains("= 1LL;"), "then arm assigns the result temp");
    assert(f.contains("= 2LL;"), "else arm assigns the result temp");
    assert(f.contains("if ("), "the chain branches structurally");
}

fn if_expression_cases(b: &mut h::ExitBatch) {
    let mut run = String::from_str(IF_EXPRESSION_SRC);
    run.push_str("fn main() i32 { return f(5) * 10 + f(-5) - 12; }\n");
    b.add("each arm gives its own value", &run, 0);
}

@test
fn array_literals() {
    // An emission property, not behavior: a repeat computes a pure element once and copies it.
    h::expect_c_absent(
        "a repeat computes its element once",
        "fn f(k: u8) u8 { let a = [k * 3; 4]; return a[3]; }\n",
        "a[1] = __sc_mul_u8",
    );
}

fn array_literals_cases(b: &mut h::ExitBatch) {
    // Every element of a literal; a designated literal re-made in a loop zero-fills its tail each time
    // (the 50 written into the tail must not survive into the next iteration); a repeat evaluates its
    // element once, a call included; a literal argument reaches the callee by value.
    b.add(
        "array literals",
        "static mut G: i32 = 0;\nfn tick() u8 {\n  unsafe G += 1;\n  return 3;\n}\nfn probe(n: i32) u32 {\n  let mut s: u32 = 0;\n  for i in 0..n {\n    if i == 0 {\n      continue;\n    }\n    let mut fp: [u32; 4] = [[0] = 1];\n    s += fp[3] + fp[2];\n    fp[3] = 50;\n  }\n  return s;\n}\nfn g(a: [i32; 3]) i32 { return a[0] + a[2]; }\nfn rep(k: u8) u8 { let a = [k * 3; 4]; return a[0] + a[3]; }\nfn main() i32 {\n  let a: [i32; 3] = [1, 2, 3];\n  let t = [tick(); 4];\n  let ok = a[0] + a[1] + a[2] == 6 && probe(4) == 0 && rep(2) == 12 && t[0] + t[3] == 6 && unsafe G == 1 && g([1, 2, 3]) == 4;\n  return if ok { 0 } else { 1 };\n}\n",
        0,
    );
}

fn multi_return(b: &mut h::ExitBatch) {
    // A multi-value return destructures in order, called and inlined.
    b.add(
        "multi-return",
        "@noinline\nfn dm(a: i32, b: i32) (i32, i32) { return (a + b, a - b); }\nfn di(a: i32, b: i32) (i32, i32) { return (a * b, a / b); }\nfn main() i32 {\n  let (x, y) = dm(3, 1);\n  let (p, q) = di(6, 2);\n  return if x == 4 && y == 2 && p == 12 && q == 3 { 0 } else { 1 };\n}\n",
        0,
    );
}

// A callee generic over a const parameter inlines with the parameter's value, and its
// per-instantiation static_assert still runs.
@test
fn const_generic_callee_inlines() {
    let FILL: str = "fn fill<const N: usize>(v: i32) [i32; N] {\n    static_assert(N > 1, \"two lanes\");\n    return [v; N];\n}\n";
    let mut ok = String::from_str(FILL);
    ok.push_str("fn f() i32 {\n    let a = fill::<4>(2);\n    return a[3];\n}\n");
    h::expect_c_absent("the call is inlined", &ok, "fill__4(2");
    let mut bad = String::from_str(FILL);
    bad.push_str("fn main() i32 {\n    let a = fill::<1>(2);\n    return a[0];\n}\n");
    let r = h::diff_build(&bad, []);
    assert(!r.built && r.diag.as_str().contains("two lanes"), "the static_assert of the inlined instance runs");
}

// A match on a value whose variant the compiler sees takes that arm alone: the other arms would read
// payload bytes the value never set, which GCC 16 reports as maybe uninitialized under -Wall.
@test
fn known_variant_takes_its_arm() {
    let c = h::compile_c_user(KNOWN_VARIANT);
    assert(c.ok(), "the program compiles");
    let body = h::c_fn(unsafe str::from_cstr(c.code), "int32_t f(");
    assert(!body.contains("payload.Rect"), "no dead arm reads the other variant's payload");
    assert(!body.contains("switch (") && !body.contains("if ("), "no test of a known tag is left");
    assert(!body.contains("int32_t w"), "the dead guarded arm's bindings declare nothing");
}

fn slices_and_arrays(b: &mut h::ExitBatch) {
    // A slice parameter reads and writes through its view, an array parameter keeps its extent, and an
    // array argument coerces to a view of its whole length.
    b.add(
        "slices and arrays",
        "fn first(s: []i32) i32 { return s[0]; }\nfn set0(s: []mut i32) { s[0] = 7; }\nfn g(a: [i32; 3]) i32 { return a[2]; }\nfn len(s: []i32) usize { return s.len(); }\nfn main() i32 {\n  let mut a: [i32; 3] = [4, 5, 6];\n  set0(a);\n  return if first(a) == 7 && g(a) == 6 && len(a) == 3 { 0 } else { 1 };\n}\n",
        0,
    );
}

fn errors(b: &mut h::ExitBatch) {
    // A defer runs at scope exit, after the body; a designated initializer fills its slots in order.
    b.add(
        "defer and designated initializers",
        "static mut G: i32 = 0;\nfn cleanup() { unsafe G = unsafe G * 10 + 2; }\nfn run() { defer cleanup(); unsafe G = unsafe G * 10 + 1; }\nfn m(k: i32) i32 { let t: [i32; 4] = [[2] = 9, k]; return t[2] * 10 + t[3]; }\nfn main() i32 {\n  run();\n  return if unsafe G == 12 && m(5) == 95 { 0 } else { 1 };\n}\n",
        0,
    );
    b.add(
        "local const reads fold or materialize",
        "extern \"C\" { fn exit(c: i32) void; }\nfn m() i32 { const T: [i32; 2] = [1, 2]; return T[0]; }\nfn main() i32 { return m() - 1; }\n",
        0,
    );
    b.add(
        "do/while runs the body first",
        "extern \"C\" { fn exit(c: i32) void; }\nfn m() i32 { let mut i: i32 = 0; do { i = i + 1; } while i < 3; return i; }\nfn main() i32 { return m() - 3; }\n",
        0,
    );
}

// `@align(expr)` emits the same C as the integer literal it evaluates to: the whole emitted tree
// of the two programs is byte-identical.
@test
fn align_constant_expression_matches_literal() {
    let lit = h::compile_c(
        "const N: u32 = 32;\n@align(64)\nstruct L { pub x: i64 }\nfn main() i32 { let l = L { x: 0 }; return l.x as i32 + sizeof(L) as i32 - 64; }\n",
    );
    let ex = h::compile_c(
        "const N: u32 = 32;\n@align(N * 2)\nstruct L { pub x: i64 }\nfn main() i32 { let l = L { x: 0 }; return l.x as i32 + sizeof(L) as i32 - 64; }\n",
    );
    assert(lit.ok() && ex.ok(), "both forms compile");
    assert(lit.code_has("__attribute__((aligned(64)))"), "the literal form aligns");
    assert(unsafe str::from_cstr(lit.code) == unsafe str::from_cstr(ex.code), "the expression form emits the same C");
}

const ALIGNED_STATICS_SRC: str = M"(struct P { pub a: i32, pub b: f32 }
const W: u32 = 128;
@align(64)
static mut A: [f32; 16] = [0.0; 16];
@align(32)
static mut B: [i32; 3] = [1, 2, 3];
@align(W)
static mut S: P = P { a: 1, b: 2.0 };
@align(256)
static mut X: u8 = 7;
@align(2)
static mut Y: u64 = 9;
@align(64)
static mut Z: P = P {};
fn main() i32 {
    unsafe {
        A[1] = 1.0;
        B[0] = 4;
        S.a = 3;
        Y = 2;
        let bad = (&A as *const [f32; 16] as usize) % 64 + (&B as *const [i32; 3] as usize) % 32 + (&S as *const P as usize) % 128 + (&X as *const u8 as usize) % 256 + (&Z as *const P as usize) % 64;
        return bad as i32 + (Y as i32 - 2) + (X as i32 - 7);
    }
}
)";

// `@align(N)` on a `static mut` aligns its C object: the definition and the `extern` declaration
// spell `_Alignas(N)` in every definition path (an array literal, a repeat and a struct through the
// static graph, a scalar, an empty struct); a value at most the type's own alignment spells nothing,
// as C rejects a weaker specifier.
@test
fn aligned_statics() {
    let c = h::compile_c(ALIGNED_STATICS_SRC);
    assert(c.ok(), "the program compiles");
    assert(c.code_has("_Alignas(64) float A[16] = {"), "a repeat");
    assert(c.code_has("extern _Alignas(64) float A[16];"), "the declaration");
    assert(c.code_has("_Alignas(32) int32_t B[3] = {"), "an array literal");
    assert(c.code_has("_Alignas(128) P S = {"), "a struct, its alignment a constant expression");
    assert(c.code_has("_Alignas(256) uint8_t X = 7;"), "a scalar");
    assert(c.code_has("_Alignas(64) P Z = {0};"), "an empty struct");
    assert(!c.code_has("_Alignas(2)"), "a weaker alignment spells nothing");
}

fn aligned_statics_cases(b: &mut h::ExitBatch) {
    b.add("aligned statics", ALIGNED_STATICS_SRC, 0);
}

// An all-zero member or element of a static is left out of its initializer, which C zero-fills: a nested
// `{0}` for an aggregate whose first member is an aggregate is an error under gcc's -Wmissing-braces. The
// element after a left-out one names its index.
const ZERO_MEMBERS: str = M"(struct In { pub arr: [i32; 2], pub n: i32 }
struct Out { pub i: In, pub r: i32 }
union U { pub i: In, pub r: i32 }
static mut G: Out = Out { i: In { arr: [0, 0], n: 0 }, r: 1 };
static mut H: [In; 3] = [In { arr: [0, 0], n: 0 }, In { arr: [0, 0], n: 2 }, In { arr: [0, 0], n: 3 }];
static mut Z: U = U { i: In { arr: [0, 0], n: 0 } };
fn main() i32 {
    return unsafe (G.r + H[0].n + H[1].n + H[2].n + G.i.n + G.i.arr[1] + Z.i.n) - 6;
}
)";

@test
fn static_initializers_leave_out_zero_members() {
    let c = h::compile_c(ZERO_MEMBERS);
    assert(c.ok(), "the program compiles");
    assert(c.code_has("Out G = { .r = 1 };"), "an all-zero field");
    assert(c.code_has("In H[3] = { [1] = { .n = 2 }, { .n = 3 } };"), "an all-zero element");
    assert(c.code_has("U Z = {0};"), "an all-zero union");
}

@test
fn attributes() {
    let c = h::compile_c(
        "extern \"C\" { fn putchar(c: i32) i32; @import(\"puts\") fn line(s: *const char) i32; }\n@noreturn\n@used\nfn die() {}\n@always_inline\nfn a_inl(x: i32) i32 { return x; }\n@platform(macos | ios)\n@unsafe(link_section = \"__TEXT,__hot\")\n@used\nfn a_sec() i32 { return 0; }\n@platform(windows | linux | android)\n@unsafe(link_section = \".hot\")\n@used\nfn a_sec() i32 { return 0; }\n@packed\nstruct H { pub x: u32 }\n@align(64)\nstruct L { pub x: i64 }\n@export(\"sc_init\")\nfn init() i32 { unsafe putchar(0); return 0; }\n@noinline\nfn call_init() i32 { return init(); }\nfn main() i32 {\n    let f: fn(i32) i32 = a_inl;\n    let h = H { x: 1 };\n    let l = L { x: 0 };\n    unsafe line(\"x\");\n    return f(0) + a_sec() + h.x as i32 + l.x as i32 + call_init();\n}\n",
    );
    assert(c.ok(), "attributes compiles");
    assert(c.code_has("_Noreturn void die("), "noreturn");
    assert(c.code_has("inline __attribute__((always_inline))"), "always_inline");
    assert(c.code_has("__attribute__((used, section(\""), "section + used");
    assert(c.code_has("struct __attribute__((packed)) H"), "packed struct");
    assert(c.code_has("__attribute__((aligned(64)))"), "aligned struct");
    assert(c.code_has("int32_t (sc_init)(void)"), "export defines the exact symbol");
    assert(c.code_has("return sc_init()"), "export rewrites the call site");
    assert(!c.code_has(" init("), "export elides the Super-C name");
    assert(c.code_has("puts("), "import binds to the C symbol");
}

@test
fn inline_attrs_drop_when_body_references_static_c_helpers() {
    // Regression test (C11 6.7.4p3 / clang `-Wstatic-in-inline`): external-linkage `inline`
    // definitions must not call `static` C helpers (`__sc_si_*`, `__sc_str_eq`, etc.).
    let c = h::compile_c(
        "import std::simd as *;\n@always_inline\nfn plain_inl(x: i32) i32 { return x + 1; }\n@always_inline\nfn simd_inl(a: u8, b: u8) u64 {\n    let va = Simd::<u8, 16>::splat(a);\n    let vb = Simd::<u8, 16>::splat(b);\n    return va.equal(vb).to_bits();\n}\n@always_inline\nfn str_sw_inl(s: str) bool { return switch s { \"a\" => true, _ => false, }; }\nfn main() i32 {\n    let fp: fn(i32) i32 = plain_inl;\n    let fs: fn(u8, u8) u64 = simd_inl;\n    let fe: fn(str) bool = str_sw_inl;\n    return fp(0) + (fs(1u8, 2u8) == 0) as i32 + fe(\"a\") as i32 - 2;\n}\n",
    );
    assert(c.ok(), "program with @always_inline SIMD and str switch compiles to C");
    assert(c.code_has("inline __attribute__((always_inline)) int32_t "), "plain @always_inline keeps inline");
    assert(!c.code_has("inline __attribute__((always_inline)) uint64_t "), "SIMD @always_inline drops C inline");
    assert(c.code_has("simd_inl(uint8_t a, uint8_t b) {"), "simd_inl is emitted without C inline");
    assert(!c.code_has("inline __attribute__((always_inline)) bool "), "str switch @always_inline drops C inline");
    assert(c.code_has("str_sw_inl(str s) {"), "str_sw_inl is emitted without C inline");
}

fn generics(b: &mut h::ExitBatch) {
    // Two instances of one generic, a transitive chain whose leaf only the chain reaches, and a generic
    // enum used at two types: each instance exists once and behaves.
    b.add(
        "generic instances",
        "fn id<T>(x: T) T { return x; }\nfn h<T>(x: T) T { return x; }\nfn g<T>(x: T) T { return h(x); }\nfn f<T>(x: T) T { return g(x); }\nenum Opt<T> { Some(T), None }\nfn main() i32 {\n  let a: i32 = id::<i32>(5);\n  let b: bool = id::<bool>(true);\n  let o: Opt<i32> = Opt::<i32>::Some(1);\n  let n: Opt<bool> = Opt::<bool>::None;\n  let s = switch o { Some(v) => v, None => 0, } + switch n { Some(_) => 1, None => 0, };\n  return if a == 5 && b && f(41) == 41 && s == 1 { 0 } else { 1 };\n}\n",
        0,
    );
}

fn literals(b: &mut h::ExitBatch) {
    b.add(
        "binary literals, digit separators, C-keyword identifiers",
        "fn main() i32 {\n  let a: i32 = 0b101;\n  let b: i32 = 1_000;\n  let register: i32 = 1;\n  return if a == 5 && b == 1000 && register == 1 { 0 } else { 1 };\n}\n",
        0,
    );
}

fn const_generics(b: &mut h::ExitBatch) {
    // Two instances of a const-generic type: each array has its own extent and each method sees its own N.
    let mut run = String::from_str(
        "struct Buff<T, const N: usize> { pub b: [T; N] }\nextend<T, const N: usize> Buff<T, N> { fn cap(self: &Self) usize { return N; } }\n",
    );
    run.push_str(
        "fn main() i32 {\n  let a = Buff::<i32, 4> { b: [1, 2, 3, 4] };\n  let c = Buff::<u8, 2> { b: [1u8, 2u8] };\n  return if a.cap() == 4 && c.cap() == 2 && sizeof(Buff<i32, 4>) == 16 && sizeof(Buff<u8, 2>) == 2 && unsafe a.b[3] == 4 { 0 } else { 1 };\n}\n",
    );
    b.add("const generics", &run, 0);
}

// Lifetimes are ERASED before monomorphization: they are checked, then dropped. They must never
// reach an instance's type args, the mangled symbol, or the emitted C: otherwise `Slice<'a,T>`
// and `Slice<'b,T>` would become two distinct monomorphizations of the same code.
@test
fn lifetimes_are_erased() {
    // A lifetime-only generic is NOT generic for codegen: `Ref<'a>` emits a plain `Ref`.
    // Mixed `<'a, T>`: only the TYPE arg mangles, so two lifetimes collapse to one instance.
    let c = h::compile_c(
        "struct Ref<'a> { pub p: &'a i32 }\nfn borrow<'a>(x: &'a i32) &'a i32 { return x; }\nstruct Pair<'a, T> { pub p: &'a T, pub n: T }\nfn main() i32 {\n  let v = 5; let r = Ref::<'static> { p: &v };\n  let a = 3; let b = 4; let p1 = Pair::<i32> { p: &a, n: 1 }; let p2 = Pair::<i32> { p: &b, n: 2 };\n  return *borrow(&v) + *r.p - 10 + *p1.p + *p2.p - 7;\n}\n",
    );
    assert(c.ok(), "lifetimes_are_erased compiles");
    assert(c.code_has("typedef struct Ref Ref;"), "lifetime-only struct emits an unmangled name");
    assert(!c.code_has("Ref__"), "no lifetime in the struct symbol");
    assert(!c.code_has("borrow__"), "no lifetime in the fn symbol");
    assert(c.code_has("Pair__i32"), "mixed lifetime+type generic mangles only the type arg");
    assert(!c.code_has("Pair__a"), "the lifetime never appears in the mangled name");
}

// Prelude `likely`/`unlikely`: they return their condition (also in a constant), and the branch that
// tests one carries the hint to the C compiler (std/core.spc).
const HINTS: str<'static> = "@noinline\nfn pick(n: i32) i32 { if unlikely(n < 0) { return -1; } if likely(n < 100) { return 1; } return 2; }\nfn main() i32 { if pick(-5) != -1 || pick(7) != 1 || pick(500) != 2 { return 1; } const F: bool = likely(true); if !F { return 1; } return 0; }\n";

fn branch_hints(b: &mut h::ExitBatch) {
    b.add("branch hints keep value semantics", HINTS, 0);
}

@test
fn branch_hints_reach_the_branch() {
    let c = h::compile_c(HINTS);
    assert(c.ok(), "the hinted program compiles");
    assert(c.code_has("if (__builtin_expect((n < 0LL), 0))"), "unlikely tests its branch as usually false");
    assert(c.code_has("if (__builtin_expect((n < 100LL), 1))"), "likely tests its branch as usually true");
}

// An integer match lowers to a native C `switch` (each value of a range piece one case label), so the
// C compiler builds a jump table; the behavior is checked against `if` chains over every value.
const BYTE_SWITCH: str = M"(fn sw_byte(c: u8) i32 {
    return switch c {
        b'M' => 4,
        b'0'..=b'9' => 1,
        b'a'..=b'z' | b'A'..=b'Z' | b'_' => 2,
        b' ' | b'\t' | b'\n' => 3,
        0x80..=0xFF => 5,
        _ => 0,
    };
}
fn rf_byte(c: u8) i32 {
    if c == b'M' {
        return 4;
    }
    if c >= b'0' && c <= b'9' {
        return 1;
    }
    if c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c == b'_' {
        return 2;
    }
    if c == b' ' || c == b'\t' || c == b'\n' {
        return 3;
    }
    if c >= 0x80 {
        return 5;
    }
    return 0;
}
fn main() i32 {
    for i in 0..256 {
        if sw_byte(i as u8) != rf_byte(i as u8) {
            return 1;
        }
    }
    return 0;
}
)";

@test
fn integer_switch_is_native() {
    let c = h::compile_c_user(BYTE_SWITCH);
    assert(c.ok(), "BYTE_SWITCH compiles");
    let f = h::c_fn(unsafe str::from_cstr(c.code), "int32_t sw_byte(");
    assert(f.contains("switch (c)"), "an integer match is a native switch");
    assert(f.contains("case 48: case 49:"), "a range piece lists each value");
}

fn int_switches(b: &mut h::ExitBatch) {
    b.add("a byte switch takes the arm of every value", BYTE_SWITCH, 0);
    // Complete coverage with no catch-all (the widest piece is the default edge) and negative cases.
    b.add(
        "a signed switch covering its type takes the arm of every value",
        M"(fn sw_i8(x: i8) i32 {
    return switch x { -128 => 1, -5..=-1 => 2, 0 => 3, 1..=126 => 4, 127 => 5, -127..=-6 => 6 };
}
fn rf_i8(x: i8) i32 {
    if x == -128 {
        return 1;
    }
    if x >= -5 && x <= -1 {
        return 2;
    }
    if x == 0 {
        return 3;
    }
    if x >= 1 && x <= 126 {
        return 4;
    }
    if x == 127 {
        return 5;
    }
    return 6;
}
fn main() i32 {
    for i in -128..128 {
        if sw_i8(i as i8) != rf_i8(i as i8) {
            return 1;
        }
    }
    return 0;
}
)",
        0,
    );
    // A piece too wide to list keeps its comparison beside the switch; cases past i32::MAX of a u32.
    b.add(
        "wide pieces and high unsigned cases take their arms",
        M"(fn sw_u16(x: u16) i32 {
    return switch x { 0..=999 => 1, 1000 => 2, 1001..=1010 => 3, 60000..=65535 => 4, _ => 0 };
}
fn rf_u16(x: u16) i32 {
    if x <= 999 {
        return 1;
    }
    if x == 1000 {
        return 2;
    }
    if x >= 1001 && x <= 1010 {
        return 3;
    }
    if x >= 60000 {
        return 4;
    }
    return 0;
}
fn sw_u32(x: u32) i32 {
    return switch x { 0xFFFFFFFF => 1, 0x80000000 => 2, 7 => 3, _ => 0 };
}
fn main() i32 {
    for i in 0..65536 {
        if sw_u16(i as u16) != rf_u16(i as u16) {
            return 1;
        }
    }
    let ok = sw_u32(0xFFFFFFFF) == 1 && sw_u32(0x80000000) == 2 && sw_u32(7) == 3 && sw_u32(0x7FFFFFFF) == 0 && sw_u32(8) == 0;
    return if ok { 0 } else { 1 };
}
)",
        0,
    );
    // A switch inside a loop: an arm's `break` leaves the loop and `continue` takes the next round;
    // enum arms that share one body.
    b.add(
        "a switch in a loop breaks and continues the loop",
        M"(enum K { A, B, C, D }
fn count(s: str) i32 {
    let mut n: i32 = 0;
    let mut i: usize = 0;
    while i < s.len() {
        let c = s.byte_at(i);
        i += 1;
        switch c {
            b' ' => {
                continue;
            },
            b'.' => {
                break;
            },
            b'0'..=b'9' => {
                n += 10;
            },
            _ => {
                n += 1;
            },
        }
        n += 100;
    }
    return n;
}
fn kind(k: K) i32 {
    let mut t: i32 = 0;
    for _ in 0..3 {
        switch k {
            A | C => {
                t += 1;
            },
            B => {
                break;
            },
            D => {
                t += 5;
            },
        }
    }
    return t;
}
fn main() i32 {
    let ok = count("a 1b2. zz") == 422 && kind(K::A) == 3 && kind(K::C) == 3 && kind(K::B) == 0 && kind(K::D) == 15;
    return if ok { 0 } else { 1 };
}
)",
        0,
    );
}

// A `const` of a scalar, an array of scalars or a `str` is a read-only C object (its definition and
// every declaration say `const`); a constant of a struct, which may hold an `UnsafeCell`, stays
// writable C data.
const RO_CONSTS: str = M"(const K: u8 = 3;
const T: [u16; 3] = [1, 2, 3];
const S: str = "hi";
struct P { pub x: i32 }
const Q: P = P { x: 4 };
static mut M: i32 = 5;
fn main() i32 {
    unsafe M += 1;
    return K as i32 + T[2] as i32 + S.len() as i32 + Q.x + unsafe M - 18;
}
)";

@test
fn read_only_constants() {
    let c = h::compile_c(RO_CONSTS);
    assert(c.ok(), "RO_CONSTS compiles");
    assert(c.code_has("const uint8_t K = 3;"), "a scalar constant is const");
    assert(c.code_has("const uint16_t T[3]"), "an array constant is const");
    assert(c.code_has("const str S"), "a str constant is const");
    assert(!c.code_has("const P Q"), "a struct constant stays writable");
    assert(!c.code_has("const int32_t M"), "a static mut stays writable");
}

fn read_only_constants_cases(b: &mut h::ExitBatch) {
    b.add("read-only constants read their values", RO_CONSTS, 0);
}

// A bounds check the compiler proves leaves no store of its condition: the folded jump keeps the
// condition only for the IR re-proof, and no C reads it.
const PROVEN_INDEX: str = M"(fn sum(s: str) u32 {
    let mut t: u32 = 0;
    let mut i: usize = 0;
    while i < s.len() {
        t += s.byte_at(i) as u32;
        i += 1;
    }
    return t;
}
fn main() i32 {
    return sum("ab") as i32 - 195;
}
)";

@test
fn a_proven_bounds_check_stores_no_condition() {
    h::expect_c_absent("no dead condition store", PROVEN_INDEX, "(i >= s.len)");
}

fn a_proven_bounds_check_stores_no_condition_cases(b: &mut h::ExitBatch) {
    b.add("the loop reads every byte", PROVEN_INDEX, 0);
}

// The exit-code cases of the provider functions above, one program (`h::ExitBatch`):
// builds once where each case built alone.
@test
fn exit_cases_00() {
    let mut b = h::ExitBatch::new();
    structured_backend_cases(&mut b);
    switch_ranges(&mut b);
    pointer_arith(&mut b);
    str(&mut b);
    alias_extend(&mut b);
    enums(&mut b);
    multi_return(&mut b);
    slices_and_arrays(&mut b);
    errors(&mut b);
    generics(&mut b);
    literals(&mut b);
    const_generics(&mut b);
    branch_hints(&mut b);
    int_switches(&mut b);
    broad_cases(&mut b);
    control_cases(&mut b);
    ranges_cases(&mut b);
    if_expression_cases(&mut b);
    array_literals_cases(&mut b);
    aligned_statics_cases(&mut b);
    read_only_constants_cases(&mut b);
    a_proven_bounds_check_stores_no_condition_cases(&mut b);
    b.run();
}

// A local reached only through borrows (each indexing borrows it) declares at its initializer: a
// separate declaration and assignment of a returned struct whose address escapes costs C a temporary
// and a copy, a whole extra frame of the struct in a recursion.
@test
fn borrowed_local_declares_at_its_initializer() {
    h::expect_c(
        "an indexed array wrapper",
        "fn f(n: u64) u64 {\n    let mut pad = Array::<u64, 8>::new();\n    pad[7] = n;\n    return pad[7] + n;\n}\nfn main() i32 { return f(1) as i32 - 2; }\n",
        "Array__u64__8 pad = ",
    );
}
