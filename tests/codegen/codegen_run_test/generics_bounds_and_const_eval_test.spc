// End-to-end runtime codegen tests for generics, bounds, `dyn` dispatch,
// const generics, `Box`/drop/borrow edge cases, and build diagnostics.
import tests::codegen::codegen_run_test::helpers as *;
import tests::harness as h;
import tests::cli_harness as cli;

// A closure's DECLARED return type has to be resolved like any other type annotation. It was not, so it
// lowered to no type at all for anything that is not a builtin, and a builtin needs no resolution, which
// is exactly why it went unnoticed: `fn() u8` behaved and `fn() SomeStruct` silently had no return type, so
// every signature check against such a closure (a `F: fn() T` bound, above all) compared against nothing
// and rejected it. Covered here through a generic method on a generic struct AND a free generic function,
// which are the two shapes that check the bound.
fn closure_declared_return_type_resolves(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "closure returning a struct satisfies a fn-typed bound",
        "struct Pt { pub x: i32 }\nstruct Holder<T> { pub n: usize }\nextend<T> Holder<T> {\n  pub fn fill<F: fn move() T>(self: &mut Holder<T>, make: F) T { return make(); }\n}\nfn free_mk<T, F: fn move() T>(make: F) T { return make(); }\nfn main() i32 {\n  let mut h = Holder::<Pt> { n: 0 };\n  let a = h.fill(fn() Pt { return Pt { x: 20 }; });\n  let b = free_mk(fn() Pt { return Pt { x: 22 }; });\n  unsafe exit(a.x + b.x);\n}\n",
        42,
    );
}

// An array-typed FIELD coerces to a slice like any other array. It did not: the coercion needs the element
// count, which is read from the declaration the expression names, and that lookup only understood a plain
// identifier, so `f(x.buf)` type-checked and then emitted a raw C array where a slice was expected. Covers
// both directions and a write THROUGH the mutable slice, so the view really is the field's storage.
fn array_field_coerces_to_slice(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "array-typed struct field passed as []T and []mut T",
        "struct B { pub b: [u8; 4], pub n: [i32; 3] }\nfn ro(s: []u8) usize { return s.len(); }\nfn rw(s: []mut u8) usize { s.set(0, 9u8); return s.len(); }\nfn sum(s: []i32) i32 { let mut t = 0; for i in 0..s.len() { t = t + *s.get(i); } return t; }\nfn main() i32 {\n  let mut x = B {};\n  x.n[0] = 40;\n  x.n[1] = 2;\n  let a: [u8; 4] = [1u8, 2u8, 3u8, 4u8];\n  let total = ro(a) + ro(x.b) + rw(x.b) + sum(x.n) as usize;\n  if x.b[0] != 9u8 { unsafe exit(1); }\n  unsafe exit(total as i32 - 12);\n}\n",
        42,
    );
}

// An array coerces to a slice wherever the checker expects one, not only at a call argument or a
// `let`: an aggregate member (struct, tuple struct, tuple, variant payload, array element and repeat,
// generic instance) was stored as a raw array copy into the view struct, so its `len` read 0. The
// view is now explicit in Core IR at every coerced expression; places keep their array type.
fn array_coerces_to_slice_everywhere(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "array into slice-typed aggregate members, field assignment and projections",
        "struct A<'a> { pub s: []'a u8 }\nstruct P<'a> { pub k: i32, pub a: A<'a> }\nstruct T<'a>([]'a u8, i32);\nstruct W { pub arr: [u8; 2] }\nstruct G<T> { pub v: T }\nenum E<'a> { V([]'a u8), N }\nfn chk(s: []u8, a: u8, b: u8) i32 { if s.len() == 2 && s[0] == a && s[1] == b { return 0; } return 1; }\nfn main() i32 {\n  let x: [u8; 2] = [7, 9];\n  let w = W { arr: [5, 6] };\n  let r = &w;\n  let aa: [[u8; 2]; 2] = [[1u8, 2u8], [3u8, 4u8]];\n  let mut bad = chk(A { s: x }.s, 7, 9);\n  bad += chk(P { k: 1, a: A { s: x } }.a.s, 7, 9);\n  let t = T(x, 3);\n  bad += chk(t.0, 7, 9);\n  let tu: ([]u8, i32) = (x, 4);\n  bad += chk(tu.0, 7, 9);\n  let e = E::V(x);\n  switch e { V(s) => { bad += chk(s, 7, 9); }, N => { bad += 100; } }\n  let o: Option<[]u8> = Option::<[]u8>::Some(x);\n  bad += chk(o.unwrap(), 7, 9);\n  let l: [[]u8; 2] = [x, w.arr];\n  bad += chk(l[0], 7, 9) + chk(l[1], 5, 6);\n  let rp: [[]u8; 2] = [x; 2];\n  bad += chk(rp[1], 7, 9);\n  let mut m = A { s: w.arr };\n  bad += chk(m.s, 5, 6);\n  m.s = x;\n  bad += chk(m.s, 7, 9);\n  bad += chk(A { s: r.arr }.s, 5, 6) + chk(A { s: aa[1] }.s, 3, 4);\n  let g = G::<[]u8> { v: w.arr };\n  bad += chk(g.v, 5, 6);\n  unsafe exit(42 + bad);\n}\n",
        42,
    );
    exit_case(
        b,
        "array into slice returns, method and closure arguments and generic arguments",
        "struct H { pub k: u8 }\nextend H { fn first(self: &Self, s: []u8) u8 { return s[0] + self.k; } }\nconst K: [u8; 2] = [3, 4];\nfn chk(s: []u8, a: u8, b: u8) i32 { if s.len() == 2 && s[0] == a && s[1] == b { return 0; } return 1; }\nfn view<'a>(x: &'a [u8; 2]) []'a u8 { return *x; }\nfn konst() []'static u8 { return K; }\nfn id<T>(v: T) T { return v; }\nfn main() i32 {\n  let mut y: [u8; 2] = [7, 9];\n  let mut bad = chk(view(&y), 7, 9) + chk(konst(), 3, 4) + chk(id::<[]u8>(y), 7, 9);\n  let h = H { k: 1 };\n  if h.first(y) != 8 { bad += 1; }\n  let f = |s: []u8| s.len();\n  if f(y) != 2 { bad += 1; }\n  {\n    let t: (i32, []mut u8) = (1, y);\n    t.1[1] = 50;\n  }\n  bad += chk(y, 7, 50);\n  unsafe exit(42 + bad);\n}\n",
        42,
    );
    exit_case(
        b,
        "array into slice members of constants and statics",
        "struct A<'a> { pub s: []'a u8 }\nconst K: [u8; 2] = [3, 4];\nconst CA: A<'static> = A { s: K };\nstatic mut SA: A<'static> = A { s: K };\nconst CS: []'static u8 = K;\nconst CL: A<'static> = A { s: [5, 6] };\nconst CV: A<'static> = A { s: K[0..2] };\nconst LN: usize = A { s: K }.s.len();\nconst E1: u8 = A { s: K }.s[1];\nfn chk(s: []u8, a: u8, b: u8) i32 { if s.len() == 2 && s[0] == a && s[1] == b { return 0; } return 1; }\nfn main() i32 {\n  let mut bad = chk(CA.s, 3, 4) + chk(unsafe SA.s, 3, 4) + chk(CS, 3, 4) + chk(CL.s, 5, 6) + chk(CV.s, 3, 4);\n  bad += LN as i32 - 2 + E1 as i32 - 4;\n  unsafe exit(42 + bad);\n}\n",
        42,
    );
}

// A closure nested three deep (a closure literal inside a closure literal inside a closure literal)
// compiled to an out-of-bounds node lookup: the instance graph demanded closures two levels down and
// no further, so the innermost never entered its keep and the emitter lowered it from scratch after the
// body arena was released. The graph now expands closures to any depth.
fn closures_nest_to_any_depth(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "a closure three levels deep runs and captures through every level",
        "fn apply<F: fn() i64>(f: F) i64 { return f(); }\nfn main() i32 {\n  let want: i64 = 3;\n  let got = apply(fn() i64 { return apply(fn() i64 { return apply(fn() i64 { return apply(fn() i64 { return want + 39; }); }); }); });\n  unsafe exit(got as i32);\n}\n",
        42,
    );
}

// One closure node is one closure type in every instance of its generic function, but its environment
// holds what the instance binds: each instance's environment has its own size (one cached size made the
// larger instance write past the smaller's slot).
fn closure_env_per_instance(b: &mut h::ExitBatch) {
    b.add(
        "a closure capturing an array of a const parameter's length in two instances",
        M"(struct S<const N: usize> {
    a: [u8; N],
}
extend<const N: usize> S<N> {
    fn f(self: &Self) u32 {
        let big = self.a;
        let g = |i: usize| big[i] as u32;
        return g(0) + g(N - 1);
    }
}
fn main() i32 {
    let s = S::<4> { a: [1, 2, 3, 4] };
    let t = S::<64> { a: [5; 64] };
    return (s.f() + t.f()) as i32;
}
)",
        15,
    );
}

// A `dyn fn` type written in a function body names its signature node, which is the type's
// identity; emission read it after the body syntax was released (an out-of-bounds node read).
// The signature is module syntax now. Covered with a capturing closure, a closure without
// captures (its thunk calls the function, no env), a closure that owns a `String` (the boxed env
// frees it once), a `move` closure, and a `dyn fn` whose parameter is another `dyn fn` (its
// vtable block must follow the parameter's).
fn dyn_fn_types_in_bodies(b: &mut h::ExitBatch) {
    b.add(
        "dyn fn types in a body build",
        M"(fn run(f: &dyn fn(i32) i32, x: i32) i32 {
    return f(x);
}
fn main() i32 {
    let k = 7;
    let b: Box<dyn fn() i32> = || k;
    let g: &dyn fn(i32) i32 = &|x: i32| x + k;
    let plain = |x: i32| x * 2;
    let p: Box<dyn fn(i32) i32> = |x: i32| x + 1;
    let name = String::from_str("a heap string longer than twenty-three bytes");
    let c: Box<dyn fn() usize> = move || name.len();
    let nested: Box<dyn fn(&dyn fn(i32) i32) i32> = |f: &dyn fn(i32) i32| f(2);
    let total = b() + g(1) + run(&plain, 3) + p(4) + c() as i32 + c() as i32 + nested(&plain);
    return total - (7 + 8 + 6 + 5 + 88 + 4);
}
)",
        0,
    );
}

fn closure_captures_every_binding_kind(b: &mut h::ExitBatch) {
    // A closure environment must name EVERY kind of binding it can capture, not only `let`s and parameters:
    // a `for` induction variable, an iterator-`for` binding, an `if let` / switch-arm payload and a
    // struct-pattern shorthand must each emit a NAMED env field (`struct { int32_t; }` does not
    // compile). All five kinds are captured here, so the emitted C proves each field is named.
    exit_case(
        b,
        "closure captures for / iterator / if-let / switch-arm / struct-shorthand bindings",
        "fn apply<F: fn() i64>(f: F) i64 { return f(); }\nstruct P { pub a: i64, pub b: i64 }\nenum E { N, V(i64), }\nfn main() i32 {\n  let mut t: i64 = 0;\n  for i in 0..3 { t = t + apply(fn() i64 { return i; }); }\n  let mut v = Vector::<i64>::new();\n  v.push(4);\n  v.push(5);\n  for x in v.iter() { t = t + apply(fn() i64 { return *x; }); }\n  v.free();\n  let e = E::V(10);\n  if let V(n) = e { t = t + apply(fn() i64 { return n; }); }\n  switch e { V(n2) => { t = t + apply(fn() i64 { return n2; }); }, N => {}, }\n  let p = P { a: 6, b: 7 };\n  switch p { P { a, b } => { t = t + apply(fn() i64 { return a + b; }); }, }\n  unsafe exit(t as i32);\n}\n",
        45,
    );
}

const REF_MUTABILITY_MANGLES_APART_SRC: str = "fn peek<T>(v: &T) Option<&T> { return Option::<&T>::Some(v); }\nfn peek_mut<T>(v: &mut T) Option<&mut T> { return Option::<&mut T>::Some(v); }\nfn main() i32 {\n    let mut x = 41;\n    let m = peek_mut(&mut x).unwrap();\n    *m = *m + 1;\n    return *peek(&x).unwrap() - 42;\n}\n";

// `&T` and `&mut T` are DIFFERENT C types (`const T*` vs `T*`), so instances named by them must get
// different symbols: one name for both redefines the struct and conflicts on every method.
@test
fn ref_mutability_mangles_apart() {
    h::expect_c("the mutable instance takes its own symbol", REF_MUTABILITY_MANGLES_APART_SRC, "Option__ptrm_i32");
    h::expect_c("the read-only instance keeps the plain one", REF_MUTABILITY_MANGLES_APART_SRC, "Option__ptr_i32");
}

fn ref_mutability_mangles_apart_cases(b: &mut h::ExitBatch) {
    b.add("Option<&T> and Option<&mut T> coexist in one program", REF_MUTABILITY_MANGLES_APART_SRC, 0);
}

// `Deref` reaches past method dispatch: the `*` operator, field access, and a `&W` argument arriving
// at a `&Target` parameter all take the same hop `w.method()` already took.
fn deref_beyond_methods(b: &mut h::ExitBatch) {
    b.add(
        "the '*' operator uses Deref",
        "struct W { pub v: i32 }\nextend W as Deref<i32> { fn deref(self: &W) &i32 { return &self.v; } }\nfn main() i32 { let w = W { v: 6 }; return *w - 6; }\n",
        0,
    );
    b.add(
        "a '&W' argument reaches a '&Target' parameter",
        "struct W { pub v: i32 }\nextend W as Deref<i32> { fn deref(self: &W) &i32 { return &self.v; } }\nfn take(x: &i32) i32 { return *x; }\nfn main() i32 { let w = W { v: 6 }; return take(&w) - 6; }\n",
        0,
    );
    b.add(
        "'*' and fields work through Box",
        "struct P { pub v: i32 }\nfn main() i32 {\n    let b = Box::<i32>::new(5);\n    let p = Box::<P>::new(P { v: 4 });\n    return *b + p.v - 9;\n}\n",
        0,
    );
    b.add(
        "mutation reaches through deref_mut: field assign, '&mut' borrow, '&mut W' coercion",
        "struct P { pub v: i32 }\nfn bump(t: &mut P) { t.v += 1; }\nfn main() i32 {\n    let mut b = Box::<P>::new(P { v: 1 });\n    b.v = 5;\n    let r = &mut b.v;\n    *r += 1;\n    bump(&mut b);\n    return b.v - 7;\n}\n",
        0,
    );
    b.add(
        "a method through Deref still resolves",
        "struct P { pub v: i32 }\nextend P { pub fn peek(self: &P) i32 { return self.v; } }\nfn main() i32 {\n    let b = Box::<P>::new(P { v: 5 });\n    return b.peek() - 5;\n}\n",
        0,
    );
}

fn box_set_frees_the_previous_value(b: &mut h::ExitBatch) {
    b.add(
        "Box::set builds",
        "fn main() i32 {\n    let mut b = Box::<String>::new(String::from_str(\"a string long enough to live on the heap\"));\n    b.set(String::from_str(\"another string long enough for the heap\"));\n    return b.len() as i32;\n}\n",
        39,
    );
}

// A value of an unbounded type parameter owns: a generic body drops what it leaves behind (a
// parameter it never moves, a local, the value an early return or a `?` skips, the old value `*r = v`
// overwrites), and so do the std bodies built on the rule (`Option::filter` rejecting its payload,
// `Option::unwrap_or`'s unused default, `Map::insert`'s duplicate key). The strings are longer than
// 23 bytes, so each one is a heap block the fatal gate would report.
fn generic_values_left_behind_are_dropped(b: &mut h::ExitBatch) {
    b.add(
        "generic bodies that leave values behind build",
        "fn heap(tag: str) String {\n    let mut s = String::from_str(\"a heap string longer than twenty-three bytes: \");\n    s.push_str(tag);\n    return s;\n}\nfn drop_it<T>(x: T) {}\nfn local<T>(x: T) i32 {\n    let y = x;\n    return 1;\n}\nfn early<T>(a: T, b: T, first: bool) T {\n    if first {\n        return a;\n    }\n    return b;\n}\nfn set<T>(r: &mut T, v: T) {\n    *r = v;\n}\nfn tried<T>(x: T, o: Option<i32>) Option<i32> {\n    let v = o?;\n    drop_it(x);\n    return Option::<i32>::Some(v);\n}\nfn main() i32 {\n    drop_it(heap(\"param\"));\n    let n = local(heap(\"local\"));\n    let e = early(heap(\"kept\"), heap(\"skipped\"), true);\n    let mut s = heap(\"old\");\n    set(&mut s, heap(\"new\"));\n    let t = tried(heap(\"question\"), Option::<i32>::None);\n    let f = Option::<String>::Some(heap(\"filtered\")).filter(|x: &String| x.len() < 5);\n    let d = Option::<String>::Some(heap(\"some\")).unwrap_or(heap(\"default\"));\n    let mut m = Map::<String, i32>::new();\n    m.insert(heap(\"key\"), 1);\n    m.insert(heap(\"key\"), 2);\n    if n != 1 || !e.ends_with(\"kept\") || !s.ends_with(\"new\") || t.is_some() || f.is_some() || !d.ends_with(\"some\") || m.len() != 1 {\n        return 1;\n    }\n    return 0;\n}\n",
        0,
    );
}

// A method's `where T: Copy` on its extend's parameter holds in that method only: a sibling method
// still owns and drops its `T`.
fn scoped_where_copy_keeps_sibling_drops(b: &mut h::ExitBatch) {
    b.add(
        "a scoped where bound builds",
        "struct P<T> { pub n: i32 }\nextend<T> P<T> {\n    fn pad(self: &mut Self, v: T) where T: Copy { let a = v; let b = v; self.n = self.n + 2; }\n    fn keep(self: &mut Self, v: T) { let w = v; self.n = self.n + 1; }\n}\nfn main() i32 {\n    let mut p = P::<i32> { n: 0 };\n    p.pad(3);\n    let mut q = P::<String> { n: 0 };\n    q.keep(String::from_str(\"a heap string longer than twenty-three bytes\"));\n    return p.n + q.n - 3;\n}\n",
        0,
    );
}

const SCALAR_INSTANCE_DROPS_NOTHING_SRC: str = "@noinline\nfn drop_it<T>(x: T) {}\nfn main() i32 {\n    drop_it(5i64);\n    drop_it(String::from_str(\"a heap string longer than twenty-three bytes\"));\n    return 0;\n}\n";

// A generic body is elaborated once, so a drop is scheduled for every instance: the instance whose
// type owns nothing emits no code for it.
@test
fn scalar_instance_drops_nothing() {
    // The scalar instance's body is a bare return, whitespace aside.
    let c = h::compile_c(SCALAR_INSTANCE_DROPS_NOTHING_SRC);
    assert(c.ok());
    let t = unsafe str::from_cstr(c.code);
    let k = t.find("drop_it__i64(int64_t x) {");
    assert(k >= 0, "the scalar instance is emitted");
    let rest = t.slice(k as usize + 25, t.len());
    let body = rest.slice(0, rest.find("}") as usize).trim();
    assert(body == "return;", "the scalar instance is empty");
}

fn scalar_instance_drops_nothing_cases(b: &mut h::ExitBatch) {
    // The owning instance frees its parameter: the run passes the harness's fatal leak gate.
    b.add("both instances run", SCALAR_INSTANCE_DROPS_NOTHING_SRC, 0);
}

fn leak_tracker_reports_over_aligned_blocks(b: &mut h::ExitBatch) {
    // Over-aligned blocks take the platform's aligned allocation, not malloc: the tracker still
    // records them, so a leaked Box and Vector of a 64-aligned type fail the fatal gate.
    b.add(
        "leaked over-aligned blocks build",
        "@align(64)\nstruct Big { pub v: i64 }\nfn main() i32 {\n    let b = Box::<Big>::new(Big { v: 3 });\n    let mut v = Vector::<Big>::new();\n    v.push(Big { v: 4 });\n    forget(b);\n    forget(v);\n    return 0;\n}\n",
        23,
    );
}

fn panic_parts_joins_its_message_cases(b: &mut h::ExitBatch) {
    b.add_trap(
        "a run-time panic_parts",
        "fn main(argv: Vector<str>) i32 {\n    if argv.len() > 0 {\n        panic_parts(Reflect::type_info::<Vector<u8>>().qualified_name, \"[i]: tail\");\n    }\n    return 0;\n}\n",
        "panic: Vector<u8>[i]: tail",
    );
}

// The markers are the prelude's declarations, not their names: a program's own `Free` interface is an
// ordinary interface, so its `free` runs only where called.
fn a_program_interface_named_free_is_not_the_marker(b: &mut h::ExitBatch) {
    b.add(
        "a program's Free interface builds",
        "static mut FREED: i32 = 0;\ninterface Free {\n    fn free(self: &mut Self);\n}\nstruct S {\n    pub n: i32,\n}\nextend S as Free {\n    pub fn free(self: &mut Self) {\n        unsafe FREED += 1;\n    }\n}\nfn main() i32 {\n    {\n        let s = S { n: 1 };\n        let _ = s.n;\n    }\n    return unsafe FREED;\n}\n",
        0,
    );
}

fn box_reaches_a_generic_reference_param_unchanged(b: &mut h::ExitBatch) {
    // A `&Box<String>` argument binds a generic `&T` param to the Box itself: a derived Clone's
    // per-field helper and a plain generic fn both receive the Box, never its pointee.
    b.add(
        "derived Clone over a Box field builds",
        "@derive(Clone)\nstruct S {\n    pub b: Box<String>,\n    pub n: i32,\n}\nfn same<T: Eq>(a: &T, b: &T) bool { return a.eq(b); }\nfn main() i32 {\n    let a = S { b: Box::<String>::new(String::from_str(\"a string long enough to live on the heap\")), n: 3 };\n    let c = a.clone();\n    if !same(&a.b, &c.b) { return 1; }\n    return c.b.len() as i32 + c.n - a.n;\n}\n",
        40,
    );
}

// `@derive` on a type with lifetime parameters conforms every instance: the extend takes the type's
// lifetimes (`extend<'a, T> Tag<'a, T> as Eq {}`), so the derived `eq` compares a borrowed `str` field.
fn derive_takes_lifetime_parameters(b: &mut h::ExitBatch) {
    b.add(
        "a derived conformance of a lifetime-parameterized type builds",
        "@derive(Eq, Copy)\nstruct Tag<'a, T: Copy> {\n    pub name: str<'a>,\n    pub v: T,\n}\nfn twice<C: Copy>(c: C) (C, C) {\n    return (c, c);\n}\nfn main() i32 {\n    let s = String::from_str(\"ab\");\n    let a = Tag::<i32> { name: s.as_str(), v: 1 };\n    let (b, c) = twice(Tag::<i32> { name: \"ab\", v: 1 });\n    return (a == b) as i32 + (b == c) as i32 + (a != Tag::<i32> { name: \"ab\", v: 2 }) as i32 - 3;\n}\n",
        0,
    );
}

// `From<[]T>` on the containers: an array literal coerces to the slice, so a list of elements builds a
// container through `.into()` or the explicit `from`. The slice BORROWS, so elements are cloned in and
// the source keeps its own: a Free element type must not end up with two owners.
fn container_from_list(b: &mut h::ExitBatch) {
    b.add(
        "a Vector comes from a list of elements",
        "fn main() i32 {\n    let v: Vector<i32> = [1, 2, 3, 4, 5].into();\n    let mut t = 0;\n    for i in 0..v.len() { t = t + *v.at(i); }\n    return t - 15;\n}\n",
        0,
    );
    b.add(
        "the explicit 'from' names the same conversion",
        "fn main() i32 {\n    let v = Vector::<i32>::from([1, 2, 3]);\n    return (v.len() as i32) - 3;\n}\n",
        0,
    );
    b.add(
        "a Set collapses duplicates",
        "fn main() i32 {\n    let s: Set<i32> = [1, 2, 2, 3].into();\n    return (s.len() as i32) - 3;\n}\n",
        0,
    );
    b.add(
        "a Map comes from a list of pairs",
        "fn main() i32 {\n    let m: Map<i32, i32> = [(1, 10), (2, 20)].into();\n    return (m.len() as i32) - 2 + *m.get(&2).unwrap() - 20;\n}\n",
        0,
    );
    b.add(
        "a Free element type is cloned in, not shared",
        "fn main() i32 {\n    let v: Vector<String> = [String::from_str(\"ab\"), String::from_str(\"cde\")].into();\n    return (v.at(0).len() + v.at(1).len()) as i32 - 5;\n}\n",
        0,
    );
}

// A monomorphized body asks of EVERY identifier whether it is a bound const-generic parameter, and the
// answer must not be read from the current module's node pool with the referenced decl's node id, which
// is only that module's id when the decl is local. A call to any prelude function from inside a generic
// body (`panic` is the one std itself needs) indexed this Ast with the prelude's node id and read past
// the end of it. Any generic fn calling any imported fn is enough.
fn prelude_call_inside_generic_body(b: &mut h::ExitBatch) {
    b.add(
        "a prelude call in a generic body",
        "fn pick<T>(v: T, take: bool) T {\n    if !take { panic(\"no\"); }\n    return v;\n}\nfn main() i32 { return pick(0, true); }\n",
        0,
    );
    b.add(
        "two instantiations of the same body",
        "fn pick<T>(v: T, take: bool) T {\n    if !take { panic(\"no\"); }\n    return v;\n}\nfn main() i32 { return pick(0, true) + pick(0i64, true) as i32; }\n",
        0,
    );
    b.add(
        "a real const-generic parameter still resolves",
        "fn width<const N: usize>(a: &Array<i32, N>) usize {\n    if N == 0 { panic(\"empty\"); }\n    return N;\n}\nfn main() i32 {\n    let mut a = Array::<i32, 3>::new();\n    let r = width(&a) as i32 - 3;\n    a.free();\n    return r;\n}\n",
        0,
    );
}

// The small-string budget is `sizeof(StringLarge) - 1`, so it MUST follow the pointer width: the union's
// last byte carries the discriminant, and it is the top byte of `cap` only while the two layouts are the
// same size. Written out as 23 it was right on a 64-bit target and wrong on wasm32, where the byte fell
// outside `cap` entirely and every heap string read back as inline: printing its own header. Checked
// through the public API, so it holds at whatever width the suite runs on.
fn sso_budget_follows_pointer_width(b: &mut h::ExitBatch) {
    b.add(
        "the inline budget is the heap layout minus its discriminant byte",
        "fn main() i32 {\n    let mut s = String::new();\n    let cap = s.capacity();\n    if cap != sizeof(usize) * 3 - 1 { return 1; }\n    for _i in 0..cap { s.push_byte(b'x'); }\n    if s.capacity() != cap || s.len() != cap { return 2; }\n    s.push_byte(b'y');\n    if s.capacity() <= cap || s.len() != cap + 1 { return 3; }\n    if !s.as_str().ends_with(\"xy\") { return 4; }\n    s.free();\n    return 0;\n}\n",
        0,
    );
}

// A const-generic parameter in an ARRAY LENGTH position, inferred from the argument. The lowered parameter
// type cannot carry the binding (`[T; N]` interns with length 0 while N is unbound), so it is read from the
// parameter's type node, and from the argument literal's own element count, since that literal is typed
// against this very parameter and would otherwise also be length 0. An inferred call must not emit `f__v` with a
// bare `N` left in the C.
fn const_generic_array_length_inferred(b: &mut h::ExitBatch) {
    b.add(
        "inferred from an array literal",
        "fn width<const N: usize>(a: [i32; N]) usize { return N; }\nfn main() i32 { return width([1, 2, 3]) as i32 - 3; }\n",
        0,
    );
    b.add(
        "inferred from a typed local",
        "fn width<const N: usize>(a: [i32; N]) usize { return N; }\nfn main() i32 {\n    let a: [i32; 2] = [1, 2];\n    return width(a) as i32 - 2;\n}\n",
        0,
    );
    b.add(
        "two lengths make two instances",
        "fn width<const N: usize>(a: [i32; N]) usize { return N; }\nfn main() i32 { return (width([1]) + width([1, 2, 3, 4])) as i32 - 5; }\n",
        0,
    );
    b.add(
        "an explicit argument still wins",
        "fn width<const N: usize>(a: [i32; N]) usize { return N; }\nfn main() i32 { return width::<3>([1, 2, 3]) as i32 - 3; }\n",
        0,
    );
}

// A narrower number in a wider tuple slot keeps its own type and converts at the store, as in an array
// or a field: an element, a field, a dereference and a call result.
fn tuple_slots_widen_their_numbers(b: &mut h::ExitBatch) {
    b.add(
        "tuple slots widen",
        "struct P {\n    pub x: i16,\n}\n\nfn g(k: i16) i16 {\n    return -5 * k;\n}\n\nfn main(args: Vector<str>) i32 {\n    let k = args.len() as i16;\n    let ia: [i16; 4] = [300, -32768, 32767, -5 * k];\n    let i = args.len() + 2;\n    let v = ia[0..4];\n    let p = P { x: -7 * k };\n    let r = &p.x as *const i16;\n    let a: (i32, i64) = unsafe (ia[i], ia[i - 1]);\n    let b: (i32, i64) = (v[i], v[1]);\n    let c: (i32, i64) = (p.x, unsafe *r);\n    let d: (i32, i64) = (g(k), g(k + 1));\n    if a.0 != -5 || a.1 != 32767 || b.0 != -5 || b.1 != -32768 || c.0 != -7 || c.1 != -7 || d.0 != -5 || d.1 != -10 {\n        return 1;\n    }\n    return 0;\n}\n",
        0,
    );
}

fn names_that_are_standard_macros(b: &mut h::ExitBatch) {
    // Fields, payload members, locals, parameters, functions, consts and enum tags spelled like macros
    // of the standard headers every TU includes (complex.h `I`, errno.h `errno` and `EPERM`, stdio.h
    // `EOF` and `stdin`, stddef.h `NULL`, stdlib.h `EXIT_FAILURE`, tgmath.h `log`) get escaped C
    // names; an extern keeps its C name (`sqrt`).
    exit_case(
        b,
        "standard macro names",
        "extern \"C\" { fn sqrt(x: f64) f64; }\nenum P { I(i32), errno(i32), EOF { log: i32, NULL: i32 } }\nenum EXIT { SUCCESS, FAILURE }\nstruct S { pub I: i32, pub errno: i32, pub stdin: i32, pub INFINITY: i32, pub log: fn(i32) i32 }\nfn twice(v: i32) i32 { return v * 2; }\nfn I(errno: i32) i32 { let EOF = errno + 1; let NULL = EOF; return NULL; }\nfn log(x: i32) i32 { return x + 1; }\nconst EPERM: i32 = 3;\nfn main() i32 {\n    let s = S { I: 1, errno: 2, stdin: 3, INFINITY: 4, log: twice };\n    let bool = s.I + s.errno + s.stdin + s.INFINITY;\n    let p = P::EOF { log: 4, NULL: 5 };\n    let q = switch p { I(v) => v, errno(v) => v, EOF { log, NULL } => log + NULL };\n    let z = switch EXIT::FAILURE { SUCCESS => 0, FAILURE => 1 };\n    let r = unsafe sqrt(16.0) as i32;\n    unsafe exit(bool + q + z + I(1) + (s.log)(3) + log(1) + EPERM + r);\n}\n",
        37,
    );
}

fn names_that_c_headers_declare(b: &mut h::ExitBatch) {
    // Root-module items spelled like functions and types the included C headers declare (stdlib.h
    // `malloc`, `abs`, `exit` and `free`, stdio.h `printf` and `FILE`, time.h `tm`) get escaped C
    // names; an extern keeps its C name (`llabs`).
    b.add(
        "C library names",
        "extern \"C\" { fn llabs(x: i64) i64; }\nstruct FILE { pub fd: i32 }\nstruct tm { pub h: i32 }\nfn malloc(n: usize) usize { return n + 1; }\nfn abs(x: i32) i32 { if x < 0 { return 0 - x; } return x; }\nfn printf(x: i32) i32 { return x * 2; }\nfn exit(code: i32) i32 { return code + 3; }\nfn free(f: FILE) i32 { return f.fd; }\nfn time() tm { return tm { h: 7 }; }\nfn main() i32 {\n    let f = FILE { fd: 4 };\n    let l = unsafe llabs(-5) as i32;\n    return malloc(1) as i32 + abs(-3) + printf(5) + exit(1) + free(f) + time().h + l;\n}\n",
        35,
    );
}

// A use that reads an array constant as a slice types the use node as the slice, not the constant:
// the constant keeps its array storage, so an index into it and a slice view of it both work.
fn array_const_read_as_slice_keeps_array_storage(b: &mut h::ExitBatch) {
    b.add(
        "a slice view and an index of one array constant",
        "const NAMES: [str<'static>; 3] = [\"x\", \"yy\", \"zzz\"];\nfn main() i32 {\n    let n: []str = NAMES;\n    return (NAMES[2].len() + n.len()) as i32 - 6;\n}\n",
        0,
    );
}

// A `[]'static str` result views a constant array: it outlives every caller.
fn static_slice_result(b: &mut h::ExitBatch) {
    b.add(
        "a function returns a 'static slice of a constant",
        "const NAMES: [str<'static>; 3] = [\"x\", \"yy\", \"zzz\"];\nfn names() []'static str<'static> { return NAMES; }\nfn main() i32 {\n    let n = names();\n    return (n.len() + n[1].len()) as i32 - 5;\n}\n",
        0,
    );
}

// `?` consumes its carrier: the payload moves out (a Free payload too), the error or None path
// propagates, and every heap block is freed exactly once, including a converted error.
fn question_moves_a_free_payload(b: &mut h::ExitBatch) {
    b.add(
        "? on Option and Result with String payloads",
        M"(fn heap(tag: str) String {
    let mut s = String::from_str("a heap string longer than twenty-three bytes: ");
    s.push_str(tag);
    return s;
}
struct AppErr { pub msg: String }
extend AppErr as From<String> {
    fn from(value: String) AppErr { return AppErr { msg: value }; }
}
fn mk(ok: bool) Option<String> {
    if ok { return Option::<String>::Some(heap("o")); }
    return Option::<String>::None;
}
fn mkr(ok: bool) Result<String, String> {
    if ok { return Result::<String, String>::Ok(heap("ok")); }
    return Result::<String, String>::Err(heap("err"));
}
fn opt(ok: bool) Option<usize> {
    let s = mk(ok)?;
    return Option::<usize>::Some(s.len());
}
fn res(ok: bool) Result<usize, String> {
    let s = mkr(ok)?;
    return Result::<usize, String>::Ok(s.len());
}
fn conv(ok: bool) Result<String, AppErr> {
    let r = mkr(ok);
    let s = r?;
    return Result::<String, AppErr>::Ok(s);
}
fn main() i32 {
    let a = opt(true);
    let b = opt(false);
    let c = res(true);
    let d = res(false);
    let e = conv(true);
    let f = conv(false);
    let fl = switch f {
        Ok(_) => 0,
        Err(x) => x.msg.len(),
    };
    if a.unwrap() != 47 || b.is_some() || c.is_err() || d.is_ok() || e.is_err() || fl != 49 {
        return 1;
    }
    return 0;
})",
        0,
    );
    b.add(
        "? From conversion into larger owned error struct",
        M"(fn heap(tag: str) String {
    let mut s = String::from_str("converted error payload longer than twenty-three bytes: ");
    s.push_str(tag);
    return s;
}
struct BigErr {
    pub code: i32,
    pub detail: String,
    pub extra: i64,
}
extend BigErr as From<i32> {
    fn from(code: i32) BigErr {
        return BigErr { code: code * 10 + 7, detail: heap("i32"), extra: 999 };
    }
}
extend BigErr as From<String> {
    fn from(msg: String) BigErr {
        let len = msg.len() as i64;
        return BigErr { code: 42, detail: msg, extra: len };
    }
}
fn fail_i32(ok: bool) Result<i64, i32> {
    if ok { return Result::<i64, i32>::Ok(123); }
    return Result::<i64, i32>::Err(5);
}
fn fail_str(ok: bool) Result<i64, String> {
    if ok { return Result::<i64, String>::Ok(456); }
    return Result::<i64, String>::Err(heap("str"));
}
fn run_from_i32(ok: bool) Result<i64, BigErr> {
    let v = fail_i32(ok)?;
    return Result::<i64, BigErr>::Ok(v + 1);
}
fn run_from_str(ok: bool) Result<i64, BigErr> {
    let v = fail_str(ok)?;
    return Result::<i64, BigErr>::Ok(v + 2);
}
fn main() i32 {
    if run_from_i32(true).unwrap() != 124 {
        return 1;
    }
    let bad1 = switch run_from_i32(false) {
        Ok(_) => true,
        Err(e) => e.code != 57 || e.extra != 999 || e.detail.as_str() != "converted error payload longer than twenty-three bytes: i32",
    };
    if bad1 {
        return 2;
    }
    if run_from_str(true).unwrap() != 458 {
        return 3;
    }
    let bad2 = switch run_from_str(false) {
        Ok(_) => true,
        Err(e) => e.code != 42 || e.extra != 59 || e.detail.as_str() != "converted error payload longer than twenty-three bytes: str",
    };
    if bad2 {
        return 4;
    }
    return 0;
})",
        0,
    );
}

// A `for` over an array literal lowers like one over a bound array. By value, the loop consumes the
// array: each element moves into the binding and is freed at the end of its iteration, and `break`,
// `return` and an outer `break` free the elements the loop did not reach.
fn for_over_array_literal(b: &mut h::ExitBatch) {
    b.add(
        "for over Copy and Free array literals",
        M"(fn heap(tag: str) String {
    let mut s = String::from_str("a heap string longer than twenty-three bytes: ");
    s.push_str(tag);
    return s;
}
fn first_longer(limit: usize) usize {
    for s in [heap("a"), heap("bb"), heap("ccc")] {
        if s.len() > limit {
            return s.len();
        }
    }
    return 0;
}
fn main() i32 {
    let mut t: i32 = 0;
    for x in [1, 2, 3] {
        t += x;
    }
    let mut n: usize = 0;
    for s in [heap("a"), heap("bb")] {
        n += s.len();
    }
    let arr = [heap("x"), heap("yy"), heap("zzz")];
    let mut k: usize = 0;
    for s in arr {
        k += 1;
        if s.len() == 48 {
            break;
        }
    }
    let mut c: usize = 0;
    for s in [heap("p"), heap("q"), heap("r")] {
        c += 1;
        if c == 1 {
            continue;
        }
        if s.len() == 0 {
            return 9;
        }
    }
    let mut m: usize = 0;
    'outer: for i in 0..2usize {
        for s in [heap("u"), heap("v")] {
            m += s.len() + i;
            break 'outer;
        }
    }
    if t != 6 || n != 95 || k != 2 || c != 3 || first_longer(47) != 48 || m != 47 {
        return 1;
    }
    return 0;
})",
        0,
    );
}

// An array literal of untyped elements (`null`) takes its element type from the others or from the
// context: a struct field, a return, an argument, an assignment or an annotation.
@test
fn null_array_elements_take_the_expected_type() {
    h::expect_err_msg(
        "null elements with no expected type",
        "fn main() i32 {\n    let y = [null, null];\n    return 0;\n}\n",
        "cannot infer the element type of an array literal of 'null'; annotate the pointer type",
    );
}

fn null_array_elements_take_the_expected_type_cases(b: &mut h::ExitBatch) {
    b.add(
        "null elements of pointer arrays",
        M"(struct H { pub hs: [*mut i32; 2], pub w: i32 }
fn mk() [*mut i32; 2] { return [null, null]; }
fn nulls(x: [*mut i32; 2]) bool { return x[0] == null && x[1] == null; }
fn main() i32 {
    let mut v = 5;
    let p: *mut i32 = &mut v;
    let h = H { hs: [null, p], w: 0 };
    let a: [*mut i32; 2] = [null, null];
    let b = [null, p];
    let mut k = mk();
    if !nulls(k) { return 3; }
    k = [null, null];
    if !nulls(mk()) || !nulls([null, null]) || !nulls(a) || !nulls(k) { return 1; }
    if b[0] != null || h.hs[0] != null { return 2; }
    return unsafe *h.hs[1] - 5 + h.w;
}
)",
        0,
    );
}

// `[]` takes its element type from an expected array or slice. A zero-length array (a constant, a
// local, a parameter, one read through a reference) viewed as a slice, whole or by an empty range,
// points at the aligned zero-size sentinel with length 0: C has no zero-length object to point at.
@test
fn zero_length_array_views() {
    h::expect_c(
        "the view of a zero-length constant",
        M"(const NONE: [i32; 0] = [];
fn view() Slice<'static, i32> { return NONE; }
fn main() i32 { return view().len() as i32; }
)",
        ".ptr = ((void *)&__sc_zst_4), .len = 0 }",
    );
    h::expect_c(
        "an empty range of a zero-length local",
        M"(fn main() i32 {
    let e: [i32; 0] = [];
    let g: []i32 = e[0..0];
    return g.len() as i32;
}
)",
        "{ .ptr = ((int32_t *)((void *)&__sc_zst_",
    );
}

fn zero_length_array_views_cases(b: &mut h::ExitBatch) {
    b.add(
        "zero-length arrays as slices",
        M"(const NONE: [i32; 0] = [];
const EMPTY: []i32 = [];
fn view() Slice<'static, i32> { return NONE; }
fn take(a: [i32; 0]) usize { let s: []i32 = a; return s.len(); }
fn main() i32 {
    let e: [i32; 0] = [];
    let t: []i32 = e;
    let u: []i32 = [];
    let r = &NONE;
    let w: []i32 = *r;
    let g: []i32 = e[0..0];
    for x in view() { return x; }
    return (view().len() + t.len() + u.len() + take(NONE) + w.len() + EMPTY.len() + g.len()) as i32;
}
)",
        0,
    );
}

const NEGATIVE_CONST_GENERIC_ARGUMENTS_SRC: str = M"(struct S<const N: i64> { pub x: i32 }
extend<const N: i64> S<N> { fn n(self: &Self) i64 { return N; } }
fn g<const N: i64>() i64 { return N; }
fn u<const N: u64>() u64 { return N; }
fn main() i32 {
    let s = S::<{-3}> { x: 1 };
    let t = S::<3> { x: 2 };
    let m = S::<{-9223372036854775807 - 1}> { x: 3 };
    if s.n() != -3 || t.n() != 3 || g::<{-5}>() != -5 || m.n() != -9223372036854775807 - 1 { return 1; }
    if u::<18446744073709551615>() != 18446744073709551615 { return 2; }
    return s.x + t.x + m.x - 6;
}
)";

// Negative const-generic arguments mangle to identifiers (`n` for the minus sign), distinct from the
// positive ones, and i64::MIN is spelled as a C expression.
@test
fn negative_const_generic_arguments() {
    h::expect_c("a negative argument mangles with n", NEGATIVE_CONST_GENERIC_ARGUMENTS_SRC, "S__n3");
}

fn negative_const_generic_arguments_cases(b: &mut h::ExitBatch) {
    b.add("negative const arguments", NEGATIVE_CONST_GENERIC_ARGUMENTS_SRC, 0);
}

const GENERIC_EXTEND_ASSOCIATED_CONSTANTS_SRC: str = M"(struct W<T> { pub x: T }
struct P { pub a: i32, pub b: i32 }
extend<T> W<T> {
    pub const K: i32 = 5;
    pub const S: usize = sizeof(T);
    pub const Z: T = 0 as T;
    pub const PP: P = P { a: sizeof(T) as i32, b: 7 };
    pub const NAME: str = "w";
    pub fn s(self: &Self) usize { return W::<T>::S; }
}
const X: usize = W::<u64>::S;
static_assert(W::<u16>::S == 2);
fn g<U>() usize { return W::<U>::S + W::<W<U>>::S; }
fn main() i32 {
    let w = W::<u32> { x: 1 };
    let p = W::<u16>::PP;
    let r = &W::<u8>::S;
    if W::<u8>::K != 5 || X != 8 || w.s() != 4 || g::<u64>() != 16 || g::<u8>() != 2 { return 1; }
    if W::<i64>::Z != 0 || p.a != 2 || p.b != 7 || W::<u8>::NAME.len() != 1 || *r != 1 { return 2; }
    return 0;
}
)";

// A generic extend's associated constant has a value per instance: its initializer may depend on the
// extend's parameters, it folds in constant contexts, and each instance is its own static datum.
@test
fn generic_extend_associated_constants() {
    h::expect_c("one datum per instance", GENERIC_EXTEND_ASSOCIATED_CONSTANTS_SRC, "int32_t W__u8__K = 5;");
    h::expect_err_msg(
        "an instance is required",
        "struct W<T> { pub x: T }\nextend<T> W<T> { pub const K: i32 = 5; }\nfn main() i32 { return W::K; }\n",
        "cannot infer the generic arguments of associated constant 'K'; give explicit type arguments",
    );
    h::expect_err_msg(
        "the extend's bounds hold",
        "struct W<T> { pub x: T }\nextend<T: Copy> W<T> { pub const K: i32 = 5; }\nfn main() i32 { return W::<String>::K; }\n",
        "cannot use 'W<String<Global>>::K': unsatisfied interface bounds",
    );
}

fn generic_extend_associated_constants_cases(b: &mut h::ExitBatch) {
    b.add("generic extend constants", GENERIC_EXTEND_ASSOCIATED_CONSTANTS_SRC, 0);
}

const U64_CONST_GENERIC_ARGUMENTS_SRC: str = M"(struct U<const N: u64> { pub x: i32 }
extend<const N: u64> U<N> {
    pub fn n(self: &Self) u64 { return N; }
    pub fn big(self: &Self) bool { return N > 5; }
}
struct I<const N: i64> { pub x: i32 }
const fn half<const N: u64>() u64 { return N / 2; }
fn main() i32 {
    let u: U<18446744073709551615> = U::<{u64::MAX}> { x: 0 };
    let h = U::<{u64::MAX / 2}> { x: 0 };
    let t = U::<{9223372036854775807 + 1}> { x: 0 };
    let i = I::<{-9223372036854775807 - 1}> { x: 0 };
    static_assert(half::<18446744073709551615>() == 9223372036854775807);
    if u.n() != 18446744073709551615 || !u.big() || h.n() != 9223372036854775807 { return 1; }
    if t.n() != 9223372036854775808 { return 2; }
    return u.x + h.x + t.x + i.x;
}
)";

// A u64 const-generic argument above i64::MAX keeps its value: the same instance whatever spells
// it, u64 arithmetic in a closed form, its own symbol, and an argument outside the parameter's
// type is an error.
@test
fn u64_const_generic_arguments() {
    h::expect_c("u64::MAX spells its value", U64_CONST_GENERIC_ARGUMENTS_SRC, "U__18446744073709551615");
    h::expect_c("2^63 as u64", U64_CONST_GENERIC_ARGUMENTS_SRC, "U__9223372036854775808");
    h::expect_c("-2^63 as i64", U64_CONST_GENERIC_ARGUMENTS_SRC, "I___n9223372036854775808");
    h::expect_err_msg(
        "a negative u64 argument",
        "struct U<const N: u64> { pub x: i32 }\nfn main() i32 { let u = U::<{0 - 1}> { x: 0 }; return u.x; }\n",
        "const generic argument -1 is out of range for 'u64'",
    );
    h::expect_err_msg(
        "a u64 value for an i64 parameter",
        "struct I<const N: i64> { pub x: i32 }\nfn main() i32 { let i: I<18446744073709551615> = I::<5> { x: 0 }; return i.x; }\n",
        "const generic argument 18446744073709551615 is out of range for 'i64'",
    );
    h::expect_err_msg(
        "a byte parameter",
        "struct B<const N: u8> { pub x: i32 }\nfn main() i32 { let b = B::<300> { x: 0 }; return b.x; }\n",
        "const generic argument 300 is out of range for 'u8'",
    );
}

fn u64_const_generic_arguments_cases(b: &mut h::ExitBatch) {
    b.add("u64 const arguments", U64_CONST_GENERIC_ARGUMENTS_SRC, 0);
}

const TYPED_CONST_GENERIC_EXPRESSIONS_SRC: str = M"(struct U<const N: u64> { pub x: i32 }
extend<const N: u64> U<N> { pub fn n(self: &Self) u64 { return N; } }
struct I<const N: i64> { pub x: i32 }
extend<const N: i64> I<N> { pub fn n(self: &Self) i64 { return N; } }
struct S<const N: i8> { pub x: i32 }
extend<const N: i8> S<N> { pub fn n(self: &Self) i8 { return N; } }
fn dec<const N: u64>() u64 { let u = U::<{N - 1}> { x: 0 }; return u.n(); }
fn rev<const N: u64>() u64 { let u = U::<{u64::MAX - N}> { x: 0 }; return u.n(); }
fn dbl<const N: u64>() u64 { let u = U::<{N * 2}> { x: 0 }; return u.n(); }
fn scale<const N: i64>() i64 { let i = I::<{N * 2000000000}> { x: 0 }; return i.n(); }
fn low<const N: i8>() i8 { let s = S::<{N - 1}> { x: 0 }; return s.n(); }
fn wide<const N: u8>() U<N> { return U::<N> { x: 3 }; }
fn wide1<const N: u8>() u64 { let u = U::<{N + 1}> { x: 0 }; return u.n(); }
fn main() i32 {
    if dec::<18446744073709551615>() != 18446744073709551614 || rev::<1>() != 18446744073709551614 { return 1; }
    if dbl::<4611686018427387904>() != 9223372036854775808 { return 2; }
    if scale::<3>() != 6000000000 || scale::<{-4}>() != -8000000000 { return 3; }
    if low::<{-127}>() != -128 { return 4; }
    let w: U<7> = wide::<7>();
    if w.n() != 7 || wide1::<254>() != 255 { return 5; }
    return w.x - 3;
}
)";

// Const-generic values and forms carry their parameter's integer type: a form computes in its
// parameters' type (a u64 form holds u64 constants and values, an i8 one reaches -128), a narrower
// parameter widens into a wider one's position with one instance whatever spells it, and a large
// scale factor is an ordinary coefficient.
@test
fn typed_const_generic_expressions() {
    h::expect_c("a u64 form value past i64::MAX", TYPED_CONST_GENERIC_EXPRESSIONS_SRC, "U__18446744073709551614");
    h::expect_c("2^63 from a u64 form", TYPED_CONST_GENERIC_EXPRESSIONS_SRC, "U__9223372036854775808");
    h::expect_c("an i8 form at its minimum", TYPED_CONST_GENERIC_EXPRESSIONS_SRC, "S__n128");
    h::expect_err_msg(
        "a wider parameter in a narrower one's position",
        "struct B<const N: u8> { pub x: i32 }\nfn f<const N: u64>() i32 { let b = B::<N> { x: 0 }; return b.x; }\nfn main() i32 { return f::<1>(); }\n",
        "mismatched types: expected 'u8', found 'u64'",
    );
    h::expect_err_msg(
        "a form's literal outside its type",
        "struct B<const N: u8> { pub x: i32 }\nfn f<const N: u8>() i32 { let b = B::<{N + 300}> { x: 0 }; return b.x; }\nfn main() i32 { return f::<1>(); }\n",
        "integer literal is out of range for 'u8'",
    );
    h::expect_err_msg(
        "a count outside the inferred parameter's type",
        "fn f<const N: u8>(a: [i32; N]) usize { return sizeof(a); }\nfn main() i32 { let a = [0; 300]; return f(a) as i32; }\n",
        "const generic argument 300 is out of range for 'u8'",
    );
    h::expect_err_msg(
        "a value outside the parameter bound through a wider position",
        "struct B<const M: u64> { pub x: i32 }\nfn g<const K: u8>(b: B<K>) i32 { return b.x; }\nfn main() i32 { let b = B::<300> { x: 0 }; return g(b); }\n",
        "const generic argument 300 is out of range for 'u8'",
    );
}

fn typed_const_generic_expressions_cases(b: &mut h::ExitBatch) {
    b.add("typed const forms", TYPED_CONST_GENERIC_EXPRESSIONS_SRC, 0);
}

// A const-generic expression is one type however it is spelled (`{N * 2 - N}` is `N`), and every
// step of it computes in its type: between constants the checker decides the step, and a floored
// division that no instantiation makes negative, an exact division and an alias whose steps fit
// are accepted.
@test
fn const_generic_steps_at_compile_time() {
    h::expect_err_msg(
        "a step between constants",
        "struct F<const N: u64> { pub v: i32 }\nconst K: u64 = 18446744073709551615;\nfn main() i32 {\n    let a = F::<{K * 2 - K}> { v: 1 };\n    return a.v;\n}\n",
        "error: const expression {K * 2} overflows u64\n--> <harness>:4:18",
    );
    h::expect_err_msg(
        "an alias step under constant arguments",
        "struct F<const N: u64> { pub v: i32 }\ntype A<const M: u64> = F<{M * 2 - M}>;\nfn main() i32 {\n    let c: A<18446744073709551615> = F::<18446744073709551615> { v: 1 };\n    return c.v;\n}\n",
        "error: const expression {M * 2} overflows u64\n--> <harness>:4:12",
    );
    h::expect_err_msg(
        "an alias scaling a divided argument",
        "struct F<const N: u64> { pub v: i32 }\ntype A<const M: u64> = F<{M * 2 + 1}>;\nfn f<const N: u64>() i32 {\n    let x = A::<{(N + 7) / 8}> { v: 1 };\n    return x.v;\n}\nfn main() i32 {\n    return f::<17>();\n}\n",
        "error: const expression {M * 2} of alias 'A' has no linear form for these arguments\n--> <harness>:4:13",
    );
}

fn const_generic_steps_at_compile_time_cases(b: &mut h::ExitBatch) {
    b.add(
        "steps that fit",
        M"(struct F<const N: u64> { pub v: i32 }
extend<const N: u64> F<N> { pub fn n(self: &Self) u64 { return N; } }
struct G<const N: i64> { pub v: i32 }
extend<const N: i64> G<N> { pub fn n(self: &Self) i64 { return N; } }
type A<const M: u64> = F<{M * 2 - M}>;
fn same<const N: u64>() F<N> { let x: F<{N * 2 - N}> = F::<N> { v: 5 }; return x; }
fn half<const N: u64>() u64 { let x = F::<{N * 2 - N}> { v: 1 }; return x.n(); }
fn exact<const N: i64>() i64 { let g = G::<{(2 * N - 4) / 2}> { v: 0 }; return g.n(); }
fn floor<const N: i64>() i64 { let g = G::<{(N - 10) / 4}> { v: 0 }; return g.n(); }
fn via<const N: u64>() u64 { let a = A::<N> { v: 0 }; return a.n(); }
fn main() i32 {
    if same::<7>().n() != 7 || half::<9223372036854775807>() != 9223372036854775807 { return 1; }
    if exact::<1>() != -1 || floor::<14>() != 1 || floor::<10>() != 0 { return 2; }
    if via::<9223372036854775807>() != 9223372036854775807 { return 3; }
    let c: A<5> = F::<5> { v: 0 };
    return c.v;
}
)",
        0,
    );
}

const LOCAL_CONSTANTS_USE_GENERIC_PARAMETERS_SRC: str = M"(struct W<T> { pub x: T }
extend<T> W<T> {
    pub fn s(self: &Self) usize { const Z: usize = sizeof(T) * 2; return Z; }
}
fn g<T>() usize { const S: usize = sizeof(T); return S; }
fn h<T, const N: usize>() usize { const K: usize = sizeof(T) * N; const L: usize = 7; let r = &K; return *r + L; }
const fn c<T>() usize { const S: usize = sizeof(T) + 1; return S; }
static_assert(c::<u32>() == 5);
fn main() i32 {
    let w = W::<u16> { x: 1 };
    if g::<u8>() != 1 || g::<u64>() != 8 || h::<u32, 3>() != 19 || w.s() != 4 || c::<u8>() != 2 { return 1; }
    return 0;
}
)";

// A local constant of a generic function may use the function's (and its extend's) parameters:
// each instance has its own value, a static datum of its own, in constant contexts too.
@test
fn local_constants_use_generic_parameters() {
    h::expect_c("one datum per instance", LOCAL_CONSTANTS_USE_GENERIC_PARAMETERS_SRC, "__u64 = 8;");
}

fn local_constants_use_generic_parameters_cases(b: &mut h::ExitBatch) {
    b.add("local constants per instance", LOCAL_CONSTANTS_USE_GENERIC_PARAMETERS_SRC, 0);
}

const QUALIFIED_CONST_GENERIC_ARGUMENTS_SRC: str = M"(struct Foo { pub a: i32 }
extend Foo { pub const K: i64 = 7; }
enum D { X, Y }
extend D { pub const Z: D = D::Y; }
type Big = u64;
struct U<const N: u64 = u64::MAX> { pub x: i32 }
extend<const N: u64> U<N> { pub fn n(self: &Self) u64 { return N; } }
struct I<const N: i64> { pub x: i32 }
extend<const N: i64> I<N> { pub fn n(self: &Self) i64 { return N; } }
struct F<const E: D> { pub x: i32 }
extend<const E: D> F<E> { pub fn n(self: &Self) i32 { return E as i32; } }
fn off<const N: isize>(x: isize) isize { return x + N; }
const fn top<const N: u64>() u64 { return N; }
fn main() i32 {
    let a: U<u64::MAX> = U::<{u64::MAX}> { x: 1 };
    let b: U<18446744073709551615> = a;
    let c: U = b;
    let d: U<Big::MAX> = c;
    let i = I::<i64::MIN> { x: 2 };
    let k = I::<Foo::K> { x: 3 };
    let k2 = I::<{Foo::K * 2}> { x: 4 };
    let f = F::<D::Z> { x: 5 };
    let g = F::<D::X> { x: 6 };
    static_assert(top::<u64::MAX>() == 18446744073709551615 && top::<{u8::MAX}>() == 255);
    if d.n() != 18446744073709551615 || i.n() != -9223372036854775807 - 1 || k.n() != 7 || k2.n() != 14 {
        return 1;
    }
    if f.n() != 1 || g.n() != 0 || off::<isize::MAX>(0) != isize::MAX || off::<isize::MIN>(1) != isize::MIN + 1 {
        return 2;
    }
    return d.x + i.x + k.x + k2.x + f.x + g.x - 21;
}
)";

// A builtin limit or an associated constant is a const-generic argument wherever a named constant
// is, unbraced as braced: in a turbofish, in a type, as a default; it spells the instance by its
// value, so every spelling of one value is one type and one symbol, and compile time reads it too.
@test
fn qualified_const_generic_arguments() {
    h::expect_c("u64::MAX spells its value", QUALIFIED_CONST_GENERIC_ARGUMENTS_SRC, "U__18446744073709551615");
    h::expect_c("i64::MIN spells its value", QUALIFIED_CONST_GENERIC_ARGUMENTS_SRC, "I___n9223372036854775808");
    h::expect_c("an associated constant spells its value", QUALIFIED_CONST_GENERIC_ARGUMENTS_SRC, "I___7");
}

fn qualified_const_generic_arguments_cases(b: &mut h::ExitBatch) {
    b.add("qualified const arguments", QUALIFIED_CONST_GENERIC_ARGUMENTS_SRC, 0);
}

// The default `Hash` hashes every field, which matches only the default `Eq`: a type that defines its own
// `equiv` and keeps the default hash law stops the build, however the hash is reached (the method, the
// prelude `hash`, a `Map` key). Writing the chunks, the law and `hash_into`, or keeping both defaults,
// builds.
const OWN_EQ_K: str = "import std::spec::seq as *;\nstruct K {\n    pub a: u32,\n    pub b: u32,\n}\nextend K as Eq {\n    spec fn equiv(self: &K, o: &K) bool {\n        return self.a == o.a;\n    }\n    pub fn eq(self: &K, o: &K) bool {\n        return self.a == o.a;\n    }\n    lemma equiv_refl(a: &K) {}\n    lemma equiv_sym(a: &K, b: &K) {}\n    lemma equiv_trans(a: &K, b: &K, c: &K) {}\n}\n";
const OWN_EQ_USES: [str; 3] = [
    "fn main() i32 {\n    let k = K { a: 1, b: 2 };\n    let mut h = DefaultHasher::new();\n    k.hash_into(&mut h);\n    let _ = h.finish();\n    return 0;\n}\n",
    "fn main() i32 {\n    let k = K { a: 1, b: 2 };\n    let j = K { a: 1, b: 9 };\n    return (hash(&k) != hash(&j)) as i32;\n}\n",
    "fn main() i32 {\n    let mut m = Map::<K, i32>::new();\n    m.insert(K { a: 1, b: 2 }, 5);\n    let k = K { a: 1, b: 3 };\n    return *m.get(&k).unwrap_or(&0) - 5;\n}\n",
];

fn own_eq_requires_own_hash_into_cases(b: &mut h::ExitBatch) {
    let own = "extend K as Hash {\n    spec fn hash_chunks(self: &K) Seq<Seq<u8>> {\n        return Seq::<Seq<u8>>::empty().push(le_u64(self.a as u64));\n    }\n    lemma hash_equiv(a: &K, b: &K) {}\n    pub fn hash_into<H: Hasher>(self: &K, h: &mut H) {\n        after_one(&*h, le_u64(self.a as u64));\n        h.write_u64(self.a as u64);\n    }\n}\n";
    for u in OWN_EQ_USES {
        b.add(u, format("{}{}{}", OWN_EQ_K, own, u).as_str(), 0);
    }
    b.add(
        "both defaults",
        "@derive(Eq, Hash)\nstruct D {\n    pub a: u32,\n    pub s: String,\n}\nfn main() i32 {\n    let mut m = Map::<D, i32>::new();\n    m.insert(D { a: 1, s: String::from_str(\"x\") }, 7);\n    let k = D { a: 1, s: String::from_str(\"x\") };\n    return *m.get(&k).unwrap_or(&0) - 7;\n}\n",
        0,
    );
}

// A local bound to a call and read by an `assert_eq` and by a later call runs the call once, whatever
// the right side; a failing assert spells each side as written, parentheses included.
fn assert_eq_reads_a_call_result_once(b: &mut h::ExitBatch) {
    const C: str = "struct C {\n    pub n: i64,\n}\nextend C {\n    @noinline\n    fn bump(self: &mut C) i64 {\n        self.n += 1;\n        return self.n;\n    }\n}\n@noinline\nfn sink(x: i64) i64 {\n    return x;\n}\n";
    const RIGHTS: [str; 3] = ["1", "k as i64", "(k - 1) as i64 + 1"];
    for r in RIGHTS {
        b.add(
            r,
            format(
                "{}fn main() i32 {{\n    let mut c = C {{ n: 0 }};\n    let k: usize = 1;\n    let v = c.bump();\n    assert_eq(v, {});\n    let _ = sink(v);\n    return c.n as i32 - 1;\n}}\n",
                C,
                r,
            ).as_str(),
            0,
        );
    }
    b.add_trap(
        "the spelling of a parenthesized side",
        "fn main() i32 {\n    let k: usize = 2;\n    assert_eq(k * 3, (k - 1) * 2 + (1));\n    return 0;\n}\n",
        "assertion failed: `k * 3 == (k - 1) * 2 + (1)`",
    );
}

const INST_SA_SRC: str = "interface Num: Copy { fn is_signed() bool; }\nextend u32 as Num { pub fn is_signed() bool { return false; } }\nextend i32 as Num { pub fn is_signed() bool { return true; } }\nfn only_signed<T: Num>(x: T) T { static_assert(T::is_signed(), \"only signed types\"); return x; }\n";
const INST_SA_NESTED: str = "fn outer<T: Num>(x: T) T { return only_signed(x); }\n";
const INST_SA_BLANKET: str = "interface Lane {}\n@derive(Lane)\nstruct G<T> { pub v: T, pub w: T, pub z: T }\ninterface Twice { fn twice(self: &Self) i64; }\n";
const INST_SA_CALL: str = "fn main() i32 { let g = G::<u8> { v: 1, w: 2, z: 3 }; return (g.twice() - 1) as i32; }\n";

// A static_assert of a generic function whose condition calls a function evaluates for each
// instance a concrete call makes, whatever else evaluated that function.
fn instance_static_assert_calls_a_function_cases(b: &mut h::ExitBatch) {
    b.add("a signed instance", format("{}fn main() i32 {{ return only_signed(3i32); }}\n", INST_SA_SRC).as_str(), 3);
    b.add(
        "a signed nested instance",
        format("{}{}fn main() i32 {{ return outer(3i32); }}\n", INST_SA_SRC, INST_SA_NESTED).as_str(),
        3,
    );
    b.add(
        "a blanket conformance's method on an instance",
        format(
            "{}extend<T: Lane> T as Twice {{ fn twice(self: &Self) i64 {{ static_assert(sizeof(T) > 2, \"T is wide\"); return 1; }} }}\n{}",
            INST_SA_BLANKET,
            INST_SA_CALL,
        ).as_str(),
        0,
    );
}

const INSTANCE_STATIC_ASSERT_OF_A_METHOD_WITH_ITS_OWN_PARAMETERS_SRC: str = "struct W<T: Copy, const N: usize> { pub e: [T; N] }\nextend<T: Copy, const N: usize> W<T, N> { pub fn pick<const I: usize, const J: usize, const K: usize>(self: W<T, N>) T { static_assert(I < N && J < N && K < N, \"index past the end\"); return unsafe self.e[I]; } }\n";

// Compile-time / instance-monomorphization build errors across `panic_parts`,
// `own_eq_requires_own_hash_into`, `instance_static_assert_*`, `body_static_assert_must_fold`,
// and `float_to_int_unchecked`.
@test
fn build_error_cases() {
    // Check-time / const-eval cases run in-process; generic-instance `static_assert`s run through build.
    h::expect_err_msg(
        "a compile-time panic_parts",
        "const fn f() i32 {\n    panic_parts(\"head \", \"tail\");\n    return 0;\n}\nconst X: i32 = f();\nfn main() i32 {\n    return X;\n}\n",
        "head tail",
    );
    const MSG: str = "missing 'hash_equiv': the conformance to 'Eq' defines 'equiv', which the interface's default body of 'hash_equiv' relies on";
    for u in OWN_EQ_USES {
        h::expect_err_msg(u, format("{}extend K as Hash {{}}\n{}", OWN_EQ_K, u).as_str(), MSG);
    }
    h::expect_err_msg(
        "a constant out of range",
        "const E: u8 = unsafe 256.0f32.to_int_unchecked::<u8>();\nfn main() i32 { return E as i32; }\n",
        "`to_int_unchecked` of NaN or of a value outside the integer type",
    );
    h::expect_err_msg(
        "a NaN constant",
        "const F: i32 = unsafe (0.0f64 / 0.0).to_int_unchecked::<i32>();\nfn main() i32 { return F; }\n",
        "`to_int_unchecked` of NaN or of a value outside the integer type",
    );
    let mut b = cli::Batch::new("", "");
    b.flags = String::from_str("-fno-prove");
    b.add(
        "a body static_assert over a C call",
        "extern \"C\" { @unsafe(safe) fn abs(x: i32) i32; }\nfn main() i32 {\n    static_assert(abs(-1) == 2, \"abs\");\n    return 0;\n}\n",
        "static assertion cannot be evaluated: the condition does not fold to a constant",
    );
    b.add(
        "an unsigned instance",
        format("{}fn main() i32 {{ return only_signed(3u32) as i32; }}\n", INST_SA_SRC).as_str(),
        "static assertion failed: only signed types",
    );
    b.add(
        "std::math sign of an unsigned value",
        "import std::math::common as *;\nfn main() i32 { return sign(3u32) as i32; }\n",
        "static assertion failed: 'sign' only accepts signed inputs",
    );
    b.add(
        "an unsigned nested instance",
        format("{}{}fn main() i32 {{ return outer(3u32) as i32; }}\n", INST_SA_SRC, INST_SA_NESTED).as_str(),
        "static assertion failed: only signed types",
    );
    b.add(
        "a method of a generic extend",
        format(
            "{}struct W<T> {{ pub v: T }}\nextend<T: Num> W<T> {{ fn get(self: W<T>) T {{ static_assert(T::is_signed(), \"signed W\"); return self.v; }} }}\nfn main() i32 {{ let w = W::<u32> {{ v: 3 }}; return w.get() as i32; }}\n",
            INST_SA_SRC,
        ).as_str(),
        "static assertion failed: signed W",
    );
    b.add(
        "a blanket conformance's method failing for an instance",
        format(
            "{}extend<T: Lane> T as Twice {{ fn twice(self: &Self) i64 {{ static_assert(sizeof(T) > 3, \"T is wide\"); return 1; }} }}\n{}",
            INST_SA_BLANKET,
            INST_SA_CALL,
        ).as_str(),
        "in the instantiation where T = G<u8>",
    );
    b.add(
        "an index past the end",
        format(
            "{}fn main() i32 {{ let w = W::<i32, 3> {{ e: [1, 2, 3] }}; return w.pick::<0, 3, 1>(); }}\n",
            INSTANCE_STATIC_ASSERT_OF_A_METHOD_WITH_ITS_OWN_PARAMETERS_SRC,
        ).as_str(),
        "static assertion failed: index past the end",
    );
    h::expect_build_errs(b);
}

fn instance_static_assert_of_a_method_with_its_own_parameters_cases(b: &mut h::ExitBatch) {
    b.add(
        "indexes inside the instance",
        format(
            "{}fn main() i32 {{ let w = W::<i32, 3> {{ e: [1, 2, 3] }}; return w.pick::<2, 1, 2>() - 3; }}\n",
            INSTANCE_STATIC_ASSERT_OF_A_METHOD_WITH_ITS_OWN_PARAMETERS_SRC,
        ).as_str(),
        0,
    );
}

// A method of `P<A, B>` calling, through a bound, the generic method of another instance of `P` with
// arguments over its own parameters: the arguments are the caller's (A = 3), not the callee's (A = 7).
fn bound_call_arguments_resolve_in_the_caller(b: &mut h::ExitBatch) {
    b.add(
        "P<3, 4>::cast::<P<7, 8>> calling P<7, 8>::from_p::<3, 4>",
        M"(struct P<const A: usize, const B: usize> { pub v: u64 }
interface Conv {
    fn from_p<const X: usize, const Y: usize>(p: P<X, Y>) Self;
    fn cast<U: Conv>(self: Self) U;
}
extend<const A: usize, const B: usize> P<A, B> as Conv {
    pub fn from_p<const A2: usize, const B2: usize>(p: P<A2, B2>) P<A, B> {
        return P::<A, B> { v: p.v + A2 as u64 * 100 + B2 as u64 * 10000 + A as u64 * 1000000 };
    }
    pub fn cast<U: Conv>(self: P<A, B>) U { return U::from_p(self); }
}
fn main() i32 {
    let y: P<7, 8> = P::<3, 4> { v: 5 }.cast::<P<7, 8>>();
    return (y.v - 7040305) as i32;
}
)",
        0,
    );
}

// A generic function passing an instance over its own parameters (`W<T, 2>`) to a bound-generic
// function folds in a constant: the argument grounds through the caller's frame.
fn constant_through_nested_generic_calls(b: &mut h::ExitBatch) {
    b.add(
        "outer<T>(W<T, 2>) calling twice<G: Dbl>",
        M"(interface Dbl: Copy { fn dbl(self: Self) Self; }
extend f32 as Dbl { pub fn dbl(self: f32) f32 { return self * 2.0; } }
struct W<T: Dbl, const N: usize> { pub e: [T; N] }
extend<T: Dbl, const N: usize> W<T, N> as Dbl {
    pub fn dbl(self: W<T, N>) W<T, N> {
        let mut r = self;
        for i in 0..N { unsafe { r.e[i] = self.e[i].dbl(); } }
        return r;
    }
}
fn twice<G: Dbl>(x: G) G { return x.dbl(); }
fn outer<T: Dbl>(x: W<T, 2>) W<T, 2> { return twice(x); }
const A: W<f32, 2> = outer(W::<f32, 2> { e: [1.0, 2.0] });
static_assert(A.e[1] == 4.0);
fn main() i32 { return A.e[1] as i32; }
)",
        4,
    );
}

// An f32 converts to every integer width saturating (`__sc_f2i_*`): NaN is 0, a value
// past either end is that end, the powers of two at the ends are exact; the run agrees with constants.
fn f32_to_integer_saturates_at_every_width(b: &mut h::ExitBatch) {
    b.add(
        "f32 as i8 .. u64",
        M"(@noinline
fn id(x: f32) f32 { return x; }
const NAN: f32 = 0.0f32 / 0.0f32;
static_assert(NAN as i32 == 0 && 3.0e9f32 as i32 == 2147483647 && -3.0e9f32 as i32 == -2147483648);
static_assert(300.0f32 as u8 == 255 && -1.0f32 as u8 == 0 && 255.9f32 as u8 == 255 && 2147483648.0f32 as i32 == 2147483647);
static_assert(4294967296.0f32 as u32 == 4294967295 && 1.0e20f32 as u64 == 18446744073709551615 && -129.0f32 as i8 == -128);
fn main() i32 {
    let n = id(NAN);
    let mut bad = 0;
    if n as i32 != 0 || n as u8 != 0 || n as i64 != 0 || n as u64 != 0 { bad |= 1; }
    if id(3.0e9) as i32 != 2147483647 || id(-3.0e9) as i32 != -2147483648 || id(2147483648.0) as i32 != 2147483647 { bad |= 2; }
    if id(300.0) as u8 != 255 || id(-1.0) as u8 != 0 || id(255.9) as u8 != 255 || id(-0.9) as u8 != 0 { bad |= 4; }
    if id(4294967296.0) as u32 != 4294967295 || id(4294967040.0) as u32 != 4294967040 || id(1.0e20) as u64 != 18446744073709551615 { bad |= 8; }
    if id(-129.0) as i8 != -128 || id(127.5) as i8 != 127 || id(-32769.0) as i16 != -32768 || id(65535.5) as u16 != 65535 { bad |= 16; }
    if id(-4611686018427387904.0) as i64 != -4611686018427387904 || id(1.0e19) as i64 != 9223372036854775807 { bad |= 32; }
    return bad;
}
)",
        0,
    );
}

// `to_int_unchecked` truncates as `as` does for every value that fits, as one C cast; it needs
// `unsafe`, and in a constant NaN or a value that does not fit is an error (checked in `build_error_cases`).
@test
fn float_to_int_unchecked() {
    h::expect_err_msg(
        "a call outside unsafe",
        "fn main() i32 { let x: f32 = 3.5; return x.to_int_unchecked::<i32>(); }\n",
        "calling an unsafe function requires an 'unsafe' block",
    );
}

fn float_to_int_unchecked_cases(b: &mut h::ExitBatch) {
    b.add(
        "in-range values at run time and in constants",
        M"(@noinline
fn id(x: f32) f32 ensures |r| r.to_bits() == x.to_bits() { return x; }
@noinline
fn idd(x: f64) f64 ensures |r| r.to_bits() == x.to_bits() { return x; }
const C: u8 = unsafe 200.9f32.to_int_unchecked::<u8>();
const D: i64 = unsafe (-3.7f64).to_int_unchecked::<i64>();
static_assert(C == 200 && D == -3);
fn main() i32 {
    let mut bad = 0;
    if unsafe id(255.5).to_int_unchecked::<u8>() != 255 || unsafe id(-128.9).to_int_unchecked::<i8>() != -128 { bad |= 1; }
    if unsafe id(4294967040.0).to_int_unchecked::<u32>() != 4294967040 || unsafe id(-0.9).to_int_unchecked::<u16>() != 0 { bad |= 2; }
    if unsafe idd(-9.2e18).to_int_unchecked::<i64>() != -9200000000000000000 || unsafe idd(1.8e19).to_int_unchecked::<u64>() != 18000000000000000000 { bad |= 4; }
    return bad;
}
)",
        0,
    );
}

// A default method a generic conformance inherits folds in a constant, its `Self` the instance.
fn constant_of_an_inherited_default_on_an_instance(b: &mut h::ExitBatch) {
    b.add(
        "an inherited default on W<i32> in a constant",
        M"(interface Len: Copy { fn len2(self: Self) f64; fn len(self: Self) f64 { return self.len2() + 1.0; } }
struct W<T> { pub x: f64, pub t: T }
extend<T: Copy> W<T> as Len { pub fn len2(self: W<T>) f64 { return self.x; } }
const B: f64 = W::<i32> { x: 4.0, t: 0 }.len();
static_assert(B == 5.0);
fn main() i32 { return B as i32; }
)",
        5,
    );
}

// The same default called on `W<N>` inside a generic function folds in a constant: `Self` binds to
// the receiver grounded through the caller's frame (`W<3>`), not to `W<N>`, whose `N` the callee's
// frame does not bind.
fn constant_of_an_inherited_default_in_a_generic_function(b: &mut h::ExitBatch) {
    b.add(
        "an inherited default on W<N> in a generic function, in a constant",
        M"(interface Measure: Copy { fn base(self: Self) f64; fn twice(self: Self) f64 { return self.base() * 2.0; } }
struct W<const N: usize> { pub v: f64 }
extend<const N: usize> W<N> as Measure { pub fn base(self: W<N>) f64 { return self.v + N as f64; } }
fn twice_generic<const N: usize>(w: W<N>) f64 { return w.twice(); }
const G: f64 = twice_generic(W::<3> { v: 1.5 });
static_assert(G == 9.0);
fn main() i32 { return G as i32 + twice_generic(W::<2> { v: 0.5 }) as i32; }
)",
        14,
    );
}

// `*b` on a `mut` Box binding is a place through `deref_mut`: assignable, indexable for a write, and a
// `&mut` source, also nested (`(*m)[i][j]` of a boxed std::math matrix). On an immutable binding each
// stays an error.
@test
fn box_deref_place_writes() {
    h::expect_err_msg(
        "an immutable binding",
        "fn main() i32 { let b = Box::new([1, 2]); *b = [3, 4]; return (*b)[0]; }\n",
        "cannot assign to this expression",
    );
    h::expect_err_msg(
        "&mut of an immutable binding",
        "fn main() i32 { let b = Box::new([1, 2]); let r = &mut *b; r[0] = 5; return (*b)[0]; }\n",
        "cannot take '&mut' of an immutable binding",
    );
}

fn box_deref_place_writes_cases(b: &mut h::ExitBatch) {
    b.add(
        "writes through *b",
        M"(import std::math::scalar as *;
import std::math::vec as *;
import std::math::mat as *;
fn main() i32 {
    let mut b = Box::new([1, 2, 3, 4]);
    let r = &mut *b;
    r[1] = 7;
    (*b)[3] = 9;
    let ok1 = (*b)[1] == 7 && (*b)[3] == 9;
    *b = [5, 6, 7, 8];
    let mut m = Box::new(Mat::<f64, 256, 256>::zero());
    for i in 0usize..256 {
        (*m)[i][i] = 1.0;
    }
    (*m)[3][7] = 2.5;
    let ok2 = (*m)[3][7] == 2.5 && (*m)[255][255] == 1.0 && (*m)[1][0] == 0.0;
    return if ok1 && ok2 && (*b)[2] == 7 { 0 } else { 1 };
}
)",
        0,
    );
}

// Two conformances apply to `W<bool>` structurally (`W<T: Num>` and `W<bool>`) and only the bounds tell
// them apart: the bound check, the method call, a bound call, `dyn`, an inherited default and the
// constant evaluator take `W<bool>`'s in either declaration order.
fn conformance_choice_ignores_declaration_order(b: &mut h::ExitBatch) {
    let head = "interface Num: Copy { fn val(self: Self) u64; }\nextend i32 as Num { pub fn val(self: i32) u64 { return self as u64; } }\ninterface Key { fn key(self: &Self) u64; fn twice(self: &Self) u64 { return self.key() * 2; } }\nstruct W<T: Copy> { pub e: T }\n";
    let generic = "extend<T: Num> W<T> as Key { pub fn key(self: &W<T>) u64 { return self.e.val(); } }\n";
    let concrete = "extend W<bool> as Key { pub fn key(self: &W<bool>) u64 { return self.e as u64 + 10; } }\n";
    let tail = M"(fn through<K: Key>(k: &K) u64 { return k.key(); }
const A: u64 = through(&W::<bool> { e: true });
const B: u64 = W::<bool> { e: true }.key();
const C: u64 = W::<bool> { e: true }.twice();
static_assert(A == 11 && B == 11 && C == 22);
fn main() i32 {
    let a = W::<i32> { e: 7 };
    let b = W::<bool> { e: true };
    let d: &dyn Key = &b;
    let ok = through(&a) == 7 && through(&b) == 11 && b.key() == 11 && d.key() == 11 && b.twice() == 22 && a.twice() == 14;
    return if ok { 0 } else { 1 };
}
)";
    b.add("the generic conformance first", format("{}{}{}{}", head, generic, concrete, tail).as_str(), 0);
    b.add("the concrete conformance first", format("{}{}{}{}", head, concrete, generic, tail).as_str(), 0);
}

// `M::<4>::from(m)`: the qualifying instance, not the first argument, binds the extend of an
// associated function with its own const parameter, in a constant and at run time, whatever its
// result type.
fn qualified_associated_calls_of_generic_extends(b: &mut h::ExitBatch) {
    b.add(
        "M::<4>::from(M::<2>) and M::<4>::cnt(M::<2>)",
        M"(struct M<const N: usize> { pub e: [i32; N] }
extend<const N: usize> M<N> {
    pub fn from<const N2: usize>(m: M<N2>) M<N> {
        let mut r = M::<N> { e: [7; N] };
        for i in 0..N { if i < N2 { unsafe { r.e[i] = m.e[i]; } } }
        return r;
    }
    pub fn cnt<const N2: usize>(m: M<N2>) usize { return N * 10 + N2 + (m.e[0] as usize) * 0; }
}
const X: M<4> = M::<4>::from(M::<2> { e: [1, 2] });
const C: usize = M::<4>::cnt(M::<2> { e: [1, 2] });
static_assert(X.e[1] == 2 && X.e[3] == 7 && C == 42);
fn main() i32 {
    let y = M::<3>::from(M::<2> { e: [1, 2] });
    return X.e[3] + y.e[2] * 10 + (M::<4>::cnt(M::<2> { e: [1, 2] }) - C) as i32;
}
)",
        77,
    );
}

// An associated type read through a bound (`G::B`) takes the type's own conformance over a generic
// one declared first (`extend<T: Num> T as I<T>`), which applies only where no own one does.
fn projection_prefers_the_own_conformance(b: &mut h::ExitBatch) {
    b.add(
        "G::B with a blanket conformance declared first",
        M"(interface Num: Copy {}
extend i32 as Num {}
struct W { pub v: i64 }
interface I<E>: Copy { type B; fn get(self: Self, e: E) Self::B; }
extend<T: Num> T as I<T> { type B = bool; pub fn get(self: T, e: T) bool { return true; } }
extend W as I<W> { type B = i64; pub fn get(self: W, e: W) i64 { return self.v + e.v; } }
fn pick<E, G: I<E>>(x: G, e: E) G::B { return x.get(e); }
fn main() i32 {
    let w = W { v: 20 };
    let r: i64 = pick(w, w);
    return r as i32 + pick(1, 2) as i32;
}
)",
        41,
    );
    // A generic conformance's method matches a signature naming `&mut Self::Out` through its own
    // `type Out`.
    b.add(
        "&mut Self::Out in a generic conformance",
        "interface Shape { type Out; fn set(o: &mut Self::Out, v: i32); }\ninterface Num: Copy {}\nextend i64 as Num {}\nextend<T: Num> T as Shape { type Out = i32; pub fn set(o: &mut i32, v: i32) { *o = v; } }\nfn put<S: Shape>(o: &mut S::Out, v: i32) { S::set(o, v); }\nfn main() i32 { let mut x: i32 = 1; put::<i64>(&mut x, 5); return x; }\n",
        5,
    );
}

// A range pattern whose bound is past i64 (a u64 value above i64::MAX) is no compiler crash.
fn u64_range_pattern_bounds_past_i64(b: &mut h::ExitBatch) {
    b.add(
        "u64 range bounds",
        M"(const fn hi(n: u64) i32 { return switch n { 9223372036854775808..=18446744073709551615 => 1, _ => 0 }; }
static_assert(hi(18446744073709551615) == 1 && hi(5) == 0);
fn main() i32 { return 0; }
)",
        0,
    );
}

// A call returning an array, viewed as a slice by its context, keeps its array result: the view
// borrows the call's temporary, which lives (and frees its elements) to the end of the block.
fn call_results_viewed_as_slices(b: &mut h::ExitBatch) {
    b.add(
        "array call results as slices",
        M"(fn mk() [i32; 2] { return [3, 4]; }
fn gen<T: Default + Copy>() [T; 2] { return [T::default(); 2]; }
fn mks() [String; 2] { return [String::from_str("a heap string longer than twenty-three bytes"), String::new()]; }
fn main(args: Vector<str>) i32 {
    let v: []i32 = mk();
    let w: []i64;
    w = gen::<i64>();
    let s: []String = mks();
    return v[1] + w.len() as i32 + s[0].len() as i32 - 50 + args.len() as i32 - 1;
}
)",
        0,
    );
}

// A Box made with a non-Global allocator erases to Box<dyn I>: the table frees the payload through
// that allocator, rebuilt by its Default, never through Global.
fn boxed_dyn_frees_through_its_allocator(b: &mut h::ExitBatch) {
    b.add(
        "Box<T, A> as Box<dyn I>",
        M"(static mut LIVE: i32 = 0;
static mut DEFAULTS: i32 = 0;
@derive(Copy)
struct Tagged { pub tag: u64 }
extend Tagged as Allocator {
    spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }
    unsafe fn alloc(self: &mut Tagged, n: usize, align: usize) *mut void { unsafe { LIVE += 1; } return unsafe Global {}.alloc(n, align); }
    unsafe fn realloc(self: &mut Tagged, p: *mut void, old_n: usize, n: usize, align: usize) *mut void { return unsafe Global {}.realloc(p, old_n, n, align); }
    unsafe fn dealloc(self: &mut Tagged, p: *mut void, n: usize, align: usize) { if self.tag == 7 { unsafe { LIVE -= 1; } } unsafe Global {}.dealloc(p, n, align); }
}
extend Tagged as Default { fn default() Tagged { unsafe { DEFAULTS += 1; } return Tagged { tag: 7 }; } }
interface Shape { fn area(self: &Self) i32; }
struct Sq { pub s: i32, pub name: String }
extend Sq as Shape { fn area(self: &Sq) i32 { return self.s * self.s + self.name.len() as i32; } }
fn main() i32 {
    let mut a = 0;
    {
        let b = Box::<Sq, Tagged>::new_in(Tagged { tag: 7 }, Sq { s: 3, name: String::from_str("a heap string longer than twenty-three bytes") });
        let d: Box<dyn Shape> = b;
        a = d.area();
        let c: Box<dyn Shape> = Box::new(Sq { s: 1, name: String::new() });
        a += c.area();
    }
    return a - 54 + unsafe LIVE * 100 + (unsafe DEFAULTS - 1) * 10;
}
)",
        0,
    );
}

// Several conformances of one generic interface: every erasure runs the conformance whose arguments
// are the dyn type's (`&dyn`, `&mut dyn`, `Box<dyn>`, a parameter, a result, a struct field, container
// elements, const arguments, a generic target, a coercion inside a generic function), including a
// default method one conformance inherits while the other defines it.
fn dyn_runs_the_conformance_with_its_arguments(b: &mut h::ExitBatch) {
    b.add(
        "dyn over several conformances of one generic interface",
        M"(interface I<T> {
    fn put(self: &Self, x: T) i32;
    fn tag(self: &Self) i32 { return 7; }
}
interface M<T> { fn bump(self: &mut Self, x: T) i32; }
interface C<const N: usize> { fn n(self: &Self) usize; }
struct P { pub a: i32 }
extend P as I<i32> { pub fn put(self: &P, x: i32) i32 { return x + self.a; } }
extend P as I<bool> {
    pub fn put(self: &P, x: bool) i32 { if x { return 100; } return 200; }
    pub fn tag(self: &P) i32 { return 8; }
}
extend P as M<i32> { pub fn bump(self: &mut P, x: i32) i32 { self.a = self.a + x; return self.a; } }
extend P as M<bool> { pub fn bump(self: &mut P, x: bool) i32 { if x { self.a = self.a * 2; } return self.a; } }
extend P as C<2> { pub fn n(self: &P) usize { return 2; } }
extend P as C<3> { pub fn n(self: &P) usize { return 3; } }
struct W<T> { pub v: T }
extend<T> W<T> as I<T> { pub fn put(self: &W<T>, x: T) i32 { return 50; } }
extend W<i32> as I<bool> { pub fn put(self: &W<i32>, x: bool) i32 { return 60; } }
struct Holder<'a> { pub d: &'a dyn I<bool> }
fn call_b(d: &dyn I<bool>) i32 { return d.put(false); }
fn ret_i(p: &P) &dyn I<i32> { return p; }
fn gen<T>(w: &W<T>, x: T) i32 {
    let d: &dyn I<T> = w;
    return d.put(x);
}
fn main() i32 {
    let mut p = P { a: 1 };
    let d: &dyn I<bool> = &p;
    let e: &dyn I<i32> = &p;
    if d.put(true) != 100 || e.put(10) != 11 { return 1; }
    if d.tag() != 8 || e.tag() != 7 { return 2; }
    if call_b(&p) != 200 || ret_i(&p).put(5) != 6 { return 3; }
    let h = Holder { d: &p };
    if h.d.put(true) != 100 { return 4; }
    let c2: &dyn C<2> = &p;
    let c3: &dyn C<3> = &p;
    if c2.n() != 2 || c3.n() != 3 { return 5; }
    let bx: Box<dyn I<bool>> = Box::new(P { a: 4 });
    if bx.put(false) != 200 || bx.tag() != 8 { return 6; }
    let mut v = Vector::<Box<dyn I<i32>>>::new();
    v.push(Box::new(P { a: 5 }));
    v.push(Box::new(W::<i32> { v: 1 }));
    if (*v.at(0)).put(1) != 6 || (*v.at(1)).put(1) != 50 { return 7; }
    let w = W::<i32> { v: 3 };
    let wb: &dyn I<bool> = &w;
    if wb.put(true) != 60 || gen(&w, 4) != 50 { return 8; }
    {
        let m: &mut dyn M<bool> = &mut p;
        if m.bump(true) != 2 { return 9; }
    }
    let m2: &mut dyn M<i32> = &mut p;
    if m2.bump(3) != 5 { return 10; }
    return 0;
}
)",
        0,
    );
}

// One source type erased both borrowed and owned to one interface: each erasure has its own table,
// so the owned one frees its payload whichever erasure the emitter met first.
fn borrowed_and_owned_erasures_of_one_pair(b: &mut h::ExitBatch) {
    b.add(
        "&dyn then Box<dyn> of one type",
        M"(interface K { fn k(self: &Self) i32; }
struct P { pub a: i32, pub s: String }
extend P as K { pub fn k(self: &P) i32 { return self.a + self.s.len() as i32; } }
fn main() i32 {
    let p = P { a: 1, s: String::new() };
    let r: &dyn K = &p;
    let b: Box<dyn K> = Box::new(P { a: 2, s: String::from_str("a heap string longer than twenty-three bytes") });
    return r.k() + b.k() - 47;
}
)",
        0,
    );
}

// Method calls on several conformances of one generic interface pick the candidate the argument's
// type selects, also when that type is known only once the argument is checked.
fn conformance_selected_by_checked_argument(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "an argument typed by checking it selects the conformance",
        M"(interface I<T> { fn put(self: &Self, x: T) i32; }
struct P { pub a: i32, pub b: bool }
extend P as I<i32> { pub fn put(self: &P, x: i32) i32 { return x + self.a; } }
extend P as I<bool> { pub fn put(self: &P, x: bool) i32 { if x { return 100; } return 200; } }
extend P { pub fn me(self: &P) &P { return self; } }
fn main() i32 {
    let p = P { a: 1, b: false };
    let r = p.put(p.a) + p.put(true) * 10 + p.me().put(p.b) * 100 + p.put(p.me().a + 1) * 10000;
    if r == 2 + 1000 + 20000 + 30000 {
        unsafe exit(0);
    }
    return 1;
}
)",
        0,
    );
}

// A call without arguments on several conformances that each define the method runs the one whose
// result is the expected type: a method call, a path call, an associated function, through auto-deref,
// on a builtin receiver, through a type parameter's bounds, through dyn, and a function value by its
// expected function type.
fn conformance_selected_by_expected_result(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "the expected result selects among the receiver's own methods",
        M"(interface Conv<T> { fn conv(self: &Self) T; fn mk() T; }
struct X { pub v: i32 }
extend X as Conv<i32> { pub fn conv(self: &X) i32 { return self.v; } pub fn mk() i32 { return 2; } }
extend X as Conv<bool> { pub fn conv(self: &X) bool { return self.v == 1; } pub fn mk() bool { return true; } }
struct W { pub x: X }
extend W as Deref<X> { pub fn deref(self: &W) &X { return &self.x; } }
extend i32 as Conv<i64> { pub fn conv(self: &i32) i64 { return 30; } pub fn mk() i64 { return 40; } }
extend i32 as Conv<u8> { pub fn conv(self: &i32) u8 { return 50; } pub fn mk() u8 { return 60; } }
fn g<U: Conv<i32> + Conv<bool>>(u: &U) i32 {
    let a: i32 = u.conv();
    let b: bool = u.conv();
    let c: i32 = U::mk();
    let d: bool = U::conv(u);
    return a + c + if b && d { 100 } else { 0 };
}
fn h(d: &dyn Conv<bool>) bool { return d.conv(); }
fn main() i32 {
    let x = X { v: 1 };
    let w = W { x: X { v: 3 } };
    let n: i32 = 7;
    let a: i32 = x.conv();
    let b: bool = x.conv();
    let c: i32 = X::conv(&w.x);
    let m: i32 = X::mk();
    let mb: bool = X::mk();
    let wa: i32 = w.conv();
    let wb: bool = w.conv();
    let na: i64 = n.conv();
    let nb: u8 = n.conv();
    let nm: u8 = i32::mk();
    let f: fn(&X) bool = X::conv;
    let flags = b && mb && !wb && f(&x) && h(&x);
    if a == 1 && c == 3 && m == 2 && wa == 3 && na == 30 && nb == 50 && nm == 60 && flags && g(&x) == 103 {
        unsafe exit(0);
    }
    return 1;
}
)",
        0,
    );
    exit_case(
        b,
        "the arguments select among a type parameter's bounds",
        M"(interface Put<T> { fn put(self: &Self, x: T) i32; }
struct P { pub a: i32 }
extend P as Put<i32> { pub fn put(self: &P, x: i32) i32 { return x; } }
extend P as Put<bool> { pub fn put(self: &P, x: bool) i32 { return 100; } }
fn g<U: Put<i32> + Put<bool>>(u: &U) i32 { return u.put(3) + u.put(true) + U::put(u, false); }
fn main() i32 {
    let p = P { a: 1 };
    if g(&p) == 203 {
        unsafe exit(0);
    }
    return 1;
}
)",
        0,
    );
}

// A call through a bound on a generic interface runs the conformance with the bound's arguments, in
// every instance and at compile time: its own method or the default it inherits, through `where`
// clauses, superinterfaces, extend parameters, an interface's own default bodies and associated
// functions (`T::mk(true)`, `T::from(x)`).
fn bound_calls_run_the_conformance_with_its_arguments(b: &mut h::ExitBatch) {
    b.add(
        "bound dispatch over several conformances of one generic interface",
        M"(interface I<A> {
    fn put(self: &Self, a: A) i32;
    fn tag(self: &Self) i32 { return 87; }
    fn twice(self: &Self, a: A) i32 { return self.put(a) * 2 + self.tag(); }
}
interface J<B>: I<B> { fn j(self: &Self) i32; }
interface Mk<A> { fn mk(a: A) Self; }
struct P { pub x: i32 }
extend P as I<i32> {
    pub const fn put(self: &P, a: i32) i32 { return a + self.x; }
}
extend P as I<bool> {
    pub const fn put(self: &P, a: bool) i32 { if a { return 10; } return 20; }
    pub const fn tag(self: &P) i32 { return 88; }
}
extend P as J<bool> { pub fn j(self: &P) i32 { return 5; } }
extend P as Mk<i32> { pub fn mk(a: i32) P { return P { x: a }; } }
extend P as Mk<bool> { pub fn mk(a: bool) P { if a { return P { x: 100 }; } return P { x: 200 }; } }
extend P as From<i64> { pub fn from(v: i64) P { return P { x: v as i32 }; } }
const fn gb<T: I<bool>>(t: &T) i32 { return t.put(true); }
const fn gi<T: I<i32>>(t: &T) i32 { return t.tag(); }
const fn gw<T>(t: &T) i32 where T: I<bool> { return t.twice(false); }
const fn gv<T: I<i32>>(t: &T) i32 { return t.twice(5); }
fn ga<A, T: I<A>>(t: &T, a: A) i32 { return t.put(a); }
fn gs<T: J<bool>>(t: &T) i32 { return t.put(false) + t.j() + t.tag(); }
fn gm<T: Mk<bool>>() T { return T::mk(true); }
fn conv<T: From<i64>>(v: i64) T { return T::from(v); }
fn fwd<U: I<bool>>(u: &U) i32 { return gb(u); }
struct W<T> { pub t: T }
extend<T: I<bool>> W<T> { pub fn run(self: &W<T>) i32 { return self.t.put(false); } }
struct V<T: I<i32>> { pub t: T }
extend<T: I<i32>> V<T> { pub fn run(self: &V<T>) i32 { return self.t.twice(3); } }
const P0: P = P { x: 1 };
const CB: i32 = gb(&P0);
const CI: i32 = gi(&P0);
const CW: i32 = gw(&P0);
const CV: i32 = gv(&P0);
fn main() i32 {
    let p = P { x: 1 };
    if gb(&p) != 10 || gi(&p) != 87 || gw(&p) != 128 || gv(&p) != 99 { return 1; }
    if CB != 10 || CI != 87 || CW != 128 || CV != 99 { return 2; }
    if ga(&p, 4) != 5 || ga(&p, true) != 10 || gs(&p) != 113 || fwd(&p) != 10 { return 3; }
    if gm::<P>().x != 100 { return 4; }
    let c: P = conv(7);
    if c.x != 7 { return 5; }
    let w = W { t: P { x: 2 } };
    let v = V { t: P { x: 2 } };
    if w.run() != 20 || v.run() != 97 { return 6; }
    let d: &dyn I<bool> = &p;
    let e: &dyn I<i32> = &p;
    if d.twice(true) != 108 || e.twice(1) != 91 { return 7; }
    return 0;
}
)",
        0,
    );
}

// Function pointers and `dyn fn` values with several results return the result pack the functions
// with those results return: calls through them, fields and containers of them, results of functions
// and closures (capturing ones through `dyn fn` and bounds) coerced to them, owning results included.
fn several_result_fn_values(b: &mut h::ExitBatch) {
    b.add(
        "fn pointers and dyn fn values with several results",
        M"(fn two(x: i32) (i32, i32) { return (x, x + 1); }
fn swap(x: i32) (i32, i32) { return (x + 1, x); }
fn named(n: i32) (String, i32) {
    let mut s = String::new();
    for _ in 0..n { s.push_str("ab"); }
    return (s, n);
}
fn gen<T: Copy>(x: T) (T, T) { return (x, x); }
struct Z {}
fn unit(x: i32) (i32, Z, i32) { return (x, Z {}, x * 2); }
struct H { pub f: fn(i32) (i32, i32) }
fn apply(f: fn(i32) (i32, i32), x: i32) i32 {
    let (a, b) = f(x);
    return a * 10 + b;
}
fn pick_fn(first: bool) fn(i32) (i32, i32) {
    if first { return two; }
    return swap;
}
fn call_dyn(d: &dyn fn(i32) (i32, i32), x: i32) i32 {
    let (a, b) = d(x);
    return a * 10 + b;
}
fn ap<F: fn(i32) (i32, i32)>(f: F) i32 {
    let (a, b) = f(2);
    return a * 10 + b;
}
fn ap_move<F: fn move(i32) (String, i32)>(f: F) i32 {
    let (s, n) = f(2);
    return s.len() as i32 + n;
}
fn main() i32 {
    let f: fn(i32) (i32, i32) = two;
    let (a, b) = f(3);
    if a * 10 + b != 34 || apply(swap, 3) != 43 || apply(pick_fn(true), 1) != 12 { return 1; }
    let h = H { f: swap };
    let (c, d) = (h.f)(5);
    if c * 10 + d != 65 { return 2; }
    let mut v = Vector::<fn(i32) (i32, i32)>::new();
    v.push(two);
    v.push(swap);
    let mut s = 0;
    for i in 0..v.len() {
        let g = *v.at(i);
        let (x, y) = g(2);
        s = s * 100 + x * 10 + y;
    }
    if s != 2332 { return 3; }
    let cl: fn(i32) (i32, i32) = fn(x: i32) (i32, i32) { return (x * 2, x * 3); };
    if apply(cl, 2) != 46 { return 4; }
    let k = 7;
    let bx: Box<dyn fn(i32) (i32, i32)> = Box::new(fn(x: i32) (i32, i32) { return (x + k, x - k); });
    let (p, q) = bx(10);
    if p * 100 + q != 1703 || call_dyn(&two, 4) != 45 { return 5; }
    let r: &dyn fn(i32) (i32, i32) = &swap;
    if call_dyn(r, 4) != 54 { return 6; }
    let nf: fn(i32) (String, i32) = named;
    let (st, n) = nf(3);
    if st.len() as i32 + n != 9 { return 7; }
    let gf: fn(i64) (i64, i64) = gen::<i64>;
    let (g1, g2) = gf(8);
    if g1 + g2 != 16 { return 8; }
    let owned = String::from_str("owned capture that is long enough to live on the heap");
    let bo: Box<dyn fn(i32) (String, i32)> = Box::new(move fn(x: i32) (String, i32) { return (owned.clone(), x); });
    let (os, on) = bo(1);
    if os.len() as i32 + on != 54 { return 9; }
    let c2 = fn(x: i32) (i32, i32) { return (x + k, k); };
    let (e1, e2) = c2(1);
    if e1 != 8 || e2 != 7 || ap(two) != 23 || ap(c2) != 97 { return 10; }
    let big = String::from_str("a heap string longer than twenty-three bytes");
    if ap_move(move fn(x: i32) (String, i32) { return (big.clone(), x); }) != 46 { return 11; }
    let uf: fn(i32) (i32, Z, i32) = unit;
    let (u1, _, u2) = uf(4);
    if u1 + u2 != 12 { return 12; }
    return 0;
}
)",
        0,
    );
}

// A fixed array result returns in its carrier struct (C returns no array): function pointers, closures,
// `dyn fn` values and dyn interface methods with one spell the carrier the functions return.
fn array_result_fn_values(b: &mut h::ExitBatch) {
    b.add(
        "fn values and dyn methods with a fixed array result",
        M"(fn arr(x: i32) [i32; 2] {
    return [x, x + 1];
}
fn arr3(x: i64) [i64; 3] {
    return [x, x, x];
}
interface G {
    fn get(self: &Self) [i32; 2];
}
struct P {
    pub a: i32,
}
extend P as G {
    pub fn get(self: &P) [i32; 2] {
        return [self.a, self.a * 3];
    }
}
fn via(f: fn(i32) [i32; 2]) i32 {
    let a = f(3);
    return a[0] + a[1];
}
fn main() i32 {
    let f: fn(i32) [i32; 2] = arr;
    let a = f(3);
    if a[0] + a[1] != 7 || via(arr) != 7 {
        return 1;
    }
    let k = 1;
    let c = fn(x: i32) [i32; 2] { return [x, x + k]; };
    let b = c(3);
    if b[0] + b[1] != 7 || via(fn(x: i32) [i32; 2] { return [x, x]; }) != 6 {
        return 2;
    }
    let bx: Box<dyn fn(i32) [i32; 2]> = Box::new(fn(x: i32) [i32; 2] { return [x + k, x]; });
    let d = bx(1);
    if d[0] + d[1] != 3 {
        return 3;
    }
    let p = P { a: 2 };
    let g: &dyn G = &p;
    let e = g.get();
    if e[0] + e[1] != 8 {
        return 4;
    }
    let mut w: [i64; 3] = [0, 0, 0];
    let h: fn(i64) [i64; 3] = arr3;
    w = h(5);
    if w[2] != 5 {
        return 5;
    }
    return 0;
}
)",
        0,
    );
}

// Operators through bounds dispatch to the conformance the bound's arguments select, in every
// instance and at compile time: binary, compound, unary, shift and index forms; `T::Output` and
// `Self::Output` resolve per instance (a generic extend's `Vector<T>`, a `String`, a fixed array
// of them in a default body, through a superinterface), and a binding (`Output = T`) makes it `T`.
fn operators_and_associated_types_through_bounds(b: &mut h::ExitBatch) {
    b.add(
        "operators and associated types through bounds",
        M"(struct M { pub v: i32 }
extend M as Add {
    type Output = M;
    pub const fn add(self: &Self, other: &M) M { return M { v: self.v + other.v }; }
}
extend M as Add<i32> {
    type Output = i64;
    pub const fn add(self: &Self, other: &i32) i64 { return self.v as i64 + *other as i64; }
}
extend M as Shl<u32> {
    type Output = M;
    pub fn shl(self: &Self, amount: u32) M { return M { v: self.v << amount as i32 }; }
}
extend M as BitNot {
    type Output = M;
    pub fn bit_not(self: &Self) M { return M { v: ~self.v }; }
}
struct W<T> { pub v: T }
extend<T: Copy> W<T> as Mul<i32> {
    type Output = Vector<T>;
    pub fn mul(self: &Self, other: &i32) Vector<T> {
        let mut out = Vector::<T>::new();
        for _ in 0..*other { out.push(self.v); }
        return out;
    }
}
struct N { pub s: String }
extend N as Add {
    type Output = String;
    pub fn add(self: &Self, other: &N) String {
        let mut r = self.s.clone();
        r.push_str(other.s.as_str());
        return r;
    }
}
interface Make<A> {
    type Out;
    fn make(self: &Self, a: A) Self::Out;
    fn make2(self: &Self, a: A, b: A) [Self::Out; 2] { return [self.make(a), self.make(b)]; }
}
interface Named: Make<i32> { fn name(self: &Self) str; }
struct K { pub base: i32 }
extend K as Make<i32> {
    type Out = String;
    pub fn make(self: &Self, a: i32) String {
        let mut s = String::new();
        s.format_into("{}", self.base + a);
        return s;
    }
}

extend K as Make<bool> {
    type Out = bool;
    pub fn make(self: &Self, a: bool) bool { return !a; }
}
extend K as Named { pub fn name(self: &Self) str { return "k"; } }
struct B { pub d: [String; 2] }
extend B as Index<String, []String> {
    pub fn index(self: &Self, i: usize) &String { return unsafe &self.d[i]; }
    pub fn index_range(self: &Self, r: Range<usize>) []String { return unsafe self.d[r.start..r.end]; }
}
extend B as IndexMut<String, []mut String> {
    pub fn index_mut(self: &mut Self, i: usize) &mut String { return unsafe &mut self.d[i]; }
    pub fn index_range_mut(self: &mut Self, r: Range<usize>) []mut String { panic("unused"); }
}
fn acc<T: Add<Output = T>>(t: T, u: T) T {
    let mut x = t;
    x += u;
    return x + u;
}
fn sh<T>(t: T) T where T: Shl<u32, Output = T> + BitNot<Output = T> {
    let mut x = t;
    x <<= 2;
    return ~x;
}
const fn wide<T: Add<i32>>(t: T) T::Output { return t + 1; }
const fn sum<T: Add>(a: T, b: T) T::Output { return a + b; }
fn rep<T: Mul<i32>>(t: T, n: i32) T::Output { return t * n; }
fn cat<T: Add>(a: &T, b: &T) T::Output { return *a + *b; }
fn nest<T: Mul<i32>>(t: T) Vector<T::Output> {
    let mut v = Vector::<T::Output>::new();
    v.push(t * 2);
    return v;
}
fn both<T: Make<i32>>(t: &T) [T::Out; 2] { return t.make2(1, 2); }
fn flip<T: Make<bool>>(t: &T) T::Out { return t.make(true); }
fn via<T: Named>(t: &T) T::Out { return t.make(40); }
fn put<T: IndexMut<String, []mut String> + Index<String, []String>>(t: &mut T, i: usize) usize {
    t[i] = String::from_str("xyz");
    let r = &mut t[i];
    r.push_str("!");
    return t[i].len();
}
const WIDE: i64 = wide(M { v: 9 });
const SUM: M = sum(M { v: 2 }, M { v: 5 });
fn main() i32 {
    if acc(M { v: 3 }, M { v: 4 }).v != 11 || sh(M { v: 1 }).v != -5 || wide(M { v: 9 }) != 10 {
        return 1;
    }
    static_assert(WIDE == 10 && SUM.v == 7);
    let v = rep(W { v: 7u8 }, 3);
    if v.len() != 3 || v[2] != 7 {
        return 2;
    }
    let s = cat(&N { s: String::from_str("ab") }, &N { s: String::from_str("cd") });
    if s.as_str() != "abcd" {
        return 3;
    }
    let w = nest(W { v: 1i64 });
    if w.len() != 1 || w[0].len() != 2 {
        return 4;
    }
    let k = K { base: 10 };
    let p = both(&k);
    if p[0].as_str() != "11" || p[1].as_str() != "12" || flip(&k) || via(&k).as_str() != "50" {
        return 5;
    }
    let mut b = B { d: [String::from_str("a"), String::from_str("b")] };
    if put(&mut b, 1) != 4 || b.d[1].as_str() != "xyz!" || b.d[0].as_str() != "a" {
        return 6;
    }
    return 0;
}
)",
        0,
    );
}

// A by-reference operator operand of a narrower numeric type (a literal, an `i32` local) is widened to
// the parameter's element type before it is borrowed: the method reads a full `i64`.
fn operator_operand_widens_before_its_borrow(b: &mut h::ExitBatch) {
    b.add(
        "operator operand widens before its borrow",
        M"(struct G { pub v: i64 }
extend G as Add<i64> {
    type Output = i64;
    pub fn add(self: &G, other: &i64) i64 { return self.v + *other; }
}
fn main() i32 {
    let h = G { v: 1 };
    let x: i32 = -2;
    let s = h + 3000000000;
    let t = h + 2;
    let u = h + x;
    return (s + t + u - 3000000003) as i32;
}
)",
        0,
    );
}

// An interface's associated function called through a type parameter (`T::count()`) runs the
// conformance the parameter names, whatever its result or first argument, also at compile time
// and for a generic extend.
fn associated_functions_through_bounds(b: &mut h::ExitBatch) {
    b.add(
        "associated functions through bounds",
        M"(interface I<A> {
    fn count() usize;
    fn make() Self;
    fn from_a(a: A) Self;
}
struct P { pub v: i32 }
extend P as I<i32> {
    pub const fn count() usize { return 7; }
    pub fn make() P { return P { v: 1 }; }
    pub fn from_a(a: i32) P { return P { v: a }; }
}
extend P as I<bool> {
    pub const fn count() usize { return 9; }
    pub fn make() P { return P { v: 2 }; }
    pub fn from_a(a: bool) P {
        if a {
            return P { v: 5 };
        }
        return P { v: 6 };
    }
}
struct W<T> { pub v: T }
extend<T> W<T> as I<u8> {
    pub const fn count() usize { return sizeof(T); }
    pub fn make() W<T> { return W { v: unsafe Reflect::zeroed::<T>() }; }
    pub fn from_a(a: u8) W<T> { return W { v: unsafe Reflect::zeroed::<T>() }; }
}
const fn g<T: I<bool>>() usize { return T::count(); }
const fn h<T: I<i32>>() usize { return T::count() * 3; }
const fn g2<T: I<u8>>() usize { return T::count() * 3; }
fn fa<T: I<bool>>(b: bool) T { return T::from_a(b); }
fn mk<T: I<i32>>() T { return T::make(); }
const G: usize = g::<P>();
const H: usize = h::<P>();
const WC: usize = g2::<W<u64>>();
fn main() i32 {
    static_assert(G == 9 && H == 21 && WC == 24);
    let p: P = fa(true);
    let q: P = mk();
    if g::<P>() != 9 || h::<P>() != 21 || g2::<W<u16>>() != 6 || p.v != 5 || q.v != 1 {
        return 1;
    }
    return 0;
}
)",
        0,
    );
}

// Interfaces whose methods return several results or a fixed array are dyn-compatible: `&dyn`,
// `&mut dyn` and `Box<dyn>` calls destructure the slot's carrier, inherited defaults and overrides
// both dispatch, a generic interface reads its dyn arguments, and owned results are freed once.
fn dyn_methods_with_several_results(b: &mut h::ExitBatch) {
    b.add(
        "dyn methods with several results",
        M"(interface Shape {
    fn dims(self: &Self) (i32, String);
    fn corners(self: &Self) [i32; 2];
    fn grow(self: &mut Self, by: i32) (i32, i32);
    fn label(self: &Self) (String, i32) {
        let (w, n) = self.dims();
        let mut s = String::from_str("shape:");
        s.push_string(&n);
        return (s, w * 10);
    }
    fn pair(self: &Self) [String; 2] {
        return [String::from_str("a"), String::from_str("b")];
    }
}
struct Rect { pub w: i32, pub h: i32 }
extend Rect as Shape {
    pub fn dims(self: &Self) (i32, String) { return (self.w * self.h, String::from_str("rect")); }
    pub fn corners(self: &Self) [i32; 2] { return [self.w, self.h]; }
    pub fn grow(self: &mut Self, by: i32) (i32, i32) {
        self.w += by;
        self.h += by;
        return (self.w, self.h);
    }
    pub fn pair(self: &Self) [String; 2] { return [String::from_str("r"), String::from_str("q")]; }
}
struct Dot { pub r: i32 }
extend Dot as Shape {
    pub fn dims(self: &Self) (i32, String) { return (self.r, String::from_str("dot")); }
    pub fn corners(self: &Self) [i32; 2] { return [0, 0]; }
    pub fn grow(self: &mut Self, by: i32) (i32, i32) {
        self.r += by;
        return (self.r, 0);
    }
    pub fn label(self: &Self) (String, i32) { return (String::from_str("dot!"), 1); }
}
interface Src<A> {
    fn get(self: &Self) (A, String);
    fn both(self: &Self) [A; 2] {
        let (a, s) = self.get();
        let (b, t) = self.get();
        return [a, b];
    }
}
struct K { pub v: i32 }
extend K as Src<i32> {
    pub fn get(self: &Self) (i32, String) { return (self.v, String::from_str("k")); }
}
extend K as Src<bool> {
    pub fn get(self: &Self) (bool, String) { return (self.v > 0, String::from_str("kb")); }
}
fn show(s: &dyn Shape) i32 {
    let (a, n) = s.dims();
    let c = s.corners();
    let (l, k) = s.label();
    let p = s.pair();
    return a + c[0] + c[1] + n.len() as i32 + l.len() as i32 + k + p[0].len() as i32;
}
fn bump(s: &mut dyn Shape) i32 {
    let (x, y) = s.grow(2);
    return x + y;
}
fn use_i(s: &dyn Src<i32>) i32 {
    let (a, t) = s.get();
    let p = s.both();
    return a + p[1] + t.len() as i32;
}
fn use_b(s: &dyn Src<bool>) bool {
    let (a, t) = s.get();
    return a && t.as_str() == "kb";
}
fn main() i32 {
    let mut r = Rect { w: 2, h: 3 };
    let d = Dot { r: 5 };
    if show(&r) != 6 + 5 + 4 + 10 + 60 + 1 || show(&d) != 5 + 0 + 3 + 4 + 1 + 1 {
        return 1;
    }
    if bump(&mut r) != 9 {
        return 2;
    }
    let mut v = Vector::<Box<dyn Shape>>::new();
    v.push(Box::<Rect>::new(Rect { w: 1, h: 1 }));
    v.push(Box::<Dot>::new(Dot { r: 9 }));
    let mut t = 0;
    for i in 0..v.len() {
        let (a, n) = v[i].dims();
        let (l, k) = v.at(i).label();
        t = t + a + k + n.len() as i32 + l.len() as i32;
    }
    if t != 1 + 10 + 4 + 10 + 9 + 1 + 3 + 4 {
        return 3;
    }
    let mut b: Box<dyn Shape> = Box::<Dot>::new(Dot { r: 1 });
    let (g, h) = b.grow(4);
    let k = K { v: 4 };
    if g != 5 || h != 0 || use_i(&k) != 9 || !use_b(&k) {
        return 4;
    }
    return 0;
}
)",
        0,
    );
}

// A generic argument a bound alone decides: the one fitting conformance.
fn inference_from_the_one_fitting_conformance(b: &mut h::ExitBatch) {
    b.add(
        "bound inference",
        M"(interface I<A> { fn get(self: &Self) A; }
struct P { pub v: i32 }
extend P as I<i32> { pub fn get(self: &Self) i32 { return self.v; } }
extend P as I<bool> { pub fn get(self: &Self) bool { return self.v > 0; } }
struct Q { pub v: i32 }
extend Q as I<u8> { pub fn get(self: &Self) u8 { return self.v as u8; } }
fn f<A, T: I<A>>(t: T) A { return t.get(); }
fn g<A, T: I<A>>(t: T, a: A) A { return a; }
fn outer<U: I<bool>>(u: U) bool { let r = f(u); return r; }
fn main() i32 {
    let q = f(Q { v: 3 });
    let x: bool = f(P { v: 3 });
    let y = g(P { v: 1 }, 5);
    if q != 3u8 || !x || y != 5 || !outer(P { v: 2 }) {
        return 1;
    }
    return 0;
}
)",
        0,
    );
}

// An inherited default of a generic interface called on a concrete receiver runs under the
// conformance the call's arguments select (`Self::Out` included), as a call through a bound does.
fn inherited_default_of_a_generic_interface(b: &mut h::ExitBatch) {
    b.add(
        "inherited default on a concrete receiver",
        M"(interface Make<A> {
    type Out;
    fn make(self: &Self, a: A) Self::Out;
    fn make2(self: &Self, a: A, b: A) [Self::Out; 2] { return [self.make(a), self.make(b)]; }
    fn sum(self: &Self, a: A, b: A) i32 { return 2; }
}
struct K { pub base: i32 }
extend K as Make<i32> {
    type Out = String;
    pub fn make(self: &Self, a: i32) String {
        let mut s = String::new();
        s.format_into("{}", self.base + a);
        return s;
    }
    pub fn sum(self: &Self, a: i32, b: i32) i32 { return a + b; }
}
extend K as Make<bool> {
    type Out = bool;
    pub fn make(self: &Self, a: bool) bool { return !a; }
}
fn one() i32 { return 1; }
fn yes() bool { return true; }
fn main() i32 {
    let k = K { base: 10 };
    let x = 3;
    let p = k.make2(1, 2);
    let q = k.make2(true, false);
    let r = k.make2(x, one());
    let s = k.make2(yes(), !yes());
    if p[0].as_str() != "11" || p[1].as_str() != "12" || q[0] || !q[1] || r[0].as_str() != "13" || s[0] {
        return 1;
    }
    if k.sum(x, 4) != 7 {
        return 2;
    }
    return 0;
}
)",
        0,
    );
}

// A receiver that overrides a default in one conformance and inherits it in another: the call's
// arguments choose among both, and the chosen conformance's body runs directly, through a path,
// through auto-deref, through a bound, through dyn and at compile time.
fn override_and_inherited_default_compete_by_arguments(b: &mut h::ExitBatch) {
    b.add(
        "an override and an inherited default",
        M"(interface Make<A> {
    fn make(self: &Self, a: A) String;
    fn sum(self: &Self, a: A, b: A) String {
        let mut s = self.make(a);
        s.push_str(self.make(b).as_str());
        return s;
    }
}
struct K { pub base: i32 }
extend K as Make<i32> {
    pub fn make(self: &Self, a: i32) String {
        let mut s = String::new();
        s.format_into("{}", self.base + a);
        return s;
    }
    pub fn sum(self: &Self, a: i32, b: i32) String {
        let mut s = String::new();
        s.format_into("{}", a + b);
        return s;
    }
}
extend K as Make<bool> {
    pub fn make(self: &Self, a: bool) String {
        return String::from_str(if a { "t" } else { "f" });
    }
}
const fn tf(t: bool) i32 {
    let k = K { base: 1 };
    return if k.sum(t, !t).as_str() == "tf" { 1 } else { 2 };
}
const C: i32 = tf(true);
fn via<T: Make<bool>>(t: &T) String { return t.sum(false, true); }
fn dy(d: &dyn Make<bool>) String { return d.sum(true, true); }
fn main() i32 {
    let k = K { base: 10 };
    let b = Box::<K>::new(K { base: 20 });
    let x = true;
    if k.sum(true, false).as_str() != "tf" || k.sum(x, x).as_str() != "tt" || k.sum(3, 4).as_str() != "7" {
        return 1;
    }
    if K::sum(&k, false, false).as_str() != "ff" || K::sum(&k, 1, 2).as_str() != "3" {
        return 2;
    }
    if b.sum(false, true).as_str() != "ft" || b.sum(5, 5).as_str() != "10" {
        return 3;
    }
    if via(&k).as_str() != "ft" || dy(&k).as_str() != "tt" || C != 1 || tf(false) != 2 {
        return 4;
    }
    return 0;
}
)",
        0,
    );
}

@test
fn exit_cases_02() {
    let mut b = h::ExitBatch::new();
    container_from_list(&mut b);
    prelude_call_inside_generic_body(&mut b);
    sso_budget_follows_pointer_width(&mut b);
    const_generic_array_length_inferred(&mut b);
    names_that_are_standard_macros(&mut b);
    names_that_c_headers_declare(&mut b);
    array_const_read_as_slice_keeps_array_storage(&mut b);
    static_slice_result(&mut b);
    question_moves_a_free_payload(&mut b);
    for_over_array_literal(&mut b);
    own_eq_requires_own_hash_into_cases(&mut b);
    assert_eq_reads_a_call_result_once(&mut b);
    instance_static_assert_calls_a_function_cases(&mut b);
    b.run();
}

@test
fn exit_cases_05() {
    let mut b = h::ExitBatch::new();
    bound_call_arguments_resolve_in_the_caller(&mut b);
    constant_through_nested_generic_calls(&mut b);
    f32_to_integer_saturates_at_every_width(&mut b);
    constant_of_an_inherited_default_on_an_instance(&mut b);
    constant_of_an_inherited_default_in_a_generic_function(&mut b);
    conformance_choice_ignores_declaration_order(&mut b);
    qualified_associated_calls_of_generic_extends(&mut b);
    projection_prefers_the_own_conformance(&mut b);
    u64_range_pattern_bounds_past_i64(&mut b);
    call_results_viewed_as_slices(&mut b);
    boxed_dyn_frees_through_its_allocator(&mut b);
    dyn_runs_the_conformance_with_its_arguments(&mut b);
    borrowed_and_owned_erasures_of_one_pair(&mut b);
    b.run();
}

@test
fn exit_cases_06() {
    let mut b = h::ExitBatch::new();
    conformance_selected_by_checked_argument(&mut b);
    conformance_selected_by_expected_result(&mut b);
    bound_calls_run_the_conformance_with_its_arguments(&mut b);
    several_result_fn_values(&mut b);
    array_result_fn_values(&mut b);
    operators_and_associated_types_through_bounds(&mut b);
    operator_operand_widens_before_its_borrow(&mut b);
    associated_functions_through_bounds(&mut b);
    dyn_methods_with_several_results(&mut b);
    inference_from_the_one_fitting_conformance(&mut b);
    inherited_default_of_a_generic_interface(&mut b);
    override_and_inherited_default_compete_by_arguments(&mut b);
    b.run();
}

// A boxed zero-sized value erased to `Box<dyn I>` holds the sentinel, which was never allocated: dropping
// the box runs the value's `free` and frees nothing.
fn boxed_zero_sized_dyn_values_drop_without_freeing(b: &mut h::ExitBatch) {
    b.add(
        "a boxed zero-sized dyn value",
        "interface I {\n    fn f(self: &Self) i32;\n}\n\nstruct Z {}\n\nextend Z as I {\n    pub fn f(self: &Self) i32 {\n        return 1;\n    }\n}\n\nstruct W {}\n\nstatic mut FREED: i32 = 0;\n\nextend W as I {\n    pub fn f(self: &Self) i32 {\n        return 2;\n    }\n}\n\nextend W as Free {\n    pub fn free(self: &mut Self) {\n        unsafe FREED = unsafe FREED + 1;\n    }\n}\n\nfn main() i32 {\n    let mut v = Vector::<Box<dyn I>>::new();\n    v.push(Box::new(Z {}));\n    v.push(Box::new(W {}));\n    let s = v[0].f() + v[1].f();\n    v.clear();\n    return s - 3 + unsafe FREED - 1;\n}\n",
        0,
    );
}

@test
fn exit_cases_10() {
    let mut b = h::ExitBatch::new();
    closure_declared_return_type_resolves(&mut b);
    array_field_coerces_to_slice(&mut b);
    array_coerces_to_slice_everywhere(&mut b);
    closures_nest_to_any_depth(&mut b);
    closure_env_per_instance(&mut b);
    dyn_fn_types_in_bodies(&mut b);
    closure_captures_every_binding_kind(&mut b);
    ref_mutability_mangles_apart_cases(&mut b);
    deref_beyond_methods(&mut b);
    box_set_frees_the_previous_value(&mut b);
    generic_values_left_behind_are_dropped(&mut b);
    scoped_where_copy_keeps_sibling_drops(&mut b);
    scalar_instance_drops_nothing_cases(&mut b);
    leak_tracker_reports_over_aligned_blocks(&mut b);
    panic_parts_joins_its_message_cases(&mut b);
    a_program_interface_named_free_is_not_the_marker(&mut b);
    box_reaches_a_generic_reference_param_unchanged(&mut b);
    derive_takes_lifetime_parameters(&mut b);
    tuple_slots_widen_their_numbers(&mut b);
    null_array_elements_take_the_expected_type_cases(&mut b);
    zero_length_array_views_cases(&mut b);
    negative_const_generic_arguments_cases(&mut b);
    generic_extend_associated_constants_cases(&mut b);
    u64_const_generic_arguments_cases(&mut b);
    typed_const_generic_expressions_cases(&mut b);
    const_generic_steps_at_compile_time_cases(&mut b);
    local_constants_use_generic_parameters_cases(&mut b);
    qualified_const_generic_arguments_cases(&mut b);
    instance_static_assert_of_a_method_with_its_own_parameters_cases(&mut b);
    float_to_int_unchecked_cases(&mut b);
    box_deref_place_writes_cases(&mut b);
    boxed_zero_sized_dyn_values_drop_without_freeing(&mut b);
    for_over_a_range_value(&mut b);
    b.run();
}

// The iterable is a range stored in a binding, not a literal `a..b` in the loop header: this takes the
// range-value lowering rather than the fast literal-range path.
fn for_over_a_range_value(b: &mut h::ExitBatch) {
    b.add(
        "a for over a range value",
        "fn main() i32 {\n    let r = 0..10;\n    let mut s = 0;\n    for i in r {\n        s += i;\n    }\n    return s - 45;\n}\n",
        0,
    );
}
