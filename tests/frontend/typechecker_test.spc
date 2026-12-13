// Self-hosted port of tests/typechecker_test.c: typecheck accept/reject oracle driven in-process
// through tests::harness. Every expect_ok/expect_error case is transcribed verbatim; the C
// AST-inspection cases (computed scalar/pointer/reference/literal/inferred/str-member types) are dropped.
import tests::harness as h;
import tests::cli_harness as cli;
import driver_shim as shim;

@test
fn ok() {
    h::expect_ok(
        "field access",
        "struct P { pub x: i32, }\nfn main() i32 { let p: P = P { x: 1, }; let y: i32 = p.x; return y; }\n",
    );
    h::expect_ok(
        "method call binds self",
        "struct P { pub x: i32, }\nextend P { fn get(self: P) i32 { return self.x; } }\nfn main() i32 { let p: P = P { x: 1, }; let y: i32 = p.get(); return 0; }\n",
    );
    h::expect_ok("entry point fn main() i32", "fn main() i32 { return 0; }\n");
    h::expect_ok("string literal is str", "fn main() i32 { let s: str = \"hi\"; let n: usize = s.len(); return 0; }\n");
    h::expect_ok("str ptr field indexes to u8", "fn first(s: str) u8 { return unsafe s.ptr()[0]; }\n");
    h::expect_ok(
        "private field reachable via self",
        "struct S { v: i32, }\nextend S { fn get(self: &S) i32 { return self.v; } }\n",
    );
    h::expect_ok(
        "private field constructible inside extend",
        "struct S { v: i32, }\nextend S { fn make() S { return S { v: 1, }; } }\n",
    );
    h::expect_ok("pub field readable from outside", "struct S { pub v: i32, }\nfn f(s: S) i32 { return s.v; }\n");
    h::expect_ok(
        "field and same-named method coexist",
        "struct S { pub len: i32, }\nextend S { pub fn len(self: &S) i32 { return self.len; } }\nfn use(s: S) i32 { return s.len + s.len(); }\n",
    );
    h::expect_ok("literal coercion", "fn main() i32 { let x: u8 = 5; return 0; }\n");
    h::expect_ok("inferred binding", "fn main() i32 { let x = 1; let y: i32 = x; return 0; }\n");
    h::expect_ok(
        "float literals initialize floats",
        "fn main() i32 { let f: f64 = 0.0; let g: f32 = 5.0; let h: f64 = -3.0; return 0; }\n",
    );
    h::expect_err_msg(
        "a mismatch names the alias the annotation writes",
        "fn main() i32 { let h: f16 = 1.5; return 0; }\n",
        "mismatched types: expected 'f16', found 'f32'",
    );
    h::expect_ok(
        "builtin marker bound",
        "fn id<T: Clone>(x: T) T { return x; }\nfn main() i32 { return id::<i32>(0); }\n",
    );
    h::expect_ok(
        "complex Clone Default bounds",
        "fn clone_of<T: Clone>(x: &T) T { return x.clone(); }\nfn zero<T: Default>() T { return T::default(); }\nfn main() i32 { let z: c64 = 1.0; let b = clone_of::<c64>(&z); let c = zero::<c64>(); return 0; }\n",
    );
    h::expect_ok(
        "builtin inherent scalar methods",
        "fn main() i32 { let x: i32 = -5; let y: u32 = 8; let z: i32 = 9; let a = x.abs() + x.signum() + z.clamp(0, 7);\nlet f: f64 = 9.0; let g: f64 = -2.5; let h: f32 = 4.0; let r: f32 = h.sqrt();\nif !y.is_power_of_two() { return 1; } if !(f.sqrt() + g.abs()).is_finite() { return 2; } return a + r as i32; }\n",
    );
    h::expect_ok(
        "char literal coerces to any int slot",
        "fn take(b: u8) u8 { return b; }\nfn main() i32 { let x: u8 = 'l'; let y: u32 = 'A'; let z: u8 = take('z'); return 0; }\n",
    );
    h::expect_ok(
        "call argument types",
        "fn add(a: i32, b: i32) i32 { return a; }\nfn main() i32 { let z: i32 = add(1, 2); return 0; }\n",
    );
    h::expect_ok("bool condition", "fn main() i32 { if (true) { } return 0; }\n");
    h::expect_ok("switch name binding", "fn classify(c: u8) i32 { return switch c { 0 => 1, n => 2, _ => 0, }; }\n");
    h::expect_ok(
        "struct pattern field",
        "struct P { pub x: i32, }\nfn f(p: P) i32 { return switch p { P { x: v } => v, }; }\n",
    );
    h::expect_ok("pointer offset", "fn f(p: *i32) i32 { let q: *i32 = unsafe (p + 1); return unsafe *q; }\n");
    h::expect_ok("pointer minus int", "fn f(p: *i32) i32 { let q: *i32 = unsafe (p - 1); return unsafe *q; }\n");
    h::expect_ok("int plus pointer", "fn f(p: *i32) i32 { let q: *i32 = unsafe (1 + p); return unsafe *q; }\n");
    h::expect_ok("pointer difference", "fn f(a: *i32, b: *i32) isize { return unsafe (a - b); }\n");
    h::expect_ok("explicit void bare return", "fn f() { return; }\n");
    h::expect_ok("range adopts usize bound", "fn f(n: usize) { for i in 0..n { let x: usize = i; } }\n");
    h::expect_ok(
        "associated new call",
        "struct String {}\nextend String { fn new() String { return String {}; } }\nfn f() String { return String::new(); }\n",
    );
    h::expect_ok(
        "reference coerces to const pointer",
        "fn take(p: *const i32) i32 { return unsafe *p; }\nfn give(x: i32) i32 { return take(&x); }\n",
    );
    h::expect_ok(
        "pointer erases to void pointer",
        "fn take(p: *mut void) {}\nfn cview(p: *const void) {}\nfn f(x: *mut i32, c: *const i32) { take(x); cview(x); cview(c); }\n",
    );
    h::expect_err_msg(
        "const pointer does not erase to mut void",
        "fn take(p: *mut void) {}\nfn f(c: *const i32) { take(c); }\n",
        "mismatched types: expected '*mut void', found '*const i32'",
    );
    h::expect_err_msg(
        "void pointer does not invent a type implicitly",
        "fn f(p: *mut void) *mut i32 { return p; }\n",
        "mismatched types: expected '*mut i32', found '*mut void'",
    );
}

@test
fn errors() {
    h::expect_err_msg(
        "use after move",
        "struct R { pub t: i32 }\nextend R as Free { fn free(self: &mut Self) {} }\nfn main() i32 { let a = R { t: 1 }; let b = a; return a.t; }\n",
        "use of moved value",
    );
    h::expect_err_msg(
        "use after conditional move",
        "struct R { pub t: i32 }\nextend R as Free { fn free(self: &mut Self) {} }\nfn take(r: R) {}\nfn main() i32 { let a = R { t: 1 }; if true { take(a); } return a.t; }\n",
        "use of moved value",
    );
    h::expect_err_msg(
        "use after move on both branches",
        "struct R { pub t: i32 }\nextend R as Free { fn free(self: &mut Self) {} }\nfn take(r: R) {}\nfn main() i32 { let a = R { t: 1 }; if true { take(a); } else { take(a); } return a.t; }\n",
        "use of moved value",
    );
    h::expect_ok(
        "sibling-branch move does not taint the other arm",
        "struct R { pub t: i32 }\nextend R as Free { fn free(self: &mut Self) {} }\nfn take(r: R) {}\nfn main() i32 { let a = R { t: 1 }; if false { take(a); } else { return a.t; } return 0; }\n",
    );
    h::expect_err_msg(
        "use after explicit free",
        "struct R { pub t: i32 }\nextend R as Free { fn free(self: &mut Self) {} }\nfn take(r: R) {}\nfn main() i32 { let mut a = R { t: 1 }; a.free(); return a.t; }\n",
        "use after free",
    );
    h::expect_err_msg(
        "use after by-value-self method call",
        "struct R { pub t: i32 }\nextend R as Free { fn free(self: &mut Self) {} }\nfn take(r: R) {}\nextend R { fn consume(self: R) i32 { return self.t; } }\nfn main() i32 { let a = R { t: 1 }; let x = a.consume(); return a.t; }\n",
        "use of moved value",
    );
    h::expect_ok(
        "by-ref-self method call does not consume the receiver",
        "struct R { pub t: i32 }\nextend R as Free { fn free(self: &mut Self) {} }\nfn take(r: R) {}\nextend R { fn peek(self: &R) i32 { return self.t; } }\nfn main() i32 { let a = R { t: 1 }; let x = a.peek(); return a.t + x; }\n",
    );
    // A raw pointer copies, also to a Free type: a struct field takes it and the parameter stays usable.
    h::expect_ok(
        "raw pointer to a Free type copies",
        "struct R { pub t: i32 }\nextend R as Free { fn free(self: &mut Self) {} }\nstruct H { pub p: *mut R, pub t: i32 }\nfn mk(p: *mut R) H { return H { p: p, t: unsafe (*p).t }; }\n",
    );
    h::expect_err_msg(
        "read of uninitialized binding",
        "fn main() i32 { let mut x: i32; return x; }\n",
        "use of possibly uninitialized value",
    );
    h::expect_err_msg(
        "read of conditionally-initialized binding",
        "fn main() i32 { let mut x: i32; if true { x = 5; } return x; }\n",
        "use of possibly uninitialized value",
    );
    h::expect_err_msg(
        "value read of uninitialized array element",
        "fn main() i32 { let mut a: [i32; 4]; return a[0]; }\n",
        "use of possibly uninitialized value",
    );
    h::expect_err_msg(
        "deferred-init Free binding",
        "struct R { pub t: i32 }\nextend R as Free { fn free(self: &mut Self) {} }\nfn main() i32 { let mut x: R; x = R { t: 1 }; return 0; }\n",
        "must be initialized when declared",
    );
    h::expect_ok("definitely initialized before read", "fn main() i32 { let mut x: i32; x = 7; return x; }\n");
    h::expect_ok(
        "initialized on every branch before read",
        "fn main() i32 { let mut x: i32; if true { x = 5; } else { x = 6; } return x; }\n",
    );
    h::expect_err_msg(
        "a borrow of an uninitialized buffer reads it",
        "extern \"C\" { fn memset(p: *mut char, c: i32, n: usize) i32; }\nfn main() i32 { let mut buf: [char; 8]; unsafe memset(&mut buf[0], 0, 8); return 0; }\n",
        "use of possibly uninitialized value",
    );
    h::expect_err_msg(
        "let mismatch",
        "fn main() i32 { let b: bool = 1; }\n",
        "mismatched types: expected 'bool', found 'i32'",
    );
    h::expect_err_msg(
        "float literal not assignable to int",
        "fn main() i32 { let i: i32 = 0.0; }\n",
        "mismatched types: expected 'i32', found 'f32'",
    );
    h::expect_ok(
        "f32 is Eq/Ord/Hash via total order",
        "fn needs<T: Eq>(x: T) bool { return true; }\nfn ord<T: Ord>(x: T) bool { return true; }\nfn h<T: Hash>(x: T) bool { return true; }\nfn main() i32 { if needs::<f32>(0.0) && ord::<f32>(0.0) && h::<f32>(0.0) { return 1; } return 0; }\n",
    );
    h::expect_err_msg(
        "c64 is not Ord",
        "fn ord<T: Ord>(x: T) bool { return true; }\nfn main() i32 { if ord::<c64>(0.0 as c64) { return 1; } return 0; }\n",
        "does not satisfy bound 'Ord'",
    );
    h::expect_err_msg(
        "non-literal char not assignable to u8",
        "fn f(c: char) u8 { return c; }\n",
        "mismatched types: expected 'u8', found 'char'",
    );
    h::expect_err_msg(
        "argument type",
        "fn g(a: bool) {}\nfn main() i32 { g(1); }\n",
        "mismatched types: expected 'bool', found 'i32'",
    );
    h::expect_err_msg("argument count", "fn g(a: i32) {}\nfn main() i32 { g(1, 2); }\n", "expected 1 argument");
    h::expect_err_msg(
        "arithmetic operator without method",
        "struct P { pub x: i32 }\nfn main() i32 { let a = P { x: 1 }; let b = P { x: 2 }; let c = a + b; return 0; }\n",
        "has no 'add' method",
    );
    h::expect_err_msg(
        "index operator without method",
        "struct P { pub x: i32 }\nfn main() i32 { let a = P { x: 1 }; return a[0]; }\n",
        "has no 'index' method",
    );
    h::expect_err_msg(
        "? in a non-Option/Result function",
        "fn f() i32 { let o = Option::<i32>::some(1); let v = o?; return v; }\n",
        "requires the function to return an Option",
    );
    h::expect_err_msg(
        "? on a non-Option/Result operand",
        "fn f() Option<i32> { let x = 5; let v = x?; return Option::<i32>::some(v); }\n",
        "requires an Option or Result operand",
    );
    h::expect_err_msg(
        "unknown field",
        "struct P { pub x: i32, }\nfn main() i32 { let p: P = P { x: 1, }; p.y; }\n",
        "no field or method 'y'",
    );
    h::expect_err_msg(
        "unknown str field",
        "fn f(s: str) i32 { return s.bogus as i32; }\n",
        "no field or method 'bogus'",
    );
    // A field without a modifier is its file's: every code of the file reads it, in member access, literals
    // and every pattern form; another file is `visibility_test`'s.
    h::expect_ok(
        "a private field in its file",
        "struct S { v: i32, pub w: i32, }\nstruct B {}\nextend B { fn peek(s: S) i32 { return s.v; } }\nfn f(s: S, o: Option<S>, a: [S; 2]) i32 {\n    let t: S = S { v: 1, w: 2, };\n    let mut n = s.v + t.v + switch s { S { v, .. } => v, };\n    if let S { w, v: x } = t { n += w + x; }\n    while let Some(S { v }) = o { return v; }\n    for S { v, .. } in a { n += v; }\n    return n + switch o { Some(S { v: 1, .. }) => 1, _ => 0, };\n}\n",
    );
    h::expect_ok(
        "a rest pattern names no field",
        "struct S { v: i32, pub w: i32, }\nfn f(s: S) i32 { return switch s { S { w, .. } => w, }; }\n",
    );
    h::expect_ok(
        "private field in a struct pattern inside the type's extend",
        "struct S { v: i32, }\nextend S { fn get(self: S) i32 { return switch self { S { v } => v, }; } }\n",
    );
    // A pattern names a variant bare or qualified; a qualified one must name the matched type's.
    h::expect_ok(
        "qualified variant in a switch pattern",
        "enum E { A(i32, i32), B, }\nfn f(e: E) i32 { return switch e { E::A(x, _) => x, E::B => 0, }; }\n",
    );
    h::expect_ok(
        "qualified variant in an if-let pattern",
        "enum E { A(i32, i32), B, }\nfn f(e: E) bool { if let E::A(..) = e { return true; } return false; }\n",
    );
    h::expect_err_msg(
        "qualified unit variant of another enum",
        "enum E { A(i32), B, }\nenum F { A(i32), B, }\nfn f(e: E) i32 { return switch e { F::B => 1, _ => 0, }; }\n",
        "pattern 'F::B' does not name a variant of the matched type 'E'",
    );
    h::expect_err_msg("non-bool condition", "fn main() i32 { if (1) { } }\n", "must be 'bool'");
    h::expect_err_msg(
        "assign immutable",
        "fn main() i32 { let x: i32 = 1; x = 2; }\n",
        "cannot assign to this expression",
    );
    h::expect_err_msg(
        "assign immutable match binding",
        "enum Opt { None, Some(i32), }\nfn main() i32 { let o = Opt::Some(1); return switch o { Some(x) => { x = 2; x }, None => { 0 }, }; }\n",
        "cannot assign to this expression",
    );
    h::expect_ok(
        "mut match binding is assignable",
        "enum Opt { None, Some(i32), }\nfn main() i32 { let o = Opt::Some(1); return switch o { Some(mut x) => { x = 2; x }, None => { 0 }, }; }\n",
    );
    h::expect_err_msg(
        "owning-type let still not reassignable",
        "struct Buf { pub p: *mut u8, }\nfn f(b: Buf, c: Buf) { let x: Buf = b; x = c; }\n",
        "cannot assign to this expression",
    );
    h::expect_err_msg(
        "&mut self on immutable let rejected",
        "struct Buf { pub p: *mut u8, }\nextend Buf { fn clear(self: &mut Buf) { self.p = null; } }\nfn f(b: Buf) { let x: Buf = b; x.clear(); }\n",
        "cannot call a '&mut self' method on an immutable binding",
    );
    h::expect_ok(
        "&mut self on let mut allowed",
        "struct Buf { pub p: *mut u8, }\nextend Buf { fn clear(self: &mut Buf) { self.p = null; } }\nfn f(b: Buf) { let mut x: Buf = b; x.clear(); }\n",
    );
    h::expect_ok(
        "&mut self through &mut param",
        "struct Buf { pub p: *mut u8, }\nextend Buf { fn clear(self: &mut Buf) { self.p = null; } }\nfn f(b: &mut Buf) { b.clear(); }\n",
    );
    h::expect_err_msg(
        "&mut of immutable binding rejected",
        "fn use_p(p: &mut i32) {}\nfn f() { let x: i32 = 1; use_p(&mut x); }\n",
        "cannot take '&mut'",
    );
    h::expect_ok("&mut of let mut allowed", "fn use_p(p: &mut i32) {}\nfn f() { let mut x: i32 = 1; use_p(&mut x); }\n");
    h::expect_err_msg(
        "return &local",
        "fn bad() *const i32 { let x: i32 = 10; return &x; }\n",
        "does not outlive the call",
    );
    h::expect_err_msg(
        "return &mut local",
        "fn bad() *mut i32 { let mut x: i32 = 10; return &mut x; }\n",
        "does not outlive the call",
    );
    h::expect_err_msg("return &param", "fn bad(x: i32) *const i32 { return &x; }\n", "function parameter");
    h::expect_err_msg(
        "return (&local) as usize",
        "fn bad() usize { let x: i32 = 10; return ((&x) as usize); }\n",
        "does not outlive the call",
    );
    h::expect_ok("return &global const is fine", "const G: i32 = 7;\nfn ok() &'static i32 { return &G; }\n");
    h::expect_ok("return a deref'd pointer param is fine", "fn ok(p: &i32) i32 { return *p; }\n");
    h::expect_ok(
        "address of a field through a reference param is fine",
        "struct P { pub x: i32 }\nfn ok(p: &P) &i32 { return &p.x; }\n",
    );
    h::expect_err_msg(
        "return mismatch",
        "fn f() i32 { return true; }\n",
        "mismatched types: expected 'i32', found 'bool'",
    );
    h::expect_err_msg("index non-array", "fn main() i32 { let x: i32 = 1; let y: i32 = x[0]; }\n", "cannot index");
    h::expect_err_msg(
        "unknown init field",
        "struct P { pub x: i32, }\nfn main() i32 { let p: P = P { y: 1, }; }\n",
        "no field 'y'",
    );
    h::expect_err_msg(
        "pointer plus pointer",
        "fn f(a: *i32, b: *i32) { let c = unsafe (a + b); }\n",
        "invalid pointer arithmetic",
    );
    h::expect_err_msg(
        "non-integer pointer offset",
        "fn f(p: *i32, y: f64) { let q = unsafe (p + y); }\n",
        "pointer arithmetic requires an integer offset",
    );
    h::expect_err_msg(
        "const pointer does not coerce to reference",
        "fn take(r: &i32) i32 { return *r; }\nfn give(p: *const i32) i32 { return take(p); }\n",
        "mismatched types: expected '&i32', found '*const i32'",
    );
    h::expect_err_msg("main returning void", "fn main() { }\n", "'main' must be declared 'fn main() i32'");
    h::expect_err_msg("main with no return type", "fn main() { return; }\n", "'main' must be declared 'fn main() i32'");
    h::expect_err_msg(
        "main with a wrong return type",
        "fn main() bool { return true; }\n",
        "'main' must be declared 'fn main() i32'",
    );
    h::expect_ok("main with argv vector", "fn main(argv: Vector<str>) i32 { return argv.len() as i32; }\n");
    h::expect_err_msg(
        "main with raw argv",
        "fn main(argc: i32, argv: *mut *mut char) i32 { return argc; }\n",
        "fn main(argv: Vector<str>) i32",
    );
    h::expect_err_msg(
        "main with bad parameters",
        "fn main(x: i32) i32 { return 0; }\n",
        "'main' must be declared 'fn main() i32' or 'fn main(argv: Vector<str>) i32'",
    );
}

@test
fn interface_bounds() {
    h::expect_ok(
        "bound satisfied + method dispatch",
        "interface Writer { fn write(self: *mut Self, n: i32) i32; }\nstruct File { pub count: i32 }\nextend File as Writer { fn write(self: *mut Self, n: i32) i32 { return n; } }\nfn use_w<T: Writer>(w: &mut T, n: i32) i32 { return w.write(n); }\nfn main() i32 { let mut f = File { count: 0 }; return use_w(&mut f, 1); }\n",
    );
    h::expect_ok(
        "where clause + multi-bound satisfied",
        "interface A { fn a(self: *mut Self) i32; }\ninterface B { fn b(self: *mut Self) i32; }\nstruct S { pub v: i32 }\nextend S as A { fn a(self: *mut Self) i32 { return unsafe (*self).v; } }\nextend S as B { fn b(self: *mut Self) i32 { return unsafe (*self).v; } }\nfn both<T>(x: &mut T) i32 where T: A + B { return x.a() + x.b(); }\nfn main() i32 { let mut s = S { v: 1 }; return both(&mut s); }\n",
    );
    h::expect_ok(
        "conditional extension satisfied",
        "interface Free { fn free(self: *mut Self) i32; }\nstruct Res { pub id: i32 }\nextend Res as Free { fn free(self: *mut Self) i32 { return unsafe (*self).id; } }\nstruct Box<T> { pub inner: T }\nextend<T: Free> Box<T> as Free { fn free(self: &mut Box<T>) i32 { return self.inner.free(); } }\nfn dispose<U: Free>(x: &mut U) i32 { return x.free(); }\nfn main() i32 { let mut b = Box::<Res> { inner: Res { id: 1 } }; return dispose(&mut b); }\n",
    );
    h::expect_err_msg(
        "bound not satisfied (turbofish)",
        "interface Writer { fn write(self: *mut Self, n: i32) i32; }\nstruct Plain { pub x: i32 }\nfn use_w<T: Writer>(w: &mut T, n: i32) i32 { return w.write(n); }\nfn main() i32 { let mut p = Plain { x: 0 }; return use_w::<Plain>(&mut p, 1); }\n",
        "does not satisfy bound 'Writer'",
    );
    h::expect_err_msg(
        "extend missing a required method",
        "interface Writer { fn write(self: *mut Self) i32; fn flush(self: *mut Self) i32; }\nstruct File { pub count: i32 }\nextend File as Writer { fn write(self: *mut Self) i32 { return unsafe (*self).count; } }\nfn main() i32 { return 0; }\n",
        "missing method 'flush'",
    );
    // Selfhost worded: "does not satisfy a where-clause bound".
    h::expect_err_msg(
        "where clause not satisfied",
        "interface Writer { fn write(self: *mut Self, n: i32) i32; }\nstruct Plain { pub x: i32 }\nfn use_w<T>(w: &mut T, n: i32) i32 where T: Writer { return w.write(n); }\nfn main() i32 { let mut p = Plain { x: 0 }; return use_w::<Plain>(&mut p, 1); }\n",
        "does not satisfy",
    );
    h::expect_err_msg(
        "conditional extension: inner type lacks the bound",
        "interface Free { fn free(self: *mut Self) i32; }\nstruct Plain { pub n: i32 }\nstruct Box<T> { pub inner: T }\nextend<T: Free> Box<T> as Free { fn free(self: &mut Box<T>) i32 { return self.inner.free(); } }\nfn dispose<U: Free>(x: &mut U) i32 { return x.free(); }\nfn main() i32 { let mut b = Box::<Plain> { inner: Plain { n: 1 } }; return dispose(&mut b); }\n",
        "does not satisfy bound 'Free'",
    );
    h::expect_err_msg(
        "method not declared by any bound",
        "interface Writer { fn write(self: *mut Self) i32; }\nstruct File { pub count: i32 }\nextend File as Writer { fn write(self: *mut Self) i32 { return unsafe (*self).count; } }\nfn f<T: Writer>(w: &mut T) i32 { return w.nope(); }\nfn main() i32 { let mut x = File { count: 0 }; return f(&mut x); }\n",
        "no field or method 'nope'",
    );
    h::expect_err_msg(
        "conditional prelude associated default rejects an unsatisfied element",
        "struct B { pub x: i32 }\nfn main() i32 { let xxx: Box<B> = Box::<B>::default(); return 0; }\n",
        "unsatisfied interface bounds",
    );
    h::expect_err_msg(
        "conditional prelude interface associated default rejects expected type",
        "struct B { pub x: i32 }\nfn main() i32 { let xxx: Box<B> = Default::default(); return 0; }\n",
        "unsatisfied interface bounds",
    );
    h::expect_err_msg(
        "conditional inherent method rejects unsatisfied receiver",
        "interface Marker { fn mark(self: &Self) i32; }\nstruct Wrap<T> { pub v: T }\nextend<T: Marker> Wrap<T> { fn marked(self: &Self) i32 { return self.v.mark(); } }\nstruct Plain { pub n: i32 }\nfn main() i32 { let w = Wrap::<Plain> { v: Plain { n: 1 } }; return w.marked(); }\n",
        "unsatisfied interface bounds",
    );
    h::expect_err_msg(
        "conditional associated method rejects unsatisfied target",
        "interface Marker { fn mark(self: &Self) i32; }\nstruct Wrap<T> { pub v: T }\nextend<T: Marker> Wrap<T> { fn make(v: T) Wrap<T> { return Wrap::<T> { v: v }; } }\nstruct Plain { pub n: i32 }\nfn main() i32 { let w = Wrap::<Plain>::make(Plain { n: 1 }); return 0; }\n",
        "unsatisfied interface bounds",
    );
    h::expect_err_msg(
        "conditional operator method rejects unsatisfied operands",
        "interface Marker { fn mark(self: &Self) i32; }\nstruct Wrap<T> { pub v: T }\nextend<T: Marker> Wrap<T> { fn add(self: &Self, other: &Self) Wrap<T> { return Wrap::<T> { v: self.v }; } }\nstruct Plain { pub n: i32 }\nfn main() i32 { let w = Wrap::<Plain> { v: Plain { n: 1 } }; let z = w + w; return 0; }\n",
        "unsatisfied interface bounds",
    );
    h::expect_err_msg(
        "conditional index method rejects unsatisfied receiver",
        "interface Marker { fn mark(self: &Self) i32; }\nstruct Wrap<T> { pub v: T }\nextend<T: Marker> Wrap<T> { fn index(self: &Self, i: usize) i32 { return self.v.mark(); } }\nstruct Plain { pub n: i32 }\nfn main() i32 { let w = Wrap::<Plain> { v: Plain { n: 1 } }; return w[0]; }\n",
        "unsatisfied interface bounds",
    );
    h::expect_err_msg(
        "interface method return signature mismatch",
        "interface I { fn f(self: &Self) i32; }\nstruct S { pub x: i32 }\nextend S as I { fn f(self: &Self) bool { return true; } }\nfn main() i32 { return 0; }\n",
        "does not match interface signature",
    );
    h::expect_err_msg(
        "an override of a default method matches the interface signature",
        "interface I { fn f(self: &Self) i32 { return 1; } }\nstruct S { pub x: i32 }\nextend S as I { fn f(self: &Self) bool { return true; } }\nfn main() i32 { return 0; }\n",
        "does not match interface signature",
    );
    h::expect_err_msg(
        "interface method arity signature mismatch",
        "interface I { fn f(self: &Self, x: i32) i32; }\nstruct S { pub x: i32 }\nextend S as I { fn f(self: &Self) i32 { return 0; } }\nfn main() i32 { return 0; }\n",
        "does not match interface signature",
    );
    h::expect_err_msg(
        "subinterface extend requires explicit superinterface satisfaction",
        "interface EqLike { fn eq(self: &Self, other: &Self) bool; }\ninterface OrdLike: EqLike { fn cmp(self: &Self, other: &Self) i32; }\nstruct S { pub x: i32 }\nextend S as OrdLike {\n  fn cmp(self: &Self, other: &Self) i32 { return self.x - other.x; }\n}\nfn main() i32 { return 0; }\n",
        "required superinterface",
    );
    h::expect_ok(
        "superinterface method visible through subinterface bound",
        "interface EqLike { fn eq(self: &Self, other: &Self) bool; }\ninterface OrdLike: EqLike { fn cmp(self: &Self, other: &Self) i32; }\nfn same<T: OrdLike>(x: &T) bool { return x.eq(x); }\nstruct S { pub x: i32 }\nextend S as EqLike { fn eq(self: &Self, other: &Self) bool { return self.x == other.x; } }\nextend S as OrdLike { fn cmp(self: &Self, other: &Self) i32 { return self.x - other.x; } }\nfn main() i32 { let s = S { x: 1 }; if same(&s) { return 0; } return 1; }\n",
    );
    h::expect_ok(
        "generic interface argument substituted in bound method return",
        "interface Getter<U> { fn get(self: &Self) U; }\nstruct S { pub x: i32 }\nextend S as Getter<i32> { fn get(self: &Self) i32 { return self.x; } }\nfn need<T: Getter<i32>>(x: &T) i32 { return x.get(); }\nfn main() i32 { let s = S { x: 7 }; return need(&s); }\n",
    );
}

@test
fn slices() {
    h::expect_ok("slice len + index read", "fn f(s: []i32) i32 { let n: usize = s.len; return s[0]; }\n");
    h::expect_ok("slice method resolves", "fn f(s: []i32) usize { return s.len(); }\n");
    h::expect_ok(
        "array coerces to []T",
        "fn take(s: []i32) i32 { return s[0]; }\nfn main() i32 { let a: [i32; 2] = [1, 2]; return take(a); }\n",
    );
    h::expect_ok(
        "mutable array coerces to []mut T",
        "fn fill(s: []mut i32) { s[0] = 9; }\nfn main() i32 { let mut a: [i32; 2] = [0, 0]; fill(a); return a[0]; }\n",
    );
    h::expect_ok("[]mut element is assignable", "fn fill(s: []mut i32) { s[0] = 9; }\n");
    h::expect_err_msg("write to read-only slice", "fn f(s: []i32) { s[0] = 1; }\n", "cannot assign to this expression");
    h::expect_err_msg(
        "immutable array not []mut",
        "fn take(s: []mut i32) {}\nfn main() i32 { let a: [i32; 2] = [1, 2]; take(a); return 0; }\n",
        "mismatched types: expected 'SliceMut<i32>', found '[i32; 2]'",
    );
}

@test
fn ffi() {
    h::expect_ok(
        "variadic call with extra args",
        "extern \"C\" { fn printf(fmt: *const char, ...) i32; }\nfn main() i32 { let f: char = '%'; unsafe printf(&f, 1, 2, 3); return 0; }\n",
    );
    h::expect_ok(
        "variadic call with no extra args",
        "extern \"C\" { fn printf(fmt: *const char, ...) i32; }\nfn main() i32 { let f: char = '%'; unsafe printf(&f); return 0; }\n",
    );
    h::expect_err_msg(
        "variadic call below fixed arity",
        "extern \"C\" { fn printf(fmt: *const char, ...) i32; }\nfn main() i32 { unsafe printf(); return 0; }\n",
        "at least 1 argument",
    );
    h::expect_ok(
        "defined variadic ok",
        "fn s(n: i32, ...) i32 { let mut ap: va_list; va_start(ap, n); let v: i32 = unsafe va_arg(ap, i32); va_end(ap); return v; }\n",
    );
    h::expect_err_msg(
        "va_arg needs unsafe",
        "fn s(n: i32, ...) i32 { let mut ap: va_list; va_start(ap, n); let v: i32 = va_arg(ap, i32); va_end(ap); return v; }\n",
        "reading a variadic argument with 'va_arg' requires an 'unsafe' block",
    );
    h::expect_err_msg("variadic needs a fixed param", "fn f(...) i32 { return 0; }\n", "at least one fixed parameter");
    h::expect_err_msg("va_arg needs a va_list", "fn f(n: i32) i32 { return va_arg(n, i32); }\n", "expected a 'va_list'");
    h::expect_ok("real literal initializes complex", "fn main() i32 { let z: c64 = 3.0; let w: c32 = 1; return 0; }\n");
    h::expect_ok(
        "complex arithmetic + real cast in",
        "fn main() i32 { let a: c64 = 2.0; let b: c64 = a + 1.0; let c: c64 = (3.0 as c64) * b; return 0; }\n",
    );
    h::expect_ok(
        "c64 <-> c32 casts",
        "fn main() i32 { let a: c64 = 1.0; let b: c32 = a as c32; let c: c64 = b as c64; return 0; }\n",
    );
    h::expect_err_msg(
        "complex to int cast rejected",
        "fn main() i32 { let z: c64 = 1.0; return z as i32; }\n",
        "invalid cast",
    );
    h::expect_ok(
        "string literal -> *const char param",
        "extern \"C\" { fn puts(s: *const char) i32; }\nfn main() i32 { unsafe puts(\"hi\"); return 0; }\n",
    );
    h::expect_ok(
        "string literal -> *const u8 param",
        "extern \"C\" { fn f(s: *const u8) i32; }\nfn main() i32 { return unsafe f(\"hi\"); }\n",
    );
    h::expect_ok(
        "string literal as %s vararg",
        "extern \"C\" { fn printf(fmt: *const char, ...) i32; }\nfn main() i32 { unsafe printf(\"%s\", \"hi\"); return 0; }\n",
    );
    h::expect_ok(
        "string literal stays str by default",
        "fn main() i32 { let s: str = \"hi\"; return s.len() as i32; }\n",
    );
    h::expect_err_msg(
        "string literal not a mutable pointer",
        "extern \"C\" { fn f(s: *mut char) i32; }\nfn main() i32 { return unsafe f(\"hi\"); }\n",
        "mismatched types: expected '*mut char', found 'str'",
    );
}

@test
fn static_assert() {
    h::expect_ok("static_assert item", "static_assert(1 == 1, \"ok\");\nfn main() i32 { return 0; }\n");
    h::expect_ok("static_assert no message", "fn main() i32 { static_assert(2 > 1); return 0; }\n");
    h::expect_ok(
        "static_assert over sizeof",
        "struct S { a: i64, }\nstatic_assert(sizeof(S) == 8);\nfn main() i32 { return 0; }\n",
    );
    h::expect_err_msg(
        "static_assert needs bool",
        "static_assert(5, \"nope\");\nfn main() i32 { return 0; }\n",
        "must be 'bool'",
    );
    h::expect_err_msg(
        "static_assert message must be a literal",
        "fn main() i32 { let m: i32 = 0; static_assert(true, m); return 0; }\n",
        "string literal",
    );
}

@test
fn paired_binders() {
    h::expect_err_msg(
        "'.other' needs a second subject",
        "struct P { pub x: i32, }\nfn f<T>(a: &T) usize { inline for f in Reflect::fields(a) { let _ = &f.other; } return 0; }\nfn main() i32 { let p = P { x: 1 }; return f(&p) as i32; }\n",
        "requires a two-subject loop",
    );
    h::expect_err_msg(
        "the second subject must match the first",
        "struct P { pub x: i32, }\nstruct Q { pub y: i32, }\nfn main() i32 { let p = P { x: 1 }; let q = Q { y: 2 };\n  inline for f in Reflect::fields(&p, &q) { let _ = f.index; }\n  return 0; }\n",
        "second subject must be a reference to the same type",
    );
    h::expect_err_msg(
        "'.other' is a read-only place",
        "struct P { pub x: i32, }\nfn z<V>(d: &mut V) { let _ = d; }\nfn main() i32 { let mut a = P { x: 1 }; let b = P { x: 2 };\n  inline for f in Reflect::fields(&mut a, &b) { z(&mut f.other); }\n  return 0; }\n",
        "cannot take '&mut' of an immutable",
    );
    h::expect_err_msg(
        "zeroed demands an unsafe context",
        "fn main() i32 { let x = Reflect::zeroed::<i32>(); return x; }\n",
        "requires an unsafe context",
    );
    h::expect_err_msg(
        "zeroed takes a type, not values",
        "fn main() i32 { let x = unsafe Reflect::zeroed::<i32>(1); return x; }\n",
        "exactly one type argument",
    );
    h::expect_ok(
        "a paired loop reads both subjects",
        "struct P { pub x: i32, }\nfn same<T>(a: &T, b: &T) bool { inline for f in Reflect::fields(a, b) { let _ = &f.value; let _ = &f.other; } return true; }\nfn main() i32 { let p = P { x: 1 }; let q = P { x: 1 };\n  if same(&p, &q) { return 0; }\n  return 1; }\n",
    );
}

@test
fn duplicate_conformance() {
    h::expect_err_msg(
        "a repeated conformance is rejected",
        "struct P { pub x: i32, }\nextend P as Format {}\nextend P as Format {}\nfn main() i32 { return 0; }\n",
        "duplicate conformance",
    );
    h::expect_err_msg(
        "positionally identical generic conformances are the same conformance",
        "interface Conv<T> { fn conv(self: &Self) T; }\nstruct W<A> { pub v: A, }\nextend<A> W<A> as Conv<i32> { pub fn conv(self: &W<A>) i32 { return 1; } }\nextend<B> W<B> as Conv<i32> { pub fn conv(self: &W<B>) i32 { return 2; } }\nfn main() i32 { return 0; }\n",
        "duplicate conformance",
    );
    h::expect_ok(
        "the same interface at different arguments is a different conformance",
        "interface Conv<T> { fn conv(self: &Self) T; }\nstruct P { pub x: i32, }\nextend P as Conv<i32> { pub fn conv(self: &P) i32 { return self.x; } }\nextend P as Conv<bool> { pub fn conv(self: &P) bool { return self.x != 0; } }\nfn main() i32 { return 0; }\n",
    );
    h::expect_ok(
        "inherent extends may repeat",
        "struct P { pub x: i32, }\nextend P { pub fn a(self: &P) i32 { return 1; } }\nextend P { pub fn b(self: &P) i32 { return 2; } }\nfn main() i32 { let p = P { x: 0 }; return p.a() - p.b() + 1; }\n",
    );
}

// The prelude's Clone/Default defaults build a value field by field and Eq/Ord compare one field by
// field: an enum needs its active variant constructed and a union has no active field, so a
// conformance that inherits one of those defaults is rejected where it is declared.
@test
fn field_wise_defaults_refuse_enums_and_unions() {
    h::expect_err_msg(
        "a derived enum clone",
        "@derive(Clone)\nenum E { X, Y(i32), }\nfn main() i32 { return 0; }\n",
        "'E' is an enum, which the default 'clone' does not support",
    );
    h::expect_err_msg(
        "an inherited enum default",
        "enum E { X, Y(i32), }\nextend E as Default {}\nfn main() i32 { return 0; }\n",
        "'E' is an enum, which the default 'default' does not support",
    );
    h::expect_err_msg(
        "a derived union eq",
        "@derive(Eq)\nunion U { a: i32, b: f32, }\nfn main() i32 { return 0; }\n",
        "'U' is a union, which the default 'eq' does not support",
    );
    h::expect_err_msg(
        "a derived union cmp",
        "union U { a: i32, b: f32, }\nextend U as Eq { pub fn eq(self: &U, o: &U) bool { return unsafe self.a == o.a; } }\nextend U as Ord {}\nfn main() i32 { return 0; }\n",
        "'U' is a union, which the default 'cmp' does not support",
    );
    h::expect_ok(
        "enums keep the derived Eq and Ord",
        "@derive(Eq, Ord)\nenum E { X, Y(i32), }\nfn main() i32 { return 0; }\n",
    );
    h::expect_ok(
        "a hand-written clone serves an enum",
        "enum E { X, Y(i32), }\nextend E as Clone { pub fn clone(self: &E) E { return *self; } }\nfn main() i32 { return 0; }\n",
    );
}

@test
fn fields_projection() {
    h::expect_ok(
        "fields iterates a concrete struct",
        "struct P { pub x: i32, pub y: u8, }\nfn main() i32 { let p = P { x: 1, y: 2 }; let mut n: usize = 0; inline for f in Reflect::fields(&p) { n += f.index + 1; } return n as i32 - 3; }\n",
    );
    h::expect_ok(
        "f.value feeds a generic callee per field",
        "struct P { pub x: i32, pub y: u8, }\nfn w<V>(v: &V) usize { let _ = v; return sizeof(V); }\nfn total<T>(v: &T) usize { let mut s: usize = 0; inline for f in Reflect::fields(v) { s += w(&f.value); } return s; }\nfn main() i32 { let p = P { x: 1, y: 2 }; return total(&p) as i32 - 5; }\n",
    );
    h::expect_err_msg(
        "fields wants a reference",
        "struct P { pub x: i32, }\nfn main() i32 { let p = P { x: 1 }; inline for f in Reflect::fields(p) { let _ = f.index; } return 0; }\n",
        "borrows its subject",
    );
    h::expect_err_msg(
        "fields outside inline for",
        "struct P { pub x: i32, }\nfn main() i32 { let p = P { x: 1 }; let _ = Reflect::fields(&p); return 0; }\n",
        "only valid as the iterable",
    );
    h::expect_err_msg(
        "the binder has three members",
        "struct P { pub x: i32, }\nfn main() i32 { let p = P { x: 1 }; inline for f in Reflect::fields(&p) { let _ = f.bogus; } return 0; }\n",
        "nothing else",
    );
    h::expect_ok(
        "a closure that ignores the binder is allowed",
        "struct P { pub x: i32, }\nfn ap<F: fn() i32>(g: F) i32 { return g(); }\nfn main() i32 { let p = P { x: 1 }; let mut s = 0; inline for f in Reflect::fields(&p) { s += ap(fn() i32 { return 2; }) + f.index as i32; } return s - 2; }\n",
    );
    h::expect_err_msg(
        "a closure cannot capture the binder",
        "struct P { pub x: i32, }\nfn main() i32 { let p = P { x: 1 }; inline for f in Reflect::fields(&p) { let c = fn() usize { return f.index; }; let _ = c; } return 0; }\n",
        "cannot capture the field binder",
    );
    h::expect_err_msg(
        "the binder cannot escape bare",
        "struct P { pub x: i32, }\nfn main() i32 { let p = P { x: 1 }; inline for f in Reflect::fields(&p) { let g = f; let _ = g; } return 0; }\n",
        "only used through",
    );
    h::expect_err_msg(
        "a concrete owner proves bounds per field",
        "interface I { fn m(self: &Self) i32; }\nextend i32 as I { pub fn m(self: &i32) i32 { return *self; } }\nstruct B { pub a: i32, pub b: bool, }\nfn r<V: I>(v: &V) i32 { return v.m(); }\nfn main() i32 { let b = B { a: 1, b: true }; let mut s = 0; inline for f in Reflect::fields(&b) { s += r(&f.value); } return s; }\n",
        "does not satisfy bound 'I'",
    );
    h::expect_err_msg(
        "a deferred owner is proven at the binding call site",
        "interface I { fn m(self: &Self) i32; }\nextend i32 as I { pub fn m(self: &i32) i32 { return *self; } }\nstruct B { pub a: i32, pub b: bool, }\nfn r<V: I>(v: &V) i32 { return v.m(); }\nfn d<T>(v: &T) i32 { let mut s = 0; inline for f in Reflect::fields(v) { s += r(&f.value); } return s; }\nfn main() i32 { let b = B { a: 1, b: true }; return d(&b); }\n",
        "reflection loop requires",
    );
}

@test
fn inline_and_parallel_for() {
    h::expect_ok(
        "inline for unrolls a const range",
        "fn main() i32 { let mut s = 0; inline for i in 0..4 { s += i; } return s - 6; }\n",
    );
    h::expect_err_msg(
        "inline for needs a closed range",
        "fn main() i32 { let v = [1, 2, 3]; inline for x in v { let _ = x; } return 0; }\n",
        "closed constant range",
    );
    h::expect_err_msg(
        "no break inside inline for",
        "fn main() i32 { inline for i in 0..3 { break; } return 0; }\n",
        "cannot target an 'inline for'",
    );
    h::expect_ok(
        "range literals adopt the parameter element type",
        "fn take(r: Range<usize>) usize { return r.end; }\nfn main() i32 { return take(0..10) as i32 - 10; }\n",
    );
    h::expect_ok(
        "inline and parallel stay ordinary identifiers",
        "fn main() i32 { let inline = 1; let parallel = 2; return inline + parallel - 3; }\n",
    );
}

@test
fn type_info_intrinsic() {
    h::expect_ok(
        "type_info folds in const context",
        "struct P { x: i32, y: u8, }\nstatic_assert(Reflect::type_info::<P>().size == 8);\nstatic_assert(Reflect::type_info::<P>().fields.len == 2, \"fields\");\nstatic_assert(Reflect::type_info::<i32>().align == 4);\nstatic_assert(Reflect::type_info::<[u8; 3]>().len == 3, \"array len\");\nstatic_assert(Reflect::type_info::<[u8; 3]>().elem == TypeTag::Uint, \"array elem\");\nstatic_assert(Reflect::type_info::<*const P>().elem == TypeTag::Struct, \"pointee\");\nconst TI: TypeInfo = Reflect::type_info::<P>();\nstatic_assert(TI.field(\"y\").is_some(), \"field lookup folds\");\nfn main() i32 { return TI.fields.len as i32 - 2; }\n",
    );
    h::expect_ok(
        "type_info in a generic body",
        "fn nm<T>() str<'static> { return Reflect::type_info::<T>().name; }\nfn main() i32 { return nm::<u8>().len() as i32 - 2; }\n",
    );
    h::expect_err_msg(
        "type_info takes exactly one type argument",
        "fn main() i32 { let _ = Reflect::type_info::<i32, u8>(); return 0; }\n",
        "exactly one type argument",
    );
    h::expect_err_msg(
        "type_info takes no value arguments",
        "fn main() i32 { let _ = Reflect::type_info::<i32>(5); return 0; }\n",
        "exactly one type argument",
    );
    h::expect_err_msg(
        "bare type_info rejected in user code",
        "fn main() i32 { let _ = type_info::<i32>(); return 0; }\n",
        "use 'Reflect::type_info' instead of bare 'type_info'",
    );
    h::expect_err_msg(
        "bare zeroed rejected in user code",
        "fn main() i32 { let _ = unsafe zeroed::<i32>(); return 0; }\n",
        "use 'Reflect::zeroed' instead of bare 'zeroed'",
    );
    h::expect_err_msg(
        "bare fields rejected in user code",
        "struct P { pub x: i32, }\nfn main() i32 { let p = P { x: 1 }; inline for f in fields(&p) { let _ = f.index; } return 0; }\n",
        "use 'Reflect::fields' instead of bare 'fields'",
    );
    h::expect_err_msg(
        "bare variants rejected in user code",
        "enum E { A, B(i32), }\nfn main() i32 { let e = E::A; inline for v in variants(&e) { let _ = v.tag; } return 0; }\n",
        "use 'Reflect::variants' instead of bare 'variants'",
    );
}

const BRACED_ENUM_CONST_ARGUMENTS_ENUMS: str = "enum E { A, B }\nenum D { X = 3, Y = 7, Z }\nconst KE: E = E::B;\nfn g<const N: D>() i32 { return N as i32; }\nfn u<const N: u64>() u64 { return N; }\nfn main() i32 {\n";

// A braced enum variant or named constant is the same argument in a type and in an expression
// turbofish: the variant's discriminant (an explicit one included), for a parameter of that enum.
@test
fn braced_enum_const_arguments() {
    h::expect_err_msg(
        "a variant of another enum",
        format("{}    return g::<{{E::A}}>();\n}}\n", BRACED_ENUM_CONST_ARGUMENTS_ENUMS).as_str(),
        "error: mismatched types: expected 'D', found 'E'\n--> <harness>:7:17",
    );
    h::expect_err_msg(
        "a constant of another enum",
        format("{}    return g::<KE>();\n}}\n", BRACED_ENUM_CONST_ARGUMENTS_ENUMS).as_str(),
        "error: mismatched types: expected 'D', found 'E'\n--> <harness>:7:16",
    );
    h::expect_err_msg(
        "an integer for an enum parameter",
        format("{}    return g::<5>();\n}}\n", BRACED_ENUM_CONST_ARGUMENTS_ENUMS).as_str(),
        "error: mismatched types: expected 'D', found 'i32'\n--> <harness>:7:16",
    );
    h::expect_err_msg(
        "a variant for an integer parameter",
        format("{}    return u::<{{E::B}}>() as i32;\n}}\n", BRACED_ENUM_CONST_ARGUMENTS_ENUMS).as_str(),
        "error: mismatched types: expected 'u64', found 'E'\n--> <harness>:7:17",
    );
    h::expect_err_msg(
        "a variant the enum does not have",
        format("{}    return g::<{{D::W}}>();\n}}\n", BRACED_ENUM_CONST_ARGUMENTS_ENUMS).as_str(),
        "error: no variant 'W' on 'D'\n--> <harness>:7:20",
    );
}

fn braced_enum_const_arguments_cases(b: &mut h::ExitBatch) {
    b.add(
        "braced enum arguments in both positions",
        M"(enum E { A, B }
enum D { X = 3, Y = 7, Z }
const KZ: D = D::Z;
struct F<const N: D> { pub v: i32 }
extend<const N: D> F<N> { fn n(self: &Self) i32 { return N as i32; } }
fn g<const N: D>() i32 { return N as i32; }
fn h<const N: E>() i32 { return N as i32; }
fn main() i32 {
    let a: F<{D::Y}> = F::<{D::Y}> { v: 1 };
    let b: F<{KZ}> = F::<KZ> { v: 2 };
    let c: F<KZ> = F::<{KZ}> { v: 3 };
    if a.n() != 7 || b.n() != 8 || c.n() != 8 { return 1; }
    if g::<{D::X}>() != 3 || g::<{KZ}>() != 8 || g::<KZ>() != 8 || h::<{E::B}>() != 1 { return 2; }
    return a.v + b.v + c.v - 6;
}
)",
        0,
    );
    b.add(
        "literal and braced const parameter defaults",
        M"(struct S<const N: usize = 3> { pub x: [u8; N] }
struct T<const N: usize = {2 + 5}> { pub x: [u8; N] }
extend<const N: usize> S<N> { fn n(self: &Self) usize { return N; } }
extend<const N: usize> T<N> { fn n(self: &Self) usize { return N; } }
fn main() i32 {
    let s: S = S { x: [1, 2, 3] };
    let t: T = T { x: [0; 7] };
    let u = S::<2> { x: [1, 2] };
    return (s.n() + t.n() + u.n()) as i32 - 12;
}
)",
        0,
    );
}

// A diagnostic names an enum-typed const argument by its variant, the written discriminants counted.
@test
fn enum_const_arguments_print_as_variants() {
    h::expect_build_err(
        "an enum argument in a type name",
        "enum Fam { A, B = 5, C }\nstruct S<const E: usize, const K: Fam> { x: [u8; E] }\nextend<const E: usize, const K: Fam> S<E, K> as Eq {}\nfn main() i32 {\n    let s = S::<8, Fam::C> { x: [0; 8] };\n    return (s == s) as i32;\n}\n",
        "a field of 'S<8, Fam::C>' does not satisfy a bound required by the interface's default method 'eq'",
    );
}

// A two-segment path names a constant argument where a named constant does: a builtin limit reads as
// the literal of its value, so it must fit the parameter's type; an associated constant keeps its own
// type. A path the type's name qualifies that names no constant, a type for a const parameter and a
// value for a type parameter are errors.
@test
fn qualified_const_arguments() {
    const PRE: str = "struct Foo { pub a: i32 }\nextend Foo { pub const K: i64 = 7; }\nenum D { X, Y }\nstruct F<const E: D> { pub x: i32 }\nstruct W<const N: u64> { pub x: i32 }\nstruct P<T> { pub x: i32 }\nfn h<const N: i32>() i32 { return N; }\nfn g8<const N: u8>() u8 { return N; }\nfn main() i32 {\n";
    h::expect_err_msg(
        "a limit outside the parameter's type",
        format("{}    return h::<i64::MAX>();\n}}\n", PRE).as_str(),
        "error: const generic argument 9223372036854775807 is out of range for 'i32'\n--> <harness>:10:16",
    );
    h::expect_err_msg(
        "an associated constant of a wider type",
        format("{}    return g8::<Foo::K>() as i32;\n}}\n", PRE).as_str(),
        "error: mismatched types: expected 'u8', found 'i64'\n--> <harness>:10:17",
    );
    h::expect_err_msg(
        "an integer constant for an enum parameter",
        format("{}    let f = F::<Foo::K> {{ x: 1 }};\n    return f.x;\n}}\n", PRE).as_str(),
        "error: mismatched types: expected 'D', found 'i64'\n--> <harness>:10:17",
    );
    h::expect_err_msg(
        "a missing associated constant",
        format("{}    return h::<Foo::Q>();\n}}\n", PRE).as_str(),
        "error: no associated constant 'Q' on 'Foo'\n--> <harness>:10:21",
    );
    h::expect_err_msg(
        "a missing variant",
        format("{}    let f = F::<D::Q> {{ x: 1 }};\n    return f.x;\n}}\n", PRE).as_str(),
        "error: no variant or associated constant 'Q' on 'D'\n--> <harness>:10:20",
    );
    h::expect_err_msg(
        "a missing builtin constant",
        format("{}    return h::<u64::FOO>();\n}}\n", PRE).as_str(),
        "error: no associated constant 'FOO' on 'u64'\n--> <harness>:10:21",
    );
    h::expect_err_msg(
        "a type for a const parameter",
        format("{}    let w: W<u64> = W {{ x: 1 }};\n    return w.x;\n}}\n", PRE).as_str(),
        "error: expected a constant for const parameter 'N', found type 'u64'\n--> <harness>:10:14",
    );
    h::expect_err_msg(
        "a value for a type parameter",
        format("{}    let p: P<5> = P {{ x: 1 }};\n    return p.x;\n}}\n", PRE).as_str(),
        "error: expected a type for generic parameter 'T', found a constant\n--> <harness>:10:14",
    );
}

// Every segment of a type path in a type position names a type: a path whose segments go past its
// type (a builtin, a struct, an enum, a generic parameter) is an error in a let, a parameter, a
// return, a field, a cast, a sizeof and a type argument, and no reading of it as its leading segments
// remains. A struct literal's target may name an enum's variant after the enum, and nothing else.
fn expect_one_err(label: str, src: str, needle: str) {
    let c = h::compile(src, h::STAGE_TYPECHECK);
    if c.errors != 1 || !c.msg_has(needle) {
        eprintln("{}: {} error(s), first: {}", label, c.errors, str::from_cbuf(c.first));
    }
    assert(c.errors == 1 && c.msg_has(needle), label);
}

@test
fn type_paths_past_their_type() {
    const PRE: str = "struct S { pub a: i32 }\nextend S { pub const K: i32 = 1; }\nenum E { A { x: i32 }, B }\nstruct W<const N: u64> { pub x: i32 }\n";
    expect_one_err(
        "a missing member of a builtin",
        format("{}fn main() i32 {{ let x: u64::FOO = 1; return 0; }}\n", PRE).as_str(),
        "error: no type 'FOO' in 'u64'\n--> <harness>:5:29",
    );
    expect_one_err(
        "a builtin limit in a let",
        format("{}fn main() i32 {{ let x: u64::MAX = 1; return 0; }}\n", PRE).as_str(),
        "error: expected a type, found constant 'u64::MAX'\n--> <harness>:5:24",
    );
    expect_one_err(
        "a builtin limit as a parameter",
        format("{}fn p(x: u64::MAX) u64 {{ return x; }}\n", PRE).as_str(),
        "error: expected a type, found constant 'u64::MAX'\n--> <harness>:5:9",
    );
    expect_one_err(
        "an associated constant as a return type",
        format("{}fn r() S::K {{ return S {{ a: 1 }}; }}\n", PRE).as_str(),
        "error: expected a type, found constant 'S::K'\n--> <harness>:5:8",
    );
    expect_one_err(
        "an associated constant as a field",
        format("{}struct F {{ pub v: S::K }}\n", PRE).as_str(),
        "error: expected a type, found constant 'S::K'\n--> <harness>:5:19",
    );
    expect_one_err(
        "a builtin limit as a cast target",
        format("{}fn main() i32 {{ let w = 3 as u8::MAX; return w as i32; }}\n", PRE).as_str(),
        "error: expected a type, found constant 'u8::MAX'\n--> <harness>:5:30",
    );
    expect_one_err(
        "a missing member in sizeof",
        format("{}fn main() i32 {{ return sizeof(S::Q) as i32; }}\n", PRE).as_str(),
        "error: no type 'Q' in 'S'\n--> <harness>:5:34",
    );
    expect_one_err(
        "a variant as a type",
        format("{}fn main() i32 {{ let e: E::B = E::B; return 0; }}\n", PRE).as_str(),
        "error: expected a type, found variant 'E::B'\n--> <harness>:5:24",
    );
    expect_one_err(
        "a member of a generic parameter",
        format("{}fn f<T>(x: T::Item) i32 {{ return 0; }}\n", PRE).as_str(),
        "error: no type 'Item' in 'T'\n--> <harness>:5:15",
    );
    expect_one_err(
        "a missing member as a type argument",
        format("{}fn f(v: Vector<S::Q>) usize {{ return v.len(); }}\n", PRE).as_str(),
        "error: no type 'Q' in 'S'\n--> <harness>:5:19",
    );
    expect_one_err(
        "a constant as a type argument",
        format("{}fn main() i32 {{ let v = Vector::<S::K>::new(); return 0; }}\n", PRE).as_str(),
        "error: expected a type for generic parameter 'T', found a constant\n--> <harness>:5:34",
    );
    expect_one_err(
        "a member past a constant for a const parameter",
        format("{}fn main() i32 {{ let w: W<S::K::X> = W {{ x: 1 }}; return w.x; }}\n", PRE).as_str(),
        "error: no associated constant 'X' on 'S::K'\n--> <harness>:5:32",
    );
    expect_one_err(
        "a limit out of range in a turbofish is one error",
        format("{}fn g8<const N: u8>() u8 {{ return N; }}\nfn main() i32 {{ return g8::<u64::MAX>() as i32; }}\n", PRE).as_str(),
        "error: const generic argument 18446744073709551615 is out of range for 'u8'\n--> <harness>:6:29",
    );
    expect_one_err(
        "a struct literal names a member of a struct",
        format("{}fn main() i32 {{ let s = S::Q {{ a: 1 }}; return s.a; }}\n", PRE).as_str(),
        "error: no type 'Q' in 'S'\n--> <harness>:5:28",
    );
    expect_one_err(
        "a struct literal names a missing variant",
        format("{}fn main() i32 {{ let e = E::Z {{ x: 1 }}; return 0; }}\n", PRE).as_str(),
        "error: no variant 'Z' on 'E'\n--> <harness>:5:28",
    );
    expect_one_err(
        "a struct literal names a member of a variant",
        format("{}fn main() i32 {{ let e = E::A::Q {{ x: 1 }}; return 0; }}\n", PRE).as_str(),
        "error: no type 'Q' in 'E::A'\n--> <harness>:5:31",
    );
    h::expect_ok(
        "a struct literal names a variant",
        format("{}fn main() i32 {{ let e = E::A {{ x: 1 }}; return switch e {{ A {{ x }} => x, B => 0, }}; }}\n", PRE).as_str(),
    );
    // A parse error renders without a file name.
    h::expect_err_msg(
        "arguments then a segment do not parse as a type",
        "fn main() i32 { let y: Vector<i32>::Bar = Vector::<i32>::new(); return 0; }\n",
        "error: expected ';'\n--> 1:35",
    );
}

// A type the checker rejects is TYPE_ERROR wherever it is used: in an annotation, a signature, a field,
// a turbofish or the context of a literal. Compatibility and inference accept it without a diagnostic,
// so each program reports its one root error and nothing that follows from it.
@test
fn rejected_types_report_once() {
    const PRE: str = "struct P { pub a: i32 }\nenum E { A(i32), B }\nstruct W<const N: u64> { pub x: i32 }\nfn id<T>(x: T) T { return x; }\nfn mk<const N: u64>() W<N> { return W::<N> { x: 1 }; }\n";
    expect_one_err(
        "a constant type argument in an annotation",
        format("{}fn main() i32 {{ let v: Vector<u64::MAX> = Vector::<u8>::new(); return v.len() as i32; }}\n", PRE).as_str(),
        "error: expected a type for generic parameter 'T', found a constant\n--> <harness>:6:31",
    );
    expect_one_err(
        "an out-of-range const argument in an annotation",
        format("{}fn main() i32 {{ let w: W<{{1 - 2}}> = mk(); return w.x; }}\n", PRE).as_str(),
        "error: const generic argument -1 is out of range for 'u64'\n--> <harness>:6:27",
    );
    expect_one_err(
        "a rejected parameter type",
        format(
            "{}fn bp(x: Vector<u64::MAX>) i32 {{ let y: i32 = x; return x.len() as i32 + y; }}\nfn main() i32 {{ return bp(1); }}\n",
            PRE,
        ).as_str(),
        "error: expected a type for generic parameter 'T', found a constant\n--> <harness>:6:17",
    );
    expect_one_err(
        "a rejected return type",
        format(
            "{}fn br() Vector<u64::MAX> {{ return Vector::<u8>::new(); }}\nfn main() i32 {{ let x: bool = br(); return br().len() as i32; }}\n",
            PRE,
        ).as_str(),
        "error: expected a type for generic parameter 'T', found a constant\n--> <harness>:6:16",
    );
    expect_one_err(
        "a rejected field type",
        format(
            "{}struct F {{ pub f: Vector<u64::MAX> }}\nfn main() i32 {{ let s = F {{ f: 3 }}; let b: bool = s.f; return s.f.len() as i32; }}\n",
            PRE,
        ).as_str(),
        "error: expected a type for generic parameter 'T', found a constant\n--> <harness>:6:26",
    );
    expect_one_err(
        "a rejected turbofish argument",
        format("{}fn main() i32 {{ let a = [1, 2, 3]; let v = id::<u64::MAX>(3); return unsafe a[v]; }}\n", PRE).as_str(),
        "error: expected a type for generic parameter 'T', found a constant\n--> <harness>:6:49",
    );
    expect_one_err(
        "a rejected type in a unit variant's context",
        format("{}fn main() i32 {{ let o: Option<Vector<u64::MAX>> = Option::None; return 0; }}\n", PRE).as_str(),
        "error: expected a type for generic parameter 'T', found a constant\n--> <harness>:6:38",
    );
    expect_one_err(
        "a rejected type in a struct literal's context",
        format("{}fn main() i32 {{ let w: W<{{0 - 1}}> = W {{ x: 1 }}; return w.x; }}\n", PRE).as_str(),
        "error: const generic argument -1 is out of range for 'u64'\n--> <harness>:6:27",
    );
}

// An expression whose check reports an error has TYPE_ERROR: a generic call it flows into infers
// silently, and an operator, a condition, a pattern, a loop or a format argument over it reports
// nothing more.
@test
fn rejected_expressions_report_once() {
    const PRE: str = "struct P { pub a: i32 }\nenum E { A(i32), B }\nstruct W<const N: u64> { pub x: i32 }\nfn id<T>(x: T) T { return x; }\nfn mk<const N: u64>() W<N> { return W::<N> { x: 1 }; }\n";
    expect_one_err(
        "an unknown field into a generic call",
        format("{}fn main() i32 {{ let p = P {{ a: 1 }}; let q = id(p.zz); let r: bool = q; return q.a; }}\n", PRE).as_str(),
        "error: no field or method 'zz' on 'P'\n--> <harness>:6:50",
    );
    expect_one_err(
        "an unknown method's result",
        format("{}fn main() i32 {{ let p = P {{ a: 1 }}; let z = p.nm(); let q: bool = z; return z + 1; }}\n", PRE).as_str(),
        "error: no field or method 'nm' on 'P'\n--> <harness>:6:47",
    );
    expect_one_err(
        "an unknown associated function's result",
        format("{}fn main() i32 {{ let z = P::nope(); let q: bool = z; return -z; }}\n", PRE).as_str(),
        "error: no associated method or constant 'nope' on this type\n--> <harness>:6:28",
    );
    expect_one_err(
        "a rejected operand",
        format("{}fn main() i32 {{ let p = P {{ a: 1 }}; if !p.zz && true {{ return 1; }} return 0; }}\n", PRE).as_str(),
        "error: no field or method 'zz' on 'P'\n--> <harness>:6:43",
    );
    expect_one_err(
        "a rejected negation",
        format("{}fn main() i32 {{ let y = -true; let z: i32 = y; return z; }}\n", PRE).as_str(),
        "error: unary '-' requires a numeric operand\n--> <harness>:6:25",
    );
    expect_one_err(
        "a rejected scrutinee",
        format("{}fn main() i32 {{ let p = P {{ a: 1 }}; return switch p.zz {{ A(n) => n, B => 0, }}; }}\n", PRE).as_str(),
        "error: no field or method 'zz' on 'P'\n--> <harness>:6:53",
    );
    expect_one_err(
        "a rejected iterable",
        format("{}fn main() i32 {{ let p = P {{ a: 1 }}; for i in p.zz {{ let b: bool = i; }} return 0; }}\n", PRE).as_str(),
        "error: no field or method 'zz' on 'P'\n--> <harness>:6:48",
    );
    expect_one_err(
        "a rejected tuple binding",
        format("{}fn main() i32 {{ let p = P {{ a: 1 }}; let (m, n) = p.zz; return m + n; }}\n", PRE).as_str(),
        "error: no field or method 'zz' on 'P'\n--> <harness>:6:52",
    );
    expect_one_err(
        "a rejected format argument",
        format("{}fn main() i32 {{ let v: Vector<u64::MAX> = 3; println(\"{{}}\", v); assert(v); return 0; }}\n", PRE).as_str(),
        "error: expected a type for generic parameter 'T', found a constant\n--> <harness>:6:31",
    );
}

// A constant or `const fn` whose body was rejected cannot be evaluated: the evaluation refuses without
// a diagnostic of its own, so a length, an assertion or a const argument over it reports nothing more.
@test
fn rejected_constants_report_once() {
    const PRE: str = "struct P { pub a: i32 }\nenum E { A(i32), B }\nstruct W<const N: u64> { pub x: i32 }\nfn id<T>(x: T) T { return x; }\nfn mk<const N: u64>() W<N> { return W::<N> { x: 1 }; }\n";
    expect_one_err(
        "a rejected constant as an array length",
        format(
            "{}const K: usize = P {{ a: 1 }}.zz;\nfn main() i32 {{ let x: [i32; K] = [1]; let y = [0; K]; return 0; }}\n",
            PRE,
        ).as_str(),
        "error: no field or method 'zz' on 'P'\n--> <harness>:6:29",
    );
    expect_one_err(
        "a rejected constant in a static assertion",
        format("{}const K: i32 = P {{ a: 1 }}.zz;\nstatic_assert(K == 1);\nfn main() i32 {{ return 0; }}\n", PRE).as_str(),
        "error: no field or method 'zz' on 'P'\n--> <harness>:6:27",
    );
    expect_one_err(
        "a rejected constant as a const argument",
        format("{}const K: u64 = P {{ a: 1 }}.zz;\nfn main() i32 {{ let w: W<K> = W {{ x: 1 }}; return w.x; }}\n", PRE).as_str(),
        "error: no field or method 'zz' on 'P'\n--> <harness>:6:27",
    );
    expect_one_err(
        "a rejected const fn body",
        format(
            "{}const fn cf() usize {{ return P {{ a: 1 }}.zz; }}\nfn main() i32 {{ let x: [i32; cf()] = [1]; return 0; }}\n",
            PRE,
        ).as_str(),
        "error: no field or method 'zz' on 'P'\n--> <harness>:6:41",
    );
}
@test
fn bug_regressions() {
    h::expect_err_msg(
        "op rhs type-checked",
        "struct A { pub x: i32 }\nextend A { fn add(self: &A, o: &A) A { return A { x: self.x + o.x }; } }\nfn main() i32 { let a = A { x: 1 }; let p = a + 5; return p.x; }\n",
        "mismatched types",
    );
    h::expect_err_msg(
        "unbounded generic operator",
        "fn add2<T>(a: T, b: T) T { return a + b; }\nfn main() i32 { let n: i32 = add2::<i32>(1, 2); return n; }\n",
        "no 'add' method for this operator",
    );
    // The bitwise operators report the same way, unary `~` included: "requires an integer operand"
    // would name the wrong problem for a type that has no such method.
    h::expect_err_msg(
        "bitwise operator without method",
        "struct P { pub x: i32 }\nfn main() i32 { let a = P { x: 1 }; let b = P { x: 2 }; let c = a & b; return 0; }\n",
        "has no 'bit_and' method",
    );
    h::expect_err_msg(
        "unary '~' without method",
        "struct P { pub x: i32 }\nfn main() i32 { let a = P { x: 1 }; let c = ~a; return 0; }\n",
        "has no 'bit_not' method",
    );
    h::expect_err_msg(
        "unbounded generic bitwise operator",
        "fn m<T>(a: T, b: T) T { return a ^ b; }\nfn main() i32 { let n: i32 = m::<i32>(1, 2); return n; }\n",
        "no 'bit_xor' method for this operator",
    );
    // Unary `-` dispatches to `neg` the same way, on an aggregate and through a bound.
    h::expect_err_msg(
        "unary '-' without method",
        "struct P { pub x: i32 }\nfn main() i32 { let a = P { x: 1 }; let c = -a; return 0; }\n",
        "type 'P' has no 'neg' method for this operator",
    );
    h::expect_err_msg(
        "unbounded generic unary '-'",
        "fn m<T>(a: T) T { return -a; }\nfn main() i32 { return 0; }\n",
        "type parameter 'T' has no 'neg' method for this operator (add a bound that provides it)",
    );
    h::expect_err_msg(
        "a literal left operand two types accept is ambiguous",
        "struct V { pub x: f32 }\nextend f32 as Mul<V> {\n    type Output = V;\n    pub fn mul(self: &f32, o: &V) V { return V { x: *self * o.x }; }\n}\nextend f64 as Mul<V> {\n    type Output = V;\n    pub fn mul(self: &f64, o: &V) V { return V { x: o.x }; }\n}\nfn main() i32 { let d = 2.0 * V { x: 1.0 }; return d.x as i32 - 2; }\n",
        "the literal's type is ambiguous",
    );
    // Two conformances that fit the right operand equally: the ambiguity reports at the operator.
    expect_one_err(
        "an operator two conformances fit equally is ambiguous",
        "struct P<A, B> { pub a: A, pub b: B }\nstruct S { pub x: i32 }\nextend<T> S as Mul<P<T, i32>> {\n    type Output = i32;\n    pub fn mul(self: &S, o: &P<T, i32>) i32 { return o.b; }\n}\nextend<T> S as Mul<P<i32, T>> {\n    type Output = i32;\n    pub fn mul(self: &S, o: &P<i32, T>) i32 { return o.a; }\n}\nfn main() i32 { let s = S { x: 1 }; return s * P::<i32, i32> { a: 1, b: 2 }; }\n",
        "error: ambiguous call: two candidates for 'mul' fit equally well\n--> <harness>:11:44",
    );
    // Implicit conversion is LOSSLESS only: a narrowing width is refused, and a cast with no
    // conversion path is invalid rather than broken C.
    h::expect_err_msg(
        "implicit narrowing between widths is rejected",
        "fn main() i32 { let c: u256 = u256::one(); let d: u128 = c; return 0; }\n",
        "mismatched types: expected 'u128', found 'u256'",
    );
    h::expect_err_msg(
        "a cast with no conversion path is invalid",
        "fn main() i32 { let a: u128 = 1; let b = a as bool; return 0; }\n",
        "invalid cast",
    );
    // An implicit widening after an explicit `widen` call: the call's session still maps `M`, and the
    // conversion's probe maps it again; the probe's mapping must take the evidence.
    h::expect_ok(
        "implicit widening after an explicit widen call",
        "fn f() u64 { let m = UInt::<20>::from_u64(3); return UInt::<100>::widen(&m).to_u64(); }\nfn g() u64 { let a: u128 = 7; let b: u256 = a; return b.to_u64(); }\n",
    );
    // A shift takes a count: the right operand answers to the METHOD's parameter, not to Self.
    h::expect_err_msg(
        "shift count type-checked against the parameter",
        "struct A { pub x: i32 }\nextend A { fn shl(self: &A, n: usize) A { return A { x: self.x }; } }\nfn main() i32 { let a = A { x: 1 }; let p = a << a; return p.x; }\n",
        "mismatched types: expected 'usize', found 'A'",
    );
    h::expect_err_msg(
        "write through shared ref",
        "struct S { pub x: i32 }\nfn main() i32 { let s = S { x: 1 }; let mut r: &S = &s; r.x = 99; return s.x; }\n",
        "cannot assign to this expression",
    );
    h::expect_err_msg(
        "escape of &local index",
        "fn dangle<'a>() &'a i32 { let a: [i32; 3] = [1, 2, 3]; return &a[1]; }\nfn main() i32 { return *dangle(); }\n",
        "does not outlive",
    );
    h::expect_ok(
        "mut ref coerces to shared ref",
        "fn read(r: &i32) i32 { return *r; }\nfn main() i32 { let mut x = 5; return read(&mut x); }\n",
    );
    h::expect_err_msg(
        "char over one byte",
        "fn main() i32 { let c = '\\u{1F600}'; return c as i32; }\n",
        "does not fit in 'char'",
    );
    h::expect_err_msg(
        "oversized integer literal",
        "fn main() i32 { let x = 0x1FFFFFFFFFFFFFFFF; return 0; }\n",
        "too large to fit in a 64-bit integer",
    );
    // NOTE(divergence): tests/typechecker_test.c expects this REJECTED, but that verdict is specific to the
    // C sc_compile package layout: the standalone compiler (C and self-hosted) accepts `Wrap::<[i32;3]>`,
    // so the in-process harness cannot reproduce the interning-order rejection. Case omitted.
}

fn bug_regressions_cases(b: &mut h::ExitBatch) {
    b.add(
        "unary '-' through a method, a conformance and a bound",
        "struct P { pub x: i32 }\nextend P as Neg {\n    type Output = P;\n    pub fn neg(self: &P) P { return P { x: -self.x }; }\n}\ninterface Signed: Copy { fn neg(self: &Self) Self; }\nextend i32 as Signed { pub fn neg(self: &i32) i32 { return 0 - *self; } }\nfn flip<T: Signed>(t: T) T { return -t; }\nfn flip_all<T: Neg<Output = T>>(t: T) T { return -t; }\nfn main() i32 {\n    let a = P { x: 3 };\n    return (-a).x + flip(5) + flip_all(P { x: 4 }).x + 12;\n}\n",
        0,
    );
    // Neither side of an operator is pinned to Self: `Output` is associated and `Rhs` defaults to Self,
    // so one type may multiply another into a third and still declare the conformance.
    b.add(
        "heterogeneous operator conformance",
        "struct Mat { pub s: i32 }\nstruct Vec3 { pub x: i32 }\nextend Mat as Mul<Vec3> {\n    type Output = Vec3;\n    pub fn mul(self: &Mat, o: &Vec3) Vec3 { return Vec3 { x: self.s * o.x }; }\n}\nfn main() i32 { let m = Mat { s: 6 }; let v: Vec3 = m * Vec3 { x: 7 }; return v.x - 42; }\n",
        0,
    );
    // An interface parameter may DEFAULT to Self, so a bare `as Combine` means `as Combine<Self>` while a
    // spelled-out argument gives a heterogeneous right operand. Both may sit on ONE type: what the call
    // passes chooses between them, and the two mangle apart.
    b.add(
        "interface parameter defaulting to Self",
        "pub interface Combine<Rhs = Self> {\n    type Output;\n    fn combine(self: &Self, o: &Rhs) Self::Output;\n}\nstruct A { pub x: i32 }\nstruct B { pub y: i32 }\nextend A as Combine {\n    type Output = A;\n    pub fn combine(self: &A, o: &A) A { return A { x: self.x + o.x }; }\n}\nextend A as Combine<B> {\n    type Output = B;\n    pub fn combine(self: &A, o: &B) B { return B { y: self.x * o.y }; }\n}\nfn main() i32 { let a = A { x: 20 }.combine(&A { x: 22 }); let b = A { x: 6 }.combine(&B { y: 7 }); return a.x - 42 + b.y - 42; }\n",
        0,
    );
    // The same choice for an OPERATOR, whose right operand is already typed when it is made.
    b.add(
        "operator picked by its right operand",
        "struct Mat { pub s: i32 }\nstruct Vec3 { pub x: i32 }\nextend Mat as Mul {\n    type Output = Mat;\n    pub fn mul(self: &Mat, o: &Mat) Mat { return Mat { s: self.s * o.s }; }\n}\nextend Mat as Mul<Vec3> {\n    type Output = Vec3;\n    pub fn mul(self: &Mat, o: &Vec3) Vec3 { return Vec3 { x: self.s * o.x }; }\n}\nfn main() i32 { let m = Mat { s: 6 }; let sq = m * Mat { s: 7 }; let v = m * Vec3 { x: 5 }; return sq.s - 42 + v.x - 30; }\n",
        0,
    );
    // A builtin left operand dispatches to its type's conformance (`extend f32 as Mul<V>`), and a
    // literal-only one takes the one type whose conformance accepts the right operand.
    b.add(
        "builtin left operand of an operator conformance",
        "struct V { pub x: f32 }\nstruct W { pub x: i64 }\nextend f32 as Mul<V> {\n    type Output = V;\n    pub fn mul(self: &f32, o: &V) V { return V { x: *self * o.x }; }\n}\nextend f32 as Sub<V> {\n    type Output = V;\n    pub fn sub(self: &f32, o: &V) V { return V { x: *self - o.x }; }\n}\nextend i64 as Add<W> {\n    type Output = W;\n    pub fn add(self: &i64, o: &W) W { return W { x: *self + o.x }; }\n}\nfn main() i32 { let s: f32 = 0.5; let d = s * V { x: 12.0 }; let e = 2.0 * d; let f = 10.0 - e; let g = 2 * 3 + W { x: 4 }; return (f.x != -2.0 || g.x != 10) as i32; }\n",
        0,
    );
    // Enum-valued const generic parameters: the argument is a named constant descriptor, the value
    // participates in the type's identity, and the parameter folds in expression position. A DEFAULT on a
    // const parameter fills an omitted argument: `S` alone means `S<FB>`.
    b.add(
        "enum-valued const generics with a default",
        "enum Fam { A, B }\nconst FA: Fam = Fam::A;\nconst FB: Fam = Fam::B;\nstruct S<const K: Fam = FB> { pub v: u64 }\nextend<const K: Fam> S<K> {\n    fn which(self: &Self) i32 {\n        if K == Fam::B { return 2; }\n        return 1;\n    }\n}\nfn main() i32 {\n    let a = S::<FA> { v: 1 };\n    let b: S = S { v: 2 };\n    return a.which() + b.which() - 3;\n}\n",
        0,
    );
    // The receiver frame substitutes BEFORE a method's inferred generics: a receiver like T<{N * 2}>
    // rebinds the very parameter an inferred binding mentions, and the old order substituted it twice.
    b.add(
        "receiver frame precedes method-generic bindings",
        "struct W<const N: usize> { pub v: u64 }\nextend<const N: usize> W<N> {\n    pub fn take<const M: usize>(src: &W<M>) W<N> { return W::<N> { v: src.v }; }\n}\nfn dbl<const B: usize>(a: &W<B>) W<{B * 2}> { return W::<{B * 2}>::take(a); }\nfn main() i32 { let a = W::<3> { v: 9 }; let d = dbl(&a); return d.v as i32 - 9; }\n",
        0,
    );
}

@test
fn switch_exhaustiveness() {
    // Selfhost worded exhaustiveness as "switch is not exhaustive: missing N variant" (counts, not named).
    h::expect_err_msg(
        "switch missing a variant",
        "enum E { A, B, C }\nfn f(e: E) i32 { return switch e { A => 1, B => 2 }; }\n",
        "not exhaustive",
    );
    h::expect_err_msg(
        "literal payload does not cover its variant",
        "fn f(o: Option<i32>) i32 { return switch o { Some(5) => 1, None => 0 }; }\n",
        "not exhaustive",
    );
    h::expect_err_msg(
        "guarded arm covers nothing",
        "fn f(o: Option<i32>) i32 { return switch o { Some(x) if x > 0 => x, None => 0 }; }\n",
        "not exhaustive",
    );
    h::expect_err_msg(
        "int switch needs a catch-all",
        "fn f(n: i32) i32 { return switch n { 1 => 1, 2 => 2 }; }\n",
        "not exhaustive",
    );
    h::expect_err_msg(
        "bool switch needs both literals",
        "fn f(b: bool) i32 { return switch b { true => 1 }; }\n",
        "not exhaustive",
    );
    h::expect_ok(
        "all variants cover the enum",
        "enum E { A, B, C }\nfn f(e: E) i32 { return switch e { A => 1, B => 2, C => 3 }; }\n",
    );
    h::expect_ok(
        "or-pattern covers per alternative",
        "enum E { A, B, C }\nfn f(e: E) i32 { return switch e { A | B => 1, C => 3 }; }\n",
    );
    h::expect_ok(
        "payload binding covers its variant",
        "fn f(o: Option<i32>) i32 { return switch o { Some(x) => x, None => 0 }; }\n",
    );
    h::expect_ok("true and false cover bool", "fn f(b: bool) i32 { return switch b { true => 1, false => 0 }; }\n");
    h::expect_ok("binding arm is a catch-all", "fn f(n: i32) i32 { return switch n { 0..10 => 1, x => x }; }\n");
}

// A switch whose pattern matrix exceeds the analysis budget cannot be proven exhaustive: it is
// rejected unless a catch-all arm covers the rest.
@test
fn switch_over_budget_needs_a_catch_all() {
    h::expect_err_msg(
        "over-budget switch",
        "struct S { pub f0: bool, pub f1: bool, pub f2: bool, pub f3: bool, pub f4: bool, pub f5: bool, pub f6: bool, pub f7: bool, pub f8: bool, pub f9: bool, pub f10: bool, pub f11: bool, pub f12: bool, pub f13: bool, pub f14: bool, pub f15: bool, pub f16: bool, pub f17: bool, pub f18: bool, pub f19: bool, }\nfn g(s: S) i32 { return switch s { S { f0: true } => 0, S { f1: true } => 1, S { f2: true } => 2, S { f3: true } => 3, S { f4: true } => 4, S { f5: true } => 5, S { f6: true } => 6, S { f7: true } => 7, S { f8: true } => 8, S { f9: true } => 9, S { f10: true } => 10, S { f11: true } => 11, S { f12: true } => 12, S { f13: true } => 13, S { f14: true } => 14, S { f15: true } => 15, S { f16: true } => 16, S { f17: true } => 17, S { f18: true } => 18, S { f19: true } => 19, S { f0: false, f1: false } => 0, S { f1: false, f2: false } => 0, S { f2: false, f3: false } => 0, S { f3: false, f4: false } => 0, S { f4: false, f5: false } => 0, S { f5: false, f6: false } => 0, S { f6: false, f7: false } => 0, S { f7: false, f8: false } => 0, S { f8: false, f9: false } => 0, S { f9: false, f10: false } => 0, S { f10: false, f11: false } => 0, S { f11: false, f12: false } => 0, S { f12: false, f13: false } => 0, S { f13: false, f14: false } => 0, S { f14: false, f15: false } => 0, S { f15: false, f16: false } => 0, S { f16: false, f17: false } => 0, S { f17: false, f18: false } => 0, S { f18: false, f19: false } => 0, }; }\n",
        "switch exhaustiveness cannot be checked",
    );
}

@test
fn never_type() {
    h::expect_ok(
        "panicking switch arm unifies",
        "fn f(o: Option<i32>) i32 { return switch o { Some(v) => v, None => panic(\"none\") }; }\n",
    );
    h::expect_ok(
        "panicking else branch unifies",
        "fn f(n: i32) i32 { let d = if n > 0 { n } else { panic(\"neg\") }; return d; }\n",
    );
    h::expect_ok("return panic fits any return type", "fn f() i32 { return panic(\"boom\"); }\n");
    h::expect_ok(
        "user noreturn fn also diverges",
        "extern \"C\" { fn abort() void; }\n@noreturn\nfn die() { unsafe abort(); }\nfn f(o: Option<i32>) i32 { return switch o { Some(v) => v, None => die() }; }\n",
    );
    h::expect_err_msg(
        "non-noreturn void arm still mismatches",
        "fn nop() {}\nfn f(o: Option<i32>) i32 { return switch o { Some(v) => v, None => nop() }; }\n",
        "mismatched types: expected 'i32', found 'void'",
    );
}

@test
fn tuples() {
    h::expect_ok("tuple literal and access", "fn f() i32 { let t = (1, true); return t.0 + (t.1 as i32); }\n");
    h::expect_ok("tuple destructure", "fn f() i32 { let (a, b) = (1, 2); return a + b; }\n");
    h::expect_ok("tuple type annotation adapts literals", "fn f() u8 { let t: (u8, u8) = (1, 2); return t.0 + t.1; }\n");
    h::expect_ok(
        "tuple param and generic arg",
        "fn g(p: (i32, bool)) i32 { return p.0; }\nfn f() i32 { let mut v = Vector::<(i32, bool)>::new(); v.free(); return g((5, false)); }\n",
    );
    h::expect_ok("an 8-tuple", "fn f() i32 { let t = (1, 2, 3, 4, 5, 6, 7, 8u8); return t.4 + t.7 as i32; }\n");
    h::expect_err_msg(
        "tuple arity capped at 8",
        "fn f() i32 { let t = (1, 2, 3, 4, 5, 6, 7, 8, 9); return 0; }\n",
        "a tuple has at most 8 elements: use a struct",
    );
    h::expect_err_msg(
        "tuple index out of range",
        "fn f() i32 { let t = (1, 2); return t.9; }\n",
        "no field or method '9'",
    );
    h::expect_err_msg(
        "tuple binding needs a tuple or multi-return",
        "fn f() i32 { let (a, b) = 5; return a + b; }\n",
        "tuple binding requires",
    );
    // An annotation types the bindings, the value widening to it.
    h::expect_ok(
        "annotated tuple binding",
        "fn f(a: i16, b: i16) i32 { let (x, y): (i32, i32) = (a, b); let r: &i32 = &x; return *r * y; }\n",
    );
    h::expect_ok(
        "an unsafe tuple adapts to the annotation",
        "fn f(a: [i16; 2], i: usize) i32 { let (x, y): (i32, i32) = unsafe (a[i], a[i]); let r: &i32 = &x; return *r * y; }\n",
    );
    h::expect_err_msg(
        "annotated tuple binding mismatch",
        "fn f() i32 { let (x, y): (i32, bool) = (1, 2); return x; }\n",
        "mismatched types: expected",
    );
    h::expect_err_msg(
        "an annotation does not widen a call's tuple",
        "fn two() (i16, i16) { return (1, 2); }\nfn f() i32 { let (c, d): (i32, i16) = two(); return c; }\n",
        "mismatched types: expected '(i32, i16)', found '(i16, i16)'",
    );
    h::expect_ok(
        "annotated multi-value binding with its types",
        "fn two() (i16, i16) { return (1, 2); }\nfn f() i16 { let (c, d): (i16, i16) = two(); return c + d; }\n",
    );
    // Several results are not a value: they bind by destructuring, forward by `return`, or drop.
    h::expect_ok(
        "several results bind, forward and drop",
        "fn two() (i16, i16) { return (1, 2); }\nfn fwd() (i16, i16) { return two(); }\nfn f() i16 { two(); defer two(); let (c, d) = unsafe two(); return c + d; }\n",
    );
    h::expect_ok(
        "a tuple result bound to one name",
        "fn two() (i16, i16) { return (1, 2); }\nfn f() i16 { let x = two(); return x.0; }\n",
    );
    h::expect_ok(
        "a tuple result as a branch value",
        "fn two() (i16, i16) { return (1, 2); }\nfn f(c: bool) i16 { let (a, b) = if c { two() } else { (1i16, 2i16) }; return a + b; }\n",
    );
}

@test
fn null_is_not_a_value() {
    h::expect_err_msg(
        "null rejected for a str parameter",
        "fn f(s: str) usize { return s.len(); }\nfn main() i32 { return f(null) as i32; }\n",
        "mismatched types: expected 'str', found '_'",
    );
    h::expect_err_msg(
        "null rejected in a str let",
        "fn main() i32 { let s: str = null; return s.len() as i32; }\n",
        "mismatched types: expected 'str', found '_'",
    );
    h::expect_err_msg(
        "value == null rejected",
        "fn main() i32 { let s = \"x\"; if s == null { return 1; } return 0; }\n",
        "cannot compare 'str' with 'null'",
    );
    h::expect_err_msg(
        "null == value rejected",
        "fn main() i32 { let s = \"x\"; if null == s { return 1; } return 0; }\n",
        "cannot compare 'str' with 'null'",
    );
    h::expect_ok(
        "null still fine for pointers and fn values",
        "fn cb() i32 { return 3; }\nfn main() i32 { let mut p: *const char = null; let f: fn() i32 = cb; if p == null && null == p && f != null { p = \"y\".ptr() as *const char; }\nif p != null { return 0; } return 9; }\n",
    );
}

@test
fn unsafe_enforcement() {
    h::expect_err_msg(
        "extern call needs unsafe",
        "extern \"C\" { fn exit(code: i32) void; }\nfn main() i32 { exit(0); return 0; }\n",
        "calling an extern \"C\" function requires an 'unsafe' block",
    );
    h::expect_err_msg(
        "raw deref needs unsafe",
        "fn f(p: *i32) i32 { return *p; }\n",
        "dereferencing a raw pointer requires an 'unsafe' block",
    );
    h::expect_err_msg(
        "raw index needs unsafe",
        "fn f(p: *i32) i32 { return p[1]; }\n",
        "indexing a raw pointer requires an 'unsafe' block",
    );
    h::expect_err_msg(
        "pointer arithmetic needs unsafe",
        "fn f(p: *i32) *i32 { return p + 1; }\n",
        "raw pointer arithmetic requires an 'unsafe' block",
    );
    h::expect_err_msg(
        "field through raw pointer is not auto-dereferenced",
        "struct S { pub v: i32 }\nfn f(p: *mut S) i32 { return p.v; }\n",
        "no auto-dereference through a raw pointer: write '(*p).v' inside 'unsafe'",
    );
    h::expect_ok(
        "unsafe block covers the operation",
        "extern \"C\" { fn exit(code: i32) void; }\nfn main() i32 { unsafe { exit(0); } return 0; }\n",
    );
    h::expect_ok(
        "unsafe prefix covers the expression",
        "extern \"C\" { fn exit(code: i32) void; }\nfn main() i32 { unsafe exit(0); return 0; }\n",
    );
    h::expect_ok(
        "unsafe deref index arith",
        "fn f(p: *mut i32) i32 { unsafe *p = 1; let x = unsafe p[0]; let q = unsafe (p + 1); return x + unsafe *q; }\n",
    );
    h::expect_ok(
        "unsafe assignment through wrapper is a place",
        "struct S { pub v: i32 }\nfn f(p: *mut S) { unsafe (*p).v = 3; }\n",
    );
    h::expect_ok("reference operations stay safe", "fn f(r: &mut i32) i32 { *r = 2; return *r; }\n");
    h::expect_ok("pointer comparison stays safe", "fn f(a: *i32, b: *i32) bool { return a == b; }\n");
}

// `[T; N]` indexing: a run-time index is checked at run time (unchecked under `unsafe`, as a raw
// pointer's), a const-provable in-bounds index is safe, and a const-provable OOB index is a hard error.
@test
fn raw_array_index_gate() {
    h::expect_ok(
        "unsafe keeps a runtime index unchecked",
        "fn f(i: usize) i32 { let a = [1, 2, 3]; return unsafe a[i]; }\n",
    );
    h::expect_ok(
        "constant index in bounds stays safe (inferred literal binding keeps its extent)",
        "fn f() i32 { let mut a = [1, 2, 3]; let x = &mut a[0]; *x = 4; return a[2]; }\n",
    );
    h::expect_err_msg(
        "constant index out of bounds is a hard error",
        "fn f() i32 { let a = [1, 2, 3]; return a[3]; }\n",
        "index 3 is out of bounds for an array of length 3",
    );
    h::expect_err_msg(
        "provable OOB is not unsafe-able",
        "fn f() i32 { let a = [1, 2, 3]; return unsafe a[3]; }\n",
        "index 3 is out of bounds for an array of length 3",
    );
    h::expect_err_msg(
        "annotated binding length counts",
        "fn f() i32 { let a: [i32; 2] = [1, 2]; return a[2]; }\n",
        "index 2 is out of bounds for an array of length 2",
    );
    h::expect_ok(
        "constant range slice in bounds stays safe",
        "fn f() i32 { let a = [1, 2, 3]; let s: []i32 = a[0..2]; return *s.get(1); }\n",
    );
    h::expect_err_msg(
        "constant range out of bounds is a hard error",
        "fn f() i32 { let a = [1, 2, 3]; let s: []i32 = a[1..=3]; return *s.get(0); }\n",
        "range [1, 4) is out of bounds for an array of length 3",
    );
    h::expect_ok(
        "an instance's field length is its argument",
        "struct B<T, const N: usize> { pub b: [T; N], pub c: [T; N * 2] }\nfn main() i32 { let x = B::<i32, 2> { b: [1, 2], c: [3, 4, 5, 6] }; let y: [i32; 4] = x.c; return x.b[1] + y[3] - 8; }\n",
    );
    h::expect_err_msg(
        "a constant index past an instance's field length",
        "struct B<T, const N: usize> { pub b: [T; N] }\nfn main() i32 { let x = B::<i32, 4> { b: [1, 2, 3, 4] }; return x.b[4]; }\n",
        "index 4 is out of bounds for an array of length 4",
    );
    h::expect_err_msg(
        "an instance's field keeps its length in assignments",
        "struct B<T, const N: usize> { pub b: [T; N] }\nfn main() i32 { let x = B::<i32, 4> { b: [1, 2, 3, 4] }; let y: [i32; 3] = x.b; return 0; }\n",
        "mismatched types: expected '[i32; 3]', found '[i32; 4]'",
    );
    h::expect_err_msg(
        "an instance's field length checks the literal",
        "struct B<T, const N: usize> { pub b: [T; N] }\nfn main() i32 { let x = B::<i32, 4> { b: [1, 2, 3] }; return 0; }\n",
        "array literal has 3 elements but the expected type has length 4",
    );
    h::expect_err_msg(
        "a negative constant index into a symbolic-length array",
        "fn f<const N: usize>(a: [i32; N]) i32 { return a[-1]; }\n",
        "index -1 is out of bounds for an array",
    );
}

fn raw_array_index_gate_cases(b: &mut h::ExitBatch) {
    b.add(
        "a run-time index is checked and safe",
        "fn f(i: usize) i32 { let a = [1, 2, 3]; return a[i]; }\nfn main() i32 { return f(2); }\n",
        3,
    );
    b.add(
        "a run-time range slice is checked and safe",
        "fn f(n: usize) usize { let a = [1, 2, 3]; let s: []i32 = a[0..n]; return s.len(); }\nfn main() i32 { return f(2) as i32; }\n",
        2,
    );
    // A constant index into a symbolic length is safe: every instance checks it (the instance
    // graph reports the one that is past the end). A non-constant index is checked at run time, as
    // for any array.
    b.add(
        "a constant index into a symbolic-length array",
        "fn f<const N: usize>(a: [i32; N]) i32 { return a[2]; }\nfn main() i32 { return f([1, 2, 3]); }\n",
        3,
    );
    b.add(
        "a constant index into a symbolic-length field in a method",
        "struct B<T, const N: usize> { pub b: [T; N] }\nextend<T, const N: usize> B<T, N> { pub fn third(self: &Self) &T { return &self.b[2]; } }\nfn main() i32 { let b = B::<u8, 4> { b: [1, 2, 7, 4] }; return *b.third() as i32; }\n",
        7,
    );
    b.add(
        "a non-constant index into a symbolic-length field",
        "struct S<const N: usize> { pub a: [u8; N] }\nextend<const N: usize> S<N> { fn at(self: &Self, i: usize) u8 { return self.a[i]; } }\nfn main() i32 { let s = S::<3> { a: [4, 5, 6] }; return s.at(1) as i32; }\n",
        5,
    );
    b.add(
        "a constant range over a symbolic-length array",
        "fn f<const N: usize>(a: [i32; N]) i32 { let s: []i32 = a[0..1]; return *s.get(0); }\nfn main() i32 { return f([8, 9]); }\n",
        8,
    );
    b.add(
        "unsafe covers a constant index into a symbolic-length array",
        "fn f<const N: usize>(a: [i32; N]) i32 { return unsafe a[2]; }\nfn main() i32 { let x: [i32; 3] = [1, 2, 3]; return f(x); }\n",
        3,
    );
    b.add(
        "an index in bounds succeeds at run time",
        "fn main(args: Vector<str>) i32 { let a = [1, 2, 3]; let i = args.len() + 1; return a[i] - 3; }\n",
        0,
    );
    b.add_trap(
        "a range past the end panics",
        "fn main(args: Vector<str>) i32 { let a = [1, 2, 3]; let i = args.len() + 3; let s = a[1..i]; return s.len() as i32; }\n",
        "range out of bounds",
    );
    b.add_trap(
        "an index past the end panics",
        "fn main(args: Vector<str>) i32 { let a = [1, 2, 3]; return a[args.len() + 2]; }\n",
        "index out of bounds",
    );
}

// A repeat literal takes the element type its context expects, as a list literal does: a struct
// field of symbolic length, a return and a binding alike.
@test
fn repeat_literals_take_the_expected_element_type() {
    h::expect_err_msg(
        "a repeat literal whose value the expected element type does not hold",
        "struct S<const N: usize> { pub a: [u8; N] }\nfn mk<const N: usize>() S<N> { return S::<N> { a: [300; N] }; }\n",
        "mismatched types: expected '[u8; N]', found '[i32; N]'",
    );
}

fn repeat_literals_take_the_expected_element_type_cases(b: &mut h::ExitBatch) {
    b.add(
        "a repeat literal for a symbolic-length field",
        "struct S<const N: usize> { pub a: [u8; N] }\nstruct U<const N: usize> { pub a: [u16; N], pub b: u8 }\nfn mk<const N: usize>() S<N> { return S::<N> { a: [250; N] }; }\nfn mk2<const N: usize>() U<N> { return U::<N> { a: [60000; N], b: 1 }; }\nfn ret<const N: usize>() [u8; N] { return [4; N]; }\nfn main() i32 {\n    let s = mk::<3>();\n    let u = mk2::<2>();\n    let r = ret::<2>();\n    static_assert(sizeof(s) == 3);\n    static_assert(sizeof(u) == 6);\n    if s.a[2] != 250 || u.a[1] != 60000 || r[1] != 4 { return 1; }\n    return 0;\n}\n",
        0,
    );
}

// A symbolic length is a type of its own: substitution folds it at every nesting level, and a
// count never matches it (length 0 is a real length, not a wildcard).
@test
fn symbolic_array_lengths() {
    h::expect_err_msg(
        "a nested literal with the wrong inner length",
        "fn main() i32 { let g: [[u8; 3]; 2] = [[1, 2, 3], [4, 5]]; return g[0][0] as i32; }\n",
        "array literal has 2 elements but the expected type has length 3",
    );
    h::expect_err_msg(
        "a constant index into a zero-length array",
        "fn main() i32 { let a: [i32; 0] = []; return a[0]; }\n",
        "index 0 is out of bounds for an array of length 0",
    );
    h::expect_err_msg(
        "a constant range over a zero-length array",
        "fn main() i32 { let a: [i32; 0] = []; let s: []i32 = a[0..1]; return *s.get(0); }\n",
        "range [0, 1) is out of bounds for an array of length 0",
    );
    h::expect_err_msg(
        "a symbolic length is not a count",
        "fn f<const N: usize>(a: [i32; N]) i32 { let c: [i32; 3] = a; return c[0]; }\n",
        "mismatched types: expected '[i32; 3]', found '[i32; N]'",
    );
    h::expect_err_msg(
        "a literal does not fill a symbolic length",
        "fn f<const N: usize>() i32 { let b: [i32; N] = [1, 2]; return 0; }\n",
        "mismatched types: expected '[i32; N]', found '[i32; 2]'",
    );
    h::expect_err_msg(
        "an empty literal does not fill a symbolic length",
        "fn f<const N: usize>() i32 { let b: [i32; N] = []; return 0; }\n",
        "mismatched types: expected '[i32; N]', found '[i32; 0]'",
    );
    h::expect_err_msg(
        "two symbolic lengths differ",
        "struct B<const N: usize> { pub d: [i32; N] }\nfn f<const N: usize, const M: usize>(x: B<N>) [i32; M] { return x.d; }\n",
        "mismatched types: expected '[i32; M]', found '[i32; N]'",
    );
    h::expect_err_msg(
        "a non-linear symbolic length",
        "struct S<const N: usize> { pub d: [i32; N * N] }\nfn main() i32 { return 0; }\n",
        "array length must be a linear expression over const generic parameters",
    );
    h::expect_err_msg(
        "an empty literal does not fill a count",
        "fn main() i32 { let b: [i32; 2] = []; return b[0]; }\n",
        "array literal has 0 elements but the expected type has length 2",
    );
}

fn symbolic_array_lengths_cases(b: &mut h::ExitBatch) {
    b.add(
        "nested symbolic fields fold at every level",
        "struct G<const N: usize> { pub g: [[i32; N]; 2], pub e: [[u8; 2]; N] }\nextend<const N: usize> G<N> {\n    pub fn corner(self: &Self) i32 { return unsafe self.g[1][N - 1]; }\n}\nfn mk<const N: usize>(g: [[i32; N]; 2], e: [[u8; 2]; N]) G<N> { return G::<N> { g: g, e: e }; }\nfn main() i32 {\n    let x: G<3> = G::<3> { g: [[1, 2, 3], [4, 5, 6]], e: [[7, 8], [9, 10], [11, 12]] };\n    static_assert(sizeof(G<3>) == 32);\n    if x.g[1][2] != 6 || x.e[2][1] != 12 { return 1; }\n    if x.corner() != 6 { return 2; }\n    let y = mk([[1, 2], [3, 4]], [[5, 6], [7, 8]]);\n    static_assert(sizeof(y) == 20);\n    if y.corner() != 4 || y.e[1][0] != 7 { return 3; }\n    return 0;\n}\n",
        0,
    );
    b.add(
        "later elements of an unannotated array literal take the first element's type",
        "fn main() i32 {\n    let mut s: usize = 0;\n    for p in [(1usize, 2usize), (3, 4)] {\n        let (a, c) = p;\n        s += a + c;\n    }\n    let w = [Option::<u8>::Some(250), Option::Some(5)];\n    let k = [[1u8, 2], [3, 4]];\n    if s != 10 || w[1].unwrap() != 5 || k[1][1] != 4 { return 1; }\n    return 0;\n}\n",
        0,
    );
    b.add(
        "nested array literals against nested array types",
        "fn main() i32 {\n    let g: [[u8; 3]; 2] = [[1, 2, 3], [4, 5, 6]];\n    let h: [[[i64; 2]; 2]; 2] = [[[1, 2], [3, 4]], [[5, 6], [7, 5000000000]]];\n    let s: [[u8; 4]; 2] = [[[1] = 9], [1, 2, 3, 4]];\n    if g[1][2] != 6 || h[1][1][1] != 5000000000 || s[0][1] != 9 || s[0][3] != 0 { return 1; }\n    return 0;\n}\n",
        0,
    );
    b.add(
        "a symbolic-length array as a generic argument",
        "struct W<T> { pub t: T }\nfn wrap<const N: usize>(a: [u16; N]) W<[u16; N]> { return W::<[u16; N]> { t: a }; }\nfn total<const N: usize>(a: [u16; N]) u16 { let mut s: u16 = 0; for x in a { s += x; } return s; }\nfn main() i32 {\n    let w = wrap([1, 2, 3]);\n    static_assert(sizeof(w) == 6);\n    let z = W::<[u8; 0]> { t: [] };\n    static_assert(sizeof(z) == 0);\n    if total(w.t) != 6 { return 1; }\n    return 0;\n}\n",
        0,
    );
    b.add(
        "tuple-struct and variant arguments expect their element types",
        "struct TC([i64; 2]);\nstruct G2<T>(T, [T; 2]);\nenum E { A([i64; 2]), B }\nfn main() i32 {\n    let t = TC([7, 8]);\n    let e = E::A([1, 2]);\n    let g = G2::<u8>(1, [2, 3]);\n    let o: Option<[u16; 2]> = Option::Some([4, 5]);\n    if t.0[1] != 8 { return 1; }\n    let v = switch e { A(x) => x[1], B => 0 };\n    if v != 2 { return 2; }\n    if g.1[1] != 3 { return 3; }\n    if o.unwrap()[0] != 4 { return 4; }\n    return 0;\n}\n",
        0,
    );
}

@test
fn closures() {
    h::expect_ok(
        "fn bound callable and satisfied",
        "fn apply<F: fn(i32) i32>(x: i32, f: F) i32 { return f(x); }\nfn inc(x: i32) i32 { return x + 1; }\nfn main() i32 { let b = 1; return apply(1, inc) + apply(1, |x: i32| x + b); }\n",
    );
    h::expect_ok(
        "where-clause fn bound callable",
        "fn apply<F>(x: i32, f: F) i32 where F: fn(i32) i32 { return f(x); }\nfn main() i32 { return apply(1, |x: i32| x + 1); }\n",
    );
    h::expect_err_msg(
        "fn bound signature mismatch",
        "fn apply<F: fn(i32) i32>(x: i32, f: F) i32 { return f(x); }\nfn main() i32 { return apply(1, |x: bool| x); }\n",
        "does not satisfy bound",
    );
    h::expect_err_msg(
        "capturing closure into a bare fn param",
        "fn apply(f: fn(i32) i32, x: i32) i32 { return f(x); }\nfn main() i32 { let b = 1; return apply(|x: i32| x + b, 1); }\n",
        "a capturing closure cannot be passed as a bare 'fn' pointer",
    );
    h::expect_err_msg(
        "capturing closure into a bare fn let",
        "fn main() i32 { let b = 1; let f: fn(i32) i32 = |x: i32| x + b; return f(1); }\n",
        "mismatch",
    );
    h::expect_ok(
        "mutating a mut capture",
        "fn main() i32 { let mut n = 1; let f = fn(x: i32) i32 { n += x; return n; }; return f(1); }\n",
    );
    h::expect_err_msg(
        "assignment to an immutable capture",
        "fn main() i32 { let n = 1; let f = fn(x: i32) i32 { n = x; return n; }; return f(1); }\n",
        "cannot assign",
    );
    h::expect_err_msg(
        "&mut of an immutable capture",
        "fn bump(r: &mut i32) { *r += 1; }\nfn main() i32 { let n = 1; let f = fn(x: i32) i32 { bump(&mut n); return x; }; return f(1); }\n",
        "cannot take '&mut' of an immutable binding",
    );
    h::expect_err_msg(
        "&mut self method on an immutable capture",
        "struct Counter { pub n: i32 }\nextend Counter { fn bump(self: &mut Counter) { self.n += 1; } }\nfn main() i32 {\n  let c: Counter = Counter { n: 0 };\n  let f = fn(x: i32) i32 { c.bump(); return x; };\n  return f(1);\n}\n",
        "cannot call a '&mut self' method on an immutable binding",
    );
    h::expect_ok(
        "owning capture reads its value",
        "fn main() i32 {\n  let s: String = String::from_str(\"hi\");\n  let f = |x: i32| x + s.len() as i32;\n  return f(1) + f(2);\n}\n",
    );
    h::expect_err_msg(
        "outer use after an owning capture",
        "fn main() i32 {\n  let s: String = String::from_str(\"hi\");\n  let f = |x: i32| x + s.len() as i32;\n  return f(1) + s.len() as i32;\n}\n",
        "use of moved value",
    );
    h::expect_err_msg(
        "moving a capture out of the closure",
        "fn eat(s: String) i32 { return s.len() as i32; }\nfn main() i32 {\n  let s: String = String::from_str(\"hi\");\n  let f = |x: i32| x + eat(s);\n  return f(1);\n}\n",
        "cannot move a captured value out of a closure",
    );
    h::expect_ok(
        "owning closure through a fn move bound",
        "fn apply<F: fn move(i32) i32>(x: i32, f: F) i32 { return f(x) + f(x); }\nfn main() i32 {\n  let s: String = String::from_str(\"hi\");\n  return apply(1, |x: i32| x + s.len() as i32);\n}\n",
    );
    h::expect_err_msg(
        "fn move param cannot be passed twice",
        "fn use_once<F: fn move(i32) i32>(f: F) i32 { return f(1); }\nfn both<F: fn move(i32) i32>(f: F) i32 { return use_once(f) + use_once(f); }\nfn main() i32 { return both(|x: i32| x + 1); }\n",
        "use of moved value",
    );
    h::expect_ok(
        "capturing a fixed-size array by copy",
        "fn main() i32 { let a: [i32; 2] = [1, 2]; let f = |x: i32| x + a[0]; return f(1); }\n",
    );
}

fn closures_cases(b: &mut h::ExitBatch) {
    b.add(
        "a closure reading an owning capture borrows it through a plain fn bound",
        "fn apply<F: fn(i32) i32>(x: i32, f: F) i32 { return f(x); }\nfn main() i32 {\n  let s: String = String::from_str(\"hi\");\n  return apply(1, |x: i32| x + s.len() as i32);\n}\n",
        3,
    );
}

@test
fn explicit_free_mutability() {
    h::expect_ok(
        "free on an immutable owned binding",
        "fn main() i32 { let v: Vector<i32> = Vector::<i32>::with_capacity(8); v.free(); return 0; }\n",
    );
    h::expect_err_msg(
        "use after an explicit free still flagged",
        "fn main() i32 { let v: Vector<i32> = Vector::<i32>::new(); v.free(); return v.len() as i32; }\n",
        "use after free",
    );
    h::expect_err_msg(
        "other &mut self methods still need mut",
        "fn main() i32 { let v: Vector<i32> = Vector::<i32>::new(); v.push(1); return 0; }\n",
        "cannot call a '&mut self' method on an immutable binding",
    );
}

@test
fn numeric_suffixes_widening() {
    h::expect_ok(
        "suffixed literals + lossless widening",
        "fn take(x: i64) i64 { return x; }\nfn main() i32 {\n  let a = 200u8; let b = 0xFFu64; let c = 1f32; let d = 0b1010i64; let e = 5usize;\n  let s: i16 = 3; let w: i32 = s; let u: u8 = 7; let x: u32 = u; let y: i64 = u;\n  let f: f32 = 1.5; let g: f64 = f;\n  let m = w + y; let r = take(w);\n  return 0;\n}\n",
    );
    h::expect_err_msg(
        "narrowing stays explicit",
        "fn main() i32 { let x: i32 = 5i64; return 0; }\n",
        "mismatched types: expected 'i32', found 'i64'",
    );
    h::expect_err_msg(
        "same-width sign change stays explicit",
        "fn main() i32 { let x: u32 = 5i32; return 0; }\n",
        "mismatched types: expected 'u32', found 'i32'",
    );
    h::expect_err_msg(
        "suffixed literal does not adapt down",
        "fn main() i32 { let x: u8 = 5u16; return 0; }\n",
        "mismatched types: expected 'u8', found 'u16'",
    );
    h::expect_err_msg(
        "f64 literal never narrows",
        "fn main() i32 { let x: f32 = 1.5f64; return 0; }\n",
        "mismatched types: expected 'f32', found 'f64'",
    );
    h::expect_err_msg(
        "usize widening stays explicit",
        "fn main() i32 { let x: usize = 5u32; return 0; }\n",
        "mismatched types: expected 'usize', found 'u32'",
    );
    h::expect_err_msg(
        "suffix range check",
        "fn main() i32 { let x = 300i8; return 0; }\n",
        "does not fit in its suffixed type",
    );
    h::expect_err_msg(
        "out-of-range literal in a slot",
        "fn main() i32 { let a: u8 = 999; return 0; }\n",
        "out of range for 'u8'",
    );
    h::expect_err_msg(
        "out-of-range literal adapting in arithmetic",
        "fn main() i32 { let x: u8 = 5; let y = x + 999; return y as i32; }\n",
        "out of range for 'u8'",
    );
    h::expect_err_msg(
        "negative literal into an unsigned slot",
        "fn main() i32 { let a: u32 = -1; return 0; }\n",
        "cannot apply unary operator '-' to type 'u32'",
    );
    // No unsigned value has a negation (Rust's rule): a suffixed literal, a binding, a zero and a
    // negated literal-only expression are all rejected.
    h::expect_err_msg(
        "negated suffixed unsigned literal",
        "fn main() i32 { let a = -231u32; return 0; }\n",
        "cannot apply unary operator '-' to type 'u32'",
    );
    h::expect_err_msg(
        "negated unsigned binding",
        "fn main() i32 { let y: u8 = 3; let a = -y; return 0; }\n",
        "cannot apply unary operator '-' to type 'u8'",
    );
    h::expect_err_msg(
        "negated zero into an unsigned slot",
        "fn main() i32 { let a: u64 = -0; return 0; }\n",
        "cannot apply unary operator '-' to type 'u64'",
    );
    h::expect_err_msg(
        "negated literal adapting to an unsigned operand",
        "fn main() i32 { let z: usize = 1; let a = z - -1; return 0; }\n",
        "cannot apply unary operator '-' to type 'usize'",
    );
    h::expect_err_msg(
        "negated literal expression into an unsigned slot",
        "fn main() i32 { let a: u16 = -(2 - 2); return 0; }\n",
        "cannot apply unary operator '-' to type 'u16'",
    );
    h::expect_ok(
        "extreme literals fit their signed slots",
        "fn main() i32 { let a: i8 = -128; let b: i16 = -32768; let c: u32 = 4294967295;\n  return (a as i32) + (b as i32) + ((c & 1) as i32); }\n",
    );
}

@test
fn deref() {
    h::expect_ok(
        "methods resolve through Box's deref/deref_mut",
        "fn main() i32 {\n  let mut b: Box<String> = Box::<String>::new(String::from_str(\"hi\"));\n  b.push_str(\" there\");\n  let n = b.len();\n  return n as i32;\n}\n",
    );
    h::expect_ok(
        "by-value builtin method through a plain wrapper's deref",
        "struct V { pub n: i32 }\nextend V { pub fn deref(self: &V) &i32 { return &self.n; } }\nfn main() i32 { let v = V { n: 0 - 4 }; return v.abs(); }\n",
    );
    h::expect_err_msg(
        "&mut self through deref needs a mut binding",
        "fn main() i32 {\n  let b: Box<String> = Box::<String>::new(String::new());\n  b.push_str(\"x\");\n  return 0;\n}\n",
        "cannot call a '&mut self' method on an immutable binding",
    );
    h::expect_err_msg(
        "deref without deref_mut cannot reach &mut self methods",
        "struct W { pub s: String }\nextend W { pub fn deref(self: &W) &String { return &self.s; } }\nfn main() i32 { let mut w = W { s: String::new() }; w.push_str(\"x\"); return 0; }\n",
        "it has 'deref' but no 'deref_mut'",
    );
    h::expect_err_msg(
        "deref without deref_mut cannot assign a reached field",
        "struct Inner { pub k: i32 }\nstruct W { pub inner: Inner }\nextend W { pub fn deref(self: &W) &Inner { return &self.inner; } }\nfn main() i32 { let mut w = W { inner: Inner { k: 1 } }; w.k = 2; return w.k; }\n",
        "cannot assign to this expression",
    );
    h::expect_err_msg(
        "deref without deref_mut cannot lend a reached field as '&mut'",
        "struct Inner { pub k: i32 }\nstruct W { pub inner: Inner }\nextend W { pub fn deref(self: &W) &Inner { return &self.inner; } }\nfn main() i32 { let mut w = W { inner: Inner { k: 1 } }; let r = &mut w.k; *r = 2; return w.k; }\n",
        "cannot take '&mut'",
    );
    h::expect_err_msg(
        "cyclic deref chains are rejected",
        "struct A { pub x: i32 }\nstruct B { pub y: i32 }\nextend A { pub fn deref(self: &A) &B { unsafe { let p = null as *const B; return &*p; } } }\nextend B { pub fn deref(self: &B) &A { unsafe { let p = null as *const A; return &*p; } } }\nfn main() i32 { let a = A { x: 1 }; a.missing(); return 0; }\n",
        "cyclic deref chain",
    );
    // NOTE(divergence): tests/typechecker_test.c accepts this. The standalone compiler does too, but the
    // self-hosted typechecker, driven in-process, fails to infer `T` for `Box::new(String::from_str(..))`
    // ("expected 'T', found 'String'"): a cross-module assoc-fn inference gap this harness surfaces. Omitted.
    h::expect_err_msg(
        "a by-value aggregate method never auto-derefs",
        "struct Inner { pub k: i32 }\nextend Inner { pub fn consume(self: Inner) i32 { return self.k; } }\nstruct W { pub inner: Inner }\nextend W { pub fn deref(self: &W) &Inner { return &self.inner; } }\nfn main() i32 { let w = W { inner: Inner { k: 1 } }; return w.consume(); }\n",
        "cannot call a by-value 'self' method through auto-deref",
    );
    // A by-value `self` reached through a reference moves the referent out of its owner, which frees it
    // again: rejected for a value that owns memory, through a reference binding or a call's result; a value
    // that owns nothing is copied.
    h::expect_err_msg(
        "a by-value self method does not move an owning value out of a reference",
        "struct H { pub p: Box<u64> }\nextend H { pub fn take(self: H) u64 { return *self.p; } }\nfn main() i32 { let mut h = H { p: Box::new(7) }; let r = &mut h; return r.take() as i32; }\n",
        "cannot move a Free value out of a reference to call a by-value 'self' method",
    );
    h::expect_err_msg(
        "a by-value self method does not move an owning vector element out",
        "struct H { pub p: Box<u64> }\nextend H { pub fn take(self: H) u64 { return *self.p; } }\nfn main() i32 { let mut v = Vector::<H>::new(); v.push(H { p: Box::new(7) }); return v.index_mut(0).take() as i32; }\n",
        "cannot move a Free value out of a reference to call a by-value 'self' method",
    );
    h::expect_ok(
        "a by-value self method copies a value that owns nothing out of a reference",
        "struct K { pub k: i32 }\nextend K { pub fn get(self: K) i32 { return self.k; } }\nfn main() i32 { let mut k = K { k: 7 }; let r = &mut k; return r.get(); }\n",
    );
}

// A struct literal of a type that resolves to no struct, union or enum is an error at the literal, never a
// literal the backend cannot emit: an alias of a scalar, a builtin, a pointer alias.
@test
fn struct_literal_of_a_non_aggregate() {
    let want = "a struct literal needs a struct, a union or an enum variant; 'D' is 'u64'";
    h::expect_err_msg(
        "an alias of a scalar",
        "pub type D = u64;\nfn main() i32 { let d = D { ns: 1 }; return d as i32; }\n",
        want,
    );
    h::expect_err_msg(
        "a builtin",
        "fn main() i32 { let d = u64 { ns: 1 }; return d as i32; }\n",
        "a struct literal needs a struct, a union or an enum variant; 'u64' is 'u64'",
    );
    h::expect_err_msg(
        "an alias of a pointer",
        "type P = *mut i32;\nfn main() i32 { let p = P {}; return 0; }\n",
        "a struct literal needs a struct, a union or an enum variant; 'P' is '*mut i32'",
    );
}

// `assert_eq` compares what `==` compares: an inherited `eq`, never one whose extend's bounds fail.
@test
fn assert_eq_follows_eq_operator() {
    h::expect_ok(
        "assert_eq takes a derived Eq",
        "@derive(Eq)\nstruct E { pub a: i32 }\nfn main() i32 { let x = E { a: 1 }; assert_eq(x, E { a: 1 }); return 0; }\n",
    );
    h::expect_err_msg(
        "assert_eq reports an unmet extend bound",
        "struct U {}\nfn f() Result<U, i32> { return Result::<U, i32>::Ok(U {}); }\nfn main() i32 { assert_eq(f(), f()); return 0; }\n",
        "unsatisfied interface bounds",
    );
}

@test
fn alias_extend() {
    h::expect_ok(
        "extend an alias of a builtin: methods, Self, assoc call",
        "pub type Token = u64;\nextend Token {\n  pub fn new(start: u32, len: u32) Token { return (start as u64) | ((len as u64) << 32); }\n  pub fn start(self: Self) u32 { return self as u32; }\n  pub fn len(self: Self) u32 { return ((self >> 32) & 0xFFFFFF) as u32; }\n  pub fn end(self: Self) u32 { return self.start() + self.len(); }\n}\nfn main() i32 {\n  let t = Token::new(3, 5);\n  let raw: u64 = t;\n  return (t.end() + raw.start()) as i32 - 11;\n}\n",
    );
    h::expect_ok(
        "extend an alias of a struct targets the struct",
        "pub struct P { pub x: i32 }\npub type Q = P;\nextend Q { pub fn get(self: &Self) i32 { return self.x; } }\nfn main() i32 { let p = P { x: 7 }; return p.get() - 7; }\n",
    );
    h::expect_ok("builtin name as a '::' base", "fn main() i32 { return u64::max(1, 2) as i32 - 2; }\n");
    h::expect_err_msg(
        "unknown methods through an alias still diagnose on the underlying type",
        "pub type Token = u64;\nfn main() i32 { let t: Token = 1; return t.missing(); }\n",
        "no field or method 'missing' on 'u64'",
    );
}

@test
fn assert_builtins() {
    h::expect_ok(
        "assert args are borrowed, not moved",
        "fn main() i32 {\n  let s = String::from_str(\"hi\");\n  assert_eq(s.len(), 2);\n  assert_ne(s.as_str(), \"bye\");\n  assert(s.len() > 0, \"still usable\");\n  return s.len() as i32 - 2;\n}\n",
    );
    h::expect_err_msg(
        "assert_eq needs agreeing types",
        "fn main() i32 { assert_eq(1, \"one\"); return 0; }\n",
        "mismatched types: expected 'i32', found 'str'",
    );
    h::expect_err_msg("assert condition must be bool", "fn main() i32 { assert(1); return 0; }\n", "must be 'bool'");
    h::expect_err_msg("assert message must be str", "fn main() i32 { assert(true, 5); return 0; }\n", "must be a 'str'");
    h::expect_err_msg(
        "non-comparable types are rejected",
        "struct P { pub x: i32 }\nfn main() i32 { assert_eq(P { x: 1 }, P { x: 1 }); return 0; }\n",
        "cannot compare",
    );
}

@test
fn visibility_of_test_fns() {
    h::expect_err_msg(
        "non-test code cannot call a @test fn",
        "@test\nfn a() { }\nfn b() { a(); }\nfn main() i32 { b(); return 0; }\n",
        "can only be called from other test functions",
    );
    h::expect_err_msg(
        "non-test code cannot take a @test fn as a value",
        "@test\nfn a() { }\nfn main() i32 { let f = a; f(); return 0; }\n",
        "can only be called from other test functions",
    );
    h::expect_err_msg(
        "non-test code cannot call a suite test method",
        "struct S { pub x: i32 }\nextend S {\n  @test_init fn setup() S { return S { x: 1 }; }\n  @test fn t(self: &S) { }\n}\nfn main() i32 { let s = S { x: 2 }; s.t(); return 0; }\n",
        "can only be called from other test functions",
    );
    h::expect_ok(
        "a test may call another test (and its fixtures)",
        "@test\nfn helper() { }\n@test\nfn uses_helper() { helper(); }\nfn main() i32 { return 0; }\n",
    );
}

@test
fn iface_assoc_generic_targets() {
    h::expect_ok(
        "Interface::assoc() infers generic targets from every expected-type position",
        "struct Pair<T> { pub a: T, pub b: T }\nextend<T: Default> Pair<T> as Default {\n  fn default() Pair<T> { return Pair::<T> { a: T::default(), b: T::default() }; }\n}\nstruct Holder { pub p: Pair<i32> }\nfn ret_pos() Pair<i32> { return Default::default(); }\nfn take(p: Pair<i32>) i32 { return p.a; }\nfn main() i32 {\n  let ann: Pair<i32> = Default::default();\n  let x = take(Default::default());\n  let mut v = Vector::<Pair<i32>>::new();\n  v.push(Default::default());\n  let h = Holder { p: Default::default() };\n  return ret_pos().b + ann.a + x + h.p.a + v.len() as i32 - 1;\n}\n",
    );
    h::expect_err_msg(
        "Interface::assoc() with no expected type is uninferable",
        "struct Pair<T> { pub a: T, pub b: T }\nextend<T: Default> Pair<T> as Default {\n  fn default() Pair<T> { return Pair::<T> { a: T::default(), b: T::default() }; }\n}\nfn main() i32 { let x = Default::default(); return 0; }\n",
        "cannot infer the implementing type",
    );
}

@test
fn labeled_loops() {
    h::expect_ok(
        "labels + loop expression typecheck",
        "fn main() i32 {\n  'a: for i in 0..3 { for j in 0..3 { if j > i { continue 'a; } if i * j == 2 { break 'a; } } }\n  let v = loop { break 5; };\n  return v;\n}\n",
    );
    h::expect_err_msg("break outside a loop", "fn main() i32 { break; return 0; }\n", "outside of a loop");
    h::expect_err_msg(
        "unknown label",
        "fn main() i32 { 'a: for i in 0..3 { break 'b; } return 0; }\n",
        "no enclosing loop is labeled",
    );
    h::expect_err_msg(
        "value break needs a loop expression",
        "fn main() i32 { while true { break 5; } return 0; }\n",
        "can only carry a value inside a 'loop' expression",
    );
    h::expect_err_msg(
        "bare break mixed into a value loop",
        "fn main() i32 { let v = loop { break 1; break; }; return v; }\n",
        "must carry a value",
    );
    h::expect_err_msg(
        "break values must agree",
        "fn main() i32 { let mut i = 0; let v = loop { i += 1; if i == 1 { break \"s\"; } break 1; }; return 0; }\n",
        "mismatched types: expected 'str', found 'i32'",
    );
    h::expect_err_msg(
        "a closure body cannot break an outer loop",
        "fn main() i32 { for i in 0..3 { let f = fn() { break; }; f(); } return 0; }\n",
        "outside of a loop",
    );
}

@test
fn question_error_conversion() {
    h::expect_ok(
        "? converts through From",
        "struct IoErr { pub code: i32 }\nstruct AppErr { pub code: i32 }\nextend AppErr as From<IoErr> { fn from(value: IoErr) AppErr { return AppErr { code: value.code }; } }\nfn io() Result<i32, IoErr> { return Result::<i32, IoErr>::Ok(1); }\nfn run() Result<i32, AppErr> { let v = io()?; return Result::<i32, AppErr>::Ok(v); }\nfn main() i32 { return 0; }\n",
    );
    h::expect_err_msg(
        "? without a From conversion still mismatches",
        "struct IoErr { pub code: i32 }\nstruct AppErr { pub code: i32 }\nfn io() Result<i32, IoErr> { return Result::<i32, IoErr>::Ok(1); }\nfn run() Result<i32, AppErr> { let v = io()?; return Result::<i32, AppErr>::Ok(v); }\nfn main() i32 { return 0; }\n",
        "does not match the function's error type",
    );
}

@test
fn static_mut() {
    h::expect_ok(
        "static mut is assignable and borrowable inside unsafe",
        "static mut counter: i32 = 10;\nfn bump() { unsafe counter += 5; }\nfn main() i32 { unsafe { counter = counter + 1; bump(); let r = &mut counter; *r += 1; return counter; } }\n",
    );
    // Unsynchronised shared mutable state that no `launch` has to capture, so the `Send`/`Sync` check on a
    // task never sees it: the only defence is making every access say so.
    h::expect_err_msg(
        "reading a static mut requires unsafe",
        "static mut counter: i32 = 10;\nfn main() i32 { return counter; }\n",
        "accessing a 'static mut' requires an 'unsafe' block",
    );
    h::expect_err_msg(
        "writing a static mut requires unsafe",
        "static mut counter: i32 = 10;\nfn main() i32 { counter = 1; return 0; }\n",
        "accessing a 'static mut' requires an 'unsafe' block",
    );
    h::expect_err_msg(
        "a const is not assignable",
        "const K: i32 = 5;\nfn main() i32 { K = 6; return 0; }\n",
        "cannot assign",
    );
    h::expect_err_msg(
        "static requires mut",
        "static counter: i32 = 0;\nfn main() i32 { return 0; }\n",
        "expected 'mut' after 'static'",
    );
    h::expect_err_msg(
        "static mut rejects owning types",
        "static mut v: Vector<i32> = Vector::<i32>::new();\nfn main() i32 { return 0; }\n",
        "cannot hold an owning",
    );
}

// A `fn` pointer is called without `unsafe`, so naming a function whose calls need it as a value needs it.
@test
fn unsafe_function_values() {
    let ext = "extern \"C\" { fn abs(x: i32) i32; @unsafe(safe) fn labs(x: i64) i64; }\nstruct T { pub f: fn(i32) i32 }\n";
    h::expect_err_msg(
        "an extern function as a value needs unsafe",
        format("{}const K: T = T {{ f: abs }};\nfn main() i32 {{ return (K.f)(0); }}\n", ext).as_str(),
        "naming an extern \"C\" function as a value requires an 'unsafe' block",
    );
    h::expect_ok(
        "with unsafe it is accepted",
        format("{}const K: T = T {{ f: unsafe abs }};\nfn main() i32 {{ return (K.f)(0); }}\n", ext).as_str(),
    );
    h::expect_ok(
        "a safe extern function needs none, nor does a call",
        format("{}fn main() i32 {{ let g: fn(i64) i64 = labs; return unsafe abs(g(0) as i32); }}\n", ext).as_str(),
    );
    let uns = "unsafe fn u<X>(x: X) X { return x; }\n";
    h::expect_err_msg(
        "an unsafe function as a value needs unsafe",
        format("{}fn main() i32 {{ let f: fn(i32) i32 = u::<i32>; return 0; }}\n", uns).as_str(),
        "naming an unsafe function as a value requires an 'unsafe' block",
    );
    h::expect_err_msg(
        "an unsafe method as a value needs unsafe",
        "struct S { pub v: i32 }\nextend S { pub unsafe fn peek(self: &S) i32 { return self.v; } }\nfn main() i32 { let f: fn(&S) i32 = S::peek; return 0; }\n",
        "naming an unsafe function as a value requires an 'unsafe' block",
    );
    h::expect_ok(
        "a turbofished call is no value",
        format("{}fn main() i32 {{ return unsafe u::<i32>(0); }}\n", uns).as_str(),
    );
}

// An interface whose contract the compiler cannot check: a raw pointer that must outlive the call, a lock
// the caller must already hold: has nowhere to say so unless the REQUIREMENT itself can be `unsafe`. The
// mark then rides through the bound: a generic caller has to make the same promise the concrete one does.
@test
fn unsafe_interface_methods() {
    h::expect_ok(
        "an unsafe requirement, implemented and called with the mark",
        "pub interface Raw { unsafe fn peek(self: &Self) i32; }\nstruct S { pub v: i32 }\nextend S as Raw { pub unsafe fn peek(self: &S) i32 { return self.v; } }\nfn main() i32 { let s = S { v: 0 }; return unsafe s.peek(); }\n",
    );
    h::expect_err_msg(
        "calling it unmarked is rejected",
        "pub interface Raw { unsafe fn peek(self: &Self) i32; }\nstruct S { pub v: i32 }\nextend S as Raw { pub unsafe fn peek(self: &S) i32 { return self.v; } }\nfn main() i32 { let s = S { v: 0 }; return s.peek(); }\n",
        "calling an unsafe function requires an 'unsafe' block",
    );
    // The point of putting it on the REQUIREMENT: dispatch through a bound carries it too.
    h::expect_err_msg(
        "dispatch through a bound carries the requirement",
        "pub interface Raw { unsafe fn peek(self: &Self) i32; }\nfn through<T: Raw>(t: &T) i32 { return t.peek(); }\nfn main() i32 { return 0; }\n",
        "calling an unsafe function requires an 'unsafe' block",
    );
    h::expect_ok(
        "unsafe const fn is accepted in an interface",
        "pub interface Raw { unsafe const fn tag() i32; }\nstruct S { pub v: i32 }\nextend S as Raw { pub unsafe const fn tag() i32 { return 0; } }\nfn main() i32 { return unsafe S::tag(); }\n",
    );
    h::expect_err_msg(
        "unsafe must still introduce a fn in an interface",
        "pub interface Raw { unsafe type X; }\nfn main() i32 { return 0; }\n",
        "expected 'fn' or 'const fn' after 'unsafe' in an interface",
    );
}

// An interface method's `const`/`unsafe` are part of the requirement. The direction that matters is an
// implementation MORE unsafe than its declaration: a caller through the bound sees the safe declaration,
// promises nothing, and lands in an unsafe body: the mark laundered away by the interface.
@test
fn interface_method_qualifiers() {
    h::expect_err_msg(
        "a safe requirement cannot launder an unsafe implementation",
        "pub interface Get { fn get(self: &Self) i32; }\nstruct Ptr { pub p: *mut i32 }\nextend Ptr as Get { pub unsafe fn get(self: &Ptr) i32 { return unsafe self.p[0]; } }\nfn main() i32 { return 0; }\n",
        "is not declared 'unsafe fn' by this interface",
    );
    h::expect_err_msg(
        "an unsafe requirement is not met by a safe implementation",
        "pub interface Raw { unsafe fn peek(self: &Self) i32; }\nstruct S { pub v: i32 }\nextend S as Raw { pub fn peek(self: &S) i32 { return self.v; } }\nfn main() i32 { return 0; }\n",
        "is declared 'unsafe fn' by this interface",
    );
    h::expect_err_msg(
        "a const requirement is not met by a non-const implementation",
        "pub interface Zero { const fn zero() Self; }\nstruct P { pub v: i32 }\nextend P as Zero { pub fn zero() P { return P { v: 0 }; } }\nfn main() i32 { return 0; }\n",
        "is declared 'const fn' by this interface",
    );
    // `const` only has to be strong ENOUGH: `std` leans on this everywhere (`Array as Default` is const
    // where `Default` is not), so a more capable implementation must stay legal.
    h::expect_ok(
        "a const implementation of a plain requirement stays legal",
        "pub interface Zero { fn zero() Self; }\nstruct P { pub v: i32 }\nextend P as Zero { pub const fn zero() P { return P { v: 0 }; } }\nfn main() i32 { return P::zero().v; }\n",
    );
}

// `Send` and `Sync` are the only two conformances nothing verifies: every other interface is checked against
// its requirements, while these are DERIVED from the fields and a hand-written one overrides that derivation.
// So the assertion carries `unsafe`, which puts every override in the tree one grep from an audit.
@test
fn marker_conformance_requires_unsafe() {
    h::expect_err_msg(
        "asserting Send needs unsafe extend",
        "struct S { pub p: *mut i32 }\nextend S as Send {}\nfn main() i32 { return 0; }\n",
        "asserting 'Send' requires 'unsafe extend'",
    );
    h::expect_err_msg(
        "asserting Sync needs unsafe extend",
        "struct S { pub p: *mut i32 }\nextend S as Sync {}\nfn main() i32 { return 0; }\n",
        "asserting 'Sync' requires 'unsafe extend'",
    );
    h::expect_ok(
        "a marked assertion is accepted, and takes effect",
        "struct S { pub p: *mut i32 }\nunsafe extend S as Send {}\nfn takes<T: Send>(_v: &T) {}\nfn main() i32 { let s = S { p: null }; takes(&s); return 0; }\n",
    );
    // Only the two markers: an ordinary conformance is checked, so it needs no vouching.
    h::expect_ok(
        "an ordinary conformance is unaffected",
        "interface Greet { fn hi(self: &Self) i32; }\nstruct S { pub v: i32 }\nextend S as Greet { fn hi(self: &S) i32 { return self.v; } }\nfn main() i32 { let s = S { v: 0 }; return s.hi(); }\n",
    );
}

// `UnsafeCell` hands out a `*mut T` from a SHARED borrow, so sharing one across threads is the definition of
// a data race. A structural walk that read through the cell to its payload would grant `Sync` for free,
// making every interior-mutable type shareable by accident: including ones with no synchronisation at
// all. Now the cell stops the walk, and a type built on one has to say what makes it safe.
@test
fn unsafe_cell_is_not_sync() {
    h::expect_err_msg(
        "a struct holding an UnsafeCell is not Sync",
        "struct Cell { pub c: UnsafeCell<i32> }\nfn shared<T: Sync>(_v: &T) {}\nfn main() i32 { let c = Cell { c: UnsafeCell::<i32>::new(0) }; shared(&c); return 0; }\n",
        "does not satisfy bound 'Sync'",
    );
    h::expect_ok(
        "asserting Sync over the cell is what makes it shareable",
        "struct Cell { pub c: UnsafeCell<i32> }\nunsafe extend Cell as Sync {}\nfn shared<T: Sync>(_v: &T) {}\nfn main() i32 { let c = Cell { c: UnsafeCell::<i32>::new(0) }; shared(&c); return 0; }\n",
    );
}

// Immutable never becomes mutable: neither an immutable reference nor a `*const` pointer casts to `*mut`,
// so `as_ptr()` of a shared borrow cannot be written through. A `*mut` comes from `&mut` (`as_mut_ptr`) or an
// `UnsafeCell`, and a struct literal zero-fills an omitted cell of a zero-valid type.
@test
fn const_pointers_never_become_mut() {
    h::expect_err_msg(
        "a *const pointer cast to *mut",
        "fn main() i32 { let x: i32 = 1; let p = &x as *const i32; let q = p as *mut i32; return unsafe *q; }\n",
        "cannot cast a '*const' pointer to a '*mut' pointer",
    );
    h::expect_err_msg(
        "a *const pointer through a number to *mut",
        "fn main() i32 { let x: i32 = 1; let a = (&x as *const i32) as usize; let q = a as *mut i32; return unsafe *q; }\n",
        "cannot cast a number to a '*mut' pointer",
    );
    h::expect_err_msg(
        "a shared vector's buffer cast to *mut",
        "fn bump(v: &Vector<i32>) { let p = v.as_ptr() as *mut i32; unsafe *p = 1; }\nfn main() i32 { let mut v = Vector::<i32>::new(); v.push(0); bump(&v); return v[0]; }\n",
        "cannot cast a '*const' pointer to a '*mut' pointer",
    );
    h::expect_ok(
        "an exclusive vector's buffer, a cell's value and a zero-filled cell",
        "struct S { c: UnsafeCell<u64>, n: u32 }\nfn bump(v: &mut Vector<i32>) { let p = v.as_mut_ptr(); unsafe *p = 1; }\nfn main() i32 { let mut v = Vector::<i32>::new(); v.push(0); bump(&mut v); let s = S { n: 2 }; unsafe *s.c.get() = 3; return v[0] + (unsafe *s.c.get()) as i32 + s.n as i32 - 6; }\n",
    );
}

fn const_pointers_never_become_mut_cases(b: &mut h::ExitBatch) {
    // The program imports std::mem::ptr, which the in-process compile does not load: a build.
    b.add(
        "the explicit conversion",
        "import std::mem::ptr;\nfn main() i32 { let mut x: i32 = 1; let p = &x as *const i32; let q = ptr::cast_mut(p); let r = ptr::cast_const(q); let w = ptr::from_addr_mut::<i32>((&mut x as *mut i32) as usize); unsafe *w = 2; return unsafe *r - 2; }\n",
        0,
    );
}

// A `bool`, an enum, a slice view or a struct with an invariant holds only its values: a union read of one
// needs `unsafe`, and an integer becomes an enum only when it is one of its discriminants (consecutive
// ones: a range test; others: each value).
@test
fn bools_and_enums_hold_only_their_values() {
    h::expect_err_msg(
        "a union field read as a bool",
        "union U { b: bool, n: u8 }\nfn main() i32 { let u = U { n: 2 }; return u.b as i32; }\n",
        "reading a union field of type 'bool' requires an 'unsafe' block",
    );
    h::expect_ok(
        "the read inside unsafe",
        "union U { b: bool, n: u8 }\nfn main() i32 { let u = U { n: 1 }; return unsafe (u.b) as i32 - 1; }\n",
    );
    h::expect_err_msg(
        "a union field read as a struct with an invariant",
        "struct S invariant self.i < 4 { i: usize }\nunion U { a: usize, b: S }\nfn at(s: S) usize { return s.i; }\nfn main() i32 { let u = U { a: 9 }; return at(u.b) as i32; }\n",
        "reading a union field of type 'S' requires an 'unsafe' block",
    );
    h::expect_err_msg(
        "a union field read as a slice view",
        "struct Two { a: usize, b: usize }\nunion U { t: Two, s: []'static u8 }\nfn main() i32 { let u = U { t: Two { a: 16, b: 1 } }; let v = u.s; return v.len() as i32; }\n",
        "reading a union field of type 'Slice<u8>' requires an 'unsafe' block",
    );
}

fn bools_and_enums_hold_only_their_values_cases(b: &mut h::ExitBatch) {
    b.add(
        "valid discriminants cast to enums",
        "enum Color { Red, Green, Blue }\nenum Gap { A = 1, B = 5 }\nfn main(args: Vector<str>) i32 {\n    let n = args.len() as i32;\n    let g = (n * 5) as Gap;\n    let c = (n + 1) as Color;\n    return switch c { Red => 0, Green => 1, Blue => 2 } + switch g { A => 10, B => 20 } - 22;\n}\n",
        0,
    );
    b.add_trap(
        "an integer that is no discriminant fails",
        "enum Color { Red, Green, Blue }\nenum Gap { A = 1, B = 5 }\nfn main(args: Vector<str>) i32 {\n    let n = args.len() as i32 + 1;\n    let g = (n * 5) as Gap;\n    let c = (n + 1) as Color;\n    return switch c { Red => 0, Green => 1, Blue => 2 } + switch g { A => 10, B => 20 } - 22;\n}\n",
        "assertion failed",
    );
}

@test
fn dyn_t() {
    h::expect_ok(
        "Box erase with a Default custom allocator",
        "interface A { fn a(self: &Self) i32; }\nstruct S { pub v: i32 }\nextend S as A { pub fn a(self: &S) i32 { return self.v; } }\nstruct Fwd { pub g: Global }\nextend Fwd as Default { pub fn default() Fwd { return Fwd { g: Global::default() }; } }\nextend Fwd as Allocator {\n  spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }\n  pub unsafe fn alloc(self: &mut Fwd, size: usize, align: usize) *mut void { return unsafe self.g.alloc(size, align); }\n  pub unsafe fn realloc(self: &mut Fwd, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void { return unsafe self.g.realloc(ptr, old_size, new_size, align); }\n  pub unsafe fn dealloc(self: &mut Fwd, ptr: *mut void, size: usize, align: usize) { unsafe self.g.dealloc(ptr, size, align); }\n}\nfn main() i32 { let b = Box::<S, Fwd>::new_in(Fwd::default(), S { v: 2 }); let d: Box<dyn A> = b; let n = d.a(); d.free(); return n; }\n",
    );
    h::expect_err_msg(
        "Box erase requires a Default allocator",
        "interface A { fn a(self: &Self) i32; }\nstruct S { pub v: i32 }\nextend S as A { pub fn a(self: &S) i32 { return self.v; } }\nstruct NoDef { pub g: Global }\nextend NoDef as Allocator {\n  spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }\n  pub unsafe fn alloc(self: &mut NoDef, size: usize, align: usize) *mut void { return unsafe self.g.alloc(size, align); }\n  pub unsafe fn realloc(self: &mut NoDef, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void { return unsafe self.g.realloc(ptr, old_size, new_size, align); }\n  pub unsafe fn dealloc(self: &mut NoDef, ptr: *mut void, size: usize, align: usize) { unsafe self.g.dealloc(ptr, size, align); }\n}\nfn main() i32 { let b = Box::<S, NoDef>::new_in(NoDef { g: Global::default() }, S { v: 2 }); let d: Box<dyn A> = b; d.free(); return 0; }\n",
        "must implement 'Default'",
    );
    h::expect_ok(
        "dyn_cast to the concrete type",
        "interface A { fn a(self: &Self) i32; }\nstruct S { pub v: i32 }\nextend S as A { pub fn a(self: &S) i32 { return 1; } }\nfn f(x: &dyn A) i32 { return switch dyn_cast::<S>(x) { Some(s) => s.v, None => -1, }; }\nfn main() i32 { let s = S { v: 3 }; return f(&s); }\n",
    );
    h::expect_err_msg(
        "dyn_cast rejects non-dyn values",
        "fn main() i32 { let x = dyn_cast::<i32>(0); return 0; }\n",
        "dyn_cast expects",
    );
    // Superinterface hierarchy: inherited dispatch, upcasts, bound satisfaction, name collisions.
    h::expect_ok(
        "dyn superinterface dispatch + upcast",
        "interface A { fn a(self: &Self) i32; }\ninterface B: A { fn b(self: &Self) i32; }\nstruct S { pub v: i32 }\nextend S as A { pub fn a(self: &S) i32 { return 1; } }\nextend S as B { pub fn b(self: &S) i32 { return self.v; } }\nfn f(x: &dyn B) i32 { let up: &dyn A = x; return x.a() + x.b() + up.a(); }\nfn main() i32 { let s = S { v: 2 }; return f(&s); }\n",
    );
    h::expect_err_msg(
        "downcast direction is rejected",
        "interface A { fn a(self: &Self) i32; }\ninterface B: A { fn b(self: &Self) i32; }\nstruct S { pub v: i32 }\nextend S as A { pub fn a(self: &S) i32 { return 1; } }\nextend S as B { pub fn b(self: &S) i32 { return self.v; } }\nfn main() i32 { let s = S { v: 2 }; let a: &dyn A = &s; let b: &dyn B = a; return b.b(); }\n",
        "mismatched types: expected '&dyn B', found '&dyn A'",
    );
    h::expect_err_msg(
        "a superinterface hierarchy past the vtable limit is not dyn-compatible",
        "interface I0 { fn m0(self: &Self) i32; }\ninterface I1 { fn m1(self: &Self) i32; }\ninterface I2 { fn m2(self: &Self) i32; }\ninterface I3 { fn m3(self: &Self) i32; }\ninterface I4 { fn m4(self: &Self) i32; }\ninterface I5 { fn m5(self: &Self) i32; }\ninterface I6 { fn m6(self: &Self) i32; }\ninterface I7 { fn m7(self: &Self) i32; }\ninterface I8: I0 + I1 + I2 + I3 + I4 + I5 + I6 + I7 { fn m8(self: &Self) i32; }\nfn use8(x: &dyn I8) i32 { return x.m8(); }\n",
        "more than 8 interfaces",
    );
    h::expect_err_msg(
        "method name collision across the hierarchy is not dyn-compatible",
        "interface A { fn go(self: &Self) i32; }\ninterface B: A { fn go(self: &Self) i32; }\nstruct S { pub v: i32 }\nextend S as A { pub fn go(self: &S) i32 { return 1; } }\nfn main() i32 { let s = S { v: 2 }; let b: &dyn B = &s; return b.go(); }\n",
        "share a name",
    );
    h::expect_ok(
        "dyn coercion + vtable dispatch",
        "interface Shape { fn area(self: &Self) f64; fn scale(self: &mut Self, k: f64); fn tag(self: &Self) i32 { return 7; } }\nstruct Circle { pub r: f64 }\nextend Circle as Shape {\n  pub fn area(self: &Circle) f64 { return self.r; }\n  pub fn scale(self: &mut Circle, k: f64) { self.r = k; }\n}\nfn total(a: &dyn Shape) f64 { return a.area(); }\nfn main() i32 { let c = Circle { r: 1.0 }; let d: &dyn Shape = &c; let t = total(&c) + d.area() + d.tag() as f64; return 0; }\n",
    );
    h::expect_ok(
        "&mut dyn allows &mut self methods",
        "interface Shape { fn area(self: &Self) f64; fn scale(self: &mut Self, k: f64); fn tag(self: &Self) i32 { return 7; } }\nstruct Circle { pub r: f64 }\nextend Circle as Shape {\n  pub fn area(self: &Circle) f64 { return self.r; }\n  pub fn scale(self: &mut Circle, k: f64) { self.r = k; }\n}\nfn main() i32 { let mut c = Circle { r: 1.0 }; let m: &mut dyn Shape = &mut c; m.scale(2.0); return 0; }\n",
    );
    h::expect_ok(
        "&mut dyn weakens to &dyn",
        "interface Shape { fn area(self: &Self) f64; fn scale(self: &mut Self, k: f64); fn tag(self: &Self) i32 { return 7; } }\nstruct Circle { pub r: f64 }\nextend Circle as Shape {\n  pub fn area(self: &Circle) f64 { return self.r; }\n  pub fn scale(self: &mut Circle, k: f64) { self.r = k; }\n}\nfn view(a: &dyn Shape) f64 { return a.area(); }\nfn main() i32 { let mut c = Circle { r: 1.0 }; let m: &mut dyn Shape = &mut c; return view(m) as i32; }\n",
    );
    h::expect_err_msg(
        "&mut self method through &dyn",
        "interface Shape { fn area(self: &Self) f64; fn scale(self: &mut Self, k: f64); fn tag(self: &Self) i32 { return 7; } }\nstruct Circle { pub r: f64 }\nextend Circle as Shape {\n  pub fn area(self: &Circle) f64 { return self.r; }\n  pub fn scale(self: &mut Circle, k: f64) { self.r = k; }\n}\nfn main() i32 { let c = Circle { r: 1.0 }; let d: &dyn Shape = &c; d.scale(2.0); return 0; }\n",
        "cannot call a '&mut self' method through '&dyn'",
    );
    h::expect_err_msg(
        "bare interface is not a type",
        "interface Shape { fn area(self: &Self) f64; fn scale(self: &mut Self, k: f64); fn tag(self: &Self) i32 { return 7; } }\nstruct Circle { pub r: f64 }\nextend Circle as Shape {\n  pub fn area(self: &Circle) f64 { return self.r; }\n  pub fn scale(self: &mut Circle, k: f64) { self.r = k; }\n}\nfn main() i32 { let c = Circle { r: 1.0 }; let w: Shape = c; return 0; }\n",
        "an interface is not a type",
    );
    h::expect_err_msg(
        "erasing a non-conforming type",
        "interface Shape { fn area(self: &Self) f64; fn scale(self: &mut Self, k: f64); fn tag(self: &Self) i32 { return 7; } }\nstruct Circle { pub r: f64 }\nextend Circle as Shape {\n  pub fn area(self: &Circle) f64 { return self.r; }\n  pub fn scale(self: &mut Circle, k: f64) { self.r = k; }\n}\nstruct Plain { pub x: i32 }\nfn main() i32 { let p = Plain { x: 1 }; let d: &dyn Shape = &p; return 0; }\n",
        "mismatched types: expected '&dyn Shape', found '&Plain'",
    );
    h::expect_err_msg(
        "&mut dyn needs a &mut source",
        "interface Shape { fn area(self: &Self) f64; fn scale(self: &mut Self, k: f64); fn tag(self: &Self) i32 { return 7; } }\nstruct Circle { pub r: f64 }\nextend Circle as Shape {\n  pub fn area(self: &Circle) f64 { return self.r; }\n  pub fn scale(self: &mut Circle, k: f64) { self.r = k; }\n}\nfn main() i32 { let c = Circle { r: 1.0 }; let m: &mut dyn Shape = &c; return 0; }\n",
        "mismatched types: expected '&mut dyn Shape', found '&Circle'",
    );
    h::expect_err_msg(
        "Self outside the receiver is not dyn-compatible",
        "interface Cloney { fn duplicate(self: &Self) Self; }\nstruct S { pub v: i32 }\nextend S as Cloney { pub fn duplicate(self: &S) S { return S { v: self.v }; } }\nfn main() i32 { let s = S { v: 1 }; let d: &dyn Cloney = &s; return 0; }\n",
        "not dyn-compatible",
    );
    h::expect_err_msg(
        "by-value self is not dyn-compatible",
        "interface Sink { fn consume(self: Self) i32; }\nstruct S { pub v: i32 }\nextend S as Sink { pub fn consume(self: S) i32 { return self.v; } }\nfn main() i32 { let s = S { v: 1 }; let d: &dyn Sink = &s; return 0; }\n",
        "not dyn-compatible",
    );
    h::expect_err_msg(
        "a generic dyn interface needs its type arguments",
        "interface Producer<T> { fn make(self: &Self) i32; }\nstruct S { pub v: i32 }\nfn f(d: &dyn Producer) i32 { return 0; }\nfn main() i32 { return 0; }\n",
        "type argument",
    );
    h::expect_ok(
        "dyn over an instantiated generic interface",
        "interface Producer<T> { fn make(self: &Self) T; }\nstruct S { pub v: i32 }\nextend S as Producer<i32> { pub fn make(self: &S) i32 { return self.v; } }\nfn f(d: &dyn Producer<i32>) i32 { return d.make(); }\nfn main() i32 { let s = S { v: 41 }; return f(&s) + 1; }\n",
    );
    h::expect_err_msg(
        "erasing a generic type parameter",
        "interface Shape { fn area(self: &Self) f64; fn scale(self: &mut Self, k: f64); fn tag(self: &Self) i32 { return 7; } }\nstruct Circle { pub r: f64 }\nextend Circle as Shape {\n  pub fn area(self: &Circle) f64 { return self.r; }\n  pub fn scale(self: &mut Circle, k: f64) { self.r = k; }\n}\nfn f<T: Shape>(x: &T) f64 { let d: &dyn Shape = x; return d.area(); }\nfn main() i32 { let c = Circle { r: 1.0 }; return f(&c) as i32; }\n",
        "cannot erase a generic type parameter",
    );
    h::expect_ok(
        "Box<dyn> erasure, dispatch, reborrow, explicit free",
        "interface Shape { fn area(self: &Self) f64; fn scale(self: &mut Self, k: f64); fn tag(self: &Self) i32 { return 7; } }\nstruct Circle { pub r: f64 }\nextend Circle as Shape {\n  pub fn area(self: &Circle) f64 { return self.r; }\n  pub fn scale(self: &mut Circle, k: f64) { self.r = k; }\n}\nfn view(a: &dyn Shape) f64 { return a.area(); }\nfn main() i32 { let mut b: Box<dyn Shape> = Box::<Circle>::new(Circle { r: 1.0 });\n  b.scale(2.0); let v = view(&b); b.free(); return v as i32; }\n",
    );
    h::expect_err_msg(
        "use after freeing an owned dyn",
        "interface Shape { fn area(self: &Self) f64; fn scale(self: &mut Self, k: f64); fn tag(self: &Self) i32 { return 7; } }\nstruct Circle { pub r: f64 }\nextend Circle as Shape {\n  pub fn area(self: &Circle) f64 { return self.r; }\n  pub fn scale(self: &mut Circle, k: f64) { self.r = k; }\n}\nfn main() i32 { let mut b: Box<dyn Shape> = Box::<Circle>::new(Circle { r: 1.0 });\n  b.free(); return b.area() as i32; }\n",
        "use of moved value",
    );
    h::expect_err_msg(
        "&mut self through an immutable owned dyn binding",
        "interface Shape { fn area(self: &Self) f64; fn scale(self: &mut Self, k: f64); fn tag(self: &Self) i32 { return 7; } }\nstruct Circle { pub r: f64 }\nextend Circle as Shape {\n  pub fn area(self: &Circle) f64 { return self.r; }\n  pub fn scale(self: &mut Circle, k: f64) { self.r = k; }\n}\nfn main() i32 { let b: Box<dyn Shape> = Box::<Circle>::new(Circle { r: 1.0 });\n  b.scale(2.0); return 0; }\n",
        "cannot call a '&mut self' method on an immutable binding",
    );
    h::expect_err_msg(
        "bare dyn as a non-Box generic argument",
        "interface Shape { fn area(self: &Self) f64; fn scale(self: &mut Self, k: f64); fn tag(self: &Self) i32 { return 7; } }\nstruct Circle { pub r: f64 }\nextend Circle as Shape {\n  pub fn area(self: &Circle) f64 { return self.r; }\n  pub fn scale(self: &mut Circle, k: f64) { self.r = k; }\n}\nfn main() i32 { let v: Vector<dyn Shape> = Vector::<dyn Shape>::new(); return 0; }\n",
        "can only be the generic argument of 'Box'",
    );
    h::expect_ok(
        "dyn fn: named fn, borrowed closure, owned box; structural instance unification",
        "fn double_it(x: i32) i32 { return x * 2; }\nfn run(f: &dyn fn(i32) i32, x: i32) i32 { return f(x); }\nfn main() i32 {\n  let d: &dyn fn(i32) i32 = double_it;\n  let k = 3; let f = |x: i32| x + k;\n  let b: Box<dyn fn(i32) i32> = |x: i32| x + k;\n  let mut v: Vector<Box<dyn fn(i32) i32>> = Vector::<Box<dyn fn(i32) i32>>::new();\n  v.push(double_it);\n  return d(1) + run(&f, 2) + b(3); }\n",
    );
    h::expect_err_msg(
        "a capturing closure by value needs a borrow for &dyn fn",
        "fn take(f: &dyn fn(i32) i32) i32 { return f(1); }\nfn main() i32 { let k = 5; let f = |x: i32| x + k; return take(f); }\n",
        "must be borrowed",
    );
    h::expect_err_msg(
        "a runtime fn pointer cannot erase",
        "fn main() i32 { let p: fn(i32) i32 = |x: i32| x; let d: &dyn fn(i32) i32 = p; return 0; }\n",
        "wrap it in a closure",
    );
    h::expect_err_msg(
        "no &mut dyn fn flavor",
        "fn main() i32 { let k = 1; let f = |x: i32| x + k; let m: &mut dyn fn(i32) i32 = &f; return 0; }\n",
        "shared view",
    );
    h::expect_err_msg(
        "dyn fn signature mismatch",
        "fn main() i32 { let k = 1; let f = |x: i32| x + k; let w: &dyn fn(i32) bool = &f; return 0; }\n",
        "mismatched types",
    );
}

@test
fn array_literal_arity() {
    h::expect_ok("exact length", "fn main() i32 { let a: [u32; 3] = [1u32, 2u32, 3u32]; return a[0] as i32; }\n");
    h::expect_err_msg(
        "too many elements",
        "fn main() i32 { let a: [u32; 3] = [1u32, 2u32, 3u32, 4u32]; return a[0] as i32; }\n",
        "array literal has 4 elements but the expected type has length 3",
    );
    h::expect_err_msg(
        "too few elements",
        "fn main() i32 { let a: [u32; 3] = [1u32, 2u32]; return a[0] as i32; }\n",
        "array literal has 2 elements but the expected type has length 3",
    );
    h::expect_ok(
        "designated literal may underfill (sparse zero-fill)",
        "fn main() i32 { let a: [usize; 32] = [[0] = 7usize]; return a[0] as i32; }\n",
    );
    h::expect_err_msg(
        "designated literal must not exceed",
        "fn main() i32 { let a: [usize; 4] = [[7] = 1usize]; return a[0] as i32; }\n",
        "array literal has 8 elements but the expected type has length 4",
    );
    h::expect_ok(
        "struct field literal exact",
        "struct T { pub a: [u32; 2], }\nfn main() i32 { let t: T = T { a: [1u32, 2u32] }; return t.a[0] as i32; }\n",
    );
    h::expect_err_msg(
        "struct field literal excess",
        "struct T { pub a: [u32; 2], }\nfn main() i32 { let t: T = T { a: [1u32, 2u32, 3u32] }; return t.a[0] as i32; }\n",
        "array literal has 3 elements but the expected type has length 2",
    );
    h::expect_err_msg(
        "repeat count past the maximum array length",
        "fn main() i32 { let a = [0u8; 4294967296]; return 0; }\n",
        "exceeds the maximum array length",
    );
    h::expect_err_msg(
        "designated extent past the maximum array length",
        "fn main() i32 { let a = [[4294967296] = 1u8]; return 0; }\n",
        "array literal extent exceeds the maximum array length",
    );
}

@test
fn ref_pointer_coalescing() {
    // Implicit reference -> pointer, the five legal forms.
    h::expect_ok(
        "&mut T -> *mut T",
        "fn f(p: *mut i32) i32 { return unsafe *p; }\nfn main() i32 { let mut x = 1; return f(&mut x); }\n",
    );
    h::expect_ok("&T -> *T", "fn f(p: *i32) i32 { return unsafe *p; }\nfn main() i32 { let x = 1; return f(&x); }\n");
    h::expect_ok(
        "&T -> *const T",
        "fn f(p: *const i32) i32 { return unsafe *p; }\nfn main() i32 { let x = 1; return f(&x); }\n",
    );
    h::expect_ok(
        "&mut T -> *T",
        "fn f(p: *i32) i32 { return unsafe *p; }\nfn main() i32 { let mut x = 1; return f(&mut x); }\n",
    );
    h::expect_ok(
        "&mut T -> *const T",
        "fn f(p: *const i32) i32 { return unsafe *p; }\nfn main() i32 { let mut x = 1; return f(&mut x); }\n",
    );
    // A shared reference never coalesces to a mutable pointer.
    h::expect_err_msg(
        "&T -> *mut T rejected",
        "fn f(p: *mut i32) i32 { return unsafe *p; }\nfn main() i32 { let x = 1; return f(&x); }\n",
        "mismatched types: expected '*mut i32', found '&i32'",
    );
    // Pointer -> reference is never implicit.
    h::expect_err_msg(
        "*const T -> &T rejected",
        "fn f(r: &i32) i32 { return *r; }\nfn main() i32 { let x = 1; let p: *const i32 = &x; return f(p); }\n",
        "mismatched types: expected '&i32', found '*const i32'",
    );
    h::expect_err_msg(
        "*mut T -> &mut T rejected",
        "fn f(r: &mut i32) i32 { return *r; }\nfn main() i32 { let mut x = 1; let p: *mut i32 = &mut x; return f(p); }\n",
        "mismatched types: expected '&mut i32', found '*mut i32'",
    );
    h::expect_err_msg(
        "*T -> &T rejected",
        "fn f(r: &i32) i32 { return *r; }\nfn main() i32 { let mut x = 1; let p: *i32 = &mut x; return f(p); }\n",
        "mismatched types: expected '&i32', found '*const i32'",
    );
    // Pointer -> reference casts demand an unsafe context.
    h::expect_err_msg(
        "ptr as ref outside unsafe",
        "fn f(r: &i32) i32 { return *r; }\nfn main() i32 { let x = 1; let p: *const i32 = &x; return f(p as &i32); }\n",
        "casting a raw pointer to a reference requires 'unsafe'",
    );
    h::expect_ok(
        "ptr as ref inside unsafe",
        "fn f(r: &i32) i32 { return *r; }\nfn main() i32 { let x = 1; let p: *const i32 = &x; return f(unsafe (p as &i32)); }\n",
    );
    h::expect_ok(
        "*mut as &mut inside unsafe",
        "fn f(r: &mut i32) i32 { return *r; }\nfn main() i32 { let mut x = 1; let p: *mut i32 = &mut x; return f(unsafe (p as &mut i32)); }\n",
    );
}

@test
fn int_widening_matrix() {
    // The full 8x8 whole-number implicit-widening table, typed variables (literals adapt separately):
    // unsigned widens to any STRICTLY wider type of either signedness; signed widens only to strictly
    // wider signed; nothing narrows, nothing crosses signed -> unsigned, usize/isize never implicit.
    // All 18 allowed pairs in one program:
    h::expect_ok(
        "implicit integer widenings",
        "fn s0(v: i16) i16 { return v; }\nfn s1(v: i32) i32 { return v; }\nfn s2(v: i64) i64 { return v; }\nfn s3(v: i16) i16 { return v; }\nfn s4(v: u16) u16 { return v; }\nfn s5(v: i32) i32 { return v; }\nfn s6(v: u32) u32 { return v; }\nfn s7(v: i64) i64 { return v; }\nfn s8(v: u64) u64 { return v; }\nfn s9(v: i32) i32 { return v; }\nfn s10(v: i64) i64 { return v; }\nfn s11(v: i32) i32 { return v; }\nfn s12(v: u32) u32 { return v; }\nfn s13(v: i64) i64 { return v; }\nfn s14(v: u64) u64 { return v; }\nfn s15(v: i64) i64 { return v; }\nfn s16(v: i64) i64 { return v; }\nfn s17(v: u64) u64 { return v; }\nfn main() i32 {\n    let x0: i8 = 1;\n    let r0 = s0(x0);\n    let x1: i8 = 1;\n    let r1 = s1(x1);\n    let x2: i8 = 1;\n    let r2 = s2(x2);\n    let x3: u8 = 1;\n    let r3 = s3(x3);\n    let x4: u8 = 1;\n    let r4 = s4(x4);\n    let x5: u8 = 1;\n    let r5 = s5(x5);\n    let x6: u8 = 1;\n    let r6 = s6(x6);\n    let x7: u8 = 1;\n    let r7 = s7(x7);\n    let x8: u8 = 1;\n    let r8 = s8(x8);\n    let x9: i16 = 1;\n    let r9 = s9(x9);\n    let x10: i16 = 1;\n    let r10 = s10(x10);\n    let x11: u16 = 1;\n    let r11 = s11(x11);\n    let x12: u16 = 1;\n    let r12 = s12(x12);\n    let x13: u16 = 1;\n    let r13 = s13(x13);\n    let x14: u16 = 1;\n    let r14 = s14(x14);\n    let x15: i32 = 1;\n    let r15 = s15(x15);\n    let x16: u32 = 1;\n    let r16 = s16(x16);\n    let x17: u32 = 1;\n    let r17 = s17(x17);\n    return 0;\n}\n",
    );
    // And all 38 forbidden pairs, one mismatch diagnostic each:
    let c = h::compile(
        "fn s0(v: u8) u8 { return v; }\nfn s1(v: u16) u16 { return v; }\nfn s2(v: u32) u32 { return v; }\nfn s3(v: u64) u64 { return v; }\nfn s4(v: i8) i8 { return v; }\nfn s5(v: i8) i8 { return v; }\nfn s6(v: u8) u8 { return v; }\nfn s7(v: u16) u16 { return v; }\nfn s8(v: u32) u32 { return v; }\nfn s9(v: u64) u64 { return v; }\nfn s10(v: i8) i8 { return v; }\nfn s11(v: u8) u8 { return v; }\nfn s12(v: i16) i16 { return v; }\nfn s13(v: i8) i8 { return v; }\nfn s14(v: u8) u8 { return v; }\nfn s15(v: i16) i16 { return v; }\nfn s16(v: u16) u16 { return v; }\nfn s17(v: u32) u32 { return v; }\nfn s18(v: u64) u64 { return v; }\nfn s19(v: i8) i8 { return v; }\nfn s20(v: u8) u8 { return v; }\nfn s21(v: i16) i16 { return v; }\nfn s22(v: u16) u16 { return v; }\nfn s23(v: i32) i32 { return v; }\nfn s24(v: i8) i8 { return v; }\nfn s25(v: u8) u8 { return v; }\nfn s26(v: i16) i16 { return v; }\nfn s27(v: u16) u16 { return v; }\nfn s28(v: i32) i32 { return v; }\nfn s29(v: u32) u32 { return v; }\nfn s30(v: u64) u64 { return v; }\nfn s31(v: i8) i8 { return v; }\nfn s32(v: u8) u8 { return v; }\nfn s33(v: i16) i16 { return v; }\nfn s34(v: u16) u16 { return v; }\nfn s35(v: i32) i32 { return v; }\nfn s36(v: u32) u32 { return v; }\nfn s37(v: i64) i64 { return v; }\nfn main() i32 {\n    let x0: i8 = 1;\n    let r0 = s0(x0);\n    let x1: i8 = 1;\n    let r1 = s1(x1);\n    let x2: i8 = 1;\n    let r2 = s2(x2);\n    let x3: i8 = 1;\n    let r3 = s3(x3);\n    let x4: u8 = 1;\n    let r4 = s4(x4);\n    let x5: i16 = 1;\n    let r5 = s5(x5);\n    let x6: i16 = 1;\n    let r6 = s6(x6);\n    let x7: i16 = 1;\n    let r7 = s7(x7);\n    let x8: i16 = 1;\n    let r8 = s8(x8);\n    let x9: i16 = 1;\n    let r9 = s9(x9);\n    let x10: u16 = 1;\n    let r10 = s10(x10);\n    let x11: u16 = 1;\n    let r11 = s11(x11);\n    let x12: u16 = 1;\n    let r12 = s12(x12);\n    let x13: i32 = 1;\n    let r13 = s13(x13);\n    let x14: i32 = 1;\n    let r14 = s14(x14);\n    let x15: i32 = 1;\n    let r15 = s15(x15);\n    let x16: i32 = 1;\n    let r16 = s16(x16);\n    let x17: i32 = 1;\n    let r17 = s17(x17);\n    let x18: i32 = 1;\n    let r18 = s18(x18);\n    let x19: u32 = 1;\n    let r19 = s19(x19);\n    let x20: u32 = 1;\n    let r20 = s20(x20);\n    let x21: u32 = 1;\n    let r21 = s21(x21);\n    let x22: u32 = 1;\n    let r22 = s22(x22);\n    let x23: u32 = 1;\n    let r23 = s23(x23);\n    let x24: i64 = 1;\n    let r24 = s24(x24);\n    let x25: i64 = 1;\n    let r25 = s25(x25);\n    let x26: i64 = 1;\n    let r26 = s26(x26);\n    let x27: i64 = 1;\n    let r27 = s27(x27);\n    let x28: i64 = 1;\n    let r28 = s28(x28);\n    let x29: i64 = 1;\n    let r29 = s29(x29);\n    let x30: i64 = 1;\n    let r30 = s30(x30);\n    let x31: u64 = 1;\n    let r31 = s31(x31);\n    let x32: u64 = 1;\n    let r32 = s32(x32);\n    let x33: u64 = 1;\n    let r33 = s33(x33);\n    let x34: u64 = 1;\n    let r34 = s34(x34);\n    let x35: u64 = 1;\n    let r35 = s35(x35);\n    let x36: u64 = 1;\n    let r36 = s36(x36);\n    let x37: u64 = 1;\n    let r37 = s37(x37);\n    return 0;\n}\n",
        h::STAGE_TYPECHECK,
    );
    assert_eq(c.errors, 38 as usize);
    assert(c.msg_has("mismatched types: expected 'u8', found 'i8'"), "first widening mismatch");
}

@test
fn void_pointer_coalescing() {
    // The six implicit forms, one program.
    h::expect_ok(
        "implicit void-pointer coalescing",
        "fn mv(p: *mut void) i32 { return 1; }\nfn cv(p: *const void) i32 { return 1; }\nfn main() i32 {\n    let mut x = 1;\n    let pm: *mut i32 = &mut x;\n    let pc: *const i32 = &x;\n    let a = mv(&mut x);\n    let b = cv(&mut x);\n    let c = cv(&x);\n    let d = mv(pm);\n    let e = cv(pm);\n    let f = cv(pc);\n    return a + b + c + d + e + f - 6;\n}\n",
    );
    // Write-access gains and void -> typed reversals are never implicit (5 rejections).
    let c = h::compile(
        "fn mv(p: *mut void) i32 { return 1; }\nfn mt(p: *mut i32) i32 { return 1; }\nfn ct(p: *const i32) i32 { return 1; }\nfn main() i32 {\n    let mut x = 1;\n    let pc: *const i32 = &x;\n    let vm: *mut void = &mut x;\n    let vc: *const void = &x;\n    let a = mv(&x);\n    let b = mv(pc);\n    let c = mt(vm);\n    let d = ct(vc);\n    let e = ct(vm);\n    return a + b + c + d + e - 5;\n}\n",
        h::STAGE_TYPECHECK,
    );
    assert_eq(c.errors, 5 as usize);
    assert(c.msg_has("mismatched types: expected '*mut void', found '&i32'"), "first void pointer mismatch");
    // The reversals work as explicit casts (no unsafe needed for pointer -> pointer).
    h::expect_ok(
        "explicit void -> typed pointer casts",
        "fn mt(p: *mut i32) i32 { return unsafe *p; }\nfn ct(p: *const i32) i32 { return unsafe *p; }\nfn main() i32 {\n    let mut x = 1;\n    let vm: *mut void = &mut x;\n    let vc: *const void = &x;\n    return mt(vm as *mut i32) + ct(vc as *const i32) - 2;\n}\n",
    );
}

@test
fn unsafe_functions() {
    // Declaring and calling with a marker, in every position.
    h::expect_ok(
        "unsafe fn called with prefix",
        "unsafe fn raw(p: *const i32) i32 { return unsafe *p; }\nfn main() i32 { let x = 1; return unsafe raw(&x) - 1; }\n",
    );
    h::expect_ok(
        "pub unsafe fn",
        "pub unsafe fn raw(p: *const i32) i32 { return unsafe *p; }\nfn main() i32 { let x = 1; return unsafe raw(&x) - 1; }\n",
    );
    h::expect_ok(
        "unsafe method in extend",
        "struct T { pub v: i32, }\nextend T { pub unsafe fn peek(self: &T, p: *const i32) i32 { return unsafe *p + self.v; } }\nfn main() i32 { let x = 1; let t = T { v: 1 }; return unsafe t.peek(&x) - 2; }\n",
    );
    // Calls without a marker are rejected, direct and through a method.
    h::expect_err_msg(
        "unmarked call rejected",
        "unsafe fn raw(p: *const i32) i32 { return unsafe *p; }\nfn main() i32 { let x = 1; return raw(&x) - 1; }\n",
        "calling an unsafe function requires an 'unsafe' block",
    );
    h::expect_err_msg(
        "unmarked method call rejected",
        "struct T { pub v: i32, }\nextend T { pub unsafe fn peek(self: &T, p: *const i32) i32 { return unsafe *p + self.v; } }\nfn main() i32 { let x = 1; let t = T { v: 1 }; return t.peek(&x) - 2; }\n",
        "calling an unsafe function requires an 'unsafe' block",
    );
    // The body of an unsafe fn IS one unsafe context: inner operations need no markers.
    h::expect_ok(
        "unsafe fn body is an unsafe context",
        "unsafe fn raw(p: *const i32) i32 { return *p; }\nfn main() i32 { let x = 1; return unsafe raw(&x) - 1; }\n",
    );
    // `unsafe` at item scope introduces a function or an extend, nothing else.
    h::expect_err_msg(
        "unsafe struct rejected",
        "unsafe struct T { pub v: i32, }\nfn main() i32 { return 0; }\n",
        "expected 'fn', 'const fn' or 'extend' after 'unsafe' at item scope",
    );
}

@test
fn expected_type_reaches_branches() {
    // Literals in if/switch value branches adapt to the context type (no suffixes, no casts).
    h::expect_ok(
        "if-value literals adapt",
        "fn main() i32 { let f = true; let i: usize = if f { 1 } else { 2 }; return i as i32 - 1; }\n",
    );
    h::expect_ok(
        "else-if chain adapts",
        "fn main() i32 { let f = true; let k: u16 = if f { 10 } else if !f { 20 } else { 30 }; return k as i32 - 10; }\n",
    );
    h::expect_ok(
        "switch arms adapt (incl. negatives)",
        "fn main() i32 { let f = true; let j: i64 = switch f { true => -1, false => 7, }; return (j + 1) as i32; }\n",
    );
    h::expect_ok(
        "string literal branches reach *const char",
        "fn main() i32 { let f = true; let p: *const char = if f { \"a\" } else { \"b\" }; return (p as usize * 0) as i32; }\n",
    );
    // Range checking still applies at the adapted literal.
    h::expect_err_msg(
        "branch literal out of range",
        "fn main() i32 { let f = true; let x: u8 = if f { 300 } else { 1 }; return x as i32; }\n",
        "integer literal is out of range for 'u8'",
    );
    // Pinned (suffixed) literals never adapt.
    h::expect_err_msg(
        "pinned branch literal stays pinned",
        "fn main() i32 { let f = true; let i: usize = if f { 1i32 } else { 2i32 }; return i as i32; }\n",
        "mismatched types: expected 'usize', found 'i32'",
    );
}

@test
fn unsafe_const_fn() {
    // Both modifier orders parse (LL(1) chains); calls need `unsafe`, const folding still applies.
    h::expect_ok(
        "unsafe const fn, both orders, folds at compile time",
        "pub unsafe const fn double(x: i32) i32 {\n    return x * 2;\n}\n\npub const unsafe fn bump(x: i32) i32 {\n    return x + 1;\n}\n\nconst D: i32 = unsafe double(21);\n\nstatic_assert(unsafe bump(41) == 42);\n\nfn main() i32 {\n    return (unsafe double(2)) + (unsafe bump(3)) - 8 + D - 42;\n}\n",
    );
    h::expect_err_msg(
        "unsafe const fn call requires an unsafe context",
        "unsafe const fn f(x: i32) i32 {\n    return x;\n}\n\nfn main() i32 {\n    return f(1) - 1;\n}\n",
        "calling an unsafe function",
    );
    h::expect_err_msg(
        "unsafe at item scope must introduce a fn or an extend",
        "unsafe struct S {\n    pub x: i32,\n}\n",
        "expected 'fn', 'const fn' or 'extend' after 'unsafe'",
    );
    h::expect_err_msg(
        "const unsafe must introduce a fn",
        "const unsafe X: i32 = 1;\n",
        "expected 'fn' after 'const unsafe'",
    );
}

@test
fn unsafe_fn_body_is_unsafe_context() {
    // inside an `unsafe fn`, raw-pointer work needs no per-statement markers...
    h::expect_ok(
        "unsafe fn body needs no inner markers",
        "unsafe fn read(p: *const i32) i32 {\n    return *p + p[0];\n}\n\nfn main() i32 {\n    let x = 21;\n    return (unsafe read(&x)) - 42;\n}\n",
    );
    // ...and calling other unsafe/extern fns inside one is marker-free too.
    h::expect_ok(
        "unsafe fn may call unsafe fns bare",
        "unsafe fn a(p: *const i32) i32 {\n    return *p;\n}\n\nunsafe fn b(p: *const i32) i32 {\n    return a(p);\n}\n\nfn main() i32 {\n    let x = 1;\n    return (unsafe b(&x)) - 1;\n}\n",
    );
    // A normal fn still requires the markers.
    h::expect_err_msg(
        "safe fn still needs unsafe for raw deref",
        "fn read(p: *const i32) i32 {\n    return *p;\n}\n\nfn main() i32 {\n    let x = 1;\n    return read(&x) - 1;\n}\n",
        "unsafe",
    );
}

@test
fn reference_comparison_by_value() {
    // References compare by VALUE (deref), raw pointers by ADDRESS.
    h::expect_ok(
        "scalar refs compare by value, pointers by address",
        "fn main() i32 {\n    let a: i32 = 5;\n    let b: i32 = 5;\n    let mut r = 0;\n    if &a == &b { r = r + 1; }\n    if &a < &b { r = r + 100; }\n    let pa: *const i32 = &a;\n    let pb: *const i32 = &b;\n    if pa == pb { r = r + 1000; }\n    if r != 1 { return 1; }\n    return 0;\n}\n",
    );
    h::expect_ok(
        "struct refs still compare by value via Eq",
        "struct P { pub x: i32, }\nextend P as Eq { pub fn eq(self: &P, other: &P) bool { return self.x == other.x; } }\nfn main() i32 {\n    let p1 = P { x: 7 };\n    let p2 = P { x: 7 };\n    if &p1 == &p2 { return 0; }\n    return 1;\n}\n",
    );
    h::expect_ok(
        "byte via str index compares by value",
        "fn main() i32 {\n    let s: str = \"ab\";\n    if s[0] == b\'a\' { return 0; }\n    return 1;\n}\n",
    );
    // One side by address, the other by value: rejected instead of silently picking a side.
    h::expect_err_msg(
        "raw pointer vs reference comparison is rejected",
        "fn main() i32 {\n    let mut a: i32 = 5;\n    let p: *mut i32 = &mut a;\n    if p == &mut a { return 1; }\n    return 0;\n}\n",
        "cannot compare a raw pointer with a reference",
    );
    h::expect_err_msg(
        "reference vs raw pointer comparison is rejected",
        "fn main() i32 {\n    let mut a: i32 = 5;\n    let p: *mut i32 = &mut a;\n    if &mut a == p { return 1; }\n    return 0;\n}\n",
        "cannot compare a raw pointer with a reference",
    );
    h::expect_ok(
        "casting the reference restores the address comparison",
        "fn main() i32 {\n    let mut a: i32 = 5;\n    let p: *mut i32 = &mut a;\n    if p == (&mut a) as *mut i32 { return 0; }\n    return 1;\n}\n",
    );
}

// Memory-safety holes closed by the five local fixes (bug3/4/5/11/12 in test.spc). Each was a
// program that compiled with zero `unsafe` yet corrupted memory; each now fails to typecheck.
@test
fn safety_holes_closed() {
    // bug5: moving a Free value out of a dereference in safe code would double-free.
    h::expect_err_msg(
        "deref-copy of a &Free value is rejected",
        "fn main() i32 {\n    let b = Box::<i32>::new(7);\n    let r = &b;\n    let stolen = *r;\n    return *stolen.get() + *b.get();\n}\n",
        "cannot move a Free value out of a dereference",
    );
    // bug11: reading a reference-typed union field forges a reference from bytes.
    h::expect_err_msg(
        "reference-typed union field read requires unsafe",
        "union U<'a> { pub i: i64, pub r: &'a i32 }\nfn main() i32 {\n    let mut u = U { i: 0 };\n    u.i = 4919;\n    let p = u.r;\n    return *p;\n}\n",
        "accessing a reference-typed field of a union requires an 'unsafe' block",
    );
    // A raw *pointer* union field stays free (its deref is already gated separately).
    h::expect_ok(
        "raw-pointer union field read stays safe",
        "union U { pub i: i64, pub p: *const i32 }\nfn main() i32 {\n    let u = U { i: 0 };\n    let q = u.p;\n    if q == null { return 0; }\n    return 1;\n}\n",
    );
    // bug3: a method returning &T on a TEMPORARY receiver borrows into a value that will not
    // outlive the borrow (today: leaked to keep it alive); rejected; a named receiver is fine.
    h::expect_err_msg(
        "borrowing into a temporary receiver is rejected",
        "fn mk() Vector<i32> {\n    let mut v = Vector::<i32>::new();\n    v.push(9);\n    return v;\n}\nfn main() i32 {\n    let r = mk().at(0);\n    return *r;\n}\n",
        "cannot borrow into a temporary value",
    );
    h::expect_ok(
        "a value-returning method on a temporary stays fine",
        "fn mk() Vector<i32> {\n    let mut v = Vector::<i32>::new();\n    v.push(9);\n    return v;\n}\nfn main() i32 {\n    return mk().len() as i32;\n}\n",
    );
    h::expect_ok(
        "borrowing through a named binding stays fine",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(9);\n    let r = v.at(0);\n    return *r;\n}\n",
    );
}

// DROPPED (needs AST/codegen inspection): computed_scalar_types, computed_pointer_types,
// computed_reference_type, literal_types, inferred_let_types, str_member_types.

// A method named without a call has no value form: comparing `a.m != b.m` must not compile.
@test
fn method_name_is_not_a_value() {
    h::expect_err_msg(
        "a method compared without a call is rejected",
        "struct F { pub v: i32 }\nextend F {\n    fn on(self: &F) bool {\n        return self.v > 0;\n    }\n}\nfn main() i32 {\n    let a = F { v: 1 };\n    let b = F { v: 0 };\n    if a.on != b.on {\n        return 1;\n    }\n    return 0;\n}\n",
        "'on' is a method, not a value: call it with '()'",
    );
    h::expect_ok(
        "a path to a method stays a function value",
        "struct F { pub v: i32 }\nextend F {\n    fn on(self: &F) bool {\n        return self.v > 0;\n    }\n}\nfn main() i32 {\n    let f = F::on;\n    let a = F { v: 1 };\n    if f(&a) {\n        return 0;\n    }\n    return 1;\n}\n",
    );
}

// Region-aware return (lifetimes Release B). `addr_escape` only sees a reference taken DIRECTLY of a
// local (`return &x`); these escape indirectly: through a local's owned heap cell, or buried in an
// aggregate, and were ASan-confirmed dangling reads before this check existed.
@test
fn return_region_escapes() {
    // bug9: the reference points into the local Box's heap cell, freed when the Box drops at return.
    h::expect_err_msg(
        "returning a borrow into a local Box's cell is rejected",
        "fn f<'a>() &'a i32 {\n    let b = Box::<i32>::new(9);\n    return b.get();\n}\n",
        "returning a reference borrowed from a local",
    );
    // bug1: the borrow is buried in a returned struct (unannotated form).
    h::expect_err_msg(
        "returning a struct holding &local is rejected",
        "struct R<'a> { pub p: &'a i32 }\nfn f<'a>() R<'a> {\n    let x = 1;\n    return R { p: &x };\n}\n",
        "returning a value borrowing from a local",
    );
    // ...and the same with an explicit lifetime param.
    h::expect_err_msg(
        "returning a lifetime-annotated struct holding &local is rejected",
        "struct R<'a> { pub p: &'a i32 }\nfn f<'a>() R<'a> {\n    let x = 1;\n    return R::<'a> { p: &x };\n}\n",
        "returning a value borrowing from a local",
    );
    // Borrows of PARAMETERS still return fine: the caller owns the referent.
    h::expect_ok(
        "returning a borrow of a parameter stays legal",
        "fn pass(x: &i32) &i32 {\n    return x;\n}\nstruct W { pub v: i32 }\nfn field(w: &W) &i32 {\n    return &w.v;\n}\nfn main() i32 {\n    let a = 7;\n    let w = W { v: 1 };\n    return *pass(&a) + *field(&w) - 8;\n}\n",
    );
    h::expect_err_msg(
        "returning a binding under Option<&T> to a local is rejected",
        "enum J { S(String), Num(f64) }\nfn bad(p: &J) str {\n    let _ = p;\n    let j = J::S(String::from_str(\"x\"));\n    let o = Option::<&J>::Some(&j);\n    if let Some(S(s)) = o {\n        return s.as_str();\n    }\n    return \"\";\n}\nfn main() i32 { let q = J::Num(1.0); return bad(&q).len() as i32; }\n",
        "returning a value borrowing from a local",
    );
    // An OWNED value computed from a local borrow is fine: nothing borrowed leaves.
    h::expect_ok(
        "returning an owned value read through a local borrow stays legal",
        "fn f() i32 {\n    let b = Box::<i32>::new(9);\n    return *b.get();\n}\n",
    );
    // Returning 'b storage as 'a needs a declared `'b: 'a` relation in the signature.
    h::expect_err_msg(
        "returning an undeclared placeholder flow is rejected",
        "fn f<'a, 'b>(x: &'a i32, y: &'b i32) &'a i32 {\n    let _ = x;\n    return y;\n}\nfn main() i32 {\n    let a = 1;\n    let b = 2;\n    return *f(&a, &b);\n}\n",
        "not declared to outlive the return type's lifetime",
    );
    h::expect_ok(
        "a declared outlives bound legalizes the same flow",
        "fn f<'a, 'b: 'a>(x: &'a i32, y: &'b i32) &'a i32 {\n    let _ = x;\n    return y;\n}\nfn main() i32 {\n    let a = 1;\n    let b = 2;\n    return *f(&a, &b);\n}\n",
    );
}

fn return_region_escapes_cases(b: &mut h::ExitBatch) {
    // A pattern that destructures a reference payload binds by reference (a Copy payload too) and
    // borrows from the reference's origin: `self` here, a local there.
    b.add(
        "returning a binding under Option<&T> borrows from self",
        "enum J { S(String), Num(f64) }\nstruct H { pub j: J }\nextend H {\n    fn get(self: &H) Option<&J> {\n        return Option::<&J>::Some(&self.j);\n    }\n    fn name(self: &H) str {\n        if let Some(S(s)) = self.get() {\n            return s.as_str();\n        }\n        return \"none\";\n    }\n    fn num(self: &H) f64 {\n        if let Some(Num(n)) = self.get() {\n            return *n;\n        }\n        return 0.0;\n    }\n}\nfn main() i32 {\n    let h = H { j: J::S(String::from_str(\"abc\")) };\n    let g = H { j: J::Num(2.0) };\n    if h.name().len() != 3 || g.num() != 2.0 || g.name().len() != 4 {\n        return 1;\n    }\n    return 0;\n}\n",
        0,
    );
}

// Borrows laundered through an aggregate (lifetimes Release B). Storing a borrow into a struct used
// to DROP it from the live-borrow set (the let-store released every non-reference binding), so the
// referent could then be moved, freed, or reallocated with the stored reference left dangling. A
// binding whose type carries a borrow now RETAINS it, and the existing move/conflict scans catch it.
@test
fn laundered_borrow_retained() {
    // bug8: &b stored in a struct field, then b moved into a fn that frees it.
    h::expect_err_msg(
        "moving a value borrowed through a struct field is rejected",
        "struct K<'a> { pub r: &'a Box<i32> }\nfn eat(b: Box<i32>) i32 {\n    return *b.get();\n}\nfn main() i32 {\n    let b = Box::<i32>::new(5);\n    let k = K { r: &b };\n    let t = eat(b);\n    return t + *k.r.get();\n}\n",
        "cannot move this value while it is borrowed",
    );
    // bug2: a Vector element borrow stored in a struct, then a push that reallocates.
    h::expect_err_msg(
        "mutating a container borrowed through a struct field is rejected",
        "struct H<'a> { pub p: &'a i32 }\nfn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(5);\n    let h = H { p: v.at(0) };\n    v.push(6);\n    return *h.p;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    // A struct holding no borrow keeps the old (unrestricted) behaviour.
    h::expect_ok(
        "an owning struct does not retain a borrow",
        "struct O { pub v: i32 }\nfn eat(b: Box<i32>) i32 {\n    return *b.get();\n}\nfn main() i32 {\n    let b = Box::<i32>::new(5);\n    let o = O { v: 1 };\n    return eat(b) + o.v - 6;\n}\n",
    );
    // The borrow ends with its holder: a fresh mutation after the holder's last use is still fine.
    h::expect_ok(
        "a container is mutable again once the borrowing holder is dead",
        "struct H<'a> { pub p: &'a i32 }\nfn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(5);\n    let r = *H { p: v.at(0) }.p;\n    v.push(6);\n    return r - 5;\n}\n",
    );
}

// A method whose RESULT carries a borrow (not only a bare `&T`) borrows its receiver. The declared
// return node cannot tell us this: `Map::get` is declared `Option<T>` and is only `Option<&V>` after
// substitution at the call site, so the check runs on the RESOLVED type.
@test
fn borrow_carrying_result_borrows_receiver() {
    // bug10: a &V into the bucket array held across a rehash.
    h::expect_err_msg(
        "inserting while a Map value borrow is live is rejected",
        "fn main() i32 {\n    let mut m = Map::<i32, i64>::new();\n    m.insert(1, 5);\n    let r = m.get(&1).unwrap();\n    m.insert(2, 6);\n    return *r as i32;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    // The Option itself counts: the borrow is inside the generic argument.
    h::expect_err_msg(
        "holding Option<&V> across an insert is rejected",
        "fn main() i32 {\n    let mut m = Map::<i32, i64>::new();\n    m.insert(1, 5);\n    let o = m.get(&1);\n    m.insert(2, 6);\n    return switch o { Some(x) => *x as i32, None => 0, };\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    // A result that owns (no borrow inside) leaves the receiver free.
    h::expect_ok(
        "an owning result does not pin the receiver",
        "fn main() i32 {\n    let mut m = Map::<i32, i64>::new();\n    m.insert(1, 5);\n    let n = m.len();\n    m.insert(2, 6);\n    return (n + m.len()) as i32 - 3;\n}\n",
    );
}

// A borrow taken through an `Index` conformance is a borrow OF the container: `v[i]` is a sub-place
// of `v` (place_decompose does not bail on a non-array indexed base), so `&v[i]` pins `v` exactly
// like the `v.at(i)` method form.
@test
fn index_conformance_borrows_container() {
    h::expect_err_msg(
        "&v[0] pins the Vector against &mut",
        "fn main() i32 {\n    let mut v = Vector::<i64>::new();\n    v.push(1);\n    let r = &v[0];\n    let m = &mut v;\n    m.push(2);\n    return *r as i32;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    h::expect_err_msg(
        "&a[0] pins an Array against &mut",
        "fn main() i32 {\n    let mut a = Array::<i64, 4>::filled(&1i64);\n    let r = &a[0];\n    let m = &mut a;\n    m[1] = 9;\n    return *r as i32;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    // A plain copy out of the element leaves the container free.
    h::expect_ok(
        "v[0] read by value does not pin the Vector",
        "fn main() i32 {\n    let mut v = Vector::<i64>::new();\n    v.push(1);\n    let x = v[0];\n    v.push(2);\n    return (x + v[1]) as i32 - 3;\n}\n",
    );
}

// Two arguments of one call cannot reach the same storage when one of them is mutable: a `&mut`
// parameter is C `restrict`, so the alias would be undefined behavior in the emitted C.
@test
fn one_call_arguments_do_not_alias_mutably() {
    let pre = "fn h(a: &mut i32, b: &mut i32) i32 { *a = 1; *b = 2; return *a; }\nfn h2(a: &mut i32, b: &i32) i32 { *a = 1; return *b; }\nfn f(a: []mut i32, b: []mut i32) { a.set(0, 1); b.set(0, 2); }\nfn g<T>(a: T, b: T) {}\nstruct S<'a> { pub a: &'a mut i32, pub b: &'a mut i32 }\nstruct B { pub x: i32 }\nextend B { fn m(self: &B, o: &mut B) i32 { o.x = 1; return self.x; } }\n";
    let mut cases = Vector::<(str, str, str)>::new();
    cases.push(
        (
            "one &mut passed twice",
            "let r = &mut v; return h(r, r);",
            "as mutable while it is already borrowed as mutable"
        ),
    );
    cases.push(
        (
            "&mut and & of one reference",
            "let r = &mut v; return h2(r, r);",
            "as immutable while it is already borrowed as mutable"
        ),
    );
    cases.push(
        (
            "one &mut field passed twice",
            "let s = S { a: &mut v, b: &mut w }; return h(s.a, s.a);",
            "as mutable while it is already borrowed as mutable"
        ),
    );
    cases.push(
        (
            "one []mut view passed twice",
            "let s: []mut i32 = x; f(s, s); return 0;",
            "as mutable while it is already borrowed as mutable"
        ),
    );
    cases.push(
        (
            "one &mut passed twice to a generic",
            "let r = &mut v; g(r, r); return 0;",
            "as mutable while it is already borrowed as mutable"
        ),
    );
    cases.push(
        (
            "one &mut passed twice to a fn value",
            "let fp = h; let r = &mut v; return fp(r, r);",
            "as mutable while it is already borrowed as mutable"
        ),
    );
    cases.push(
        (
            "a &mut and the receiver it reaches",
            "let r = &mut b; return (*r).m(r);",
            "as mutable while it is already borrowed as immutable"
        ),
    );
    for i in 0..cases.len() {
        let c = cases[i];
        let mut src = String::from_str(pre);
        src.push_str(
            "fn main() i32 {\n    let mut v: i32 = 0;\n    let mut w: i32 = 0;\n    let mut x: [i32; 4] = [0; 4];\n    let mut b = B { x: 0 };\n    ",
        );
        src.push_str(c.1);
        src.push_str("\n}\n");
        h::expect_err_msg(c.0, &src, c.2);
    }
    let mut oks = Vector::<(str, str)>::new();
    oks.push(("two &mut fields", "let s = S { a: &mut v, b: &mut w }; return h(s.a, s.b) - 1;"));
    oks.push(("&mut and a raw pointer of it", "let r = &mut v; return h2(r, &w) + unsafe *(r as *mut i32) - 1;"));
    oks.push(("one & passed twice", "let r = &v; return h2(&mut w, r) + *r;"));
    oks.push(("one &mut in two calls", "let r = &mut v; let _ = h(r, &mut w); return h(r, &mut w) - 1;"));
    for i in 0..oks.len() {
        let c = oks[i];
        let mut src = String::from_str(pre);
        src.push_str(
            "fn main() i32 {\n    let mut v: i32 = 0;\n    let mut w: i32 = 0;\n    let mut x: [i32; 4] = [0; 4];\n    let mut b = B { x: 0 };\n    ",
        );
        src.push_str(c.1);
        src.push_str("\n}\n");
        h::expect_ok(c.0, &src);
    }
}

// `[]mut T` is exclusive like Rust's `&mut [T]`: a plain copy moves it, a call argument reborrows it,
// and a `&mut` or `[]mut T` stored into a field, a literal or a closure reborrows its referent for as
// long as the holder lives. It is not `Copy`, and building or rewriting a view from raw parts needs
// `unsafe`.
@test
fn mut_views_and_refs_stay_exclusive() {
    let pre = "fn h(a: &mut i32, b: &mut i32) i32 { *a = 1; *b = 2; return *a; }\nfn f(a: []mut i32, b: []mut i32) { a.set(0, 1); b.set(0, 2); }\nfn g(a: []mut i32) { a.set(0, 7); }\nfn hc<F: fn()>(a: &mut i32, c: F) i32 { *a = 1; c(); return *a; }\nfn cp<T: Copy>(t: T) T { return t; }\nstruct S<'a> { pub a: &'a mut i32 }\nstruct V<'a> { pub s: []'a mut i32 }\n";
    let head = "fn main() i32 {\n    let mut v: i32 = 0;\n    let mut x: [i32; 4] = [0; 4];\n    ";
    let mut errs = Vector::<(str, str, str)>::new();
    errs.push(
        ("a copied []mut view moves", "let s: []mut i32 = x; let t = s; f(s, t); return 0;", "use of moved value"),
    );
    errs.push(
        (
            "a &mut in a struct literal stays borrowed",
            "let r = &mut v; let w = S { a: r }; return h(r, w.a);",
            "cannot use this value while it is mutably borrowed"
        ),
    );
    errs.push(
        (
            "a &mut in a tuple stays borrowed",
            "let r = &mut v; let t = (r, 1); return h(r, t.0);",
            "cannot use this value while it is mutably borrowed"
        ),
    );
    errs.push(
        (
            "a []mut view in a field stays borrowed",
            "let s: []mut i32 = x; let w = V { s: s }; f(s, w.s); return 0;",
            "cannot use this value while it is mutably borrowed"
        ),
    );
    errs.push(
        (
            "a closure capturing a &mut holds it",
            "let r = &mut v; return hc(r, || { *r = 5; });",
            "cannot use this value while it is mutably borrowed"
        ),
    );
    errs.push(
        (
            "a closure returning a captured []mut holds it",
            "let s: []mut i32 = x; let c = || s; let t = c(); f(s, t); return 0;",
            "cannot use this value while it is mutably borrowed"
        ),
    );
    errs.push(
        ("a []mut view is not Copy", "let s: []mut i32 = x; g(cp(s)); return 0;", "does not satisfy bound 'Copy'"),
    );
    errs.push(
        (
            "a view literal needs unsafe",
            "let p = &mut x[0] as *mut i32; g(SliceMut::<i32> { ptr: p, len: 4 }); return 0;",
            "building a slice view from raw parts requires an 'unsafe' block"
        ),
    );
    errs.push(
        (
            "a view's len write needs unsafe",
            "let mut s: []mut i32 = x; s.len = 9; return 0;",
            "writing a field of a slice view requires an 'unsafe' block"
        ),
    );
    errs.push(
        (
            "a view's &mut len needs unsafe",
            "let mut s: []mut i32 = x; let l = &mut s.len; *l = 9; return 0;",
            "writing a field of a slice view requires an 'unsafe' block"
        ),
    );
    for i in 0..errs.len() {
        let c = errs[i];
        let mut src = String::from_str(pre);
        src.push_str(head);
        src.push_str(c.1);
        src.push_str("\n}\n");
        h::expect_err_msg(c.0, &src, c.2);
    }
    let mut oks = Vector::<(str, str)>::new();
    oks.push(("a []mut view passed twice in turn", "let s: []mut i32 = x; g(s); g(s); return x[0] - 7;"));
    oks.push(
        (
            "a &mut usable once its holder is dead",
            "let r = &mut v; { let w = S { a: r }; *w.a = 3; } *r = 4; return *r - 4;"
        ),
    );
    oks.push(
        (
            "a []mut view usable once the closure is dead",
            "let s: []mut i32 = x; let c = || { s.set(1, 3); }; c(); s.set(2, 1); return x[1] + x[2] - 4;"
        ),
    );
    oks.push(
        (
            "an unsafe view literal",
            "let p = &mut x[0] as *mut i32; g(unsafe SliceMut::<i32> { ptr: p, len: 4 }); return x[0] - 7;"
        ),
    );
    oks.push(("an unsafe len write", "let mut s: []mut i32 = x; unsafe s.len = 2; return s.len as i32 - 2;"));
    oks.push(("a view's len is Copy", "let s: []mut i32 = x; return cp(s.len) as i32 - 4;"));
    for i in 0..oks.len() {
        let c = oks[i];
        let mut src = String::from_str(pre);
        src.push_str(head);
        src.push_str(c.1);
        src.push_str("\n}\n");
        h::expect_ok(c.0, &src);
    }
}

// A std function that turns a raw pointer into a view or reads through one is `unsafe fn`: the caller
// promises what it cannot check.
@test
fn raw_pointer_constructors_need_unsafe() {
    let head = "fn main() i32 {\n    let a: [u8; 2] = [104, 105];\n    let p = &a[0] as *const u8;\n    ";
    let mut errs = Vector::<(str, str)>::new();
    errs.push(("str::from_raw", "let s = str::from_raw(p, 2);\n    return s.len() as i32;"));
    errs.push(("str::from_cstr", "let s = str::from_cstr(p as *const char);\n    return s.len() as i32;"));
    errs.push(("String::from_cstr", "let s = String::from_cstr(p as *const char);\n    return s.len() as i32;"));
    for i in 0..errs.len() {
        let mut src = String::from_str(head);
        src.push_str(errs[i].1);
        src.push_str("\n}\n");
        h::expect_err_msg(errs[i].0, &src, "calling an unsafe function requires an 'unsafe' block");
    }
    let mut ok = String::from_str(head);
    ok.push_str("let s = unsafe str::from_raw(p, 2);\n    return s.len() as i32 - 2;\n}\n");
    h::expect_ok("an unsafe str::from_raw", &ok);
}

// Two-phase borrows: a method call's `&mut self` receiver does not conflict with a shared borrow
// produced while evaluating that same call's arguments (the borrow is spent computing the arg value,
// and the `&mut` only truly activates when the call runs). Matches Rust. The IN-LOOP forms are the
// ones that were rejected before, because borrow liveness bails inside loops.
@test
fn two_phase_borrows() {
    h::expect_ok(
        "v.push(v.len()) is accepted",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(10);\n    v.push(v.len() as i32);\n    return *v.at(1);\n}\n",
    );
    h::expect_ok(
        "the two-phase pattern is accepted inside a loop",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    for i in 0..3 {\n        v.push(v.len() as i32 + i);\n    }\n    return *v.at(2);\n}\n",
    );
    // The reservation is only for the call's OWN arguments: a borrow held across a separate later
    // mutation still conflicts.
    h::expect_err_msg(
        "a borrow held across a later mutation still conflicts",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    let r = v.at(0);\n    v.push(2);\n    return *r;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
}

// Two-phase borrows through field paths: a Copy value read out of a shared borrow of the receiver's
// place ends that borrow before the call's `&mut` autoref claims the place. A borrow the callee
// receives, or one used after the call, still conflicts.
@test
fn two_phase_field_receivers() {
    let decl = "struct In { pub v: u32 }\nstruct A { pub xs: Vector<In>, pub n: u32 }\nextend A {\n    fn get(self: &A, i: usize) &In { return self.xs.at(i); }\n    fn put(self: &mut A, v: u32) { self.n = v; }\n    fn put2(self: &mut A, r: &In) { self.n = r.v; }\n}\nstruct M { pub a: A }\nstruct X { pub y: A }\nstruct N { pub x: X }\nfn main() i32 { return 0; }\n";
    h::expect_ok(
        "m.a.put(m.a.get(0).v) is accepted",
        format("{}fn f(m: &mut M) {{ m.a.put(m.a.get(0).v); }}\n", decl).as_str(),
    );
    h::expect_ok(
        "n.x.y.put(n.x.y.get(0).v) is accepted",
        format("{}fn f(n: &mut N) {{ n.x.y.put(n.x.y.get(0).v); }}\n", decl).as_str(),
    );
    h::expect_ok(
        "a local receiver takes the same form",
        format("{}fn f(a: A) u32 {{ let mut b = a; b.put(b.get(0).v); return b.n; }}\n", decl).as_str(),
    );
    h::expect_err_msg(
        "a shared borrow passed to the &mut call still conflicts",
        format("{}fn f(m: &mut M) {{ m.a.put2(m.a.get(0)); }}\n", decl).as_str(),
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    h::expect_err_msg(
        "a shared borrow used after the call still conflicts",
        format("{}fn f(m: &mut M) u32 {{ let r = m.a.get(0); m.a.put(r.v); return r.v; }}\n", decl).as_str(),
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
}

// A `&mut` handed to a reference parameter reborrows its pointee: a result the signature ties to it
// holds a loan on `*a`, so a later `&mut` claim of `*a` or a write through `a` conflicts while that
// result is live. An explicit two-phase `&mut` argument claims its place at the call, so a shared
// borrow the call also receives conflicts. Copy reads, reborrows passed onward, and results the
// signature does not tie stay legal.
@test
fn reborrows_through_reference_arguments() {
    let decl = "struct In { pub v: u32 }\nstruct A { pub xs: Vector<In>, pub n: u32 }\nextend A {\n    fn get(self: &A, i: usize) &In { return self.xs.at(i); }\n    fn put(self: &mut A, v: u32) { self.xs.clear(); self.n = v; }\n    fn put2(self: &mut A, r: &In) { self.n = r.v; }\n    fn root<'p>(self: &A, p: &'p In) &'p In { return p; }\n}\nstruct M { pub a: A }\nfn h(a: &mut A) { a.n = 1; }\nfn main() i32 { return 0; }\n";
    let mutb = "cannot borrow this value as mutable while it is already borrowed as immutable";
    h::expect_err_msg(
        "a result borrowed through a &mut parameter conflicts with a later &mut call",
        format("{}fn f(a: &mut A) u32 {{ let r = a.get(0); a.put(5); return r.v; }}\n", decl).as_str(),
        mutb,
    );
    h::expect_err_msg(
        "a shared reborrow passed to a &mut call on the same reference conflicts",
        format("{}fn f(a: &mut A) {{ a.put2(a.get(0)); }}\n", decl).as_str(),
        mutb,
    );
    h::expect_err_msg(
        "a write through the reference conflicts with a live reborrow",
        format("{}fn f(a: &mut A) u32 {{ let r = a.get(0); a.n = 5; return r.v; }}\n", decl).as_str(),
        "cannot assign to this value while it is borrowed",
    );
    h::expect_err_msg(
        "a &mut local holding a reference behaves the same",
        format("{}fn f(x: A) u32 {{ let mut y = x; let b = &mut y; let r = b.get(0); b.put(5); return r.v; }}\n", decl).as_str(),
        mutb,
    );
    h::expect_err_msg(
        "passing the reference onward as &mut conflicts with a live reborrow",
        format("{}fn f(a: &mut A) u32 {{ let r = a.get(0); h(a); return r.v; }}\n", decl).as_str(),
        mutb,
    );
    h::expect_err_msg(
        "an explicit two-phase &mut argument conflicts with a shared borrow the call receives",
        format("{}fn f(m: M) u32 {{ let mut k = m; (&mut k.a).put2(k.a.get(0)); return k.a.n; }}\n", decl).as_str(),
        mutb,
    );
    h::expect_ok(
        "a Copy value read before the &mut call ends the reborrow",
        format("{}fn f(a: &mut A) {{ let r = a.get(0); let v = r.v; a.put(v); a.put(a.get(0).v); }}\n", decl).as_str(),
    );
    h::expect_ok(
        "reborrows passed onward and returned stay legal",
        format("{}fn f(a: &mut A) &In {{ h(a); a.put(1); return a.get(0); }}\n", decl).as_str(),
    );
    h::expect_ok(
        "v.push(v.len()) through a &mut parameter is accepted",
        "fn f(v: &mut Vector<i32>) { v.push(v.len() as i32); }\nfn main() i32 { return 0; }\n",
    );
    h::expect_ok(
        "an explicit two-phase &mut argument with a Copy read is accepted",
        format("{}fn f(m: M) u32 {{ let mut k = m; (&mut k.a).put(k.a.get(0).v); return k.a.n; }}\n", decl).as_str(),
    );
    h::expect_ok(
        "a result the signature ties to another argument does not borrow the receiver",
        format("{}fn f(a: &mut A, p: &In) u32 {{ let r = a.root(p); a.put(5); return r.v; }}\n", decl).as_str(),
    );
    h::expect_ok(
        "overwriting the reference ends its reborrow",
        format(
            "{}fn f(a: &mut A, b: &mut A) u32 {{ let mut p = a; let r = p.get(0); p = b; p.put(1); return r.v; }}\n",
            decl,
        ).as_str(),
    );
}

// A method returning a reference with an elided lifetime borrows its receiver, whatever other
// borrows the receiver's type holds: the result pins the autoref'd place (a local, a field reached
// through `&mut self`, or the pointee of a `&mut` argument). A value copied out of the result keeps
// only what lies behind the reference, so it survives a later mutation of the receiver, and a
// result the signature ties to the receiver's own lifetime (`str<'a>`) pins nothing.
@test
fn carrying_receiver_results_pin_the_receiver() {
    let decl = "struct B<'a> { pub xs: Vector<i32>, pub name: str<'a> }\nextend<'a> B<'a> {\n    fn get(self: &Self, i: usize) &i32 { return self.xs.at(i); }\n    fn put(self: &mut Self, v: i32) { self.xs.clear(); self.xs.push(v); }\n    fn nm(self: &B<'a>) str<'a> { return self.name; }\n}\nstruct S<'a> { pub b: B<'a>, pub n: i32 }\n";
    let mutb = "cannot borrow this value as mutable while it is already borrowed as immutable";
    h::expect_err_msg(
        "a result held across a mutation of a local carrying receiver is rejected",
        format(
            "{}fn main() i32 {{ let mut b = B {{ xs: Vector::<i32>::new(), name: \"n\" }}; b.xs.push(7); let r = b.get(0); b.put(5); return *r; }}\n",
            decl,
        ).as_str(),
        mutb,
    );
    h::expect_err_msg(
        "the same through a &mut parameter is rejected",
        format(
            "{}fn f(b: &mut B) i32 {{ let r = b.get(0); b.put(5); return *r; }}\nfn main() i32 {{ return 0; }}\n",
            decl,
        ).as_str(),
        mutb,
    );
    h::expect_err_msg(
        "the same on a field reached through &mut self is rejected",
        format(
            "{}extend<'a> S<'a> {{ fn go(self: &mut Self) i32 {{ let r = self.b.get(0); self.b.put(5); return *r; }} }}\nfn main() i32 {{ return 0; }}\n",
            decl,
        ).as_str(),
        mutb,
    );
    h::expect_err_msg(
        "an element reference of a Vector<str> held across a push is rejected",
        "fn main() i32 { let mut v = Vector::<str>::new(); v.push(\"a\"); let r = v.at(0); v.push(\"x\"); return r.len() as i32; }\n",
        mutb,
    );
    h::expect_err_msg(
        "an Option<&str> from a Map held across an insert is rejected",
        "fn main() i32 { let mut m = Map::<i32, str>::new(); m.insert(1, \"a\"); let o = m.get(&1); m.insert(2, \"q\"); return switch o { Some(s) => s.len() as i32, None => 0, }; }\n",
        mutb,
    );
    h::expect_ok(
        "a result dead before the mutation is accepted",
        format(
            "{}fn f(b: &mut B, s: &mut S) i32 {{ let r = b.get(0); let v = *r; b.put(v); b.put(*b.get(0)); let w = *s.b.get(0); s.b.put(w); return *b.get(0); }}\nfn main() i32 {{ return 0; }}\n",
            decl,
        ).as_str(),
    );
    h::expect_ok(
        "a result tied to the receiver's own lifetime does not pin it",
        format(
            "{}fn f(b: &mut B) usize {{ let n = b.nm(); b.put(1); return n.len(); }}\nfn main() i32 {{ return 0; }}\n",
            decl,
        ).as_str(),
    );
    h::expect_ok(
        "values copied out of pinned element references survive later pushes",
        "fn main() i32 { let mut v = Vector::<str>::new(); v.push(\"abc\"); let x = *v.at(0); v.push(\"b\"); let y = v[0]; v.push(\"c\"); let old = replace(v.index_mut(0), \"d\"); v.push(\"e\"); let p = v.pop().unwrap(); v.push(\"f\"); let mut m = Map::<i32, str>::new(); m.insert(1, \"abc\"); let z = *m.get(&1).unwrap(); m.insert(2, \"q\"); return (x.len() + y.len() + old.len() + p.len() + z.len()) as i32 - 13; }\n",
    );
}

// Elision rule 2 counts every input lifetime position: a lone view parameter (`s: str`) feeds an
// elided return, so the result borrows what the argument borrows.
@test
fn single_view_input_feeds_an_elided_return() {
    let decl = "fn trim2(s: str) str { return s.trim(); }\n";
    h::expect_err_msg(
        "the result held across a mutation of the viewed String is rejected",
        format(
            "{}fn main() i32 {{ let mut o = String::from_str(\"  a long enough string to live on the heap  \"); let t = trim2(o.as_str()); o.push_byte(b'z'); return t.len() as i32; }}\n",
            decl,
        ).as_str(),
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    h::expect_ok(
        "the result dead before the mutation is accepted",
        format(
            "{}fn main() i32 {{ let mut o = String::from_str(\"  ab  \"); let n = trim2(o.as_str()).len(); o.push_byte(b'z'); return n as i32 - 2; }}\n",
            decl,
        ).as_str(),
    );
}

// What a value read from behind a reference holds is what the referent holds: the reference's own
// loans stay behind, the referent's borrows travel with the copy. A `&mut` claim of a whole local
// (an autoref or `&mut x`) keeps what the local stores alive; only a store replaces it.
@test
fn copies_through_references_keep_the_referent_borrows() {
    let asg = "cannot assign to this value while it is borrowed";
    h::expect_err_msg(
        "a reference copied out of a Vector<&i32> element keeps the loan",
        "fn main() i32 { let mut a = 1; let mut v = Vector::<&i32>::new(); v.push(&a); let x = *v.at(0); a = 2; return *x; }\n",
        asg,
    );
    h::expect_err_msg(
        "a reference copied out of a &&i32 keeps the loan",
        "fn main() i32 { let mut a = 1; let ra = &a; let t = &ra; let x = *t; a = 2; return *x; }\n",
        asg,
    );
    h::expect_err_msg(
        "a reference returned by a generic accessor keeps the loan",
        "fn first<T>(v: &Vector<T>) &T { return v.at(0); }\nfn main() i32 { let mut a = 1; let mut v = Vector::<&i32>::new(); v.push(&a); let x = *first(&v); a = 2; return *x; }\n",
        asg,
    );
    h::expect_err_msg(
        "an element replaced out of a Vector<&i32> keeps the loan",
        "fn main() i32 { let mut a = 1; let b = 3; let mut v = Vector::<&i32>::new(); v.push(&a); let old = replace(v.index_mut(0), &b); a = 2; return *old; }\n",
        asg,
    );
    h::expect_err_msg(
        "an element popped out of a Vector<&i32> keeps the loan",
        "fn main() i32 { let mut a = 1; let mut v = Vector::<&i32>::new(); v.push(&a); let p = v.pop().unwrap(); a = 2; return *p; }\n",
        asg,
    );
    h::expect_err_msg(
        "a later push keeps the earlier stored borrow",
        "fn main() i32 { let mut a = 1; let b = 5; let mut v = Vector::<&i32>::new(); v.push(&a); v.push(&b); a = 2; return **v.at(0); }\n",
        asg,
    );
    h::expect_err_msg(
        "a &mut of the container keeps the earlier stored borrow",
        "fn main() i32 { let mut a = 1; let b = 5; let mut v = Vector::<&i32>::new(); v.push(&a); let r = &mut v; r.push(&b); a = 2; return **v.at(0); }\n",
        asg,
    );
}

// Destroying a value reads its borrows only through an explicit `Free`: a derived destructor frees
// owned members and never reads a reference, so a borrow held by such a value ends at its last use.
@test
fn only_explicit_free_observes_stored_borrows() {
    h::expect_ok(
        "a derived destructor does not keep a &mut String alive",
        "struct M<'a> { pub out: &'a mut String, pub v: Vector<i32> }\nfn main() i32 { let mut s = String::new(); let mut m = M { out: &mut s, v: Vector::<i32>::new() }; m.v.push(1); m.out.push_byte(b'a'); let n = s.len(); return n as i32 - 1; }\n",
    );
    h::expect_err_msg(
        "an explicit Free keeps it alive to the scope end",
        "struct L<'a> { pub out: &'a mut String }\nextend<'a> L<'a> as Free { fn free(self: &mut Self) { self.out.push_byte(b'x'); } }\nfn main() i32 { let mut s = String::new(); let l = L { out: &mut s }; let n = s.len(); return n as i32; }\n",
        "cannot use this value while it is mutably borrowed",
    );
    h::expect_err_msg(
        "so does a member with an explicit Free",
        "struct L<'a> { pub out: &'a mut String }\nextend<'a> L<'a> as Free { fn free(self: &mut Self) { self.out.push_byte(b'x'); } }\nstruct W<'a> { pub l: L<'a>, pub k: i32 }\nfn main() i32 { let mut s = String::new(); let w = W { l: L { out: &mut s }, k: 1 }; let n = s.len(); return n as i32 + w.k; }\n",
        "cannot use this value while it is mutably borrowed",
    );
}

// A borrow bound in a switch arm ends at its last use: a `&mut` claim later in the arm is legal
// once the binding is dead, even when blocks after the arm are numbered past the claim.
@test
fn switch_arm_borrows_end_at_last_use() {
    let decl = "@derive(Copy)\nstruct V { pub k: i32 }\nstruct H { pub m: Map<u64, V>, pub n: i32 }\nextend H {\n    fn use_v(self: &mut Self, v: V) i32 { self.n = v.k; return self.n; }\n    fn go(self: &mut Self) i32 {\n        switch self.m.get(&1u64) {\n            Some(v) => {\n                let c = self.use_v(*v);\n                if c != 0 || self.n == 1 {\n                    return c;\n                }\n            },\n            None => {},\n        }\n        return 0;\n    }\n}\n";
    h::expect_ok("through &mut self", format("{}fn main() i32 {{ return 0; }}\n", decl).as_str());
    h::expect_ok(
        "on a local owner",
        format(
            "{}fn main() i32 {{\n    let mut h = H {{ m: Map::<u64, V>::new(), n: 0 }};\n    h.m.insert(1, V {{ k: 3 }});\n    switch h.m.get(&1u64) {{\n        Some(v) => {{\n            let c = h.use_v(*v);\n            if c != 0 || h.n == 1 {{\n                return c - 3;\n            }}\n        }},\n        None => {{}},\n    }}\n    return 1;\n}}\n",
            decl,
        ).as_str(),
    );
    h::expect_err_msg(
        "a binding used after the claim is rejected",
        format(
            "{}fn main() i32 {{\n    let mut h = H {{ m: Map::<u64, V>::new(), n: 0 }};\n    h.m.insert(1, V {{ k: 3 }});\n    switch h.m.get(&1u64) {{\n        Some(v) => {{\n            let c = h.use_v(*v);\n            if c != v.k || h.n == 1 {{\n                return c - 3;\n            }}\n        }},\n        None => {{}},\n    }}\n    return 1;\n}}\n",
            decl,
        ).as_str(),
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
}

// bug7: a `str` view held across a mutation of its backing String. `str` carries a lifetime param
// (erased before monomorphization) purely so the borrow checker knows a `str` VALUE borrows: so
// `s.as_str()` pins `s` and a later `push`/`push_byte` that could reallocate the buffer conflicts.
// This was ASan-confirmed heap-use-after-free before the lifetime landed.
@test
fn str_view_pins_its_string() {
    h::expect_err_msg(
        "mutating a String while a view of it is live is rejected",
        "fn main() i32 {\n    let mut s = String::from_str(\"long enough to be heap allocated for sure yes\");\n    let view = s.as_str();\n    s.push_byte(b'z');\n    return view.len() as i32;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    // Using the view first, then mutating, is fine (the borrow has ended).
    h::expect_ok(
        "mutating a String after the view's last use is fine",
        "fn main() i32 {\n    let mut s = String::from_str(\"hello\");\n    let n = s.as_str().len();\n    s.push_byte(b'z');\n    return (n + s.len()) as i32 - 11;\n}\n",
    );
    // A `str` reborrows: sub-viewing does not create a fresh borrow of the intermediate local.
    h::expect_ok(
        "str sub-views reborrow rather than borrow the local",
        "fn takes(s: str) usize {\n    let t = s.trim();\n    return t.len();\n}\nfn main() i32 {\n    return takes(\"  hi  \") as i32 - 2;\n}\n",
    );
}

// bug6: a borrow stored into a container that outlives its referent. The Rust argument-boundary
// rule: `Vector<&'a T>::push(value: T)` and the container's elements are the SAME `T`, so passing a
// too-short `&local` for `value` violates outlives: no "does it store" flag needed. The pushed
// borrow is tied to the container's binding; the existing scope-exit check reports the escape.
@test
fn stored_borrow_outlives_container() {
    h::expect_err_msg(
        "pushing a shorter-lived borrow into an outer Vector<&T> is rejected",
        "fn main() i32 {\n    let mut refs = Vector::<&i32>::new();\n    {\n        let local = 91;\n        refs.push(&local);\n    }\n    let e = *refs.at(0);\n    return *e;\n}\n",
        "borrowed value does not live long enough",
    );
    // Pushing borrows that outlive the container is fine.
    h::expect_ok(
        "pushing borrows that outlive the Vector is accepted",
        "fn main() i32 {\n    let a = 10;\n    let b = 20;\n    let mut refs = Vector::<&i32>::new();\n    refs.push(&a);\n    refs.push(&b);\n    return **refs.at(0) + **refs.at(1) - 30;\n}\n",
    );
    // A container of plain values is unaffected (the element is copied in, not borrowed).
    h::expect_ok(
        "a Vector of values is not region-constrained",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    {\n        let x = 5;\n        v.push(x);\n    }\n    return *v.at(0) - 5;\n}\n",
    );
}

// Uniform region propagation (adversarial round 2): the region tie was wired into a few syntactic
// sites, so borrow-carriers reaching a scope boundary another way escaped. These three are closed at
// the checker level: deep (memoized) carries-borrow, carried-borrow return scan, and a place tie on
// assignment.
@test
fn region_propagation_uniform() {
    // A container whose element NESTS a reference (not a direct &T arg): the deep gate now sees it.
    h::expect_err_msg(
        "pushing a struct-holding-&local into an outer Vector<W> is rejected",
        "struct W<'a> { pub r: &'a i32 }\nfn main() i32 {\n    let mut v = Vector::<W>::new();\n    {\n        let local = 77;\n        v.push(W { r: &local });\n    }\n    return *v.at(0).r;\n}\n",
        "borrowed value does not live long enough",
    );
    // Hoisting a return-of-borrow into a local does not bypass the return check.
    h::expect_err_msg(
        "returning a pre-bound struct holding &local is rejected",
        "struct R<'a> { pub p: &'a i32 }\nfn f<'a>() R<'a> {\n    let x = 1;\n    let r = R { p: &x };\n    return r;\n}\n",
        "returning a value borrowing from a local",
    );
    h::expect_err_msg(
        "returning a pre-populated Vector<&local> is rejected",
        "fn f<'a>() Vector<&'a i32> {\n    let x = 5;\n    let mut v = Vector::<&'a i32>::new();\n    v.push(&x);\n    return v;\n}\n",
        "returning a value borrowing from a local",
    );
    // Assigning a short borrow to a reference-typed field of a longer-lived struct is rejected.
    h::expect_err_msg(
        "assigning &inner to an outer struct's reference field is rejected",
        "struct S<'a> { pub r: &'a i32 }\nfn main() i32 {\n    let anchor = 1;\n    let mut s = S { r: &anchor };\n    {\n        let inner = 555;\n        s.r = &inner;\n    }\n    return *s.r;\n}\n",
        "borrowed value does not live long enough",
    );
    // Controls: long-lived borrows through the same paths still compile.
    h::expect_ok(
        "returning a struct holding a param borrow is fine",
        "struct R<'a> { pub p: &'a i32 }\nfn wrap(a: &i32) R {\n    let r = R { p: a };\n    return r;\n}\nfn main() i32 {\n    let v = 9;\n    return *wrap(&v).p - 9;\n}\n",
    );
    h::expect_ok(
        "assigning long-lived borrows to a field is fine",
        "struct S<'a> { pub r: &'a i32 }\nfn main() i32 {\n    let a = 1;\n    let b = 2;\n    let mut s = S { r: &a };\n    s.r = &b;\n    return *s.r - 2;\n}\n",
    );
}

// A generic type with BOTH a lifetime param and a type param (`P<'a, T>`) must resolve `T` in
// method bodies. The type-path arg loop was not skipping the erased lifetime argument, so the type
// param bound to the lifetime slot and every `T` came out as `?`. (Found while giving view types a
// lifetime; the same bug blocks `Slice<'a, T>`.)
@test
fn generic_with_lifetime_and_type_param() {
    h::expect_ok(
        "a <'a, T> type resolves T in its methods, fields, and returns",
        "struct P<'a, T> { pub v: T }\nextend<'a, T> P<'a, T> {\n    pub fn get(self: &P<'a, T>) &T { return &self.v; }\n    pub fn raw(self: &P<'a, T>) *const T { return &self.v; }\n}\nfn main() i32 {\n    let x = 42;\n    let p = P::<i32> { v: x };\n    return *p.get() - 42;\n}\n",
    );
}

// View types (`Slice<'a, T>`, `VecIter<'a, T>`) carry a lifetime exactly like `str`, so a `[]T` slice or
// an iterator borrows its container and the container cannot be reallocated while the view is live.
// nbug2 (`v[0..2]` held across a push) dispatches index_range inline, so check_index mints the
// receiver borrow itself; nbug4 (`v.iter()` held across a push) rides the check_call result-borrow hook.
@test
fn view_types_pin_their_container() {
    h::expect_err_msg(
        "a []T slice held across a reallocating push is rejected (nbug2)",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    v.push(2);\n    let s: []i32 = v[0..2];\n    for i in 0..5000 {\n        v.push(i);\n    }\n    return *s.get(1);\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    h::expect_err_msg(
        "a VecIter held across a reallocating push is rejected (nbug4)",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    let mut it = v.iter();\n    for i in 0..5000 {\n        v.push(i);\n    }\n    return switch it.next() {\n        Some(x) => *x,\n        None => -1,\n    };\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    // A struct's `index_range` view borrows the struct as its call does; its bounds are `usize`, and an
    // open end needs a `len` method.
    let iv = "struct V { pub e: [i32; 3] }\nextend V as Index<i32, []i32> {\n    pub fn index(self: &V, i: usize) &i32 { return &unsafe self.e[i]; }\n    pub fn index_range(self: &V, r: Range<usize>) []i32 { return unsafe Slice::<i32> { ptr: (&self.e[0] as *const i32) + r.start, len: r.end - r.start }; }\n}\n";
    h::expect_err_msg(
        "a struct's index_range view held across a mutation is rejected",
        format(
            "{}fn main() i32 {{\n    let mut v = V {{ e: [1, 2, 3] }};\n    let s = v[0..2];\n    v.e = [4, 5, 6];\n    return s[0];\n}}\n",
            iv,
        ).as_str(),
        "cannot assign to this value while it is borrowed",
    );
    h::expect_err_msg(
        "a struct's range index bound is a usize",
        format(
            "{}fn main() i32 {{\n    let v = V {{ e: [1, 2, 3] }};\n    let i: i32 = 1;\n    return v[i..2][0];\n}}\n",
            iv,
        ).as_str(),
        "mismatched types: expected 'usize', found 'i32'",
    );
    h::expect_err_msg(
        "an open-ended range index needs len",
        format("{}fn main() i32 {{\n    let v = V {{ e: [1, 2, 3] }};\n    return v[1..][0];\n}}\n", iv).as_str(),
        "an open-ended range index needs a 'len' method returning 'usize' on 'V'",
    );
    // Controls: a view used and finished before any mutation is fine (the borrow has ended).
    h::expect_ok(
        "using a slice, then mutating, is fine",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    v.push(2);\n    let n = *v[0..2].get(1);\n    v.push(n);\n    return v.len() as i32 - 3;\n}\n",
    );
    h::expect_ok(
        "immutable iteration is fine",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    v.push(2);\n    let mut s = 0;\n    for x in v.iter() {\n        s = s + *x;\n    }\n    return s - 3;\n}\n",
    );
}

// nbug3: a closure captures its free variables by COPY into an environment that is ERASED to `dyn fn`,
// so the captured borrow cannot be recovered from the stored type. check_closure re-exposes each
// captured borrow; the store site (assignment / return / container push) ties it to the destination's
// region so a closure outliving its captured referent fails scope exit.
@test
fn closure_capture_regions() {
    h::expect_err_msg(
        "a closure capturing &local, assigned to an outer slot, is rejected",
        "fn main() i32 {\n    let seed = 1;\n    let mut slot: Box<dyn fn() i32> = || seed;\n    {\n        let local = 271;\n        let r = &local;\n        slot = || *r;\n    }\n    return slot();\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "returning a closure capturing a &local is rejected",
        "fn make() Box<dyn fn() i32> {\n    let local = 5;\n    let r = &local;\n    return || *r;\n}\n",
        "returning a value borrowing from a local",
    );
    h::expect_err_msg(
        "pushing a closure capturing a &local into an outer container is rejected",
        "fn main() i32 {\n    let mut store = Vector::<Box<dyn fn() i32>>::new();\n    {\n        let local = 9;\n        let r = &local;\n        store.push(|| *r);\n    }\n    return 0;\n}\n",
        "borrowed value does not live long enough",
    );
    // Controls: closures that do not outlive their captures still compile.
    h::expect_ok(
        "a closure capturing a ref in the same scope is fine",
        "fn main() i32 {\n    let a = 10;\n    let ra = &a;\n    let g: Box<dyn fn() i32> = || *ra;\n    return g() - 10;\n}\n",
    );
    h::expect_ok(
        "reassigning a closure capturing a ref that outlives the slot is fine",
        "fn main() i32 {\n    let outer = 40;\n    let ro = &outer;\n    let mut s: Box<dyn fn() i32> = || 0;\n    {\n        s = || *ro;\n    }\n    return s() - 40;\n}\n",
    );
    h::expect_ok(
        "a closure capturing by value into an outer slot is fine",
        "fn main() i32 {\n    let mut slot: Box<dyn fn() i32> = || 0;\n    {\n        let local = 30;\n        slot = || local;\n    }\n    return slot() - 30;\n}\n",
    );
    // A MUTATED capture (implicit &mut of a local) that escapes is rejected like an explicit &local:
    // the env holds a pointer to the local, which dies at the end of the block.
    h::expect_err_msg(
        "a closure mutating a local, pushed into an outer container, is rejected",
        "fn main() i32 {\n    let mut store = Vector::<Box<dyn fn() i32>>::new();\n    {\n        let mut n = 9;\n        store.push(fn() i32 { n += 1; return n; });\n    }\n    return 0;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "returning a closure that mutates a local is rejected",
        "fn make() Box<dyn fn(i32) i32> {\n    let mut n = 0;\n    return fn(d: i32) i32 { n += d; return n; };\n}\nfn main() i32 { return 0; }\n",
        "returning a value borrowing from a local",
    );
    // Control: a mutated capture consumed in the same scope (never stored) is fine.
    h::expect_ok(
        "a closure mutating a local, consumed in place, is fine",
        "fn call<F: fn() i32>(f: F) i32 { return f(); }\nfn main() i32 {\n    let mut n = 5;\n    let r = call(fn() i32 { n += 1; return n; });\n    return r - 6;\n}\n",
    );
}

// A borrowed `dyn` (`&'a dyn I`) has a lifetime position like a reference: call sites honour its
// `'static`, named and elided lifetimes, and a struct field of that type must name its lifetime.
@test
fn borrowed_dyn_lifetimes() {
    h::expect_err_msg(
        "a borrowed dyn passed as a &'static dyn parameter is rejected",
        "interface Get { fn get(self: &Self) i32; }\nstruct K { pub v: i32 }\nextend K as Get { pub fn get(self: &K) i32 { return self.v; } }\nfn keep(f: &'static dyn Get, out: &mut Vector<&'static dyn Get>) { out.push(f); }\nfn main() i32 {\n    let mut v = Vector::<&'static dyn Get>::new();\n    { let k = K { v: 5 }; keep(&k, &mut v); }\n    return (*v.at(0)).get();\n}\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a borrowed closure passed as a &'static dyn fn parameter is rejected",
        "fn keep(f: &'static dyn fn() i32, out: &mut Vector<&'static dyn fn() i32>) { out.push(f); }\nfn main() i32 {\n    let mut v = Vector::<&'static dyn fn() i32>::new();\n    { let x = 5; let c = move || x; keep(&c, &mut v); }\n    return (*v.at(0))();\n}\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a &'a dyn argument stored under the same 'a is tied to its container",
        "interface Get { fn get(self: &Self) i32; }\nstruct K { pub v: i32 }\nextend K as Get { pub fn get(self: &K) i32 { return self.v; } }\nfn keep<'a>(f: &'a dyn Get, out: &mut Vector<&'a dyn Get>) { out.push(f); }\nfn main() i32 {\n    let mut v = Vector::<&dyn Get>::new();\n    { let k = K { v: 5 }; keep(&k, &mut v); }\n    return (*v.at(0)).get();\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "an elided &dyn return borrows from its &dyn input",
        "interface Get { fn get(self: &Self) i32; }\nstruct K { pub v: i32 }\nextend K as Get { pub fn get(self: &K) i32 { return self.v; } }\nfn pass(f: &dyn Get) &dyn Get { return f; }\nfn main() i32 {\n    let r: &dyn Get;\n    { let k = K { v: 5 }; r = pass(&k); }\n    return r.get();\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a named &'a dyn return borrows from the input that names 'a",
        "interface Get { fn get(self: &Self) i32; }\nstruct K { pub v: i32 }\nextend K as Get { pub fn get(self: &K) i32 { return self.v; } }\nfn pick<'a>(x: &'a dyn Get, y: &dyn Get) &'a dyn Get { return x; }\nfn main() i32 {\n    let a = K { v: 1 };\n    let r: &dyn Get;\n    { let k = K { v: 5 }; r = pick(&k, &a); }\n    return r.get();\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a container of &'static dyn holds only 'static borrows",
        "interface Get { fn get(self: &Self) i32; }\nstruct K { pub v: i32 }\nextend K as Get { pub fn get(self: &K) i32 { return self.v; } }\nfn keep(f: Vector<&'static dyn Get>, out: &mut Vector<&'static dyn Get>) { let mut g = f; out.push(*g.at(0)); }\nfn main() i32 {\n    let mut v = Vector::<&'static dyn Get>::new();\n    { let k = K { v: 5 }; let mut w = Vector::<&dyn Get>::new(); w.push(&k); keep(w, &mut v); }\n    return (*v.at(0)).get();\n}\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a &'a dyn stored into a struct field of lifetime 'a is tied to the struct",
        "interface Get { fn get(self: &Self) i32; }\nstruct K { pub v: i32 }\nextend K as Get { pub fn get(self: &K) i32 { return self.v; } }\nstruct H<'a> { pub f: &'a dyn Get }\nfn put<'a>(h: &mut H<'a>, g: &'a dyn Get) { h.f = g; }\nfn main() i32 {\n    let k0 = K { v: 1 };\n    let mut h = H { f: &k0 };\n    { let k = K { v: 5 }; put(&mut h, &k); }\n    return h.f.get();\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a struct field of type &dyn must name a lifetime",
        "interface Get { fn get(self: &Self) i32; }\nstruct K { pub v: i32 }\nextend K as Get { pub fn get(self: &K) i32 { return self.v; } }\nstruct H { pub f: &dyn Get }\nfn main() i32 {\n    let h: H;\n    { let k = K { v: 5 }; h = H { f: &k }; }\n    return h.f.get();\n}\n",
        "missing lifetime specifier",
    );
    h::expect_err_msg(
        "a borrowed runtime fn pointer cannot erase to &dyn fn",
        "fn one() i32 { return 1; }\nfn main() i32 { let p: fn() i32 = one; let d: &dyn fn() i32 = &p; return d(); }\n",
        "cannot erase to 'dyn fn'",
    );
    h::expect_ok(
        "borrowed dyn lifetimes that hold are accepted",
        "interface Get { fn get(self: &Self) i32; }\nstruct K { pub v: i32 }\nextend K as Get { pub fn get(self: &K) i32 { return self.v; } }\nstruct H<'a> { pub f: &'a dyn Get }\nfn shorter<'a>(h: H<'static>, x: &'a i32) H<'a> { return h; }\nfn ret<'a>(f: &'a dyn Get) &'a dyn Get { return f; }\nfn first<'a>(f: &'a dyn Get, g: &dyn Get) &'a dyn Get { return f; }\nconst KK: K = K { v: 3 };\nfn main() i32 {\n    let h = shorter(H { f: &KK }, &1);\n    let k = K { v: 4 };\n    let k2 = K { v: 5 };\n    let r: &dyn Get;\n    { let k3 = K { v: 6 }; r = first(&k, &k3); }\n    return h.f.get() + ret(&k2).get() + r.get();\n}\n",
    );
}

// Adversarial round 3. A view REBORROW (a sub-slice `s[0..2]`, a `str` sub-view `sv.trim()`) must
// INHERIT the receiver's borrow of the real container, not drop it: otherwise the sub-view outlives
// the container borrow and dangles once the intermediate view's own borrow ends. Both were
// ASan-confirmed (heap-use-after-free) before this.
@test
fn view_reborrow_inherits_container() {
    h::expect_err_msg(
        "a sub-slice held across the parent Vector's realloc is rejected",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    v.push(2);\n    v.push(3);\n    let s: []i32 = v[0..3];\n    let sub: []i32 = s[0..2];\n    for i in 0..5000 {\n        v.push(i);\n    }\n    return *sub.get(1);\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    h::expect_err_msg(
        "a str sub-view held across the backing String's mutation is rejected",
        "fn main() i32 {\n    let mut s = String::from_str(\"long enough to be heap allocated for sure yes ok\");\n    let sv = s.as_str();\n    let t = sv.trim();\n    s.push_byte(b'z');\n    return t.len() as i32;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    // Control: a sub-slice finished before the mutation is fine.
    h::expect_ok(
        "a sub-slice used before mutating is fine",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    v.push(2);\n    v.push(3);\n    let s: []i32 = v[0..3];\n    let n = *s[0..2].get(1);\n    v.push(n);\n    return v.len() as i32 - 4;\n}\n",
    );
}

// Adversarial round 3, Family B. A borrow passed for a bare value parameter `x: T` that another
// parameter STORES through (`&mut T` or `&mut C<..T..>`) must outlive that storage's referent: the
// argument-boundary variance rule across a PLAIN FUNCTION boundary (bug6 covered only a method
// receiver). All three were ASan-confirmed (stack-use-after-scope) before this. Sound without any
// annotation because the two parameters share the callee type variable.
@test
fn stored_borrow_through_function() {
    h::expect_err_msg(
        "a &local stored into an outer Vector via a generic fn is rejected",
        "fn push_into<T>(v: &mut Vector<T>, x: T) { v.push(x); }\nfn main() i32 {\n    let mut outer = Vector::<&i32>::new();\n    {\n        let local = 5;\n        push_into(&mut outer, &local);\n    }\n    return **outer.at(0);\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a &local stored into an outer struct field via a generic fn is rejected",
        "struct Cell<T> { pub val: T }\nfn set<T>(c: &mut Cell<T>, x: T) { c.val = x; }\nfn main() i32 {\n    let anchor = 1;\n    let mut c = Cell::<&i32> { val: &anchor };\n    {\n        let inner = 9;\n        set(&mut c, &inner);\n    }\n    return *c.val;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a &local stored through a &mut T slot via a generic fn is rejected",
        "fn stash<T>(dst: &mut T, src: T) { *dst = src; }\nfn main() i32 {\n    let anchor = 1;\n    let mut slot: &i32 = &anchor;\n    {\n        let inner = 9;\n        stash(&mut slot, &inner);\n    }\n    return *slot;\n}\n",
        "borrowed value does not live long enough",
    );
    // Controls: values that outlive the container, and reads, must still compile.
    h::expect_ok(
        "storing borrows that outlive the container through a generic fn is fine",
        "fn push_into<T>(v: &mut Vector<T>, x: T) { v.push(x); }\nfn main() i32 {\n    let a = 10;\n    let b = 20;\n    let mut refs = Vector::<&i32>::new();\n    push_into(&mut refs, &a);\n    push_into(&mut refs, &b);\n    return **refs.at(0) + **refs.at(1) - 30;\n}\n",
    );
    h::expect_ok(
        "a generic fn that only reads its container does not over-reject",
        "fn firstof<T>(v: &Vector<T>) usize { return v.len(); }\nfn main() i32 {\n    let x = 5;\n    let mut v = Vector::<&i32>::new();\n    v.push(&x);\n    {\n        let y = 9;\n        let n = firstof(&v);\n    }\n    return **v.at(0) - 5;\n}\n",
    );
    h::expect_ok(
        "owned values through a generic store are unconstrained",
        "fn push_into<T>(v: &mut Vector<T>, x: T) { v.push(x); }\nfn main() i32 {\n    let mut nums = Vector::<i32>::new();\n    {\n        let x = 5;\n        push_into(&mut nums, x);\n    }\n    return *nums.at(0) - 5;\n}\n",
    );
}

// fn_sig_regions / lifetime elision. A borrow stored into CALLER-VISIBLE data (reachable through a
// `&`/`&mut` parameter) escapes the callee, so it is sound only when the signature DECLARES that the
// stored value outlives the destination. Elision gives each unannotated reference its own independent
// lifetime, so an unannotated cross-parameter store is unprovable and rejected (Rust's rule): the
// region tie cannot catch these because a parameter does not die inside its own body. Writing the
// shared `<'a>` makes them compile, and the call site then enforces it. All the rejected forms below
// were ASan-confirmed (stack-use-after-scope) before this.
@test
fn fn_sig_region_store_escape() {
    // Concrete store into a parameter's reference FIELD: unannotated, so the lifetimes are unrelated.
    h::expect_err_msg(
        "storing a param borrow into a param struct's ref field needs a declared lifetime",
        "struct Slot<'a> { pub r: &'a i32 }\nfn put(s: &mut Slot, x: &i32) { s.r = x; }\nfn main() i32 {\n    let anchor = 1;\n    let mut s = Slot { r: &anchor };\n    {\n        let inner = 9;\n        put(&mut s, &inner);\n    }\n    return *s.r;\n}\n",
        "stored into caller-visible data",
    );
    // Same, through a store CALL rather than an assignment (`v.push(x)` on a parameter container).
    h::expect_err_msg(
        "pushing a param borrow into a param container needs a declared lifetime",
        "fn f(v: &mut Vector<&i32>, x: &i32) { v.push(x); }\nfn main() i32 {\n    let mut vec = Vector::<&i32>::new();\n    {\n        let short = 9;\n        f(&mut vec, &short);\n    }\n    return **vec.at(0);\n}\n",
        "stored into caller-visible data",
    );
    // Annotating the shared lifetime makes the definition legal ...
    h::expect_ok(
        "a declared shared lifetime permits the store",
        "struct Slot<'a> { pub r: &'a i32 }\nfn put<'a>(s: &mut Slot<'a>, x: &'a i32) { s.r = x; }\nfn main() i32 {\n    let a = 5;\n    let mut sl = Slot::<i32> { r: &a };\n    let b = 7;\n    put(&mut sl, &b);\n    return *sl.r - 7;\n}\n",
    );
    h::expect_ok(
        "a declared shared lifetime permits the container store",
        "fn g<'a>(v: &mut Vector<&'a i32>, x: &'a i32) { v.push(x); }\nfn main() i32 {\n    let a = 5;\n    let b = 7;\n    let mut vec = Vector::<&i32>::new();\n    g(&mut vec, &a);\n    g(&mut vec, &b);\n    return **vec.at(0) - 5;\n}\n",
    );
    // ... and the CALL SITE then enforces what the signature declared: a shorter argument is rejected.
    h::expect_err_msg(
        "an annotated API rejects an argument shorter than the container",
        "struct Slot<'a> { pub r: &'a i32 }\nfn put<'a>(s: &mut Slot<'a>, x: &'a i32) { s.r = x; }\nfn main() i32 {\n    let anchor = 1;\n    let mut sl = Slot::<i32> { r: &anchor };\n    {\n        let inner = 9;\n        put(&mut sl, &inner);\n    }\n    return *sl.r;\n}\n",
        "borrowed value does not live long enough",
    );
    // A reborrow of the parameter's own data has exactly the destination's lifetime: always fine.
    h::expect_ok(
        "a store of the container's own data is always fine",
        "struct Slot<'a> { pub r: &'a i32 }\nfn keep<'a>(s: &mut Slot<'a>) { let r = s.r; s.r = r; }\nfn main() i32 {\n    let anchor = 1;\n    let mut sl = Slot { r: &anchor };\n    keep(&mut sl);\n    return *sl.r - 1;\n}\n",
    );
}

// Re-assigning a local whose type CARRIES a borrow without being a bare reference. `let` retains such
// a borrow and the place tie covers a field/index LHS, but a plain identifier LHS matched neither, so
// the stored borrow was released at the end of the statement and its referent could die freely. Both
// forms below were ASan-confirmed (stack-use-after-scope).
//
// Making that tie work required fixing how a borrow's ROOT is chosen: a root that is itself a
// reference binding does not own the data, so leaving its scope destroys the reference, not the
// referent. Without that, borrowing through a `&T` bound from caller-owned data (the pattern all over
// the LSP JSON code) was reported as a dangling store.
@test
fn carrier_rebind_regions() {
    h::expect_err_msg(
        "assigning a struct holding a short borrow into a longer-lived local is rejected",
        "struct Ref<'a> { pub p: &'a i32 }\nfn main() i32 {\n    let anchor = 1;\n    let mut slot = Ref::<i32> { p: &anchor };\n    {\n        let inner = 9;\n        slot = Ref::<i32> { p: &inner };\n    }\n    return *slot.p;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "assigning a borrow-carrying call result into a longer-lived local is rejected",
        "struct Ref<'a> { pub p: &'a i32 }\nfn wrap(x: &i32) Ref<i32> { return Ref::<i32> { p: x }; }\nfn main() i32 {\n    let mut out = Ref::<i32> { p: &0 };\n    {\n        let inner = 9;\n        out = wrap(&inner);\n    }\n    return *out.p;\n}\n",
        "borrowed value does not live long enough",
    );
    // Borrowing THROUGH a reference into caller-owned data: the reference dies at the arm, the data
    // does not. This is the shape the LSP JSON walker uses everywhere.
    h::expect_ok(
        "a view obtained through a reference to caller-owned data outlives that reference",
        "struct J { pub s: String }\nextend J {\n    pub fn value_str(self: &Self, key: str) str { return self.s.as_str(); }\n    pub fn value(self: &Self, key: str) Option<&J> { return Option::<&J>::None; }\n}\nfn f(req: &J) i32 {\n    let mut uri = \"\";\n    switch req.value(\"params\") {\n        Some(td) => {\n            uri = td.value_str(\"uri\");\n        },\n        None => {},\n    }\n    return uri.len() as i32;\n}\n",
    );
    h::expect_ok(
        "re-assigning with a borrow that outlives the local is fine",
        "struct Ref<'a> { pub p: &'a i32 }\nfn main() i32 {\n    let a = 1;\n    let b = 2;\n    let mut slot = Ref::<i32> { p: &a };\n    slot = Ref::<i32> { p: &b };\n    return *slot.p - 2;\n}\n",
    );
}

// A store slot reached through NESTED aggregates resolves its lifetime by mapping each aggregate's
// lifetime params through its instantiation at every hop, so `o.inner.r` with
// `o: &mut Outer<'a>` and `struct Outer<'a> { inner: Inner<'a> }` resolves to `'a`. Only a single hop
// resolved before, so every nested store was rejected however it was annotated.
@test
fn nested_slot_lifetime() {
    h::expect_ok(
        "a nested field chain resolves its slot lifetime through each instantiation",
        "struct Inner<'a> { pub r: &'a i32 }\nstruct Outer<'a> { pub inner: Inner<'a> }\nfn put<'a>(o: &mut Outer<'a>, x: &'a i32) { o.inner.r = x; }\nfn main() i32 {\n    let a = 1;\n    let mut o = Outer::<i32> { inner: Inner::<i32> { r: &a } };\n    put(&mut o, &a);\n    return *o.inner.r - 1;\n}\n",
    );
    h::expect_err_msg(
        "a nested store with unrelated lifetimes is still rejected",
        "struct Inner<'a> { pub r: &'a i32 }\nstruct Outer<'a> { pub inner: Inner<'a> }\nfn put<'a, 'b>(o: &mut Outer<'a>, x: &'b i32) { o.inner.r = x; }\nfn main() i32 {\n    let a = 1;\n    let mut o = Outer::<i32> { inner: Inner::<i32> { r: &a } };\n    put(&mut o, &a);\n    return *o.inner.r - 1;\n}\n",
        "stored into caller-visible data",
    );
    h::expect_err_msg(
        "a type holding a borrowing type must name its lifetime too",
        "struct Inner<'a> { pub r: &'a i32 }\nstruct Outer { pub inner: Inner }\nfn main() i32 {\n    return 0;\n}\n",
        "missing lifetime specifier",
    );
}

// A value parameter shares a region with a storage parameter whenever it mentions that lifetime
// ANYWHERE, not only as the annotation on an outermost reference. `src: Ref<'a>` borrows exactly as
// much as `&'a i32` does, and a local passed for it already HOLDS its borrows (bound at its `let`), so
// the container must adopt those rather than only the call's transient ones. ASan-confirmed before.
@test
fn aggregate_value_arg_regions() {
    h::expect_err_msg(
        "storing a short-lived aggregate through a longer-lived &mut is rejected",
        "struct Ref<'a> { pub p: &'a i32 }\nfn store<'a>(dst: &mut Ref<'a>, src: Ref<'a>) { *dst = src; }\nfn main() i32 {\n    let anchor = 1;\n    let mut long = Ref { p: &anchor };\n    {\n        let short = 9;\n        let s = Ref { p: &short };\n        store(&mut long, s);\n    }\n    return *long.p;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_ok(
        "storing an aggregate that outlives the destination is fine",
        "struct Ref<'a> { pub p: &'a i32 }\nfn store<'a>(dst: &mut Ref<'a>, src: Ref<'a>) { *dst = src; }\nfn main() i32 {\n    let a = 1;\n    let b = 2;\n    let mut long = Ref { p: &a };\n    let s = Ref { p: &b };\n    store(&mut long, s);\n    return *long.p - 2;\n}\n",
    );
}

// Multiple conformances of ONE generic interface at different arguments: `extend X as Conv<i32>`
// and `extend X as Conv<bool>` both providing `conv`. Both must genuinely work: each definition gets
// its own C symbol (the interface instantiation is mangled in, collision-conditionally, so existing
// single-conformance symbols are byte-identical), and the call site resolves by the EXPECTED type
// when the first-found candidate's return does not fit. Before this, the two definitions collided as
// one duplicate C symbol and resolution silently took whichever extend was declared first.
fn multi_conformance_overloads(b: &mut h::ExitBatch) {
    b.add(
        "both conformances callable, selected by expected type",
        "interface Conv<T> { fn conv(self: &Self) T; }\nstruct X { pub v: i32 }\nextend X as Conv<bool> { pub fn conv(self: &Self) bool { return self.v != 0; } }\nextend X as Conv<i32> { pub fn conv(self: &Self) i32 { return self.v; } }\nfn main() i32 {\n    let x = X { v: 3 };\n    let n: i32 = x.conv();\n    let b: bool = x.conv();\n    if b { return n - 3; }\n    return 1;\n}\n",
        0,
    );
    b.add(
        "declaration order does not decide which conformance a typed use gets",
        "interface Conv<T> { fn conv(self: &Self) T; }\nstruct X { pub v: i32 }\nextend X as Conv<i32> { pub fn conv(self: &Self) i32 { return self.v; } }\nextend X as Conv<bool> { pub fn conv(self: &Self) bool { return self.v != 0; } }\nfn main() i32 {\n    let b: bool = x_make().conv();\n    let n: i32 = x_make().conv();\n    if b { return n - 3; }\n    return 1;\n}\nfn x_make() X { return X { v: 3 }; }\n",
        0,
    );
}

// An erasure to a generic interface needs a conformance with the dyn type's own arguments: one with
// other arguments would run its methods on these argument types. Every coercion site checks it.
@test
fn dyn_conformance_needs_the_dyn_arguments() {
    h::expect_err_msg(
        "a borrowed erasure",
        "interface I<T> { fn put(self: &Self, x: T) i32; }\ninterface C<const N: usize> { fn n(self: &Self) usize; }\nstruct F { pub a: i32 }\nextend F as I<i32> { pub fn put(self: &F, x: i32) i32 { return x + self.a; } }\nextend F as C<2> { pub fn n(self: &F) usize { return 2; } }\nfn main() i32 { let f = F { a: 1 }; let d: &dyn I<bool> = &f; return d.put(true); }\n",
        "cannot erase 'F' to '&dyn I<bool>': 'F' conforms to this interface only with other arguments",
    );
    h::expect_err_msg(
        "a mutable erasure",
        "interface I<T> { fn put(self: &Self, x: T) i32; }\ninterface C<const N: usize> { fn n(self: &Self) usize; }\nstruct F { pub a: i32 }\nextend F as I<i32> { pub fn put(self: &F, x: i32) i32 { return x + self.a; } }\nextend F as C<2> { pub fn n(self: &F) usize { return 2; } }\nfn main() i32 { let mut f = F { a: 1 }; let d: &mut dyn I<bool> = &mut f; return 0; }\n",
        "cannot erase 'F' to '&mut dyn I<bool>': 'F' conforms to this interface only with other arguments",
    );
    h::expect_err_msg(
        "an owned erasure",
        "interface I<T> { fn put(self: &Self, x: T) i32; }\ninterface C<const N: usize> { fn n(self: &Self) usize; }\nstruct F { pub a: i32 }\nextend F as I<i32> { pub fn put(self: &F, x: i32) i32 { return x + self.a; } }\nextend F as C<2> { pub fn n(self: &F) usize { return 2; } }\nfn main() i32 { let b: Box<dyn I<bool>> = Box::new(F { a: 1 }); return 0; }\n",
        "cannot erase 'F' to 'Box<dyn I<bool>>': 'F' conforms to this interface only with other arguments",
    );
    h::expect_err_msg(
        "an argument",
        "interface I<T> { fn put(self: &Self, x: T) i32; }\ninterface C<const N: usize> { fn n(self: &Self) usize; }\nstruct F { pub a: i32 }\nextend F as I<i32> { pub fn put(self: &F, x: i32) i32 { return x + self.a; } }\nextend F as C<2> { pub fn n(self: &F) usize { return 2; } }\nfn take(d: &dyn I<bool>) i32 { return d.put(true); }\nfn main() i32 { let f = F { a: 1 }; return take(&f); }\n",
        "cannot erase 'F' to '&dyn I<bool>'",
    );
    h::expect_err_msg(
        "a result",
        "interface I<T> { fn put(self: &Self, x: T) i32; }\ninterface C<const N: usize> { fn n(self: &Self) usize; }\nstruct F { pub a: i32 }\nextend F as I<i32> { pub fn put(self: &F, x: i32) i32 { return x + self.a; } }\nextend F as C<2> { pub fn n(self: &F) usize { return 2; } }\nfn give(f: &F) &dyn I<bool> { return f; }\nfn main() i32 { return 0; }\n",
        "cannot erase 'F' to '&dyn I<bool>'",
    );
    h::expect_err_msg(
        "a struct field",
        "interface I<T> { fn put(self: &Self, x: T) i32; }\ninterface C<const N: usize> { fn n(self: &Self) usize; }\nstruct F { pub a: i32 }\nextend F as I<i32> { pub fn put(self: &F, x: i32) i32 { return x + self.a; } }\nextend F as C<2> { pub fn n(self: &F) usize { return 2; } }\nstruct H<'a> { pub d: &'a dyn I<bool> }\nfn main() i32 { let f = F { a: 1 }; let h = H { d: &f }; return 0; }\n",
        "cannot erase 'F' to '&dyn I<bool>'",
    );
    h::expect_err_msg(
        "a container element",
        "interface I<T> { fn put(self: &Self, x: T) i32; }\ninterface C<const N: usize> { fn n(self: &Self) usize; }\nstruct F { pub a: i32 }\nextend F as I<i32> { pub fn put(self: &F, x: i32) i32 { return x + self.a; } }\nextend F as C<2> { pub fn n(self: &F) usize { return 2; } }\nfn main() i32 { let f = F { a: 1 }; let mut v = Vector::<&dyn I<bool>>::new(); v.push(&f); return 0; }\n",
        "cannot erase 'F' to '&dyn I<bool>'",
    );
    h::expect_err_msg(
        "a const argument",
        "interface I<T> { fn put(self: &Self, x: T) i32; }\ninterface C<const N: usize> { fn n(self: &Self) usize; }\nstruct F { pub a: i32 }\nextend F as I<i32> { pub fn put(self: &F, x: i32) i32 { return x + self.a; } }\nextend F as C<2> { pub fn n(self: &F) usize { return 2; } }\nfn main() i32 { let f = F { a: 1 }; let d: &dyn C<3> = &f; return 0; }\n",
        "cannot erase 'F' to '&dyn C<3>': 'F' conforms to this interface only with other arguments",
    );
    h::expect_err_msg(
        "the note names the other conformance",
        "interface I<T> { fn put(self: &Self, x: T) i32; }\ninterface C<const N: usize> { fn n(self: &Self) usize; }\nstruct F { pub a: i32 }\nextend F as I<i32> { pub fn put(self: &F, x: i32) i32 { return x + self.a; } }\nextend F as C<2> { pub fn n(self: &F) usize { return 2; } }\nfn main() i32 { let f = F { a: 1 }; let d: &dyn I<bool> = &f; return 0; }\n",
        "a conformance with other arguments is declared here",
    );
    h::expect_err_msg(
        "a generic function's type parameter",
        "interface I<T> { fn put(self: &Self, x: T) i32; }\ninterface C<const N: usize> { fn n(self: &Self) usize; }\nstruct F { pub a: i32 }\nextend F as I<i32> { pub fn put(self: &F, x: i32) i32 { return x + self.a; } }\nextend F as C<2> { pub fn n(self: &F) usize { return 2; } }\nstruct W<T> { pub v: T }\nextend W<i32> as I<i32> { pub fn put(self: &W<i32>, x: i32) i32 { return x; } }\nfn gen<T>(w: &W<T>) &dyn I<T> { return w; }\nfn main() i32 { return 0; }\n",
        "mismatched types: expected '&dyn I<T>', found '&W<T>'",
    );
}

// A parenthesized result list is a tuple: a call is a value with members.
fn results_are_tuples(b: &mut h::ExitBatch) {
    b.add(
        "members of a call's tuple",
        "fn two() (i32, i32) { return (1, 2); }\nfn dup<T: Copy>(a: T) (T, T) { return (a, a); }\nfn main() i32 { return two().1 + dup(3).0 - 5; }\n",
        0,
    );
}

// Compile-time evaluation build errors: unsupported `const fn` operations and non-folding
// scalar union reads of another width.
@test
fn const_eval_build_errors() {
    let mut b = cli::Batch::new("", "");
    b.add(
        "a pointer converted to an address",
        "const fn f() i64 {\n    let v = Vector::<i64>::new();\n    return v.as_ptr() as usize as i64;\n}\nconst A: i64 = f();\nfn main() i32 { return A as i32; }\n",
        "a 'const fn' hit an operation the compile-time evaluator does not support: a conversion (",
    );
    b.add(
        "a member of another width does not fold",
        "union Mixed {\n    pub f: f64,\n    pub u: u32,\n}\nfn low() u32 {\n    let m = Mixed { f: 1.5 };\n    return m.u;\n}\nconst L: u32 = low();\nfn main() i32 {\n    return L as i32;\n}\n",
        "the initializer does not fold to a constant",
    );
    h::expect_build_errs(b);
}

const RESULTS_ARE_VALUES_PRE: str = "fn two() (usize, usize) { return (1, 2); }\nfn one(t: (usize, usize)) usize { return t.0; }\n";

// A tuple return is a first-class value: it binds, passes as an argument, compares, forwards and discards.
fn results_are_values(b: &mut h::ExitBatch) {
    let mut src = String::from_str(RESULTS_ARE_VALUES_PRE);
    src.push_str(
        "fn fwd() (usize, usize) { return two(); }\nfn main() i32 {\n    assert_eq(two(), (1usize, 2usize));\n    let x = two();\n    let y: (usize, usize) = if true { two() } else { (0, 0) };\n    two();\n    unsafe two();\n    let (a, b) = fwd();\n    return (a + b + one(two()) + x.1 + y.0 + (two() == (1usize, 2usize)) as usize) as i32 - 8;\n}\n",
    );
    b.add("results bound, passed, compared, forwarded and discarded", &src, 0);
}

const CONFORMANCE_METHODS_ARE_INTERFACE_MEMBERS_IF: str = "interface Base { fn base(self: &Self) i32; }\ninterface Top: Base { fn top(self: &Self) i32; fn twice(self: &Self) i32 { return self.top() * 2; } }\nstruct S { pub a: i32 }\n";

// Every method of a conformance block is a member of its interface (a superinterface's methods are its
// own conformance's); a helper belongs in a plain `extend`.
@test
fn conformance_methods_are_interface_members() {
    h::expect_err_msg(
        "a helper in a conformance block",
        format(
            "{}extend S as Base {{\n    fn base(self: &S) i32 {{ return self.a; }}\n    fn helper(self: &S) i32 {{ return 1; }}\n}}\nfn main() i32 {{ return 0; }}\n",
            CONFORMANCE_METHODS_ARE_INTERFACE_MEMBERS_IF,
        ).as_str(),
        "'helper' is not a member of interface 'Base': define it in a plain 'extend' of the type",
    );
    h::expect_err_msg(
        "a superinterface's method in the sub-interface's block",
        format(
            "{}extend S as Base {{\n    fn base(self: &S) i32 {{ return self.a; }}\n}}\nextend S as Top {{\n    fn top(self: &S) i32 {{ return 1; }}\n    fn base(self: &S) i32 {{ return 2; }}\n}}\nfn main() i32 {{ return 0; }}\n",
            CONFORMANCE_METHODS_ARE_INTERFACE_MEMBERS_IF,
        ).as_str(),
        "'base' is not a member of interface 'Top': define it in a plain 'extend' of the type",
    );
}

fn conformance_methods_are_interface_members_cases(b: &mut h::ExitBatch) {
    b.add(
        "members and an overridden default, with the superinterface's own block",
        format(
            "{}extend S as Base {{\n    fn base(self: &S) i32 {{ return self.a; }}\n}}\nextend S as Top {{\n    fn top(self: &S) i32 {{ return self.a + 1; }}\n    fn twice(self: &S) i32 {{ return 7; }}\n}}\nextend S {{\n    fn helper(self: &S) i32 {{ return 1; }}\n}}\nfn main() i32 {{\n    let s = S {{ a: 2 }};\n    return s.base() + s.top() + s.twice() + s.helper() - 13;\n}}\n",
            CONFORMANCE_METHODS_ARE_INTERFACE_MEMBERS_IF,
        ).as_str(),
        0,
    );
}

// A reference casts only to a pointer to its own referent type; a view as another type is a second
// cast, from that pointer, so the reinterpretation is written out.
@test
fn reference_casts_keep_the_referent_type() {
    h::expect_err_msg(
        "a reference cast that changes the pointee type",
        "fn main() i32 { let mut seen = 0; let p = (&mut seen) as *mut usize; unsafe *p = 1; return seen; }\n",
        "a reference to 'i32' casts only to a pointer to 'i32': cast to '*mut i32' first, then to '*mut usize'",
    );
    h::expect_err_msg(
        "an array reference cast to its element pointer",
        "fn main() i32 { let a: [u8; 4] = [1, 2, 3, 4]; let p = (&a) as *const u8; return unsafe *p as i32; }\n",
        "a reference to '[u8; 4]' casts only to a pointer to '[u8; 4]': cast to '*const [u8; 4]' first, then to '*const u8'",
    );
}

fn reference_casts_keep_the_referent_type_cases(b: &mut h::ExitBatch) {
    b.add(
        "the referent's pointer, then a pointer cast",
        "fn main() i32 {\n    let mut x: u32 = 0;\n    let p = ((&mut x) as *mut u32) as *mut u8;\n    unsafe *p = 7;\n    let a: [u8; 4] = [1, 2, 3, 4];\n    let q = (&a[1]) as *const u8;\n    let r = (&a) as *const [u8; 4];\n    return (x as i32 - 7) + (unsafe *q as i32 - 2) + (unsafe (*r)[3] as i32 - 4);\n}\n",
        0,
    );
}

// A reference argument converts to a pointer parameter, so its referent binds the pointee's generic
// parameter; a shared reference still does not convert to `*mut T`.
@test
fn reference_arguments_bind_pointer_parameters() {
    h::expect_err_msg(
        "a shared reference is no *mut T",
        "fn rd<T: Copy>(p: *mut T) T { return unsafe *p; }\nfn main() i32 { let x: u64 = 5; return rd(&x) as i32; }\n",
        "mismatched types: expected '*mut u64', found '&u64'",
    );
}

fn reference_arguments_bind_pointer_parameters_cases(b: &mut h::ExitBatch) {
    b.add(
        "a reference binds *const T",
        "fn rd<T: Copy>(p: *const T) T { return unsafe *p; }\nfn wr<T: Copy>(p: *mut T, v: T) { unsafe *p = v; }\nfn main() i32 {\n    let x: u64 = 5;\n    let mut y: u16 = 0;\n    wr(&mut y, 7);\n    return (rd(&x) - 5) as i32 + (y - 7) as i32;\n}\n",
        0,
    );
}

// A `fn` value and a `dyn fn` compare every result: a function with several results never matches a
// signature with other results or with none.
@test
fn fn_types_compare_every_result() {
    h::expect_err_msg(
        "a dyn fn with other results",
        "fn two(x: i32) (i32, i32) { return (x, x); }\nfn main() i32 { let d: &dyn fn(i32) (bool, bool) = two; return 0; }\n",
        "mismatched types: expected '&dyn fn(i32) (bool, bool)', found 'fn(i32) (i32, i32)'",
    );
    h::expect_err_msg(
        "a dyn fn with no result",
        "fn two(x: i32) (i32, i32) { return (x, x); }\nfn main() i32 { let d: &dyn fn(i32) = two; return 0; }\n",
        "mismatched types: expected '&dyn fn(i32)', found 'fn(i32) (i32, i32)'",
    );
    h::expect_err_msg(
        "a dyn fn with several results from a function with none",
        "fn none(x: i32) {}\nfn main() i32 { let d: &dyn fn(i32) (i32, i32) = none; return 0; }\n",
        "mismatched types: expected '&dyn fn(i32) (i32, i32)', found 'fn(i32)'",
    );
    h::expect_err_msg(
        "a fn pointer with other results",
        "fn two(x: i32) (i32, i32) { return (x, x); }\nfn main() i32 { let f: fn(i32) (bool, bool) = two; return 0; }\n",
        "mismatched types: expected 'fn(i32) (bool, bool)', found 'fn(i32) (i32, i32)'",
    );
    h::expect_err_msg(
        "a dyn fn with another parameter",
        "fn inc(x: i32) i32 { return x + 1; }\nfn main() i32 { let d: &dyn fn(bool) i32 = inc; return 0; }\n",
        "mismatched types: expected '&dyn fn(bool) i32', found 'fn(i32) i32'",
    );
    h::expect_err_msg(
        "a boxed dyn fn with another result",
        "fn main() i32 { let c = |x: i32| x + 1; let b: Box<dyn fn(i32) bool> = Box::new(c); return 0; }\n",
        "mismatched types: expected 'Box<dyn fn(i32) bool>'",
    );
}

// Overload selection over several conformances checks an argument the peek cannot type before it
// declares a tie; a tie that survives the argument types stays an ambiguity error.
@test
fn conformance_selection_checks_arguments() {
    h::expect_ok(
        "a field argument selects the conformance",
        "interface I<T> { fn put(self: &Self, x: T) i32; }\nstruct P { pub a: i32, pub b: bool }\nextend P as I<i32> { pub fn put(self: &P, x: i32) i32 { return x; } }\nextend P as I<bool> { pub fn put(self: &P, x: bool) i32 { return 1; } }\nfn main() i32 { let p = P { a: 1, b: true }; return p.put(p.a) + p.put(p.b) + p.put(true); }\n",
    );
    h::expect_err_msg(
        "a tie the argument's type does not break",
        "interface A { fn m(self: &Self, x: i32) i32; }\ninterface B { fn m(self: &Self, x: i32) i32; }\nstruct V { pub a: i32 }\nextend V as A { pub fn m(self: &V, x: i32) i32 { return x + 1; } }\nextend V as B { pub fn m(self: &V, x: i32) i32 { return x + 2; } }\nfn main() i32 { let v = V { a: 1 }; return v.m(v.a); }\n",
        "ambiguous call: two candidates for 'm' fit equally well",
    );
    h::expect_err_msg(
        "an argument no candidate takes",
        "interface I<T> { fn put(self: &Self, x: T) i32; }\nstruct P { pub a: i32, pub s: str }\nextend P as I<i32> { pub fn put(self: &P, x: i32) i32 { return x; } }\nextend P as I<bool> { pub fn put(self: &P, x: bool) i32 { return 1; } }\nfn main() i32 { let p = P { a: 1, s: \"x\" }; return p.put(p.s); }\n",
        "mismatched types",
    );
}

// Higher-ranked bounds and lifetime-parameterised associated types, semantically. An HRTB fn value
// works for EVERY lifetime, so calls at different scopes are fine while a result borrowing a local
// still cannot escape: the existing region machinery composes with the ranking. An interface's
// `type Item<'a>;` is a shape contract the impl must match in lifetime and type arity, and a
// lifetime-parameterised type ALIAS must not launder a region.
@test
fn hrtb_and_gat_semantics() {
    h::expect_ok(
        "an HRTB fn applies at two different scopes",
        "fn apply<F: for<'a> fn(&'a i32) i32>(f: F, x: &i32) i32 { return f(x); }\nfn double(v: &i32) i32 { return *v * 2; }\nfn main() i32 {\n    let a = 10;\n    let mut acc = apply(double, &a);\n    {\n        let b = 11;\n        acc = acc + apply(double, &b);\n    }\n    return acc - 42;\n}\n",
    );
    h::expect_err_msg(
        "an HRTB identity result still cannot outlive its argument",
        "fn ident(x: &i32) &i32 { return x; }\nfn main() i32 {\n    let mut keep: &i32 = &0;\n    {\n        let local = 9;\n        let f: fn(&i32) &i32 = ident;\n        keep = f(&local);\n    }\n    return *keep;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a fn returning a borrow with no input lifetime to elide from is rejected",
        "const G: i32 = 7;\nfn pick<F: for<'a> fn(&'a i32) &'a i32>(f: F) &i32 {\n    return &G;\n}\nfn main() i32 {\n    return 0;\n}\n",
        "which input it borrows from cannot be inferred",
    );
    h::expect_ok(
        "an impl providing the associated type at matching arity conforms",
        "interface Lend {\n    type Item<'a>;\n}\nstruct Holder { pub v: i32 }\nextend Holder as Lend {\n    type Item<'a> = &'a i32;\n}\nfn main() i32 {\n    let h = Holder { v: 1 };\n    return h.v - 1;\n}\n",
    );
    h::expect_err_msg(
        "an impl at the wrong lifetime arity is rejected",
        "interface Lend {\n    type Item<'a>;\n}\nstruct Holder { pub v: i32 }\nextend Holder as Lend {\n    type Item = i32;\n}\nfn main() i32 {\n    let h = Holder { v: 1 };\n    return h.v - 1;\n}\n",
        "does not match the interface",
    );
    h::expect_err_msg(
        "an impl omitting a required associated type is rejected",
        "interface Lend {\n    type Item<'a>;\n}\nstruct Holder { pub v: i32 }\nextend Holder as Lend { }\nfn main() i32 {\n    let h = Holder { v: 1 };\n    return h.v - 1;\n}\n",
        "missing associated type",
    );
    h::expect_ok(
        "a lifetime-parameterised type alias round-trips a borrow",
        "type IntRef<'a> = &'a i32;\nfn first<'a>(x: IntRef<'a>) IntRef<'a> { return x; }\nfn main() i32 {\n    let v = 7;\n    return *first(&v) - 7;\n}\n",
    );
    h::expect_err_msg(
        "a lifetime-parameterised alias does not launder a region",
        "type IntRef<'a> = &'a i32;\nstruct Slot<'a> { pub r: IntRef<'a> }\nfn put<'a>(s: &mut Slot<'a>, x: IntRef<'a>) { s.r = x; }\nfn main() i32 {\n    let anchor = 1;\n    let mut sl = Slot { r: &anchor };\n    {\n        let inner = 9;\n        put(&mut sl, &inner);\n    }\n    return *sl.r;\n}\n",
        "borrowed value does not live long enough",
    );
}

// Lifetime elision, Rust's three rules. Rule 1 is structural (every elided input position is its own
// lifetime). Rules 2 and 3 say which lifetime an elided OUTPUT takes: with exactly one input position
// it takes that one, and a `self` receiver wins over everything. When neither applies the output's
// region is unconstrained (a caller cannot tell what it borrows) so it must be written.
@test
fn lifetime_elision() {
    h::expect_err_msg(
        "two borrowing inputs cannot determine the output lifetime",
        "fn pick(a: &i32, b: &i32) &i32 { return a; }\nfn main() i32 {\n    return 0;\n}\n",
        "which input it borrows from cannot be inferred",
    );
    h::expect_ok(
        "rule 2: a single input lifetime is given to the output",
        "fn first(a: &i32) &i32 { return a; }\nfn main() i32 {\n    let x = 1;\n    return *first(&x) - 1;\n}\n",
    );
    h::expect_ok(
        "rule 3: a self receiver gives the output its lifetime",
        "struct B { pub v: i32 }\nextend B { pub fn get(self: &Self, k: &i32) &i32 { return &self.v; } }\nfn main() i32 {\n    let b = B { v: 7 };\n    let k = 1;\n    return *b.get(&k) - 7;\n}\n",
    );
    h::expect_ok(
        "naming the lifetime explicitly resolves the ambiguity",
        "fn pick<'a>(a: &'a i32, b: &i32) &'a i32 { return a; }\nfn main() i32 {\n    let x = 1;\n    let y = 2;\n    return *pick(&x, &y) - 1;\n}\n",
    );
    h::expect_ok(
        "a borrow of a global is 'static",
        "const G: i32 = 7;\nfn ok() &'static i32 { return &G; }\nfn main() i32 {\n    return *ok() - 7;\n}\n",
    );
}

// A returned slice borrows like `&T`: the same elision rules, with `[]'a T` naming its lifetime.
@test
fn slice_lifetime_elision() {
    let msg = "error: missing lifetime specifier: this return type borrows, but which input it borrows from cannot be inferred\n--> <harness>:";
    h::expect_err_msg(
        "two borrowing inputs cannot determine a slice output",
        "struct V { pub b: Vector<u8> }\nfn pick(a: &V, b: &V) []u8 { let _ = b; return a.b[0..1]; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}2:23", msg).as_str(),
    );
    h::expect_err_msg(
        "two slice inputs cannot determine a slice output",
        "fn pick(a: []u8, b: []u8) []u8 { let _ = b; return a; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}1:27", msg).as_str(),
    );
    h::expect_err_msg(
        "a slice output with no input lifetime must be named",
        "const A: [u8; 2] = [1, 2];\nfn all() []u8 { return A; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}2:10", msg).as_str(),
    );
    h::expect_err_msg(
        "a slice inside a returned aggregate elides like a reference",
        "fn pick(a: &i32, b: &i32) Option<[]u8> { let _ = a; let _ = b; return Option::<[]u8>::None; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}1:27", msg).as_str(),
    );
    h::expect_ok(
        "rule 2: a single input lifetime is given to the slice output",
        "fn tail(a: []u8) []u8 { return a[1..]; }\nfn main() i32 {\n    let v: [u8; 2] = [1, 2];\n    return tail(v)[0] as i32 - 2;\n}\n",
    );
    h::expect_ok(
        "rule 3: a self receiver gives the slice output its lifetime",
        "struct V { pub b: Vector<u8> }\nextend V { pub fn head(self: &Self, k: &i32) []u8 { let _ = k; return self.b[0..0]; } }\nfn main() i32 {\n    let v = V { b: Vector::<u8>::new() };\n    let k = 1;\n    return v.head(&k).len() as i32;\n}\n",
    );
    h::expect_ok(
        "naming the slice lifetime resolves the ambiguity",
        "fn pick<'a>(a: []'a u8, b: []u8) []'a u8 { let _ = b; return a; }\nfn main() i32 {\n    let x: [u8; 1] = [3];\n    let y: [u8; 1] = [4];\n    return pick(x, y)[0] as i32 - 3;\n}\n",
    );
    h::expect_ok(
        "a 'static slice needs no input",
        "const A: [str<'static>; 2] = [\"a\", \"b\"];\nfn all() []'static str<'static> { return A; }\nfn main() i32 {\n    return all().len() as i32 - 2;\n}\n",
    );
    h::expect_err_msg(
        "a named slice output does not borrow from an unrelated input",
        "fn pick<'a, 'b>(a: []'a u8, b: []'b u8) []'a u8 { let _ = a; return b; }\nfn main() i32 {\n    return 0;\n}\n",
        "lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime",
    );
    h::expect_err_msg(
        "the result keeps only the named input borrowed",
        "fn pick<'a>(a: []'a u8, b: []u8) []'a u8 { let _ = b; return a; }\nfn main() i32 {\n    let mut x = Vector::<u8>::new();\n    let mut y = Vector::<u8>::new();\n    x.push(1);\n    y.push(2);\n    let t = pick(x[0..1], y[0..1]);\n    y.push(3);\n    x.push(4);\n    return t[0] as i32;\n}\n",
        "error: cannot borrow this value as mutable while it is already borrowed as immutable\n--> <harness>:9:5",
    );
}

// `'static` is the universal region: it outlives every other, needs no signature entry, and nothing
// else outlives it. Rust's rule, and the prerequisite for `T: 'static` bounds meaning anything.
@test
fn static_region() {
    h::expect_ok(
        "'static outlives a signature lifetime",
        "struct Slot<'a> { pub r: &'a i32 }\nfn put<'a>(s: &mut Slot<'a>, x: &'static i32) { s.r = x; }\nfn main() i32 {\n    let a = 1;\n    let s = Slot { r: &a };\n    return *s.r - 1;\n}\n",
    );
    h::expect_err_msg(
        "a signature lifetime does not outlive 'static",
        "struct Slot { pub r: &'static i32 }\nfn put<'a>(s: &mut Slot, x: &'a i32) { s.r = x; }\nconst K: i32 = 1;\nfn main() i32 {\n    let s = Slot { r: &K };\n    return *s.r - 1;\n}\n",
        "this argument's lifetime is not declared to outlive 'static",
    );
}

// `T: 'a` bounds were parsed and IGNORED, so a callee could rely on a guarantee the caller never had
// to meet. The checkable case is `T: 'static`: the argument's type must then carry no borrow, since
// nothing borrowed from a local outlives the program.
@test
fn type_outlives_bounds() {
    h::expect_err_msg(
        "passing a borrow for a T declared ': 'static' is rejected (where clause)",
        "fn keep<T>(x: T) where T: 'static { }\nfn main() i32 {\n    let a = 1;\n    keep(&a);\n    return 0;\n}\n",
        "must satisfy 'static",
    );
    h::expect_err_msg(
        "passing a borrow for a T declared ': 'static' is rejected (inline bound)",
        "fn keep<T: 'static>(x: T) { }\nfn main() i32 {\n    let a = 1;\n    keep(&a);\n    return 0;\n}\n",
        "must satisfy 'static",
    );
    h::expect_ok(
        "an owned value satisfies 'static",
        "fn keep<T>(x: T) where T: 'static { }\nfn main() i32 {\n    keep(5);\n    return 0;\n}\n",
    );
}

// A reference stored in an aggregate must NAME a lifetime the aggregate declares (or `'static`):
// Rust's "missing lifetime specifier". Without it the field's region is unrelated to anything the type
// says, so no caller can reason about how long the aggregate may be kept.
@test
fn field_lifetime_required() {
    h::expect_err_msg(
        "a reference field with no lifetime is rejected",
        "struct S { pub r: &i32 }\nfn main() i32 {\n    let a = 1;\n    let s = S { r: &a };\n    return *s.r - 1;\n}\n",
        "missing lifetime specifier",
    );
    h::expect_ok(
        "naming a declared lifetime is accepted",
        "struct S<'a> { pub r: &'a i32 }\nfn main() i32 {\n    let a = 1;\n    let s = S { r: &a };\n    return *s.r - 1;\n}\n",
    );
    h::expect_ok(
        "borrowing for 'static is accepted",
        "struct S { pub r: &'static i32 }\nfn main() i32 {\n    return 0;\n}\n",
    );
    h::expect_err_msg(
        "a reference nested in a generic argument also needs a lifetime",
        "struct S { pub v: Vector<&i32> }\nfn main() i32 {\n    return 0;\n}\n",
        "missing lifetime specifier",
    );
    // A field whose TYPE borrows (`str`, a view, any lifetime-carrying aggregate) must name the
    // lifetime it borrows for, exactly as a bare reference must: otherwise a type could hold a view of
    // data with no declared relationship to its own lifetime.
    h::expect_err_msg(
        "a view-typed field with no lifetime is rejected",
        "struct Holder { pub s: str }\nfn main() i32 {\n    return 0;\n}\n",
        "missing lifetime specifier",
    );
    h::expect_ok(
        "naming the view's lifetime is accepted",
        "struct Holder<'a> { pub s: str<'a> }\nfn main() i32 {\n    return 0;\n}\n",
    );
}

// Every lifetime position of a field names a lifetime its type declares (or `'static`): a slice like
// a reference, positions inside tuples, and the lifetime arguments of a borrowing aggregate.
@test
fn field_lifetime_positions() {
    h::expect_err_msg(
        "a slice field with no lifetime is rejected",
        "struct A { pub s: []u8 }\nfn main() i32 {\n    return 0;\n}\n",
        "error: missing lifetime specifier: a slice stored in a type must name a lifetime the type declares\n--> <harness>:1:19",
    );
    h::expect_err_msg(
        "a reference inside a tuple field needs a lifetime",
        "struct A { pub t: (i32, &u8) }\nfn main() i32 {\n    return 0;\n}\n",
        "error: missing lifetime specifier: a reference stored in a type must name a lifetime the type declares\n--> <harness>:1:25",
    );
    h::expect_err_msg(
        "a borrowing aggregate field cannot name an undeclared lifetime",
        "struct A { pub s: Slice<'b, u8> }\nfn main() i32 {\n    return 0;\n}\n",
        "error: use of undeclared lifetime name `'b`\n--> <harness>:1:25",
    );
}

fn field_lifetime_positions_cases(b: &mut h::ExitBatch) {
    b.add(
        "declared and 'static lifetimes in slice, tuple and aggregate fields are accepted",
        "const G: [u8; 2] = [1u8, 2u8];\nstruct A<'a> { pub s: []'a u8, pub t: (i32, &'a u8), pub u: Slice<'static, u8> }\nfn main() i32 {\n    let x: [u8; 1] = [7u8];\n    let a = A { s: x[0..1], t: (1, &x[0]), u: G[0..2] };\n    return (a.s[0] + *a.t.1) as i32 - 14 + a.u.len() as i32 - 2;\n}\n",
        0,
    );
}

// A lifetime name must be declared by an enclosing item (the function, its extend or interface, the
// type or alias) or by a `for<..>` bound; `'static` and `'_` always resolve.
@test
fn undeclared_lifetime_rejected() {
    h::expect_err_msg(
        "a function parameter and result",
        "fn f(a: &'b u8) &'b u8 { return a; }\nfn main() i32 {\n    return 0;\n}\n",
        "error: use of undeclared lifetime name `'b`\n--> <harness>:1:10",
    );
    h::expect_err_msg(
        "a method naming neither its own nor its extend's lifetimes",
        "struct S<'a> { pub r: &'a u8 }\nextend<'a> S<'a> {\n    fn f(self: &Self, x: &'d u8) &'a u8 { let _ = x; return self.r; }\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: use of undeclared lifetime name `'d`\n--> <harness>:3:27",
    );
    h::expect_err_msg(
        "an extend header",
        "struct S<'a> { pub r: &'a u8 }\nextend S<'e> {}\nfn main() i32 {\n    return 0;\n}\n",
        "error: use of undeclared lifetime name `'e`\n--> <harness>:2:10",
    );
    h::expect_err_msg(
        "a type alias",
        "type T = &'g u8;\nfn main() i32 {\n    return 0;\n}\n",
        "error: use of undeclared lifetime name `'g`\n--> <harness>:1:11",
    );
    h::expect_err_msg(
        "a where clause bound",
        "fn w<U>(u: U) where U: 'h { let _ = u; }\nfn main() i32 {\n    return 0;\n}\n",
        "error: use of undeclared lifetime name `'h`\n--> <harness>:1:24",
    );
    h::expect_err_msg(
        "a lifetime param's outlives bound",
        "fn f<'x: 'z>(a: &'x u8) { let _ = a; }\nfn main() i32 {\n    return 0;\n}\n",
        "error: use of undeclared lifetime name `'z`\n--> <harness>:1:10",
    );
    h::expect_err_msg(
        "a closure parameter annotation",
        "fn main() i32 {\n    let c = |p: &'k u8| *p;\n    let _ = c;\n    return 0;\n}\n",
        "error: use of undeclared lifetime name `'k`\n--> <harness>:2:18",
    );
    h::expect_ok(
        "declared, extend, `for<..>`, 'static and '_ lifetimes resolve",
        "struct S<'a> { pub r: &'a u8 }\nextend<'a> S<'a> {\n    fn get(self: &Self) &'a u8 { return self.r; }\n    fn m<'c>(self: &Self, x: &'c u8) &'c u8 { let _ = self; return x; }\n}\nfn st(x: &'static u8) &'static u8 { return x; }\nfn un(x: &'_ u8) &'_ u8 { return x; }\nfn hr<F>(f: F) where F: for<'q> fn(&'q u8) &'q u8 { let _ = f; }\nfn lb<'x, 'y: 'x>(a: &'x u8, b: &'y u8) { let _ = a; let _ = b; }\nconst K: u8 = 2;\nfn main() i32 {\n    let v: u8 = 1;\n    let s = S { r: &v };\n    let _ = s.get();\n    let _ = s.m(&v);\n    let _ = st(&K);\n    let _ = un(&v);\n    return 0;\n}\n",
    );
}

// Elision walks every aggregate argument position, tuples included, on both sides of a signature;
// `Self` names the lifetimes its extend declares, so it is never an elided position.
@test
fn tuple_lifetime_elision() {
    h::expect_err_msg(
        "a reference inside a returned tuple elides like a bare one",
        "fn f(a: &i32, b: &i32) Option<(i32, &i32)> { let _ = a; let _ = b; return Option::None; }\nfn main() i32 {\n    return 0;\n}\n",
        "error: missing lifetime specifier: this return type borrows, but which input it borrows from cannot be inferred\n--> <harness>:1:24",
    );
}

fn tuple_lifetime_elision_cases(b: &mut h::ExitBatch) {
    b.add(
        "a named tuple output and a tuple input's single position are accepted",
        "fn f<'a>(a: &'a i32, b: &i32) Option<(i32, &'a i32)> { let _ = b; return Option::Some((1, a)); }\nfn second(p: (i32, &i32)) &i32 { return p.1; }\nfn main() i32 {\n    let x = 3;\n    let y = 4;\n    let t = f(&x, &y).unwrap();\n    return *second(t) - 3;\n}\n",
        0,
    );
    b.add(
        "a Self return names the extend's lifetimes",
        "struct V<'a> { pub r: &'a i32 }\nextend<'a> V<'a> { pub fn pick(a: &'a i32, b: &i32) Self { let _ = b; return V { r: a }; } }\nfn main() i32 {\n    let x = 1;\n    let y = 2;\n    return *V::pick(&x, &y).r - 1;\n}\n",
        0,
    );
}

const ANONYMOUS_LIFETIME_IS_ELIDED_MISSING: str = "error: missing lifetime specifier: this return type borrows, but which input it borrows from cannot be inferred\n--> <harness>:";

// `'_` is an elided lifetime at every occurrence: a fresh region in an input, the elided output in the
// result (the elision rules decide it), and nothing ties two `'_` positions together.
@test
fn anonymous_lifetime_is_elided() {
    h::expect_err_msg(
        "two '_ inputs cannot determine a '_ output",
        "fn pick(a: &'_ u8, b: &'_ u8) &'_ u8 { let _ = b; return a; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}1:31", ANONYMOUS_LIFETIME_IS_ELIDED_MISSING).as_str(),
    );
    h::expect_err_msg(
        "two elided inputs cannot determine an aggregate's '_ argument",
        "struct R<'a> { pub r: &'a i32 }\nfn mk(x: &i32, y: &i32) R<'_> { let _ = y; return R { r: x }; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}2:25", ANONYMOUS_LIFETIME_IS_ELIDED_MISSING).as_str(),
    );
    h::expect_err_msg(
        "a '_ output of a self method is the receiver's region, not another '_ input's",
        "struct S { pub v: u8 }\nextend S { fn bad(self: &'_ S, b: &'_ u8) &'_ u8 { let _ = self; return b; } }\nfn main() i32 {\n    return 0;\n}\n",
        "error: lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime\n--> <harness>:2:73",
    );
    h::expect_err_msg(
        "a '_ output borrows its single input at the call site",
        "fn one(a: &'_ mut u8) &'_ u8 { return a; }\nfn main() i32 {\n    let mut x = 1u8;\n    let r = one(&mut x);\n    x = 2;\n    return *r as i32;\n}\n",
        "error: cannot assign to this value while it is borrowed\n--> <harness>:5:5",
    );
}

fn anonymous_lifetime_is_elided_cases(b: &mut h::ExitBatch) {
    b.add(
        "'_ in single-input signatures and in an extend header is accepted",
        "struct R<'a> { pub r: &'a i32 }\nextend R<'_> { pub fn peek(self: &Self) &'_ i32 { return self.r; } }\nfn one(a: &'_ i32) &'_ i32 { return a; }\nfn mk(x: &'_ i32) R<'_> { return R { r: x }; }\nfn main() i32 {\n    let x = 7;\n    let r = mk(&x);\n    return *one(&x) + *r.peek() - 14;\n}\n",
        0,
    );
}

const RETURN_LIFETIME_ELIDED_INPUTS_MSG: str = "error: lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime\n--> <harness>:";

// An elided input lifetime is its own anonymous region: only `'static` outlives it, and it outlives no
// named lifetime and no other input's region. An elided output is the elision source's region.
@test
fn return_lifetime_elided_inputs() {
    h::expect_err_msg(
        "an elided reference input is not the named output lifetime",
        "fn bad<'a>(a: &'a u8, b: &u8) &'a u8 { let _ = a; return b; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}1:58", RETURN_LIFETIME_ELIDED_INPUTS_MSG).as_str(),
    );
    h::expect_err_msg(
        "an elided slice input is not the named output lifetime",
        "fn bad<'a>(a: []'a u8, b: []u8) []'a u8 { let _ = a; return b; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}1:61", RETURN_LIFETIME_ELIDED_INPUTS_MSG).as_str(),
    );
    h::expect_err_msg(
        "an elided lifetime argument is not the named output lifetime",
        "fn bad<'a>(a: str<'a>, b: str) str<'a> { let _ = a; return b; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}1:60", RETURN_LIFETIME_ELIDED_INPUTS_MSG).as_str(),
    );
    h::expect_err_msg(
        "an elided output takes the receiver's lifetime, not another input's",
        "struct S { pub v: u8 }\nextend S { pub fn get(self: &Self, b: &u8) &u8 { return b; } }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}2:57", RETURN_LIFETIME_ELIDED_INPUTS_MSG).as_str(),
    );
}

fn return_lifetime_elided_inputs_cases(b: &mut h::ExitBatch) {
    b.add(
        "'static outlives a named and an elided output",
        "const G: u8 = 1;\nfn st<'a>(a: &'a u8, b: &'static u8) &'a u8 { let _ = a; return b; }\nstruct S { pub v: u8 }\nextend S { pub fn get(self: &Self, b: &'static u8) &u8 { return b; } }\nfn main() i32 {\n    let x = 1u8;\n    let s = S { v: 0u8 };\n    return (*st(&x, &G) + *s.get(&G)) as i32 - 2;\n}\n",
        0,
    );
}

const CALL_UNIVERSAL_REGIONS_MSG: str = "error: borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive\n--> <harness>:";

// A call relates the caller's own parameter lifetimes (universal regions) through the callee's
// signature: a lifetime the callee's `&mut` storage pointee names is exactly the caller's lifetime at
// that position, and every argument stored under it must outlive that lifetime.
@test
fn call_universal_regions() {
    h::expect_err_msg(
        "an elided argument lifetime does not outlive the storage's",
        "fn put<'y>(v: &mut Vector<&'y i32>, e: &'y i32) { v.push(e); }\nfn fill<'x>(w: &mut Vector<&'x i32>, a: &i32) { put(w, a); }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}2:56", CALL_UNIVERSAL_REGIONS_MSG).as_str(),
    );
    h::expect_err_msg(
        "an unrelated named argument lifetime does not outlive the storage's",
        "fn put<'y>(v: &mut Vector<&'y i32>, e: &'y i32) { v.push(e); }\nfn fill<'x, 'z>(w: &mut Vector<&'x i32>, a: &'z i32) { put(w, a); }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}2:63", CALL_UNIVERSAL_REGIONS_MSG).as_str(),
    );
    h::expect_err_msg(
        "the stored lifetime is matched by position, not by the argument's outer reference",
        "fn put<'y>(v: &mut Vector<&'y i32>, e: &&'y i32) { v.push(*e); }\nfn fill<'x>(w: &mut Vector<&'x i32>, a: &&i32) { put(w, a); }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}2:57", CALL_UNIVERSAL_REGIONS_MSG).as_str(),
    );
}

fn call_universal_regions_cases(b: &mut h::ExitBatch) {
    b.add(
        "the same, a declared outlives edge and 'static are accepted",
        "fn put<'y>(v: &mut Vector<&'y i32>, e: &'y i32) { v.push(e); }\nfn f1<'x>(w: &mut Vector<&'x i32>, a: &'x i32) { put(w, a); }\nfn f2<'x, 'z: 'x>(w: &mut Vector<&'x i32>, a: &'z i32) { put(w, a); }\nfn f3<'x>(w: &mut Vector<&'x i32>, a: &'static i32) { put(w, a); }\nfn main() i32 {\n    let x = 1;\n    let mut v = Vector::<&i32>::new();\n    f1(&mut v, &x);\n    return *v[0] - 1;\n}\n",
        0,
    );
    b.add(
        "an outer reference with its own lifetime is accepted",
        "fn put<'y>(v: &mut Vector<&'y i32>, e: &&'y i32) { v.push(*e); }\nfn fill<'x, 'q>(w: &mut Vector<&'x i32>, a: &'q &'x i32) { put(w, a); }\nfn main() i32 {\n    let x = 1;\n    let r = &x;\n    let mut v = Vector::<&i32>::new();\n    fill(&mut v, &r);\n    return *v[0] - 1;\n}\n",
        0,
    );
}

const UNIVERSAL_REGION_FLOW_STORE: str = "error: borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive\n--> <harness>:";
const UNIVERSAL_REGION_FLOW_RET: str = "error: lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime\n--> <harness>:";

// A parameter's regions flow through the body like NLL's outlives constraints (through local copies,
// field reads, reborrows and reassignments) into the return slots and the storage the parameters
// reach. Each arrival must outlive the slot's region by the declared bounds, the bounds the
// signature's references imply, or `'static`. A field read takes the regions the field's declared
// type names, so a two-lifetime aggregate keeps its lifetimes apart.
@test
fn universal_region_flow() {
    h::expect_err_msg(
        "a parameter's field stored under an unrelated lifetime",
        "struct H<'z> { pub r: &'z i32 }\nfn put<'y>(v: &mut Vector<&'y i32>, e: &'y i32) { v.push(e); }\nfn fill<'x, 'z>(w: &mut Vector<&'x i32>, s: &H<'z>) {\n    put(w, s.r);\n}\nfn main() i32 {\n    return 0;\n}\n",
        format("{}4:5", UNIVERSAL_REGION_FLOW_STORE).as_str(),
    );
    h::expect_err_msg(
        "a local copy of a parameter stored under an unrelated lifetime",
        "fn put<'y>(v: &mut Vector<&'y i32>, e: &'y i32) { v.push(e); }\nfn fill<'x, 'z>(w: &mut Vector<&'x i32>, a: &'z i32) {\n    let b = a;\n    put(w, b);\n}\nfn main() i32 {\n    return 0;\n}\n",
        format("{}4:5", UNIVERSAL_REGION_FLOW_STORE).as_str(),
    );
    h::expect_err_msg(
        "a local copy of a parameter returned under an unrelated lifetime",
        "fn f<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 {\n    let _ = a;\n    let c = b;\n    return c;\n}\nfn main() i32 {\n    return 0;\n}\n",
        format("{}4:5", UNIVERSAL_REGION_FLOW_RET).as_str(),
    );
    h::expect_err_msg(
        "a parameter's field returned under an unrelated lifetime",
        "struct H<'z> { pub r: &'z i32 }\nfn f<'a, 'z>(a: &'a i32, s: &H<'z>) &'a i32 {\n    let _ = a;\n    return s.r;\n}\nfn main() i32 {\n    return 0;\n}\n",
        format("{}4:5", UNIVERSAL_REGION_FLOW_RET).as_str(),
    );
    h::expect_err_msg(
        "a reassigned local holds both values' regions",
        "fn f<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 {\n    let mut r = a;\n    r = b;\n    return r;\n}\nfn main() i32 {\n    return 0;\n}\n",
        format("{}4:5", UNIVERSAL_REGION_FLOW_RET).as_str(),
    );
    h::expect_err_msg(
        "an assignment through a reborrow of a parameter",
        "struct Slot<'c> { pub r: &'c i32 }\nfn put<'a, 'c>(s: &mut Slot<'c>, x: &'a i32) {\n    let t = &mut *s;\n    t.r = x;\n}\nfn main() i32 {\n    return 0;\n}\n",
        format("{}4:5", UNIVERSAL_REGION_FLOW_STORE).as_str(),
    );
    h::expect_err_msg(
        "the other field of a two-lifetime parameter",
        "struct P<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }\nfn second<'a, 'b>(p: P<'a, 'b>) &'a i32 {\n    return p.y;\n}\nfn main() i32 {\n    return 0;\n}\n",
        format("{}3:5", UNIVERSAL_REGION_FLOW_RET).as_str(),
    );
    h::expect_err_msg(
        "an assignment into the other field of a two-lifetime parameter",
        "struct P<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }\nfn put<'a, 'b>(p: &mut P<'a, 'b>, v: &'b i32) {\n    p.x = v;\n}\nfn main() i32 {\n    return 0;\n}\n",
        format("{}3:5", UNIVERSAL_REGION_FLOW_STORE).as_str(),
    );
}

fn universal_region_flow_cases(b: &mut h::ExitBatch) {
    b.add(
        "fields, copies, reborrows, implied and declared bounds and 'static that honour the signature",
        "struct P<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }\nstruct Q<'a, 'b> { pub p: P<'a, 'b>, pub z: &'b i32 }\nstruct H<'z> { pub r: &'z i32 }\nstruct Slot<'c> { pub r: &'c i32 }\nconst G: i32 = 3;\nfn put<'y>(v: &mut Vector<&'y i32>, e: &'y i32) { v.push(e); }\nfn first<'a, 'b>(p: P<'a, 'b>) &'a i32 { return p.x; }\nfn nested<'a, 'b>(q: &Q<'a, 'b>) &'a i32 {\n    let r = q.p.x;\n    return r;\n}\nfn inner<'a, 'b>(x: &'a &'b i32) &'b i32 { return *x; }\nfn outl<'a, 'b: 'a>(a: &'a i32, b: &'b i32) &'a i32 {\n    let _ = a;\n    let c = b;\n    return c;\n}\nfn field<'z>(s: &H<'z>) &'z i32 { return s.r; }\nfn fill<'x>(w: &mut Vector<&'x i32>, s: &H<'x>) {\n    let b = s.r;\n    put(w, b);\n    w.push(b);\n}\nfn set<'c>(s: &mut Slot<'c>, x: &'c i32) {\n    let y = x;\n    let t = &mut *s;\n    t.r = y;\n    s.r = &G;\n}\nextend<'a, 'b> P<'a, 'b> {\n    pub fn gy(self: &Self) &'b i32 { return self.y; }\n    pub fn sx(self: &mut Self, v: &'a i32) { self.x = v; }\n}\nfn main() i32 {\n    let a = 1;\n    let b = 2;\n    let mut p = P { x: &a, y: &b };\n    p.sx(&b);\n    let q = Q { p: P { x: &a, y: &b }, z: &b };\n    let h = H { r: &a };\n    let mut v = Vector::<&i32>::new();\n    fill(&mut v, &h);\n    let mut s = Slot { r: &a };\n    set(&mut s, &b);\n    let rb = &b;\n    return *first(p) + *nested(&q) + *inner(&rb) + *outl(&a, &b) + *field(&h) + *v[1] + *s.r + *p.gy() - 14;\n}\n",
        0,
    );
}

// A parameter naming `'static` keeps its argument's borrows for the whole program: a borrow of frame
// storage, or a region the caller does not declare `'static`, is rejected; a constant's or a static's
// borrow is accepted.
@test
fn static_parameter_borrows() {
    h::expect_err_msg(
        "a local's borrow passed as `&'static`",
        "fn keep(r: &'static u8) { let _ = r; }\nfn main() i32 {\n    let x = 1u8;\n    keep(&x);\n    return 0;\n}\n",
        "error: borrowed value does not live long enough: this value must satisfy 'static\n--> <harness>:4:10",
    );
    h::expect_err_msg(
        "a parameter's region passed as `&'static`",
        "fn keep(r: &'static u8) { let _ = r; }\nfn pass<'a>(r: &'a u8) {\n    keep(r);\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: lifetime mismatch: this argument's lifetime is not declared to outlive 'static\n--> <harness>:3:5",
    );
    h::expect_err_msg(
        "a local's borrow behind a `'static` position",
        "fn keep(v: &Vector<&'static u8>) { let _ = v; }\nfn main() i32 {\n    let a = 1u8;\n    let mut v = Vector::<&u8>::new();\n    v.push(&a);\n    keep(&v);\n    return 0;\n}\n",
        "error: borrowed value does not live long enough: this value must satisfy 'static\n--> <harness>:5:12",
    );
}

fn static_parameter_borrows_cases(b: &mut h::ExitBatch) {
    b.add(
        "a constant's and a static's borrows are 'static",
        "fn keep(r: &'static u8) { let _ = r; }\nconst G: u8 = 1;\nstatic mut S: u8 = 2;\nfn pass(r: &'static u8) {\n    let c = r;\n    keep(c);\n}\nfn main() i32 {\n    keep(&G);\n    unsafe keep(&S);\n    pass(&G);\n    return 0;\n}\n",
        0,
    );
}

// A loan is in scope at a block's first point only through the block's entry row: a write there
// conflicts with the previous iteration's loan when it is still wanted, not when the body re-points
// the reference first, and a loan the entry block issues later is not in scope before its issue.
@test
fn loan_scope_at_block_entry() {
    h::expect_err_msg(
        "a write at the loop body's first point under the previous iteration's loan",
        "fn main() i32 {\n    let mut x = 1;\n    let mut y = 2;\n    let mut r = &mut y;\n    let mut i = 0;\n    while i < 3 {\n        x += 1;\n        *r += 1;\n        r = &mut x;\n        i += 1;\n    }\n    return x;\n}\n",
        "error: cannot assign to this value while it is borrowed\n--> <harness>:7:9",
    );
    h::expect_err_msg(
        "a write after the entry block's loan",
        "fn f(p: &mut i32) i32 {\n    let r = &*p;\n    *p = 1;\n    return *r;\n}\nfn main() i32 {\n    let mut x = 0;\n    return f(&mut x) - 1;\n}\n",
        "error: cannot assign to this value while it is borrowed\n--> <harness>:3:5",
    );
}

fn loan_scope_at_block_entry_cases(b: &mut h::ExitBatch) {
    b.add(
        "the body re-points the reference before the write",
        "fn main() i32 {\n    let mut x = 1;\n    let mut y = 2;\n    let mut r = &mut y;\n    let mut i = 0;\n    while i < 3 {\n        r = &mut y;\n        x += 1;\n        *r += 1;\n        r = &mut x;\n        *r += 1;\n        i += 1;\n    }\n    return x + y - 12;\n}\n",
        0,
    );
    b.add(
        "a write before the entry block's loan",
        "fn f(p: &mut i32) i32 {\n    *p = 1;\n    let r = &*p;\n    return *r;\n}\nfn main() i32 {\n    let mut x = 0;\n    return f(&mut x) - 1;\n}\n",
        0,
    );
}

// An array coerced to a slice view is borrowed by the view like `&a` (`&mut a` for `[]mut`): the array
// must outlive the view and may not be written, moved or viewed mutably while the view lives. A
// literal's array lives to the end of its block. A view never moves the array.
@test
fn array_slice_view_borrows() {
    h::expect_err_msg(
        "a view of an array that dies before the view",
        "fn main() i32 {\n    let s: []u8;\n    {\n        let x = [7u8, 9];\n        s = x;\n    }\n    return s[0] as i32;\n}\n",
        "error: borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored\n--> <harness>:5:13",
    );
    h::expect_err_msg(
        "a write to a viewed array",
        "fn main() i32 {\n    let mut a = [1u8, 2];\n    let s: []u8 = a;\n    a[0] = 5;\n    return s[0] as i32;\n}\n",
        "error: cannot assign to this value while it is borrowed\n--> <harness>:4:5",
    );
    h::expect_err_msg(
        "a move of a viewed array",
        "fn main() i32 {\n    let v = [String::from(\"a\")];\n    let s: []String = v;\n    let w = v;\n    return (s.len() + w[0].len()) as i32;\n}\n",
        "error: cannot move this value while it is borrowed\n--> <harness>:4:5",
    );
    h::expect_err_msg(
        "a view of a literal that dies with its block",
        "fn main() i32 {\n    let s: []u8;\n    {\n        let a = 5u8;\n        s = [a, 9u8];\n    }\n    return s[0] as i32;\n}\n",
        "error: borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored\n--> <harness>:5:13",
    );
    h::expect_err_msg(
        "a returned view of a local literal",
        "fn f() []'static u8 {\n    return [1u8, 2];\n}\nfn main() i32 {\n    return f()[0] as i32;\n}\n",
        "error: returning a value borrowing from a local, which does not outlive the call\n--> <harness>:2:12",
    );
    h::expect_err_msg(
        "a shared view while a mutable view lives",
        "fn main() i32 {\n    let mut a = [1u8, 2];\n    let m: []mut u8 = a;\n    let s: []u8 = a;\n    m[0] = 3;\n    return s[0] as i32;\n}\n",
        "error: cannot borrow this value as immutable while it is already borrowed as mutable\n--> <harness>:4:19",
    );
    h::expect_err_msg(
        "a view stored in a struct that outlives the array",
        "struct W<'a> { pub d: []'a u8 }\nfn main() i32 {\n    let w: W;\n    {\n        let a = [4u8];\n        w = W { d: a };\n    }\n    return w.d[0] as i32;\n}\n",
        "error: borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored\n--> <harness>:6:20",
    );
}

fn array_slice_view_borrows_cases(b: &mut h::ExitBatch) {
    b.add(
        "views as arguments, literal views and nested literals",
        "fn take(s: []u8) u8 { return s[0]; }\nfn main() i32 {\n    let a = [1u8, 2];\n    let s: []u8 = [a[1], 3u8];\n    return (take(a) + take([a[0]]) + s[0]) as i32 - 4;\n}\n",
        0,
    );
    b.add(
        "a mutable view that ends, a view's last use before a write, an owning array viewed and dropped",
        "fn main() i32 {\n    let mut a = [1u8, 2];\n    {\n        let m: []mut u8 = a;\n        m[0] = 7;\n    }\n    let s: []u8 = a;\n    let x = s[1];\n    a[1] = 5;\n    let v = [String::from(\"ab\")];\n    let t: []String = v;\n    return (a[0] + x + a[1]) as i32 + (t[0].len() + v[0].len()) as i32 - 18;\n}\n",
        0,
    );
}

// Arm values that borrow arm temporaries: literal views of block arms (the argument of a call, a
// `let`'s value, `switch` arms).
const ARM_VIEWS: str = M"(fn total(xs: []usize) usize {
    let mut n: usize = 0;
    for x in xs {
        n += x;
    }
    return n;
}

fn main(args: Vector<str>) i32 {
    let k = args.len();
    let a = total(if k > 5 {
        [k, k + 1]
    } else {
        [k + 2, k + 3]
    });
    let s: []usize = if k > 5 {
        [k]
    } else {
        [k + 4, k + 5, k + 6]
    };
    let t: []usize = switch k {
        0 => {
            [k]
        },
        _ => {
            [k * 10, k * 20]
        },
    };
    return (a != 2 * k + 5 || total(s) != 3 * k + 15 || total(t) != 30 * k) as i32;
}
)";

// Bare `switch` arm literals, `&` of struct literals, owning arrays an arm returns before, and a block
// arm converted to `dyn`.
const ARM_OWNED: str = M"(interface Shape {
    fn area(self: &Self) usize;
}

struct Sq {
    pub s: usize,
}

extend Sq as Shape {
    fn area(self: &Sq) usize {
        return self.s * self.s;
    }
}

struct Named {
    pub s: String,
}

fn total(xs: []usize) usize {
    let mut n: usize = 0;
    for x in xs {
        n += x;
    }
    return n;
}

fn lens(xs: []String) usize {
    let mut n: usize = 0;
    for i in 0..xs.len() {
        n += xs[i].len();
    }
    return n;
}

fn name_len(r: &Named) usize {
    return r.s.len();
}

fn early(k: usize) usize {
    let s: []String = if k == 1 {
        [String::from("abc"), String::from("de")]
    } else {
        if k == 2 {
            return 100;
        }
        [String::from("x")]
    };
    let r = name_len(if k == 1 {
        &Named { s: String::from("four") }
    } else {
        &Named { s: String::from("fivee") }
    });
    return lens(s) + r;
}

fn main(args: Vector<str>) i32 {
    let k = args.len();
    let q = Sq { s: k + 2 };
    let w = Sq { s: k };
    let d: &dyn Shape = if k > 5 {
        &w
    } else {
        &q
    };
    let t = total(switch k {
        0 => [k],
        1 => [k, k + 1],
        _ => [k * 3, k, k],
    });
    return (d.area() != 9 || t != 3 || early(k) != 9 || early(0) != 6 || early(2) != 100) as i32;
}
)";

// The occurrences of `needle` in `s`.
const fn occurrences(s: str, needle: str) usize {
    let mut n: usize = 0;
    let mut at: usize = 0;
    while at < s.len() {
        let k = s.slice(at, s.len()).find(needle);
        if k < 0 {
            break;
        }
        n += 1;
        at += k as usize + needle.len();
    }
    return n;
}

// In the C of the function that `def` opens in `code`, the lowering keeps the storage of the arm
// temporaries outside the arms: `arrays` arrays and `literals` struct literals (declarations that
// start with `lit`, none when it is empty) declare before the first branch, and no arm declares
// one. The C block of an arm ends with the arm: a declaration there would leave the views dangling.
fn expect_arm_storage(label: str, code: str, def: str, arrays: usize, lit: str, literals: usize) {
    let f = h::c_fn(code, def);
    let at = f.find("if (");
    assert(at >= 0, label);
    let head = f.slice(0, at as usize);
    let body = f.slice(at as usize, f.len());
    let lits = lit.len() == 0 || occurrences(head, lit) == literals && !body.contains(lit);
    let ok = occurrences(head, "];\n") == arrays && !body.contains("] = {") && lits;
    if !ok {
        eprintln("{}: {}", label, f);
    }
    assert(ok, label);
}

// The value of an `if` or `switch` arm that borrows a temporary of the arm (an array viewed as a
// slice, the operand of `&`) keeps it to the end of the block around the expression, as the temporary
// of the same value written in place of the expression would live; a local of the arm dies with the
// arm. Lowering: each arm temporary declares outside the arm, and its drop follows the last read
// through the value. The programs run in `arm_value_programs`.
@test
fn arm_values_borrow_temporaries() {
    h::expect_err_msg(
        "a view of an arm's local",
        "fn first(xs: []u8) u8 { return xs[0]; }\nfn main() i32 {\n    let k = 1;\n    return first(if k > 0 {\n        let a = [7u8];\n        a\n    } else {\n        [8u8]\n    }) as i32;\n}\n",
        "error: borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored\n--> <harness>:6:9",
    );
    let v = h::compile_c_user(ARM_VIEWS);
    assert(v.ok(), "the views compile");
    let vc = unsafe str::from_cstr(v.code);
    expect_arm_storage("each arm's array", vc, "int32_t __sc_user_main(Vector__str args) {\n", 6, "", 0);
    let o = h::compile_c_user(ARM_OWNED);
    assert(o.ok(), "the owning arms compile");
    let oc = unsafe str::from_cstr(o.code);
    expect_arm_storage("the owning arrays and struct literals", oc, "size_t early(size_t k) {\n", 2, "  Named _", 2);
    expect_arm_storage("the switch arms' arrays", oc, "int32_t __sc_user_main(Vector__str args) {\n", 3, "", 0);
    let e = h::c_fn(oc, "size_t early(size_t k) {\n");
    let read_s = e.find("lens(s)");
    let read_r = e.find("name_len(");
    assert(read_s >= 0 && e.find("String__free(") > read_s, "the arrays drop after the read through `s`");
    assert(read_r >= 0 && e.find("Named__free__d(") > read_r, "the struct literals drop after the read through `r`");
}

// The programs of `arm_values_borrow_temporaries` read their arms' values to the expected results.
fn arm_value_programs(b: &mut h::ExitBatch) {
    b.add("views of block arms' literals", ARM_VIEWS, 0);
    b.add("arm values that borrow owning temporaries, and a dyn arm", ARM_OWNED, 0);
}

// A `&'static` receiver taken by implicit autoref borrows the receiver for the whole program: a local
// is rejected, a constant or a `&'static` reference is accepted.
@test
fn static_receiver_autoref() {
    h::expect_err_msg(
        "a local's implicit autoref for a `&'static` receiver",
        "struct S { pub v: i32 }\nextend S {\n    pub fn k(self: &'static Self) i32 { return self.v; }\n}\nfn main() i32 {\n    let s = S { v: 3 };\n    return s.k();\n}\n",
        "error: borrowed value does not live long enough: this value must satisfy 'static\n--> <harness>:7:12",
    );
}

fn static_receiver_autoref_cases(b: &mut h::ExitBatch) {
    b.add(
        "a constant receiver and a `&'static` reference",
        "struct S { pub v: i32 }\nextend S {\n    pub fn k(self: &'static Self) i32 { return self.v; }\n}\nconst G: S = S { v: 3 };\nfn h(r: &'static S) i32 {\n    return r.k();\n}\nfn main() i32 {\n    return G.k() + h(&G) - 6;\n}\n",
        0,
    );
}

// A body local of a struct or tuple type keeps its members' regions apart, and a value built or copied
// member by member reaches a struct slot member by member. A member written twice holds both values'
// regions (a local's type has one region per position, as in Rust).
@test
fn local_member_regions() {
    h::expect_err_msg(
        "the other member of a local tuple",
        "fn f<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 {\n    let t = (a, b);\n    return t.1;\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime\n--> <harness>:3:5",
    );
    h::expect_err_msg(
        "the other binding of a destructured tuple",
        "fn f<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 {\n    let (_x, y) = (a, b);\n    return y;\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime\n--> <harness>:3:5",
    );
    h::expect_err_msg(
        "a local struct with swapped members returned",
        "struct P<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }\nfn f<'a, 'b>(a: &'a i32, b: &'b i32) P<'a, 'b> {\n    let p = P { x: b, y: a };\n    return p;\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime\n--> <harness>:4:5",
    );
    h::expect_err_msg(
        "a local struct with swapped members stored through a parameter",
        "struct P<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }\nfn f<'a, 'b>(p: &mut P<'a, 'b>, a: &'a i32, b: &'b i32) {\n    let q = P { x: b, y: a };\n    *p = q;\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive\n--> <harness>:4:5",
    );
    h::expect_err_msg(
        "a member written with another region",
        "fn f<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 {\n    let mut t = (a, a);\n    t.0 = b;\n    return t.0;\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime\n--> <harness>:4:5",
    );
    h::expect_err_msg(
        "the other member of a copied local struct",
        "struct P<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }\nfn f<'a, 'b>(a: &'a i32, b: &'b i32) &'b i32 {\n    let p = P { x: a, y: b };\n    let q = p;\n    return q.x;\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime\n--> <harness>:5:5",
    );
}

fn local_member_regions_cases(b: &mut h::ExitBatch) {
    b.add(
        "members, copies, destructuring and member-wise stores that honour the signature",
        "struct P<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }\nfn f1<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 {\n    let t = (a, b);\n    return t.0;\n}\nfn f2<'a, 'b>(a: &'a i32, b: &'b i32) P<'a, 'b> {\n    let p = P { x: a, y: b };\n    return p;\n}\nfn f3<'a, 'b>(p: &mut P<'a, 'b>, a: &'a i32, b: &'b i32) {\n    *p = P { x: a, y: b };\n}\nfn f4<'a, 'b>(a: &'a i32, b: &'b i32) &'b i32 {\n    let p = P { x: a, y: b };\n    let q = p;\n    let (_x, y) = (q.x, q.y);\n    return y;\n}\nfn main() i32 {\n    let x = 1;\n    let y = 2;\n    let mut p = f2(&x, &y);\n    f3(&mut p, &y, &x);\n    return *f1(&x, &y) + *p.x + *f4(&x, &y) - 5;\n}\n",
        0,
    );
}

// A call reads `Self` in the callee's signature as its extend's target type, lifetimes included: a
// `Self` result, a `&mut Self` store target and a `Self` argument tie to the extend's lifetimes. An
// element read from a slice parameter has the element type's lifetimes.
@test
fn self_in_callee_signature() {
    h::expect_err_msg(
        "a `Self` result borrowing a dead local",
        "struct W<'a> { pub r: &'a i32 }\nextend<'a> W<'a> {\n    pub fn new(r: &'a i32) Self { return W { r: r }; }\n    pub fn put(self: &mut Self, x: &'a i32) { self.r = x; }\n    pub fn get(self: &Self) &'a i32 { return self.r; }\n    pub fn same(self: &Self, o: Self) Self { let _ = self; return o; }\n}\nfn main() i32 {\n    let w: W;\n    {\n        let x = 5;\n        w = W::new(&x);\n    }\n    return *w.r;\n}\n",
        "error: borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored\n--> <harness>:12:20",
    );
    h::expect_err_msg(
        "a store through `&mut Self` of a dead local's borrow",
        "struct W<'a> { pub r: &'a i32 }\nextend<'a> W<'a> {\n    pub fn new(r: &'a i32) Self { return W { r: r }; }\n    pub fn put(self: &mut Self, x: &'a i32) { self.r = x; }\n    pub fn get(self: &Self) &'a i32 { return self.r; }\n    pub fn same(self: &Self, o: Self) Self { let _ = self; return o; }\n}\nfn main() i32 {\n    let y = 1;\n    let mut w = W::new(&y);\n    {\n        let x = 5;\n        w.put(&x);\n    }\n    return *w.get();\n}\n",
        "error: borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored\n--> <harness>:13:15",
    );
    h::expect_err_msg(
        "a `Self` argument returned as `Self`",
        "struct W<'a> { pub r: &'a i32 }\nextend<'a> W<'a> {\n    pub fn new(r: &'a i32) Self { return W { r: r }; }\n    pub fn put(self: &mut Self, x: &'a i32) { self.r = x; }\n    pub fn get(self: &Self) &'a i32 { return self.r; }\n    pub fn same(self: &Self, o: Self) Self { let _ = self; return o; }\n}\nfn main() i32 {\n    let y = 1;\n    let w = W::new(&y);\n    let v: W;\n    {\n        let x = 5;\n        v = w.same(W::new(&x));\n    }\n    return *v.r;\n}\n",
        "error: borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored\n--> <harness>:14:27",
    );
    h::expect_err_msg(
        "a slice element whose lifetime is elided stored through `&mut Self`",
        "struct Pool<'a> { pub v: Vector<str<'a>> }\nextend<'a> Pool<'a> {\n    pub fn txt(self: &mut Self, s: str<'a>) { self.v.push(s); }\n}\nfn f<'a>(p: &mut Pool<'a>, args: []str) {\n    p.txt(args[0]);\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive\n--> <harness>:6:5",
    );
}

fn self_in_callee_signature_cases(b: &mut h::ExitBatch) {
    b.add(
        "the same calls with borrows that outlive their uses",
        "struct W<'a> { pub r: &'a i32 }\nextend<'a> W<'a> {\n    pub fn new(r: &'a i32) Self { return W { r: r }; }\n    pub fn put(self: &mut Self, x: &'a i32) { self.r = x; }\n    pub fn get(self: &Self) &'a i32 { return self.r; }\n    pub fn same(self: &Self, o: Self) Self { let _ = self; return o; }\n}\nfn main() i32 {\n    let y = 1;\n    let x = 5;\n    let mut w = W::new(&y);\n    let r: &i32;\n    {\n        let u = W::new(&x);\n        w.put(&x);\n        r = u.get();\n    }\n    let v = w.same(W::new(&y));\n    return *w.r + *r + *v.r - 11;\n}\n",
        0,
    );
    b.add(
        "a slice element takes the element type's lifetime",
        "struct Pool<'a> { pub v: Vector<str<'a>> }\nextend<'a> Pool<'a> {\n    pub fn txt(self: &mut Self, s: str<'a>) { self.v.push(s); }\n}\nfn f<'a>(p: &mut Pool<'a>, args: []str<'a>) {\n    p.txt(args[0]);\n}\nfn main() i32 {\n    let mut p = Pool { v: Vector::<str>::new() };\n    f(&mut p, [\"x\"]);\n    return p.v.len() as i32 - 1;\n}\n",
        0,
    );
}

// The region solver's outlives closure. Declared outlives edges (`<'a: 'b>` bounds and `where 'a: 'b`)
// are seeded into a constraint graph and queried TRANSITIVELY, so `'a: 'b, 'b: 'c` proves `'a: 'c`.
// The previous one-hop scan rejected that. A signature with no edge at all must still be rejected.
@test
fn region_outlives_transitive() {
    h::expect_ok(
        "transitive outlives ('a: 'b, 'b: 'c) permits a store at 'c",
        "struct Slot<'c> { pub r: &'c i32 }\nfn put<'a, 'b, 'c>(s: &mut Slot<'c>, x: &'a i32) where 'a: 'b, 'b: 'c { s.r = x; }\nfn main() i32 {\n    let a = 1;\n    let mut s = Slot::<i32> { r: &a };\n    put(&mut s, &a);\n    return *s.r - 1;\n}\n",
    );
    h::expect_ok(
        "a direct 'a: 'c edge permits the store",
        "struct Slot<'c> { pub r: &'c i32 }\nfn put<'a, 'c>(s: &mut Slot<'c>, x: &'a i32) where 'a: 'c { s.r = x; }\nfn main() i32 {\n    let a = 1;\n    let mut s = Slot::<i32> { r: &a };\n    put(&mut s, &a);\n    return *s.r - 1;\n}\n",
    );
    h::expect_err_msg(
        "no declared relationship between the lifetimes is still rejected",
        "struct Slot<'c> { pub r: &'c i32 }\nfn put<'a, 'c>(s: &mut Slot<'c>, x: &'a i32) { s.r = x; }\nfn main() i32 {\n    let a = 1;\n    let mut s = Slot::<i32> { r: &a };\n    put(&mut s, &a);\n    return *s.r - 1;\n}\n",
        "stored into caller-visible data",
    );
}

// A call follows the outlives bounds the callee declares (`'b: 'a`) as it follows a shared lifetime
// name, and the bounds its parameter types imply (`S<'x>` of `struct S<'a: 'static>` makes 'x 'static):
// a store, a returned borrow, or a `'static` requirement the bound licenses binds the caller too.
@test
fn call_site_outlives_bounds() {
    h::expect_err_msg(
        "a 'b: 'a store through a &mut argument",
        "fn put<'a, 'b: 'a>(x: &mut &'a i32, y: &'b i32) { *x = y; }\nconst K: i32 = 0;\nfn main() i32 {\n    let mut out: &i32 = &K;\n    {\n        let l = Box::<i32>::new(52);\n        put(&mut out, &*l);\n    }\n    return *out;\n}\n",
        "destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_err_msg(
        "a 'b: 'a return",
        "fn pass<'a, 'b: 'a>(x: &'b i32) &'a i32 { return x; }\nfn main() i32 {\n    let r: &i32;\n    {\n        let l = Box::<i32>::new(52);\n        r = pass(&*l);\n    }\n    return *r;\n}\n",
        "destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_err_msg(
        "a tie through a tuple parameter",
        "fn put<'a>(x: &mut &'a i32, y: (&'a i32, i32)) { *x = y.0; }\nconst K: i32 = 0;\nfn main() i32 {\n    let mut out: &i32 = &K;\n    {\n        let l = Box::<i32>::new(52);\n        put(&mut out, (&*l, 1));\n    }\n    return *out;\n}\n",
        "destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_err_msg(
        "a lifetime parameter bounded by 'static",
        "fn keep<'a: 'static>(x: &'a i32) { let _ = x; }\nfn main() i32 {\n    let l = Box::<i32>::new(52);\n    keep(&*l);\n    return 0;\n}\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "'static implied by a parameter's struct type",
        "struct S<'a: 'static> { pub r: &'a i32 }\nfn set<'x>(s: &mut S<'x>, v: &'x i32) { s.r = v; }\nconst K: i32 = 0;\nfn main() i32 {\n    let mut s = S { r: &K };\n    let l = Box::<i32>::new(52);\n    set(&mut s, &*l);\n    return *s.r;\n}\n",
        "this value must satisfy 'static",
    );
    h::expect_ok(
        "a 'b: 'a store whose argument outlives the target",
        "fn put<'a, 'b: 'a>(x: &mut &'a i32, y: &'b i32) { *x = y; }\nconst K: i32 = 0;\nfn main() i32 {\n    let l = Box::<i32>::new(52);\n    let mut out: &i32 = &K;\n    put(&mut out, &*l);\n    return *out - 52;\n}\n",
    );
}

// A struct's own bounds bind every value of it (rust-lang/rust#164250). `T: 'static` makes an argument
// that holds a borrow ill-formed, as for a function's argument. A member whose type names `'static`, or
// a lifetime the struct bounds by it, takes only `'static` borrows, at construction and at any later
// store. A member naming a lifetime the struct declares to outlive another (`'b: 'a`) may be stored on
// through the struct's references (its `Free` may do so), so it must outlive what they reach.
@test
fn struct_outlives_bounds() {
    h::expect_err_msg(
        "a borrow for T: 'static",
        "struct Q<T: 'static> { pub v: T }\nfn main() i32 {\n    let a = 1;\n    let q = Q::<&i32> { v: &a };\n    return *q.v - 1;\n}\n",
        "does not satisfy bound ''static'",
    );
    h::expect_err_msg(
        "a borrow for T: 'static, inferred by a tuple-struct constructor",
        "struct Q<T: 'static>(Option<T>);\nfn main() i32 {\n    let l = 1;\n    let q = Q(Option::<&i32>::Some(&l));\n    let _ = q;\n    return 0;\n}\n",
        "does not satisfy bound ''static'",
    );
    h::expect_err_msg(
        "an unbounded type parameter for T: 'static",
        "struct Q<T: 'static> { pub v: T }\nfn wrap<U>(u: U) Q<U> { return Q { v: u }; }\nfn main() i32 {\n    return wrap(1).v - 1;\n}\n",
        "does not satisfy bound ''static'",
    );
    h::expect_ok(
        "owned values and 'static-bounded parameters for T: 'static",
        "struct Q<T: 'static> { pub v: T }\nfn wrap<U: 'static>(u: U) Q<U> { return Q { v: u }; }\nfn main() i32 {\n    let q = Q { v: 5 };\n    return q.v + wrap(1).v - 6;\n}\n",
    );
    h::expect_err_msg(
        "a later store into a member of a 'a: 'static struct",
        "struct Q<'a: 'static>(Option<&'a String>);\nfn main() i32 {\n    let l = String::from_str(\"abc\");\n    let mut q = Q(Option::<&String>::None);\n    q.0 = Option::<&String>::Some(&l);\n    return 0;\n}\n",
        "this value must satisfy 'static",
    );
    // A member that nests a parameter (`[T; N]`, `[V<T, R>; C]`) takes the instance's argument: with a
    // Copy argument the aggregate is Copy in a generic body too.
    h::expect_ok(
        "an aggregate whose members nest a Copy argument is Copy in a generic body",
        "struct V<T, const N: usize> { pub v: [T; N] }\nstruct M<T, const C: usize, const R: usize> { pub c: [V<T, R>; C] }\nfn f<T: Copy, const N: usize>(t: T) [V<T, N>; 2] {\n    return [V::<T, N> { v: [t; N] }; 2];\n}\nfn g<T: Copy>(m: M<T, 2, 3>) [M<T, 2, 3>; 2] {\n    let k = m;\n    return [m, k];\n}\nfn main() i32 {\n    return f::<i32, 3>(1)[1].v[2] - 1;\n}\n",
    );
    h::expect_err_msg(
        "an aggregate whose member nests an owning argument still owns",
        "struct V<T, const N: usize> { pub v: [T; N] }\nfn f<T, const N: usize>(t: V<T, N>) [V<T, N>; 2] {\n    return [t; 2];\n}\nfn main() i32 {\n    return 0;\n}\n",
        "an array repeat needs a value that can be copied; this one owns resources",
    );
    h::expect_err_msg(
        "a local borrow in a 'static field",
        "struct S { pub r: &'static i32 }\nfn main() i32 {\n    let a = 1;\n    let s = S { r: &a };\n    return *s.r - 1;\n}\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a 'b: 'a member stored later, then on through the struct's reference",
        "struct M<'a, 'b: 'a, 'c>(&'c mut str<'a>, str<'b>);\nextend<'a, 'b: 'a, 'c> M<'a, 'b, 'c> as Free {\n    fn free(self: &mut Self) { *self.0 = self.1; }\n}\nfn main() i32 {\n    let mut out = \"rarw\";\n    {\n        let l = String::from_str(\"some cool string\");\n        let mut q = M(&mut out, \"\");\n        q.1 = l.as_str();\n    }\n    return out.len() as i32;\n}\n",
        "destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_err_msg(
        "a 'b: 'a member given at construction",
        "struct M<'a, 'b: 'a, 'c>(&'c mut str<'a>, str<'b>);\nextend<'a, 'b: 'a, 'c> M<'a, 'b, 'c> as Free {\n    fn free(self: &mut Self) { *self.0 = self.1; }\n}\nfn main() i32 {\n    let mut out = \"rarw\";\n    {\n        let l = String::from_str(\"some cool string\");\n        let q = M(&mut out, l.as_str());\n    }\n    return out.len() as i32;\n}\n",
        "destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_ok(
        "a 'b: 'a member that outlives the target",
        "struct M<'a, 'b: 'a, 'c>(&'c mut str<'a>, str<'b>);\nextend<'a, 'b: 'a, 'c> M<'a, 'b, 'c> as Free {\n    fn free(self: &mut Self) { *self.0 = self.1; }\n}\nfn main() i32 {\n    let l = String::from_str(\"some cool string\");\n    let mut out = \"rarw\";\n    {\n        let q = M(&mut out, l.as_str());\n    }\n    return out.len() as i32 - 16;\n}\n",
    );
    h::expect_err_msg(
        "a store through a member's &mut without the bound",
        "struct M<'a, 'b, 'c>(&'c mut str<'a>, str<'b>);\nextend<'a, 'b, 'c> M<'a, 'b, 'c> as Free {\n    fn free(self: &mut Self) { *self.0 = self.1; }\n}\nfn main() i32 {\n    return 0;\n}\n",
        "stored into caller-visible data",
    );
    h::expect_err_msg(
        "a store through a named field's &mut",
        "struct P<'a, 'b> { pub x: &'a mut &'a i32, pub y: &'b i32 }\nfn h<'a, 'b>(p: &mut P<'a, 'b>) { *p.x = p.y; }\nfn main() i32 {\n    return 0;\n}\n",
        "stored into caller-visible data",
    );
}

// A function type's lifetimes are part of it, as in Rust: a function value converts to a function
// type only when each lifetime it needs (`'static`, or one shared by several positions) is one the
// type gives those positions, and a call through the type follows them: a `'static` position takes
// only `'static` borrows, an argument sharing a lifetime with what a `&mut` argument points at is
// stored there, and the result borrows from the arguments its lifetime names. A lifetime fixed
// outside the type (the enclosing item's) is stored through the callee value; a closure parameter's
// lifetimes work the same way, and an unannotated closure parameter goes into no capture.
@test
fn function_type_lifetimes() {
    h::expect_err_msg(
        "a type path's lifetime argument naming 'static in a function type",
        "struct P<'a> { pub r: &'a i32 }\nfn keep(p: P<'static>) i32 { return *p.r; }\nfn main() i32 { let f: fn(P<'static>) i32 = keep; let x = 5; return f(P { r: &x }); }\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a type path's lifetime argument tying positions in a function type",
        "struct P<'a> { pub r: &'a i32 }\nfn put<'a>(x: &'a i32, out: &mut P<'a>) { out.r = x; }\nconst G: i32 = 1;\nfn main() i32 {\n    let f: for<'a> fn(&'a i32, &mut P<'a>) = put;\n    let mut o = P { r: &G };\n    { let x = 5; f(&x, &mut o); }\n    return *o.r;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_ok(
        "a type path's lifetime argument naming the result's lifetime",
        "struct P<'a> { pub r: &'a i32 }\nfn get<'a>(p: P<'a>) &'a i32 { return p.r; }\nfn main() i32 { let f: for<'a> fn(P<'a>) &'a i32 = get; let x = 5; return *f(P { r: &x }); }\n",
    );
    h::expect_err_msg(
        "an elided str result borrows from the str argument",
        "fn first(s: str) str { return s.slice(0, 1); }\nfn main() i32 {\n    let f: fn(str) str = first;\n    let r: str;\n    { let o = String::from_str(\"hello\"); r = f(o.as_str()); }\n    return r.len() as i32;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "an alias's lifetime argument in a function type",
        "type R<'a> = &'a i32;\nfn keep(x: &'static i32) i32 { return *x; }\nfn main() i32 { let f: fn(R<'static>) i32 = keep; let x = 5; return f(&x); }\n",
        "this value must satisfy 'static",
    );
    h::expect_ok(
        "an alias's type argument in a function type",
        "type Pair<T> = (T, T);\nfn take<'a>(p: (&'a i32, &'a i32)) &'a i32 { return p.0; }\nfn main() i32 { let f: for<'a> fn(Pair<&'a i32>) &'a i32 = take; let x = 5; return *f((&x, &x)); }\n",
    );
    h::expect_err_msg(
        "a call through a type fixing the enclosing lifetime with a local",
        "fn put<'a>(f: fn(&'a i32), x: &'a i32) { let l = 1; f(&l); }\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
    h::expect_ok(
        "a call through a type fixing the enclosing lifetime with that lifetime",
        "fn rd(x: &i32) { let _ = *x; }\nfn put<'a>(f: fn(&'a i32), x: &'a i32) { f(x); }\nfn main() i32 { let x = 1; put(rd, &x); return 0; }\n",
    );
    h::expect_err_msg(
        "a call through a type fixing the enclosing lifetime with another lifetime",
        "fn put<'a, 'b>(f: fn(&'a i32), x: &'b i32) { f(x); }\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
    h::expect_err_msg(
        "a call through a copy of a value fixing the enclosing lifetime",
        "fn put<'a>(f: fn(&'a i32), x: &'a i32) { let g = f; let l = 1; g(&l); }\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
    h::expect_err_msg(
        "a value fixing the enclosing lifetime as a type that does not",
        "fn conv<'a>(f: fn(&'a i32)) fn(&i32) { return f; }\nfn main() i32 { return 0; }\n",
        "do not fit 'fn(&i32)'",
    );
    h::expect_err_msg(
        "a call through a field fixing its struct's lifetime with a local",
        "struct S<'a> { pub f: fn(&'a i32) }\nfn call<'a>(s: &S<'a>) { let l = 2; (s.f)(&l); }\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
    h::expect_err_msg(
        "a call through a local annotated with the enclosing lifetime",
        "fn rd(x: &i32) { let _ = *x; }\nfn put<'a>(x: &'a i32) { let g: fn(&'a i32) = rd; let l = 1; g(&l); g(x); }\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
    h::expect_err_msg(
        "a closure parameter naming 'static takes only 'static borrows",
        "fn main() i32 { let c = |x: &'static i32| *x; let l = 1; return c(&l); }\n",
        "this value must satisfy 'static",
    );
    h::expect_ok(
        "a closure parameter naming 'static",
        "const G: i32 = 4;\nfn main() i32 { let c = |x: &'static i32| *x; return c(&G); }\n",
    );
    h::expect_ok(
        "a closure parameter naming the enclosing lifetime stored into a capture",
        "fn run<'a>(v: &mut Vector<&'a i32>, x: &'a i32) {\n    let mut c = |y: &'a i32| { v.push(y); };\n    c(x);\n}\nfn main() i32 { let x = 3; let mut v = Vector::<&i32>::new(); run(&mut v, &x); return *v[0] - 3; }\n",
    );
    h::expect_err_msg(
        "a call of a closure storing its argument into a capture with a local",
        "fn run<'a>(v: &mut Vector<&'a i32>) {\n    let mut c = |y: &'a i32| { v.push(y); };\n    let l = 1;\n    c(&l);\n}\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
    h::expect_ok(
        "a closure tying two parameters to the enclosing lifetime",
        "fn run<'a>(x: &'a i32, o: &mut &'a i32) {\n    let c = |p: &'a i32, out: &mut &'a i32| { *out = p; };\n    c(x, o);\n}\nfn main() i32 { let x = 1; let y = 2; let mut o = &y; run(&x, &mut o); return *o - 1; }\n",
    );
    h::expect_err_msg(
        "a call of a closure tying two parameters with a local",
        "fn run<'a>(o: &mut &'a i32) {\n    let c = |p: &'a i32, out: &mut &'a i32| { *out = p; };\n    let l = 1;\n    c(&l, o);\n}\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
    h::expect_err_msg(
        "a closure storing an annotated parameter into an unrelated one",
        "fn run<'a>(x: &'a i32) {\n    let c = |p: &'a i32, out: &mut &i32| { *out = p; };\n    let _ = c;\n}\nfn main() i32 { return 0; }\n",
        "a closure argument is stored where it must outlive the closure",
    );
    h::expect_err_msg(
        "a closure fixing the enclosing lifetime as a dyn fn that does not",
        "fn run<'a>(x: &'a i32) {\n    let c = |y: &'a i32| { let _ = y; };\n    let d: &dyn fn(&i32) = &c;\n}\nfn main() i32 { return 0; }\n",
        "the lifetimes of this closure do not fit",
    );
    h::expect_ok(
        "a closure fixing the enclosing lifetime as a dyn fn that does",
        "fn run<'a>(x: &'a i32) {\n    let c = |y: &'a i32| { let _ = y; };\n    let d: &dyn fn(&'a i32) = &c;\n    d(x);\n}\nfn main() i32 { let x = 1; run(&x); return 0; }\n",
    );
    h::expect_ok(
        "a for<'a> function type ties its positions",
        "const G: i32 = 1;\nfn leak<'a>(x: &'a i32, out: &mut &'a i32) { *out = x; }\nstruct S { pub f: for<'a> fn(&'a i32, &mut &'a i32) }\nfn main() i32 {\n    let s = S { f: leak };\n    let mut o: &i32 = &G;\n    let x = 2;\n    (s.f)(&x, &mut o);\n    return *o;\n}\n",
    );
    h::expect_err_msg(
        "a call through a for<'a> tying type stores the argument",
        "const G: i32 = 1;\nfn leak<'a>(x: &'a i32, out: &mut &'a i32) { *out = x; }\nfn main() i32 {\n    let f: for<'a> fn(&'a i32, &mut &'a i32) = leak;\n    let mut o: &i32 = &G;\n    { let x = 5; f(&x, &mut o); }\n    return *o;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_ok(
        "a for<'a> type equal to the elided one",
        "fn id(x: &i32) &i32 { return x; }\nfn main() i32 { let f: for<'a> fn(&'a i32) &'a i32 = id; let x = 3; return *f(&x); }\n",
    );
    h::expect_err_msg(
        "a function needing 'static as a type taking any lifetime",
        "fn keep(s: &'static i32) { let _ = s; }\nfn main() i32 {\n    let f: fn(&i32) = keep;\n    let _ = f;\n    return 0;\n}\n",
        "the lifetimes of function 'keep' do not fit 'fn(&i32)'",
    );
    h::expect_err_msg(
        "a store between parameters as a type that does not tie them",
        "fn put<'a>(x: &mut &'a i32, y: &'a i32) { *x = y; }\nfn main() i32 {\n    let f: fn(&mut &i32, &i32) = put;\n    let _ = f;\n    return 0;\n}\n",
        "the lifetimes of function 'put' do not fit",
    );
    h::expect_err_msg(
        "a generic store between parameters as a type that does not tie them",
        "fn put<T>(x: &mut T, y: T) { *x = y; }\nfn main() i32 {\n    let f: fn(&mut &i32, &i32) = put::<&i32>;\n    let _ = f;\n    return 0;\n}\n",
        "do not fit 'fn(&mut &i32, &i32)'",
    );
    h::expect_ok(
        "a type parameter bound to a value without borrows",
        "fn put<T>(x: &mut T, y: T) { *x = y; }\nfn main() i32 {\n    let f: fn(&mut i32, i32) = put::<i32>;\n    let mut a = 0;\n    f(&mut a, 3);\n    return a - 3;\n}\n",
    );
    h::expect_ok(
        "a function needing 'static as a type naming 'static",
        "const G: i32 = 4;\nfn rd(x: &'static i32) i32 { return *x; }\nfn main() i32 { let f: fn(&'static i32) i32 = rd; return f(&G); }\n",
    );
    h::expect_err_msg(
        "a call through a 'static parameter type with a local",
        "fn rd(x: &'static i32) i32 { return *x; }\nfn main() i32 { let f: fn(&'static i32) i32 = rd; let x = 5; return f(&x); }\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a 'static parameter type widened to any lifetime",
        "fn wrap(f: fn(&'static i32) i32) fn(&i32) i32 { return f; }\nfn rd(x: &i32) i32 { return *x; }\nfn main() i32 { let x = 5; return wrap(rd)(&x); }\n",
        "the lifetimes of 'fn(&'static i32) i32' do not fit 'fn(&i32) i32'",
    );
    h::expect_ok(
        "a type taking any lifetime narrowed to 'static",
        "const G: i32 = 3;\nfn narrow(f: fn(&i32) i32) fn(&'static i32) i32 { return f; }\nfn rd(x: &i32) i32 { return *x; }\nfn main() i32 { return narrow(rd)(&G); }\n",
    );
    h::expect_ok(
        "a store between parameters as a type that ties them",
        "const G: i32 = 1;\nfn leak<'a>(x: &'a i32, out: &mut &'a i32) { *out = x; }\nfn put<'a>(f: fn(&'a i32, &mut &'a i32), x: &'a i32, o: &mut &'a i32) { f(x, o); }\nfn main() i32 { let mut o: &i32 = &G; let x = 2; put(leak, &x, &mut o); return *o; }\n",
    );
    h::expect_err_msg(
        "a call through a tying type stores the argument",
        "const G: i32 = 1;\nfn leak<'a>(x: &'a i32, out: &mut &'a i32) { *out = x; }\nfn run<'a>(g: &'a i32) i32 {\n    let f: fn(&'a i32, &mut &'a i32) = leak;\n    let mut o: &i32 = &G;\n    { let x = 5; f(&x, &mut o); }\n    return *o;\n}\nfn main() i32 { let g = 1; return run(&g); }\n",
        "borrowed value does not live long enough",
    );
    h::expect_ok(
        "a result tied to one named parameter borrows from it alone",
        "fn first<'a>(x: &'a i32, y: &i32) &'a i32 { return x; }\nfn use_it<'a>(f: fn(&'a i32, &i32) &'a i32, x: &'a i32) &'a i32 { let y = 1; return f(x, &y); }\nfn main() i32 { let x = 8; return *use_it(first, &x); }\n",
    );
    h::expect_err_msg(
        "a result from another parameter than the type names",
        "fn second<'b>(x: &i32, y: &'b i32) &'b i32 { return y; }\nfn run<'a>(g: &'a i32) i32 { let f: fn(&'a i32, &i32) &'a i32 = second; return 0; }\nfn main() i32 { let g = 1; return run(&g); }\n",
        "the lifetimes of function 'second' do not fit",
    );
    h::expect_err_msg(
        "an elided result with two inputs",
        "fn main() i32 { let f: Option<fn(&i32, &i32) &i32> = Option::None; return 0; }\n",
        "missing lifetime specifier: this function type's result borrows",
    );
    h::expect_err_msg(
        "an elided result with no input",
        "fn main() i32 { let f: Option<fn() &i32> = Option::None; return 0; }\n",
        "missing lifetime specifier: this function type's result borrows",
    );
    h::expect_ok(
        "a 'static result",
        "const G: i32 = 6;\nfn g() &'static i32 { return &G; }\nfn main() i32 { let f: fn() &'static i32 = g; let r: &'static i32 = f(); return *r; }\n",
    );
    h::expect_ok(
        "a generic function value keeps its 'static parameter",
        "const G: i32 = 2;\nfn rd<T>(x: &'static T) T where T: Copy { return *x; }\nfn main() i32 { let f = rd::<i32>; return f(&G); }\n",
    );
    h::expect_err_msg(
        "a call through a generic function value needing 'static",
        "fn rd<T>(x: &'static T) T where T: Copy { return *x; }\nfn main() i32 { let f = rd::<i32>; let x = 1; return f(&x); }\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a call through a local holding a function needing 'static",
        "fn rd(x: &'static i32) i32 { return *x; }\nfn main() i32 { let g = rd; let x = 1; return g(&x); }\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a call through a generic tying type stores the argument",
        "fn push<T>(v: &mut Vector<T>, x: T) { v.push(x); }\nfn run<'a>(g: &'a i32) i32 {\n    let f: fn(&mut Vector<&'a i32>, &'a i32) = push::<&i32>;\n    let mut v = Vector::<&i32>::new();\n    { let x = 3; f(&mut v, &x); }\n    return **v.at(0);\n}\nfn main() i32 { let g = 1; return run(&g); }\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a call through a 'static dyn fn parameter with a local",
        "fn main() i32 {\n    let c = |x: &i32| *x;\n    let d: &dyn fn(&'static i32) i32 = &c;\n    let y = 5;\n    return d(&y);\n}\n",
        "this value must satisfy 'static",
    );
    h::expect_ok(
        "a generic bound naming 'static takes a function needing it",
        "const G: i32 = 3;\nfn call<F: fn(&'static i32) i32>(f: F) i32 { return f(&G); }\nfn rd(x: &'static i32) i32 { return *x; }\nfn main() i32 { return call(rd); }\n",
    );
    h::expect_err_msg(
        "a call through a generic bound naming 'static with a local",
        "fn call<F: fn(&'static i32) i32>(f: F) i32 { let x = 1; return f(&x); }\nfn main() i32 { return 0; }\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a closure argument stored into a capture",
        "const K: i32 = 0;\nfn main() i32 {\n    let mut out: &i32 = &K;\n    let mut c = |x: &i32| { out = x; };\n    let l = 5;\n    c(&l);\n    return *out;\n}\n",
        "a closure argument is stored where it must outlive the closure",
    );
    h::expect_ok(
        "a closure reading its argument into a capture's value",
        "fn main() i32 {\n    let a = 5;\n    let mut sum = 0;\n    let mut d = |x: &i32| { sum += *x; };\n    d(&a);\n    return sum - 5;\n}\n",
    );
    h::expect_ok(
        "calls through references to dyn fn values and function pointers",
        "fn one() i32 { return 1; }\nfn main() i32 {\n    let mut v = Vector::<Box<dyn fn() i32>>::new();\n    let k = 4;\n    let b: Box<dyn fn() i32> = move || k;\n    v.push(b);\n    let p: fn() i32 = one;\n    let rp = &p;\n    let rrp = &rp;\n    let c = || 2;\n    let d: &dyn fn() i32 = &c;\n    let rd = &d;\n    return v.at(0)() + rp() + rrp() + rd() - 8;\n}\n",
    );
    h::expect_err_msg(
        "a capturing closure as a function pointer",
        "fn main() i32 { let x = 5; let r = &x; let f: fn() i32 = || *r; return f(); }\n",
        "a capturing closure is not a function pointer 'fn() i32'",
    );
    h::expect_err_msg(
        "a closure returning a reference to its capture",
        "fn main() i32 {\n    let r: &i32;\n    { let x = 5; let c = || &x; r = c(); }\n    return *r;\n}\n",
        "returning a pointer/reference to a closure capture",
    );
    h::expect_err_msg(
        "a borrowed function pointer erased to &dyn fn",
        "fn one() i32 { return 1; }\nfn main() i32 { let p: fn() i32 = one; let d: &dyn fn() i32 = &p; return d(); }\n",
        "a runtime 'fn(..)' pointer cannot erase to 'dyn fn'",
    );
    h::expect_ok(
        "a covariant struct's lifetime in a function type",
        "struct P<'a> { pub v: &'a i32 }\nfn tk<'a>(p: P<'a>, x: &'a i32) i32 { return *p.v + *x; }\nfn main() i32 { let g: fn(P, &i32) i32 = tk; let x = 1; return g(P { v: &x }, &x) - 2; }\n",
    );
    h::expect_err_msg(
        "a struct invariant through a *mut field in a function type",
        "struct C<'a> { pub p: *mut &'a i32 }\nfn tk<'a>(c: C<'a>, x: &'a i32) { unsafe { *c.p = x; } }\nfn main() i32 { let g: fn(C, &i32) = tk; return 0; }\n",
        "the lifetimes of function 'tk' do not fit 'fn(C, &i32)'",
    );
    h::expect_err_msg(
        "a contravariant struct's lifetime in a function type",
        "struct K<'a> { pub f: fn(&'a i32) }\nfn tk<'a>(k: K<'a>, x: &'a i32) { (k.f)(x); }\nfn main() i32 { let g: fn(K, &i32) = tk; return 0; }\n",
        "the lifetimes of function 'tk' do not fit 'fn(K, &i32)'",
    );
    h::expect_err_msg(
        "a type path's lifetime argument in a rendered function type",
        "struct P<'a> { pub v: &'a i32 }\nfn tk(p: P, x: &i32) { let _ = *x; let _ = p; }\nfn main() i32 { let f: fn(P<'static>, &i32) = tk; let g: fn(P, &i32) = f; return 0; }\n",
        "the lifetimes of 'fn(P<'static>, &i32)' do not fit 'fn(P, &i32)'",
    );
    h::expect_err_msg(
        "a function type naming the enclosing lifetime in a message",
        "fn conv<'a>(f: fn(&'a i32)) fn(&i32) { return f; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of 'fn(&'a i32)' do not fit 'fn(&i32)'",
    );
    h::expect_ok(
        "a function type with nine lifetimes from outside it, called",
        "fn take<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h, 'i>(f: fn(&'a i32, &'b i32, &'c i32, &'d i32, &'e i32, &'f i32, &'g i32, &'h i32, &'i i32), pa: &'a i32, pb: &'b i32, pc: &'c i32, pd: &'d i32, pe: &'e i32, pf: &'f i32, pg: &'g i32, ph: &'h i32, pi: &'i i32) {\n    f(pa, pb, pc, pd, pe, pf, pg, ph, pi);\n}\nfn main() i32 { return 0; }\n",
    );
    h::expect_err_msg(
        "a function type with nine lifetimes from outside it, called with a local",
        "fn take<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h, 'i>(f: fn(&'a i32, &'b i32, &'c i32, &'d i32, &'e i32, &'f i32, &'g i32, &'h i32, &'i i32), pa: &'a i32, pb: &'b i32, pc: &'c i32, pd: &'d i32, pe: &'e i32, pf: &'f i32, pg: &'g i32, ph: &'h i32, pi: &'i i32) {\n    let l = 1;\n    f(pa, pb, pc, pd, pe, pf, pg, &l, pi);\n}\nfn main() i32 { return 0; }\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a function type with sixteen positions keeps each result's lifetime",
        "fn pick<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h>(pa: &'a i32, pb: &'b i32, pc: &'c i32, pd: &'d i32, pe: &'e i32, pf: &'f i32, pg: &'g i32, ph: &'h i32, qa: &'a i32, qb: &'b i32, qc: &'c i32, qd: &'d i32, qe: &'e i32, qf: &'f i32, qg: &'g i32, qh: &'h i32) &'h i32 { return qh; }\nfn main() i32 {\n    let f: for<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h> fn(&'a i32, &'b i32, &'c i32, &'d i32, &'e i32, &'f i32, &'g i32, &'h i32, &'a i32, &'b i32, &'c i32, &'d i32, &'e i32, &'f i32, &'g i32, &'h i32) &'h i32 = pick;\n    let x = 7;\n    let r: &i32;\n    {\n        let y = 1;\n        r = f(&y, &y, &y, &y, &y, &y, &y, &x, &y, &y, &y, &y, &y, &y, &y, &y);\n    }\n    return *r - 7;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a function with nine lifetimes converted to a type that relates them otherwise",
        "fn pick<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h, 'i>(pa: &'a i32, pb: &'b i32, pc: &'c i32, pd: &'d i32, pe: &'e i32, pf: &'f i32, pg: &'g i32, ph: &'h i32, pi: &'i i32) &'a i32 { return pa; }\nfn main() i32 {\n    let f: for<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h, 'i> fn(&'a i32, &'b i32, &'c i32, &'d i32, &'e i32, &'f i32, &'g i32, &'h i32, &'i i32) &'i i32 = pick;\n    return 0;\n}\n",
        "the lifetimes of function 'pick' do not fit",
    );
    h::expect_err_msg(
        "a function value tying two lifetimes fixed outside the type it converts to",
        "fn ret_a<'x>(a: &'x i32, b: &i32) &'x i32 { return a; }\nfn run<'a, 'b>(g: fn(fn(&'a i32, &'b i32) &'b i32)) { g(ret_a); }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'ret_a' do not fit",
    );
    h::expect_ok(
        "a function value tying two lifetimes fixed outside the type, as the declaration relates them",
        "fn ret_a<'x>(a: &'x i32, b: &i32) &'x i32 { return a; }\nfn run<'a: 'b, 'b>(g: fn(fn(&'a i32, &'b i32) &'b i32)) { g(ret_a); }\nfn id<'x>(a: &'x i32) &'x i32 { return a; }\nfn ok<'a, 'b>(pa: &'a i32) where 'a: 'b { let f: fn(&'a i32) &'b i32 = id; let _ = f(pa); }\nfn ret<'a: 'b, 'b>() fn(&'a i32) &'b i32 { return id; }\nfn main() i32 { return 0; }\n",
    );
    h::expect_ok(
        "a function value tying two lifetimes the written context names and the declaration relates",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nstruct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nstruct W<'p, 'q> { pub s: S<'p, 'q> }\nstruct G<T> { pub g: T }\nstruct H<T> { pub t: T }\nextend<T> H<T> {\n    pub fn put(self: &mut H<T>, x: T) { self.t = x; }\n}\nenum E<'a, 'b> { V(fn(&'a i32) &'b i32), N }\nfn ok1<'a: 'b, 'b>() S<'a, 'b> { return S { f: id }; }\nfn ok2<'a: 'b, 'b>() W<'a, 'b> { return W { s: S { f: id } }; }\nfn ok3<'a: 'b, 'b>() Option<fn(&'a i32) &'b i32> { return Option::<fn(&'a i32) &'b i32>::Some(id); }\nfn ok4<'a: 'b, 'b>() E<'a, 'b> { return E::V(id); }\nfn ok5<'a: 'b, 'b>() { let t: (fn(&'a i32) &'b i32, i32) = (id, 1); let _ = t; }\nfn ok6<'a: 'b, 'b>() [fn(&'a i32) &'b i32; 2] { return [id, id]; }\nfn ok7<'a: 'b, 'b>(s: &mut S<'a, 'b>) { s.f = id; }\nfn ok8<'a: 'b, 'b>() { let s = S::<'a, 'b> { f: id }; let _ = s; }\nfn ok9<'a: 'b, 'b>() G<fn(&'a i32) &'b i32> { return G { g: id }; }\nfn ok10<'a: 'b, 'b>(h: &mut H<fn(&'a i32) &'b i32>) { h.put(id); }\nfn ok11<'a: 'b, 'b>(v: &mut Vector<fn(&'a i32) &'b i32>) { v.push(id); }\nfn ok12<'a: 'b, 'b>() Box<S<'a, 'b>> { return Box::new(S { f: id }); }\nfn ok13<'a: 'b, 'b>(o: &mut Option<fn(&'a i32) &'b i32>) { *o = Option::<fn(&'a i32) &'b i32>::Some(id); }\nfn main() i32 { return 0; }\n",
    );
    h::expect_err_msg(
        "a struct literal's field tying two lifetimes its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nstruct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nfn bad<'a, 'b>() S<'a, 'b> { return S { f: id }; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'id' do not fit",
    );
    h::expect_err_msg(
        "a variant's payload tying two lifetimes its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nenum E<'a, 'b> { V(fn(&'a i32) &'b i32), N }\nfn bad<'a, 'b>() E<'a, 'b> { return E::V(id); }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'id' do not fit",
    );
    h::expect_err_msg(
        "a field assignment tying two lifetimes its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nstruct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nfn bad<'a, 'b>(s: &mut S<'a, 'b>) { s.f = id; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'id' do not fit",
    );
    h::expect_err_msg(
        "a generic method's argument tying two lifetimes its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nfn bad<'a, 'b>(v: &mut Vector<fn(&'a i32) &'b i32>) { v.push(id); }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'id' do not fit",
    );
    h::expect_err_msg(
        "a field of an elided instance tying two of its lifetimes",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nstruct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nfn bad(s: &mut S) { s.f = id; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'id' do not fit",
    );
    h::expect_ok(
        "an unannotated local's literal takes the lifetimes its later uses' written types give",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nstruct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nstruct W<'p, 'q> { pub s: S<'p, 'q> }\nfn ok1<'a: 'b, 'b>() S<'a, 'b> { let s = S { f: id }; return s; }\nfn ok2<'a: 'b, 'b>() fn(&'a i32) &'b i32 { let s = S { f: id }; return s.f; }\nfn ok3<'a: 'b, 'b>() fn(&'a i32) &'b i32 { let s = S { f: id }; let g = s.f; return g; }\nfn ok4<'a: 'b, 'b>() W<'a, 'b> { let w = W { s: S { f: id } }; return w; }\nfn ok5<'a, 'b>(x: &'a i32) i32 { let s = S { f: id }; return *(s.f)(x); }\nfn ok6<'a, 'b>(g: fn(&'a i32) &'b i32) fn(&'a i32) &'b i32 { let s = S { f: g }; return s.f; }\nfn ok7<'a: 'b, 'b>(t: &mut S<'a, 'b>) { let s = S { f: id }; *t = s; }\nfn main() i32 { return 0; }\n",
    );
    h::expect_ok(
        "a function value returned with its lifetimes swapped, as the declaration relates them",
        "fn swap<'p, 'q: 'p>(f: fn(&'p i32) &'q i32) fn(&'q i32) &'p i32 { return f; }\nfn main() i32 { return 0; }\n",
    );
    h::expect_err_msg(
        "an unannotated local's literal returned as a type its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nstruct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nfn bad<'a, 'b>() S<'a, 'b> { let s = S { f: id }; return s; }\nfn main() i32 { return 0; }\n",
        "mismatched types",
    );
    h::expect_err_msg(
        "an unannotated local's field returned as a type its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nstruct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nfn bad<'a, 'b>() fn(&'a i32) &'b i32 { let s = S { f: id }; let g = s.f; return g; }\nfn main() i32 { return 0; }\n",
        "do not fit 'fn(&'a i32) &'b i32'",
    );
    h::expect_err_msg(
        "an unannotated local swapping the lifetimes of the function it holds",
        "struct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nfn bad<'p, 'q>(g: fn(&'p i32) &'q i32) S<'q, 'p> { let s = S { f: g }; return s; }\nfn main() i32 { return 0; }\n",
        "mismatched types",
    );
    h::expect_err_msg(
        "an unannotated local stored where no written type names its lifetimes",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nstruct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nfn bad(t: &mut S) { let s = S { f: id }; *t = s; }\nfn main() i32 { return 0; }\n",
        "mismatched types",
    );
    h::expect_err_msg(
        "a function value returned with its lifetimes swapped",
        "fn swap<'p, 'q>(f: fn(&'p i32) &'q i32) fn(&'q i32) &'p i32 { return f; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of 'fn(&'p i32) &'q i32' do not fit 'fn(&'q i32) &'p i32'",
    );
    h::expect_err_msg(
        "a field's function value returned with its lifetimes swapped",
        "struct S<'p, 'q> { pub f: fn(&'p i32) &'q i32 }\nfn swap<'p, 'q>(s: S<'p, 'q>) fn(&'q i32) &'p i32 { return s.f; }\nfn main() i32 { return 0; }\n",
        "do not fit 'fn(&'q i32) &'p i32'",
    );
    h::expect_err_msg(
        "a boxed function value returned with its lifetimes swapped",
        "fn swap<'p, 'q>(f: Box<dyn fn(&'p i32) &'q i32>) Box<dyn fn(&'q i32) &'p i32> { return f; }\nfn main() i32 { return 0; }\n",
        "mismatched types",
    );
    h::expect_err_msg(
        "a long type in a message is not cut",
        "fn pick<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h, 'i>(pa: &'a i32, pb: &'b i32, pc: &'c i32, pd: &'d i32, pe: &'e i32, pf: &'f i32, pg: &'g i32, ph: &'h i32, pi: &'i i32) &'a i32 { return pa; }\nfn main() i32 {\n    let b: Box<dyn for<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h, 'i> fn(&'a i32, &'b i32, &'c i32, &'d i32, &'e i32, &'f i32, &'g i32, &'h i32, &'i i32) &'i i32> = Box::new(pick);\n    return 0;\n}\n",
        "&'h i32, &'i i32) &'a i32, Global>'",
    );
    h::expect_err_msg(
        "a let's function type tying two lifetimes its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nfn bad<'a, 'b>(pa: &'a i32) { let f: fn(&'a i32) &'b i32 = id; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'id' do not fit 'fn(&'a i32) &'b i32'",
    );
    h::expect_err_msg(
        "a returned function tying two lifetimes its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nfn bad<'a, 'b>() fn(&'a i32) &'b i32 { return id; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'id' do not fit 'fn(&'a i32) &'b i32'",
    );
    h::expect_err_msg(
        "an assigned function tying two lifetimes its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nfn bad<'a, 'b>(g: fn(&'a i32) &'b i32) { let mut f: fn(&'a i32) &'b i32 = g; f = id; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'id' do not fit 'fn(&'a i32) &'b i32'",
    );
    h::expect_err_msg(
        "a local of a function's own type given a function whose result borrows another parameter",
        "fn first<'a>(a: &'a i32, b: &i32, c: &i32) &'a i32 { return a; }\nfn last<'p>(a: &i32, b: &i32, p: &'p i32) &'p i32 { return p; }\nfn main() i32 {\n    let x = 5;\n    let mut f = first;\n    f = last;\n    let r: &i32;\n    {\n        let y = 6;\n        r = f(&x, &x, &y);\n    }\n    return *r;\n}\n",
        "mismatched types",
    );
    h::expect_ok(
        "a called closure naming eight lifetimes from outside it",
        "fn put<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h>(a: &'a i32, b: &'b i32, c: &'c i32, d: &'d i32, e: &'e i32, f: &'f i32, g: &'g i32, h: &'h i32) i32 {\n    let k = |p: &'a i32, q: &'b i32, r: &'c i32, s: &'d i32, t: &'e i32, u: &'f i32, v: &'g i32, w: &'h i32| *p + *q + *r + *s + *t + *u + *v + *w;\n    return k(a, b, c, d, e, f, g, h);\n}\nfn main() i32 { let x = 1; return put(&x, &x, &x, &x, &x, &x, &x, &x) - 8; }\n",
    );
    h::expect_ok(
        "a nested function type taking the value's lifetime gets a more general one",
        "fn tk<'a>(x: &'a i32, b: Box<dyn fn(&'a i32)>) &'a i32 { b(x); return x; }\nconst G: i32 = 4;\nfn main() i32 {\n    let g: fn(&'static i32, Box<dyn fn(&i32)>) &i32 = tk;\n    let b: Box<dyn fn(&i32)> = |x: &i32| { let _ = *x; };\n    return *g(&G, b) - 4;\n}\n",
    );
    h::expect_err_msg(
        "a nested function type narrower than the value's",
        "fn tk<'a>(x: &'a i32, b: Box<dyn fn(&'a i32)>) &'a i32 { b(x); return x; }\nfn main() i32 { let g: fn(&i32, Box<dyn fn(&'static i32)>) &i32 = tk; return 0; }\n",
        "the lifetimes of function 'tk' do not fit",
    );
    h::expect_err_msg(
        "a higher-ranked parameter given a narrower function",
        "fn ap(f: fn(&i32), x: &i32) { f(x); }\nfn main() i32 { let g: fn(fn(&'static i32), &'static i32) = ap; return 0; }\n",
        "the lifetimes of function 'ap' do not fit",
    );
    h::expect_ok(
        "a parameter taking a narrower function given a higher-ranked one",
        "const G: i32 = 2;\nfn ap2(f: fn(&'static i32)) { f(&G); }\nfn rd(x: &i32) { let _ = *x; }\nfn main() i32 { let g: fn(fn(&i32)) = ap2; g(rd); return 0; }\n",
    );
    h::expect_ok(
        "a higher-ranked result used as a narrower one",
        "fn rd(x: &i32) i32 { return *x; }\nfn mk() fn(&i32) i32 { return rd; }\nconst G: i32 = 3;\nfn main() i32 { let g: fn() fn(&'static i32) i32 = mk; return g()(&G) - 3; }\n",
    );
    h::expect_err_msg(
        "a narrower result used as a higher-ranked one",
        "fn rs(x: &'static i32) i32 { return *x; }\nfn mk2() fn(&'static i32) i32 { return rs; }\nfn main() i32 { let g: fn() fn(&i32) i32 = mk2; return 0; }\n",
        "the lifetimes of function 'mk2' do not fit",
    );
    h::expect_err_msg(
        "a nested function type substitution fixes",
        "struct H<T> { pub f: fn(T, fn(T)) }\nfn tk(x: &i32, g: fn(&i32)) { g(x); }\nfn main() i32 { let h = H::<&i32> { f: tk }; return 0; }\n",
        "do not fit 'fn(&'1 i32, fn(&'1 i32))'",
    );
    h::expect_ok(
        "a call choosing the callee's lifetime as 'static for a function argument",
        "fn st(x: &'static i32) { let _ = *x; }\nfn put<'a>(f: fn(&'a i32), x: &'a i32) { f(x); }\nconst G: i32 = 1;\nfn main() i32 { put(st, &G); return 0; }\n",
    );
    h::expect_err_msg(
        "a call whose function argument makes the callee's lifetime 'static",
        "fn st(x: &'static i32) { let _ = *x; }\nfn put<'a>(f: fn(&'a i32), x: &'a i32) { f(x); }\nfn main() i32 { let l = 1; put(st, &l); return 0; }\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a call whose function argument makes a type parameter's lifetime 'static",
        "fn st(x: &'static i32) { let _ = *x; }\nfn app<T>(f: fn(T), x: T) { f(x); }\nfn main() i32 { let l = 1; app(st, &l); return 0; }\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a call whose function argument ties two of the callee's lifetimes",
        "fn tie<'x>(a: &'x i32, out: &mut Vector<&'x i32>) { out.push(a); }\nfn run<'a, 'b>(f: fn(&'a i32, &mut Vector<&'b i32>), x: &'a i32, v: &mut Vector<&'b i32>) { f(x, v); }\nfn main() i32 {\n    let mut v = Vector::<&i32>::new();\n    { let l = 1; run(tie, &l, &mut v); }\n    let n = v.len() as i32;\n    v.free();\n    return n;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_ok(
        "a call through a function value choosing its lifetime for a function argument",
        "fn keep<'a>(f: fn(&'a i32), x: &'a i32) { f(x); }\nconst G: i32 = 3;\nfn st(x: &'static i32) { let _ = *x; }\nfn main() i32 { let k: for<'a> fn(fn(&'a i32), &'a i32) = keep; k(st, &G); return 0; }\n",
    );
    h::expect_err_msg(
        "a call through a function value whose function argument makes its lifetime 'static",
        "fn keep<'a>(f: fn(&'a i32), x: &'a i32) { f(x); }\nfn st(x: &'static i32) { let _ = *x; }\nfn main() i32 { let k: for<'a> fn(fn(&'a i32), &'a i32) = keep; let l = 1; k(st, &l); return 0; }\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a field's function type named with its base's lifetime argument",
        "struct S<'a> { pub f: fn(&'a i32) }\nfn conv<'x>(s: &S<'x>) fn(&i32) { return s.f; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of 'fn(&'x i32)' do not fit 'fn(&i32)'",
    );
    h::expect_err_msg(
        "a local's function type named through its initializer",
        "fn conv<'a>(f: fn(&'a i32)) fn(&i32) { let g = f; return g; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of 'fn(&'a i32)' do not fit 'fn(&i32)'",
    );
    h::expect_err_msg(
        "a call through a function type substitution made wide, with lifetimes it does not relate",
        "struct H<T> { pub f: fn(T, T) }\nstruct E<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h> { pub a: &'a i32, pub b: &'b i32, pub c: &'c i32, pub d: &'d i32, pub e: &'e i32, pub f: &'f i32, pub g: &'g i32, pub h: &'h i32 }\nfn call(h: &H<E>, e: E) { (h.f)(e, e); }\nfn main() i32 { return 0; }\n",
        "borrowed value does not live long enough",
    );
    h::expect_ok(
        "a call through a function type substitution made wide",
        "struct H<T> { pub f: fn(T, T) }\nstruct E<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h> { pub a: &'a i32, pub b: &'b i32, pub c: &'c i32, pub d: &'d i32, pub e: &'e i32, pub f: &'f i32, pub g: &'g i32, pub h: &'h i32 }\nfn call<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h>(h: &H<E<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h>>, e: E<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h>) { (h.f)(e, e); }\nfn main() i32 { return 0; }\n",
    );
    h::expect_ok(
        "a closure call stores each argument only into the captures its body stores it into",
        "fn put<'a, 'h>(a: &'a i32, h: &'h i32, out: &mut Vector<&'h i32>, log: &mut Vector<&'a i32>) {\n    let mut k = |w: &'h i32, p: &'a i32| {\n        out.push(w);\n        log.push(p);\n    };\n    k(h, a);\n}\nfn main() i32 { return 0; }\n",
    );
    h::expect_err_msg(
        "a closure argument at one enclosing lifetime stored into a capture at another",
        "fn put<'a, 'h>(a: &'a i32, h: &'h i32, out: &mut Vector<&'h i32>) {\n    let mut k = |w: &'h i32, p: &'a i32| { out.push(p); };\n    k(h, a);\n}\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
    h::expect_err_msg(
        "a closure owning the capture its argument is stored into holds the argument",
        "fn f<'h>(h: &'h mut i32, g: &'h i32) i32 {\n    let mut v: Vector<&'h i32> = Vector::new();\n    let mut k = |w: &'h i32| { v.push(w); };\n    k(&*h);\n    *h = 6;\n    k(g);\n    return 0;\n}\nfn main() i32 { return 0; }\n",
        "cannot assign to this value while it is borrowed",
    );
    h::expect_err_msg(
        "a local's function type naming a lifetime no parameter's own reference names",
        "fn sink(x: &i32) { let _ = *x; }\nfn put<'h>(out: &mut Vector<&'h i32>) {\n    let g: fn(&'h i32) = sink;\n    let y = 1;\n    g(&y);\n}\nfn main() i32 { return 0; }\n",
        "borrowed value does not live long enough",
    );
}

fn function_type_lifetimes_cases(b: &mut h::ExitBatch) {
    b.add(
        "a function type with sixteen positions and eight lifetimes chosen at each call",
        "fn pick<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h>(pa: &'a i32, pb: &'b i32, pc: &'c i32, pd: &'d i32, pe: &'e i32, pf: &'f i32, pg: &'g i32, ph: &'h i32, qa: &'a i32, qb: &'b i32, qc: &'c i32, qd: &'d i32, qe: &'e i32, qf: &'f i32, qg: &'g i32, qh: &'h i32) &'h i32 { return qh; }\nfn main() i32 {\n    let f: for<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h> fn(&'a i32, &'b i32, &'c i32, &'d i32, &'e i32, &'f i32, &'g i32, &'h i32, &'a i32, &'b i32, &'c i32, &'d i32, &'e i32, &'f i32, &'g i32, &'h i32) &'h i32 = pick;\n    let x = 7;\n    let r: &i32;\n    {\n        let y = 1;\n        r = f(&y, &y, &y, &y, &y, &y, &y, &x, &y, &y, &y, &y, &y, &y, &y, &x);\n    }\n    return *r - 7;\n}\n",
        0,
    );
}

// Loop precision. A `borrow_dead_after` that bails unconditionally inside ANY loop ("never dead")
// rejects a borrow that genuinely ended before a later mutation in the same iteration. Source-
// order last-use is valid for a binding CONFINED to the loop body: it is re-created every iteration
// and dies at the end of each one, so no use of it can execute after a given point via the back edge.
// A longer-lived binding stays conservatively live, because a use earlier in the source can execute
// after the mutation on the next iteration.
// A pattern binding is bound afresh every time its arm is entered, so a move recorded on a PREVIOUS binding
// says nothing about this one. The loop-body walk runs twice on purpose (to catch conflicts that only show
// up across the back edge), and without that reset the second pass saw the first pass's move and rejected
// the arm's own use: while the identical code outside a loop, or with a `let` binding, was accepted.
// The repeat count is part of the type, so it has to be constant (or a const-generic form each instance
// folds), and every slot holds its own copy, which only a Copy value can provide.
@test
fn array_repeat_requirements() {
    h::expect_ok(
        "a const-foldable count is accepted",
        "const N: usize = 4;\nfn main() i32 {\n    let a: [u8; 4] = [7u8; N];\n    return a[0] as i32 - 7;\n}\n",
    );
    h::expect_err_msg(
        "a runtime count is rejected",
        "extern \"C\" { fn rand() i32; }\nfn main() i32 {\n    let n = unsafe rand() as usize;\n    let a = [1u8; n];\n    return a[0] as i32;\n}\n",
        "must be a constant expression",
    );
    h::expect_err_msg(
        "repeating a value that owns resources is rejected",
        "fn main() i32 {\n    let a = [String::from_str(\"x\"); 2];\n    return a[0].len() as i32;\n}\n",
        "owns resources",
    );
    // A const-generic count may exceed one in some instance, so the value must be Copy in every one.
    h::expect_ok(
        "a const-generic count over a Copy value is accepted",
        "fn f<T: Copy, const N: usize>(v: T) [T; N] {\n    return [v; N];\n}\nfn g<const N: usize>() [[u8; N]; 2] {\n    return [[0u8; N]; 2];\n}\nfn main() i32 {\n    return 0;\n}\n",
    );
    h::expect_err_msg(
        "a const-generic count over an owning type parameter is rejected",
        "fn f<T, const N: usize>(v: T) [T; N] {\n    return [v; N];\n}\nfn main() i32 {\n    return 0;\n}\n",
        "an array repeat needs a value that can be copied; this one owns resources",
    );
    h::expect_err_msg(
        "a repeated exclusive reference is rejected",
        "fn main() i32 {\n    let mut x = 1;\n    let a = [&mut x; 2];\n    return 0;\n}\n",
        "an array repeat needs a value that can be copied; '&mut i32' is not 'Copy'",
    );
    h::expect_err_msg(
        "a runtime count in a generic body is still rejected",
        "fn f<const N: usize>(n: usize) [u8; N] {\n    return [0u8; n];\n}\nfn main() i32 {\n    return 0;\n}\n",
        "an array repeat count must be a constant expression",
    );
}

@test
fn arm_binding_rebinds_each_iteration() {
    h::expect_ok(
        "an arm binding moved into a closure is fine on the next iteration",
        "fn apply<F: fn move() i64>(f: F) i64 { return f(); }\nfn main() i32 {\n    let mut total: i64 = 0;\n    for _i in 0..3 {\n        let mut v = Vector::<i64>::new();\n        v.push(7);\n        switch Option::<Vector<i64>>::Some(v) {\n            Some(got) => { total = total + apply(fn() i64 { return *got.at(0); }); },\n            None => {},\n        }\n    }\n    return (total - 21) as i32;\n}\n",
    );
    // The reset is per BINDING, not a licence to use one twice: a second capture in the same arm is still
    // a use after move.
    h::expect_err_msg(
        "capturing the same arm binding twice is still rejected",
        "fn apply<F: fn move() i64>(f: F) i64 { return f(); }\nfn main() i32 {\n    let mut total: i64 = 0;\n    for _i in 0..2 {\n        let mut v = Vector::<i64>::new();\n        v.push(1);\n        switch Option::<Vector<i64>>::Some(v) {\n            Some(got) => {\n                total = total + apply(fn() i64 { return *got.at(0); });\n                total = total + apply(fn() i64 { return *got.at(0); });\n            },\n            None => {},\n        }\n    }\n    return total as i32;\n}\n",
        "use of moved value",
    );
}

@test
fn loop_borrow_precision() {
    // Confined to the loop body and dead before the mutation -> accepted (was rejected). The inner
    // block is what keeps the borrow in play: borrow_nll_drop only drops borrows of the CURRENT scope.
    h::expect_ok(
        "a loop-local borrow that ends before a later mutation is accepted",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    for i in 0..3 {\n        let r = v.at(0);\n        {\n            let n = *r;\n            v.push(n);\n        }\n    }\n    return v.len() as i32 - 4;\n}\n",
    );
    // Still live across the mutation -> rejected.
    h::expect_err_msg(
        "a loop-local borrow still live across the mutation is rejected",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    for i in 0..3 {\n        let r = v.at(0);\n        {\n            v.push(2);\n            let n = *r;\n        }\n    }\n    return 0;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    // Declared OUTSIDE the loop: the use executes again after the mutation via the back edge, so it
    // must stay conservatively live even though the use precedes the mutation in source order.
    h::expect_err_msg(
        "a borrow declared outside the loop stays live across the back edge",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    let r = v.at(0);\n    for i in 0..3 {\n        let n = *r;\n        v.push(2);\n    }\n    return 0;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
}

// An unbounded type parameter OWNS (Rust's default): a generic body may use a `T` value once, and only a
// `Copy` bound, inline, in a `where` clause or through a bound's superinterface, lets it copy. `Copy` is
// derived from the type's shape; a written conformance must agree with the derivation.
@test
fn copy_marker() {
    h::expect_err_msg(
        "copying an unbounded T twice is a use of a moved value",
        "fn twice<T>(x: T) T { let a = x; let b = x; return a; }\nfn main() i32 { return twice(3) - 3; }\n",
        "use of moved value",
    );
    h::expect_err_msg(
        "an unbounded T is not copied out of a reference",
        "fn get<T>(r: &T) T { return *r; }\nfn main() i32 { let x = 3; return get(&x) - 3; }\n",
        "cannot move a value of a type parameter out of a dereference",
    );
    h::expect_err_msg(
        "an owning type cannot declare Copy",
        "extend String as Copy {}\nfn main() i32 { return 0; }\n",
        "'Copy' cannot be declared for 'String<Global>': it owns memory",
    );
    h::expect_err_msg(
        "an aggregate with a non-Copy member cannot declare Copy",
        "struct R<'a> { pub r: &'a mut i32 }\nextend<'a> R<'a> as Copy {}\nfn main() i32 { return 0; }\n",
        "a member is not 'Copy'",
    );
    h::expect_err_msg(
        "a T: Copy generic rejects an owning argument",
        "fn dup<T: Copy>(x: T) T { return x; }\nfn main() i32 { let s = dup(String::from_str(\"x\")); return 0; }\n",
        "does not satisfy bound 'Copy'",
    );
    h::expect_err_msg(
        "&mut T is not Copy",
        "fn dup<T: Copy>(x: T) {}\nfn main() i32 { let mut v = 1; dup(&mut v); return 0; }\n",
        "does not satisfy bound 'Copy'",
    );
    h::expect_err_msg(
        "a T: Copy generic rejects an unbounded parameter",
        "fn dup<T: Copy>(x: T) T { return x; }\nfn pass<U>(x: U) U { return dup(x); }\nfn main() i32 { return pass(1) - 1; }\n",
        "does not satisfy bound 'Copy'",
    );
    h::expect_ok(
        "a T: Copy body copies freely, and a plain struct of scalars derives Copy",
        "struct P { pub x: i32, pub y: f64 }\nfn twice<T: Copy>(x: T) T { let a = x; let b = x; return b; }\nfn main() i32 { let p = twice(P { x: 1, y: 2.0 }); return twice(3) - 3 + p.x - 1; }\n",
    );
    h::expect_ok(
        "a written Copy that restates the derivation is accepted; shared references are Copy",
        "struct Q { pub x: i32, pub r: *const i32 }\nextend Q as Copy {}\nfn dup<T: Copy>(x: T) T { let a = x; return x; }\nfn main() i32 { let v = 2; let q = dup(Q { x: 1, r: &v }); return *dup(&v) - q.x - 1; }\n",
    );
    h::expect_ok(
        "a bound whose superinterface is Copy makes T copyable",
        "interface Handle: Copy {}\n@derive(Handle)\nstruct H { pub id: i32 }\nfn two<T: Handle>(h: T) T { let a = h; let b = h; return a; }\nfn main() i32 { return two(H { id: 4 }).id - 4; }\n",
    );
    h::expect_ok(
        "a where-clause Copy bound makes T copyable",
        "fn twice<T>(x: T) T where T: Copy { let a = x; return x; }\nfn main() i32 { return twice(3) - 3; }\n",
    );
    h::expect_ok(
        "a method's where-clause Copy bound on its extend's T makes T copyable there, closures included",
        "struct P<T> { pub a: T, pub b: T }\nextend<T> P<T> {\n    fn keep(self: &mut Self, v: T) { self.a = v; }\n    fn pad(self: &mut Self, v: T) where T: Copy { let f = || { let c = v; }; f(); self.a = v; self.b = v; }\n}\nfn main() i32 { let mut p = P::<i32> { a: 0, b: 0 }; p.pad(3); return p.a + p.b - 6; }\n",
    );
    h::expect_err_msg(
        "a where-clause Copy bound on the extend's T holds only in its own method",
        "struct P<T> { pub a: T, pub b: T }\nextend<T> P<T> {\n    fn pad(self: &mut Self, v: T) where T: Copy { self.a = v; self.b = v; }\n    fn two(self: &mut Self, v: T) { self.a = v; self.b = v; }\n}\nfn main() i32 { return 0; }\n",
        "use of moved value",
    );
}

// `&mut T` is INVARIANT in T: a callee may write either referent's contents into the other (`swap`),
// so two `&mut T` arguments for the same callee type variable must have equal lifetimes. Passing a
// long-lived and a short-lived reference lets the long one end up holding the short one's referent
// (ASan stack-use-after-scope). The swap itself is valid and must keep compiling.
@test
fn mut_ref_invariance() {
    h::expect_err_msg(
        "swapping references of different lifetimes through &mut T is rejected",
        "fn swap2<T: Copy>(a: &mut T, b: &mut T) { let t = *a; *a = *b; *b = t; }\nfn main() i32 {\n    let outer = 1;\n    let mut held: &i32 = &outer;\n    {\n        let inner = 9;\n        let mut tmp: &i32 = &inner;\n        swap2(&mut held, &mut tmp);\n    }\n    return *held;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_ok(
        "swapping plain values through &mut T is fine",
        "fn swap2<T: Copy>(a: &mut T, b: &mut T) { let t = *a; *a = *b; *b = t; }\nfn main() i32 {\n    let mut x = 1;\n    let mut y = 2;\n    swap2(&mut x, &mut y);\n    return x - 2;\n}\n",
    );
    h::expect_ok(
        "swapping references of the same lifetime is fine",
        "fn swap2<T: Copy>(a: &mut T, b: &mut T) { let t = *a; *a = *b; *b = t; }\nfn main() i32 {\n    let p = 1;\n    let q = 2;\n    let mut m: &i32 = &p;\n    let mut n: &i32 = &q;\n    swap2(&mut m, &mut n);\n    return *m - 2;\n}\n",
    );
    // Invariance is a property of `&mut` itself, not of the pointee being a bare type variable: the
    // regions inside `Cell<T>` must match too. This was a hole (ASan stack-use-after-scope) while the
    // check only recognised `&mut T`.
    h::expect_err_msg(
        "swapping &mut Cell<T> of different lifetimes is rejected",
        "struct Cell<T> { pub v: T }\nfn swapcell<T: Copy>(a: &mut Cell<T>, b: &mut Cell<T>) { let t = a.v; a.v = b.v; b.v = t; }\nfn main() i32 {\n    let outer = 1;\n    let mut held = Cell::<&i32> { v: &outer };\n    {\n        let inner = 9;\n        let mut tmp = Cell::<&i32> { v: &inner };\n        swapcell(&mut held, &mut tmp);\n    }\n    return *held.v;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_ok(
        "swapping &mut Cell<T> of the same lifetime is fine",
        "struct Cell<T> { pub v: T }\nfn swapcell<T: Copy>(a: &mut Cell<T>, b: &mut Cell<T>) { let t = a.v; a.v = b.v; b.v = t; }\nfn main() i32 {\n    let p = 1;\n    let q = 2;\n    let mut m = Cell::<&i32> { v: &p };\n    let mut n = Cell::<&i32> { v: &q };\n    swapcell(&mut m, &mut n);\n    return *m.v - 2;\n}\n",
    );
    h::expect_ok(
        "swapping &mut Cell<T> of plain values is unconstrained",
        "struct Cell<T> { pub v: T }\nfn swapcell<T: Copy>(a: &mut Cell<T>, b: &mut Cell<T>) { let t = a.v; a.v = b.v; b.v = t; }\nfn main() i32 {\n    let mut m = Cell::<i32> { v: 1 };\n    let mut n = Cell::<i32> { v: 2 };\n    swapcell(&mut m, &mut n);\n    return m.v - 2;\n}\n",
    );
}

// A generic function has no type of its own: only a fn pointer to one of its instances does. Naming
// one where a fn-pointer type is wanted binds its type parameters from that signature; with nothing to
// bind them, the value is rejected instead of reaching codegen unsubstituted.
@test
fn generic_fn_as_value() {
    h::expect_err_msg(
        "a signature the type arguments cannot satisfy is rejected",
        "fn id<T>(v: T) T { return v; }\nfn main() i32 {\n    let f: fn(i32) i64 = id;\n    return f(0) as i32;\n}\n",
        "mismatched types: expected 'fn(i32) i64', found 'fn(T) T'",
    );
    h::expect_err_msg(
        "an inferred binding cannot name a generic fn",
        "fn id<T>(v: T) T { return v; }\nfn main() i32 {\n    let f = id;\n    return f(0);\n}\n",
        "cannot infer the type of a generic function used as a value",
    );
    // A generic struct's function-type field substitutes its signature: the mismatch names the
    // instance's parameter types, not the declaration's `T`.
    h::expect_err_msg(
        "a substituted function-type field rejects another signature",
        "struct W<T> { pub f: fn(T) T }\nfn dbl(x: i64) i64 { return x * 2; }\nfn main() i32 {\n    let w = W::<i32> { f: dbl };\n    return w.f(1);\n}\n",
        "expected 'fn(i32) i32', found 'fn(i64) i64'",
    );
    // The two sides of a fn-type mismatch must be distinguishable, never both a bare "fn".
    h::expect_err_msg(
        "a fn-type mismatch names both signatures",
        "fn take(v: i64) i64 { return v; }\nfn main() i32 {\n    let f: fn(i32) i32 = take;\n    return f(0);\n}\n",
        "expected 'fn(i32) i32', found 'fn(i64) i64'",
    );
}

fn generic_fn_as_value_cases(b: &mut h::ExitBatch) {
    b.add(
        "a generic fn coerces to an annotated fn pointer",
        "fn id<T>(v: T) T { return v; }\nfn main() i32 {\n    let f: fn(i32) i32 = id;\n    let g: fn(i64) i64 = id;\n    return f(3) + (g(4) as i32) - 7;\n}\n",
        0,
    );
    b.add(
        "a turbofish binds the arguments the signature would infer",
        "fn id<T>(v: T) T { return v; }\nfn main() i32 {\n    let f: fn(i32) i32 = id::<i32>;\n    return f(9) - 9;\n}\n",
        0,
    );
    b.add(
        "a generic fn coerces in argument position",
        "fn twice<T>(v: T) T { return v; }\nfn apply(f: fn(i32) i32, x: i32) i32 { return f(x); }\nfn main() i32 {\n    return apply(twice, 5) - 5;\n}\n",
        0,
    );
    b.add(
        "lifetimes survive the coercion",
        "fn id<'a, T>(v: &'a T) &'a T { return v; }\nfn main() i32 {\n    let x = 7;\n    let f: fn(&i32) &i32 = id;\n    return *f(&x) - 7;\n}\n",
        0,
    );
    // Every type argument given: the value is a pointer to that instance, whose type is known.
    b.add(
        "an inferred binding takes a fully turbofished generic fn",
        "fn id<T>(v: T) T { return v; }\nfn main() i32 {\n    let f = id::<i32>;\n    return f(4) - 4;\n}\n",
        0,
    );
}

// A zero-length array is a legal type: it types the `[]` literal, and a fn pointer naming one must
// match the definition it points at (an array parameter decays, so its const lands on the element).
@test
fn zero_length_arrays() {
    h::expect_err_msg(
        "an empty array literal with no context is still rejected",
        "fn main() i32 {\n    let e = [];\n    return 0;\n}\n",
        "cannot infer the element type of an empty array literal",
    );
    h::expect_err_msg(
        "a negative array length is rejected",
        "fn main() i32 {\n    let e: [i32; 0 - 1] = [];\n    return 0;\n}\n",
        "array length must be a non-negative constant expression",
    );
}

fn zero_length_arrays_cases(b: &mut h::ExitBatch) {
    b.add(
        "an empty array literal takes its type from the context",
        "fn main() i32 {\n    let e: [i32; 0] = [];\n    return sizeof(e) as i32;\n}\n",
        0,
    );
    b.add(
        "a zero-length array passes through a fn pointer",
        "fn pick(_: [i32; 0], a: i32) i32 { return a; }\nfn main() i32 {\n    let f: fn([i32; 0], i32) i32 = pick;\n    let e: [i32; 0] = [];\n    return f(e, 4) - 4;\n}\n",
        0,
    );
    b.add(
        "an array parameter reaches a fn pointer unchanged",
        "fn take(a: [i32; 2], b: i32) i32 { return a[0] + b; }\nfn main() i32 {\n    let f: fn([i32; 2], i32) i32 = take;\n    let v: [i32; 2] = [3, 0];\n    return f(v, 4) - 7;\n}\n",
        0,
    );
    b.add(
        "a zero-length Array instantiates and reports its length",
        "fn main() i32 {\n    let a = Array::<i32, 0>::new();\n    return a.len() as i32;\n}\n",
        0,
    );
    // A zero-length array member is zero-sized in the layout model and in C (`T x[0]`), whatever
    // spells the zero: a literal, a const argument, or an Array instance. The emitted layout
    // _Static_asserts hold, a zero value of such a struct compiles, and the Array API runs at N = 0.
    b.add(
        "zero-length array members are zero-sized in the model and in C",
        "struct S { pub a: [u32; 0], pub b: u8 }\nstruct W<const N: usize> { pub d: [u32; N] }\nstruct Z { pub w: W<0>, pub x: u8 }\nstatic_assert(sizeof(S) == 4);\nstatic_assert(sizeof(W<0>) == 0 && alignof(W<0>) == 4);\nstatic_assert(sizeof(Z) == 4);\nstatic_assert(sizeof(Array<u64, 0>) == 0);\nfn main() i32 {\n    let s = S { a: [], b: 1 };\n    let z = Z { w: W::<0> { d: [] }, x: 2 };\n    let mut a = Array::<u64, 0>::new();\n    a.reverse();\n    let m = a.map(|x: &u64| *x + 1);\n    let rt = sizeof(S) + sizeof(W<0>) + sizeof(Z) + sizeof(Array<u64, 0>);\n    return (rt + m.len()) as i32 - 8 + s.b as i32 + z.x as i32 - 3;\n}\n",
        0,
    );
}

// A `[T; N]` member records its length symbolically, so the layout model reads N from the instance:
// a false `static_assert` over an Array instance, or over a struct holding one, is an error. A top-level
// assert whose condition still does not fold once every module is typed is an error, not a pass.
@test
fn const_generic_array_layout() {
    h::expect_err_msg(
        "a false sizeof assert over an Array instance fails",
        "static_assert(sizeof(Array<u64, 4>) == 7, \"no\");\nfn main() i32 { return 0; }\n",
        "static assertion failed",
    );
    h::expect_err_msg(
        "a false sizeof assert over a struct with an Array field fails",
        "struct H { pub a: Array<u64, 4>, pub b: u8 }\nstatic_assert(sizeof(H) == 33, \"no\");\nfn main() i32 { return 0; }\n",
        "static assertion failed",
    );
    h::expect_err_msg(
        "a false sizeof assert over an arithmetic length fails",
        "struct T<const N: usize> { pub x: u8, pub d: [u64; N * 2] }\nstatic_assert(sizeof(T<3>) == 48, \"no\");\nfn main() i32 { return 0; }\n",
        "static assertion failed",
    );
}

fn const_generic_array_layout_cases(b: &mut h::ExitBatch) {
    b.add(
        "true sizeof asserts over Array instances pass",
        "struct H { pub a: Array<u64, 4>, pub b: u8 }\nstruct W<const N: usize> { pub d: [u32; N] }\nstatic_assert(sizeof(Array<u64, 4>) == 32);\nstatic_assert(sizeof(H) == 40);\nstatic_assert(sizeof(W<3>) == 12);\nfn main() i32 { return (sizeof(H) + sizeof(W<3>)) as i32 - 52; }\n",
        0,
    );
    // An arithmetic length (`N * 2`) folds through the instance's arguments, at every nesting level.
    b.add(
        "sizeof folds arithmetic and nested symbolic lengths",
        "struct T<const N: usize> { pub x: u8, pub d: [u64; N * 2], pub g: [[u8; N]; 2] }\nstatic_assert(sizeof(T<3>) == 56);\nfn main() i32 { return 0; }\n",
        0,
    );
}

// `tc_type_is_free` peels to the referent, so the split-init rule has to gate on the type kind first:
// a `&String` binding BORROWS an owner, it does not become one.
fn split_init_reference_to_free_cases(b: &mut h::ExitBatch) {
    b.add(
        "a reference to a Free type may be declared then assigned",
        "fn main() i32 {\n    let s = String::from_str(\"hi\");\n    let r: &String;\n    r = &s;\n    return (r.len() - 2) as i32;\n}\n",
        0,
    );
}

// A closure that captures a REFERENCE to an owning value borrows through it: the capture owns
// nothing, so the closure satisfies a plain `fn(..)` bound. A closure that captures the owning value
// itself borrows it too when it meets a plain `fn(..)` bound (it would move it into the env only for
// a `fn move` bound).
fn closure_reference_capture_is_not_owning(b: &mut h::ExitBatch) {
    b.add(
        "a closure over a reference to a Vector sorts through a plain fn bound",
        "fn main() i32 {\n    let mut keys = Vector::<u32>::new();\n    keys.push(3);\n    keys.push(1);\n    keys.push(2);\n    let mut idx = Vector::<u32>::new();\n    idx.push(0);\n    idx.push(1);\n    idx.push(2);\n    let kp = &keys;\n    idx.sort_by(|a: &u32, b: &u32| *kp.at(*a as usize) as i32 - *kp.at(*b as usize) as i32);\n    return idx[0] as i32 - 1 + keys.len() as i32 - 3;\n}\n",
        0,
    );
    b.add(
        "a closure over an owning Vector borrows it through a plain fn bound",
        "fn main() i32 {\n    let mut keys = Vector::<u32>::new();\n    keys.push(3);\n    keys.push(1);\n    let mut idx = Vector::<u32>::new();\n    idx.push(0);\n    idx.push(1);\n    idx.sort_by(|a: &u32, b: &u32| *keys.at(*a as usize) as i32 - *keys.at(*b as usize) as i32);\n    return idx[0] as i32 - 1;\n}\n",
        0,
    );
}

// A constant of an OWNING type is materialized into the binary: its heap blocks become static data
// with relocations, and is then read or borrowed only. Nothing can obtain a copy to free, because
// moving out of a constant is rejected, and nothing can mutate it in place.
@test
fn owning_constants() {
    let c = h::compile_c(
        "const V: Vector<i32> = [1, 2, 3].into();\nconst S: String = String::from_str(\"hi\");\nfn main() i32 { return (V.len() as i32) - 3 + (S.len() as i32) - 2; }\n",
    );
    assert(c.ok(), "owning Vector and String constants emit C");
    assert(c.code_has(".ptr = (void *)"), "the buffer itself is static data the constant points at");
    assert(c.code_has(".small = { .data = {"), "its bytes live in the constant itself");
    h::expect_err_msg(
        "a stateful allocator is rejected",
        "pub struct Tag {}\nextend Tag as Allocator {\n    spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }\n    pub unsafe const fn alloc(self: &mut Tag, size: usize, align: usize) *mut void { return unsafe Global {}.alloc(size, align); }\n    pub unsafe const fn realloc(self: &mut Tag, p: *mut void, o: usize, n: usize, a: usize) *mut void { return unsafe Global {}.realloc(p, o, n, a); }\n    pub unsafe const fn dealloc(self: &mut Tag, p: *mut void, s: usize, a: usize) void { unsafe Global {}.dealloc(p, s, a); }\n}\nextend Tag as Default { pub const fn default() Tag { return Tag {}; } }\npub struct Pool { pub used: i64 }\nextend Pool as Allocator {\n    spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }\n    pub unsafe const fn alloc(self: &mut Pool, size: usize, align: usize) *mut void { return unsafe Global {}.alloc(size, align); }\n    pub unsafe const fn realloc(self: &mut Pool, p: *mut void, o: usize, n: usize, a: usize) *mut void { return unsafe Global {}.realloc(p, o, n, a); }\n    pub unsafe const fn dealloc(self: &mut Pool, p: *mut void, s: usize, a: usize) void { unsafe Global {}.dealloc(p, s, a); }\n}\nextend Pool as Default { pub const fn default() Pool { return Pool { used: 0 }; } }\nfn mk() Vector<i32, Pool> {\n    let mut v = Vector::<i32, Pool>::new();\n    v.push(7);\n    return v;\n}\nconst V: Vector<i32, Pool> = mk();\nfn main() i32 { return 0; }\n",
        "cannot use the stateful allocator",
    );
    // A constant in a block gets the same checks as one at item level.
    h::expect_err_msg(
        "a local constant with a stateful allocator is rejected",
        "pub struct Pool { pub used: i64 }\nextend Pool as Allocator {\n    spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }\n    pub unsafe const fn alloc(self: &mut Pool, size: usize, align: usize) *mut void { return unsafe Global {}.alloc(size, align); }\n    pub unsafe const fn realloc(self: &mut Pool, p: *mut void, o: usize, n: usize, a: usize) *mut void { return unsafe Global {}.realloc(p, o, n, a); }\n    pub unsafe const fn dealloc(self: &mut Pool, p: *mut void, s: usize, a: usize) void { unsafe Global {}.dealloc(p, s, a); }\n}\nextend Pool as Default { pub const fn default() Pool { return Pool { used: 0 }; } }\nfn mk() Vector<i32, Pool> {\n    let mut v = Vector::<i32, Pool>::new();\n    v.push(7);\n    return v;\n}\nfn main() i32 {\n    const V: Vector<i32, Pool> = mk();\n    return 0;\n}\n",
        "cannot use the stateful allocator",
    );
    h::expect_err_msg(
        "a copy that could free it is rejected",
        "const V: Vector<i32> = [1, 2].into();\nfn main() i32 {\n    let c = V;\n    return c.len() as i32;\n}\n",
        "cannot move a value out of a 'const' binding",
    );
    h::expect_err_msg(
        "passing it by value is the same move",
        "fn eat(v: Vector<i32>) i32 { return v.len() as i32; }\nconst V: Vector<i32> = [1, 2].into();\nfn main() i32 { return eat(V); }\n",
        "cannot move a value out of a 'const' binding",
    );
    h::expect_err_msg(
        "mutating it in place is rejected",
        "const V: Vector<i32> = [1, 2].into();\nfn main() i32 {\n    V.push(3);\n    return 0;\n}\n",
        "cannot call a '&mut self' method on an immutable binding",
    );
    h::expect_err_msg(
        "and it cannot be freed",
        "const V: Vector<i32> = [1, 2].into();\nfn main() i32 {\n    V.free();\n    return 0;\n}\n",
        "cannot move a value out of a 'const' binding",
    );
}

fn owning_constants_cases(b: &mut h::ExitBatch) {
    b.add(
        "a Vector constant is built at compile time and read at run time",
        "const V: Vector<i32> = [1, 2, 3, 4, 5].into();\nfn main() i32 {\n    let mut t = 0;\n    for i in 0..V.len() { t = t + *V.at(i); }\n    return t - 15;\n}\n",
        0,
    );
    b.add(
        "an explicit 'from' and a builder function reach the same place",
        "fn mk() Vector<i32> {\n    let mut v = Vector::<i32>::new();\n    v.push(4);\n    return v;\n}\nconst A: Vector<i32> = Vector::<i32>::from([1, 2]);\nconst B: Vector<i32> = mk();\nfn main() i32 { return (A.len() as i32) - 2 + (B.len() as i32) - 1; }\n",
        0,
    );
    // A String is an untagged union (the small-string optimization) built through memcpy: both are
    // modeled now, so a short one materializes with its bytes inline.
    b.add(
        "a String constant is built at compile time",
        "const S: String = String::from_str(\"hi\");\nfn main() i32 { return (S.len() as i32) - 2; }\n",
        0,
    );
    b.add(
        "a union constant keeps the member it was written through",
        "union U { pub i: i32, pub f: f32 }\nstruct W { pub u: U, pub n: i32 }\nfn mk() W { return W { u: U { i: 5 }, n: 1 }; }\nconst X: W = mk();\nfn main() i32 { return unsafe X.u.i - 5 + X.n - 1; }\n",
        0,
    );
    // A constant's storage is static data no allocator provided, so it cannot embed allocator STATE.
    // A zero-sized allocator carries none and is fine; a stateful one would freeze bookkeeping that
    // describes memory that does not exist, and a pointer field would bake its block into the binary.
    b.add(
        "a zero-sized allocator is fine in a constant",
        "pub struct Tag {}\nextend Tag as Allocator {\n    spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }\n    pub unsafe const fn alloc(self: &mut Tag, size: usize, align: usize) *mut void { return unsafe Global {}.alloc(size, align); }\n    pub unsafe const fn realloc(self: &mut Tag, p: *mut void, o: usize, n: usize, a: usize) *mut void { return unsafe Global {}.realloc(p, o, n, a); }\n    pub unsafe const fn dealloc(self: &mut Tag, p: *mut void, s: usize, a: usize) void { unsafe Global {}.dealloc(p, s, a); }\n}\nextend Tag as Default { pub const fn default() Tag { return Tag {}; } }\npub struct Pool { pub used: i64 }\nextend Pool as Allocator {\n    spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }\n    pub unsafe const fn alloc(self: &mut Pool, size: usize, align: usize) *mut void { return unsafe Global {}.alloc(size, align); }\n    pub unsafe const fn realloc(self: &mut Pool, p: *mut void, o: usize, n: usize, a: usize) *mut void { return unsafe Global {}.realloc(p, o, n, a); }\n    pub unsafe const fn dealloc(self: &mut Pool, p: *mut void, s: usize, a: usize) void { unsafe Global {}.dealloc(p, s, a); }\n}\nextend Pool as Default { pub const fn default() Pool { return Pool { used: 0 }; } }\nfn mk() Vector<i32, Tag> {\n    let mut v = Vector::<i32, Tag>::new();\n    v.push(7);\n    return v;\n}\nconst V: Vector<i32, Tag> = mk();\nfn main() i32 { return (V.len() as i32) - 1; }\n",
        0,
    );
    b.add(
        "a local constant's value takes the declared type",
        "fn main() i32 {\n    const V: Vector<i32> = [1, 2].into();\n    return V.len() as i32 - 2;\n}\n",
        0,
    );
    b.add(
        "allocators stored as DATA are not the container's allocator",
        "pub struct Tag {}\nextend Tag as Allocator {\n    spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }\n    pub unsafe const fn alloc(self: &mut Tag, size: usize, align: usize) *mut void { return unsafe Global {}.alloc(size, align); }\n    pub unsafe const fn realloc(self: &mut Tag, p: *mut void, o: usize, n: usize, a: usize) *mut void { return unsafe Global {}.realloc(p, o, n, a); }\n    pub unsafe const fn dealloc(self: &mut Tag, p: *mut void, s: usize, a: usize) void { unsafe Global {}.dealloc(p, s, a); }\n}\nextend Tag as Default { pub const fn default() Tag { return Tag {}; } }\npub struct Pool { pub used: i64 }\nextend Pool as Allocator {\n    spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }\n    pub unsafe const fn alloc(self: &mut Pool, size: usize, align: usize) *mut void { return unsafe Global {}.alloc(size, align); }\n    pub unsafe const fn realloc(self: &mut Pool, p: *mut void, o: usize, n: usize, a: usize) *mut void { return unsafe Global {}.realloc(p, o, n, a); }\n    pub unsafe const fn dealloc(self: &mut Pool, p: *mut void, s: usize, a: usize) void { unsafe Global {}.dealloc(p, s, a); }\n}\nextend Pool as Default { pub const fn default() Pool { return Pool { used: 0 }; } }\nfn mk() Vector<Pool> {\n    let mut v = Vector::<Pool>::new();\n    v.push(Pool { used: 3 });\n    return v;\n}\nconst V: Vector<Pool> = mk();\nfn main() i32 { return (V.len() as i32) - 1; }\n",
        0,
    );
}

// `@arch` is `@platform`'s sibling on the instruction-set axis: it gates items on the ISA being built
// for, defaulting to the host and overridable with `--arch=`.
fn arch_gate(b: &mut h::ExitBatch) {
    // The programs' instruction set (loader codes: 0 x86_64, 1 aarch64, 2 wasm32): wasm32 on the target lane.
    let host = if h::target_lane() {
        2
    } else {
        unsafe shim::sc_host_arch()
    };
    let names: []str = ["x86_64", "aarch64", "wasm32"];
    b.add(
        "only the matching architecture's item survives",
        "@arch(x86_64)\nfn which() i32 { return 1; }\n@arch(aarch64)\nfn which() i32 { return 2; }\n@arch(wasm32)\nfn which() i32 { return 3; }\nfn main() i32 { return which(); }\n",
        host + 1,
    );
    // The list of the two other architectures gates its item away: both items left would be a duplicate.
    let src = format(
        "@arch({} | {})\nfn here() i32 {{ return 1; }}\n@arch({})\nfn here() i32 {{ return 0; }}\nfn main() i32 {{ return here(); }}\n",
        names[((host + 1) % 3) as usize],
        names[((host + 2) % 3) as usize],
        names[host as usize],
    );
    b.add("a list gates on any of its architectures", &src, 0);
}

// An unknown architecture names no target of the compiler: its item is never compiled, so a new target's
// name needs no release first.
@test
fn arch_gate_rejects() {
    h::expect_err_msg(
        "the list is required",
        "@arch\nfn f() i32 { return 0; }\nfn main() i32 { return 0; }\n",
        "requires an architecture list",
    );
}

fn arch_gate_rejects_cases(b: &mut h::ExitBatch) {
    b.add(
        "an unknown architecture gates its item away",
        "@arch(sparc)\nfn f() i32 { return no_such_name; }\nfn main() i32 { return 0; }\n",
        0,
    );
}

// Six platforms on the gate axis. iOS and Android are their OWN values, not aliases of Darwin and
// Linux: their libc surface genuinely differs (bionic version-gates declarations glibc has always had,
// iOS forbids fork/exec), so code must be able to say which one it means. Negation covers the whole set.
fn platform_gate_values(b: &mut h::ExitBatch) {
    b.add(
        "every platform is nameable",
        "@platform(windows | macos | linux | wasm | ios | android)\nfn here() i32 { return 0; }\nfn main() i32 { return here(); }\n",
        0,
    );
    b.add(
        "negation covers the platforms it does not name",
        "@platform(!windows)\nfn which() i32 { return 1; }\n@platform(windows)\nfn which() i32 { return 2; }\nfn main() i32 { return which(); }\n",
        if unsafe shim::sc_host_platform() == 0 {
            2
        } else {
            1
        },
    );
}

// An unknown platform names no target of the compiler: its item is never compiled, and its negation
// admits every platform.
@test
fn platform_gate_rejects() {
    h::expect_err_msg(
        "a malformed list names the whole set",
        "@platform(5)\nfn f() i32 { return 0; }\nfn main() i32 { return 0; }\n",
        "expected a platform name: windows, macos, linux, wasm, ios, or android",
    );
}

fn platform_gate_rejects_cases(b: &mut h::ExitBatch) {
    b.add(
        "an unknown platform gates its item away",
        "@platform(solaris)\nfn f() i32 { return no_such_name; }\n@platform(!solaris)\nfn g() i32 { return 0; }\nfn main() i32 { return g(); }\n",
        0,
    );
}

// A `static_assert` about a layout is precisely what a cross target has to be able to exclude: a size
// written for 8-byte pointers is false on wasm32 and says nothing about a bug. The parser must keep the
// attribute list before one; throwing it away fires the assert on every target regardless.
@test
fn gated_static_assert() {
    h::expect_err_msg(
        "an assert the gate keeps still fires",
        "@platform(!wasm)\nstatic_assert(sizeof(usize) == 2, \"kept and false\");\nfn main() i32 { return 0; }\n",
        "static assertion failed: kept and false",
    );
}

fn gated_static_assert_cases(b: &mut h::ExitBatch) {
    // `wasm` on both axes: no host the suite runs on is ever wasm, so these two stay gated away wherever
    // the test itself is built; the target lane's programs are wasm32, where Windows and x86_64 do.
    let (os, isa) = if h::target_lane() {
        ("windows", "x86_64")
    } else {
        ("wasm", "wasm32")
    };
    b.add(
        "an assert for another platform does not fire here",
        format("@platform({})\nstatic_assert(sizeof(usize) == 2, \"gated away\");\nfn main() i32 {{ return 0; }}\n", os).as_str(),
        0,
    );
    b.add(
        "an assert for another architecture does not fire here",
        format("@arch({})\nstatic_assert(sizeof(usize) == 2, \"gated away\");\nfn main() i32 {{ return 0; }}\n", isa).as_str(),
        0,
    );
}

// A struct/union/enum declared inside an `extern "C" "hdr.h"` block is the HEADER's type: the members
// name some of its fields, and the emitted C keeps using the header's own definition and checks each
// field against it (tests/codegen/header_type_test.spc).
@test
fn extern_aggregates() {
    h::expect_err_msg(
        "an extern type cannot be generic",
        "extern \"C\" \"x.h\" {\n    pub struct S<T> { pub v: T }\n}\nfn main() i32 { return 0; }\n",
        "an extern type cannot be generic",
    );
    h::expect_err_msg(
        "the block still rejects what it never accepted",
        "extern \"C\" \"x.h\" {\n    pub let x: i32;\n}\nfn main() i32 { return 0; }\n",
        "may only be applied to an extern function, type, struct, union, enum, const, or static",
    );
}

// A const-generic argument written as an EXPRESSION over the enclosing generic's own parameters. Braced
// so the grammar stays LL(1): `A<B * 2>` cannot be told from a type until well past the `<`. The
// expression is carried unfolded until a substitution binds the parameters, then folded to a width.
@test
fn const_generic_expressions() {
    // A width that genuinely differs is still rejected, and the report names both forms.
    h::expect_err_msg(
        "a different width does not unify",
        "struct A<const N: usize> { pub v: [u64; N] }\nfn dbl<const W: usize>(a: &A<W>) A<{W * 2}> { return A::<{W * 2}> {}; }\nfn wrong<const Q: usize>(a: &A<Q>) A<{Q * 3}> { return dbl(a); }\nfn main() i32 { let a = A::<2> {}; let q = wrong(&a); return (unsafe q.v[0]) as i32; }\n",
        "expected 'A<{3 * Q}>', found 'A<{2 * Q}>'",
    );
    // Wide literals are validated against the expected width at compile time; without a wide
    // expectation the 64-bit diagnostic stands.
    h::expect_err_msg(
        "one past the unsigned top does not fit",
        "fn main() i32 {\n    let x: u128 = 340282366920938463463374607431768211456;\n    return 0;\n}\n",
        "does not fit the expected type's 128 bits",
    );
    h::expect_err_msg(
        "one past the signed top does not fit",
        "fn main() i32 {\n    let x: i128 = 170141183460469231731687303715884105728;\n    return 0;\n}\n",
        "does not fit the expected type's 128 bits",
    );
    h::expect_err_msg(
        "one below the signed bottom does not fit",
        "fn main() i32 {\n    let x: i128 = -170141183460469231731687303715884105729;\n    return 0;\n}\n",
        "does not fit the expected type's 128 bits",
    );
    h::expect_err_msg(
        "no wide expectation: the 64-bit diagnostic stands",
        "fn main() i32 {\n    let x = 340282366920938463463374607431768211455;\n    return 0;\n}\n",
        "too large to fit in a 64-bit integer",
    );
    h::expect_err_msg(
        "a suffix width past 1024 names no type",
        "fn main() i32 {\n    let x = 5u2000;\n    return 0;\n}\n",
        "widths run from 1 to 1024",
    );
    h::expect_err_msg(
        "a suffixed value is range-checked against ITS width",
        "fn main() i32 {\n    let x = 340282366920938463463374607431768211456u128;\n    return 0;\n}\n",
        "does not fit the expected type's 128 bits",
    );
    h::expect_err_msg(
        "a divided width that differs is rejected, divisor named",
        "struct A<const N: usize> { pub v: [u64; N] }\nfn bytes<const W: usize>(a: &A<W>) A<{(W + 7) / 8}> { return A::<{W / 8}> {}; }\nfn main() i32 { let a = A::<20> {}; let b = bytes(&a); return (unsafe b.v[0]) as i32; }\n",
        "mismatched types: expected 'A<{(W + 7) / 8}>', found 'A<{W / 8}>'",
    );
}

fn const_generic_expressions_cases(b: &mut h::ExitBatch) {
    b.add(
        "an expression of literals folds where it is written",
        "struct A<const N: usize> { pub v: [u64; N] }\nfn main() i32 {\n    let a = A::<{2 * 2}> {};\n    return (sizeof(A<4>) as i32) - 32 + (unsafe a.v[0]) as i32;\n}\n",
        0,
    );
    b.add(
        "a return type computed from the argument",
        "struct A<const N: usize> { pub v: [u64; N] }\nfn dbl<const N: usize>(a: &A<N>) A<{N * 2}> {\n    let mut r = A::<{N * 2}> {};\n    unsafe { r.v[N * 2 - 1] = 7; }\n    return r;\n}\nfn main() i32 {\n    let a = A::<2> {};\n    let b = dbl(&a);\n    return (sizeof(A<4>) as i32) - 32 + (unsafe b.v[3]) as i32 - 7;\n}\n",
        0,
    );
    // Expressions are compared in CANONICAL form, not as written, so composing two widenings arrives at
    // the width the signature promises: `{(W * 2) * 2}` IS `{W * 4}`.
    b.add(
        "composed widths are the same width",
        "struct A<const N: usize> { pub v: [u64; N] }\nfn dbl<const W: usize>(a: &A<W>) A<{W * 2}> { return A::<{W * 2}> {}; }\nfn quad<const Q: usize>(a: &A<Q>) A<{Q * 4}> {\n    let d = dbl(a);\n    return dbl(&d);\n}\nfn main() i32 {\n    let a = A::<2> {};\n    let q = quad(&a);\n    return (sizeof(A<8>) as i32) - 64 + (unsafe q.v[7]) as i32;\n}\n",
        0,
    );
    // The same canonical form settles the arithmetic identities too.
    b.add(
        "addition, division and shifts reduce to one form",
        "struct A<const N: usize> { pub v: [u64; N] }\nfn a1<const W: usize>(a: &A<W>) A<{W + W}> { return A::<{W * 2}> {}; }\nfn a2<const W: usize>(a: &A<W>) A<{W * 4 / 2}> { return A::<{W * 2}> {}; }\nfn a3<const W: usize>(a: &A<W>) A<{W << 1}> { return A::<{W * 2}> {}; }\nfn main() i32 {\n    let a = A::<2> {};\n    let x = a1(&a);\n    let y = a2(&a);\n    let z = a3(&a);\n    return ((unsafe x.v[0]) + (unsafe y.v[0]) + (unsafe z.v[0])) as i32;\n}\n",
        0,
    );
    // A METHOD may widen its own receiver. Instantiating one width must not demand the next: the pair
    // (instance, method) is what gets emitted, so `A<2>::dbl` exists and `A<4>::dbl`, which nothing
    // calls: does not. Without that this program never finishes compiling.
    b.add(
        "a widening method does not demand the next width",
        "struct A<const N: usize> { pub v: [u64; N] }\nextend<const N: usize> A<N> {\n    fn dbl(self: &Self) A<{N * 2}> { return A::<{N * 2}> {}; }\n    fn width(self: &Self) usize { return N; }\n}\nfn main() i32 {\n    let a = A::<2> {};\n    let b = a.dbl();\n    return (b.width() as i32) - 4 + (unsafe b.v[3]) as i32;\n}\n",
        0,
    );
    // Floor division rides the canonical form as a trailing divisor: `{(W + 7) / 8}` is the byte
    // count every serialization API is generic over. It does not distribute: only an exact
    // division simplifies, so the form carries the divisor whole and folds at instantiation.
    b.add(
        "a floor-divided width folds at instantiation",
        "struct A<const N: usize> { pub v: [u64; N] }\nfn bytes<const W: usize>(a: &A<W>) A<{(W + 7) / 8}> {\n    return A::<{(W + 7) / 8}> {};\n}\nfn main() i32 {\n    let a = A::<20> {};\n    let b = bytes(&a);\n    return (sizeof(A<3>) as i32) - 24 + (unsafe b.v[2]) as i32;\n}\n",
        0,
    );
}

// An array literal's elements need not all name the same type themselves: the context's element type
// (or, absent one, the first element's) settles what each literal means, exactly as `let x: u64 = 1`
// does for a scalar. A value that genuinely does not convert is still a mismatch.
@test
fn array_literals_adopt_the_element_type() {
    h::expect_err_msg(
        "narrowing between suffixed elements is still a mismatch",
        "fn main() i32 {\n    let vs = [1i32, 0u64];\n    return (unsafe vs[1]) as i32;\n}\n",
        "mismatched types: expected 'i32', found 'u64'",
    );
}

// Full-build typechecker errors that need the driver or another module's declaration.
@test
fn typecheck_build_errors() {
    let mut b = cli::Batch::new("", "");
    // An element is computed in the element type, as a scalar initializer is: no wider sum truncated.
    b.add(
        "an element's arithmetic overflows in the element type",
        "fn main() i32 {\n    let vs: [u8; 2] = [200 + 100, 0];\n    return vs[0] as i32;\n}\n",
        "arithmetic overflow",
    );
    b.add(
        "an element's shift is checked against the element type",
        "fn main() i32 {\n    let vs: [u32; 1] = [1 << 32];\n    return vs[0] as i32;\n}\n",
        "shift out of range",
    );
    // A tuple binding of another module's call reads the callee's result slots in the callee's module:
    // past the count mismatch, the binding has the callee's result type.
    b.add(
        "a tuple binding of another module's single result",
        "fn f() str {\n    let (a, b) = f64_bits(1.0);\n    return a;\n}\n\nfn main() i32 {\n    return 0;\n}\n",
        "expected 'str', found 'u64'",
    );
    h::expect_build_errs(b);
}

fn array_literals_adopt_the_element_type_cases(b: &mut h::ExitBatch) {
    b.add(
        "mixed suffixed and bare literals adopt the annotated element",
        "fn main() i32 {\n    let vs: [u64; 4] = [0u64, 1, 2, 0x8000000000000000];\n    return ((unsafe vs[3]) >> 63) as i32 + (unsafe vs[1]) as i32 - 2;\n}\n",
        0,
    );
    b.add(
        "without a context the first element's type leads",
        "fn main() i32 {\n    let vs = [0u64, 1, 2];\n    return (unsafe vs[2]) as i32 - 2;\n}\n",
        0,
    );
}

// Typechecker rejection diagnostics by message: self-contained snippets that reach a specific
// type error. Complements the accept-vs-reject oracles above with exact wording.
@test
fn rejection_messages() {
    h::expect_err_msg(
        "deref of a non-pointer",
        "fn main() i32 { let x = 1; let y = *x; return 0; }\n",
        "cannot dereference a non-pointer",
    );
    h::expect_err_msg(
        "unary minus on non-numeric",
        "fn main() i32 { let b = true; let n = -b; return 0; }\n",
        "unary '-' requires a numeric operand",
    );
    h::expect_err_msg(
        "array repeat count",
        "fn main() i32 { let a = [0; true]; return 0; }\n",
        "an array repeat count must be an integer",
    );
    h::expect_err_msg(
        "cyclic type alias",
        "type A = B;\ntype B = A;\nfn f(x: A) {}\nfn main() i32 { return 0; }\n",
        "type alias is cyclic",
    );
    h::expect_err_msg(
        "cyclic generic type alias",
        "struct Pair<A, B> { pub a: A, pub b: B }\ntype C<T> = Pair<T, C<T>>;\nfn f(x: C<i32>) {}\nfn main() i32 { return 0; }\n",
        "type alias is cyclic",
    );
    h::expect_err_msg(
        "mutually cyclic generic type aliases",
        "struct Pair<A, B> { pub a: A, pub b: B }\ntype D1<T> = D2<T>;\ntype D2<T> = D1<Pair<T, T>>;\nfn f(x: D1<i32>) {}\nfn main() i32 { return 0; }\n",
        "type alias is cyclic",
    );
    h::expect_err_msg(
        "generic alias argument count",
        "struct Pair<A, B> { pub a: A, pub b: B }\ntype Q<T> = Pair<T, T>;\nfn f(x: Q<i32, i32>) {}\nfn main() i32 { return 0; }\n",
        "error: 'Q' takes 1 generic argument but 2 were supplied\n--> <harness>:3:16",
    );
    h::expect_err_msg(
        "generic alias path base without arguments",
        "struct Pair<A, B> { pub a: A, pub b: B }\nextend<A, B> Pair<A, B> { pub fn mk(a: A, b: B) Pair<A, B> { return Pair::<A, B> { a: a, b: b }; } }\ntype Q<T> = Pair<T, T>;\nfn main() i32 { let q = Q::mk(1, 2); return q.a - 1; }\n",
        "error: 'Q' takes 1 generic argument but 0 were supplied\n--> <harness>:4:25",
    );
    h::expect_err_msg(
        "extend of a generic alias",
        "struct Pair<A, B> { pub a: A, pub b: B }\ntype Q<T> = Pair<T, T>;\nextend Q<i32> { pub fn sum(self: &Self) i32 { return self.a + self.b; } }\nfn main() i32 { return 0; }\n",
        "a generic type alias cannot be extended; extend the aliased type",
    );
    h::expect_err_msg(
        "dyn needs an interface",
        "fn f(x: &dyn i32) {}\nfn main() i32 { return 0; }\n",
        "'dyn' requires an interface",
    );
    h::expect_err_msg(
        "assert arity",
        "fn main() i32 { assert(true, \"a\", \"b\"); return 0; }\n",
        "'assert' takes a condition and an optional str message",
    );
    h::expect_err_msg(
        "iterate a scalar",
        "fn main() i32 { for x in 5 {} return 0; }\n",
        "cannot iterate over this value (need an array, slice, range, or an Iterator)",
    );
    h::expect_err_msg(
        "bare dyn type",
        "fn f(x: dyn i32) {}\nfn main() i32 { return 0; }\n",
        "a 'dyn' type must be '&dyn I', '&mut dyn I', or 'Box<dyn I>'",
    );
    h::expect_err_msg(
        "range bounds not integers",
        "fn main() i32 { for i in true..false {} return 0; }\n",
        "range bounds must be integers",
    );
    h::expect_err_msg(
        "slice a scalar",
        "fn main() i32 { let x = 5; let s = x[0..1]; return 0; }\n",
        "cannot slice this expression",
    );
    h::expect_err_msg("non-bool if condition", "fn main() i32 { if 5 {} return 0; }\n", "if condition must be 'bool'");
    h::expect_err_msg(
        "struct embeds itself",
        "struct A { pub b: B }\nstruct B { pub a: A }\nfn main() i32 { return 0; }\n",
        "this type embeds itself by value, so it would have infinite size",
    );
    // A generic holding itself by value with a growing argument is infinite too.
    h::expect_err_msg(
        "generic embeds a growing instance of itself",
        "struct W<T> { pub x: T, pub n: Option<W<W<T>>> }\nfn main() i32 { return 0; }\n",
        "this type embeds itself by value, so it would have infinite size",
    );
    h::expect_err_msg(
        "a type holding an infinite generic",
        "struct D { pub e: E<i32> }\nstruct E<T> { pub y: Option<E<E<T>>> }\nfn main() i32 { return 0; }\n",
        "nested aggregates by value",
    );
    // Instances of one generic nested inside each other are finite.
    h::expect_ok(
        "nested instances of one generic",
        "struct Q<T> { pub p: T, pub b: [i32; 2] }\nstruct S { pub q: Q<Q<Q<i32>>> }\nfn main() i32 { return 0; }\n",
    );
    h::expect_err_msg(
        "no such variant",
        "enum E { A, B }\nfn main() i32 { let e = E::C; return 0; }\n",
        "no variant, method, or constant 'C' on this type",
    );
}

// Format-string, indexing, reflection, conformance, and operator sad paths, by message. These run
// in-process through the harness (no subprocess), so they are portable to every target.
@test
fn more_rejection_messages() {
    h::expect_err_msg(
        "float precision on an int",
        "fn main() i32 { print(\"{:.2}\", 5); return 0; }\n",
        "`{:.N}` precision requires a float argument",
    );
    h::expect_err_msg(
        "hex format on a float",
        "fn main() i32 { print(\"{:x}\", 1.5); return 0; }\n",
        "`{:x}`/`{:X}`/`{:b}` formats require an integer argument",
    );
    h::expect_err_msg(
        "too few arguments",
        "fn main() i32 { print(\"{}\"); return 0; }\n",
        "more `{}` placeholders than arguments",
    );
    h::expect_err_msg(
        "too many arguments",
        "fn main() i32 { print(\"x\", 1); return 0; }\n",
        "more arguments than `{}` placeholders",
    );
    h::expect_err_msg(
        "designator index not integer",
        "fn main() i32 { let a: [i32; 3] = [[true] = 1]; return 0; }\n",
        "array designator index must be an integer",
    );
    h::expect_err_msg(
        "enum discriminant not integer",
        "enum E { A = true }\nfn main() i32 { return 0; }\n",
        "enum discriminant must be an integer",
    );
    h::expect_err_msg(
        "enum discriminant cycle",
        "enum E { A = E::B as i32, B }\nfn main() i32 { return 0; }\n",
        "error: enum discriminant cannot be evaluated at compile time: cyclic constant dependency",
    );
    h::expect_err_msg(
        "enum discriminant trap",
        "enum E { A = 1 / 0 }\nfn main() i32 { return 0; }\n",
        "error: enum discriminant cannot be evaluated at compile time: division by zero",
    );
    h::expect_err_msg(
        "enum discriminant not constant",
        "static mut S: i32 = 1;\nenum E { A = unsafe S, B }\nfn main() i32 { return E::B as i32; }\n",
        "error: enum discriminant cannot be evaluated at compile time: it does not fold to a constant",
    );
    h::expect_err_msg(
        "duplicate enum discriminant",
        "enum E { A = 1, B, C = 2 }\nfn main() i32 { return 0; }\n",
        "error: duplicate enum discriminant 2: variant 'B' already has it",
    );
    h::expect_err_msg(
        "duplicate payload enum discriminant",
        "enum E { A(i32), B = 0 }\nfn main() i32 { return 0; }\n",
        "error: duplicate enum discriminant 0: variant 'A' already has it",
    );
    h::expect_err_msg(
        "enum discriminant past i32",
        "enum E { A = 2147483647, B }\nfn main() i32 { return 0; }\n",
        "error: enum discriminant 2147483648 is outside the i32 range of a C enum constant",
    );
    h::expect_ok(
        "enum discriminants at the i32 bounds",
        "enum E { A = -2147483648, B = 2147483647 }\nenum P { X(i32), Y = -1 }\nfn main() i32 { return 0; }\n",
    );
    h::expect_err_msg(
        "constant self cycle",
        "const A: i32 = A;\nfn main() i32 { return 0; }\n",
        "error: constant 'A' cannot be evaluated at compile time: cyclic constant dependency",
    );
    h::expect_err_msg(
        "a bool literal is no range bound",
        "fn main() i32 { let a: [i32; 3] = [1, 2, 3]; let s: []i32 = a[true..2]; return 0; }\n",
        "range bound must be an integer",
    );
    h::expect_err_msg(
        "slicing a raw pointer needs unsafe",
        "fn f(p: *const i32) i32 { let s = p[0..2]; return 0; }\nfn main() i32 { return 0; }\n",
        "slicing a raw pointer requires an 'unsafe' block",
    );
    h::expect_err_msg(
        "question on a non-carrier",
        "fn f() i32 { let x = 5?; return x; }\nfn main() i32 { return 0; }\n",
        "'?' requires an Option or Result operand",
    );
    h::expect_err_msg(
        "fields needs a reference",
        "fn main() i32 { inline for f in Reflect::fields(5) {} return 0; }\n",
        "fields borrows its subject: write fields(&v)",
    );
    h::expect_err_msg(
        "variants needs an enum",
        "struct S { pub x: i32 }\nfn main() i32 { let s = S { x: 1 }; inline for v in Reflect::variants(&s) {} return 0; }\n",
        "variants iterates an enum with payload variants",
    );
    h::expect_err_msg(
        "no operator method",
        "struct P { pub x: i32 }\nfn main() i32 { let a = P { x: 1 }; let b = P { x: 2 }; let c = a + b; return 0; }\n",
        "has no 'add' method for this operator",
    );
    h::expect_err_msg(
        "duplicate conformance",
        "struct P { pub x: i32 }\ninterface I { fn m(self: &Self) i32; }\nextend P as I { fn m(self: &P) i32 { return 1; } }\nextend P as I { fn m(self: &P) i32 { return 2; } }\nfn main() i32 { return 0; }\n",
        "duplicate conformance",
    );
    h::expect_err_msg(
        "owning static mut",
        "static mut G: Vector<i32> = Vector::<i32>::new();\nfn main() i32 { return 0; }\n",
        "a 'static mut' cannot hold an owning (Free) type",
    );
    // A reference never owns its referent, also as a `Free`-bounded type argument.
    h::expect_ok(
        "static mut of an Option of a reference to an owning type",
        "static mut G: Option<&'static String> = Option::<&'static String>::None;\nfn main() i32 { return 0; }\n",
    );
    // A raw pointer never owns its pointee, also as an array element.
    h::expect_ok(
        "static mut array of raw pointers to an owning type",
        "static mut G: [*mut String; 2] = [null, null];\nfn main() i32 { return 0; }\n",
    );
    h::expect_err_msg(
        "owning static mut array",
        "static mut G: [Vector<i32>; 1] = [Vector::<i32>::new()];\nfn main() i32 { return 0; }\n",
        "a 'static mut' cannot hold an owning (Free) type",
    );
    h::expect_err_msg(
        "non-formattable argument",
        "struct P { pub x: i32 }\nfn main() i32 { let p = P { x: 1 }; print(\"{}\", p); return 0; }\n",
        "does not satisfy bound 'Format'",
    );
    h::expect_err_msg(
        "integer literal over 64 bits",
        "fn main() i32 { let x = 100000000000000000000000000000000000000000000000000000000000000000000000000000; return 0; }\n",
        "integer literal is too large to fit in a 64-bit integer",
    );
}

// A few more reachable type errors: a const-fn signature naming a @no_const type, misuse of the
// payloads binder, and type_info of an opaque extern type. In-process, portable to every target.
@test
fn const_fn_and_reflection_rejections() {
    h::expect_err_msg(
        "const fn cannot take a @no_const type",
        "@no_const\nstruct R { pub p: *mut i32 }\nconst fn f(r: R) i32 { return 0; }\nfn main() i32 { return 0; }\n",
        "a 'const fn' signature cannot use a '@no_const' type",
    );
    h::expect_err_msg(
        "payloads used outside a variants binder",
        "enum E { A(i32) }\nfn main() i32 { let e = E::A(1); inline for p in Reflect::payloads(&e) {} return 0; }\n",
        "payloads takes the variants binder itself",
    );
    h::expect_err_msg(
        "type_info of an opaque type",
        "extern \"C\" { type Opaque; }\nfn main() i32 { let s = Reflect::type_info::<Opaque>().size; return 0; }\n",
        "'Opaque' is an opaque C type with no layout: a value of it needs one",
    );
    h::expect_err_msg(
        "type_info of an opaque type with a layout",
        "extern \"C\" \"stdio.h\" {\n    @layout(8, 8)\n    type Opaque;\n}\nfn main() i32 { let s = Reflect::type_info::<Opaque>().size; return 0; }\n",
        "type_info cannot describe an opaque type: its members are C's",
    );
}

// No auto-dereference through a raw pointer (the Rust rule): a field or a method reached through
// `*T` needs the explicit `(*p)` inside `unsafe`; a method whose `self` IS the raw pointer applies
// directly. The explicit form keeps the receiver a PLACE: a `&mut self` method mutates the pointee
// itself, and nothing is copied out and dropped.
const RAW_PTR_DECL: str = "struct P { pub v: i32 }\nextend P {\n    fn get(self: &P) i32 { return self.v; }\n    fn bump(self: &mut P) { self.v = self.v + 1; }\n    fn raw_get(self: *const P) i32 { return unsafe (*self).v; }\n}\n";

@test
fn raw_pointer_no_auto_deref() {
    h::expect_err_msg(
        "field through a raw pointer",
        format(
            "{}fn main() i32 {{ let mut p = P {{ v: 1 }}; let q = &mut p as *mut P; return unsafe q.v; }}\n",
            RAW_PTR_DECL,
        ).as_str(),
        "no auto-dereference through a raw pointer: write '(*q).v' inside 'unsafe'",
    );
    h::expect_err_msg(
        "method through a raw pointer",
        format(
            "{}fn main() i32 {{ let mut p = P {{ v: 1 }}; let q = &mut p as *mut P; return unsafe q.get(); }}\n",
            RAW_PTR_DECL,
        ).as_str(),
        "no auto-dereference through a raw pointer: write '(*q).get(..)' inside 'unsafe'",
    );
    h::expect_err_msg(
        "field assignment through a raw pointer",
        format(
            "{}fn main() i32 {{ let mut p = P {{ v: 1 }}; let q = &mut p as *mut P; unsafe {{ q.v = 2; }} return 0; }}\n",
            RAW_PTR_DECL,
        ).as_str(),
        "no auto-dereference through a raw pointer",
    );
    // A method a generic conformance offers the pointee, whose bounds the pointee meets or not: the one error
    // names the explicit form (no error of the call it would make, nor of the bounds).
    let grow = "interface Lane {}\nextend f32 as Lane {}\ninterface Grow { fn add(self: &Self, k: usize) Self; }\nextend<T: Lane + Copy> T as Grow { fn add(self: &Self, k: usize) T { return *self; } }\n";
    expect_one_err(
        "a generic conformance's method through a raw pointer",
        format(
            "{}fn f(p: *const f32, k: usize) *const f32 {{ return p.add(k); }}\nfn main() i32 {{ return 0; }}\n",
            grow,
        ).as_str(),
        "no auto-dereference through a raw pointer: write '(*p).add(..)' inside 'unsafe'",
    );
    expect_one_err(
        "a generic conformance's method outside its bounds through a raw pointer",
        format(
            "{}fn f(p: *const [u32; 4], k: usize) *const [u32; 4] {{ return p.add(k); }}\nfn main() i32 {{ return 0; }}\n",
            grow,
        ).as_str(),
        "no auto-dereference through a raw pointer: write '(*p).add(..)' inside 'unsafe'",
    );
    h::expect_err_msg(
        "explicit dereference still needs unsafe",
        format(
            "{}fn main() i32 {{ let mut p = P {{ v: 1 }}; let q = &mut p as *mut P; return (*q).v; }}\n",
            RAW_PTR_DECL,
        ).as_str(),
        "requires an 'unsafe' block",
    );
}

fn raw_pointer_no_auto_deref_cases(b: &mut h::ExitBatch) {
    b.add(
        "explicit forms inside unsafe, and a raw-pointer self",
        format(
            "{}fn main() i32 {{ let mut p = P {{ v: 1 }}; let q = &mut p as *mut P; unsafe {{ (*q).v = 2; }} unsafe (*q).bump(); return unsafe (*q).get() + q.raw_get() + p.v; }}\n",
            RAW_PTR_DECL,
        ).as_str(),
        9,
    );
    // An owning pointee: the call mutates the original through the place and frees nothing, so
    // the leak tracker sees one allocation, freed once at scope end.
    b.add(
        "a receiver behind unsafe stays a place",
        "fn main() i32 {\n    let mut s = String::from_str(\"a string long enough to live on the heap\");\n    let q = &mut s as *mut String;\n    (unsafe (*q)).push_str(\" and more\");\n    unsafe (*q).push_str(\"!\");\n    return (s.len() - 50) as i32;\n}\n",
        0,
    );
}

// `Self` in a signature names the extend that OWNS the signature, whichever item is being checked
// when the signature is first resolved: a bounded extend calling into another extend of the same
// generic type must not bind the callee's `Self` to its own generics.
fn self_resolves_in_its_own_extend(b: &mut h::ExitBatch) {
    b.add(
        "bounded extend calls a sibling extend",
        "struct P<T> { pub v: Vector<T> }\nextend<T: Copy> P<T> { fn pad(self: &mut Self, v: T) { self.push(v); self.push(v); } }\nextend<T> P<T> { fn push(self: &mut Self, v: T) { self.v.push(v); } }\nfn main() i32 { let mut p = P::<i32> { v: Vector::<i32>::new() }; p.pad(3); return p.v.len() as i32 - 2; }\n",
        0,
    );
}

// A key type of an order or a hash holds no `UnsafeCell`: a write through a shared reference would change
// its order or its hash in place.
@test
fn ordered_and_hashed_types_hold_no_cell() {
    h::expect_err_msg(
        "an Ord type holding an UnsafeCell",
        "struct C {\n    pub c: UnsafeCell<u32>,\n}\nextend C as Eq {\n    pub fn eq(self: &C, other: &C) bool {\n        return true;\n    }\n}\nextend C as Ord {\n    pub fn cmp(self: &C, other: &C) i32 {\n        return 0;\n    }\n}\nfn main() i32 {\n    return 0;\n}\n",
        "'C' cannot conform to 'Ord': it may hold an 'UnsafeCell', so its value may change in place",
    );
    h::expect_err_msg(
        "a Hash type holding an UnsafeCell",
        "struct C {\n    pub c: UnsafeCell<u32>,\n}\nextend C as Eq {\n    pub fn eq(self: &C, other: &C) bool {\n        return true;\n    }\n}\nextend C as Hash {\n    pub fn hash_into<H: Hasher>(self: &C, h: &mut H) {}\n}\nfn main() i32 {\n    return 0;\n}\n",
        "'C' cannot conform to 'Hash': it may hold an 'UnsafeCell', so its value may change in place",
    );
}

@test
fn branch_types_unify_literals_and_divergence() {
    h::expect_err_msg(
        "a literal that does not fit the typed arm is still rejected",
        "fn f(k: i32, n: u8) u8 { return switch k { 0 => 300, _ => n, }; }\nfn main() i32 { return f(1, 1) as i32; }\n",
        "out of range for 'u8'",
    );
}

fn branch_types_unify_literals_and_divergence_cases(b: &mut h::ExitBatch) {
    b.add(
        "switch literal arms adopt the typed arm",
        "fn f(k: i32, n: usize) usize { let a = switch k { 0 => 0, 1 => n, 2 => { 7 }, _ => { return 9; }, }; let b = switch k { 1 => n, _ => 0, }; static_assert(sizeof(a) == sizeof(usize), \"usize\"); return a + b; }\nfn main() i32 { return (f(1, 3) + f(0, 3) + f(2, 3) + f(5, 3)) as i32 - 22; }\n",
        0,
    );
    b.add(
        "if literal branch adopts the other branch",
        "fn f(k: i32, n: u64) u64 { let d = if k == 1 { 1 } else { n }; let e = if k == 1 { n } else { 2 }; return d + e; }\nfn main() i32 { return (f(1, 5) + f(0, 5)) as i32 - 13; }\n",
        0,
    );
    b.add(
        "tuple branch literals adopt the other branch's element types",
        "fn f(c: bool, t: u32, n: usize) usize { let (a, b) = if c { (t, n) } else { (t, 0) }; let (x, y) = switch c { true => (t, 7), false => (t, n), }; return a as usize + b + x as usize + y; }\nfn main() i32 { return (f(true, 1, 2) + f(false, 1, 2)) as i32 - 15; }\n",
        0,
    );
    b.add(
        "a negative literal branch takes the int context",
        "spec fn g(c: bool, x: int) int { return if c { x } else { -1 }; }\nfn main() i32 { return 0; }\n",
        0,
    );
    b.add(
        "diverging block branch unifies with a value",
        "fn f(k: i32, n: usize) usize { let a: usize = switch k { 1 => n, _ => { return 9; }, }; let b = if k == 1 { n } else { return 3; }; return a + b; }\nfn main() i32 { return (f(1, 3) + f(0, 3)) as i32 - 15; }\n",
        0,
    );
}

// Moves the batch's ownership rules reject: a `?` payload or a `for` element taken from storage the
// code does not own, a Free element moved out of an array by index, and a binding moved while a
// closure borrows it. A bound failure names the closure's full type, return type included.
@test
fn ownership_of_question_for_and_closure_captures() {
    h::expect_err_msg(
        "? through a reference moves a Free payload",
        "fn f(r: &Option<String>) Option<usize> {\n    let s = (*r)?;\n    return Option::<usize>::Some(s.len());\n}\nfn main() i32 { return 0; }\n",
        "cannot move a Free value out of a dereference",
    );
    h::expect_err_msg(
        "for by value over a slice of Free elements",
        "fn f(v: &Vector<String>) usize {\n    let mut n: usize = 0;\n    for s in v[0..1] { n += s.len(); }\n    return n;\n}\nfn main() i32 { return 0; }\n",
        "cannot move a Free value out of a dereference",
    );
    h::expect_err_msg(
        "for by value over a borrowed array of Free elements",
        "fn f(r: &[String; 2]) usize {\n    let mut n: usize = 0;\n    for s in *r { n += s.len(); }\n    return n;\n}\nfn main() i32 { return 0; }\n",
        "cannot move a field out of a reference",
    );
    h::expect_err_msg(
        "a Free element moved out of an array by index",
        "fn main() i32 {\n    let arr = [String::from_str(\"a\"), String::from_str(\"b\")];\n    let x = arr[0];\n    return x.len() as i32;\n}\n",
        "cannot move a field out of a value implementing Free",
    );
    h::expect_err_msg(
        "a closure bound failure names the return type",
        "fn apply<F: fn(i32)>(f: F) { f(1); }\nfn main() i32 {\n    let t: i32 = 1;\n    apply(|x: i32| t + x);\n    return 0;\n}\n",
        "type 'fn(i32) i32' does not satisfy bound 'fn(i32)'",
    );
    h::expect_err_msg(
        "a fn bound failure spells the bound under the call's substitutions",
        "fn keep<T, P: fn(&T) bool>(t: T, p: P) bool { return p(&t); }\nfn main() i32 {\n    let v = 1;\n    let _ = keep(&v, |x: &i32| *x == 1);\n    return 0;\n}\n",
        "type 'fn(&i32) bool' does not satisfy bound 'fn(&&i32) bool'",
    );
    h::expect_err_msg(
        "a binding moved while a closure borrows it",
        "fn keep<F: fn(&String) bool>(v: &mut Vector<String>, f: F) { v.retain(f); }\nfn main() i32 {\n    let mut v = Vector::<String>::new();\n    let key = String::from_str(\"keep\");\n    let f = |s: &String| s.as_str() == key.as_str();\n    let k2 = key;\n    keep(&mut v, f);\n    return k2.len() as i32;\n}\n",
        "cannot move this value while it is borrowed",
    );
}

// A constant index proven within an array's known length is safe at every nesting level: an
// unannotated nested literal takes its inner length from its elements, and an index through a
// reference to an array follows the array's rules. A constant index past the length is an error.
@test
fn nested_constant_indexes_are_safe() {
    h::expect_ok(
        "constant indexes into unannotated nested literals",
        "fn main() i32 {\n    let x: i32 = 4;\n    let g = [[1, 2], [3, x]];\n    let k = [[[x, 1], [2, x]], [[3, 4], [x, 7]]];\n    return g[1][1] + k[1][0][1] - 8;\n}\n",
    );
    h::expect_ok(
        "indexes through references to arrays",
        "fn rd(r: &[[i32; 2]; 3]) i32 { return r[2][1]; }\nfn wr(r: &mut [i32; 3]) { r[1] = 9; }\nfn main() i32 {\n    let m = [[1, 2], [3, 4], [5, 6]];\n    let mut a = [1, 2, 3];\n    wr(&mut a);\n    return rd(&m) + a[1] - 15;\n}\n",
    );
    h::expect_err_msg(
        "a constant inner index past the inner length",
        "fn main() i32 {\n    let g = [[1, 2], [3, 4]];\n    return g[1][2];\n}\n",
        "index 2 is out of bounds for an array of length 2",
    );
    h::expect_err_msg(
        "a nested literal whose elements differ in length",
        "fn main() i32 {\n    let g = [[1, 2], [3, 4, 5]];\n    return g[0][0];\n}\n",
        "array literal element has length 3, but the first element has length 2",
    );
    h::expect_err_msg(
        "writing through a shared reference to an array",
        "fn wr(r: &[i32; 3]) { r[1] = 9; }\nfn main() i32 { return 0; }\n",
        "cannot assign",
    );
}

// A mutable capture is an exclusive borrow held while the closure lives: reading, borrowing,
// assigning or moving the captured variable before the closure's last call is rejected; after its
// last call the variable is free again.
@test
fn mutable_captures_are_exclusive_borrows() {
    h::expect_err_msg(
        "a shared borrow while a mutating closure lives",
        "fn main() i32 {\n    let mut n: i32 = 0;\n    let c = || n += 1;\n    let r = &n;\n    c();\n    return *r;\n}\n",
        "cannot borrow this value as immutable while it is already borrowed as mutable",
    );
    h::expect_err_msg(
        "a second mutable borrow while a mutating closure lives",
        "fn main() i32 {\n    let mut n: i32 = 0;\n    let c = || n += 1;\n    let q = &mut n;\n    c();\n    *q = 3;\n    return n;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as mutable",
    );
    h::expect_err_msg(
        "a read while a mutating closure lives",
        "fn main() i32 {\n    let mut n: i32 = 0;\n    let c = || n += 1;\n    let m = n;\n    c();\n    return m;\n}\n",
        "cannot use this value while it is mutably borrowed",
    );
    h::expect_err_msg(
        "an assignment while a mutating closure lives",
        "fn main() i32 {\n    let mut n: i32 = 0;\n    let c = || n += 1;\n    n = 5;\n    c();\n    return n;\n}\n",
        "cannot assign to this value while it is borrowed",
    );
    h::expect_err_msg(
        "a move while a closure holding a mutable capture lives",
        "fn keep<F: fn()>(f: F) F { return f; }\nfn main() i32 {\n    let mut s = String::from_str(\"a\");\n    let c = keep(|| s.push_str(\"b\"));\n    let t = s;\n    c();\n    return t.len() as i32;\n}\n",
        "cannot move this value while it is borrowed",
    );
    h::expect_ok(
        "the variable is usable after the closure's last call",
        "fn run<F: fn()>(f: F) { f(); }\nfn main() i32 {\n    let mut n: i32 = 0;\n    let c = || n += 1;\n    c();\n    c();\n    let m = n;\n    let mut s = String::from_str(\"a\");\n    run(|| s.push_str(\"b\"));\n    s.push_str(\"c\");\n    let t = s;\n    return m + t.len() as i32 - 5;\n}\n",
    );
}

// A store through any reference to a container records the stored borrow in the container: the
// `&mut` argument may be a local holding the reference, a reborrow of one, or reach caller storage
// through a parameter.
@test
fn store_through_reference_chain() {
    let put = "fn put<'x>(v: &mut Vector<&'x i32>, e: &'x i32) { v.push(e); }\n";
    let asg = "error: cannot assign to this value while it is borrowed\n--> <harness>:";
    let esc = "error: borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive\n--> <harness>:";
    h::expect_err_msg(
        "a store through a local `&mut` borrows the argument",
        format(
            "{}fn main() i32 {{\n    let mut v = Vector::<&i32>::new();\n    let mut a = 1;\n    let r = &mut v;\n    put(r, &a);\n    a = 2;\n    return **v.at(0);\n}}\n",
            put,
        ).as_str(),
        format("{}7:5", asg).as_str(),
    );
    h::expect_err_msg(
        "a store through a reborrow chain borrows the argument",
        format(
            "{}fn main() i32 {{\n    let mut v = Vector::<&i32>::new();\n    let mut a = 1;\n    let r = &mut v;\n    let r2 = &mut *r;\n    put(r2, &a);\n    a = 2;\n    return **v.at(0);\n}}\n",
            put,
        ).as_str(),
        format("{}8:5", asg).as_str(),
    );
    h::expect_err_msg(
        "a method store through a local `&mut` borrows the argument",
        "fn main() i32 {\n    let mut v = Vector::<&i32>::new();\n    let mut a = 1;\n    let r = &mut v;\n    r.push(&a);\n    a = 2;\n    return **v.at(0);\n}\n",
        format("{}6:5", asg).as_str(),
    );
    h::expect_err_msg(
        "a local borrow stored through a `&mut` parameter escapes",
        format(
            "{}fn fill<'x>(w: &mut Vector<&'x i32>, n: i32) {{\n    let a = n;\n    put(w, &a);\n}}\nfn main() i32 {{\n    let mut v = Vector::<&i32>::new();\n    fill(&mut v, 3);\n    return 0;\n}}\n",
            put,
        ).as_str(),
        format("{}4:12", esc).as_str(),
    );
    h::expect_err_msg(
        "a local borrow stored through a reborrowed parameter escapes",
        "fn fill<'x>(w: &mut Vector<&'x i32>, n: i32) {\n    let a = n;\n    let r = &mut *w;\n    r.push(&a);\n}\nfn main() i32 {\n    let mut v = Vector::<&i32>::new();\n    fill(&mut v, 3);\n    return 0;\n}\n",
        format("{}4:12", esc).as_str(),
    );
    h::expect_ok(
        "the argument written before the store is not borrowed",
        format(
            "{}fn main() i32 {{\n    let mut a = 1;\n    let mut v = Vector::<&i32>::new();\n    a = 2;\n    let r = &mut v;\n    put(r, &a);\n    return **v.at(0);\n}}\n",
            put,
        ).as_str(),
    );
    h::expect_ok(
        "the borrow ends at the container's last use",
        "struct Slot<'a> { pub r: &'a i32 }\nfn set<'x>(s: &mut Slot<'x>, e: &'x i32) { s.r = e; }\nfn main() i32 {\n    let b = 0;\n    let mut a = 1;\n    let mut s = Slot { r: &b };\n    let r = &mut s;\n    set(r, &a);\n    let n = *s.r;\n    a = 2;\n    return n + a - 3;\n}\n",
    );
    h::expect_err_msg(
        "the borrow lasts while the container is used",
        "struct Slot<'a> { pub r: &'a i32 }\nfn set<'x>(s: &mut Slot<'x>, e: &'x i32) { s.r = e; }\nfn main() i32 {\n    let b = 0;\n    let mut a = 1;\n    let mut s = Slot { r: &b };\n    let r = &mut s;\n    set(r, &a);\n    a = 2;\n    return *s.r;\n}\n",
        format("{}9:5", asg).as_str(),
    );
    h::expect_ok(
        "a store of a parameter's borrow through a reborrowed parameter",
        format(
            "{}fn relay<'x>(w: &mut Vector<&'x i32>, e: &'x i32) {{\n    let r = &mut *w;\n    put(r, e);\n}}\nfn main() i32 {{\n    let a = 1;\n    let mut v = Vector::<&i32>::new();\n    relay(&mut v, &a);\n    return **v.at(0) - 1;\n}}\n",
            put,
        ).as_str(),
    );
}

// An extend's generic parameters are solved from its target's arguments: a bare parameter takes
// the instance's argument, a const form `{c * N + k}` the value that inverts it (exact and in N's
// type), and an argument that names no parameter must equal the instance's. The extend applies to
// the instances that solve, for methods, conformances, dyn values and defaults alike.
@test
fn extend_targets_solve_their_parameters() {
    h::expect_err_msg(
        "a form whose inverse leaves the parameter's type does not apply",
        "struct F<const M: u64> { pub x: u64 }\nextend<const N: u64> F<{N + 3}> { fn get(self: &Self) u64 { return N; } }\nfn main() i32 { let f = F::<2> { x: 1 }; return f.get() as i32; }\n",
        "no field or method 'get' on 'F<2>'",
    );
    h::expect_err_msg(
        "a form whose inverse is not an integer does not apply",
        "struct H<const M: u64> { pub x: u64 }\nextend<const N: u64> H<{2 * N}> { fn half(self: &Self) u64 { return N; } }\nfn main() i32 { let h = H::<7> { x: 1 }; return h.half() as i32; }\n",
        "no field or method 'half' on 'H<7>'",
    );
    h::expect_err_msg(
        "a form applies to a symbolic argument only when every value solves",
        "struct F<const M: u64> { pub x: u64 }\nextend<const N: u64> F<{N + 3}> { fn get(self: &Self) u64 { return N; } }\nfn h<const M: u64>(f: F<M>) u64 { return f.get(); }\n",
        "no field or method 'get' on 'F<M>'",
    );
    h::expect_err_msg(
        "a conformance applies to the instances its target solves",
        "struct F<const M: u64> { pub x: u64 }\ninterface I { fn v(self: &Self) u64; }\nextend<const N: u64> F<{N + 3}> as I { fn v(self: &Self) u64 { return N; } }\nfn use_i<T: I>(t: &T) u64 { return t.v(); }\nfn main() i32 { let f = F::<2> { x: 1 }; return use_i(&f) as i32; }\n",
        "type 'F<2>' does not satisfy bound 'I'",
    );
    h::expect_err_msg(
        "a fixed target argument must match",
        "struct P<A, B> { pub a: A, pub b: B }\nextend<Z: Copy> P<i64, Z> { fn sec(self: &Self) Z { return self.b; } }\nfn main() i32 { let p = P::<i32, i32> { a: 5, b: 7 }; return p.sec(); }\n",
        "no field or method 'sec' on 'P<i32, i32>'",
    );
    h::expect_err_msg(
        "an alias target is its instance",
        "struct W<const N: u64> { pub x: u64 }\ntype W4 = W<4>;\nextend W4 { fn k(self: &Self) u64 { return 44; } }\nfn main() i32 { let b = W::<5> { x: 1 }; return b.k() as i32; }\n",
        "no field or method 'k' on 'W<5>'",
    );
    h::expect_err_msg(
        "a form of two parameters solves neither",
        "struct D<const A: u64, const B: u64> { pub x: u64 }\nextend<const N: u64, const K: u64> D<{N + K}, 1> { fn s(self: &Self) u64 { return N; } }\n",
        "an extend's target argument must be one of its generic parameters, a const form `c * N + k` of one, or a type that names none of them",
    );
    h::expect_err_msg(
        "a divided form does not invert",
        "struct F<const M: u64> { pub x: u64 }\nextend<const N: u64> F<{N / 2}> { fn h(self: &Self) u64 { return N; } }\n",
        "an extend's target argument must be one of its generic parameters, a const form `c * N + k` of one, or a type that names none of them",
    );
    h::expect_err_msg(
        "a parameter inside another type argument",
        "struct W<T> { pub w: T }\nextend<T> W<Vector<T>> { fn q(self: &Self) i32 { return 1; } }\n",
        "an extend's target argument must be one of its generic parameters, a const form `c * N + k` of one, or a type that names none of them",
    );
    h::expect_err_msg(
        "a parameter no argument names",
        "struct W<T> { pub w: T }\nextend<T, U> W<T> { fn r(self: &Self) i32 { return 1; } }\n",
        "the generic parameter 'U' of this extend does not appear in its target",
    );
    h::expect_err_msg(
        "a parameter in two arguments",
        "struct P<A, B> { pub a: A, pub b: B }\nextend<T> P<T, T> { fn t(self: &Self) i32 { return 1; } }\n",
        "the generic parameter 'T' appears in two arguments of the extend's target",
    );
    h::expect_err_msg(
        "Free on a specialization",
        "struct F<const M: u64> { pub x: u64 }\nextend<const N: u64> F<{N + 1}> as Free { fn free(self: &mut Self) {} }\n",
        "'Free' is implemented for every instance of a type: write the target with the extend's parameters in order",
    );
}

fn extend_targets_solve_their_parameters_cases(b: &mut h::ExitBatch) {
    b.add(
        "form targets bind their parameter to the inverse",
        "struct F<const M: u64> { pub x: u64 }\nextend<const N: u64> F<{N + 3}> {\n    fn get(self: &Self) u64 { return N; }\n    fn twice(self: &Self) u64 { return self.get() * 2; }\n    fn make() Self { return F::<{N + 3}> { x: N }; }\n    pub const K: u64 = N * 10;\n}\nstruct H<const M: u64> { pub x: u64 }\nextend<const N: u64> H<{2 * N}> { fn half(self: &Self) u64 { return N; } }\nstruct G<const M: i64> { pub x: i64 }\nextend<const N: i64> G<{10 - N}> { fn neg(self: &Self) i64 { return N; } }\ninterface I { fn v(self: &Self) u64; fn dv(self: &Self) u64 { return self.v() + 100; } }\nextend<const N: u64> F<{N + 3}> as I { fn v(self: &Self) u64 { return N; } }\nfn use_i<T: I>(t: &T) u64 { return t.v() + t.dv(); }\nfn g<const M: u64>(f: F<{M + 3}>) u64 { return f.get(); }\nconst C: u64 = F::<10> { x: 0 }.get();\nstatic_assert(C == 7);\nfn main() i32 {\n    let f = F::<10> { x: 1 };\n    let h = H::<8> { x: 1 };\n    let q = G::<3> { x: 0 };\n    let d: &dyn I = &f;\n    let m = F::<10>::make();\n    let mut r: u64 = 0;\n    if f.get() == 7 { r += 1; }\n    if f.twice() == 14 { r += 2; }\n    if h.half() == 4 { r += 4; }\n    if q.neg() == 7 { r += 8; }\n    if use_i(&f) == 114 { r += 16; }\n    if d.v() == 7 { r += 32; }\n    if g::<5>(F::<8> { x: 0 }) == 5 { r += 64; }\n    if m.x == 7 && F::<10>::K == 70 { r += 128; }\n    return (r - 200) as i32;\n}\n",
        55,
    );
    b.add(
        "disjoint specializations each serve their own instances",
        "struct F<const M: u64> { pub x: u64 }\ninterface I { fn v(self: &Self) u64; }\nextend<const N: u64> F<{2 * N}> as I { fn v(self: &Self) u64 { return N; } }\nextend<const N: u64> F<{2 * N + 1}> as I { fn v(self: &Self) u64 { return N + 1000; } }\nextend<const N: u64> F<{2 * N}> { fn w(self: &Self) u64 { return N; } }\nextend<const N: u64> F<{2 * N + 1}> { fn w(self: &Self) u64 { return N + 1000; } }\nfn use_i<T: I>(t: &T) u64 { return t.v(); }\nstruct P<A> { pub a: A }\nextend P<u8> { fn get(self: &Self) i32 { return 1; } }\nextend P<i32> { fn get(self: &Self) i32 { return 2; } }\nfn main() i32 {\n    let a = F::<8> { x: 0 };\n    let b = F::<9> { x: 0 };\n    let da: &dyn I = &a;\n    let db: &dyn I = &b;\n    let pu = P::<u8> { a: 1 };\n    let pi = P::<i32> { a: 1 };\n    let mut r = 0;\n    if use_i(&a) == 4 && use_i(&b) == 1004 { r += 1; }\n    if da.v() == 4 && db.v() == 1004 { r += 2; }\n    if a.w() == 4 && b.w() == 1004 { r += 4; }\n    if pu.get() == 1 && pi.get() == 2 { r += 8; }\n    return r;\n}\n",
        15,
    );
}

// An interface default body binds the interface's parameters to the arguments of the conformance
// that supplies it, which may name the implementor's own parameters, for each implementing instance.
fn interface_defaults_bind_the_conformance_arguments(b: &mut h::ExitBatch) {
    b.add(
        "defaults over interface const parameters",
        "struct U<const M: u64> { pub v: u64 }\ninterface I<const K: u64> {\n    fn get(self: &Self) u64;\n    fn d(self: &Self) u64 { let u = U::<{K - 1}> { v: 3 }; return u.v + K + self.get(); }\n}\nstruct F { pub x: u64 }\nextend F as I<3> { fn get(self: &Self) u64 { return 0; } }\nstruct G<const N: u64> { pub x: u64 }\nextend<const N: u64> G<{N + 1}> as I<{N * 2}> { fn get(self: &Self) u64 { return N; } }\nfn call<T: I<8>>(t: &T) u64 { return t.d(); }\nfn main() i32 {\n    let f = F { x: 0 };\n    let g = G::<5> { x: 0 };\n    let dg: &dyn I<8> = &g;\n    return (f.d() + g.d() + call(&g) + dg.d()) as i32;\n}\n",
        51,
    );
}

// A bound on a generic interface requires a conformance with the bound's own arguments, and a type
// parameter meets a bound only through its own bounds (`where` clauses and superinterfaces included):
// a conformance or bound with other arguments would run its methods on these argument types.
@test
fn bounds_need_the_interface_arguments() {
    let I: str = "interface I<A> { fn put(self: &Self, a: A) i32; }\ninterface J<B>: I<B> { fn j(self: &Self) i32; }\nstruct F { pub x: i32 }\nextend F as I<i32> { pub fn put(self: &F, a: i32) i32 { return a; } }\n";
    h::expect_err_msg(
        "a function bound",
        format(
            "{}fn g<T: I<bool>>(t: &T) i32 {{ return t.put(true); }}\nfn main() i32 {{ let f = F {{ x: 1 }}; return g(&f); }}\n",
            I,
        ).as_str(),
        "type 'F' does not satisfy bound 'I<bool>': 'F' conforms to this interface only with other arguments",
    );
    h::expect_err_msg(
        "the note names the other conformance",
        format(
            "{}fn g<T: I<bool>>(t: &T) i32 {{ return t.put(true); }}\nfn main() i32 {{ let f = F {{ x: 1 }}; return g(&f); }}\n",
            I,
        ).as_str(),
        "a conformance with other arguments is declared here",
    );
    h::expect_err_msg(
        "a where clause",
        format(
            "{}fn g<T>(t: &T) i32 where T: I<bool> {{ return t.put(true); }}\nfn main() i32 {{ let f = F {{ x: 1 }}; return g(&f); }}\n",
            I,
        ).as_str(),
        "type 'F' does not satisfy where-clause bound 'I<bool>': 'F' conforms to this interface only with other arguments",
    );
    h::expect_err_msg(
        "a type parameter bounded with other arguments",
        format(
            "{}fn g<T: I<bool>>(t: &T) i32 {{ return t.put(true); }}\nfn h<U: I<i32>>(u: &U) i32 {{ return g(u); }}\n",
            I,
        ).as_str(),
        "type 'U' does not satisfy bound 'I<bool>': 'U' conforms to this interface only with other arguments",
    );
    h::expect_err_msg(
        "the note names the other bound",
        format(
            "{}fn g<T: I<bool>>(t: &T) i32 {{ return t.put(true); }}\nfn h<U: I<i32>>(u: &U) i32 {{ return g(u); }}\n",
            I,
        ).as_str(),
        "a bound with other arguments is declared here",
    );
    h::expect_err_msg(
        "an unbounded type parameter",
        format("{}fn g<T: I<bool>>(t: &T) i32 {{ return t.put(true); }}\nfn h<U>(u: &U) i32 {{ return g(u); }}\n", I).as_str(),
        "type 'U' does not satisfy bound 'I<bool>'",
    );
    h::expect_err_msg(
        "an unbounded type parameter and a plain interface",
        "interface K { fn k(self: &Self) i32; }\nfn g<T: K>(t: &T) i32 { return t.k(); }\nfn h<U>(u: &U) i32 { return g(u); }\n",
        "type 'U' does not satisfy bound 'K'",
    );
    h::expect_ok(
        "a superinterface with the bound's arguments",
        format(
            "{}extend F as I<bool> {{ pub fn put(self: &F, a: bool) i32 {{ return 1; }} }}\nextend F as J<bool> {{ pub fn j(self: &F) i32 {{ return 2; }} }}\nfn g<T: I<bool>>(t: &T) i32 {{ return t.put(true); }}\nfn h<U: J<bool>>(u: &U) i32 {{ return g(u) + u.put(false); }}\nfn w<V>(v: &V) i32 where V: J<bool> {{ return h(v); }}\n",
            I,
        ).as_str(),
    );
    h::expect_err_msg(
        "a superinterface conformance with other arguments",
        format("{}extend F as J<bool> {{ pub fn j(self: &F) i32 {{ return 2; }} }}\n", I).as_str(),
        "type does not satisfy required superinterface",
    );
    h::expect_err_msg(
        "a bound call types its arguments through a superinterface",
        format("{}fn h<U: J<bool>>(u: &U) i32 {{ return u.put(5); }}\n", I).as_str(),
        "mismatched types: expected 'bool', found 'i32'",
    );
    h::expect_err_msg(
        "an extend parameter bound",
        format(
            "{}struct W<T> {{ pub t: T }}\nextend<T: I<bool>> W<T> {{ pub fn run(self: &W<T>) i32 {{ return self.t.put(true); }} }}\nfn main() i32 {{ let w = W {{ t: F {{ x: 1 }} }}; return w.run(); }}\n",
            I,
        ).as_str(),
        "cannot call 'W<F>::run': unsatisfied interface bounds",
    );
    h::expect_err_msg(
        "a struct parameter bound in a type",
        format("{}struct S<T: I<bool>> {{ pub t: T }}\nfn take(s: S<F>) {{}}\n", I).as_str(),
        "type 'F' does not satisfy bound 'I<bool>': 'F' conforms to this interface only with other arguments",
    );
    h::expect_err_msg(
        "a struct parameter bound in an inferred literal",
        "interface K { fn k(self: &Self) i32; }\nstruct F { pub x: i32 }\nstruct S<T: K> { pub t: T }\nfn main() i32 { let s = S { t: F { x: 1 } }; return 0; }\n",
        "type 'F' does not satisfy bound 'K'",
    );
    h::expect_err_msg(
        "a struct parameter bound on a type parameter",
        "interface K { fn k(self: &Self) i32; }\nstruct S<T: K> { pub t: T }\nfn take<U>(s: &S<U>) {}\n",
        "type 'U' does not satisfy bound 'K'",
    );
}

// Associated types through bounds: `T::Output` names the bound's, a binding (`Output = T`) fixes it,
// and each misuse is reported where it is written.
@test
fn associated_types_through_bounds() {
    const M: str = "struct M { pub v: i32 }\nextend M as Add<i32> {\n    type Output = i64;\n    pub fn add(self: &Self, other: &i32) i64 { return self.v as i64 + *other as i64; }\n}\n";
    h::expect_ok(
        "T::Output is the bound's associated type",
        format(
            "{}fn f<T: Add<i32>>(t: T) T::Output {{ return t + 1; }}\nfn main() i32 {{ let x: i64 = f(M {{ v: 1 }}); return 0; }}\n",
            M,
        ).as_str(),
    );
    h::expect_err_msg(
        "compound assignment needs the result to be T",
        format("{}fn f<T: Add<i32>>(t: T) T {{ let mut x = t; x += 1; return x; }}\n", M).as_str(),
        "mismatched types: the operator's result 'T::Output' is not 'T'",
    );
    h::expect_err_msg(
        "a name no bound declares",
        format("{}fn f<T: Add<i32>>(t: T) T::Foo {{ return t; }}\n", M).as_str(),
        "no type 'Foo' in 'T'",
    );
    h::expect_err_msg(
        "a binding names an associated type of its interface",
        "fn f<T: Add<i32, Outpt = T>>(t: T) T { return t; }\n",
        "no associated type 'Outpt' in 'Add'",
    );
    h::expect_err_msg(
        "a binding is written once",
        "fn f<T: Add<i32, Output = T, Output = T>>(t: T) T { return t; }\n",
        "associated type 'Output' is bound twice",
    );
    h::expect_err_msg(
        "two bounds declaring the name",
        "fn f<T: Add<i32> + Add<i64>>(t: T) T::Output { return t + 1; }\n",
        "ambiguous associated type 'Output': several bounds of 'T' declare it",
    );
    h::expect_err_msg(
        "a binding outside a bound",
        "fn f(x: &Vector<i32, Output = i32>) {}\n",
        "an associated type binding is only allowed in a generic bound",
    );
    h::expect_err_msg(
        "a binding the conformance does not meet",
        format(
            "{}fn f<T: Add<i32, Output = T>>(t: T) T {{ return t + 1; }}\nfn main() i32 {{ let x = f(M {{ v: 1 }}); return 0; }}\n",
            M,
        ).as_str(),
        "type 'M' does not satisfy bound 'Add<i32, Output = T>': its 'Output' is 'i64'",
    );
    h::expect_err_msg(
        "a type parameter without the binding",
        format(
            "{}fn f<T: Add<i32, Output = T>>(t: T) T {{ return t + 1; }}\nfn g<U: Add<i32>>(u: U) U {{ return f(u); }}\n",
            M,
        ).as_str(),
        "type 'U' does not satisfy bound 'Add<i32, Output = T>': its 'Output' is 'U::Output'",
    );
    h::expect_err_msg(
        "a builtin is no bound",
        "fn f<T: i32>(t: T) {}\n",
        "'i32' is not an interface: a bound names an interface or a 'fn' type",
    );
    h::expect_err_msg(
        "a struct is no bound",
        "struct S {}\nfn f<T>(t: T) where T: S {}\n",
        "'S' is not an interface: a bound names an interface or a 'fn' type",
    );
    h::expect_err_msg(
        "a moved T::Output",
        "struct N { pub s: String }\nextend N as Add {\n    type Output = String;\n    pub fn add(self: &Self, other: &N) String { return self.s.clone(); }\n}\nfn dup<T: Add>(a: &T, b: &T) T::Output { let s = *a + *b; let t = s; let u = s; return t; }\n",
        "use of moved value",
    );
    h::expect_err_msg(
        "an operator no bound provides",
        "fn f<T>(t: T) T { return t + t; }\n",
        "type parameter 'T' has no 'add' method for this operator (add a bound that provides it)",
    );
    h::expect_err_msg(
        "indexing without an Index bound",
        "fn f<T>(t: &T) i32 { return t[0]; }\n",
        "type parameter 'T' has no 'index' method for '[]' (add a bound that provides it)",
    );
    h::expect_err_msg(
        "writing an element without IndexMut",
        "fn f<T: Index<i32, []i32>>(t: &mut T) { t[0] = 1; }\n",
        "cannot assign to this expression",
    );
}

const INFERENCE_FROM_BOUNDS_NEEDS_ONE_CONFORMANCE_I: str = "interface I<A> { fn get(self: &Self) A; }\nstruct P { pub v: i32 }\nextend P as I<i32> { pub fn get(self: &Self) i32 { return self.v; } }\nextend P as I<bool> { pub fn get(self: &Self) bool { return self.v > 0; } }\nstruct Q { pub v: i32 }\nextend Q as I<u8> { pub fn get(self: &Self) u8 { return self.v as u8; } }\nfn f<A, T: I<A>>(t: T) A { return t.get(); }\n";

// A bound gives evidence for a generic argument only through the one conformance that fits it.
@test
fn inference_from_bounds_needs_one_conformance() {
    h::expect_ok(
        "one conformance infers the argument",
        format(
            "{}fn main() i32 {{ let q: u8 = f(Q {{ v: 3 }}); return 0; }}\n",
            INFERENCE_FROM_BOUNDS_NEEDS_ONE_CONFORMANCE_I,
        ).as_str(),
    );
    h::expect_ok(
        "the expected result picks among several",
        format(
            "{}fn main() i32 {{ let x: bool = f(P {{ v: 3 }}); return 0; }}\n",
            INFERENCE_FROM_BOUNDS_NEEDS_ONE_CONFORMANCE_I,
        ).as_str(),
    );
    h::expect_ok(
        "a bound of a type parameter is its conformance",
        format(
            "{}fn g<U: I<bool>>(u: U) i32 {{ let r = f(u); return 0; }}\n",
            INFERENCE_FROM_BOUNDS_NEEDS_ONE_CONFORMANCE_I,
        ).as_str(),
    );
    h::expect_ok(
        "a generic conformance infers the argument for a builtin and an aggregate",
        "interface K: Copy {}\nextend f32 as K {}\ninterface G<A>: Copy { fn get(self: &Self) A; }\nextend<T: K> T as G<T> { pub fn get(self: &T) T { return *self; } }\nstruct W<T> { pub v: T }\nextend<T: K> W<T> as G<T> { pub fn get(self: &W<T>) T { return self.v; } }\nfn f<A: K, T: G<A>>(t: T) A { return t.get(); }\nfn main() i32 { let a: f32 = f(1.0f32) + f(W::<f32> { v: 2.0 }); return 0; }\n",
    );
    h::expect_ok(
        "a generic conformance infers the argument for a type parameter its bounds admit",
        "interface K: Copy {}\nextend f32 as K {}\ninterface G<A>: Copy { fn get(self: &Self) A; }\nextend<T: K> T as G<T> { pub fn get(self: &T) T { return *self; } }\nfn first<A: K, T: G<A>>(t: T) T { return t; }\nfn twice<U: K>(u: U) U { let v = first(u); return v; }\nfn main() i32 { let a: f32 = twice(1.0f32); return 0; }\n",
    );
    h::expect_err_msg(
        "several conformances and no other evidence",
        format(
            "{}fn main() i32 {{ let z = f(P {{ v: 3 }}); return 0; }}\n",
            INFERENCE_FROM_BOUNDS_NEEDS_ONE_CONFORMANCE_I,
        ).as_str(),
        "cannot infer 'A': 'P' conforms to 'I' with several arguments",
    );
    h::expect_err_msg(
        "an inherited default under several fitting conformances",
        "interface Mk<A> {\n    fn make(self: &Self, a: A) i32;\n    fn make2(self: &Self, a: A, b: A) i32 { return self.make(a) + self.make(b); }\n}\nstruct K { pub base: i32 }\nextend K as Mk<i64> { pub fn make(self: &Self, a: i64) i32 { return self.base; } }\nextend K as Mk<u64> { pub fn make(self: &Self, a: u64) i32 { return 1; } }\nfn main() i32 { let k = K { base: 10 }; return k.make2(1, 2); }\n",
        "ambiguous call to 'make2': 'K' conforms to 'Mk' with several arguments that fit",
    );
    h::expect_err_msg(
        "several bounds of a type parameter",
        format(
            "{}fn g<U: I<bool> + I<u8>>(u: U) i32 {{ let r = f(u); return 0; }}\n",
            INFERENCE_FROM_BOUNDS_NEEDS_ONE_CONFORMANCE_I,
        ).as_str(),
        "cannot infer 'A': 'U' conforms to 'I' with several arguments",
    );
}

fn inference_from_bounds_needs_one_conformance_cases(b: &mut h::ExitBatch) {
    // A conformance whose interface arguments are its own parameters (`T as Re<U, U>`) solves them from
    // the arguments the call fixes: `G: Re<i32, R>` gives `R = i32`.
    b.add(
        "a conformance parameter only its interface arguments name",
        "interface L: Copy {}\nextend f32 as L {}\nextend i32 as L {}\ninterface Re<U, R>: Copy {}\nextend<T: L, U: L> T as Re<U, U> {}\nfn shape<G: Re<i32, R>, R: L + Default>(x: G) R { return R::default(); }\nfn main() i32 { let r = shape(1.0f32); return r + 4; }\n",
        4,
    );
    b.add(
        "a conformance generic in one argument solves the other",
        "interface Two<O, U> { fn mk(v: U) O; }\nstruct W {}\nstruct P<U> { pub v: U }\nextend<U: Copy> W as Two<P<U>, U> { pub fn mk(v: U) P<U> { return P::<U> { v: v }; } }\nfn make<G: Two<O, bool>, O>(g: &G) O { let _ = g; return G::mk(true); }\nfn main() i32 { let w = W {}; let p = make(&w); return p.v as i32 + 2; }\n",
        3,
    );
    // An unsuffixed literal takes the one type of its class that satisfies a bound whose arguments the
    // other evidence fixed (`X: G<f64>` makes `3.0` an f64), also inside `print` and `format`.
    b.add(
        "a literal argument typed by a bound",
        "interface K: Copy {}\nextend f32 as K {}\nextend f64 as K {}\ninterface G<A>: Copy { fn get(self: Self) A; }\nextend<T: K> T as G<T> { pub fn get(self: T) T { return self; } }\nfn first<A: K, X: G<A>>(x: X) A { return x.get(); }\nfn main() i32 {\n    let y: f64 = first(3.0);\n    let s = format(\"{} {}\", first(2.0), first(1.5));\n    return y as i32 + s.len() as i32;\n}\n",
        8,
    );
    // The same conformance names an associated type of the type parameter: `G::B` with `G = U` is bool.
    b.add(
        "a generic conformance normalizes a type parameter's projection",
        "interface K: Copy {}\nextend f32 as K {}\ninterface S<E>: Copy { type B; fn small(self: Self, e: E) Self::B; }\nextend<T: K> T as S<T> { type B = bool; pub fn small(self: T, e: T) bool { return true; } }\nfn small<E, G: S<E>>(x: G, e: E) G::B { return x.small(e); }\nfn is_small<U: K>(x: U, e: U) bool { let b: bool = small(x, e); return b; }\nfn main() i32 { return is_small(1.0f32, 2.0f32) as i32 + 6; }\n",
        7,
    );
}

// A method of the type itself wins over an equal conformance method of the same name, as an inherent
// method does in Rust: the conformance's own body and a concrete call reach the plain one, a call
// through a bound the conformance's.
fn plain_method_wins_a_tie_with_a_conformance(b: &mut h::ExitBatch) {
    b.add(
        "plain method over conformance method",
        "interface Fl: Copy { fn twice(self: Self) Self; fn sqrt(self: Self) Self; }\nextend f32 as Fl {\n    pub fn twice(self: f32) f32 { return self * 2.0; }\n    pub fn sqrt(self: f32) f32 { return self.sqrt() + 1.0; }\n}\nfn g<T: Fl>(x: T) T { return x.sqrt(); }\nfn main() i32 {\n    let f = f32::sqrt;\n    return (16.0f32.sqrt() + g(4.0f32) + f(9.0)) as i32 - 10;\n}\n",
        0,
    );
}

// An override in one conformance and a default another inherits are candidates of one call, chosen
// by the call's arguments; equal fits are an error, for a method call and a path call alike.
@test
fn override_and_inherited_default_ambiguity() {
    const MK: str = "interface Mk<A> {\n    fn make(self: &Self, a: A) i32;\n    fn make2(self: &Self, a: A, b: A) i32 { return self.make(a) + self.make(b); }\n}\nstruct K { pub base: i32 }\n";
    h::expect_ok(
        "the arguments choose the inheriting conformance",
        format(
            "{}extend K as Mk<i32> {{ pub fn make(self: &Self, a: i32) i32 {{ return 1; }} pub fn make2(self: &Self, a: i32, b: i32) i32 {{ return 3; }} }}\nextend K as Mk<bool> {{ pub fn make(self: &Self, a: bool) i32 {{ return 2; }} }}\nfn main() i32 {{ let k = K {{ base: 1 }}; return k.make2(true, false) + K::make2(&k, false, true) + k.make2(1, 2); }}\n",
            MK,
        ).as_str(),
    );
    h::expect_err_msg(
        "an override and a default that fit equally",
        format(
            "{}extend K as Mk<i64> {{ pub fn make(self: &Self, a: i64) i32 {{ return 1; }} pub fn make2(self: &Self, a: i64, b: i64) i32 {{ return 3; }} }}\nextend K as Mk<u64> {{ pub fn make(self: &Self, a: u64) i32 {{ return 2; }} }}\nfn main() i32 {{ let k = K {{ base: 1 }}; return k.make2(1, 2); }}\n",
            MK,
        ).as_str(),
        "ambiguous call: two candidates for 'make2' fit equally well",
    );
    h::expect_err_msg(
        "a path call with several fitting defaults",
        format(
            "{}extend K as Mk<i64> {{ pub fn make(self: &Self, a: i64) i32 {{ return 1; }} }}\nextend K as Mk<u64> {{ pub fn make(self: &Self, a: u64) i32 {{ return 2; }} }}\nfn main() i32 {{ let k = K {{ base: 1 }}; return K::make2(&k, 1, 2); }}\n",
            MK,
        ).as_str(),
        "ambiguous call to 'make2': 'K' conforms to 'Mk' with several arguments that fit",
    );
    h::expect_err_msg(
        "an override and a default without arguments",
        "interface Tag<A> {\n    fn put(self: &Self, a: A);\n    fn tag(self: &Self) i32 { return 0; }\n}\nstruct K { pub base: i32 }\nextend K as Tag<i32> { pub fn put(self: &Self, a: i32) {} pub fn tag(self: &Self) i32 { return 1; } }\nextend K as Tag<bool> { pub fn put(self: &Self, a: bool) {} }\nfn main() i32 { let k = K { base: 1 }; return k.tag(); }\n",
        "ambiguous call: two candidates for 'tag' fit equally well",
    );
}

// A call without arguments among methods several conformances each define takes the one whose result
// is the expected type; with none or several, it is an ambiguity error, never the first found. Only
// that error is reported: the rejected call has the error type.
@test
fn zero_argument_overload_ambiguity() {
    const CV: str = "interface Conv<T> { fn conv(self: &Self) T; fn mk() T; }\nstruct X { pub v: i32 }\nextend X as Conv<i32> { pub fn conv(self: &X) i32 { return 1; } pub fn mk() i32 { return 2; } }\nextend X as Conv<bool> { pub fn conv(self: &X) bool { return true; } pub fn mk() bool { return true; } }\nstruct W { pub x: X }\nextend W as Deref<X> { pub fn deref(self: &W) &X { return &self.x; } }\nextend i32 as Conv<i64> { pub fn conv(self: &i32) i64 { return 1; } pub fn mk() i64 { return 3; } }\nextend i32 as Conv<u8> { pub fn conv(self: &i32) u8 { return 1; } pub fn mk() u8 { return 4; } }\n";
    expect_one_err(
        "a method call without an expected type",
        format("{}fn main() i32 {{ let x = X {{ v: 1 }}; let d = x.conv(); return 0; }}\n", CV).as_str(),
        "error: ambiguous call: two candidates for 'conv' fit equally well\n--> <harness>:9:47",
    );
    expect_one_err(
        "an expected type no candidate returns",
        format("{}fn main() i32 {{ let x = X {{ v: 1 }}; let r: u8 = x.conv(); return 0; }}\n", CV).as_str(),
        "error: ambiguous call: two candidates for 'conv' fit equally well\n--> <harness>:9:51",
    );
    expect_one_err(
        "a call statement",
        format("{}fn main() i32 {{ let x = X {{ v: 1 }}; x.conv(); return 0; }}\n", CV).as_str(),
        "error: ambiguous call: two candidates for 'conv' fit equally well\n--> <harness>:9:39",
    );
    expect_one_err(
        "a path call with its receiver",
        format("{}fn main() i32 {{ let x = X {{ v: 1 }}; let m = X::conv(&x); return 0; }}\n", CV).as_str(),
        "error: ambiguous call: two candidates for 'conv' fit equally well\n--> <harness>:9:48",
    );
    expect_one_err(
        "an associated function",
        format("{}fn main() i32 {{ let m = X::mk(); return 0; }}\n", CV).as_str(),
        "error: ambiguous call: two candidates for 'mk' fit equally well\n--> <harness>:9:28",
    );
    expect_one_err(
        "a call through auto-deref",
        format("{}fn main() i32 {{ let w = W {{ x: X {{ v: 2 }} }}; let r = w.conv(); return 0; }}\n", CV).as_str(),
        "error: ambiguous call: two candidates for 'conv' fit equally well\n--> <harness>:9:56",
    );
    expect_one_err(
        "a builtin receiver",
        format("{}fn main() i32 {{ let n: i32 = 5; let r = n.conv(); return 0; }}\n", CV).as_str(),
        "error: ambiguous call: two candidates for 'conv' fit equally well\n--> <harness>:9:43",
    );
    expect_one_err(
        "a builtin associated function",
        format("{}fn main() i32 {{ let r = i32::mk(); return 0; }}\n", CV).as_str(),
        "error: ambiguous call: two candidates for 'mk' fit equally well\n--> <harness>:9:30",
    );
    expect_one_err(
        "a function value without an expected type",
        format("{}fn main() i32 {{ let g = X::conv; return 0; }}\n", CV).as_str(),
        "error: ambiguous call: two candidates for 'conv' fit equally well\n--> <harness>:9:28",
    );
    expect_one_err(
        "a function value no candidate has",
        format("{}fn main() i32 {{ let g: fn(&X) u8 = X::conv; return 0; }}\n", CV).as_str(),
        "error: ambiguous call: two candidates for 'conv' fit equally well\n--> <harness>:9:39",
    );
    expect_one_err(
        "a call through several bounds",
        format("{}fn g<U: Conv<i32> + Conv<bool>>(u: &U) i32 {{ let r = u.conv(); return 0; }}\n", CV).as_str(),
        "error: ambiguous call to 'conv': 'U' conforms to 'Conv' with several arguments that fit\n--> <harness>:9:56",
    );
    expect_one_err(
        "a path call through several bounds",
        format("{}fn g<U: Conv<i32> + Conv<bool>>(u: &U) i32 {{ let r: i64 = U::conv(u); return 0; }}\n", CV).as_str(),
        "error: ambiguous call to 'conv': 'U' conforms to 'Conv' with several arguments that fit\n--> <harness>:9:62",
    );
    expect_one_err(
        "an associated function through several bounds",
        format("{}fn g<U: Conv<i32> + Conv<bool>>() i32 {{ let r = U::mk(); return 0; }}\n", CV).as_str(),
        "error: ambiguous call to 'mk': 'U' conforms to 'Conv' with several arguments that fit\n--> <harness>:9:52",
    );
    h::expect_ok(
        "the expected result selects",
        format(
            "{}fn g<U: Conv<i32> + Conv<bool>>(u: &U) bool {{ let a: i32 = u.conv(); return U::conv(u); }}\nfn main() i32 {{ let x = X {{ v: 1 }}; let a: i32 = x.conv(); let b: bool = X::mk(); let f: fn(&X) bool = X::conv; let n: u8 = 5.conv(); return a; }}\n",
            CV,
        ).as_str(),
    );
}

// `Self` in an expression names the implementing type, so it needs one.
@test
fn self_path_outside_an_extension() {
    h::expect_err_msg(
        "Self outside an interface or extension",
        "struct P { pub v: i32 }\nextend P { pub const K: i32 = 7; }\nfn f() i32 { return Self::K; }\n",
        "'Self' is only valid inside an interface or extension",
    );
    h::expect_err_msg(
        "Self as a value",
        "struct P { pub v: i32 }\nextend P { fn a() i32 { let x = Self; return 0; } }\n",
        "cannot find value 'Self'",
    );
}

// A superinterface with arguments erases through dyn when every interface of the hierarchy is
// reached with one argument list that names no `Self`; an upcast keeps those arguments.
@test
fn dyn_generic_superinterface_rules() {
    const A: str = "interface A<T> { fn get(self: &Self) T; }\n";
    h::expect_ok(
        "a generic superinterface erases",
        format(
            "{}interface B: A<i32> {{ fn b(self: &Self) i32; }}\nfn f(x: &dyn B) i32 {{ let up: &dyn A<i32> = x; return x.get() + x.b() + up.get(); }}\n",
            A,
        ).as_str(),
    );
    h::expect_err_msg(
        "one superinterface with two argument lists",
        format(
            "{}interface B: A<i32> {{ fn b(self: &Self) i32; }}\ninterface C: A<bool> + B {{ fn c(self: &Self) i32; }}\nfn f(x: &dyn C) i32 {{ return x.c(); }}\n",
            A,
        ).as_str(),
        "interface 'C' is not dyn-compatible: a superinterface is reached with two different argument lists",
    );
    h::expect_err_msg(
        "a superinterface argument naming Self",
        "interface D<T> { fn d(self: &Self) i32; }\ninterface E: D<Self> { fn e(self: &Self) i32; }\nfn g(x: &dyn E) i32 { return x.e(); }\n",
        "interface 'E' is not dyn-compatible: a superinterface argument names 'Self'",
    );
    h::expect_err_msg(
        "an upcast to other arguments",
        format("{}interface F: A<i32> {{ fn f2(self: &Self) i32; }}\nfn h(x: &dyn F) &dyn A<bool> {{ return x; }}\n", A).as_str(),
        "mismatched types: expected '&dyn A<bool>', found '&dyn F'",
    );
    h::expect_err_msg(
        "a cast to dyn that no coercion allows",
        "interface N { fn n(self: &Self) i32; }\nstruct T { pub v: i32 }\nfn main() i32 { let t = T { v: 3 }; return (&t as &dyn N).n(); }\n",
        "invalid cast from '&T' to '&dyn N'",
    );
}

// A duplicate definition is one error at the later item that names the earlier one, and the uses of
// the name report nothing more.
fn expect_dup(label: str, src: str, at: str, first: str) {
    let c = h::compile(src, h::STAGE_TYPECHECK);
    let note = format("= note: the first definition is here\n--> <harness>:{}", first);
    if c.errors != 1 || !c.msg_has(at) || !c.msg_has(&note) {
        eprintln("{}: {} error(s), first: {}", label, c.errors, str::from_cbuf(c.first));
    }
    assert(c.errors == 1 && c.msg_has(at) && c.msg_has(&note), label);
}

// A method or constant of a plain extend is defined once for any one instance of its type: a second
// one of that name in the same extend, or in another plain extend that applies to a common instance
// (the same type, an alias of it, a generic extend over a specialized one, two const forms that share
// a value, a form and a constant it solves, partly fixed targets that meet), is a duplicate definition
// (Rust's E0201/E0592), whatever the signatures. Extends that apply to no common instance and
// distinct conformances may each define the name, and a path or call on an instance runs its own.
@test
fn duplicate_associated_items_errors() {
    expect_dup(
        "two methods of one extend",
        M"(struct X { pub v: i32 }
extend X {
    fn f(self: &X) i32 { return self.v; }
    fn f(self: &X) i32 { return self.v + 1; }
}
fn main() i32 { let x = X { v: 1 }; return x.f(); }
)",
        "error: duplicate definition of 'f' for 'X'\n--> <harness>:4:8",
        "3:8",
    );
    expect_dup(
        "two extends with other signatures",
        M"(struct X { pub v: i32 }
extend X {
    fn f(self: &X) i32 { return self.v; }
}
extend X {
    fn f(self: &X, k: i32) i32 { return self.v + k; }
}
fn main() i32 { let x = X { v: 1 }; return x.f(2); }
)",
        "error: duplicate definition of 'f' for 'X'\n--> <harness>:6:8",
        "3:8",
    );
    expect_dup(
        "two associated functions",
        M"(struct X { pub v: i32 }
extend X { fn mk() X { return X { v: 1 }; } }
extend X { fn mk() X { return X { v: 2 }; } }
fn main() i32 { return X::mk().v; }
)",
        "error: duplicate definition of 'mk' for 'X'\n--> <harness>:3:15",
        "2:15",
    );
    expect_dup(
        "two constants",
        M"(struct X { pub v: i32 }
extend X {
    const K: i32 = 1;
    const K: i32 = 2;
}
fn main() i32 { return X::K; }
)",
        "error: duplicate definition of 'K' for 'X'\n--> <harness>:4:11",
        "3:11",
    );
    expect_dup(
        "a function and a constant",
        M"(struct X { pub v: i32 }
extend X {
    fn K() i32 { return 1; }
}
extend X {
    const K: i32 = 2;
}
fn main() i32 { return X::K(); }
)",
        "error: duplicate definition of 'K' for 'X'\n--> <harness>:6:11",
        "3:8",
    );
    expect_dup(
        "an alias of the type",
        M"(struct X { pub v: i32 }
type A = X;
extend X { fn f(self: &X) i32 { return 1; } }
extend A { fn f(self: &A) i32 { return 2; } }
fn main() i32 { let x = X { v: 1 }; return x.f(); }
)",
        "error: duplicate definition of 'f' for 'A'\n--> <harness>:4:15",
        "3:15",
    );
    expect_dup(
        "a generic extend and a specialized one",
        M"(struct P<T> { pub a: T }
extend<T> P<T> { fn get(self: &Self) i32 { return 1; } }
extend P<u8> { fn get(self: &Self) i32 { return 2; } }
fn main() i32 { let p = P::<u8> { a: 1 }; return p.get(); }
)",
        "error: duplicate definition of 'get' for 'P<u8>'\n--> <harness>:3:19",
        "2:21",
    );
    expect_dup(
        "two forms with a common value",
        M"(struct F<const M: u64> { pub x: u64 }
extend<const N: u64> F<{2 * N}> { fn w(self: &Self) u64 { return N; } }
extend<const N: u64> F<{3 * N + 1}> { fn w(self: &Self) u64 { return N; } }
fn main() i32 { let f = F::<4> { x: 0 }; return f.w() as i32; }
)",
        "error: duplicate definition of 'w' for 'F<{3 * N + 1}>'\n--> <harness>:3:42",
        "2:38",
    );
    expect_dup(
        "a form and a constant it solves",
        M"(struct F<const M: u64> { pub x: u64 }
extend<const N: u64> F<{N + 3}> { fn v(self: &Self) u64 { return N; } }
extend F<10> { fn v(self: &Self) u64 { return 1; } }
)",
        "error: duplicate definition of 'v' for 'F<10>'\n--> <harness>:3:19",
        "2:38",
    );
    expect_dup(
        "partly fixed targets that meet",
        M"(struct Q<A, B> { pub a: A, pub b: B }
extend<A> Q<A, u8> { fn m(self: &Self) i32 { return 1; } }
extend<B> Q<i32, B> { fn m(self: &Self) i32 { return 2; } }
)",
        "error: duplicate definition of 'm' for 'Q<i32, B>'\n--> <harness>:3:26",
        "2:25",
    );
}

fn duplicate_associated_items(b: &mut h::ExitBatch) {
    b.add(
        "disjoint extends and a conformance each define the name",
        M"(struct P<T> { pub a: T }
extend P<u8> { fn get(self: &Self) i32 { return 1; } pub const K: i32 = 10; }
extend P<i32> { fn get(self: &Self) i32 { return 2; } pub const K: i64 = 20; }
struct F<const M: u64> { pub x: u64 }
extend<const N: u64> F<{2 * N}> { fn w(self: &Self) u64 { return N; } }
extend<const N: u64> F<{2 * N + 1}> { fn w(self: &Self) u64 { return N + 100; } }
extend<const N: u8> F<{2 * N}> { fn z(self: &Self) u64 { return 1; } }
extend<const N: u64> F<{2 * N + 512}> { fn z(self: &Self) u64 { return 2; } }
struct Q<A, B> { pub a: A, pub b: B }
extend<A> Q<A, u8> { fn m(self: &Self) i32 { return 1; } }
extend<B> Q<B, i32> { fn m(self: &Self) i32 { return 2; } }
interface I { fn get(self: &Self) i32; }
extend P<u8> as I { fn get(self: &Self) i32 { return 3; } }
fn main() i32 {
    let a = P::<u8> { a: 1 };
    let b = P::<i32> { a: 1 };
    let f8 = F::<8> { x: 0 };
    let f9 = F::<9> { x: 0 };
    let f600 = F::<600> { x: 0 };
    let q1 = Q::<i64, u8> { a: 1, b: 2 };
    let q2 = Q::<i64, i32> { a: 1, b: 2 };
    let i: &dyn I = &a;
    let k: i64 = P::K;
    if b.get() != 2 || i.get() != 3 || P::<u8>::K != 10 || P::<i32>::K != 20 || k != 20 {
        return 1;
    }
    if f8.w() != 4 || f9.w() != 104 || f8.z() != 1 || f600.z() != 2 || q1.m() != 1 || q2.m() != 2 {
        return 2;
    }
    return 0;
}
)",
        0,
    );
}

// A call through a bound or a dyn value runs the conformance's own method, not a same-named method
// of another extend, at run time and at compile time alike.
fn conformance_method_beside_a_plain_one(b: &mut h::ExitBatch) {
    b.add(
        "the conformance's method",
        M"(struct P { pub a: i32 }
extend P { const fn get(self: &Self) i32 { return 1; } }
interface I { fn get(self: &Self) i32; }
extend P as I { const fn get(self: &Self) i32 { return 3; } }
const fn use_i<T: I>(t: &T) i32 { return t.get(); }
const C: i32 = use_i(&P { a: 1 });
static_assert(C == 3, "the conformance's method at compile time");
fn main() i32 {
    let a = P { a: 1 };
    let d: &dyn I = &a;
    return use_i(&a) + d.get() + C;
}
)",
        9,
    );
}

// A method call takes a turbofish as a path does (`x.m::<T>(..)`, `X::m::<T>(&x, ..)`): its type-level
// arguments bind the method's leading generic parameters (lifetimes bind none) for overload selection,
// inference, bounds, compile-time evaluation and emission, through every receiver form. A turbofish may
// not name more arguments than the function declares, and a field, a function pointer or a closure
// takes none.
fn method_call_turbofish(b: &mut h::ExitBatch) {
    b.add(
        "a turbofished method call",
        M"(struct X { pub v: i32 }
extend X {
    fn gen<T>(self: &X, t: T) T { return t; }
    fn two<A, B>(self: &X, a: A, b: B) B { return b; }
    fn next(self: &X) X { return X { v: self.v + 1 }; }
    fn bump<T: Copy>(self: &mut X, t: T) T { self.v += 1; return t; }
    fn own(self: &X) u16 { return self.gen::<u16>(7); }
    const fn scale<const K: u32>(self: &X, n: u32) u32 { return n * K; }
    fn lt<'a, T: Copy>(self: &X, r: &'a T) T { return *r; }
}
struct W<T> { pub v: T }
extend<T: Copy> W<T> { fn pair<U: Copy>(self: &W<T>, u: U) U { return u; } }
struct K { pub z: i32 }
extend K { fn pick<T>(self: &K, t: T) i32 { return 1; } }
interface P { fn pick(self: &Self, b: bool) i32; }
extend K as P { fn pick(self: &K, b: bool) i32 { return 2; } }
fn make() X { return X { v: 10 }; }
fn through<T: Copy>(x: &X, t: T) T { return x.gen::<T>(t); }
const S: u32 = X { v: 0 }.scale::<3>(5);
fn main() i32 {
    let x = X { v: 1 };
    let bx = Box::new(X { v: 2 });
    let r = &x;
    let a = x.gen::<u8>(255);
    let b: u16 = x.two::<u8>(1, 2);
    let c = bx.gen::<i64>(40000000000);
    let d = r.next().next().gen::<i16>(-6);
    let e = make().gen::<u32>(5);
    let mut m = X { v: 0 };
    let f = m.bump::<u64>(11);
    let w = W::<u8> { v: 9 };
    let g = w.pair::<i8>(-1);
    let k = K { z: 0 };
    let n: i64 = 5;
    if sizeof(a) != 1 || sizeof(b) != 2 || sizeof(d) != 2 || sizeof(g) != 1 || a != 255 || b != 2 || c != 40000000000 {
        return 1;
    }
    if d != -6 || e != 5 || f != 11 || m.v != 1 || x.own() != 7 || through::<u8>(&x, 9) != 9 || g != -1 {
        return 2;
    }
    if k.pick::<bool>(true) != 1 || S != 15 || x.lt::<'static, i64>(&n) != 5 || X::lt::<'static, i64>(&x, &n) != 5 {
        return 3;
    }
    return 0;
}
)",
        0,
    );
    const PRE: str = M"(struct X { pub v: i32, pub f: fn(i32) i32 }
fn inc(a: i32) i32 { return a + 1; }
extend X {
    fn gen<T>(self: &X, t: T) T { return t; }
    fn plain(self: &X) i32 { return self.v; }
    fn show<T: Format>(self: &X, t: T) i32 { return 1; }
}
fn id<T>(x: T) T { return x; }
struct NoFmt { pub a: i32 }
interface I { fn get(self: &Self) i32; }
)";
    expect_one_err(
        "a method turbofish too long",
        format("{}fn main() i32 {{ let x = X {{ v: 1, f: inc }}; return x.gen::<u8, i32>(3) as i32; }}\n", PRE).as_str(),
        "error: 'gen' takes 1 generic argument but 2 were supplied\n--> <harness>:11:64",
    );
    expect_one_err(
        "a turbofish on a method without generics",
        format("{}fn main() i32 {{ let x = X {{ v: 1, f: inc }}; return x.plain::<u8>(); }}\n", PRE).as_str(),
        "error: 'plain' takes 0 generic arguments but 1 was supplied\n--> <harness>:11:62",
    );
    expect_one_err(
        "a path turbofish too long",
        format("{}fn main() i32 {{ let x = X {{ v: 1, f: inc }}; return X::gen::<u8, i32>(&x, 3) as i32; }}\n", PRE).as_str(),
        "error: 'gen' takes 1 generic argument but 2 were supplied\n--> <harness>:11:65",
    );
    expect_one_err(
        "a function turbofish too long",
        format("{}fn main() i32 {{ return id::<u8, u8>(3) as i32; }}\n", PRE).as_str(),
        "error: 'id' takes 1 generic argument but 2 were supplied\n--> <harness>:11:33",
    );
    expect_one_err(
        "a function value turbofish too long",
        format("{}fn main() i32 {{ let g = id::<i32, u8>; return 0; }}\n", PRE).as_str(),
        "error: 'id' takes 1 generic argument but 2 were supplied\n--> <harness>:11:35",
    );
    expect_one_err(
        "a dyn method takes none",
        format("{}fn f(d: &dyn I) i32 {{ return d.get::<u8>(); }}\n", PRE).as_str(),
        "error: 'get' takes 0 generic arguments but 1 was supplied\n--> <harness>:11:38",
    );
    expect_one_err(
        "a field",
        format("{}fn main() i32 {{ let x = X {{ v: 1, f: inc }}; return x.v::<u8>; }}\n", PRE).as_str(),
        "error: field 'v' takes no generic arguments\n--> <harness>:11:58",
    );
    expect_one_err(
        "a function pointer field",
        format("{}fn main() i32 {{ let x = X {{ v: 1, f: inc }}; return x.f::<u8>(2); }}\n", PRE).as_str(),
        "error: field 'f' takes no generic arguments\n--> <harness>:11:58",
    );
    expect_one_err(
        "a function pointer",
        format("{}fn main() i32 {{ let g: fn(i32) i32 = inc; return g::<u8>(2); }}\n", PRE).as_str(),
        "error: a function pointer takes no generic arguments\n--> <harness>:11:54",
    );
    expect_one_err(
        "a closure",
        format("{}fn main() i32 {{ let c = |a: i32| a + 1; return c::<u8>(2); }}\n", PRE).as_str(),
        "error: a closure takes no generic arguments\n--> <harness>:11:52",
    );
    expect_one_err(
        "a turbofished argument outside a bound",
        format("{}fn main() i32 {{ let x = X {{ v: 1, f: inc }}; return x.show::<NoFmt>(NoFmt {{ a: 1 }}); }}\n", PRE).as_str(),
        "error: type 'NoFmt' does not satisfy bound 'Format'\n--> <harness>:11:52",
    );
    expect_one_err(
        "a literal outside the turbofished type",
        format("{}fn main() i32 {{ let x = X {{ v: 1, f: inc }}; return x.gen::<u8>(300) as i32; }}\n", PRE).as_str(),
        "error: integer literal is out of range for 'u8'\n--> <harness>:11:64",
    );
    expect_one_err(
        "an extend bound the receiver misses",
        M"(struct W<T> { pub v: T }
extend<T: Copy> W<T> { fn g<U>(self: &W<T>, u: U) i32 { return 2; } }
fn main() i32 { let w = W::<String> { v: String::new() }; return w.g::<u8>(1); }
)",
        "error: cannot call 'W<String<Global>>::g': unsatisfied interface bounds\n--> <harness>:3:66",
    );
}

// A path through a generic type written without arguments (`W::f()`) chooses among the methods its
// extends define as a method call does: each candidate's extend parameters take the call's evidence
// (its arguments, then the expected result), and the chosen method's extend binds from it. Candidates
// that fit equally are ambiguous, an inherited default names no instance, and a constant several
// extends define needs the arguments or an expected type that only one has.
fn generic_type_path_selection(b: &mut h::ExitBatch) {
    b.add(
        "the arguments and the expected result choose",
        M"(struct W<T> { pub v: T }
extend W<u8> { fn mk() Self { return W { v: 8 }; } fn f(x: u8) i32 { return 1; } }
extend W<i32> { fn mk() Self { return W { v: 32 }; } fn f(x: i32) i32 { return 2; } }
struct V<A, B> { pub a: A, pub b: B }
extend<T> V<T, bool> { fn h(x: T) V<T, bool> { return V { a: x, b: true }; } }
extend<T> V<T, u16> { fn h(x: T, y: u16) V<T, u16> { return V { a: x, b: y }; } }
fn main() i32 {
    let a: W<i32> = W::mk();
    let b: W<u8> = W::mk();
    let d = V::h(7i64);
    let e = V::h(7i64, 9u16);
    if a.v != 32 || b.v != 8 || W::f(1u8) != 1 || W::f(-1) != 2 || !d.b || e.b != 9 || d.a != 7 {
        return 1;
    }
    return 0;
}
)",
        0,
    );
    expect_one_err(
        "no evidence",
        M"(struct W<T> { pub v: T }
extend W<u8> { fn mk() Self { return W { v: 8 }; } }
extend W<i32> { fn mk() Self { return W { v: 32 }; } }
fn main() i32 { let w = W::mk(); return 0; }
)",
        "error: ambiguous call: two candidates for 'mk' fit equally well\n--> <harness>:4:28",
    );
    expect_one_err(
        "arguments that fit both",
        M"(struct V<A, B> { pub a: A, pub b: B }
extend<T> V<T, u8> { fn g(x: T) i32 { return 1; } }
extend<T> V<T, i32> { fn g(x: T) i32 { return 2; } }
fn main() i32 { return V::g(5); }
)",
        "error: ambiguous call: two candidates for 'g' fit equally well\n--> <harness>:4:27",
    );
    expect_one_err(
        "an inherited default",
        M"(interface D { fn f() i64 { return 0; } }
struct W<T> { pub v: T }
extend W<u8> { fn f() i32 { return 1; } }
extend W<i32> { fn f() i32 { return 2; } }
extend W<bool> as D {}
fn main() i32 { let x: i64 = W::f(); return 0; }
)",
        "error: cannot infer the generic argument 'T' for this call; add an explicit argument\n--> <harness>:6:30",
    );
    expect_one_err(
        "a constant of several extends",
        M"(struct W<T> { pub v: T }
extend W<u8> { pub const K: i32 = 8; }
extend W<i32> { pub const K: i32 = 32; }
fn main() i32 { return W::K; }
)",
        "error: cannot infer the generic arguments of associated constant 'K'; give explicit type arguments\n--> <harness>:4:27",
    );
}

// `Self` in an extend of an instance of another module's generic type (`extend Option<i32>`) is that
// instance, as it is for a type of the extend's own module.
fn self_of_a_foreign_specialized_extend(b: &mut h::ExitBatch) {
    b.add(
        "Self is the instance",
        M"(extend Option<i32> {
    fn twice(self: &Self) i32 {
        return switch self {
            Some(v) => *v * 2,
            None => 0,
        };
    }
}
fn main() i32 {
    let o = Option::<i32>::Some(4);
    return o.twice();
}
)",
        8,
    );
}

// An implementation matches a generic interface method by position: the same number and kinds of
// generic parameters, equal bounds (inline or in `where`, in any order) once renamed, and the
// signature read with the interface method's parameters as the implementation's.
@test
fn generic_interface_method_signatures() {
    const HEAD: str = "interface Num { fn get(self: &Self) i64; }\ninterface I<A> {\n    fn a<U: Num>(self: &Self, x: A) U;\n    fn b<U: Num + Copy, V>(self: &Self, u: U, v: V) A;\n    fn e<U>(self: &Self, u: U) i32 where U: Num;\n    fn d<const N: u64>(self: &Self) u64;\n}\nstruct C { pub k: i32 }\n";
    h::expect_ok(
        "renamed parameters, reordered and moved bounds",
        format(
            "{}extend C as I<bool> {{\n    fn a<W: Num>(self: &Self, x: bool) W {{ return self.a::<W>(x); }}\n    fn b<U: Copy + Num, V>(self: &Self, u: U, v: V) bool {{ return true; }}\n    fn e<U: Num>(self: &Self, u: U) i32 {{ return 0; }}\n    fn d<const M: u64>(self: &Self) u64 {{ return M; }}\n}}\n",
            HEAD,
        ).as_str(),
    );
    h::expect_err_msg(
        "an extra bound",
        format(
            "{}extend C as I<bool> {{\n    fn a<U: Num + Copy>(self: &Self, x: bool) U {{ return self.a::<U>(x); }}\n    fn b<U: Num + Copy, V>(self: &Self, u: U, v: V) bool {{ return true; }}\n    fn e<U: Num>(self: &Self, u: U) i32 {{ return 0; }}\n    fn d<const N: u64>(self: &Self) u64 {{ return N; }}\n}}\n",
            HEAD,
        ).as_str(),
        "error: method 'a' does not match interface signature\n--> <harness>:10:5",
    );
    h::expect_err_msg(
        "another parameter count",
        format(
            "{}extend C as I<bool> {{\n    fn a<U: Num>(self: &Self, x: bool) U {{ return self.a::<U>(x); }}\n    fn b<U: Num + Copy>(self: &Self, u: U, v: U) bool {{ return true; }}\n    fn e<U: Num>(self: &Self, u: U) i32 {{ return 0; }}\n    fn d<const N: u64>(self: &Self) u64 {{ return N; }}\n}}\n",
            HEAD,
        ).as_str(),
        "error: method 'b' does not match interface signature\n--> <harness>:11:5",
    );
    h::expect_err_msg(
        "a const parameter of another type",
        format(
            "{}extend C as I<bool> {{\n    fn a<U: Num>(self: &Self, x: bool) U {{ return self.a::<U>(x); }}\n    fn b<U: Num + Copy, V>(self: &Self, u: U, v: V) bool {{ return true; }}\n    fn e<U: Num>(self: &Self, u: U) i32 {{ return 0; }}\n    fn d<const N: u32>(self: &Self) u64 {{ return 0; }}\n}}\n",
            HEAD,
        ).as_str(),
        "error: method 'd' does not match interface signature\n--> <harness>:13:5",
    );
    h::expect_err_msg(
        "a parameter written as the interface's argument",
        format(
            "{}extend C as I<bool> {{\n    fn a<U: Num>(self: &Self, x: bool) bool {{ return x; }}\n    fn b<U: Num + Copy, V>(self: &Self, u: U, v: V) bool {{ return true; }}\n    fn e<U: Num>(self: &Self, u: U) i32 {{ return 0; }}\n    fn d<const N: u64>(self: &Self) u64 {{ return N; }}\n}}\n",
            HEAD,
        ).as_str(),
        "error: method 'a' does not match interface signature\n--> <harness>:10:5",
    );
}

// A call through a bound takes the interface method's turbofish and checks its length; a generic
// method keeps its interface from `dyn`.
@test
fn generic_interface_method_calls() {
    const HEAD: str = "interface Num { fn of(v: i32) Self; }\nstruct B { pub v: i32 }\nextend B as Num { fn of(v: i32) B { return B { v: v }; } }\ninterface Conv { fn conv<U: Num>(self: &Self, n: i32) U; }\nstruct C { pub k: i32 }\nextend C as Conv { fn conv<U: Num>(self: &Self, n: i32) U { return U::of(n); } }\n";
    h::expect_ok(
        "method, path and inferred calls through a bound",
        format(
            "{}fn f<T: Conv>(t: &T) i32 {{ let x: B = t.conv(1); return t.conv::<B>(2).v + T::conv::<B>(t, 3).v + x.v; }}\n",
            HEAD,
        ).as_str(),
    );
    h::expect_err_msg(
        "a turbofish longer than the interface method's",
        format("{}fn f<T: Conv>(t: &T) i32 {{ return T::conv::<B, B>(t, 3).v; }}\n", HEAD).as_str(),
        "error: 'conv' takes 1 generic argument but 2 were supplied\n--> <harness>:7:48",
    );
    h::expect_err_msg(
        "a generic method is not dyn-compatible",
        format("{}fn main() i32 {{ let c = C {{ k: 1 }}; let d: &dyn Conv = &c; return 0; }}\n", HEAD).as_str(),
        "error: interface 'Conv' is not dyn-compatible: a method has its own generic parameters",
    );
}

// A struct, enum or alias named with more type arguments than it declares, or fewer than its
// parameters without a default, is an error in every type and expression position.
@test
fn aggregate_generic_argument_counts() {
    const HEAD: str = "struct P<T> { pub v: T }\nstruct D<A, B = i32> { pub a: A, pub b: B }\nenum E<T> { X(T), Y }\ntype AL<T> = P<T>;\n";
    h::expect_err_msg(
        "a struct in a parameter",
        format("{}fn f(p: P<i32, u8>) {{}}\n", HEAD).as_str(),
        "error: 'P' takes 1 generic argument but 2 were supplied\n--> <harness>:5:16",
    );
    h::expect_err_msg(
        "a struct without its argument",
        format("{}fn f(p: P) {{}}\n", HEAD).as_str(),
        "error: 'P' takes 1 generic argument but 0 were supplied\n--> <harness>:5:9",
    );
    h::expect_err_msg(
        "a struct literal's turbofish",
        format("{}fn main() i32 {{ let p = P::<i32, u8> {{ v: 1 }}; return p.v; }}\n", HEAD).as_str(),
        "error: 'P' takes 1 generic argument but 2 were supplied\n--> <harness>:5:34",
    );
    h::expect_err_msg(
        "a let annotation",
        format("{}fn main() i32 {{ let q: P<i32, u8> = P {{ v: 2 }}; return q.v; }}\n", HEAD).as_str(),
        "error: 'P' takes 1 generic argument but 2 were supplied\n--> <harness>:5:31",
    );
    h::expect_err_msg(
        "a default leaves at most",
        format("{}fn f(d: D<i32, i32, i32>) {{}}\n", HEAD).as_str(),
        "error: 'D' takes at most 2 generic arguments but 3 were supplied\n--> <harness>:5:21",
    );
    h::expect_err_msg(
        "a default needs at least",
        format("{}fn f(d: D) {{}}\n", HEAD).as_str(),
        "error: 'D' takes at least 1 generic argument but 0 were supplied\n--> <harness>:5:9",
    );
    h::expect_err_msg(
        "an enum variant path",
        format("{}fn main() i32 {{ let e = E::<i32, u8>::Y; return 0; }}\n", HEAD).as_str(),
        "error: 'E' takes 1 generic argument but 2 were supplied\n--> <harness>:5:34",
    );
    h::expect_err_msg(
        "an alias in an expression",
        format("{}fn main() i32 {{ let a = AL::<i32, u8> {{ v: 1 }}; return a.v; }}\n", HEAD).as_str(),
        "error: 'AL' takes 1 generic argument but 2 were supplied\n--> <harness>:5:35",
    );
    h::expect_err_msg(
        "a value for a type parameter",
        format("{}fn f(p: P<5>) {{}}\n", HEAD).as_str(),
        "error: expected a type for generic parameter 'T', found a constant\n--> <harness>:5:11",
    );
    h::expect_ok(
        "a default fills the rest; a literal infers a bare name",
        format(
            "{}fn f(d: D<u8>) i32 {{ return d.b; }}\nfn main() i32 {{ let p = P {{ v: 1 }}; return p.v + f(D::<u8> {{ a: 1, b: 2 }}); }}\n",
            HEAD,
        ).as_str(),
    );
}

// Every ambiguity note names its candidate with its source location.
@test
fn ambiguity_notes_name_locations() {
    h::expect_err_msg(
        "two methods of one name",
        "interface A { fn m(self: &Self) i32; }\ninterface B { fn m(self: &Self) i32; }\nstruct V { pub a: i32 }\nextend V as A { fn m(self: &V) i32 { return 1; } }\nextend V as B { fn m(self: &V) i32 { return 2; } }\nfn main() i32 { let v = V { a: 1 }; return v.m(); }\n",
        "  = note: the first candidate is declared here\n--> <harness>:4:17\n  |\n  |                 ^^^^^^^^^^^^^^^^^^\n  = note: the second candidate is declared here\n--> <harness>:5:17",
    );
    h::expect_err_msg(
        "one default under two conformances",
        "interface Mk<A> {\n    fn make(self: &Self, a: A) i32;\n    fn make2(self: &Self, a: A, b: A) i32 { return self.make(a) + self.make(b); }\n}\nstruct K { pub base: i32 }\nextend K as Mk<i64> { fn make(self: &Self, a: i64) i32 { return 1; } }\nextend K as Mk<u64> { fn make(self: &Self, a: u64) i32 { return 2; } }\nfn main() i32 { let k = K { base: 1 }; return k.make2(1, 2); }\n",
        "  = note: the first candidate conformance is declared here\n--> <harness>:6:1",
    );
    h::expect_err_msg(
        "several bounds of a parameter",
        "interface Conv<X> { fn conv(self: &Self) X; }\nfn h<U: Conv<i32> + Conv<bool>>(u: &U) i32 { let d = u.conv(); return 0; }\n",
        "  = note: the bounds are declared here\n--> <harness>:2:6",
    );
    h::expect_err_msg(
        "several conformances infer no argument",
        "interface I<A> { fn put(self: &Self) A; }\nfn f<T: I<A>, A>(t: T) i32 { return 0; }\nstruct P { pub a: i32 }\nextend P as I<i32> { fn put(self: &Self) i32 { return 1; } }\nextend P as I<i64> { fn put(self: &Self) i64 { return 1; } }\nfn m() i32 { let p = P { a: 1 }; return f(p); }\n",
        "  = note: a conformance is declared here\n--> <harness>:4:1",
    );
    h::expect_err_msg(
        "several bounds declare an associated type",
        "interface Ad<R> { type Output; fn add(self: &Self, r: R) Self::Output; }\nfn k<T: Ad<i32> + Ad<bool>>(t: &T) i32 { let x: T::Output = t.add(1); return 0; }\n",
        "  = note: the bounds are declared here\n--> <harness>:2:6",
    );
}

// A const-generic argument naming an associated constant that disjoint extends of a generic type
// each define: the parameter's type or the written instance chooses, else the candidates are named.
@test
fn const_argument_from_disjoint_extends() {
    const HEAD: str = "struct W<T> { pub v: T }\nextend W<u8> { pub const K: u64 = 3; }\nextend W<i32> { pub const K: u64 = 5; }\nstruct F<const N: u64> { pub x: i32 }\n";
    h::expect_err_msg(
        "no type chooses",
        format("{}fn main() i32 {{ let a = F::<W::K> {{ x: 1 }}; return a.x; }}\n", HEAD).as_str(),
        "error: cannot infer the generic arguments of associated constant 'K'; give explicit type arguments\n--> <harness>:5:32\n  |\n  |                                ^\n  = note: a candidate is declared here\n--> <harness>:2:20",
    );
    h::expect_err_msg(
        "no extend applies to the instance",
        format("{}fn main() i32 {{ let a = F::<{{W::<i64>::K}}> {{ x: 1 }}; return a.x; }}\n", HEAD).as_str(),
        "error: no associated constant 'K' on 'W::<i64>'\n--> <harness>:5:40",
    );
    h::expect_err_msg(
        "an expression names the candidates",
        format("{}fn main() i32 {{ let c: u64 = W::K; return 0; }}\n", HEAD).as_str(),
        "error: cannot infer the generic arguments of associated constant 'K'; give explicit type arguments\n--> <harness>:5:33\n  |\n  |                                 ^\n  = note: a candidate is declared here\n--> <harness>:2:20",
    );
}

// A run-time value as a const generic argument is an error, not a crash.
@test
fn a_runtime_value_is_no_const_argument() {
    h::expect_err_msg(
        "a parameter as a const argument",
        "struct W<const K: usize> { pub x: u8 }\nfn g(n: usize) u8 { let w = W::<n> { x: 1 }; return w.x; }\nfn main() i32 { return 0; }\n",
        "const generic argument must be a constant integer",
    );
    h::expect_err_msg(
        "a loop variable",
        "struct W<const K: usize> { pub x: u8 }\nfn g() u8 { for i in 0..4usize { let w = W::<i> { x: 1 }; } return 0; }\nfn main() i32 { return 0; }\n",
        "const generic argument must be a constant integer",
    );
    h::expect_err_msg(
        "a function",
        "struct W<const K: usize> { pub x: u8 }\nfn h() {}\nfn g() u8 { let w = W::<h> { x: 1 }; return w.x; }\nfn main() i32 { return 0; }\n",
        "const generic argument must be a constant integer",
    );
    h::expect_err_msg(
        "a local in a type",
        "struct W<const K: usize> { pub x: u8 }\nfn g() u8 { let k: usize = 2; let w: W<k> = W::<2> { x: 1 }; return w.x; }\nfn main() i32 { return 0; }\n",
        "const generic argument must be a constant integer",
    );
}

// An array literal argument takes its element type from the turbofish's arguments.
@test
fn a_turbofish_types_an_array_literal_argument() {
    h::expect_ok(
        "explicit arguments",
        "fn id<T: Copy, const N: usize>(a: [T; N]) [T; N] { return a; }\nfn main() i32 { let x: [i8; 4] = id::<i8, 4>([1, 2, 3, 4]); return x[0] as i32; }\n",
    );
}

// C compares arrays by address: `==` on arrays is an error, not a pointer comparison.
@test
fn arrays_have_no_equality() {
    h::expect_err_msg(
        "array equality",
        "fn main() i32 { let c: [i32; 2] = [1, 2]; let d = [1, 2]; if c == d { return 1; } return 0; }\n",
        "`[i32; 2]` does not implement `Eq`; compare elements",
    );
    h::expect_err_msg(
        "a float index literal",
        "fn f(s: []i32) i32 { return s[1.5]; }\nfn main() i32 { return 0; }\n",
        "expected 'usize', found 'f32'",
    );
}

// A static method's extend parameters take the expected result before an unpinned literal's default.
@test
fn an_associated_call_infers_from_the_expected_result() {
    h::expect_ok(
        "W::mk(7) as W<u8>",
        "struct W<T> { pub x: T }\nextend<T: Copy> W<T> {\n    pub fn mk(v: T) Self { return W::<T> { x: v }; }\n}\nfn main() i32 { let w: W<u8> = W::mk(7); let z = W::mk(7); return (w.x as i32) + z.x; }\n",
    );
    // A qualifier's arguments type an array literal argument.
    h::expect_ok(
        "W::<i8>::of([1, 2])",
        "struct W<T> { pub x: [T; 2] }\nextend<T: Copy> W<T> {\n    pub fn of(v: [T; 2]) Self { return W::<T> { x: v }; }\n}\nfn main() i32 { let w = W::<i8>::of([1, -2]); let v: [i8; 2] = w.x; return v[0] as i32; }\n",
    );
}

// A comparison of aggregates lowers to its `eq` or `cmp` call, so compile time evaluates it like run
// time; the soft-float formats, whose operations compare `UInt` values, fold with it.
fn struct_comparisons_fold_at_compile_time(b: &mut h::ExitBatch) {
    b.add(
        "struct comparisons fold through eq and cmp",
        "struct P {\n    pub x: i32,\n}\nextend P as Eq {\n    pub fn eq(self: &P, other: &P) bool {\n        return self.x == other.x;\n    }\n}\nextend P as Ord {\n    pub fn cmp(self: &P, other: &P) i32 {\n        return (self.x > other.x) as i32 - (self.x < other.x) as i32;\n    }\n}\nfn order(a: i32, b: i32) i32 {\n    let p = P { x: a };\n    let r = P { x: b };\n    return (p < r) as i32 + (p <= r) as i32 * 2 + (p > r) as i32 * 4 + (p >= r) as i32 * 8 + (p == r) as i32 * 16 + (p != r) as i32 * 32;\n}\nstatic_assert(order(1, 2) == 35 && order(2, 2) == 26 && order(3, 2) == 44);\nstatic_assert(UInt::<256>::from_u64(3) < UInt::<256>::from_u64(5) && UInt::<256>::max() == UInt::<256>::max());\nstatic_assert(f128::from_f64(1.5) * f128::from_f64(2.0) == f128::from_f64(3.0));\nfn main() i32 {\n    return order(1, 2) - 35 + order(2, 2) - 26 + order(3, 2) - 44;\n}\n",
        0,
    );
}

// `Type::<Args>::f(..)` whose function has parameters of its own names its receiver by the qualifier
// at compile time and in the emitted C, and a field typed by a const expression (`UInt<{1 + E + F}>`)
// grounds through the frame.
fn qualified_generic_calls_bind_the_qualifier(b: &mut h::ExitBatch) {
    b.add(
        "the qualifier binds the extend's parameters",
        "struct G<const E: usize, const F: usize> {\n    pub bits: UInt<{1 + E + F}>,\n}\nextend<const E: usize, const F: usize> G<E, F> {\n    fn conv<const E2: usize, const F2: usize>(v: &G<E2, F2>) usize {\n        return UInt::<{1 + E + F}>::bits() * 1000 + E * 10 + E2 + v.bits.shr(1).to_u64() as usize;\n    }\n}\nfn widths() usize {\n    let v = G::<11, 52> { bits: UInt::<64>::from_u64(6) };\n    return G::<13, 148>::conv(&v);\n}\nstatic_assert(widths() == 162144);\nfn main() i32 {\n    return (widths() - 162144) as i32;\n}\n",
        0,
    );
}

// A scalar union member written and another of its width read is the bits (`f64_bits`) at compile
// time; the mismatched-width error case lives in `const_eval_build_errors`.
fn scalar_union_members_reinterpret_at_compile_time_cases(b: &mut h::ExitBatch) {
    b.add(
        "same-width scalar members reinterpret",
        "static_assert(f64_bits(1.5) == 0x3FF8000000000000 && f64_from_bits(0x4008000000000000) == 3.0);\nstatic_assert(f32_bits(-2.0f32) == 0xC0000000 && f32_from_bits(0x40000000) == 2.0f32);\nfn main() i32 {\n    return (f64_bits(1.5) >> 48) as i32 - 0x3FF8;\n}\n",
        0,
    );
}

// A whole value written through `&mut self` (`*self = ..`) replaces the referent at compile time as at
// run time: the caller's binding sees it.
fn whole_value_writes_through_self_fold(b: &mut h::ExitBatch) {
    b.add(
        "a write through *self reaches the caller",
        "struct C {\n    pub v: u64,\n}\nextend C {\n    fn bump(self: &mut C, by: u64) {\n        *self = C { v: self.v + by };\n    }\n}\nextend<const W: usize> UInt<W> {\n    fn add_shift(self: &mut UInt<W>, low: &UInt<W>) {\n        *self = self.wrapping_add(low).shl(1);\n    }\n}\nfn whole(a: u64) u64 {\n    let mut c = C { v: a };\n    c.bump(10);\n    let mut x = UInt::<240>::one();\n    let y = UInt::<240>::from_u64(a);\n    x.add_shift(&y);\n    return c.v * 100 + x.limb(0);\n}\nstatic_assert(whole(5) == 1512);\nfn main() i32 {\n    return whole(5) as i32 - 1512;\n}\n",
        0,
    );
}

// A reference into a raw-pointer slot, made a pointer by an argument's coercion or by `as`, writes the
// place it points at: the stored scalar keeps the place's type, so a pointer view of it folds.
fn raw_pointer_writes_fold(b: &mut h::ExitBatch) {
    b.add(
        "writes through coerced pointers fold",
        "fn put(out: *mut i64) u64 {\n    unsafe *out = 3;\n    return 4;\n}\nfn coerced() u64 {\n    let mut e: i64 = 0;\n    let s = put(&mut e);\n    return s + e as u64;\n}\nfn cast() u64 {\n    let mut e: i64 = 0;\n    let r = &mut e;\n    let s = put(r as *mut i64);\n    return s + e as u64;\n}\nstatic_assert(coerced() == 7 && cast() == 7);\nstatic_assert(f128::from_f64(1.5) + f128::from_f64(2.0) == f128::from_f64(3.5));\nfn main() i32 {\n    return (coerced() + cast()) as i32 - 14;\n}\n",
        0,
    );
}

// The `index` parameter types the index expression, as a parameter types its argument: the arms of an
// `if` or a `switch` index take `usize`.
fn index_parameter_types_the_index(b: &mut h::ExitBatch) {
    b.add(
        "branchy index expressions",
        "fn pick(v: &Vector<u32>, s: []u32, c: bool) u32 {\n    let a = (*v)[if c { 1 } else { 0 }];\n    let x = s[switch 0 { _ => { 1 } }];\n    return a + x;\n}\nfn main() i32 {\n    let mut v = Vector::<u32>::new();\n    v.push(1);\n    v.push(2);\n    let s: []u32 = v[0..2];\n    return pick(&v, s, true) as i32 - 4;\n}\n",
        0,
    );
}

// Every borrow reads the place's current value: a `&mut` of a moved or uninitialized place is a use
// of it, so its holder cannot read or drop stale bytes. An index operand that moves the indexed
// value moves it while the outer access's `index_mut` call, evaluated first, borrows it.
@test
fn mut_borrow_requires_init() {
    h::expect_err_msg(
        "`&mut` of a moved value",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    let m = v;\n    let r = &mut v;\n    r.push(1);\n    return m.len() as i32;\n}\n",
        "use of moved value",
    );
    h::expect_err_msg(
        "`&mut` of an uninitialized value",
        "fn get(p: &mut bool) bool { return *p; }\nfn main() i32 {\n    let mut b: bool;\n    return get(&mut b) as i32;\n}\n",
        "use of possibly uninitialized value",
    );
    h::expect_err_msg(
        "an index operand moves the indexed vector",
        "fn main() i32 {\n    let mut row = Vector::<i32>::new();\n    row.push(42);\n    let mut arr = Vector::<Vector<i32>>::new();\n    arr.push(row);\n    let alias = &mut arr[0][switch 0 { _ => { let moved = arr; 0usize } }];\n    return *alias;\n}\n",
        "cannot move this value while it is borrowed",
    );
}

@test
fn struct_literal_duplicate_field() {
    h::expect_err_msg(
        "a field initialized twice",
        "struct P { pub a: i32, pub b: i32 }\nfn main() i32 {\n    let p = P { a: 1, b: 2, b: 3 };\n    return p.a + p.b;\n}\n",
        "field 'b' is initialized twice",
    );
}

// An omitted struct-literal field is zero-filled, so its type must have an all-zero value: scalars,
// raw pointers, payload-free enums with implicit discriminants, the prelude containers, and structs of
// such whose fields are visible. A reference, a function, a Box (private fields) or an enum with a
// payload is rejected.
@test
fn struct_literal_omitted_fields() {
    h::expect_ok(
        "zero-valid omitted fields",
        "enum K { A, B }\nstruct P { pub a: i32, pub p: *const u8, pub k: K, pub v: Vector<i32>, pub s: String, pub m: Map<u32, u32>, pub x: [u64; 4] }\nfn main() i32 {\n    let p = P { a: 1 };\n    return p.a + p.v.len() as i32;\n}\n",
    );
    h::expect_err_msg(
        "an omitted reference field",
        "struct P { pub a: i32, pub r: &'static i32 }\nfn main() i32 {\n    let p = P { a: 1 };\n    return *p.r;\n}\n",
        "missing field 'r'",
    );
    h::expect_err_msg(
        "an omitted function field",
        "struct P { pub a: i32, pub f: fn() i32 }\nfn main() i32 {\n    let p = P { a: 1 };\n    return (p.f)();\n}\n",
        "missing field 'f'",
    );
    h::expect_err_msg(
        "a Box built without its private fields",
        "fn main() i32 {\n    let b = Box::<i32> {};\n    return *b;\n}\n",
        "missing field 'ptr'",
    );
    h::expect_err_msg(
        "an omitted enum with a payload",
        "struct P { pub a: i32, pub q: Option<&'static i32> }\nfn main() i32 {\n    let p = P { a: 1 };\n    return p.a;\n}\n",
        "missing field 'q'",
    );
}

// A value read through a reference reaches its store whole: a `str<'b>` (no field names its lifetime)
// stored through a `&mut str<'a>` needs `'b: 'a`.
@test
fn store_of_a_view_through_a_reference() {
    h::expect_err_msg(
        "a str stored through a &mut str",
        "fn f<'a, 'b>(x: &mut str<'a>, y: &str<'b>) { *x = *y; }\nfn main() i32 {\n    return 0;\n}\n",
        "stored into caller-visible data",
    );
    h::expect_ok(
        "a str stored through a &mut str under 'b: 'a",
        "fn f<'a, 'b: 'a>(x: &mut str<'a>, y: &str<'b>) { *x = *y; }\nfn main() i32 {\n    let mut s = \"ab\";\n    let t = \"xyz\";\n    f(&mut s, &t);\n    return s.len() as i32 - 3;\n}\n",
    );
}

// A field read through a user Deref (`b.v` on a Box) borrows the referent: moving the Box while the
// field's borrow lives is rejected.
@test
fn deref_field_borrow_holds_owner() {
    h::expect_err_msg(
        "move of a Box under a field borrow",
        "struct P { pub v: i32 }\nfn drop_it(b: Box<P>) { let _ = b; }\nfn main() i32 {\n    let b = Box::<P>::new(P { v: 52 });\n    let x = &b.v;\n    drop_it(b);\n    return *x;\n}\n",
        "cannot move this value while it is borrowed",
    );
}

// A store through several `&mut` levels lands in the storage the last one reaches: directly
// (`**mm = v`), through a struct's `&mut` member, and through a callee storing into `**x`.
@test
fn deep_reference_stores() {
    h::expect_err_msg(
        "a store through `**mm`",
        "const K: i32 = 0;\nfn main() i32 {\n    let mut out: &i32 = &K;\n    let mut m = &mut out;\n    let mm = &mut m;\n    {\n        let b = Box::<i32>::new(52);\n        **mm = &*b;\n    }\n    return *out;\n}\n",
        "destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_err_msg(
        "a store through a member's `&mut` reached by `&mut`",
        "struct H<'a, 'b> { pub r: &'b mut &'a i32 }\nconst K: i32 = 0;\nfn main() i32 {\n    let mut out: &i32 = &K;\n    let mut h = H { r: &mut out };\n    let hr = &mut h;\n    {\n        let b = Box::<i32>::new(52);\n        *hr.r = &*b;\n    }\n    return *out;\n}\n",
        "destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_err_msg(
        "a callee storing into `**x`",
        "fn put<'a, 'b, 'c>(x: &'c mut &'b mut &'a i32, y: &'a i32) { **x = y; }\nconst K: i32 = 0;\nfn main() i32 {\n    let mut out: &i32 = &K;\n    let mut m = &mut out;\n    {\n        let b = Box::<i32>::new(52);\n        put(&mut m, &*b);\n    }\n    return *out;\n}\n",
        "destroyed at the end of this block while a reference to it is still stored",
    );
}

fn deep_reference_stores_cases(b: &mut h::ExitBatch) {
    b.add(
        "a deep store of a long enough borrow",
        "fn put<'a, 'b, 'c>(x: &'c mut &'b mut &'a i32, y: &'a i32) { **x = y; }\nconst K: i32 = 0;\nfn main() i32 {\n    let b = Box::<i32>::new(52);\n    let mut out: &i32 = &K;\n    let mut m = &mut out;\n    put(&mut m, &*b);\n    let mm = &mut m;\n    **mm = &*b;\n    return *out - 52;\n}\n",
        0,
    );
}

const INTERFACE_CALL_STORES_DECLS: str = "interface Put<'a> { fn put(self: &mut Self, x: &'a i32); fn get(self: &Self) i32; }\nstruct H<'a> { pub r: &'a i32 }\nextend<'a> H<'a> as Put<'a> {\n    pub fn put(self: &mut Self, x: &'a i32) { self.r = x; }\n    pub fn get(self: &Self) i32 { return *self.r; }\n}\nconst K: i32 = 0;\n";

// A conformance may store an interface's lifetime and type parameters in `Self`: a call through
// `dyn` or a generic bound stores the arguments those parameters type into the receiver, as the
// direct call does. A generic body storing through its bound stays legal.
@test
fn interface_call_stores() {
    let mut s1 = String::from_str(INTERFACE_CALL_STORES_DECLS);
    s1.push_str(
        "fn main() i32 {\n    let mut h = H { r: &K };\n    {\n        let d: &mut dyn Put = &mut h;\n        let b = Box::<i32>::new(52);\n        d.put(&*b);\n    }\n    return h.get();\n}\n",
    );
    h::expect_err_msg("a store through `&mut dyn`", &s1, "destroyed at the end of this block");
    let mut s2 = String::from_str(INTERFACE_CALL_STORES_DECLS);
    s2.push_str(
        "fn call<'a, T: Put<'a>>(t: &mut T, x: &'a i32) { t.put(x); }\nfn main() i32 {\n    let mut h = H { r: &K };\n    {\n        let b = Box::<i32>::new(52);\n        call(&mut h, &*b);\n    }\n    return h.get();\n}\n",
    );
    h::expect_err_msg("a store through a generic bound", &s2, "destroyed at the end of this block");
    h::expect_err_msg(
        "a store through `&mut dyn Put<&i32>`",
        "interface Put<X> { fn put(self: &mut Self, x: X); fn get(self: &Self) i32; }\nstruct H<'a> { pub r: &'a i32 }\nextend<'a> H<'a> as Put<&'a i32> {\n    pub fn put(self: &mut Self, x: &'a i32) { self.r = x; }\n    pub fn get(self: &Self) i32 { return *self.r; }\n}\nconst K: i32 = 0;\nfn main() i32 {\n    let mut h = H { r: &K };\n    {\n        let d: &mut dyn Put<&i32> = &mut h;\n        let b = Box::<i32>::new(52);\n        d.put(&*b);\n    }\n    return h.get();\n}\n",
        "destroyed at the end of this block",
    );
}

fn interface_call_stores_cases(b: &mut h::ExitBatch) {
    let mut s3 = String::from_str(INTERFACE_CALL_STORES_DECLS);
    s3.push_str(
        "fn call<'a, T: Put<'a>>(t: &mut T, x: &'a i32) { t.put(x); }\nfn main() i32 {\n    let b = Box::<i32>::new(52);\n    let mut h = H { r: &K };\n    call(&mut h, &*b);\n    let d: &mut dyn Put = &mut h;\n    d.put(&*b);\n    return h.get() - 52;\n}\n",
    );
    b.add("stores of long enough borrows", &s3, 0);
}

// An owned `dyn I` in a signature is `dyn I + 'static`: a `Box<dyn ..>` returned or passed on holds
// only `'static` borrows, and a `'static` bound (`launch`) rejects one holding a local borrow. Inside
// one function a boxed closure may still borrow a local.
@test
fn owned_dyn_is_static_at_boundaries() {
    h::expect_err_msg(
        "a returned boxed closure borrowing a parameter",
        "fn yikes(x: &Box<i32>) Box<dyn fn() i32> {\n    return Box::new(|| **x);\n}\nfn main() i32 {\n    let t = Box::<i32>::new(52);\n    let c = yikes(&t);\n    return c() - 52;\n}\n",
        "the returned value's lifetime is not declared to outlive the return type's lifetime",
    );
    h::expect_err_msg(
        "a returned interface object borrowing a parameter",
        "interface Get { fn get(self: &Self) i32; }\nstruct Ref<'a> { pub r: &'a Box<i32> }\nextend<'a> Ref<'a> as Get { fn get(self: &Self) i32 { return **self.r; } }\nfn mk(x: &Box<i32>) Box<dyn Get> {\n    return Box::new(Ref { r: x });\n}\nfn main() i32 {\n    let t = Box::<i32>::new(52);\n    let c = mk(&t);\n    return c.get() - 52;\n}\n",
        "the returned value's lifetime is not declared to outlive the return type's lifetime",
    );
    h::expect_err_msg(
        "a 'static bound on a value holding a borrowing interface object",
        "interface Show { fn show(self: &Self) i32; }\nstruct H<'a> { pub r: &'a i32 }\nextend<'a> H<'a> as Show { fn show(self: &Self) i32 { return *self.r; } }\nfn keep<F: fn() i32 + 'static>(f: F) i32 { return f(); }\nfn main() i32 {\n    let b = Box::<i32>::new(52);\n    let d: Box<dyn Show> = Box::<H>::new(H { r: &*b });\n    return keep(move || d.show()) - 52;\n}\n",
        "this value must satisfy 'static",
    );
}

fn owned_dyn_is_static_at_boundaries_cases(b: &mut h::ExitBatch) {
    b.add(
        "a local boxed closure borrowing a local",
        "fn main() i32 {\n    let a = 10;\n    let ra = &a;\n    let g: Box<dyn fn() i32> = Box::new(|| *ra);\n    return g() - 10;\n}\n",
        0,
    );
}

// A closure takes its arguments at any lifetime: storing one argument into another's referent is
// rejected, and a closure whose body names an enclosing function's lifetime holds that region.
@test
fn closure_argument_and_lifetime_regions() {
    h::expect_err_msg(
        "a closure storing one argument into another",
        "fn main() i32 {\n    let mut out: Option<&Box<i32>> = Option::<&Box<i32>>::None;\n    let c = |x: &Box<i32>, o: &mut Option<&Box<i32>>| { *o = Option::<&Box<i32>>::Some(x); };\n    let b = Box::<i32>::new(52);\n    c(&b, &mut out);\n    return 0;\n}\n",
        "a closure argument is stored where it must outlive the closure",
    );
    h::expect_err_msg(
        "a returned closure naming the caller's lifetime",
        "static mut S: *const Box<i32> = null;\nunsafe fn get<'a>() &'a Box<i32> { return unsafe &*S; }\nfn yikes<'a>(x: &'a Box<i32>) Box<dyn fn() i32> {\n    unsafe { S = x; }\n    return Box::new(fn() i32 {\n        let p: &'a Box<i32> = unsafe get();\n        return **p;\n    });\n}\nfn main() i32 {\n    return 0;\n}\n",
        "the returned value's lifetime is not declared to outlive the return type's lifetime",
    );
    h::expect_err_msg(
        "a closure storing its argument into a capture it owns",
        "fn f(h: &i32) i32 {\n    let mut v: Vector<&i32> = Vector::new();\n    let mut k = fn(w: &i32) i32 {\n        v.push(w);\n        return *v[0];\n    };\n    {\n        let y = 5;\n        let _ = k(&y);\n    }\n    return k(h);\n}\nfn main() i32 { let h = 1; return f(&h); }\n",
        "a closure argument is stored where it must outlive the closure",
    );
    h::expect_err_msg(
        "a closure's destruction keeps what its owned captures hold, after a move too",
        "fn main() i32 {\n    let mut y = 1;\n    let mut v: Vector<&i32> = Vector::new();\n    v.push(&y);\n    let mut n = 0;\n    let k = || { n += v.len() as i32; };\n    let mut k2 = k;\n    k2();\n    y = 2;\n    return 0;\n}\n",
        "cannot assign to this value while it is borrowed",
    );
    h::expect_err_msg(
        "a closure storing a reference to its own copy of a capture into another capture",
        "fn main() i32 {\n    let mut b: Vector<Box<dyn fn() i32>> = Vector::new();\n    let m = 5;\n    let mut v: Vector<&i32> = Vector::new();\n    let mut k = fn() i32 {\n        v.push(&m);\n        return *v[0];\n    };\n    let _ = k();\n    b.push(Box::new(k));\n    return b.at(0)();\n}\n",
        "borrowed value does not live long enough",
    );
}

fn closure_argument_and_lifetime_regions_cases(b: &mut h::ExitBatch) {
    b.add(
        "a closure's borrow of a capture it does not own ends at its last call",
        "fn put<'h>(h: &'h i32) i32 {\n    let mut v: Vector<&'h i32> = Vector::new();\n    let mut n = 0;\n    let mut k = |w: &'h i32| {\n        v.push(w);\n        n += 1;\n    };\n    k(h);\n    return n;\n}\nfn main() i32 {\n    let mut v: Vector<i32> = Vector::new();\n    let mut n = 0;\n    let mut k = || {\n        v.push(1);\n        n += 1;\n    };\n    k();\n    let x = 1;\n    return n - put(&x);\n}\n",
        0,
    );
}

// A type argument kept behind an `UnsafeCell` is invariant: a shared reference may store values of
// it (`Sender::send`, a `Mutex` guard), and the values tied through it (a channel and its endpoints)
// share what is stored, whichever endpoint stores or reads.
@test
fn interior_mutability_stores() {
    // The programs import std::parallel, which the in-process compile does not load: a build.
    let mut b = cli::Batch::new("", "");
    b.add(
        "a short borrow sent, read from the receiver after the sender is gone",
        "import std::parallel::channel as *;\nfn main() i32 {\n    let ch = Channel::<&i32>::unbounded();\n    let rx = ch.receiver();\n    {\n        let b = Box::<i32>::new(52);\n        let tx = ch.sender();\n        let _ = tx.send(&*b);\n    }\n    let r = rx.recv().unwrap();\n    return *r;\n}\n",
        "destroyed at the end of this block",
    );
    b.add(
        "a short borrow pushed through a mutex guard",
        "import std::parallel::sync as *;\nfn main() i32 {\n    let m = Mutex::<Vector<&i32>>::new(Vector::<&i32>::new());\n    {\n        let b = Box::<i32>::new(52);\n        let mut g = m.lock();\n        g.push(&*b);\n    }\n    let g = m.lock();\n    return **g.at(0);\n}\n",
        "destroyed at the end of this block",
    );
    h::expect_build_errs(b);
}

fn interior_mutability_stores_cases(b: &mut h::ExitBatch) {
    b.add(
        "long enough borrows through a channel and a mutex",
        "import std::parallel::channel as *;\nimport std::parallel::sync as *;\nfn main() i32 {\n    let b = Box::<i32>::new(52);\n    let ch = Channel::<&i32>::unbounded();\n    let rx = ch.receiver();\n    let tx = ch.sender();\n    let _ = tx.send(&*b);\n    let r = rx.recv().unwrap();\n    let m = Mutex::<Vector<&i32>>::new(Vector::<&i32>::new());\n    {\n        let mut g = m.lock();\n        g.push(r);\n    }\n    let g = m.lock();\n    return **g.at(0) - 52;\n}\n",
        0,
    );
}

// A map's and a set's iterators borrow the collection: they cannot outlive it or see it grow.
@test
fn map_iterators_borrow_the_map() {
    h::expect_err_msg(
        "a values iterator outliving its map",
        "fn main() i32 {\n    let mut it: MapValues<i32>;\n    {\n        let mut m = Map::<i32, i32>::new();\n        m.insert(3, 4);\n        it = m.values();\n    }\n    let mut t = 0;\n    while let Some(k) = it.next() { t += *k; }\n    return t;\n}\n",
        "destroyed at the end of this block",
    );
    h::expect_err_msg(
        "inserting while a keys iterator lives",
        "fn main(args: Vector<str>) i32 {\n    let mut m = Map::<u8, i32>::new();\n    m.insert(1, 2);\n    let mut it = m.keys();\n    for i in 0..args.len() { m.insert(i as u8, 0); }\n    let mut t = 0;\n    while let Some(k) = it.next() { t += *k as i32; }\n    return t;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    h::expect_err_msg(
        "a set iterator returned from its set's function",
        "fn mk() MapKeys<i32> { let mut s = Set::<i32>::new(); s.insert(5); return s.iter(); }\nfn main() i32 { return 0; }\n",
        "missing lifetime specifier",
    );
}

// A sub-view of a `[]mut T` reborrows it: the outer view cannot be written or handed on mutably while
// the sub-view lives.
@test
fn mut_view_sub_slices_reborrow() {
    h::expect_err_msg(
        "a write through a []mut while its sub-view lives",
        "fn main() i32 {\n    let mut a: [i32; 4] = [1, 2, 3, 4];\n    let x: []mut i32 = a;\n    let y = x[0..2];\n    x[0] = 9;\n    return y[0];\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    h::expect_err_msg(
        "a []mut and its shared sub-view passed together",
        "fn f(x: []mut i32, y: []i32) i32 {\n    x[0] = 9;\n    return y[0];\n}\nfn main() i32 {\n    let mut arr: [i32; 2] = [1, 2];\n    let x: []mut i32 = arr;\n    let y = x[0..2];\n    return f(x, y);\n}\n",
        "already borrowed as immutable",
    );
}

fn mut_view_sub_slices_reborrow_cases(b: &mut h::ExitBatch) {
    b.add(
        "a sub-view used before the outer view",
        "fn main() i32 {\n    let mut a: [i32; 4] = [1, 2, 3, 4];\n    let x: []mut i32 = a;\n    let y = x[1..3];\n    let s = y[0] + y[1];\n    x[0] = s;\n    return x[0] - 5;\n}\n",
        0,
    );
}

// An associated type holds what its conformance's type holds: an extend lifetime it names must be
// fixed by the target or the interface's arguments, and `T::Output` is `'static` only when `T` is.
@test
fn associated_type_lifetimes() {
    h::expect_err_msg(
        "an associated type naming an unconstrained extend lifetime",
        "interface Producer { type Output; }\nstruct P {}\nstruct Ref<'a> { pub r: &'a i32 }\nextend<'a> P as Producer { type Output = Ref<'a>; }\nfn main() i32 { return 0; }\n",
        "the lifetime 'a of this extend is named by an associated type",
    );
    h::expect_err_msg(
        "a projection passed where 'static is required",
        "fn keep<U: 'static>(u: U) { let _ = u; }\ninterface Producer { type Output; }\nstruct Ref<'a> { pub r: &'a i32 }\nstruct Q<'a> { pub q: &'a i32 }\nextend<'a> Q<'a> as Producer { type Output = Ref<'a>; }\nfn write_any<T: Producer>(t: T, x: T::Output) { let _ = t; keep(x); }\nfn main() i32 { return 0; }\n",
        "this value must satisfy 'static",
    );
}

// A constant is one value every task reaches: one holding an `UnsafeCell` must be `Sync`.
@test
fn interior_mutable_constants() {
    h::expect_err_msg(
        "a non-Sync cell constant",
        "struct MyCell { c: UnsafeCell<i64> }\nextend MyCell {\n    pub const fn new(v: i64) MyCell { return MyCell { c: UnsafeCell::<i64>::new(v) }; }\n}\nconst K: MyCell = MyCell::new(0);\nfn main() i32 { return 0; }\n",
        "a constant of type 'MyCell' holds an 'UnsafeCell' but is not 'Sync'",
    );
    h::expect_ok(
        "a Sync cell constant",
        "struct MyCell { c: UnsafeCell<i64> }\nunsafe extend MyCell as Sync {}\nextend MyCell {\n    pub const fn new(v: i64) MyCell { return MyCell { c: UnsafeCell::<i64>::new(v) }; }\n}\nconst K: MyCell = MyCell::new(0);\nfn main() i32 { return 0; }\n",
    );
}

// A by-value pattern cannot move an owning part out of a value whose type has a user `free`: that
// `free` would not run. Without a user `free` the parts move out and the rest drops per part.
@test
fn pattern_moves_from_user_free() {
    h::expect_err_msg(
        "a struct with a user free destructured by value",
        "struct H { pub name: String, pub n: i32 }\nextend H as Free { fn free(self: &mut Self) { let _ = self; } }\nfn drop_it(s: String) { let _ = s; }\nfn main() i32 {\n    let h = H { name: String::from_str(\"abc\"), n: 1 };\n    switch h {\n        H { name, n } => { drop_it(name); return n - 1; },\n    }\n    return 0;\n}\n",
        "cannot move a part out of a value whose type implements Free",
    );
    h::expect_err_msg(
        "an enum with a user free destructured by value",
        "enum E { S(String), N }\nextend E as Free { fn free(self: &mut Self) { let _ = self; } }\nfn drop_it(s: String) { let _ = s; }\nfn main() i32 {\n    let e = E::S(String::from_str(\"abc\"));\n    switch e {\n        S(s) => drop_it(s),\n        N => {},\n    }\n    return 0;\n}\n",
        "cannot move a part out of a value whose type implements Free",
    );
    h::expect_ok(
        "a struct without a user free destructured by value",
        "struct H { pub name: String, pub n: i32 }\nfn drop_it(s: String) { let _ = s; }\nfn main() i32 {\n    let h = H { name: String::from_str(\"abc\"), n: 1 };\n    switch h {\n        H { name, n } => { drop_it(name); return n - 1; },\n    }\n    return 0;\n}\n",
    );
}

// `*b` through `deref_mut` needs a mutable binding, and the write claims the Box exclusively.
@test
fn box_deref_mut_rules() {
    h::expect_err_msg(
        "an immutable Box written through *b",
        "fn main() i32 {\n    let b = Box::<i32>::new(52);\n    *b = 1;\n    return *b - 1;\n}\n",
        "cannot assign to this expression",
    );
    h::expect_err_msg(
        "a write through *b while a shared borrow lives",
        "fn main() i32 {\n    let mut b = Box::<i32>::new(52);\n    let x = &*b;\n    *b = 2;\n    return *x;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
}

// A store into a container field of a parameter follows that field's declared element lifetime.
@test
fn store_into_parameter_field_container() {
    h::expect_err_msg(
        "a 'b borrow pushed into a Vector<&'a i32> field",
        "struct H<'a> { pub v: Vector<&'a i32> }\nfn put<'a, 'b>(h: &mut H<'a>, x: &'b i32) { h.v.push(x); }\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
}

fn store_into_parameter_field_container_cases(b: &mut h::ExitBatch) {
    b.add(
        "a 'a borrow pushed into a Vector<&'a i32> field",
        "struct H<'a> { pub v: Vector<&'a i32> }\nextend<'a> H<'a> {\n    pub fn put(self: &mut Self, x: &'a i32) { self.v.push(x); }\n}\nfn put2<'a>(h: &mut H<'a>, x: &'a i32) { h.v.push(x); }\nfn main() i32 {\n    let a = 5;\n    let mut h = H { v: Vector::<&i32>::new() };\n    h.put(&a);\n    put2(&mut h, &a);\n    return **h.v.at(0) + **h.v.at(1) - 10;\n}\n",
        0,
    );
}

@test
fn array_length_limit_message() {
    h::expect_err_msg(
        "an array length past u32::MAX",
        "fn main() i32 {\n    let a: [u8; 4611686018427387904] = [0; 4611686018427387904];\n    return 0;\n}\n",
        "array length 4611686018427387904 exceeds the maximum of 4294967295",
    );
}

// A field of a `@packed` struct may sit at any address: no reference to one that needs an
// alignment above 1, and no field that its drop would have to reach by reference.
@test
fn packed_struct_fields() {
    h::expect_err_msg(
        "a reference to a misaligned packed field",
        "@packed\nstruct P { pub tag: u8, pub v: i64 }\nfn main() i32 {\n    let p = P { tag: 1, v: 42 };\n    let r = &p.v;\n    return (*r - 42) as i32;\n}\n",
        "cannot borrow a field of a '@packed' struct",
    );
    h::expect_err_msg(
        "a packed field needing a free",
        "@packed\nstruct P { pub tag: u8, pub s: String }\nfn main() i32 { return 0; }\n",
        "a field of a '@packed' struct cannot need a 'free'",
    );
}

fn packed_struct_fields_cases(b: &mut h::ExitBatch) {
    b.add(
        "packed fields read by value and byte fields by reference",
        "@packed\nstruct P { pub tag: u8, pub v: i64 }\nfn main() i32 {\n    let p = P { tag: 1, v: 42 };\n    let t = &p.tag;\n    let v = p.v;\n    return (v - 41) as i32 - *t as i32;\n}\n",
        0,
    );
}

// User names stay out of the namespace of generated C symbols, so two types never share one.
@test
fn reserved_generated_names() {
    h::expect_err_msg(
        "a type named like a pointer's C name",
        "struct ptrm_A { pub a: f64 }\nfn main() i32 { return 0; }\n",
        "the name 'ptrm_A' is reserved",
    );
    h::expect_err_msg(
        "a function name with an inner '__'",
        "fn sz__i32() i32 { return 0; }\nfn main() i32 { return 0; }\n",
        "the name 'sz__i32' is reserved",
    );
    h::expect_ok(
        "leading underscores and plain names",
        "struct ptrA { pub a: f64 }\nfn __helper() i32 { return 0; }\nfn main() i32 { return __helper(); }\n",
    );
}

// No object may be larger than the target's isize::MAX: such a type is reported, an array or an
// aggregate alike.
@test
fn type_size_limit() {
    h::expect_err_msg(
        "an array past isize::MAX",
        "type Row = [u16; 4294967295];\ntype Grid = [Row; 4294967295];\nfn main() i32 {\n    return sizeof(Grid) as i32;\n}\n",
        "is too large for the target",
    );
}

// A field assigned through a deref (`s.v` for `s: &mut Box<S>`) is a member of `S`, not of `Box`: the
// target's written-type frame once read `S`'s field type node in `Box`'s module, past that module's
// nodes once the program's module is the larger one.
@test
fn a_field_assigned_through_a_deref_is_no_member_of_the_receiver() {
    let mut src = String::new();
    for i in 0..400 {
        src.format_into("struct P{} {{\n    pub a: i32,\n}}\n", i);
    }
    src.push_str(
        "struct S {\n    pub v: i32,\n}\n\nfn set(s: &mut Box<S>) {\n    s.v = 5;\n}\n\nfn main() i32 {\n    let mut b = Box::new(S { v: 1 });\n    set(&mut b);\n    return b.v - 5;\n}\n",
    );
    h::expect_ok("a field assigned through a Box", &src);
}

// The exit-code cases of the provider functions above, one program per group (`h::ExitBatch`):
// a group builds once where each case built alone.
@test
fn exit_cases_00() {
    let mut b = h::ExitBatch::new();
    multi_conformance_overloads(&mut b);
    closure_reference_capture_is_not_owning(&mut b);
    self_resolves_in_its_own_extend(&mut b);
    interface_defaults_bind_the_conformance_arguments(&mut b);
    plain_method_wins_a_tie_with_a_conformance(&mut b);
    duplicate_associated_items(&mut b);
    conformance_method_beside_a_plain_one(&mut b);
    method_call_turbofish(&mut b);
    generic_type_path_selection(&mut b);
    self_of_a_foreign_specialized_extend(&mut b);
    struct_comparisons_fold_at_compile_time(&mut b);
    qualified_generic_calls_bind_the_qualifier(&mut b);
    bug_regressions_cases(&mut b);
    const_pointers_never_become_mut_cases(&mut b);
    bools_and_enums_hold_only_their_values_cases(&mut b);
    b.run();
}

@test
fn exit_cases_01() {
    let mut b = h::ExitBatch::new();
    whole_value_writes_through_self_fold(&mut b);
    raw_pointer_writes_fold(&mut b);
    index_parameter_types_the_index(&mut b);
    arch_gate(&mut b);
    platform_gate_values(&mut b);
    arm_value_programs(&mut b);
    raw_array_index_gate_cases(&mut b);
    symbolic_array_lengths_cases(&mut b);
    b.run();
}

// The reflection loop of a method whose receiver binds its parameters (a generic interface default's
// `Self`, a generic extend's parameters) owes its bound for the receiver's type: proved where the
// receiver is concrete, at the call or, through a bound, where the generic is instantiated, for a
// `Self` whose conformance inherits the default. A field the loop's per-copy `if` skips owes nothing.
// The obligations run in the driver's package-wide pass: builds.
const RB_HEAD: str = M"(interface Hz {
    fn hz(self: &Self) u64 {
        return 7;
    }
    fn walk<Q>(self: &Self, q: Q) u64 {
        let mut s: u64 = 0;
        inline for f in Reflect::fields(self) {
            s = s + put_field(&f.value);
        }
        return s;
    }
}
fn put_field<V: Hz>(x: &V) u64 {
    return x.hz();
}
extend i32 as Hz {
    pub fn hz(self: &i32) u64 {
        return *self as u64;
    }
}
pub struct NoH {
    pub x: i32,
}
)";

const RB_FNV: str = M"(import std::spec::seq as *;
pub struct Fnv {
    pub h: u64,
}
spec fn fnv(h: u64, b: Seq<u8>, n: int) u64
    requires 0 <= n && n <= b.len()
    decreases n
{
    return if n == 0 {
        h
    } else {
        (fnv(h, b, n - 1) ^ b[n - 1] as u64).wrapping_mul(1099511628211u64)
    };
}
extend Fnv as Hasher {
    spec fn after(self: &Self, bytes: Seq<u8>) Self {
        return Fnv { h: fnv(self.h, bytes, bytes.len()) };
    }
    fn write(self: &mut Self, bytes: []u8) {
        for i in 0..bytes.len()
            invariant self.h == fnv(old(*self).h, bytes.view(), i as int)
        {
            self.h = (self.h ^ bytes[i] as u64).wrapping_mul(1099511628211u64);
        }
    }
    fn finish(self: &Self) u64 {
        return self.h;
    }
}
fn feed<T: Hash>(t: &T) u64 {
    let mut f = Fnv { h: 7 };
    t.hash_into(&mut f);
    return f.finish();
}
)";

@test
fn reflection_bounds_of_method_instances() {
    let mut b = cli::Batch::new(RB_HEAD, "");
    b.add(
        "a generic default called on a concrete receiver",
        "pub struct S {\n    pub a: NoH,\n    pub k: i32,\n}\nextend S as Hz {}\nfn main() i32 {\n    let s = S { a: NoH { x: 1 }, k: 5 };\n    return s.walk(1) as i32;\n}\n",
        "a field of 'S' does not satisfy a bound the callee's reflection loop requires",
    );
    b.add(
        "a generic default called through a bound",
        "pub struct S {\n    pub a: NoH,\n    pub k: i32,\n}\nextend S as Hz {}\nfn via<T: Hz>(t: &T) u64 {\n    return t.walk(1);\n}\nfn main() i32 {\n    let s = S { a: NoH { x: 1 }, k: 5 };\n    return via(&s) as i32;\n}\n",
        "a field of 'S' does not satisfy a bound the callee's reflection loop requires",
    );
    b.add(
        "a method of a generic extend",
        "pub struct W<T> {\n    pub a: T,\n    pub k: i32,\n}\nextend<T> W<T> {\n    fn sum(self: &Self) u64 {\n        let mut s: u64 = 0;\n        inline for f in Reflect::fields(self) {\n            s = s + put_field(&f.value);\n        }\n        return s;\n    }\n}\nfn main() i32 {\n    let w = W::<NoH> { a: NoH { x: 1 }, k: 5 };\n    return w.sum() as i32;\n}\n",
        "a field of 'W<NoH>' does not satisfy a bound the callee's reflection loop requires",
    );
    b.add(
        "a field copy no per-copy condition skips",
        "pub struct Bad {\n    pub k: i32,\n    pub a: NoH,\n}\nfn tail<T>(v: &T) u64 {\n    let mut s: u64 = 0;\n    inline for f in Reflect::fields(v) {\n        if f.index != 0 {\n            s = s + put_field(&f.value);\n        }\n    }\n    return s;\n}\nfn main() i32 {\n    let b = Bad { k: 1, a: NoH { x: 2 } };\n    return tail(&b) as i32;\n}\n",
        "a field of 'Bad' does not satisfy a bound the callee's reflection loop requires",
    );
    b.add(
        "a field type that inherits the reflective hash_into",
        format(
            "{}extend NoH as Eq {{}}\npub struct In2 {{\n    pub n: NoH,\n}}\nextend In2 as Eq {{}}\nextend In2 as Hash {{}}\npub struct Out2 {{\n    pub i: In2,\n    pub k: i32,\n}}\nextend Out2 as Eq {{}}\nextend Out2 as Hash {{}}\nfn main() i32 {{\n    let o = Out2 {{ i: In2 {{ n: NoH {{ x: 1 }} }}, k: 2 }};\n    return feed(&o) as i32;\n}}\n",
            RB_FNV,
        ).as_str(),
        "a field of 'In2' does not satisfy a bound the callee's reflection loop requires",
    );
    h::expect_build_errs(b);
}

fn reflection_bounds_of_method_instances_cases(e: &mut h::ExitBatch) {
    e.add(
        "an overriding conformance owes the default's bound nothing",
        format(
            "{}pub struct O {{\n    pub a: NoH,\n}}\nextend O as Hz {{\n    fn walk<Q>(self: &Self, q: Q) u64 {{\n        return 1;\n    }}\n}}\npub struct G {{\n    pub k: i32,\n}}\nextend G as Hz {{}}\nfn via<T: Hz>(t: &T) u64 {{\n    return t.walk(1);\n}}\nfn main() i32 {{\n    let o = O {{ a: NoH {{ x: 1 }} }};\n    let g = G {{ k: 3 }};\n    return (via(&o) + via(&g) + Hz::walk(&g, 2)) as i32 - 7;\n}}\n",
            RB_HEAD,
        ).as_str(),
        0,
    );
    e.add(
        "per-copy conditions skip the fields they exclude",
        format(
            "{}pub struct S {{\n    @reflect(skip)\n    pub a: NoH,\n    pub k: i32,\n}}\nfn tail<T>(v: &T) u64 {{\n    let mut s: u64 = 0;\n    inline for f in Reflect::fields(v) {{\n        if f.index != 0 {{\n            s = s + put_field(&f.value);\n        }}\n    }}\n    return s;\n}}\nfn tagged<T>(v: &T) u64 {{\n    let mut s: u64 = 0;\n    inline for f in Reflect::fields(v) {{\n        if f.has_meta(\"skip\") {{\n            s = s + 1;\n        }} else {{\n            s = s + put_field(&f.value);\n        }}\n    }}\n    return s;\n}}\nfn main() i32 {{\n    let s = S {{ a: NoH {{ x: 1 }}, k: 5 }};\n    let mut t: u64 = 0;\n    inline for f in Reflect::fields(&s) {{\n        if !f.has_meta(\"skip\") {{\n            t = t + put_field(&f.value);\n        }}\n    }}\n    return (tail(&s) + tagged(&s) + t) as i32 - 16;\n}}\n",
            RB_HEAD,
        ).as_str(),
        0,
    );
    e.add(
        "a field type that overrides hash_into",
        format(
            "{}pub struct NoH {{\n    pub x: i32,\n}}\npub struct In {{\n    pub n: NoH,\n}}\nextend In as Eq {{\n    spec fn equiv(self: &Self, other: &Self) bool {{\n        return true;\n    }}\n    fn eq(self: &Self, other: &Self) bool {{\n        return true;\n    }}\n    fn ne(self: &Self, other: &Self) bool {{\n        return false;\n    }}\n    lemma equiv_refl(a: &Self) {{}}\n    lemma equiv_sym(a: &Self, b: &Self) {{}}\n    lemma equiv_trans(a: &Self, b: &Self, c: &Self) {{}}\n}}\nextend In as Hash {{\n    spec fn hash_chunks(self: &Self) Seq<Seq<u8>> {{\n        return Seq::<Seq<u8>>::empty().push(le_u64(1));\n    }}\n    lemma hash_equiv(a: &Self, b: &Self) {{}}\n    fn hash_into<H: Hasher>(self: &Self, h: &mut H) {{\n        after_one(&*h, le_u64(1));\n        h.write_u64(1);\n    }}\n}}\npub struct Out {{\n    pub i: In,\n    pub k: i32,\n}}\nextend Out as Eq {{}}\nextend Out as Hash {{}}\nfn main() i32 {{\n    let o = Out {{ i: In {{ n: NoH {{ x: 1 }} }}, k: 2 }};\n    return if feed(&o) != 0 {{\n        0\n    }} else {{\n        1\n    }};\n}}\n",
            RB_FNV,
        ).as_str(),
        0,
    );
    e.add(
        "a conformance whose bounds an instance misses does not check it",
        "pub struct P<A> {\n    pub a: A,\n}\nextend<A: Eq> P<A> as Eq {}\nfn main() i32 {\n    let x = 1;\n    let p = P::<&i32> { a: &x };\n    return *p.a - 1;\n}\n",
        0,
    );
}

// The per-instance static_assert's note names an interface default's `Self` as `Self`.
@test
fn instance_note_names_self() {
    h::expect_build_err(
        "Self in the instantiation note",
        format(
            "{}pub struct In3 {{\n    pub k: i32,\n}}\nextend In3 as Eq {{\n    fn eq(self: &Self, o: &Self) bool {{\n        return self.k == o.k;\n    }}\n}}\nextend In3 as Hash {{}}\nfn main() i32 {{\n    let x = In3 {{ k: 1 }};\n    let mut f = Fnv {{ h: 7 }};\n    x.hash_into(&mut f);\n    return f.finish() as i32;\n}}\n",
            RB_FNV,
        ).as_str(),
        "in the instantiation where Self = In3",
    );
}

// Module `dig` of `dig_proj`: an interface whose generic default carries a per-instance static_assert
// and walks the fields, or the active variant's payloads, of `Self` through a bounded helper. The
// generic code that calls it sits in other modules, as a std interface's does.
const DG_LIB: str = M"(pub interface Sink {
    fn put(self: &mut Self, v: u64);
}
pub struct Acc {
    pub v: u64,
}
extend Acc as Sink {
    fn put(self: &mut Self, v: u64) {
        self.v = self.v * 31 + v;
    }
}
pub interface Dig {
    fn tag(self: &Self) u64 {
        return 1;
    }
    fn dig<S: Sink>(self: &Self, s: &mut S) {
        static_assert(Reflect::type_info::<Self>().method("tag").is_none(), "a type that defines 'tag' must define 'dig'");
        inline for f in Reflect::fields(self) {
            dig_part(&f.value, s);
        }
        inline for v in Reflect::variants(self) {
            if v.is_active {
                s.put(v.index as u64);
                inline for p in Reflect::payloads(v) {
                    dig_part(&p.value, s);
                }
            }
        }
    }
}
pub fn dig_part<V: Dig, S: Sink>(x: &V, s: &mut S) {
    x.dig(s);
}
extend i32 as Dig {
    fn tag(self: &Self) u64 {
        return 0;
    }
    fn dig<S: Sink>(self: &Self, s: &mut S) {
        s.put(*self as u64);
    }
}
pub struct NoD {
    pub x: i32,
}
)";

// Module `walk` of `dig_proj`: generic code that reaches `Dig::dig` through a bound.
const DG_WALK: str = M"(import dig as *;

pub fn via<T: Dig>(t: &T) u64 {
    let mut a = Acc { v: 0 };
    t.dig(&mut a);
    return a.v;
}
pub struct Holder<T> {
    pub t: T,
}
extend<T: Dig> Holder<T> {
    pub fn run(self: &Self) u64 {
        let mut a = Acc { v: 0 };
        self.t.dig(&mut a);
        return a.v;
    }
}
)";

// A project holding modules `dig` (`DG_LIB`) and `walk` (`DG_WALK`).
fn dig_proj() cli::Proj {
    let p = cli::proj_new();
    p.mkfile("dig.spc", DG_LIB);
    p.mkfile("walk.spc", DG_WALK);
    return p;
}

// The cases of `b`, each a module that imports `dig` and `walk`, checked in `dig_proj`.
fn expect_dig_errs(mut b: cli::Batch) {
    b.forbid("C compile failed");
    b.forbid("internal");
    dig_proj().expect_batch(b);
}

// An inherited generic default is instantiated with the method's own type arguments wherever it is
// reached: called directly, through a bound, through a generic type's method, or through another
// default's reflection loop. Its per-instance static_assert holds for each.
@test
fn generic_default_asserts_per_instance() {
    let own = "import dig as *;\nimport walk as *;\npub struct Own {\n    pub k: i32,\n}\nextend Own as Dig {\n    fn tag(self: &Self) u64 {\n        return 2;\n    }\n}\n";
    let msg = "static assertion failed: a type that defines 'tag' must define 'dig'";
    // The static_assert reports in `dig.spc`, not the caller module, so a batch cannot attribute
    // cases per module: reuse one `dig_proj` directly and check the instantiation note on the same build.
    let p = dig_proj();
    let cases = [
        (
            "called directly",
            "fn main() i32 {\n    let mut a = Acc { v: 0 };\n    Own { k: 1 }.dig(&mut a);\n    return a.v as i32;\n}\n",
            ""
        ),
        (
            "through a bound",
            "fn main() i32 {\n    return via(&Own { k: 1 }) as i32;\n}\n",
            "in the instantiation where Self = Own, S = Acc"
        ),
        (
            "through a generic type's method",
            "fn main() i32 {\n    let h = Holder::<Own> { t: Own { k: 1 } };\n    return h.run() as i32;\n}\n",
            ""
        ),
        (
            "through another default's reflection loop",
            "pub struct Out {\n    pub o: Own,\n}\nextend Out as Dig {}\nfn main() i32 {\n    return via(&Out { o: Own { k: 1 } }) as i32;\n}\n",
            ""
        ),
    ];
    for c in cases {
        let src = format("{}{}", own, c.1);
        p.mkfile("main.spc", &src);
        let r = p.compile("main.spc");
        assert(!r.ok(), c.0);
        assert(r.out_has(msg), c.0);
        assert(!r.out_has("C compile failed") && !r.out_has("internal"), c.0);
        if c.2.len() != 0 {
            assert(r.out_has(c.2), "the instantiation note names the method's own argument");
        }
    }
}

// A reflection loop over `variants` or `payloads` owes its bound for every payload it visits: a
// payload type that misses it is named with its variant.
@test
fn reflection_bounds_over_enum_payloads() {
    let mut b = cli::Batch::new("import dig as *;\nimport walk as *;\n", "");
    b.add(
        "a generic default over a payload",
        "pub enum E {\n    A(NoD),\n    B(i32),\n}\nextend E as Dig {}\nfn main() i32 {\n    let e = E::B(1);\n    return via(&e) as i32;\n}\n",
        "a payload of 'E' does not satisfy a bound the callee's reflection loop requires",
    );
    b.add(
        "the note names the payload and its variant",
        "pub enum E {\n    A(i32, NoD),\n    B,\n}\nextend E as Dig {}\nfn main() i32 {\n    let e = E::B;\n    return via(&e) as i32;\n}\n",
        "payload 1 of variant 'A' of 'E' is 'NoD', which does not satisfy the bound",
    );
    b.add(
        "a default checked at the conformance",
        "pub enum F {\n    A(NoD),\n    B,\n}\nextend F as Eq {}\nfn main() i32 {\n    return 0;\n}\n",
        "a payload of 'F' does not satisfy a bound required by the interface's default method 'eq'",
    );
    b.add(
        "a generic enum instance",
        "pub enum Op<T> {\n    Some(T),\n    None,\n}\nextend<T> Op<T> as Eq {}\nfn main() i32 {\n    let o = Op::<NoD>::None;\n    return 0;\n}\n",
        "payload 0 of variant 'Some' of 'Op<NoD>' is 'NoD', which does not satisfy the bound",
    );
    b.add(
        "a loop over a concrete enum",
        "pub enum E {\n    A(NoD),\n    B(i32),\n}\nfn main() i32 {\n    let e = E::B(3);\n    let mut s: u64 = 0;\n    inline for v in Reflect::variants(&e) {\n        inline for p in Reflect::payloads(v) {\n            s = s + via(&p.value);\n        }\n    }\n    return s as i32;\n}\n",
        "type 'payload of E' does not satisfy bound 'Dig'",
    );
    b.add(
        "a variant binder's value",
        "pub enum E {\n    A(NoD, i32),\n    B(i32),\n}\nfn one<T>(e: &T) u64 {\n    let mut s: u64 = 0;\n    inline for v in Reflect::variants(e) {\n        if v.payload == 2 {\n            s = s + via(&v.value);\n        }\n    }\n    return s;\n}\nfn main() i32 {\n    let e = E::B(3);\n    return one(&e) as i32;\n}\n",
        "payload 0 of variant 'A' of 'E' is 'NoD', which does not satisfy the bound",
    );
    expect_dig_errs(b);
}

// The accepted counterparts: a type that writes both methods, reached every way; an enum whose
// payloads satisfy the bounds, digested and compared; a `fields` loop over an enum and the payload
// copies a per-copy condition skips, which owe nothing.
@test
fn generic_defaults_and_enum_payloads_accepted() {
    let p = dig_proj();
    p.mkfile(
        "main.spc",
        M"(import dig as *;
import walk as *;

pub struct Both {
    pub k: i32,
}
extend Both as Dig {
    fn tag(self: &Self) u64 {
        return 2;
    }
    fn dig<S: Sink>(self: &Self, s: &mut S) {
        s.put(self.k as u64);
    }
}
pub struct Out {
    pub b: Both,
}
extend Out as Dig {}
pub enum Shape {
    Dot,
    Line(i32),
    Pair(i32, i32),
}
extend Shape as Dig {}
extend Shape as Eq {}
pub enum E {
    A(NoD, i32),
    B(i32),
}
fn tail<T>(e: &T) u64 {
    let mut s: u64 = 0;
    inline for v in Reflect::variants(e) {
        if v.is_active {
            inline for p in Reflect::payloads(v) {
                if p.index != 0 {
                    s = s + via(&p.value);
                }
            }
        }
    }
    return s;
}
fn bytag<T>(e: &T) u64 {
    let mut s: u64 = 0;
    inline for v in Reflect::variants(e) {
        if v.tag == 1 {
            if v.is_active {
                inline for p in Reflect::payloads(v) {
                    s = s + via(&p.value);
                }
            }
        }
    }
    return s;
}
fn single<T>(e: &T) u64 {
    let mut s: u64 = 0;
    inline for v in Reflect::variants(e) {
        if v.payload == 1 {
            if v.is_active {
                s = s + via(&v.value);
            }
        }
    }
    return s;
}
fn flds<T>(e: &T) u64 {
    let mut s: u64 = 0;
    inline for f in Reflect::fields(e) {
        s = s + via(&f.value);
    }
    return s;
}
fn main() i32 {
    let mut acc = Acc { v: 0 };
    Both { k: 5 }.dig(&mut acc);
    let hb = Holder::<Both> { t: Both { k: 5 } };
    if acc.v + via(&Both { k: 5 }) + hb.run() + via(&Out { b: Both { k: 5 } }) != 20 {
        return 1;
    }
    let a = Shape::Line(3);
    let b = Shape::Line(3);
    let c = Shape::Pair(3, 1);
    let d = Shape::Dot;
    if via(&a) != via(&b) || via(&a) == via(&c) || via(&a) == via(&d) {
        return 2;
    }
    let hs = Holder::<Shape> { t: Shape::Pair(3, 1) };
    if hs.run() != via(&c) {
        return 3;
    }
    if a != b || a == c || c == d {
        return 4;
    }
    let e = E::B(3);
    return (tail(&e) + bytag(&e) + single(&e) + flds(&e)) as i32 - 6;
}
)",
    );
    let r = p.native_build("", "main.spc");
    if !r.ok() {
        eprintln("{}", r.text());
    }
    assert(r.ok(), "the program compiles");
    assert_eq(p.run_bin(), 0);
}

// A closure that writes its environment (an owned capture it mutates) is called only through a
// writable value: never through `&F` with a `fn move` bound, a shared reference to it, or `&dyn fn`.
@test
fn env_writing_closures_need_a_writable_value() {
    h::expect_err_msg(
        "a fn move bound called through a shared reference",
        "fn call_ref<F: fn move() usize>(f: &F) usize {\n    return (*f)();\n}\nfn main() i32 {\n    return 0;\n}\n",
        "cannot call this closure through a shared reference",
    );
    h::expect_err_msg(
        "a writing closure called through a shared reference",
        "fn main() i32 {\n    let mut s = String::from_str(\"a\");\n    let c = move fn() usize {\n        s.push_str(\"b\");\n        return s.len();\n    };\n    let r = &c;\n    return (*r)() as i32;\n}\n",
        "cannot call this closure through a shared reference",
    );
    h::expect_err_msg(
        "a writing closure viewed as &dyn fn",
        "fn run(f: &dyn fn() usize) usize {\n    return f();\n}\nfn main() i32 {\n    let mut s = String::from_str(\"a\");\n    let c = move fn() usize {\n        s.push_str(\"b\");\n        return s.len();\n    };\n    return run(&c) as i32;\n}\n",
        "cannot be viewed as '&dyn fn'",
    );
    h::expect_ok(
        "a plain fn bound and a reading closure through shared references",
        "fn call_ref<F: fn() usize>(f: &F) usize {\n    return (*f)();\n}\nfn main() i32 {\n    let k: usize = 3;\n    let d = fn() usize { return k; };\n    let rd = &d;\n    return ((*rd)() + call_ref(&d)) as i32 - 6;\n}\n",
    );
}

// The checker defects of the core-values work: receivers, sub-views, folded type info, inference
// through forwarded bounds, divided array lengths, open ranges, patterns, closure results, function
// joins, conversions and dyn self-references.
@test
fn core_value_regressions() {
    h::expect_err_msg(
        "a receiver type other than the target",
        "extend<T> Option<T> {\n    pub fn flatten2(self: Option<Option<T>>) Option<T> {\n        return Option::<T>::None;\n    }\n}\nfn main() i32 {\n    return 0;\n}\n",
        "a 'self' parameter must be 'Option<T>', a reference to it or a raw pointer to it",
    );
    h::expect_ok(
        "inference through a forwarded fn bound and a where-clause fn bound",
        "fn inner<T, K: Ord, F: fn(&T) K>(x: &T, key: F) K {\n    return key(x);\n}\nfn inner2<T, K, F>(x: &T, key: F) K where F: fn(&T) K, K: Ord {\n    return key(x);\n}\nstruct W<T> { pub v: T }\nextend<T> W<T> {\n    fn by2<K, F>(self: &W<T>, key: F) K where F: fn(&T) K, K: Ord {\n        return inner2(&self.v, key);\n    }\n}\nfn outer<T, K: Ord, F: fn(&T) K>(x: &T, key: F) K {\n    let r = inner(x, key);\n    return r;\n}\nfn main() i32 {\n    let w = W::<i64> { v: 4 };\n    return (w.by2(|a: &i64| *a + 2) + outer(&w.v, |a: &i64| *a + 1)) as i32 - 11;\n}\n",
    );
    h::expect_err_msg(
        "a divided form prints its parentheses",
        "fn f<const N: usize>() usize {\n    let c: [u64; (N + 63) / 64] = [0u64; N / 64];\n    return 0;\n}\nfn main() i32 {\n    return f::<128>() as i32;\n}\n",
        "expected '[u64; {(N + 63) / 64}]', found '[u64; {N / 64}]'",
    );
    h::expect_err_msg(
        "an open range takes no static len of a generic extend",
        "interface Q {}\nextend i32 as Q {}\ninterface L {\n    fn len() usize;\n}\nextend<T: Q> T as L {\n    pub fn len() usize { return 3; }\n}\nstruct W { pub x: u64 }\nextend W as Index<u64, u64> {\n    pub fn index(self: &W, i: usize) &u64 { return &self.x; }\n    pub fn index_range(self: &W, r: Range<usize>) u64 { return r.start as u64; }\n}\nfn main() i32 {\n    let w = W { x: 3 };\n    return w[1..] as i32;\n}\n",
        "an open-ended range index needs a 'len' method returning 'usize'",
    );
    h::expect_err_msg(
        "a name bound twice in one pattern",
        "fn f(a: Option<i32>, b: Option<i32>) i32 {\n    return switch (a, b) {\n        (Some(x), Some(x)) => x,\n        _ => 0,\n    };\n}\nfn main() i32 {\n    return f(Option::<i32>::None, Option::<i32>::None);\n}\n",
        "duplicate definition of 'x'",
    );
    h::expect_err_msg(
        "a closure result that a path misses",
        "fn call<T, F: fn() T>(f: F) T {\n    return f();\n}\nfn main() i32 {\n    let b: i32 = call(|| {\n        if b0() {\n            return 6;\n        }\n    });\n    return b;\n}\nfn b0() bool {\n    return true;\n}\n",
        "this closure can reach the end of its body without returning a value",
    );
    h::expect_ok(
        "a dyn of its own interface in a dyn-compatible method",
        "pub interface Link {\n    fn next(self: &Self) Option<&dyn Link>;\n}\nfn main() i32 {\n    return 0;\n}\n",
    );
    // Where a `[]mut T` is expected, `x[a..b]` of a read-only object stays its read-only view.
    expect_one_err(
        "a mutable sub-view of a read-only view",
        "fn m(a: []mut i32) {\n    a[0] = 1;\n}\nfn ro(a: []i32) {\n    m(a[0..]);\n}\nfn main() i32 {\n    return 0;\n}\n",
        "mismatched types: expected 'SliceMut<i32>', found 'Slice<i32>'",
    );
    expect_one_err(
        "a mutable sub-view of an immutable binding",
        "fn m(a: []mut i32) {\n    a[0] = 1;\n}\nfn main() i32 {\n    let v = Vector::<i32>::new();\n    m(v[0..]);\n    return 0;\n}\n",
        "mismatched types: expected 'SliceMut<i32>', found 'Slice<i32>'",
    );
}

fn core_value_regressions_cases(b: &mut h::ExitBatch) {
    b.add(
        "a mutated sub-view of a vector, an array and a view",
        "fn main() i32 {\n    let mut a: [i32; 2] = [5, 6];\n    let w = &mut a[0..1];\n    w[0] = 7;\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    v.push(2);\n    let sm = &mut v[0..2];\n    let u = &mut sm[1..2];\n    u[0] = 9;\n    return a[0] + v[1] - 16;\n}\n",
        0,
    );
    // `else if let` ends a statement `if` chain and a value `if`: its names resolve and its type checks.
    b.add(
        "else if let in statement and value chains",
        M"(fn pick(up: bool, m: &Vector<u32>, e: usize) u32 {
    let mut r: u32 = 0;
    if up {
        r = 1;
    } else if let Some(f) = m.get(e) {
        r = *f;
    }
    return r;
}
fn chain(a: u32, o: Option<u32>, p: Option<u32>) u32 {
    let mut r: u32 = 0;
    if a == 0 {
        r = 1;
    } else if a == 1 {
        r = 2;
    } else if let Some(x) = o {
        r = x;
    } else if let Some(y) = p {
        r = y + 100;
    } else {
        r = 3;
    }
    return r;
}
fn value(a: u32, o: Option<u32>) u32 {
    return if a == 0 {
        5
    } else if let Some(x) = o {
        x
    } else {
        6
    };
}
fn main() i32 {
    let mut v = Vector::<u32>::new();
    v.push(7);
    let s = pick(false, &v, 0) + pick(true, &v, 0) + pick(false, &v, 5);
    let c = chain(0, None, None) + chain(1, None, None) + chain(2, Some(10), None) + chain(2, None, Some(20)) + chain(2, None, None);
    let w = value(0, None) + value(1, Some(30)) + value(1, None);
    return (s + c + w) as i32 - 185;
})",
        0,
    );
    // A generic struct literal with its type arguments given: a field's type is the expected type of its
    // value also where it names the enclosing generic's parameters (`None` takes `Option<X>`).
    b.add(
        "a field type with the enclosing generic's parameters",
        M"(struct U<X> {
    o: Option<X>,
    k: usize,
}
fn mk<X>(x: X, some: bool) U<X> {
    if some {
        return U::<X> { o: Some(x), k: 2 };
    }
    return U::<X> { o: None, k: 1 };
}
fn main() i32 {
    let a = mk::<u8>(5, true);
    let b = mk::<u8>(5, false);
    if b.o.is_some() {
        return 1;
    }
    return (a.k + b.k) as i32 + a.o.unwrap_or(0) as i32 - 8;
})",
        0,
    );
    // An `if let` statement's `else if` chain is a statement too: its last `if` needs no `else`.
    b.add(
        "else if after if let in a statement chain",
        M"(fn tail(o: Option<u32>, c: bool, p: Option<u32>) u32 {
    let mut r: u32 = 0;
    if let Some(x) = o {
        r = x;
    } else if let Some(y) = p {
        r = y + 100;
    } else if c {
        r = 2;
    }
    return r;
}
fn value(o: Option<u32>, c: bool) u32 {
    return if let Some(x) = o {
        x
    } else if c {
        4
    } else {
        5
    };
}
fn main() i32 {
    let t = tail(Some(10), false, None) + tail(None, true, None) + tail(None, false, Some(20)) + tail(None, false, None);
    let w = value(Some(1), false) + value(None, true) + value(None, false);
    return (t + w) as i32 - 142;
})",
        0,
    );
    // `&x[a..b]` is a `[]T` and `&mut x[a..b]` a `[]mut T`, and `x[a..b]` is the mutable sub-view
    // where a `[]mut T` is expected (an argument, an annotated `let`, a method only `[]mut T` has),
    // on an array, a vector, a mutable view and a string.
    b.add(
        "sub-views passed to view parameters",
        M"(fn s(a: []i32) i32 {
    let mut t = 0;
    for x in a {
        t += x;
    }
    return t;
}
fn m(a: []mut i32, k: i32) {
    for i in 0..a.len() {
        a[i] += k;
    }
}
fn sub(a: []mut i32) {
    m(&mut a[1..], 100);
    m(a[2..], 1000);
}
fn bytes(t: str) usize {
    return t.len();
}
fn main() i32 {
    let mut arr: [i32; 4] = [1, 2, 3, 4];
    m(&mut arr[1..3], 10);
    m(arr[0..1], 20);
    let mut v = Vector::<i32>::new();
    v.push(5);
    v.push(6);
    v.push(7);
    m(&mut v[0..2], 1);
    let w: []mut i32 = v[2..];
    w[0] = 70;
    sub(&mut v[0..]);
    let mut b = Vector::<u8>::new();
    b.push(0);
    b.push(0);
    b.push(0);
    let o: [u8; 2] = [50, 60];
    b[1..].copy_from_slice(o[0..]);
    let st = String::from("hello");
    if s(&arr[0..2]) != 33 || arr[2] != 13 || s(&v[1..]) != 1277 || v[0] != 6 || bytes(&st[1..4]) != 3 || b[2] != 60 {
        return 1;
    }
    return 0;
})",
        0,
    );
    b.add(
        "type info of a type parameter in a local constant",
        "struct A { pub x: i32, pub y: u8 }\nextend A {\n    fn hello(self: &A) i32 { return 1; }\n}\nfn f<T>() usize {\n    const C: usize = Reflect::type_info::<T>().size;\n    const M: bool = Reflect::type_info::<T>().method(\"hello\").is_some();\n    const K: usize = Reflect::type_info::<T>().fields.len;\n    return C + (if M { 100usize } else { 0usize }) + K * 1000;\n}\nfn main() i32 {\n    return (f::<A>() - 2108 + f::<i32>() - 4) as i32;\n}\n",
        0,
    );
    b.add(
        "a divided array length of a field",
        "struct A<const N: usize> {\n    c: [u64; N / 64],\n    d: [u64; (N + 63) / 64],\n}\nextend<const N: usize> A<N> {\n    pub fn new() A<N> {\n        let c: [u64; N / 64] = [0u64; N / 64];\n        let d: [u64; (N + 63) / 64] = [0u64; (N + 63) / 64];\n        return A::<N> { c: c, d: d };\n    }\n    pub fn get(self: &A<N>) [u64; N / 64] {\n        return self.c;\n    }\n}\nfn main() i32 {\n    let x = A::<128>::new();\n    return x.get()[1] as i32;\n}\n",
        0,
    );
    b.add(
        "a unit variant twice in a tuple pattern",
        "enum Col { Red, Blue }\nfn f(a: Col, b: Col) i32 {\n    return switch (a, b) {\n        (Red, Red) => 1,\n        (Blue, Blue) => 2,\n        _ => 0,\n    };\n}\nfn both(a: Option<i32>, b: Option<i32>) i32 {\n    return switch (a, b) {\n        (None, None) => 3,\n        _ => 0,\n    };\n}\nfn main() i32 {\n    return f(Col::Blue, Col::Blue) + both(Option::<i32>::None, Option::<i32>::None) - 5;\n}\n",
        0,
    );
    b.add(
        "a block closure's result from its bound or its returns",
        "fn call<T, F: fn() T>(f: F) T {\n    return f();\n}\nfn twice(f: fn(i32) i32, x: i32) i32 {\n    return f(f(x));\n}\nfn main() i32 {\n    let b: i32 = call(|| {\n        return 6;\n    });\n    let c = call(|| {\n        if b > 100 {\n            return 1u8;\n        }\n        return 2u8;\n    });\n    let d = twice(|x: i32| {\n        return x + 1;\n    }, 3);\n    let mut n = 0;\n    let g = || {\n        n += 1;\n    };\n    g();\n    return b + c as i32 + d + n - 14;\n}\n",
        0,
    );
    b.add(
        "two functions of one signature join",
        "fn apply<F: fn(i64) i64>(x: i64, f: F) i64 {\n    return f(x);\n}\nfn f1(x: i64) i64 { return x + 1; }\nfn f2(x: i64) i64 { return x * 100; }\nfn main() i32 {\n    let r: i64 = 3;\n    let h = if r > 0 { f2 } else { f1 };\n    let k = if r < 0 { f2 } else { f1 };\n    return (h(5) + apply(5, k) - 506) as i32;\n}\n",
        0,
    );
    b.add(
        "into() as a call argument",
        "struct A { pub v: i32 }\nstruct B { pub v: i32 }\nextend B as From<A> {\n    pub fn from(value: A) B { return B { v: value.v }; }\n}\nstruct C { pub k: i32 }\nextend C {\n    fn take(self: &C, b: B, x: i32) i32 { return b.v + x + self.k; }\n}\nfn take_b(b: B) i32 {\n    return b.v;\n}\nfn main() i32 {\n    let c = C { k: 1 };\n    return c.take(A { v: 2 }.into(), 3) + take_b(A { v: 4 }.into()) - 10;\n}\n",
        0,
    );
    b.add(
        "a dyn method returning a dyn of its own interface",
        "pub interface Link {\n    fn next(self: &Self) Option<&dyn Link>;\n    fn val(self: &Self) i32;\n}\nstruct N { pub v: i32, pub nx: *const N }\nextend N as Link {\n    fn next(self: &N) Option<&dyn Link> {\n        if self.nx == null {\n            return Option::<&dyn Link>::None;\n        }\n        let r: &dyn Link = unsafe &*self.nx;\n        return Option::<&dyn Link>::Some(r);\n    }\n    fn val(self: &N) i32 { return self.v; }\n}\nfn sum(l: &dyn Link) i32 {\n    let mut s = l.val();\n    let mut cur = l.next();\n    for _ in 0..16 {\n        if cur.is_none() {\n            break;\n        }\n        let c = cur.unwrap();\n        s += c.val();\n        cur = c.next();\n    }\n    return s;\n}\nfn main() i32 {\n    let b = N { v: 2, nx: null };\n    let a = N { v: 1, nx: &b };\n    return sum(&a) - 3;\n}\n",
        0,
    );
}

// A borrow made through `&'a dyn I` is the referent's, as through `&'a T`; a closure tying its
// result to its argument meets `F: fn(T) Option<U>`, and the call relates the two; an accessor
// indexing a raw-pointer field is not tied to `self`, as its dereference form is not.
@test
fn borrow_relations_through_dyn_bounds_and_raw_fields() {
    h::expect_ok(
        "a borrow through &'a dyn",
        "pub interface Named {\n    fn name(self: &Self) &i32;\n}\npub struct K { pub v: i32 }\npub struct Holder<'a> { pub r: &'a i32 }\nfn keep<'a>(h: &mut Holder<'a>, e: &'a dyn Named) {\n    h.r = e.name();\n}\nfn get<'a>(e: &'a dyn Named) &'a i32 {\n    return e.name();\n}\nextend K as Named {\n    pub fn name(self: &K) &i32 { return &self.v; }\n}\nfn main() i32 {\n    let k = K { v: 3 };\n    let z = 0;\n    let mut h = Holder { r: &z };\n    keep(&mut h, &k);\n    return *h.r + *get(&k) - 6;\n}\n",
    );
    h::expect_err_msg(
        "a borrow through a dyn view outlives its referent",
        "pub interface Named {\n    fn name(self: &Self) &i32;\n}\npub struct K { pub v: i32 }\nextend K as Named {\n    pub fn name(self: &K) &i32 { return &self.v; }\n}\nfn main() i32 {\n    let z = 0;\n    let mut r = &z;\n    {\n        let k = K { v: 3 };\n        let d: &dyn Named = &k;\n        r = d.name();\n    }\n    return *r - 3;\n}\n",
        "does not live long enough",
    );
    h::expect_ok(
        "a closure returning its borrowed argument",
        "fn fm<T, U, F: fn(T) Option<U>>(x: T, f: F) Option<U> {\n    return f(x);\n}\nfn main() i32 {\n    let s = String::from_str(\"abc\");\n    let o = fm(&s, |s: &String| Option::<&String>::Some(s));\n    return (o.unwrap().len() as i32) - 3;\n}\n",
    );
    h::expect_err_msg(
        "the call relates the bound's type parameters",
        "fn fm<T, U, F: fn(T) Option<U>>(x: T, f: F) Option<U> {\n    return f(x);\n}\nfn main() i32 {\n    let z = String::from_str(\"zz\");\n    let mut o = Option::<&String>::Some(&z);\n    {\n        let s = String::from_str(\"abc\");\n        o = fm(&s, |q: &String| Option::<&String>::Some(q));\n    }\n    return (o.unwrap().len() as i32) - 3;\n}\n",
        "does not live long enough",
    );
    h::expect_ok(
        "an index of a raw-pointer field",
        "struct It<'a> {\n    pub data: *const i32,\n    pub idx: usize,\n}\nextend<'a> It<'a> {\n    fn by_deref(self: &mut It<'a>) &'a i32 {\n        return unsafe &*(self.data + self.idx);\n    }\n    fn by_index(self: &mut It<'a>) &'a i32 {\n        return &unsafe self.data[self.idx];\n    }\n}\nfn main() i32 {\n    let a: [i32; 2] = [1, 2];\n    let mut it = It { data: &a[0], idx: 1 };\n    return *it.by_deref() + *it.by_index() - 4;\n}\n",
    );
}

// `Self` of a foreign extend whose target has a lifetime and a defaulted type parameter is the
// receiver's instance, not the default.
@test
fn foreign_self_with_a_defaulted_parameter() {
    let p = cli::proj_new();
    p.mkfile(
        "wmod.spc",
        "pub struct D {}\npub struct E {}\n\npub struct W<'a, T = D> {\n    pub p: *const T,\n}\n\nextend<'a, T> W<'a, T> {\n    pub fn make() Self {\n        return W::<T> { p: null };\n    }\n}\n",
    );
    p.mkfile("main.spc", "import wmod as *;\n\nfn main() i32 {\n    let a: W<E> = W::<E>::make();\n    return 0;\n}\n");
    let r = p.compile("main.spc");
    assert(r.ok(), "W::<E>::make() is a W<E>");
}

fn tuple_let_mut_elements_cases(b: &mut h::ExitBatch) {
    b.add(
        "mut element in a tuple destructure is assignable",
        "fn main() i32 { let (mut a, b) = (1, 2); a = 10; return (a + b) - 12; }\n",
        0,
    );
}

@test
fn exit_cases_02() {
    let mut b = h::ExitBatch::new();
    braced_enum_const_arguments_cases(&mut b);
    repeat_literals_take_the_expected_element_type_cases(&mut b);
    closures_cases(&mut b);
    return_region_escapes_cases(&mut b);
    results_are_tuples(&mut b);
    conformance_methods_are_interface_members_cases(&mut b);
    reference_casts_keep_the_referent_type_cases(&mut b);
    reference_arguments_bind_pointer_parameters_cases(&mut b);
    field_lifetime_positions_cases(&mut b);
    tuple_lifetime_elision_cases(&mut b);
    anonymous_lifetime_is_elided_cases(&mut b);
    return_lifetime_elided_inputs_cases(&mut b);
    call_universal_regions_cases(&mut b);
    universal_region_flow_cases(&mut b);
    static_parameter_borrows_cases(&mut b);
    loan_scope_at_block_entry_cases(&mut b);
    generic_fn_as_value_cases(&mut b);
    b.run();
}

@test
fn exit_cases_03() {
    let mut b = h::ExitBatch::new();
    array_slice_view_borrows_cases(&mut b);
    static_receiver_autoref_cases(&mut b);
    local_member_regions_cases(&mut b);
    self_in_callee_signature_cases(&mut b);
    function_type_lifetimes_cases(&mut b);
    const_generic_array_layout_cases(&mut b);
    split_init_reference_to_free_cases(&mut b);
    arch_gate_rejects_cases(&mut b);
    platform_gate_rejects_cases(&mut b);
    gated_static_assert_cases(&mut b);
    array_literals_adopt_the_element_type_cases(&mut b);
    branch_types_unify_literals_and_divergence_cases(&mut b);
    zero_length_arrays_cases(&mut b);
    b.run();
}

@test
fn exit_cases_04() {
    let mut b = h::ExitBatch::new();
    extend_targets_solve_their_parameters_cases(&mut b);
    inference_from_bounds_needs_one_conformance_cases(&mut b);
    scalar_union_members_reinterpret_at_compile_time_cases(&mut b);
    deep_reference_stores_cases(&mut b);
    owned_dyn_is_static_at_boundaries_cases(&mut b);
    closure_argument_and_lifetime_regions_cases(&mut b);
    mut_view_sub_slices_reborrow_cases(&mut b);
    store_into_parameter_field_container_cases(&mut b);
    packed_struct_fields_cases(&mut b);
    owning_constants_cases(&mut b);
    const_generic_expressions_cases(&mut b);
    b.run();
}

@test
fn callable_value_coerces_view_arguments() {
    h::expect_ok(
        "fn pointer and closure coerce &Vector, &mut Vector, and array to slice views",
        M"(fn sum_slice(xs: []i32) i32 {
    let mut t: i32 = 0;
    for i in 0..xs.len() {
        t += xs[i];
    }
    return t;
}
fn bump_first(xs: []mut i32) {
    if xs.len() > 0 {
        xs[0] += 1;
    }
}
fn apply_ro(f: fn([]i32) i32, a: [i32; 3]) i32 {
    let mut v = Vector::<i32>::new();
    v.push(10);
    v.push(20);
    return f(&v) + f(a);
}
fn apply_mut(f: fn([]mut i32)) i32 {
    let mut v = Vector::<i32>::new();
    v.push(10);
    f(&mut v);
    return v[0];
}
fn main() i32 {
    let mut v = Vector::<i32>::new();
    v.push(10);
    v.push(20);
    let a: [i32; 3] = [1, 2, 3];
    let c = |xs: []i32| sum_slice(xs);
    let g: fn([]mut i32) = bump_first;
    g(&mut v);
    return apply_ro(sum_slice, a) + apply_mut(bump_first) + c(&v) - 78;
}
)",
    );
    h::expect_err_msg(
        "callable value rejects immutable &Vector for []mut i32 parameter",
        M"(fn bump(xs: []mut i32) {
    if xs.len() > 0 { xs[0] += 1; }
}
fn main() i32 {
    let f: fn([]mut i32) = bump;
    let v = Vector::<i32>::new();
    f(&v);
    return 0;
}
)",
        "mismatched types",
    );
}

@test
fn exit_cases_05() {
    let mut b = h::ExitBatch::new();
    core_value_regressions_cases(&mut b);
    results_are_values(&mut b);
    interface_call_stores_cases(&mut b);
    raw_pointer_no_auto_deref_cases(&mut b);
    interior_mutability_stores_cases(&mut b);
    reflection_bounds_of_method_instances_cases(&mut b);
    tuple_let_mut_elements_cases(&mut b);
    b.run();
}
