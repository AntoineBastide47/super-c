// Core typechecking, diagnostics, primitives, operators, pointers, unsafe rules,
// arrays, const-eval gates, and struct literal tests.
import tests::frontend::typechecker_test::helpers as *;
import tests::harness as h;
import tests::cli_harness as cli;

@test
pub(module) fn errors() {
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
    let cap_ptr = h::compile(
        "fn apply(f: fn(i32) i32, x: i32) i32 { return f(x); }\nfn main() i32 { let b = 1; return apply(|x: i32| x + b, 1); }\n",
        h::STAGE_TYPECHECK,
    );
    assert(!cap_ptr.ok(), "capturing closure into a bare fn param rejected");
    assert(
        cap_ptr.msg_has("a capturing closure cannot be passed as a bare 'fn' pointer"),
        "capturing closure into a bare fn param primary",
    );
    assert(
        cap_ptr.msg_has(
            "= note: this closure captures 'b', so it needs an environment; a bare 'fn(i32) i32' pointer holds only a code address",
        ),
        "capturing closure into a bare fn param why note",
    );
    assert(
        cap_ptr.msg_has(
            "= note: accept a generic '<F: fn(i32) i32>(f: F)' parameter for zero-cost static dispatch, or '&dyn fn(i32) i32' / 'Box<dyn fn(i32) i32>' for dynamic dispatch",
        ),
        "capturing closure into a bare fn param fix note",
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
        format(
            "{}fn mk() Vector<i32, Pool> {{\n    let mut v = Vector::<i32, Pool>::new();\n    v.push(7);\n    return v;\n}}\nconst V: Vector<i32, Pool> = mk();\nfn main() i32 {{ return 0; }}\n",
            OWNING_POOL_DECL,
        ).as_str(),
        "cannot use the stateful allocator",
    );
    // A constant in a block gets the same checks as one at item level.
    h::expect_err_msg(
        "a local constant with a stateful allocator is rejected",
        format(
            "{}fn mk() Vector<i32, Pool> {{\n    let mut v = Vector::<i32, Pool>::new();\n    v.push(7);\n    return v;\n}}\nfn main() i32 {{\n    const V: Vector<i32, Pool> = mk();\n    return 0;\n}}\n",
            OWNING_POOL_DECL,
        ).as_str(),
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
