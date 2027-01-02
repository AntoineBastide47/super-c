// Generics, interfaces, conformances, `extend` resolution, `dyn`, reflection bounds,
// and batched `ExitBatch` typechecker tests.
import tests::frontend::typechecker_test::helpers as *;
import tests::harness as h;
import tests::cli_harness as cli;
import driver_shim as shim;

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

fn repeat_literals_take_the_expected_element_type_cases(b: &mut h::ExitBatch) {
    b.add(
        "a repeat literal for a symbolic-length field",
        "struct S<const N: usize> { pub a: [u8; N] }\nstruct U<const N: usize> { pub a: [u16; N], pub b: u8 }\nfn mk<const N: usize>() S<N> { return S::<N> { a: [250; N] }; }\nfn mk2<const N: usize>() U<N> { return U::<N> { a: [60000; N], b: 1 }; }\nfn ret<const N: usize>() [u8; N] { return [4; N]; }\nfn main() i32 {\n    let s = mk::<3>();\n    let u = mk2::<2>();\n    let r = ret::<2>();\n    static_assert(sizeof(s) == 3);\n    static_assert(sizeof(u) == 6);\n    if s.a[2] != 250 || u.a[1] != 60000 || r[1] != 4 { return 1; }\n    return 0;\n}\n",
        0,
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

fn closures_cases(b: &mut h::ExitBatch) {
    b.add(
        "a closure reading an owning capture borrows it through a plain fn bound",
        "fn apply<F: fn(i32) i32>(x: i32, f: F) i32 { return f(x); }\nfn main() i32 {\n  let s: String = String::from_str(\"hi\");\n  return apply(1, |x: i32| x + s.len() as i32);\n}\n",
        3,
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

fn const_pointers_never_become_mut_cases(b: &mut h::ExitBatch) {
    // The program imports std::mem::ptr, which the in-process compile does not load: a build.
    b.add(
        "the explicit conversion",
        "import std::mem::ptr;\nfn main() i32 { let mut x: i32 = 1; let p = &x as *const i32; let q = ptr::cast_mut(p); let r = ptr::cast_const(q); let w = ptr::from_addr_mut::<i32>((&mut x as *mut i32) as usize); unsafe *w = 2; return unsafe *r - 2; }\n",
        0,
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
        "Self in non-receiver parameter is not dyn-compatible",
        "interface Eqy { fn same(self: &Self, other: &Self) bool; }\nstruct S { pub v: i32 }\nextend S as Eqy { pub fn same(self: &S, other: &S) bool { return self.v == other.v; } }\nfn main() i32 { let s = S { v: 1 }; let d: &dyn Eqy = &s; return 0; }\n",
        "not dyn-compatible",
    );
    h::expect_err_msg(
        "by-value self cannot be called through &dyn",
        "interface Sink { fn consume(self: Self) i32; }\nstruct S { pub v: i32 }\nextend S as Sink { pub fn consume(self: S) i32 { return self.v; } }\nfn main() i32 { let s = S { v: 1 }; let d: &dyn Sink = &s; return d.consume(); }\n",
        "cannot call a by-value 'self' method",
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

fn return_region_escapes_cases(b: &mut h::ExitBatch) {
    // A pattern that destructures a reference payload binds by reference (a Copy payload too) and
    // borrows from the reference's origin: `self` here, a local there.
    b.add(
        "returning a binding under Option<&T> borrows from self",
        "enum J { S(String), Num(f64) }\nstruct H { pub j: J }\nextend H {\n    fn get(self: &H) Option<&J> {\n        return Option::<&J>::Some(&self.j);\n    }\n    fn name(self: &H) str {\n        if let Some(S(s)) = self.get() {\n            return s.as_str();\n        }\n        return \"none\";\n    }\n    fn num(self: &H) f64 {\n        if let Some(Num(n)) = self.get() {\n            return *n;\n        }\n        return 0.0;\n    }\n}\nfn main() i32 {\n    let h = H { j: J::S(String::from_str(\"abc\")) };\n    let g = H { j: J::Num(2.0) };\n    if h.name().len() != 3 || g.num() != 2.0 || g.name().len() != 4 {\n        return 1;\n    }\n    return 0;\n}\n",
        0,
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

fn reference_casts_keep_the_referent_type_cases(b: &mut h::ExitBatch) {
    b.add(
        "the referent's pointer, then a pointer cast",
        "fn main() i32 {\n    let mut x: u32 = 0;\n    let p = ((&mut x) as *mut u32) as *mut u8;\n    unsafe *p = 7;\n    let a: [u8; 4] = [1, 2, 3, 4];\n    let q = (&a[1]) as *const u8;\n    let r = (&a) as *const [u8; 4];\n    return (x as i32 - 7) + (unsafe *q as i32 - 2) + (unsafe (*r)[3] as i32 - 4);\n}\n",
        0,
    );
}

fn reference_arguments_bind_pointer_parameters_cases(b: &mut h::ExitBatch) {
    b.add(
        "a reference binds *const T",
        "fn rd<T: Copy>(p: *const T) T { return unsafe *p; }\nfn wr<T: Copy>(p: *mut T, v: T) { unsafe *p = v; }\nfn main() i32 {\n    let x: u64 = 5;\n    let mut y: u16 = 0;\n    wr(&mut y, 7);\n    return (rd(&x) - 5) as i32 + (y - 7) as i32;\n}\n",
        0,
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

fn field_lifetime_positions_cases(b: &mut h::ExitBatch) {
    b.add(
        "declared and 'static lifetimes in slice, tuple and aggregate fields are accepted",
        "const G: [u8; 2] = [1u8, 2u8];\nstruct A<'a> { pub s: []'a u8, pub t: (i32, &'a u8), pub u: Slice<'static, u8> }\nfn main() i32 {\n    let x: [u8; 1] = [7u8];\n    let a = A { s: x[0..1], t: (1, &x[0]), u: G[0..2] };\n    return (a.s[0] + *a.t.1) as i32 - 14 + a.u.len() as i32 - 2;\n}\n",
        0,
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

fn anonymous_lifetime_is_elided_cases(b: &mut h::ExitBatch) {
    b.add(
        "'_ in single-input signatures and in an extend header is accepted",
        "struct R<'a> { pub r: &'a i32 }\nextend R<'_> { pub fn peek(self: &Self) &'_ i32 { return self.r; } }\nfn one(a: &'_ i32) &'_ i32 { return a; }\nfn mk(x: &'_ i32) R<'_> { return R { r: x }; }\nfn main() i32 {\n    let x = 7;\n    let r = mk(&x);\n    return *one(&x) + *r.peek() - 14;\n}\n",
        0,
    );
}

fn return_lifetime_elided_inputs_cases(b: &mut h::ExitBatch) {
    b.add(
        "'static outlives a named and an elided output",
        "const G: u8 = 1;\nfn st<'a>(a: &'a u8, b: &'static u8) &'a u8 { let _ = a; return b; }\nstruct S { pub v: u8 }\nextend S { pub fn get(self: &Self, b: &'static u8) &u8 { return b; } }\nfn main() i32 {\n    let x = 1u8;\n    let s = S { v: 0u8 };\n    return (*st(&x, &G) + *s.get(&G)) as i32 - 2;\n}\n",
        0,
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

fn universal_region_flow_cases(b: &mut h::ExitBatch) {
    b.add(
        "fields, copies, reborrows, implied and declared bounds and 'static that honour the signature",
        "struct P<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }\nstruct Q<'a, 'b> { pub p: P<'a, 'b>, pub z: &'b i32 }\nstruct H<'z> { pub r: &'z i32 }\nstruct Slot<'c> { pub r: &'c i32 }\nconst G: i32 = 3;\nfn put<'y>(v: &mut Vector<&'y i32>, e: &'y i32) { v.push(e); }\nfn first<'a, 'b>(p: P<'a, 'b>) &'a i32 { return p.x; }\nfn nested<'a, 'b>(q: &Q<'a, 'b>) &'a i32 {\n    let r = q.p.x;\n    return r;\n}\nfn inner<'a, 'b>(x: &'a &'b i32) &'b i32 { return *x; }\nfn outl<'a, 'b: 'a>(a: &'a i32, b: &'b i32) &'a i32 {\n    let _ = a;\n    let c = b;\n    return c;\n}\nfn field<'z>(s: &H<'z>) &'z i32 { return s.r; }\nfn fill<'x>(w: &mut Vector<&'x i32>, s: &H<'x>) {\n    let b = s.r;\n    put(w, b);\n    w.push(b);\n}\nfn set<'c>(s: &mut Slot<'c>, x: &'c i32) {\n    let y = x;\n    let t = &mut *s;\n    t.r = y;\n    s.r = &G;\n}\nextend<'a, 'b> P<'a, 'b> {\n    pub fn gy(self: &Self) &'b i32 { return self.y; }\n    pub fn sx(self: &mut Self, v: &'a i32) { self.x = v; }\n}\nfn main() i32 {\n    let a = 1;\n    let b = 2;\n    let mut p = P { x: &a, y: &b };\n    p.sx(&b);\n    let q = Q { p: P { x: &a, y: &b }, z: &b };\n    let h = H { r: &a };\n    let mut v = Vector::<&i32>::new();\n    fill(&mut v, &h);\n    let mut s = Slot { r: &a };\n    set(&mut s, &b);\n    let rb = &b;\n    return *first(p) + *nested(&q) + *inner(&rb) + *outl(&a, &b) + *field(&h) + *v[1] + *s.r + *p.gy() - 14;\n}\n",
        0,
    );
}

fn static_parameter_borrows_cases(b: &mut h::ExitBatch) {
    b.add(
        "a constant's and a static's borrows are 'static",
        "fn keep(r: &'static u8) { let _ = r; }\nconst G: u8 = 1;\nstatic mut S: u8 = 2;\nfn pass(r: &'static u8) {\n    let c = r;\n    keep(c);\n}\nfn main() i32 {\n    keep(&G);\n    unsafe keep(&S);\n    pass(&G);\n    return 0;\n}\n",
        0,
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

// The programs of `arm_values_borrow_temporaries` read their arms' values to the expected results.
fn arm_value_programs(b: &mut h::ExitBatch) {
    b.add("views of block arms' literals", ARM_VIEWS, 0);
    b.add("arm values that borrow owning temporaries, and a dyn arm", ARM_OWNED, 0);
}

fn static_receiver_autoref_cases(b: &mut h::ExitBatch) {
    b.add(
        "a constant receiver and a `&'static` reference",
        "struct S { pub v: i32 }\nextend S {\n    pub fn k(self: &'static Self) i32 { return self.v; }\n}\nconst G: S = S { v: 3 };\nfn h(r: &'static S) i32 {\n    return r.k();\n}\nfn main() i32 {\n    return G.k() + h(&G) - 6;\n}\n",
        0,
    );
}

fn local_member_regions_cases(b: &mut h::ExitBatch) {
    b.add(
        "members, copies, destructuring and member-wise stores that honour the signature",
        "struct P<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }\nfn f1<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 {\n    let t = (a, b);\n    return t.0;\n}\nfn f2<'a, 'b>(a: &'a i32, b: &'b i32) P<'a, 'b> {\n    let p = P { x: a, y: b };\n    return p;\n}\nfn f3<'a, 'b>(p: &mut P<'a, 'b>, a: &'a i32, b: &'b i32) {\n    *p = P { x: a, y: b };\n}\nfn f4<'a, 'b>(a: &'a i32, b: &'b i32) &'b i32 {\n    let p = P { x: a, y: b };\n    let q = p;\n    let (_x, y) = (q.x, q.y);\n    return y;\n}\nfn main() i32 {\n    let x = 1;\n    let y = 2;\n    let mut p = f2(&x, &y);\n    f3(&mut p, &y, &x);\n    return *f1(&x, &y) + *p.x + *f4(&x, &y) - 5;\n}\n",
        0,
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

fn function_type_lifetimes_cases(b: &mut h::ExitBatch) {
    b.add(
        "a function type with sixteen positions and eight lifetimes chosen at each call",
        "fn pick<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h>(pa: &'a i32, pb: &'b i32, pc: &'c i32, pd: &'d i32, pe: &'e i32, pf: &'f i32, pg: &'g i32, ph: &'h i32, qa: &'a i32, qb: &'b i32, qc: &'c i32, qd: &'d i32, qe: &'e i32, qf: &'f i32, qg: &'g i32, qh: &'h i32) &'h i32 { return qh; }\nfn main() i32 {\n    let f: for<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h> fn(&'a i32, &'b i32, &'c i32, &'d i32, &'e i32, &'f i32, &'g i32, &'h i32, &'a i32, &'b i32, &'c i32, &'d i32, &'e i32, &'f i32, &'g i32, &'h i32) &'h i32 = pick;\n    let x = 7;\n    let r: &i32;\n    {\n        let y = 1;\n        r = f(&y, &y, &y, &y, &y, &y, &y, &x, &y, &y, &y, &y, &y, &y, &y, &x);\n    }\n    return *r - 7;\n}\n",
        0,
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
const OWNING_TAG_DECL: str = "pub struct Tag {}\nextend Tag as Allocator {\n    spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }\n    pub unsafe const fn alloc(self: &mut Tag, size: usize, align: usize) *mut void { return unsafe Global {}.alloc(size, align); }\n    pub unsafe const fn realloc(self: &mut Tag, p: *mut void, o: usize, n: usize, a: usize) *mut void { return unsafe Global {}.realloc(p, o, n, a); }\n    pub unsafe const fn dealloc(self: &mut Tag, p: *mut void, s: usize, a: usize) void { unsafe Global {}.dealloc(p, s, a); }\n}\nextend Tag as Default { pub const fn default() Tag { return Tag {}; } }\n";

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
        format(
            "{}fn mk() Vector<i32, Tag> {{\n    let mut v = Vector::<i32, Tag>::new();\n    v.push(7);\n    return v;\n}}\nconst V: Vector<i32, Tag> = mk();\nfn main() i32 {{ return (V.len() as i32) - 1; }}\n",
            OWNING_TAG_DECL,
        ).as_str(),
        0,
    );
    b.add(
        "a local constant's value takes the declared type",
        "fn main() i32 {\n    const V: Vector<i32> = [1, 2].into();\n    return V.len() as i32 - 2;\n}\n",
        0,
    );
    b.add(
        "allocators stored as DATA are not the container's allocator",
        format(
            "{}fn mk() Vector<Pool> {{\n    let mut v = Vector::<Pool>::new();\n    v.push(Pool {{ used: 3 }});\n    return v;\n}}\nconst V: Vector<Pool> = mk();\nfn main() i32 {{ return (V.len() as i32) - 1; }}\n",
            OWNING_POOL_DECL,
        ).as_str(),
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

fn platform_gate_rejects_cases(b: &mut h::ExitBatch) {
    b.add(
        "an unknown platform gates its item away",
        "@platform(solaris)\nfn f() i32 { return no_such_name; }\n@platform(!solaris)\nfn g() i32 { return 0; }\nfn main() i32 { return g(); }\n",
        0,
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
    const I: str = "interface I<A> { fn put(self: &Self, a: A) i32; }\ninterface J<B>: I<B> { fn j(self: &Self) i32; }\nstruct F { pub x: i32 }\nextend F as I<i32> { pub fn put(self: &F, a: i32) i32 { return a; } }\n";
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
    h::expect_ok(
        "a generic method without Self in bounds is dyn-compatible",
        format(
            "{}fn main() i32 {{ let c = C {{ k: 1 }}; let d: &dyn Conv = &c; let b: B = d.conv::<B>(2); return b.v; }}\n",
            HEAD,
        ).as_str(),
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

fn deep_reference_stores_cases(b: &mut h::ExitBatch) {
    b.add(
        "a deep store of a long enough borrow",
        "fn put<'a, 'b, 'c>(x: &'c mut &'b mut &'a i32, y: &'a i32) { **x = y; }\nconst K: i32 = 0;\nfn main() i32 {\n    let b = Box::<i32>::new(52);\n    let mut out: &i32 = &K;\n    let mut m = &mut out;\n    put(&mut m, &*b);\n    let mm = &mut m;\n    **mm = &*b;\n    return *out - 52;\n}\n",
        0,
    );
}

fn interface_call_stores_cases(b: &mut h::ExitBatch) {
    let mut s3 = String::from_str(INTERFACE_CALL_STORES_DECLS);
    s3.push_str(
        "fn call<'a, T: Put<'a>>(t: &mut T, x: &'a i32) { t.put(x); }\nfn main() i32 {\n    let b = Box::<i32>::new(52);\n    let mut h = H { r: &K };\n    call(&mut h, &*b);\n    let d: &mut dyn Put = &mut h;\n    d.put(&*b);\n    return h.get() - 52;\n}\n",
    );
    b.add("stores of long enough borrows", &s3, 0);
}

fn owned_dyn_is_static_at_boundaries_cases(b: &mut h::ExitBatch) {
    b.add(
        "a local boxed closure borrowing a local",
        "fn main() i32 {\n    let a = 10;\n    let ra = &a;\n    let g: Box<dyn fn() i32> = Box::new(|| *ra);\n    return g() - 10;\n}\n",
        0,
    );
}

fn closure_argument_and_lifetime_regions_cases(b: &mut h::ExitBatch) {
    b.add(
        "a closure's borrow of a capture it does not own ends at its last call",
        "fn put<'h>(h: &'h i32) i32 {\n    let mut v: Vector<&'h i32> = Vector::new();\n    let mut n = 0;\n    let mut k = |w: &'h i32| {\n        v.push(w);\n        n += 1;\n    };\n    k(h);\n    return n;\n}\nfn main() i32 {\n    let mut v: Vector<i32> = Vector::new();\n    let mut n = 0;\n    let mut k = || {\n        v.push(1);\n        n += 1;\n    };\n    k();\n    let x = 1;\n    return n - put(&x);\n}\n",
        0,
    );
}

fn interior_mutability_stores_cases(b: &mut h::ExitBatch) {
    b.add(
        "long enough borrows through a channel and a mutex",
        "import std::parallel::channel as *;\nimport std::parallel::sync as *;\nfn main() i32 {\n    let b = Box::<i32>::new(52);\n    let ch = Channel::<&i32>::unbounded();\n    let rx = ch.receiver();\n    let tx = ch.sender();\n    let _ = tx.send(&*b);\n    let r = rx.recv().unwrap();\n    let m = Mutex::<Vector<&i32>>::new(Vector::<&i32>::new());\n    {\n        let mut g = m.lock();\n        g.push(r);\n    }\n    let g = m.lock();\n    return **g.at(0) - 52;\n}\n",
        0,
    );
}

fn mut_view_sub_slices_reborrow_cases(b: &mut h::ExitBatch) {
    b.add(
        "a sub-view used before the outer view",
        "fn main() i32 {\n    let mut a: [i32; 4] = [1, 2, 3, 4];\n    let x: []mut i32 = a;\n    let y = x[1..3];\n    let s = y[0] + y[1];\n    x[0] = s;\n    return x[0] - 5;\n}\n",
        0,
    );
}

fn store_into_parameter_field_container_cases(b: &mut h::ExitBatch) {
    b.add(
        "a 'a borrow pushed into a Vector<&'a i32> field",
        "struct H<'a> { pub v: Vector<&'a i32> }\nextend<'a> H<'a> {\n    pub fn put(self: &mut Self, x: &'a i32) { self.v.push(x); }\n}\nfn put2<'a>(h: &mut H<'a>, x: &'a i32) { h.v.push(x); }\nfn main() i32 {\n    let a = 5;\n    let mut h = H { v: Vector::<&i32>::new() };\n    h.put(&a);\n    put2(&mut h, &a);\n    return **h.v.at(0) + **h.v.at(1) - 10;\n}\n",
        0,
    );
}

fn packed_struct_fields_cases(b: &mut h::ExitBatch) {
    b.add(
        "packed fields read by value and byte fields by reference",
        "@packed\nstruct P { pub tag: u8, pub v: i64 }\nfn main() i32 {\n    let p = P { tag: 1, v: 42 };\n    let t = &p.tag;\n    let v = p.v;\n    return (v - 41) as i32 - *t as i32;\n}\n",
        0,
    );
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
