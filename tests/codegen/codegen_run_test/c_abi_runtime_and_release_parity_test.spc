// End-to-end runtime codegen tests for C ABI/FFI, atomics, runtime asserts,
// `dyn` aggregate erasure, and release/debug/C parity.
import tests::codegen::codegen_run_test::helpers as *;
import tests::harness as h;
import tests::cli_harness as cli;

// A `[T; N]` parameter is a VALUE: C hands the callee a pointer to the caller's array, so the C parameter is
// `const` (an array read through `&T` is a `const` object in C) and the callee copies the array on entry,
// whether or not it is `mut`: a write by the callee must not reach the caller, and a write to the caller's
// array during the call must not reach the callee. Cases call a function that is not inlined, so the
// parameter's C type is what the call must match.
fn array_param_cases(b: &mut h::ExitBatch) {
    b.add(
        "writing a mut array parameter leaves the caller's array alone",
        "fn f(mut a: [i32; 2]) i32 { a[0] = 9; return a[0]; }\nfn main() i32 {\n    let v: [i32; 2] = [3, 0];\n    let r = f(v);\n    return r - 9 + v[0] - 3;\n}\n",
        0,
    );
    b.add(
        "the copy is per call, not shared",
        "fn bump(mut a: [i32; 1]) i32 { a[0] = a[0] + 1; return a[0]; }\nfn main() i32 {\n    let v: [i32; 1] = [5];\n    return bump(v) + bump(v) - 12;\n}\n",
        0,
    );
    b.add(
        "a non-mut array parameter still reads the caller's elements",
        "fn sum(a: [i32; 3]) i32 { return a[0] + a[1] + a[2]; }\nfn main() i32 {\n    let v: [i32; 3] = [1, 2, 3];\n    return sum(v) - 6;\n}\n",
        0,
    );
    b.add(
        "a closure's mut array parameter leaves the caller's array alone",
        M"(fn main() i32 {
    let v: [i32; 2] = [3, 0];
    let c = fn(mut a: [i32; 2]) i32 { a[0] = 9; return a[0]; };
    return c(v) - 9 + v[0] - 3;
}
)",
        0,
    );
    b.add(
        "a parameter named like the entry copy of an array parameter builds",
        M"(@noinline
fn f(ids: [u8; 4], ids_p: u8, __sc_ap0: u8) u8 { return ids[1] + ids_p + __sc_ap0; }
fn main() i32 { return f([1, 2, 3, 4], 3, 4) as i32 - 9; }
)",
        0,
    );
    b.add(
        "a @blocking extern takes an array parameter",
        M"(extern "C" {
    @blocking
    fn sc_blk_sum(a: [u8; 4], n: usize) u8;
}
@export("sc_blk_sum")
fn impl_sum(a: [u8; 4], n: usize) u8 { return a[0] + a[3] + n as u8; }
struct Row { pub l: [u8; 4] }
fn g(r: &Row) u8 { return unsafe sc_blk_sum(r.l, 1); }
fn main() i32 {
    let r = Row { l: [1, 2, 3, 4] };
    return g(&r) as i32 - 6;
}
)",
        0,
    );
    b.add(
        "a function with &mut and []mut parameters beside an array parameter reads the array as passed",
        M"(struct Row { pub l: [u8; 4] }
@noinline
fn f(ids: [u8; 4], r: &mut Row, v: []mut u8) u8 {
    r.l[0] = 9;
    v[0] = 7;
    return ids[0];
}
fn main() i32 {
    let mut r = Row { l: [1, 2, 3, 4] };
    let mut x: [u8; 1] = [0];
    return f(r.l, &mut r, x) as i32 - 1 + r.l[0] as i32 - 9 + x[0] as i32 - 7;
}
)",
        0,
    );
    b.add(
        "nested array arguments reach a function, a function value, an extern value and a blocking extern",
        M"(extern "C" {
    @blocking
    fn sc_nb(m: [[u8; 2]; 2], n: usize) u8;
    fn sc_nx(m: [[u8; 2]; 2]) u8;
}
@export("sc_nb")
fn impl_nb(m: [[u8; 2]; 2], n: usize) u8 { return m[1][1] + n as u8; }
@export("sc_nx")
fn impl_nx(m: [[u8; 2]; 2]) u8 { return m[1][0]; }
struct Row { pub m: [[u8; 2]; 2] }
@noinline
fn f(m: [[u8; 2]; 2]) u8 { return m[0][1]; }
fn g(r: &Row) u8 {
    let p: fn([[u8; 2]; 2]) u8 = f;
    let q: fn([[u8; 2]; 2]) u8 = unsafe sc_nx;
    return f(r.m) + p(r.m) + unsafe sc_nb(r.m, 1) + unsafe sc_nx(r.m) + q(r.m);
}
fn main() i32 {
    let mut a: [[u8; 2]; 2] = [[1, 2], [3, 4]];
    a[0][0] = 1;
    let r = Row { m: a };
    return g(&r) as i32 - (2 + 2 + 5 + 3 + 3) + f(a) as i32 - 2;
}
)",
        0,
    );
    b.add(
        "a function with a []mut and an array parameter is a function value and an export",
        M"(struct Row { pub l: [u8; 4] }
@export("sc_arrview")
@noinline
fn f(ids: [u8; 4], v: []mut i32) u8 {
    v[0] = 5;
    return ids[2];
}
fn main() i32 {
    let r = Row { l: [1, 2, 3, 4] };
    let p: fn([u8; 4], []mut i32) u8 = f;
    let mut x: [i32; 1] = [0];
    return p(r.l, x) as i32 - 3 + x[0] - 5;
}
)",
        0,
    );
    b.add(
        "an array field read through a shared reference passes to a non-inlined callee",
        M"(struct Row { pub l: [u8; 4] }
@noinline
fn f(ids: [u8; 4], n: usize) u8 {
    let mut s: u8 = 0;
    for i in 0..n { s = s + unsafe ids[i]; }
    return s;
}
fn g(row: &Row) u8 { return f(row.l, 3); }
fn main() i32 {
    let r = Row { l: [1, 2, 3, 4] };
    return g(&r) as i32 - 6;
}
)",
        0,
    );
    b.add(
        "a write through &mut self does not reach an array argument read from self",
        M"(struct Row { pub l: [u8; 4] }
extend Row {
    @noinline
    fn put(self: &mut Row, ids: [u8; 4]) u8 {
        self.l[0] = 9;
        return ids[0];
    }
}
fn main() i32 {
    let mut r = Row { l: [1, 2, 3, 4] };
    return r.put(r.l) as i32 - 1 + r.l[0] as i32 - 9;
}
)",
        0,
    );
    b.add(
        "a write to a static does not reach an array argument read from it",
        M"(static mut G: [u8; 4] = [1, 2, 3, 4];
@noinline
fn f(ids: [u8; 4]) u8 {
    unsafe G[0] = 9;
    return ids[0];
}
fn main() i32 {
    return unsafe f(G) as i32 - 1 + unsafe G[0] as i32 - 9;
}
)",
        0,
    );
    b.add(
        "a function value and a closure take a const array argument",
        M"(struct Row { pub l: [u8; 4] }
@noinline
fn f(ids: [u8; 4]) u8 { return ids[1]; }
fn viaptr(row: &Row) u8 {
    let p: fn([u8; 4]) u8 = f;
    let c = |a: [u8; 4]| a[2];
    return p(row.l) + c(row.l);
}
fn main() i32 {
    let r = Row { l: [1, 2, 3, 4] };
    return viaptr(&r) as i32 - 5;
}
)",
        0,
    );
    b.add(
        "a dyn fn takes a const array argument",
        M"(struct Row { pub l: [u8; 4] }
fn viadyn(row: &Row, d: &dyn fn([u8; 4]) u8) u8 { return d(row.l); }
fn main() i32 {
    let r = Row { l: [1, 2, 3, 4] };
    let d = |a: [u8; 4]| a[3];
    return viadyn(&r, &d) as i32 - 4;
}
)",
        0,
    );
    b.add(
        "nested arrays and arrays of pointers read through a shared reference pass to a non-inlined callee",
        M"(struct Row { pub m: [[u8; 2]; 2], pub p: [*const u8; 2] }
@noinline
fn f(m: [[u8; 2]; 2], p: [*const u8; 2]) u8 { return m[1][1] + unsafe *p[1]; }
fn g(row: &Row) u8 { return f(row.m, row.p); }
fn main() i32 {
    let x: u8 = 5;
    let r = Row { m: [[1, 2], [3, 4]], p: [&x as *const u8, &x as *const u8] };
    return g(&r) as i32 - 9;
}
)",
        0,
    );
}

// A function-pointer type is its signature: substitution reaches its parameters and result, so a
// generic struct's `fn(T) T` field is `fn(i32) i32` in `W<i32>` whichever way the value is written
// (a turbofished generic fn, a closure, a plain fn, a pointer read from another field), inference
// takes the struct's arguments from it, and two spellings of one signature are one type (`Option`,
// `Vector` and array element types included). `dyn fn` signatures substitute the same way.
fn function_types_substitute_structurally(b: &mut h::ExitBatch) {
    b.add(
        "generic struct fields of function type",
        M"(struct W<T> { pub f: fn(T) T }
struct G<T> { pub get: fn(&T) Option<T> }
struct D<T> { pub f: Box<dyn fn(T) T> }
fn id<U>(x: U) U { return x; }
fn inc(x: i32) i32 { return x + 1; }
fn first(v: &i32) Option<i32> { return Option::Some(*v); }
fn apply<T>(w: &W<T>, x: T) T { return (w.f)(x); }
fn wrap<T>(f: fn(T) T) W<T> { return W { f: f }; }
fn run<T>(d: &D<T>, x: T) T { return (d.f)(x); }
fn main() i32 {
    let w1 = W { f: id::<i32> };
    let w2 = W::<i32> { f: id::<i32> };
    let w3 = W { f: |x: i32| x + 1 };
    let w4 = W { f: inc };
    let w5: W<i64> = W { f: id::<i64> };
    if w1.f(3) != 3 || w2.f(4) != 4 || w3.f(5) != 6 || w4.f(6) != 7 || w5.f(7) != 7 { return 1; }
    let g = w3.f;
    if g(1) != 2 { return 2; }
    if apply(&w4, 10) != 11 || apply(&w5, 20) != 20 { return 3; }
    let w6 = wrap(inc);
    if w6.f(0) != 1 { return 4; }
    let gg = G { get: first };
    let k = 9;
    if gg.get(&k).unwrap() != 9 { return 5; }
    let h = id::<i32>;
    if h(8) != 8 { return 6; }
    let d = D::<i32> { f: |x: i32| x * 2 };
    if run(&d, 21) != 42 { return 7; }
    let fs: [fn(i32) i32; 2] = [w1.f, w4.f];
    if fs[1](1) != 2 { return 8; }
    let mut v = Vector::<fn(i32) i32>::new();
    v.push(inc);
    let o: Option<fn(i32) i32> = Option::Some(id::<i32>);
    let p: Option<fn(i32) i32> = o;
    if (*v.at(0))(1) != 2 || p.unwrap()(5) != 5 { return 9; }
    return 0;
}
)",
        0,
    );
    // Generic bodies instantiate their function-pointer types per instance; a signature of more than
    // eight slots continues in a second record; `fn(..) void` is `fn(..)`.
    b.add(
        "function types under instantiation",
        M"(struct W<T> { pub f: fn(T) T }
fn id<U>(x: U) U { return x; }
fn mk<T>() W<T> { return W { f: id::<T> }; }
fn twice<T>(x: T, f: fn(T) T) T { let v = Vector::<fn(T) T>::new(); let _ = v; return f(f(x)); }
fn dbl(x: i64) i64 { return x * 2; }
fn inc(x: i32) i32 { return x + 1; }
fn nine(a: i32, b: i32, c: i32, d: i32, e: i32, f: i32, g: i32, h: i32, i: i32) i32 { return a + b + c + d + e + f + g + h + i; }
fn nop(x: i32) void { let _ = x; }
struct N { pub f: fn(i32, i32, i32, i32, i32, i32, i32, i32, i32) i32 }
fn gen9<T: Copy>(f: fn(T, T, T, T, T, T, T, T, T) T, x: T) T { return f(x, x, x, x, x, x, x, x, x); }
fn main() i32 {
    let a = mk::<i32>();
    let b = mk::<i64>();
    if a.f(3) != 3 || b.f(4) != 4 { return 1; }
    if twice(3, inc) != 5 || twice(3i64, dbl) != 12 { return 2; }
    let n = N { f: nine };
    if n.f(1, 1, 1, 1, 1, 1, 1, 1, 1) != 9 { return 3; }
    if gen9(nine, 2) != 18 { return 4; }
    let v1: fn(i32) = nop;
    let v2: fn(i32) void = v1;
    v2(1);
    let o: Option<fn(i32)> = Option::Some(v2);
    let _ = o;
    return 0;
}
)",
        0,
    );
}

// A tuple holding a function item takes the fn-pointer type its context names (an array of them has
// its written length), and a field whose type is a function item calls the stored value: nothing is
// passed as a receiver. A function item casts to a function-pointer type of its signature.
fn function_items_in_tuples_and_fields(b: &mut h::ExitBatch) {
    b.add(
        "function items in tuples, arrays and fields",
        M"(struct W<F> { pub f: F }
fn one() i32 { return 1; }
fn two() i32 { return 2; }
fn main() i32 {
    let t: [(i32, fn() i32); 2] = [(1, one), (2, two)];
    let t0 = t[0];
    if sizeof(t) != 2 * sizeof(t0) || t[1].1() != 2 || t[0].1() != 1 || t[1].0 != 2 { return 1; }
    let u = (1, one);
    let w = W { f: two };
    let g = two as fn() i32;
    let v = [(1, one), (2, one)];
    return u.1() + w.f() * 4 + g() * 16 + v[1].1() * 64;
}
)",
        105,
    );
}

// `Box::new(closure)` erases to `Box<dyn fn(..)>` as a boxed value erases to `Box<dyn I>`: the payload
// pointer moves into the fat value and the table frees the captures once. A function item erases to
// `dyn fn` too, owned or borrowed.
fn boxed_closures_erase_to_dyn_fn(b: &mut h::ExitBatch) {
    b.add(
        "Box::new(closure) as Box<dyn fn>",
        M"(fn apply(f: Box<dyn fn(i32) i32>, x: i32) i32 { return f(x); }
fn one() i32 { return 1; }
fn main() i32 {
    let b: Box<dyn fn(i32) i32> = Box::new(|x: i32| x + 1);
    let s = String::from_str("a heap string longer than twenty-three bytes");
    let c: Box<dyn fn(i32) i32> = Box::new(move |x: i32| x + s.len() as i32);
    let k = 5;
    let d = apply(Box::new(|x: i32| x * k), 3);
    let mut n = 0;
    {
        let m: Box<dyn fn()> = Box::new(|| { n += 2; });
        m();
        m();
    }
    let e: Box<dyn fn() i32> = Box::new(one);
    let r: &dyn fn() i32 = &one;
    return b(2) + c(0) - 44 + d - 15 + n - 4 + e() + r() - 2;
}
)",
        3,
    );
}

// An operand the checker widens computes at the result's width: `i32 * i64` does not truncate the
// i64 operand, and a const-generic expression with a constant past 32 bits keeps it.
fn widened_operands_compute_at_the_result_width(b: &mut h::ExitBatch) {
    b.add(
        "mixed-width arithmetic",
        M"(struct B<const M: i64> { pub x: i32 }
extend<const M: i64> B<M> { fn m(self: &Self) i64 { return M; } }
fn h<const K: i64>() i64 { let b = B::<{K + 5000000000}> { x: 1 }; return b.m(); }
fn main() i32 {
    let s: i32 = 1;
    let k: i64 = 5000000000;
    let a = s * k;
    let c: i64 = s + k;
    if a != 5000000000 || c != 5000000001 || h::<3>() != 5000000003 { return 1; }
    return 0;
}
)",
        0,
    );
}

// Compile-time evaluation reads a const-generic parameter in its declared type: signed comparisons,
// division and range patterns on i8, i64 arithmetic past 32 bits, and u64 values past i64::MAX.
fn const_generic_values_in_constant_evaluation(b: &mut h::ExitBatch) {
    b.add(
        "typed const parameters at compile time",
        M"(const fn neg<const N: i8>() bool { return N < 0; }
const fn half<const N: i8>() i8 { return N / 2; }
const fn wide<const N: i64>() i64 { return N * 2; }
const fn top<const N: u64>() bool { return N > 9223372036854775807; }
const fn cls<const N: i8>() i32 { return switch N { -128..=-1 => 1, _ => 0 }; }
static_assert(neg::<{-3}>() && !neg::<3>());
static_assert(half::<{-3}>() == -1);
static_assert(wide::<{-4000000000}>() == -8000000000);
static_assert(top::<18446744073709551615>() && !top::<5>());
static_assert(cls::<{-3}>() == 1 && cls::<3>() == 0);
fn main() i32 { return 0; }
)",
        0,
    );
}

// A constant built by a callee whose result instance is a const expression (`V<{N + M}>`) keeps the
// expression's value as its instance argument, so it is static data of its declared type.
fn constant_of_a_const_expression_instance(b: &mut h::ExitBatch) {
    b.add(
        "a V<{N + M}> constant",
        M"(struct V<const N: usize> { pub e: [i32; N] }
extend<const N: usize> V<N> {
    pub fn concat<const M: usize>(self: V<N>, b: V<M>) V<{N + M}> {
        let mut r = V::<{N + M}> { e: [0; N + M] };
        for i in 0..N { unsafe { r.e[i] = self.e[i]; } }
        for i in 0..M { unsafe { r.e[N + i] = b.e[i]; } }
        return r;
    }
}
const X: V<4> = V::<2> { e: [1, 2] }.concat(V::<2> { e: [3, 4] });
fn main() i32 { return X.e[0] + X.e[3] * 10; }
)",
        41,
    );
}

// A constant folds an operator whose extend has a parameter only its interface solves (`K`): the
// evaluator binds the extend's arguments the operator node names.
fn constant_of_a_keyed_operator(b: &mut h::ExitBatch) {
    b.add(
        "a keyed Mul in a constant",
        M"(struct M<const C: usize> { pub e: [i32; C] }
extend<const C: usize, const K: usize> M<C> as Mul<M<K>> {
    type Output = M<K>;
    pub fn mul(self: &M<C>, b: &M<K>) M<K> {
        let mut r = M::<K> { e: [0; K] };
        for k in 0..K { unsafe { r.e[k] = self.e[0] * b.e[k]; } }
        return r;
    }
}
const P: M<2> = M::<3> { e: [2, 0, 0] } * M::<2> { e: [3, 4] };
static_assert(P.e[1] == 8);
fn main() i32 { return P.e[0] + P.e[1] * 10; }
)",
        86,
    );
}

// A union member read through another scalar member of the same size reinterprets the bits in a
// constant as at run time: `f32_bits`, `f64_bits` and their inverses fold.
fn constant_union_puns(b: &mut h::ExitBatch) {
    b.add(
        "float bit puns in constants",
        M"(union P { pub u: u32, pub i: i32 }
const A: u32 = f32_bits(1.0f32);
const B: u64 = f64_bits(-0.0f64);
const C: f64 = f64_from_bits(0x3FF8000000000000);
const D: u32 = f32_bits(f32_from_bits(0x7F800001));
const E: i32 = P { u: 0xFFFFFFFF }.i;
static_assert(A == 0x3F800000 && B == 0x8000000000000000 && C == 1.5 && D == 0x7F800001 && E == -1);
fn main() i32 {
    let ok = A == f32_bits(1.0f32) && B == f64_bits(-0.0f64) && D == f32_bits(f32_from_bits(0x7F800001));
    return ok as i32 + (C * 2.0) as i32 + E;
}
)",
        3,
    );
}

// An interface-qualified call in a generic conformance (`Num::twice(self)`, `Num::make(2)`) folds in
// a constant: a `Self` argument names the implementor, else the `Self` result.
fn constant_of_an_interface_qualified_call(b: &mut h::ExitBatch) {
    b.add(
        "Num::twice(self) and Num::make(2) in constants",
        M"(interface Num: Copy { fn twice(self: Self) Self; fn make(v: i32) Self; }
extend i64 as Num { pub fn twice(self: i64) i64 { return self * 2; } pub fn make(v: i32) i64 { return v; } }
interface Q: Copy { fn q(self: Self) Self; fn m() Self; }
extend<T: Num> T as Q { pub fn q(self: T) T { return Num::twice(self); } pub fn m() T { return Num::make(5); } }
const A: i64 = 21i64.q();
const B: i64 = i64::m();
static_assert(A == 42 && B == 5);
fn main() i32 { let b = i64::m(); return (A + B + b) as i32; }
)",
        52,
    );
    // In a generic conformance, `Twice::twice(x)` on a `T` takes that conformance, as `x.twice()` does.
    b.add(
        "an interface-qualified call through the enclosing generic conformance",
        "interface Lane: Copy {}\nextend i32 as Lane {}\ninterface Twice: Copy { fn twice(self: Self) Self; fn four(self: Self) Self; }\nextend<T: Lane> T as Twice {\n    pub fn twice(self: T) T { return self; }\n    pub fn four(self: T) T { let x = self; return Twice::twice(x); }\n}\nfn main() i32 { return 3.four(); }\n",
        3,
    );
}

// An omitted field of a C object type with a layout and of a union zero-fills, in a static, a
// thread-local, a nested literal, a local and a `zeroed` static: C's static initialization.
fn omitted_c_object_and_union_fields_zero_fill(b: &mut h::ExitBatch) {
    b.add(
        "all-zero members and elements of statics",
        M"(struct In { pub arr: [i32; 2], pub n: i32 }
struct Out { pub i: In, pub r: i32 }
union U { pub i: In, pub r: i32 }
static mut G: Out = Out { i: In { arr: [0, 0], n: 0 }, r: 1 };
static mut H: [In; 3] = [In { arr: [0, 0], n: 0 }, In { arr: [0, 0], n: 2 }, In { arr: [0, 0], n: 3 }];
static mut Z: U = U { i: In { arr: [0, 0], n: 0 } };
fn main() i32 {
    return unsafe (G.r + H[0].n + H[1].n + H[2].n + G.i.n + G.i.arr[1] + Z.i.n) - 6;
}
)",
        0,
    );
    b.add(
        "zero C object",
        M"(extern "C" "pthread.h" {
    @layout(sizeof(usize), sizeof(usize))
    type pthread_t;
}
union U { pub a: u64, pub b: f64 }
struct P { pub t: pthread_t, pub u: U, pub ready: i32 }
struct Q { pub p: P, pub n: i32 }
static mut G: P = P { ready: 2 };
static mut B: Q = Q { n: 1 };
@thread_local
static mut T: P = P { ready: 3 };
static mut Z: pthread_t = unsafe Reflect::zeroed::<pthread_t>();
const R: i32 = P { ready: 5 }.ready;
fn main() i32 {
    let l = P { ready: 4 };
    let w = ((unsafe &Z) as *const pthread_t) as *const usize;
    let s = unsafe (G.ready + B.n + B.p.ready + T.ready + G.u.a as i32 + B.p.u.a as i32 + *w as i32);
    return s + l.ready + l.u.a as i32 + R - 15;
}
)",
        0,
    );
}

// The address of a zero-length array field is its offset inside the value, as a flexible array
// member's: not the zero-size sentinel.
fn zero_length_field_address_is_its_offset(b: &mut h::ExitBatch) {
    b.add(
        "&s.tail",
        M"(struct H { pub n: u32, pub tail: [u8; 0] }
fn main() i32 {
    let mut buf: [u32; 4] = [0u32; 4];
    let h = &mut buf[0] as *mut u32 as *mut H;
    let q = ((unsafe &(*h).tail) as *const [u8; 0]) as *const u8;
    return (q as usize - h as usize) as i32 - 4;
}
)",
        0,
    );
}

// A tuple binding of an `unsafe` multi-value call, also in parentheses: the binding reads through the
// `unsafe` to the call's results, and an owned result moves into its binding without a leak.
fn multi_value_unsafe_call_binds(b: &mut h::ExitBatch) {
    b.add(
        "let (a, b) = unsafe f();",
        M"(unsafe fn two(x: i32) (String, i32) { let mut s = String::new(); s.push_str("ab"); return (s, x + 1); }
fn main() i32 {
    let (s, n) = unsafe two(3);
    let (t, m) = (unsafe two(5));
    return (s.len() + t.len()) as i32 + n + m - 14;
}
)",
        0,
    );
}

// A by-value builtin method called through a reference receiver (`x.wrapping_sub(1)`, `x: &u32`)
// folds in a constant, reading the referent.
fn constant_of_a_builtin_method_through_a_reference(b: &mut h::ExitBatch) {
    b.add(
        "x.wrapping_sub(1) with x: &u32",
        "fn via_ref(x: &u32) u32 { return x.wrapping_sub(1); }\nconst A: u32 = via_ref(&17);\nstatic_assert(A == 16);\nfn main() i32 { let v: u32 = 5; return (A + via_ref(&v)) as i32; }\n",
        20,
    );
}

// An array argument for a generic `[]T` parameter binds T from its elements, as the array coerces to
// the slice; also through a nested generic element type.
fn array_argument_infers_a_slice_element(b: &mut h::ExitBatch) {
    b.add(
        "first(a) with a: [i32; 2] and first_w(b) with b: [W<i32>; 2]",
        M"(struct W<T> { pub x: T }
fn first<T: Copy>(v: []T) T { return v[0]; }
fn first_w<T: Copy>(v: []W<T>) T { return v[1].x; }
fn main() i32 {
    let a = [1, 2];
    let b = [W::<i32> { x: 3 }, W::<i32> { x: 4 }];
    return first(a) + first_w(b) - 5;
}
)",
        0,
    );
}

// A call through a bound in a constant runs the conformance of the receiver's own instance when
// extends differ only in const arguments (`extend M<2>` declared before `extend M<3>`), as at run
// time; for a plain and for a generic interface.
fn constant_through_a_bound_picks_the_instance_extend(b: &mut h::ExitBatch) {
    b.add(
        "M<2> and M<3> conformances",
        M"(struct M<const N: usize> { pub x: i32 }
interface Tag: Copy { fn tag(self: Self) i32; }
interface GTag<X>: Copy { fn gtag(self: Self) i32; }
fn tag<G: Tag>(g: G) i32 { return g.tag(); }
fn gtag<X, G: GTag<X>>(g: G) i32 { return g.gtag(); }
extend M<2> as Tag { pub fn tag(self: M<2>) i32 { return 2; } }
extend M<3> as Tag { pub fn tag(self: M<3>) i32 { return 3; } }
extend M<2> as GTag<i32> { pub fn gtag(self: M<2>) i32 { return 20; } }
extend M<3> as GTag<i32> { pub fn gtag(self: M<3>) i32 { return 30; } }
const A: i32 = tag(M::<3> { x: 0 });
const B: i32 = tag(M::<2> { x: 0 });
const C: i32 = gtag(M::<3> { x: 0 });
static_assert(A == 3 && B == 2 && C == 30);
@noinline
fn run(m: M<3>) i32 { return tag(m) + gtag(m); }
fn main() i32 { return A + B + C + run(M::<3> { x: 0 }) - 68; }
)",
        0,
    );
}

// A constant evaluates a task-reachable body whose bound operator call carries a cancellation check
// (`W`'s `mul` can accept a cancellation, which marks every interface `mul`): no task exists at
// compile time, so the probe reports none.
fn constant_through_a_cancellation_check(b: &mut h::ExitBatch) {
    if h::target_lane() {
        return; // WASI has no threads for the runtime
    }
    b.add(
        "quad<V> under a cancellation probe",
        M"(import std::parallel::runtime as rt;
struct V { pub v: i32 }
struct W { pub v: i32 }
extend V as Mul { type Output = V; pub fn mul(self: &V, o: &V) V { return V { v: self.v * o.v }; } }
extend W as Mul {
    type Output = W;
    pub fn mul(self: &W, o: &W) W { rt::sleep_ns(1); return W { v: self.v * o.v }; }
}
fn quad<T: Mul<Output = T> + Copy>(x: T) T { let y = x * x; return y * y; }
fn checked<T>() { static_assert(quad(V { v: sizeof(T) as i32 }).v == 256); }
const S: V = quad(V { v: 2 });
fn main() i32 {
    launch || { checked::<i32>(); let _ = quad(W { v: 2 }); let _ = quad(V { v: 2 }); };
    rt::shutdown();
    return S.v - 16;
}
)",
        0,
    );
}

// An operator takes the method of its own interface's conformance when another interface of the type
// has a method of the same name: `*self + *o` inside `Other::add` runs `Add::add`, `~*self` `BitNot`'s.
fn operator_takes_its_interface_method(b: &mut h::ExitBatch) {
    b.add(
        "Add::add beside Other::add",
        M"(struct W { pub v: i32 }
interface Other {
    fn add(self: &Self, o: &Self) Self;
    fn bit_not(self: &Self) Self;
}
extend W as Add { type Output = W; pub fn add(self: &W, o: &W) W { return W { v: self.v + o.v }; } }
extend W as BitNot { type Output = W; pub fn bit_not(self: &W) W { return W { v: ~self.v }; } }
extend W as Other {
    pub fn add(self: &W, o: &W) W { return *self + *o; }
    pub fn bit_not(self: &W) W { return ~*self; }
}
fn via<T: Other>(x: T, y: T) T { return x.add(&y); }
fn inv<T: Other>(x: T) T { return x.bit_not(); }
fn main() i32 { return via(W { v: 2 }, W { v: 3 }).v + inv(W { v: 2 }).v - 2; }
)",
        0,
    );
}

// `assert` fails through one call of the runtime's cold, out-of-line `__sc_assert_fail`: the caller
// keeps no printing code, so a helper that asserts inlines as one that panics does, and the report
// keeps its form (the expression, the message, the location).
@test
fn assert_fails_out_of_line() {
    let src = M"(fn check(a: f32, m: bool) {
    if m {
        assert(a >= 0.0, "below 0");
    } else {
        assert(a <= 1.0);
    }
}
fn main(args: Vector<str>) i32 {
    let m = args.len() > 1 && args[1] == "m";
    let a: f32 = if m { -1.0 } else if args.len() > 1 { 2.0 } else { 0.5 };
    check(a, m);
    return 0;
}
)";
    let c = h::compile_c(src);
    assert(c.ok(), "the program compiles");
    assert(
        c.code_has("__sc_assert_fail(\"assertion failed: `a >= 0.0`: \", __scm.ptr, __scm.len, \"\\n  at "),
        "the message form",
    );
    assert(c.code_has("__sc_assert_fail(\"assertion failed: `a <= 1.0`\", 0, 0, \"\\n  at "), "the plain form");
    assert(!c.code_has("fprintf(stderr, \"assertion failed"), "no printing code in the caller");
    let b = h::diff_build(src, []);
    assert(b.built, b.diag.as_str());
    assert_eq(h::diff_run(&b, "").exit, 0);
    let rm = h::diff_run(&b, "m");
    assert(
        rm.exit != 0 && rm.err.contains("assertion failed: `a >= 0.0`: below 0\n  at ") && rm.err.contains(
            "main.spc:3\n",
        ),
        rm.err.as_str(),
    );
    let rp = h::diff_run(&b, "p");
    assert(
        rp.exit != 0 && rp.err.contains("assertion failed: `a <= 1.0`\n  at ") && rp.err.contains("main.spc:5\n"),
        rp.err.as_str(),
    );
}

// Constant evaluation reclaims a call's objects (its frame, argument copies and cells) when nothing older
// holds one: a 32x32 product makes about 65 000 scalar calls through `Scalar` and stays within the
// memory budget; a callee that grows a vector its caller holds keeps what it stores.
fn constant_evaluation_reclaims_dead_call_objects(b: &mut h::ExitBatch) {
    b.add(
        "a 32x32 product and 20 000 pushes through a callee in constants",
        M"(import std::math::scalar as *;
import std::math::vec as *;
import std::math::mat as *;
struct H {
    pub v: Vector<i64>,
}
fn put(h: &mut H, n: i64) i64 {
    h.v.push(n);
    return n;
}
fn pushes() i64 {
    let mut h = H { v: Vector::<i64>::new() };
    let mut s: i64 = 0;
    for i in 0..20000i64 {
        s += put(&mut h, i);
    }
    let mut t: i64 = 0;
    for i in 0..h.v.len() {
        t += h.v[i];
    }
    return s - t + h.v.len() as i64;
}
const P: Mat<f32, 32, 32> = Mat::<f32, 32, 32>::identity() * Mat::<f32, 32, 32>::identity();
const N: i64 = pushes();
static_assert(N == 20000);
fn main() i32 {
    return P[31][31] as i32 + P[0][1] as i32 + (N - 20000) as i32 - 1;
}
)",
        0,
    );
}

// `Self::` in an expression names the implementing type as `TypeName::` does: associated functions,
// constants, turbofish, struct literals, generic extends, builtin targets and interface defaults
// (the implementor, also when the default runs through a path).
fn self_path_names_the_implementing_type(b: &mut h::ExitBatch) {
    b.add(
        "Self paths",
        M"(interface Cnt {
    fn count() i32;
    fn twice() i32 { return Self::count() * 2; }
    fn pair(v: i32) (i32, i32) { return (v + Self::count(), v); }
}
struct P { pub v: i32 }
extend P {
    pub const K: i32 = 7;
    pub fn new() P { return Self { v: Self::K + Self::seven() }; }
    fn seven() i32 { return 7; }
    fn id<T>(x: T) T { return x; }
    pub fn g() i64 { return Self::id::<i64>(3); }
}
extend P as Cnt { pub fn count() i32 { return 5; } }
struct W<T> { pub v: T, pub n: i32 }
extend<T: Copy> W<T> {
    pub const N: i32 = 4;
    pub fn with(v: T) W<T> { return Self::build(v, Self::N); }
    fn build(v: T, n: i32) W<T> { return Self { v: v, n: n }; }
    fn conv<U>(u: U) U { return u; }
    pub fn double(self: &Self) i32 { return Self::conv::<i32>(self.n) * 2; }
}
extend W<i32> as Cnt { pub fn count() i32 { return 11; } }
extend i32 {
    fn one() i32 { return 1; }
    pub fn plus_one(self: i32) i32 { return self + Self::one(); }
}
fn tw<T: Cnt>() i32 { return T::twice(); }
const T2: i32 = P::twice();
fn main() i32 {
    let w = W::<u8>::with(3u8);
    let (a, b) = W::<i32>::pair(7);
    if P::new().v != 14 || P::g() != 3 || P::twice() != 10 || tw::<P>() != 10 || T2 != 10 {
        return 1;
    }
    if w.n != 4 || w.v != 3u8 || w.double() != 8 || W::<u8>::conv::<i64>(6) != 6 || a != 18 || b != 7 {
        return 2;
    }
    if 5.plus_one() != 6 || W::<i32>::twice() != 22 {
        return 3;
    }
    return 0;
}
)",
        0,
    );
}

// A superinterface with arguments (`B: A<i32>`) erases through dyn: the vtable holds its methods for
// those arguments, calls run the conformance with them (an override or a default), and a dyn value
// upcasts to the superinterface, borrowed or owned.
fn dyn_generic_superinterface(b: &mut h::ExitBatch) {
    b.add(
        "dyn with a generic superinterface",
        M"(interface A<T> {
    fn get(self: &Self) T;
    fn pair(self: &Self) (T, T) { return (self.get(), self.get()); }
    fn twice(self: &Self) i32 { return 2; }
}
interface B<T>: A<T> {
    fn name(self: &Self) String;
}
interface C: B<bool> {
    fn c(self: &Self) i32;
}
interface N {
    fn n(self: &Self) i32;
}
interface M: N {
    fn m(self: &Self) i32 { return 10 * self.n(); }
}
@derive(M)
struct S { pub v: i32 }
extend S as A<i32> { pub fn get(self: &Self) i32 { return self.v; } }
extend S as A<bool> {
    pub fn get(self: &Self) bool { return self.v > 0; }
    pub fn twice(self: &Self) i32 { return 99; }
}
extend S as B<i32> { pub fn name(self: &Self) String { return String::from_str("Bi"); } }
extend S as B<bool> { pub fn name(self: &Self) String { return String::from_str("Bb"); } }
extend S as C { pub fn c(self: &Self) i32 { return 5; } }
extend S as N { pub fn n(self: &Self) i32 { return self.v; } }
fn bi(b: &dyn B<i32>) i32 {
    let (x, y) = b.pair();
    return x + y + b.name().len() as i32 + b.twice();
}
fn up_c(c: Box<dyn C>) Box<dyn A<bool>> { return c; }
fn up_m(m: &dyn M) &dyn N { return m; }
fn main() i32 {
    let s = S { v: 3 };
    let c: &dyn C = &s;
    let bb: &dyn B<bool> = c;
    let ab: &dyn A<bool> = c;
    let (p, q) = bb.pair();
    if bi(&s) != 10 || !c.get() || c.name().as_str() != "Bb" || !p || !q || !ab.get() || c.twice() != 99 || c.c() != 5 {
        return 1;
    }
    let ua = up_c(Box::<S>::new(S { v: -1 }));
    let mut t = S { v: 9 };
    let mb: &mut dyn B<i32> = &mut t;
    let ma: &mut dyn A<i32> = mb;
    if ua.get() || ua.twice() != 99 || ma.get() != 9 {
        return 2;
    }
    if up_m(&s).n() != 3 || (&s as &dyn M).m() != 30 {
        return 3;
    }
    return 0;
}
)",
        0,
    );
}

// A generic interface method runs its implementation's instance for the call's arguments through a
// bound (method and path form, inferred or turbofished), from a default body, on a generic
// conformance, and at compile time; owning results are freed once.
fn generic_interface_methods_run(b: &mut h::ExitBatch) {
    b.add(
        "generic interface methods",
        M"(interface Num {
    fn of(v: i32) Self;
    fn get(self: &Self) i64;
}
struct B { pub v: i64 }
extend B as Num {
    fn of(v: i32) B { return B { v: v }; }
    fn get(self: &Self) i64 { return self.v; }
}
struct Name { pub s: String }
extend Name as Num {
    fn of(v: i32) Name {
        let mut s = String::new();
        s.push_i64(v);
        return Name { s: s };
    }
    fn get(self: &Self) i64 { return self.s.len() as i64; }
}
interface Conv {
    fn conv<U: Num>(self: &Self, n: i32) U;
    fn twice<V: Num>(self: &Self) i64 { return self.conv::<V>(1).get() + self.conv::<V>(2).get(); }
}
struct C { pub k: i32 }
extend C as Conv {
    fn conv<U: Num>(self: &Self, n: i32) U { return U::of(n + self.k); }
}
struct G<T> { pub t: T }
extend<T: Num> G<T> as Conv {
    fn conv<W: Num>(self: &Self, n: i32) W { return W::of(n + self.t.get() as i32); }
}
fn via<T: Conv>(t: &T) i64 { return t.conv::<B>(3).get() + T::conv::<Name>(t, 1000).get(); }
fn named<T: Conv>(t: &T) i64 { let x: Name = t.conv(12345); return x.get() + t.twice::<Name>(); }
const K1: i64 = via(&C { k: 1 });
const K2: i64 = C { k: 1 }.twice::<B>();
fn main() i32 {
    let c = C { k: 1 };
    let g = G::<B> { t: B { v: 10 } };
    let n: Name = c.conv::<Name>(99999);
    if via(&c) != 8 || via(&g) != 17 { return 1; }
    if named(&c) != 7 || named(&g) != 9 { return 2; }
    if c.twice::<B>() + g.twice::<B>() != 28 || n.get() != 6 { return 3; }
    if K1 != 8 || K2 != 5 { return 4; }
    return 0;
}
)",
        0,
    );
}

// A const-generic argument takes an associated constant of one of several disjoint extends when the
// parameter's type chooses it or the instance is written (braced or bare), and a generic extend's
// constant for the written instance.
fn const_argument_selects_an_extend(b: &mut h::ExitBatch) {
    b.add(
        "associated constants as const arguments",
        M"(struct W<T> { pub v: T }
extend W<u8> { pub const K: u64 = 3; }
extend W<i32> { pub const K: u32 = 5; }
struct G<T> { pub v: T }
extend<T> G<T> { pub const S: u64 = sizeof(T) as u64 * 2; }
struct F<const N: u64> { pub x: i32 }
extend<const N: u64> F<N> { pub fn n(self: &Self) u64 { return N; } }
fn main() i32 {
    let a = F::<W::K> { x: 1 };
    let b: F<{W::<i32>::K + 1}> = F { x: 2 };
    let c = F::<{G::<u16>::S * W::<u8>::K}> { x: 0 };
    let d: F<W::<u8>::K> = F { x: 3 };
    let e = F::<W::<i32>::K> { x: 4 };
    return (a.n() + b.n() + c.n() + d.n() + e.n()) as i32 - 29;
}
)",
        0,
    );
}

// The methods and constants of a user extend of a builtin type run at compile time: a receiver the
// call borrows (a local, a temporary, a `&mut self` that writes it back), an interface default, a
// bound call, and a qualified constant, from array lengths the type check folds and from constants.
fn builtin_extend_methods_fold_at_compile_time(b: &mut h::ExitBatch) {
    b.add(
        "builtin extend methods in constant evaluation",
        M"(interface I {
    fn get(self: &Self) usize;
    fn twice(self: &Self) usize { return self.get() * 2; }
}
extend u8 as I {
    fn get(self: &u8) usize { return *self as usize + 1; }
}
extend u8 {
    pub const K: usize = 5;
    fn bump(self: &mut u8) { *self = *self + 1; }
}
fn f1() usize {
    let mut x: u8 = 3;
    x.bump();
    return x.twice();
}
fn f2<T: I>(t: &T) usize { return t.get(); }
const A: usize = f1();
const B: usize = (6u8).get();
fn main() i32 {
    let a: [u8; f1()] = [0u8; 10];
    let b: [u8; f2(&6u8)] = [0u8; 7];
    let d: [u8; u8::K] = [0u8; 5];
    if sizeof(a) != 10 || sizeof(b) != 7 || sizeof(d) != 5 { return 1; }
    if A != 10 || B != 7 { return 2; }
    return 0;
}
)",
        0,
    );
}

// A method call on the result of a turbofished method call takes none of that call's arguments.
fn method_on_a_turbofished_call(b: &mut h::ExitBatch) {
    b.add(
        "a call on a turbofished call's result",
        "struct N { pub s: String }\nextend N { pub fn get(self: &Self) i64 { return self.s.len() as i64; } }\nstruct X { pub k: i32 }\nextend X { pub fn m<U>(self: &Self, u: U) N { return N { s: String::from_str(\"abc\") }; } }\nfn main() i32 { let x = X { k: 1 }; return x.m::<u8>(1).get() as i32 - 3; }\n",
        0,
    );
}

// An ordered comparison of raw pointers to two objects compiles and orders them; a bare `*T` takes `&T`.
fn pointer_order_across_objects(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "pointer order across objects",
        "fn lt(p: *i32, q: *i32) bool { return p < q; }\nfn main() i32 { let x = 1; let y = 2; let a = [3, 4]; let mut r = 0; if lt(&a[0], &a[1]) { r += 1; } if lt(&x, &y) != lt(&y, &x) { r += 2; } unsafe exit(r); }\n",
        3,
    );
}

// Operation OP (0 load, 1 store, 2 read-modify-write, 3 compare-exchange success, 4 compare-exchange
// failure, 5 fence, 6 bool load, 7 compare-exchange with success order SO) with memory-order code MO.
// When OP is unset, runs all 33 valid combinations in one invocation.
const ATOMIC_ORDERS: str = M"(import atomic;
import stdlib;

fn arg(name: str) i32 {
    return unsafe stdlib::atoi(stdlib::getenv(name));
}

fn check(op: i32, mo: i32, so: i32) i32 {
    let mut x: i32 = 5;
    let b = false;
    if op == 0 {
        return unsafe atomic::load_i32(&x, mo) - 5;
    } else if op == 1 {
        unsafe atomic::store_i32(&mut x, 6, mo);
        return x - 6;
    } else if op == 2 {
        return unsafe atomic::add_i32(&mut x, 1, mo) + x - 11;
    } else if op == 3 {
        if unsafe atomic::cas_i32(&mut x, 5, 7, false, mo, 0) {
            return x - 7;
        }
    } else if op == 4 {
        if unsafe atomic::cas_i32(&mut x, 5, 7, false, 4, mo) {
            return x - 7;
        }
    } else if op == 5 {
        atomic::fence(mo);
        return 0;
    } else if op == 6 {
        return unsafe atomic::load_bool(&b, mo) as i32;
    } else if op == 7 {
        let hit = unsafe atomic::cas_i32(&mut x, 5, 7, false, so, mo);
        let miss = unsafe atomic::cas_i32(&mut x, 5, 9, true, so, mo);
        if hit && !miss && x == 7 {
            return 0;
        }
    }
    return 1;
}

fn main() i32 {
    if unsafe stdlib::getenv("OP") == null {
        let cases: [(i32, i32, i32); 33] = [
            (0, 0, 0), (0, 1, 0), (0, 4, 0),
            (1, 0, 0), (1, 2, 0), (1, 4, 0),
            (2, 0, 0), (2, 1, 0), (2, 2, 0), (2, 3, 0), (2, 4, 0),
            (3, 0, 0), (3, 1, 0), (3, 2, 0), (3, 3, 0), (3, 4, 0),
            (4, 0, 0), (4, 1, 0), (4, 4, 0),
            (5, 0, 0), (5, 1, 0), (5, 2, 0), (5, 3, 0), (5, 4, 0),
            (6, 0, 0), (6, 1, 0), (6, 4, 0),
            (7, 1, 0), (7, 1, 2), (7, 4, 0), (7, 4, 1), (7, 4, 2), (7, 4, 3),
        ];
        for i in 0..33usize {
            let (op, mo, so) = cases[i];
            if check(op, mo, so) != 0 {
                return (i + 1) as i32;
            }
        }
        return 0;
    }
    let op = arg("OP");
    let mo = arg("MO");
    let so = if op == 7 { arg("SO") } else { 0 };
    return check(op, mo, so);
}
)";

// Every memory-order code an operation cannot take traps with "invalid memory order"; every code it
// takes runs; a failure order stronger than the success order strengthens the success order.
@test
fn atomic_memory_orders_are_checked() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", ATOMIC_ORDERS);
    let root = p.dir();
    let mut args = String::new();
    args.format_into("build \"{}/main.spc\" -o \"{}/bin\"", root, root);
    assert(p.run_raw(&args).ok());
    assert_eq(p.run_bin(), 0);
    // The codes between 0 and 4 each operation cannot take, one past the end, and a negative one.
    let invalid: []str = [
        "OP=0 MO=2 ",
        "OP=0 MO=3 ",
        "OP=0 MO=5 ",
        "OP=0 MO=-1 ",
        "OP=1 MO=1 ",
        "OP=1 MO=3 ",
        "OP=1 MO=5 ",
        "OP=1 MO=-1 ",
        "OP=2 MO=5 ",
        "OP=2 MO=-1 ",
        "OP=3 MO=5 ",
        "OP=3 MO=-1 ",
        "OP=4 MO=2 ",
        "OP=4 MO=3 ",
        "OP=4 MO=5 ",
        "OP=4 MO=-1 ",
        "OP=5 MO=5 ",
        "OP=5 MO=-1 ",
        "OP=6 MO=2 ",
        "OP=6 MO=3 ",
        "OP=6 MO=5 ",
        "OP=6 MO=-1 ",
    ];
    for i in 0..invalid.len() {
        let r = p.run_bin_env(invalid[i]);
        assert(r.exit != 0 && r.out_shows("invalid memory order"));
    }
}

// `memmove` copies overlapping ranges in both directions as if through a temporary buffer.
fn memmove_overlap_both_directions(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "memmove overlap",
        "extern \"C\" { fn memmove(d: *mut void, s: *const void, n: usize) *mut void; }\nfn main() i32 {\n    let mut a: [u8; 8] = [1, 2, 3, 4, 5, 6, 7, 8];\n    let p = &mut a[0] as *mut u8;\n    unsafe memmove(unsafe (p + 2), p, 5);\n    let mut b: [u8; 8] = [1, 2, 3, 4, 5, 6, 7, 8];\n    let q = &mut b[0] as *mut u8;\n    unsafe memmove(q, unsafe (q + 2), 5);\n    let wa: [u8; 8] = [1, 2, 1, 2, 3, 4, 5, 8];\n    let wb: [u8; 8] = [3, 4, 5, 6, 7, 6, 7, 8];\n    let mut r = 0;\n    for i in 0..8 {\n        unsafe {\n            if a[i] != wa[i] {\n                r |= 1;\n            }\n            if b[i] != wb[i] {\n                r |= 2;\n            }\n        }\n    }\n    unsafe exit(r);\n}\n",
        0,
    );
}

// `Self` in a generic extend of another module is the instance it is called through.
@test
fn a_foreign_generic_self_result_is_the_instance() {
    let p = cli::proj_new();
    p.mkfile(
        "w.spc",
        "pub struct W<const K: usize> {\n    pub x: u8,\n}\nextend<const K: usize> W<K> {\n    pub fn make() Self {\n        return W::<K> { x: K as u8 };\n    }\n}\n",
    );
    p.mkfile(
        "main.spc",
        "import w;\nfn main() i32 {\n    let v: w::W<4> = w::W::<4>::make();\n    return v.x as i32 - 4;\n}\n",
    );
    assert(p.native_build("", "main.spc").ok(), "the program builds");
    assert(p.run_bin() == 0, "the instance's value");
}

// A reference to an array parameter is the array's address: the C parameter is a pointer, so `&a`
// would be the pointer's address.
fn a_reference_to_an_array_parameter_reads_it(b: &mut h::ExitBatch) {
    b.add(
        "array parameter reference",
        "fn first(a: [i32; 4]) i32 {\n    let r = &a;\n    return r[0] + r[3];\n}\nfn main() i32 {\n    return first([7, 0, 0, 2]) - 9;\n}\n",
        0,
    );
}

// A generic extend's method as a value (`W::<i64>::get`, `Simd::<f32, 4>::sqrt`): the qualifier's
// instance binds the extend, so the value is that instance's function.
fn a_generic_method_value_is_its_instance(b: &mut h::ExitBatch) {
    b.add(
        "generic method values",
        "struct W<T> {\n    pub v: T,\n}\n\nextend<T: Copy> W<T> {\n    pub fn make(v: T) Self {\n        return W::<T> { v: v };\n    }\n\n    pub fn get(self: &Self) T {\n        return self.v;\n    }\n\n    pub fn pair(self: Self, o: Self) (T, T) {\n        return (self.v, o.v);\n    }\n}\n\nfn main() i32 {\n    let mk = W::<i64>::make;\n    let g = W::<i64>::get;\n    let sq = Simd::<f32, 4>::sqrt;\n    let ad = Simd::<i8, 4>::abs_diff;\n    let w = mk(5);\n    let (x, y) = w.pair(mk(2));\n    let r = sq(Simd::<f32, 4>::splat(16.0));\n    let d = ad(Simd::<i8, 4>::splat(-100), Simd::<i8, 4>::splat(100));\n    return (g(&w) + x + y) as i32 + r[0] as i32 + d[0] as i32 - 216;\n}\n",
        0,
    );
}

// The checked views over program-owned bytes: `str::from_cbuf` stops at the first NUL or at the
// buffer's end, `String::push_bytes` appends a `[]u8`, and the integer out-parameters take `&mut`.
fn checked_byte_views(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "from_cbuf, push_bytes and &mut out-parameters",
        M"(fn main() i32 {
    let a: [char; 6] = ['a', 'b', 0 as char, 'c', 'd', 'e'];
    let b: [char; 3] = ['x', 'y', 'z'];
    let s = str::from_cbuf(a);
    let t = str::from_cbuf(b);
    let mut out = String::new();
    let bytes: [u8; 2] = [104, 105];
    out.push_bytes(bytes);
    let x = u128::from_u64(7);
    let two = u128::from_u64(2);
    let mut r = u128::zero();
    let q = x.divmod(&two, &mut r);
    if s != "ab" || t != "xyz" || out.as_str() != "hi" || q.to_u64() != 3 || r.to_u64() != 1 {
        unsafe exit(1);
    }
    return 0;
}
)",
        0,
    );
}

// A generic tuple struct's constructor infers its type arguments from its elements, or takes the
// expected instance, as a generic enum variant does.
fn tuple_struct_constructor_inference(b: &mut h::ExitBatch) {
    b.add(
        "generic tuple-struct constructors",
        M"(struct Q<T>(T);
struct P<A, B>(A, B);
fn take(q: Q<i64>) i64 { return q.0; }
fn main() i32 {
    let a = Q(5);
    let c: Q<i64> = Q(7);
    let d = take(Q(9));
    let e = P(1u8, Q(true));
    let s = Q(String::from_str("xy"));
    if a.0 != 5 || c.0 != 7 || d != 9 || e.0 != 1 || !e.1 .0 {
        return 1;
    }
    return s.0.len() as i32 - 2;
}
)",
        0,
    );
}

// A capturing closure stored in a generic struct's field embeds its environment there: a mutated
// capture is a pointer, a moved one its value, and the layout model agrees with the C layout.
fn closure_in_generic_struct_field(b: &mut h::ExitBatch) {
    b.add(
        "closures in struct fields",
        M"(struct Q<F: fn() i32> { pub v: i64, pub f: F }
struct M<F: fn(i32)> { pub f: F }
fn main() i32 {
    let s = String::from_str("abc");
    let q = Q { v: 5, f: || s.len() as i32 };
    let mut n: i64 = 0;
    let mut m = M { f: |x: i32| { n += x as i64; } };
    (m.f)(3);
    (m.f)(4);
    return (q.f)() + q.v as i32 + n as i32 - 15;
}
)",
        0,
    );
}

// `zeroed` of an array is a byte fill, and a generic aggregate zeroes at compile time too.
fn zeroed_arrays_and_generic_aggregates(b: &mut h::ExitBatch) {
    b.add(
        "zeroed arrays",
        M"(fn mk() [u32; 5] {
    let a = unsafe Reflect::zeroed::<[u32; 5]>();
    return a;
}
struct W<T> { pub a: [T; 3] }
const fn mkw<T>() W<T> {
    return unsafe Reflect::zeroed::<W<T>>();
}
const V: W<u32> = mkw::<u32>();
const A: Array<u32, 4> = Array::<u32, 4>::new();
fn main() i32 {
    let w = mk();
    return w[4] as i32 + V.a[2] as i32 + A.len() as i32 - 4;
}
)",
        0,
    );
}

// Programs the checker accepts compile: an `Option<Box<dyn fn>>` frees its payload through the
// vtable's drop slot, a field reached through `&mut &mut H` dereferences twice, an argument of
// an associated type that is a reference passes the reference, and a borrow of a `Box<dyn I>` (a
// local or a field) passes as `&dyn I` and `&mut dyn I` with the box's data and table.
fn dyn_drop_double_deref_and_assoc_arguments(b: &mut h::ExitBatch) {
    b.add(
        "an Option<Box<dyn fn>> drop",
        "fn mk(k: i32) Box<dyn fn() i32> {\n    return Box::new(move || k);\n}\nfn main() i32 {\n    let mut c: Option<Box<dyn fn() i32>> = Option::<Box<dyn fn() i32>>::None;\n    c = Option::<Box<dyn fn() i32>>::Some(mk(52));\n    let f = c.unwrap();\n    return f() - 52;\n}\n",
        0,
    );
    b.add(
        "a field through &mut &mut",
        "struct H<'a> { pub r: &'a i32 }\nconst K: i32 = 7;\nconst Z: i32 = 0;\nfn main() i32 {\n    let mut h = H { r: &Z };\n    let mut m = &mut h;\n    let mm = &mut m;\n    mm.r = &K;\n    return *h.r - 7;\n}\n",
        0,
    );
    b.add(
        "a reference argument of an associated type",
        "interface Producer { type Output; }\nstruct P {}\nextend P as Producer { type Output = &'static Box<i32>; }\nfn take<T: Producer>(x: T::Output) i32 { let _ = x; return 52; }\nfn main() i32 {\n    let v = Box::<i32>::new(52);\n    let r: &Box<i32> = &v;\n    return take::<P>(r) - 52;\n}\n",
        0,
    );
    b.add(
        "a borrowed Box<dyn I> as &dyn I and &mut dyn I",
        "interface C { fn get(self: &Self) i32; fn bump(self: &mut Self); }\nstruct N { pub v: i32 }\nextend N as C {\n    pub fn get(self: &Self) i32 { return self.v; }\n    pub fn bump(self: &mut Self) { self.v += 10; }\n}\nstruct H { pub c: Box<dyn C> }\nfn read(c: &dyn C) i32 { return c.get(); }\nfn bump(c: &mut dyn C) { c.bump(); }\nfn main() i32 {\n    let mut b: Box<dyn C> = Box::new(N { v: 1 });\n    bump(&mut b);\n    let mut h = H { c: Box::new(N { v: 2 }) };\n    bump(&mut h.c);\n    return read(&b) + read(&h.c) - 23;\n}\n",
        0,
    );
}

// `*b` on a Box is a mutable place through `deref_mut` when the binding is mutable: an assignment
// and a `&mut *b` both write the boxed value.
fn box_deref_mut_places(b: &mut h::ExitBatch) {
    b.add(
        "*b = v and &mut *b",
        "fn main() i32 {\n    let mut b = Box::<i32>::new(52);\n    *b = 1;\n    let x = &mut *b;\n    *x += 2;\n    return *b - 3;\n}\n",
        0,
    );
}

// A variadic argument arrives promoted (`float` as `double`, a narrow integer as `int`): `va_arg`
// reads the promoted type and converts, directly and through a generic.
fn va_arg_reads_promoted_types(b: &mut h::ExitBatch) {
    b.add(
        "va_arg of f32 and u8",
        "fn take_f32(n: i32, ...) f32 {\n    let ap: va_list;\n    va_start(ap, n);\n    let v = unsafe va_arg(ap, f32);\n    va_end(ap);\n    return v;\n}\nfn take_g<T>(n: i32, ...) T {\n    let ap: va_list;\n    va_start(ap, n);\n    let v = unsafe va_arg(ap, T);\n    va_end(ap);\n    return v;\n}\nfn main() i32 {\n    let a = take_f32(1, 3.25f32);\n    let b = take_g::<f32>(1, 3.25f32);\n    let c = take_g::<u8>(1, 200u8);\n    if a != 3.25 || b != 3.25 || c != 200 {\n        return 1;\n    }\n    return 0;\n}\n",
        0,
    );
}

@test
fn exit_cases_04() {
    let mut b = h::ExitBatch::new();
    function_types_substitute_structurally(&mut b);
    function_items_in_tuples_and_fields(&mut b);
    boxed_closures_erase_to_dyn_fn(&mut b);
    widened_operands_compute_at_the_result_width(&mut b);
    const_generic_values_in_constant_evaluation(&mut b);
    constant_of_a_const_expression_instance(&mut b);
    constant_of_a_keyed_operator(&mut b);
    constant_union_puns(&mut b);
    constant_of_an_interface_qualified_call(&mut b);
    constant_of_a_builtin_method_through_a_reference(&mut b);
    array_argument_infers_a_slice_element(&mut b);
    constant_through_a_bound_picks_the_instance_extend(&mut b);
    constant_through_a_cancellation_check(&mut b);
    operator_takes_its_interface_method(&mut b);
    constant_evaluation_reclaims_dead_call_objects(&mut b);
    release_runtime_debug_cases(&mut b);
    b.run();
}

@test
fn exit_cases_07() {
    let mut b = h::ExitBatch::new();
    self_path_names_the_implementing_type(&mut b);
    dyn_generic_superinterface(&mut b);
    generic_interface_methods_run(&mut b);
    const_argument_selects_an_extend(&mut b);
    builtin_extend_methods_fold_at_compile_time(&mut b);
    method_on_a_turbofished_call(&mut b);
    pointer_order_across_objects(&mut b);
    memmove_overlap_both_directions(&mut b);
    a_reference_to_an_array_parameter_reads_it(&mut b);
    a_generic_method_value_is_its_instance(&mut b);
    checked_byte_views(&mut b);
    tuple_struct_constructor_inference(&mut b);
    closure_in_generic_struct_field(&mut b);
    zeroed_arrays_and_generic_aggregates(&mut b);
    b.run();
}

// An `&dyn I`, `&mut dyn I` or `Box<dyn I>` element of an aggregate literal erases against the type
// the context writes, as a `let`, argument or field does: array and repeat literals, nested arrays, a
// slice parameter, tuples and arrays of tuples. Tuple arguments take their elements' types from the
// parameter. A borrowed `&dyn I` is never freed, wherever it sits; a boxed array frees its elements.
fn dyn_erasure_in_aggregate_literals(b: &mut h::ExitBatch) {
    const PRE: str = M"(interface Sh { fn area(self: &Self) i32; }
struct Row { pub w: i32 }
extend Row as Sh { fn area(self: &Self) i32 { return self.w; } }
fn sum2(a: [&dyn Sh; 2]) i32 { return a[0].area() + a[1].area(); }
fn take(s: []&dyn Sh) i32 { return s[0].area() + s[1].area(); }
struct H<'a> { pub a: [&'a dyn Sh; 2] }
struct M { pub k: i32 }
extend M { fn take(self: &M, t: (&dyn Sh, i32)) i32 { return t.0.area() + t.1 + self.k; } }
struct S<'a> { pub t: (&'a dyn Sh, i32), pub n: ((&'a dyn Sh, i32), i64) }
fn g<T>(t: T) T { return t; }
fn tk(t: (&dyn Sh, i32)) i32 { return t.0.area() + t.1; }
fn nest(t: ((&dyn Sh, i32), i64)) i64 { return (t.0).0.area() as i64 + t.1; }
fn ap(t: (fn(i32) i32, i32)) i32 { return (t.0)(t.1); }
fn f(t: (i64, u8)) i64 { return t.0 + t.1 as i64; }
)";
    let bodies: [](str, str) = [
        (
            "array literal",
            "let r = Row { w: 1 }; let r2 = Row { w: 2 }; let ds: [&dyn Sh; 2] = [&r, &r2]; return ds[0].area() + ds[1].area() - 3;"
        ),
        ("repeat literal", "let r = Row { w: 1 }; let ds: [&dyn Sh; 3] = [&r; 3]; return ds[2].area() - 1;"),
        (
            "nested array literals",
            "let r = Row { w: 1 }; let r2 = Row { w: 2 }; let ds: [[&dyn Sh; 2]; 2] = [[&r, &r2], [&r2, &r]]; return ds[0][1].area() + ds[1][1].area() - 3;"
        ),
        (
            "slice of dyn",
            "let r = Row { w: 1 }; let r2 = Row { w: 2 }; let ds: []&dyn Sh = [&r, &r2]; return take(ds) - 3;"
        ),
        ("array argument", "let r = Row { w: 1 }; let r2 = Row { w: 2 }; return sum2([&r, &r2]) - 3;"),
        ("slice argument", "let r = Row { w: 1 }; let r2 = Row { w: 2 }; return take([&r, &r2]) - 3;"),
        (
            "mutable dyn elements",
            "let mut m = Row { w: 3 }; let ds: [&mut dyn Sh; 1] = [&mut m]; return ds[0].area() - 3;"
        ),
        (
            "boxed dyn elements",
            "let ds: [Box<dyn Sh>; 2] = [Box::new(Row { w: 1 }), Box::new(Row { w: 2 })]; return ds[0].area() + ds[1].area() - 3;"
        ),
        ("tuple literal", "let r = Row { w: 1 }; let t: (&dyn Sh, i32) = (&r, 5); return t.0.area() + t.1 - 6;"),
        (
            "array inside a tuple",
            "let r = Row { w: 1 }; let r2 = Row { w: 2 }; let t: ([&dyn Sh; 2], i32) = ([&r, &r2], 1); return t.0[0].area() + t.0[1].area() - 3;"
        ),
        (
            "array of tuples",
            "let r = Row { w: 1 }; let r2 = Row { w: 2 }; let ds: [(&dyn Sh, i32); 2] = [(&r, 1), (&r2, 2)]; return ds[0].0.area() + ds[1].0.area() - 3;"
        ),
        (
            "vector of borrowed dyn",
            "let r = Row { w: 1 }; let mut v: Vector<&dyn Sh> = Vector::new(); v.push(&r); return v.at(0).area() - 1;"
        ),
        (
            "borrowed dyn in an array element of a vector",
            "let r = Row { w: 1 }; let r2 = Row { w: 2 }; let mut v: Vector<[&dyn Sh; 2]> = Vector::new(); v.push([&r, &r2]); return v.at(0)[1].area() - 2;"
        ),
        (
            "borrowed dyn in a tuple element of a vector",
            "let r = Row { w: 1 }; let mut v: Vector<(&dyn Sh, i32)> = Vector::new(); v.push((&r, 2)); return v.at(0).0.area() + v.at(0).1 - 3;"
        ),
        (
            "borrowed dyn in a boxed tuple",
            "let r = Row { w: 1 }; let t: (&dyn Sh, i32) = (&r, 2); let b: Box<(&dyn Sh, i32)> = Box::new(t); return (*b).0.area() + (*b).1 - 3;"
        ),
        (
            "borrowed dyn in a struct held by a vector",
            "let r = Row { w: 1 }; let r2 = Row { w: 2 }; let mut v: Vector<H> = Vector::new(); v.push(H { a: [&r, &r2] }); return v.at(0).a[1].area() - 2;"
        ),
        (
            "borrowed dyn in a struct held by a box",
            "let r = Row { w: 1 }; let r2 = Row { w: 2 }; let b: Box<H> = Box::new(H { a: [&r, &r2] }); return b.a[0].area() - 1;"
        ),
        (
            "boxed closure capturing a borrowed dyn",
            "let r = Row { w: 1 }; let d: &dyn Sh = &r; let f: Box<dyn fn() i32> = Box::new(move || d.area()); return f() - 1;"
        ),
        (
            "boxed borrowed dyn",
            "let r = Row { w: 1 }; let d: &dyn Sh = &r; let b: Box<&dyn Sh> = Box::new(d); let e: &dyn Sh = *b; return e.area() - 1;"
        ),
        (
            "owned dyn in a box and a vector",
            "let b: Box<dyn Sh> = Box::new(Row { w: 4 }); let mut v: Vector<Box<dyn Sh>> = Vector::new(); v.push(Box::new(Row { w: 4 })); return b.area() + v.at(0).area() - 8;"
        ),
        (
            "box of an array of strings",
            "let a = [String::from_str(\"a\"), String::from_str(\"b\")]; let b = Box::new(a); return (*b)[1].len() as i32 - 1;"
        ),
        (
            "box of an array of boxed dyn",
            "let a: [Box<dyn Sh>; 1] = [Box::new(Row { w: 1 })]; let b = Box::new(a); return (*b)[0].area() - 1;"
        ),
        (
            "box of nested arrays of strings",
            "let a = [[String::from_str(\"a\")], [String::from_str(\"b\")]]; let b = Box::new(a); return (*b)[1][0].len() as i32 - 1;"
        ),
        ("tuple argument", "let r = Row { w: 1 }; return tk((&r, 1)) - 2;"),
        ("tuple method argument", "let r = Row { w: 1 }; let m = M { k: 10 }; return m.take((&r, 2)) - 13;"),
        ("nested tuple argument", "let r = Row { w: 1 }; return nest(((&r, 2), 5)) as i32 - 6;"),
        ("tuple with a closure argument", "return ap((|x: i32| x + 1, 2)) - 3;"),
        ("tuple of literals widens to the parameter", "return f((1, 2)) as i32 - 3;"),
        (
            "tuple in a struct literal field",
            "let r = Row { w: 1 }; let s = S { t: (&r, 2), n: ((&r, 3), 4) }; return s.t.0.area() + s.t.1 + (s.n.0).1 - 6;"
        ),
        (
            "tuple through a turbofished call",
            "let r = Row { w: 1 }; let t = g::<(&dyn Sh, i32)>((&r, 2)); return t.1 - 2;"
        ),
    ];
    for i in 0..bodies.len() {
        let mut src = String::from_str(PRE);
        src.push_str("fn main() i32 { ");
        src.push_str(bodies[i].1);
        src.push_str(" }\n");
        b.add(bodies[i].0, &src, 0);
    }
}

// A binding never takes a spelling the generated C owns: a name with `__` (drop glue, vtables, closure
// environments, the runtime), `_` and an uppercase letter, or a standard type name the body spells.
fn bindings_avoid_generated_spellings(b: &mut h::ExitBatch) {
    b.add(
        "a local named like an array drop index",
        "fn main() i32 { let __sc_i0 = [String::from_str(\"a\")]; return __sc_i0[0].len() as i32 - 1; }\n",
        0,
    );
    b.add(
        "parameters named like generated ones beside an array parameter",
        "fn f(__sc_ap1: i32, __sc_sp1: i32, a: [String; 1]) i32 { return __sc_ap1 + __sc_sp1 + a[0].len() as i32 - 3; }\nfn main() i32 { return f(1, 1, [String::from_str(\"a\")]); }\n",
        0,
    );
    b.add(
        "locals named like the string type and its element type",
        "fn n(s: str) usize { return s.len(); }\nfn main() i32 { let str = 1; let uint8_t = 2; return str + uint8_t + n(\"abc\") as i32 - 6; }\n",
        0,
    );
    b.add(
        "locals named like drop glue and a vtable",
        "interface Sh { fn area(self: &Self) i32; }\nstruct Row { pub w: i32 }\nextend Row as Sh { fn area(self: &Self) i32 { return self.w; } }\nfn main() i32 { let String__free = 1; let Row__Sh__vtbl = 2; let s = String::from_str(\"abc\"); let r = Row { w: 1 }; let d: &dyn Sh = &r; return String__free + Row__Sh__vtbl + s.len() as i32 + d.area() - 7; }\n",
        0,
    );
    b.add(
        "a closure parameter named like the environment",
        "fn main() i32 { let k = 2; let c = |__env: i32| __env + k; return c(1) - 3; }\n",
        0,
    );
    b.add(
        "a local named like the environment beside a capturing closure",
        "fn main() i32 { let __env = 1; let k = 2; let c = || k + 1; return __env + c() - 4; }\n",
        0,
    );
    b.add(
        "locals named like predefined macros",
        "fn main() i32 { let __APPLE__ = 1; let _WIN32 = 2; let __GNUC__ = 3; let __func__ = 4; return __APPLE__ + _WIN32 + __GNUC__ + __func__ - 10; }\n",
        0,
    );
}

// <tgmath.h>, which every unit includes, makes `sin` type-generic: an `f32` argument of an `f64` C
// parameter still calls `sin`, not `sinf`.
fn f32_argument_widens_before_a_call(b: &mut h::ExitBatch) {
    b.add(
        "an f32 argument of a C math function",
        "extern \"C\" \"math.h\" { fn sin(x: f64) f64; }\nfn main() i32 { let x = 1.1f32; let w = x as f64; return (unsafe sin(x) != unsafe sin(w)) as i32; }\n",
        0,
    ); // Through a function pointer the parameter's type converts it as well.
    b.add(
        "an f32 argument through a function pointer",
        "fn id(x: f64) f64 { return x; }\nfn main() i32 { let g: fn(f64) f64 = id; let x = 2.5f32; return (g(x) != 2.5) as i32; }\n",
        0,
    );
}

@test
fn exit_cases_08() {
    let mut b = h::ExitBatch::new();
    dyn_drop_double_deref_and_assoc_arguments(&mut b);
    box_deref_mut_places(&mut b);
    va_arg_reads_promoted_types(&mut b);
    omitted_c_object_and_union_fields_zero_fill(&mut b);
    zero_length_field_address_is_its_offset(&mut b);
    multi_value_unsafe_call_binds(&mut b);
    array_param_cases(&mut b);
    dyn_erasure_in_aggregate_literals(&mut b);
    bindings_avoid_generated_spellings(&mut b);
    f32_argument_widens_before_a_call(&mut b);
    b.run();
}

// A failed `assert_eq` or `assert_ne` prints both operands, through either backend: an unsigned literal
// above i64::MAX keeps its value (it is no constant zero), and a float prints as C's `%g`.
@test
fn assert_eq_prints_its_operands() {
    const WIDE: str = "fn main() i32 {\n    assert_eq(9223372036854775808u64, 3u64);\n    return 0;\n}\n";
    const FLOAT: str = "fn main() i32 {\n    let s = \"ab\";\n    assert_eq(s, \"ab\");\n    let x: f32 = 1.5;\n    assert_ne(x, 1.5);\n    return 0;\n}\n";
    for c in [false, true] {
        if c && !cli::has_cc() {
            break;
        }
        let w = if c {
            h::compile_and_run_c(WIDE)
        } else {
            h::compile_and_run(WIDE)
        };
        assert(w.built && w.exit != 0, "the wide assertion fails");
        assert(cli::contains_str(w.out, "  left:  9223372036854775808\n  right: 3\n"), "the wide operands");
        let f = if c {
            h::compile_and_run_c(FLOAT)
        } else {
            h::compile_and_run(FLOAT)
        };
        assert(f.built && f.exit != 0, "the float assertion fails");
        assert(cli::contains_str(f.out, "`x != 1.5`\n  left:  1.5\n  right: 1.5\n"), "the float operands");
    }
}

// An integer the checker widens to a C function's parameter type is converted in the call, so C checks
// the call at the parameter's type (`abs` of a `uint8_t` warns).
@test
fn widened_c_argument_is_cast() {
    h::expect_c(
        "a u8 argument of a C int parameter",
        "extern \"C\" { fn abs(v: i32) i32; }\n@noinline\nfn pass(byte: u8) i32 { return unsafe abs(byte); }\nfn main() i32 { return pass(1) - 1; }\n",
        "abs((int32_t)(byte))",
    );
}

// A tuple argument fails like the same value in a `let`: a literal out of range, an arity mismatch, an
// element of the wrong type. An array converts to a slice by view only: `as` does not spell it.
@test
fn tuple_arguments_and_array_casts_are_checked() {
    const PRE: str = M"(interface Sh { fn area(self: &Self) i32; }
struct Row { pub w: i32 }
extend Row as Sh { fn area(self: &Self) i32 { return self.w; } }
fn tk(t: (&dyn Sh, i32)) i32 { return t.0.area() + t.1; }
fn f(t: (i64, u8)) i64 { return t.0 + t.1 as i64; }
)";
    let mut src = String::from_str(PRE);
    src.push_str("fn main() i32 { return f((1, 300)) as i32; }\n");
    h::expect_err_msg(
        "a tuple literal out of range for its parameter",
        &src,
        "integer literal is out of range for 'u8'",
    );
    src = String::from_str(PRE);
    src.push_str("fn main() i32 { let r = Row { w: 1 }; return tk((&r, 1, 2)); }\n");
    h::expect_err_msg("a tuple of the wrong arity", &src, "mismatched types");
    src = String::from_str(PRE);
    src.push_str("fn main() i32 { return tk((1, 2)); }\n");
    h::expect_err_msg("a tuple element of the wrong type", &src, "mismatched types");
    src = String::from_str(PRE);
    src.push_str(
        "fn main() i32 { let r = Row { w: 1 }; let r2 = Row { w: 2 }; let a = [&r, &r2]; let s = a as []&dyn Sh; return s[0].area(); }\n",
    );
    h::expect_err_msg("an array cast to a slice of dyn", &src, "invalid cast from '[&Row; 2]'");
    h::expect_err_msg(
        "an array cast to a slice",
        "fn main() i32 { let a = [1, 2]; let s = a as []i32; return s[1]; }\n",
        "invalid cast from '[i32; 2]'",
    );
}

// Batched release-profile runtime tests:
// 1. Register-returned call results keep their words (`word_result`).
// 2. Converted call results (`as`, implicit widening) keep their callee symbol.
// 3. A loop filling a local array before a rare call sets up the frame before the loop.
// 4. A countdown loop reading its stepped counter keeps its values when vectorized.
const RELEASE_RUNTIME_CASES: str<'static> = M"(struct Two {
    a: u64,
    b: u64,
}

struct Tri {
    a: u32,
    b: u32,
    c: u32,
}

struct Pad {
    a: u16,
    b: u8,
}

struct Odd {
    a: [u8; 3],
}

@noinline
fn rr_two(k: u64) Two {
    return Two { a: k * 3, b: ~k };
}

@noinline
fn rr_wide(k: i64) i128 {
    let x: i128 = k;
    return x << 64 | x * 3;
}

@noinline
fn rr_tri(k: u32) Tri {
    return Tri { a: k, b: k ^ 0xA5A5A5A5, c: k * 7 };
}

@noinline
fn rr_pad(k: u16) Pad {
    return Pad { a: k + 1, b: k as u8 ^ 0x5A };
}

@noinline
fn rr_odd(k: u8) Odd {
    return Odd { a: [k, k + 1, k + 2] };
}

@noinline
fn rr_text(s: str) str {
    return s.slice(1, s.len());
}

@noinline
fn run_register_results() i32 {
    let mut bad: i32 = 0;
    for k in 1..40u64 {
        let x = rr_two(k);
        let w = rr_wide(k as i64);
        let t = rr_tri(k as u32);
        let q = rr_pad(k as u16);
        let o = rr_odd(k as u8);
        let s = rr_text("hello");
        bad |= (x.a != k * 3 || x.b != ~k) as i32;
        bad |= ((w >> 64) as i64 != k as i64 || w as i64 != 3 * k as i64) as i32 << 1;
        bad |= (t.a != k as u32 || t.b != (k as u32 ^ 0xA5A5A5A5) || t.c != k as u32 * 7) as i32 << 2;
        bad |= (q.a != k as u16 + 1 || q.b != (k as u8 ^ 0x5A)) as i32 << 3;
        bad |= (o.a[0] != k as u8 || o.a[2] != k as u8 + 2) as i32 << 4;
        bad |= (s != "ello") as i32 << 5;
    }
    return bad;
}

fn conv_g(a: u128) u128 {
    return a >> 2;
}

fn conv_h(x: u256) bool {
    return x == 2;
}

@noinline
fn run_converted_result() i32 {
    let x = conv_g(9) as i128;
    let y: u256 = conv_g(10);
    return (x == 2 && y == 2 && conv_h(conv_g(11))) as i32 - 1;
}

const fn frame_view<'a, T>(p: *const T, n: usize) []'a T {
    return unsafe Slice::<T> { ptr: p, len: n };
}

@noinline
const fn frame_sum(xp: *const i32, n: usize) i32 {
    let x = frame_view(xp, n);
    let mut s: i32 = 0;
    let mut i: usize = 0;
    while i < n {
        s = s.wrapping_add(x[i]);
        i += 1;
    }
    return s;
}

@noinline
fn run_local_array_frame() i32 {
    let xs = [1i32; 100];
    let a = frame_sum(&xs[0], 100);
    let mut v = Vector::<i32>::new();
    for _ in 0..100usize {
        v.push(1);
    }
    let b = frame_sum(v.as_ptr(), 100);
    return (a != 100) as i32 + 2 * (b != 100) as i32;
}

@noinline
fn down_count(n: usize, k: u8) usize {
    let mut c: usize = 0;
    let mut i = n;
    while i != 0 {
        i -= 1;
        c += ((i as u8) < k) as usize;
    }
    return c;
}

@noinline
fn run_down_count(z: usize) i32 {
    let mut bad = 0;
    for n in [0usize, 1, 31, 32, 33, 40, 100, 300] {
        // The values of `i as u8` under 7: those under `min(n, 7)`, and 7 more past 262.
        let want = n.min(7) + 7 * (n > 262) as usize;
        if down_count(n + z, 7) != want {
            bad += 1;
        }
    }
    return bad;
}

@noinline
fn each_dyn(n: u64, f: &dyn fn(u64)) {
    for i in 0..n {
        f(i);
    }
}

@noinline
fn run_dyn_mut_capture(n: u64) i32 {
    let mut acc: u64 = 0;
    let cl = |i: u64| {
        acc = acc.rotate_left(3) ^ i.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    };
    each_dyn(n, &cl);
    let mut want: u64 = 0;
    for i in 0..n {
        want = want.rotate_left(3) ^ i.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
    return (acc != want) as i32;
}

fn main(args: Vector<str>) i32 {
    let mut bad = run_register_results();
    bad |= run_converted_result() << 6;
    bad |= run_local_array_frame() << 8;
    bad |= run_down_count(args.len() >> 20) << 10;
    bad |= run_dyn_mut_capture(10 + (args.len() as u64 >> 20)) << 12;
    return bad;
}
)";

fn release_runtime_debug_cases(b: &mut h::ExitBatch) {
    b.add("register results, converted calls, frame setup, countdown (debug)", RELEASE_RUNTIME_CASES, 0);
}

@test
fn release_runtime_cases() {
    let r = h::diff_build(RELEASE_RUNTIME_CASES, ["--profile=release"]);
    assert(r.built, r.diag.as_str());
    assert_eq(h::diff_run(&r, "").exit, 0);
}

@test
fn buffered_print_writer_all_types_and_overflow() {
    // Exercises stack-buffered `print`/`println`/`eprint`/`eprintln` across all primitive formats,
    // `T: Format`, owned `String`, padding, >256-byte string overflow, and >256-byte `:.N` float
    // precision overflow, checking exact output and C/native parity.
    let src = M"(struct Pair { pub x: i32, pub y: i32 }
extend Pair as Format {
    pub fn fmt(self: &Pair) String {
        return format("({},{})", self.x, self.y);
    }
}
fn main() i32 {
    let p = Pair { x: 3, y: -4 };
    let owned = String::from_str("own");
    let mut big = String::new();
    for _ in 0..300 {
        big.push_byte(b'A');
    }
    print("ints={},{},{:x},{:X},{:b};", -42i32, 99u64, 255u32, 255u32, 10u8);
    println("misc={},{},{},{},{:>5},{:04}", true, 'Z', p, owned, "hi", -7i32);
    println("flt={},{:.2}", 12.5f64, 3.14159f64);
    println("big_len={}:{}", big.len(), big.as_str());
    println("prec={:.270}", 1.5f64);
    eprint("err={}", 7i32);
    eprintln("!{}", "ok");
    return 0;
}
)";
    let r = h::compile_and_run(src);
    assert(r.built, "buffered print writer program builds");
    assert_eq(r.exit, 0);
    let out = unsafe str::from_cstr(r.out);
    assert(out.contains("ints=-42,99,ff,FF,1010;misc=true,Z,(3,-4),own,   hi,-007\n"), out);
    assert(out.contains("flt=12.5,3.14\n"), out);
    let mut want_big = String::from_str("big_len=300:");
    for _ in 0..300 {
        want_big.push_byte(b'A');
    }
    want_big.push_byte(b'\n');
    assert(out.contains(&want_big), out);
    let mut want_prec = String::from_str("prec=1.5");
    for _ in 0..269 {
        want_prec.push_byte(b'0');
    }
    want_prec.push_byte(b'\n');
    assert(out.contains(&want_prec), out);
    assert(out.contains("err=7!ok\n"), out);
    if cli::has_cc() {
        let rc = h::compile_and_run_c(src);
        assert(rc.built && rc.exit == 0, "buffered print writer through C");
        let cout = unsafe str::from_cstr(rc.out);
        assert(cout == out, "C and native buffered print writer output match");
    }
    // Also verify `--profile=release` compile-time print folding & mixed runtime+const merging.
    let ro = h::diff_build(src, ["--profile=release"]);
    assert(ro.built, ro.diag.as_str());
    let rr = h::diff_run(&ro, "");
    assert_eq(rr.exit, 0);
    assert_eq(rr.err.as_str(), "err=7!ok\n");
    assert(rr.out.as_str().contains("ints=-42,99,ff,FF,1010;misc=true,Z,(3,-4),own,   hi,-007\n"), rr.out.as_str());
    assert(rr.out.as_str().contains("flt=12.5,3.14\n"), rr.out.as_str());
    assert(rr.out.as_str().contains(&want_big), rr.out.as_str());
    assert(rr.out.as_str().contains(&want_prec), rr.out.as_str());
}

@test
fn format_into_direct_and_local_vector_sort_release() {
    // Exercises direct `&mut String` `format_into` (local, struct field, `&mut String` param,
    // aliasing self-reference fallback), local `Vector<i64>` insertion sort, and single-slice
    // `println`/`eprintln` both below and above the 256-byte stack-buffer threshold.
    let src = M"(struct Pair { pub a: i32, pub b: i32 }
extend Pair as Format {
    pub fn fmt(self: &Pair) String {
        return format("[{},{}]", self.a, self.b);
    }
}
struct BoxBuf { pub out: String }
fn append_via_ref(dst: &mut String, x: i64, p: Pair) {
    dst.format_into(" ref={} {:x}/{:X}/{:b} {:.2} {:>4} {}", x, 255u32, 255u32, 5u8, 1.25f64, "ok", p);
}
fn main() i32 {
    let mut nums = Vector::<i64>::new();
    for x in [42, 7, 19, 3, 25, 11] {
        nums.push(x);
    }
    for i in 1..nums.len() {
        let key = nums[i];
        let mut j = i;
        while j > 0 && nums[j - 1] > key {
            nums[j] = nums[j - 1];
            j -= 1;
        }
        nums[j] = key;
    }
    let mut line = String::from_str("sorted:");
    for i in 0..nums.len() {
        line.format_into(" {}", nums[i]);
    }
    println("{}", line.as_str());
    eprintln("{}", line.as_str());

    let mut box_buf = BoxBuf { out: String::from_str("box:") };
    box_buf.out.format_into(" n={}", nums.len());
    append_via_ref(&mut box_buf.out, -9i64, Pair { a: 1, b: 2 });
    println("{}", box_buf.out.as_str());

    // Aliasing fallback: format arguments read the receiver `s` itself.
    let mut s = String::from_str("abc");
    s.format_into(" len={} copy={}", s.len(), s.as_str());
    println("{}", s.as_str());

    // >= 256-byte single-slice output exercises the large-slice path of sugar_write_out_ln/err_ln.
    let mut big = String::new();
    for _ in 0..270 {
        big.push_byte(b'Z');
    }
    println("{}", big.as_str());
    eprintln("{}", big.as_str());
    return 0;
}
)";
    let mut want_big = String::new();
    for _ in 0..270 {
        want_big.push_byte(b'Z');
    }
    want_big.push_byte(b'\n');

    let ro = h::diff_build(src, ["--profile=release"]);
    assert(ro.built, ro.diag.as_str());
    let rr = h::diff_run(&ro, "");
    assert_eq(rr.exit, 0);
    assert(rr.out.as_str().contains("sorted: 3 7 11 19 25 42\n"), rr.out.as_str());
    assert(rr.out.as_str().contains("box: n=6 ref=-9 ff/FF/101 1.25   ok [1,2]\n"), rr.out.as_str());
    assert(rr.out.as_str().contains("abc len=3 copy=abc\n"), rr.out.as_str());
    assert(rr.out.as_str().contains(&want_big), rr.out.as_str());
    assert(rr.err.as_str().contains("sorted: 3 7 11 19 25 42\n"), rr.err.as_str());
    assert(rr.err.as_str().contains(&want_big), rr.err.as_str());

    let rd = h::compile_and_run(src);
    assert(rd.built && rd.exit == 0, "debug build runs");
    let dout = unsafe str::from_cstr(rd.out);
    assert(dout.contains("sorted: 3 7 11 19 25 42\n"), dout);
    assert(dout.contains("abc len=3 copy=abc\n"), dout);
    if cli::has_cc() {
        let rc = h::compile_and_run_c(src);
        assert(rc.built && rc.exit == 0, "C build runs");
        let cout = unsafe str::from_cstr(rc.out);
        assert(cout == dout, "C and native output match");
    }
}

// End-to-end parity across release, debug, and C for constant-peeled and runtime-slice enum loops
// (exercising warm-call peeling, FP spill width/remat, and 1-byte vs multi-byte format chunks).
@test
fn shape_enum_loop_and_byte_fmt_release_parity() {
    let src = M"(
pub enum Shape {
    Circle(f64),
    Rect { w: f64, h: f64 },
}

extend Shape {
    fn area(self: &Shape) f64 {
        return switch *self {
            Shape::Circle(r) => 3.141592653589793 * r * r,
            Shape::Rect { w, h } => w * h,
        };
    }
}

@noinline
fn sum_shapes(shapes: []Shape) f64 {
    let mut total: f64 = 0.0;
    for i in 0..shapes.len() {
        let a = shapes[i].area();
        println("rt {} = {:.2}", i, a);
        total += a;
    }
    return total;
}

pub fn main() i32 {
    let shapes = [Shape::Circle(3.0), Shape::Rect { w: 4.0, h: 6.0 }];
    let mut total: f64 = 0.0;
    for i in 0..2usize {
        let a = shapes[i].area();
        println("shape {} area = {:.2}", i, a);
        total += a;
    }
    println("total area = {:.2}", total);
    let rt_total = sum_shapes(shapes[0..2]);
    println("rt total = {:.2}", rt_total);
    let mut buf = String::new();
    for i in 1..4i64 {
        buf.format_into(" {}", i);
        buf.format_into("!");
    }
    println("fmt:{}", buf.as_str());
    return 0;
}
)";
    let want = "shape 0 area = 28.27\nshape 1 area = 24.00\ntotal area = 52.27\nrt 0 = 28.27\nrt 1 = 24.00\nrt total = 52.27\nfmt: 1! 2! 3!\n";
    let ro = h::diff_build(src, ["--profile=release"]);
    assert(ro.built, ro.diag.as_str());
    let rr = h::diff_run(&ro, "");
    assert_eq(rr.exit, 0);
    assert_eq(rr.out.as_str(), want);

    let rd = h::compile_and_run(src);
    assert(rd.built && rd.exit == 0, "debug build runs");
    let dout = unsafe str::from_cstr(rd.out);
    assert_eq(dout, want);
    if cli::has_cc() {
        let rc = h::compile_and_run_c(src);
        assert(rc.built && rc.exit == 0, "C build runs");
        let cout = unsafe str::from_cstr(rc.out);
        assert_eq(cout, want);
    }
}

// End-to-end parity across release, debug, and C for compile-time stack-slot loop evaluation
// (insertion sort) and local String builder folding (Mode A short & >24B heap-sized, multi-block
// conditional separator loop, Mode B SSO prefix + runtime push, and clear()-before-len()).
@test
fn const_loop_and_string_builder_release_parity() {
    let src = M"(
@noinline
fn rt_val() i64 {
    return 99;
}

@noinline
fn sort_rt(a: []mut i64) {
    for i in 1..a.len() {
        let key = a[i];
        let mut j = i;
        while j > 0 && a[j - 1] > key {
            a[j] = a[j - 1];
            j -= 1;
        }
        a[j] = key;
    }
}

pub fn main() i32 {
    let mut nums = Vector::<i64>::new();
    for x in [42, 7, 19, 3, 25, 11] {
        nums.push(x);
    }
    for i in 1..nums.len() {
        let key = nums[i];
        let mut j = i;
        while j > 0 && nums[j - 1] > key {
            nums[j] = nums[j - 1];
            j -= 1;
        }
        nums[j] = key;
    }
    let mut line = String::from_str("sorted:");
    for i in 0..nums.len() {
        line.format_into(" {}", nums[i]);
    }
    println("{}", line.as_str());

    // Multi-block conditional separator loop producing > 32 bytes (exceeds 23B SSO cap).
    let mut long_s = String::from_str("items=|");
    for i in 0..10i64 {
        if i > 0 {
            long_s.push_str(", ");
        }
        long_s.push_i64(i * 10);
    }
    long_s.push_byte(b'|');
    println("{} (len={})", long_s.as_str(), long_s.len());

    // Mode B: constant prefix + loop followed by runtime push.
    let mut dyn_s = String::from_str("dyn:");
    for i in 0..3i64 {
        dyn_s.format_into("{},", i);
    }
    dyn_s.push_i64(rt_val());
    println("{}", dyn_s.as_str());

    // clear() before len() must not be folded away as a drop.
    let mut clr = String::from_str("abc");
    clr.clear();
    println("clr={}", clr.len());

    // Runtime slice sort preserves exact behavior.
    let mut rt = [9i64, 2, 7, 1];
    sort_rt(rt[0..4]);
    println("rt={} {} {} {}", rt[0], rt[1], rt[2], rt[3]);
    return 0;
}
)";
    let want = "sorted: 3 7 11 19 25 42\nitems=|0, 10, 20, 30, 40, 50, 60, 70, 80, 90| (len=45)\ndyn:0,1,2,99\nclr=0\nrt=1 2 7 9\n";
    let ro = h::diff_build(src, ["--profile=release"]);
    assert(ro.built, ro.diag.as_str());
    let rr = h::diff_run(&ro, "");
    assert_eq(rr.exit, 0);
    assert_eq(rr.out.as_str(), want);

    let rd = h::compile_and_run(src);
    assert(rd.built && rd.exit == 0, "debug build runs");
    let dout = unsafe str::from_cstr(rd.out);
    assert_eq(dout, want);
    if cli::has_cc() {
        let rc = h::compile_and_run_c(src);
        assert(rc.built && rc.exit == 0, "C build runs");
        let cout = unsafe str::from_cstr(rc.out);
        assert_eq(cout, want);
    }
}

// End-to-end release/debug/C parity for closed-form checked arithmetic loops (including exact
// overflow trap boundary at n = 2^32 - 1 vs 2^32), narrow-IV bounded loops, and live inclusive loops.
@test
fn test_checked_loop_closed_form_and_overflow_parity() {
    let src = M"(
@noinline
fn sum_i64_incl(n: i64) i64 {
    let mut sum: i64 = 0;
    for i in 1..=n {
        sum += i;
    }
    return sum;
}

@noinline
fn sum_i32_excl(n: i32) i64 {
    let mut sum: i64 = 0;
    for i in 1..n {
        sum += i as i64;
    }
    return sum;
}

@noinline
fn sum_u32_excl(n: u32) u64 {
    let mut sum: u64 = 0;
    for i in 1..n {
        sum += i as u64;
    }
    return sum;
}

@noinline
fn sum_init_incl(init: i64, n: i64) i64 {
    let mut sum: i64 = init;
    for i in 1..=n {
        sum += i;
    }
    return sum;
}

@noinline
fn sub_const_loop(init: i64, n: i64) i64 {
    let mut sum: i64 = init;
    for _ in 0..n {
        sum -= 7;
    }
    return sum;
}

@noinline
fn live_incl_side_effect(n: i64, out: &mut i64) i64 {
    let mut sum: i64 = 0;
    for i in 1..=n {
        *out += 1;
        sum += i;
    }
    return sum;
}

pub fn main() i32 {
    println("{} {} {} {}", sum_i64_incl(-5), sum_i64_incl(0), sum_i64_incl(1), sum_i64_incl(100));
    println("{} {} {}", sum_i32_excl(-3), sum_i32_excl(1), sum_i32_excl(100));
    println("{} {} {}", sum_u32_excl(0), sum_u32_excl(1), sum_u32_excl(100));
    println("{} {}", sum_init_incl(-100, 10), sub_const_loop(50, 10));
    let mut cnt: i64 = 0;
    let ls = live_incl_side_effect(5, &mut cnt);
    println("{} {}", ls, cnt);
    return 0;
}
)";
    let want = "0 0 1 5050\n0 0 4950\n0 0 4950\n-45 -20\n15 5\n";
    let ro = h::diff_build(src, ["--profile=release"]);
    assert(ro.built, ro.diag.as_str());
    let rr = h::diff_run(&ro, "");
    assert_eq(rr.exit, 0);
    assert_eq(rr.out.as_str(), want);

    let rd = h::compile_and_run(src);
    assert(rd.built && rd.exit == 0, "debug build runs");
    assert_eq(unsafe str::from_cstr(rd.out), want);
    if cli::has_cc() {
        let rc = h::compile_and_run_c(src);
        assert(rc.built && rc.exit == 0, "C build runs");
        assert_eq(unsafe str::from_cstr(rc.out), want);
    }

    // Verify exact O(1) overflow boundary in release mode: n = 2^32 - 1 succeeds, n = 2^32 traps.
    let ovf_ok_src = M"(
@noinline
fn sum_i64_incl(n: i64) i64 {
    let mut sum: i64 = 0;
    for i in 1..=n {
        sum += i;
    }
    return sum;
}
pub fn main() i32 {
    let s = sum_i64_incl(4294967295);
    println("{}", s);
    return 0;
}
)";
    let bo = h::diff_build(ovf_ok_src, ["--profile=release"]);
    assert(bo.built, bo.diag.as_str());
    let rbo = h::diff_run(&bo, "");
    assert_eq(rbo.exit, 0);
    assert_eq(rbo.out.as_str(), "9223372034707292160\n");

    let ovf_trap_src = M"(
@noinline
fn sum_i64_incl(n: i64) i64 {
    let mut sum: i64 = 0;
    for i in 1..=n {
        sum += i;
    }
    return sum;
}
pub fn main() i32 {
    let s = sum_i64_incl(4294967296);
    println("{}", s);
    return 0;
}
)";
    let bt = h::diff_build(ovf_trap_src, ["--profile=release"]);
    assert(bt.built, bt.diag.as_str());
    let rbt = h::diff_run(&bt, "");
    assert(rbt.exit != 0, "n = 2^32 must trap on signed i64 overflow");
}

@test
fn from_coercion_in_block_if_switch_tuple() {
    let src = M"(
@noinline
fn pick_if(cond: bool, signed: bool, v: i64) i128 {
    let x: i128 = if cond {
        if signed {
            v
        } else {
            i128::from_i64(v + 1)
        }
    } else {
        0
    };
    return x;
}

@noinline
fn pick_blocks(cond: bool) i128 {
    let a: i128 = { 0 };
    let b: i128 = { -1 };
    let c: i128 = switch cond {
        true => { 0 },
        false => 7,
    };
    let d: i128 = switch cond {
        true => 5,
        false => panic("unreachable"),
    };
    let t: (i128, i128) = (2, { 3 });
    return a + b + c + d + t.0 + t.1;
}

pub fn main() i32 {
    let r1 = pick_if(false, true, 99);
    let r2 = pick_if(true, true, -4);
    let r3 = pick_if(true, false, 10);
    let r4 = pick_blocks(true);
    let mut bad = 0;
    if r1 != i128::from_i64(0) { bad |= 1; }
    if r2 != i128::from_i64(-4) { bad |= 2; }
    if r3 != i128::from_i64(11) { bad |= 4; }
    if r4 != i128::from_i64(9) { bad |= 8; }
    return bad;
}
)";
    let ro = h::diff_build(src, ["--profile=release"]);
    assert(ro.built, ro.diag.as_str());
    let rr = h::diff_run(&ro, "");
    assert_eq(rr.exit, 0);

    let rd = h::compile_and_run(src);
    assert(rd.built && rd.exit == 0, "debug build runs");
}
