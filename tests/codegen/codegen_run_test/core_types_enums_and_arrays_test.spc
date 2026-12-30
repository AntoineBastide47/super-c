// End-to-end runtime codegen tests for operators, control flow, enums/niches,
// aggregates/tuples/arrays, drops, and inline assembly.
import tests::codegen::codegen_run_test::helpers as *;
import tests::harness as h;
import tests::cli_harness as cli;

// Splice PRE ahead of `body`, build+run the program, and assert it exits with `code`.
fn run_exit(label: str, body: str, code: i32) {
    let mut src = String::from_str(PRE);
    src.push_str(body);
    h::expect_exit(label, &src, code);
}

fn operator_overload_lowering(b: &mut h::ExitBatch) {
    // The type descriptor a generic body's reflection reads is the instance's (`S<8>`), not the
    // declaration's (`S<E>`): a hash through it equals the derived one.
    b.add(
        "reflection in a generic extend reads the instance's descriptor",
        M"(import std::hash as *;
struct S<const E: usize> { pub x: UInt<E> }
extend<const E: usize> S<E> as Eq {}
extend<const E: usize> S<E> as Hash {
    pub fn hash_into<H: Hasher>(self: &S<E>, h: &mut H) { reflect_any_hash_into(self, h); }
}
struct D<const E: usize> { pub x: UInt<E> }
extend<const E: usize> D<E> as Eq {}
extend<const E: usize> D<E> as Hash {}
fn main() i32 {
    let s = S::<8> { x: UInt::<8>::from(5) };
    let d = D::<8> { x: UInt::<8>::from(5) };
    let t = S::<8> { x: UInt::<8>::from(6) };
    if hash(&s) != hash(&d) || hash(&s) != hash(&s.x) { return 1; }
    if hash(&s) == hash(&t) { return 2; }
    return 0;
}
)",
        0,
    );
    // Compound assignment on an operator-overloaded struct lowers through the method (C cannot += structs).
    exit_case(
        b,
        "struct compound assignment",
        "struct P { pub x: i32, }\nextend P { pub fn add(self: &P, o: &P) P { return P { x: self.x + o.x }; } pub fn mul(self: &P, o: &P) P { return P { x: self.x * o.x }; } }\nfn main() i32 { let mut a = P { x: 2 }; let b = P { x: 3 }; a += b; a *= b; unsafe exit(a.x); }\n",
        15,
    );
    // Bitwise and shift operators dispatch the same way. A shift's right operand is a COUNT, so it is
    // passed BY VALUE where `&` passes its operand by reference: the two are lowered differently.
    exit_case(
        b,
        "bitwise and shift overloads",
        "struct M { pub b: u32, }\nextend M { pub fn bit_and(self: &M, o: &M) M { return M { b: self.b & o.b }; } pub fn bit_or(self: &M, o: &M) M { return M { b: self.b | o.b }; } pub fn bit_xor(self: &M, o: &M) M { return M { b: self.b ^ o.b }; } pub fn bit_not(self: &M) M { return M { b: ~self.b }; } pub fn shl(self: &M, n: usize) M { return M { b: self.b << n as u32 }; } pub fn shr(self: &M, n: usize) M { return M { b: self.b >> n as u32 }; } }\nfn main() i32 {\n    let a = M { b: 0b1100 };\n    let b = M { b: 0b1010 };\n    let mut acc = a;\n    acc &= b;\n    acc |= M { b: 1 };\n    acc ^= M { b: 2 };\n    acc <<= 2;\n    acc >>= 1;\n    let n = (~a).b & 0xF;\n    unsafe exit(((a & b).b + (a | b).b + (a ^ b).b + (a << 1).b + (a >> 2).b + acc.b + n) as i32);\n}\n",
        80,
    );
    // A zero-sized struct's comparison calls its method too, also through references in a generic body.
    exit_case(
        b,
        "zero-sized struct operator",
        "@derive(Eq)\nstruct Z {}\nfn same<T: Eq>(a: &T, b: &T) bool { return *a == *b; }\nfn main() i32 { let a = Z {}; let b = Z {}; unsafe exit(same(&a, &b) as i32 * 5 + (a != b) as i32); }\n",
        5,
    );
    // String patterns in switch compare through str's eq, incl. inside an enum payload.
    exit_case(
        b,
        "string switch patterns",
        "fn pick(s: str) i32 { return switch s { \"build\" => 1, \"fmt\" => 2, _ => 3, }; }\nfn pay(o: Option<str>) i32 { return switch o { Some(\"x\") => 10, Some(_) => 20, None => 30, }; }\nfn main() i32 { unsafe exit(pick(\"build\") + pick(\"fmt\") * 2 + pick(\"?\") * 3 + pay(Option::<str>::Some(\"x\")) + pay(Option::<str>::Some(\"y\")) + pay(Option::<str>::None)); }\n",
        74,
    );
    // String range patterns test through str's cmp (lexicographic buckets).
    exit_case(
        b,
        "string range patterns",
        "fn bucket(s: str) i32 { return switch s { \"a\"..\"m\" => 1, \"m\"..\"z\" => 2, _ => 3, }; }\nfn main() i32 { unsafe exit(bucket(\"apple\") + bucket(\"pear\") * 2 + bucket(\"~t\") * 3); }\n",
        14,
    );
}

fn user_index_on_concrete_structs(b: &mut h::ExitBatch) {
    // A struct's own `index`/`index_mut` (a plain extend or a generic conformance) is called for a
    // read, a store, a compound store and `&mut v[i]`, at run time and in a constant.
    exit_case(
        b,
        "user index and index_mut",
        "struct W { pub e: [i32; 3] }\nextend W {\n    pub fn index(self: &W, i: usize) &i32 { return &unsafe self.e[i]; }\n    pub fn index_mut(self: &mut W, i: usize) &mut i32 { return &mut unsafe self.e[i]; }\n}\nstruct V<T, const N: usize> { pub e: [T; N] }\nextend<T: Copy, const N: usize> V<T, N> as Index<T, []T> {\n    pub fn index(self: &V<T, N>, i: usize) &T { if i >= N { panic(\"oob\"); } return &unsafe self.e[i]; }\n    pub fn index_range(self: &V<T, N>, r: Range<usize>) []T { return unsafe Slice::<T> { ptr: (&self.e[0] as *const T) + r.start, len: r.end - r.start }; }\n}\nextend<T: Copy, const N: usize> V<T, N> as IndexMut<T, []mut T> {\n    pub fn index_mut(self: &mut V<T, N>, i: usize) &mut T { if i >= N { panic(\"oob\"); } return &mut unsafe self.e[i]; }\n    pub fn index_range_mut(self: &mut V<T, N>, r: Range<usize>) []mut T { return unsafe SliceMut::<T> { ptr: (&mut self.e[0] as *mut T) + r.start, len: r.end - r.start }; }\n}\nfn k() i32 {\n    let mut v = V::<i32, 2> { e: [1, 2] };\n    v[1] = 7;\n    return v[1];\n}\nconst K: i32 = k();\nfn main() i32 {\n    let mut w = W { e: [1, 2, 3] };\n    w[1] = 9;\n    w[0] += 4;\n    let r = &mut w[2];\n    *r = 10;\n    let mut v = V::<i32, 3> { e: [1, 2, 3] };\n    v[2] = w[0] + w[1];\n    v[0] *= 3;\n    unsafe exit(w[0] + w[1] + w[2] + v[0] + v[2] + K);\n}\n",
        48,
    );
}

fn user_index_range_on_concrete_structs(b: &mut h::ExitBatch) {
    // `v[lo..hi]` on a struct calls its `index_range` with the bounds in a `Range<usize>` (a missing
    // start is 0, a missing end its `len()`), `&mut v[lo..hi]` its `index_range_mut`, in a generic
    // body, at run time and in a constant.
    exit_case(
        b,
        "user index_range and index_range_mut",
        "struct V<const N: usize> { pub e: [i32; N] }\nextend<const N: usize> V<N> { pub fn len(self: &V<N>) usize { return N; } }\nextend<const N: usize> V<N> as Index<i32, []i32> {\n    pub fn index(self: &V<N>, i: usize) &i32 { return &unsafe self.e[i]; }\n    pub fn index_range(self: &V<N>, r: Range<usize>) []i32 {\n        let hi = r.end + (r.inclusive as usize);\n        if r.start > hi || hi > N { panic(\"oob\"); }\n        return unsafe Slice::<i32> { ptr: (&self.e[0] as *const i32) + r.start, len: hi - r.start };\n    }\n}\nextend<const N: usize> V<N> as IndexMut<i32, []mut i32> {\n    pub fn index_mut(self: &mut V<N>, i: usize) &mut i32 { return &mut unsafe self.e[i]; }\n    pub fn index_range_mut(self: &mut V<N>, r: Range<usize>) []mut i32 {\n        let hi = r.end + (r.inclusive as usize);\n        if r.start > hi || hi > N { panic(\"oob\"); }\n        return unsafe SliceMut::<i32> { ptr: (&mut self.e[0] as *mut i32) + r.start, len: hi - r.start };\n    }\n}\nfn sum(s: []i32) i32 { let mut t = 0; for x in s { t += x; } return t; }\nfn tail<const N: usize>(v: &V<N>, k: usize) []i32 { return v[k..]; }\nfn ts() i32 { let v = V::<4> { e: [1, 2, 3, 4] }; return sum(v[1..]); }\nconst TS: i32 = ts();\nfn main() i32 {\n    let mut v = V::<4> { e: [1, 2, 3, 4] };\n    let w = &mut v[2..];\n    w[0] = 7;\n    unsafe exit(sum(v[1..3]) + sum(v[..=1]) * 10 + sum(tail(&v, 3)) + TS);\n}\n",
        52,
    );
}

// Of two conformances to one operator interface, the one whose extend bounds the operand's instance
// does not satisfy (`V<T: Int, N>` for `V<bool, 2>`) is no candidate.
fn operator_candidates_respect_extend_bounds(b: &mut h::ExitBatch) {
    b.add(
        "bounded and concrete BitAnd",
        M"(interface Int: Copy {}
extend i32 as Int {}
struct V<T, const N: usize> { pub e: [T; N] }
extend<const N: usize> V<bool, N> as BitAnd {
    type Output = V<bool, N>;
    pub fn bit_and(self: &V<bool, N>, o: &V<bool, N>) V<bool, N> {
        let mut r = *self;
        for i in 0..N { unsafe { r.e[i] = self.e[i] && o.e[i]; } }
        return r;
    }
}
extend<T: Int, const N: usize> V<T, N> as BitAnd {
    type Output = V<T, N>;
    pub fn bit_and(self: &V<T, N>, o: &V<T, N>) V<T, N> { return *self; }
}
fn main() i32 {
    let c = V::<bool, 2> { e: [true, false] } & V::<bool, 2> { e: [true, true] };
    let d = V::<i32, 2> { e: [3, 4] } & V::<i32, 2> { e: [1, 1] };
    return c.e[0] as i32 + c.e[1] as i32 * 2 + d.e[1];
}
)",
        5,
    );
}

// Two generic conformances of one type to one interface whose arguments both fit (`i32 as Count<T>`
// with `T: Num`, `i32 as Count<W<T>>`): the bound check, the dispatch at run time and in a constant
// all take the one whose bounds hold; and two generic conformances whose interface-solved parameters
// have disjoint bounds (`T as Mix<U>` with `U: Fl`, `T as Mix<bool>`) do not conflict.
fn conformance_chosen_by_bounds(b: &mut h::ExitBatch) {
    b.add(
        "Count<f32> and Count<W<f32>> on i32",
        M"(interface Num: Copy {}
extend f32 as Num {}
struct W<T: Num> { pub v: T }
interface Count<G>: Copy { fn count(self: Self) i32; }
extend<T: Num> i32 as Count<T> { pub fn count(self: i32) i32 { return self; } }
extend<T: Num> i32 as Count<W<T>> { pub fn count(self: i32) i32 { return self + 1; } }
fn steps<G, U: Count<G>>(x: G, n: U) i32 { let _ = x; return n.count(); }
const A: i32 = steps(1.0f32, 3);
const B: i32 = steps(W::<f32> { v: 1.0 }, 3);
fn main() i32 { let n: i32 = 3; return steps(1.0f32, n) + steps(W::<f32> { v: 1.0 }, n) * 10 + A + B * 2; }
)",
        54,
    );
    b.add(
        "Mix<U: Fl> and Mix<bool>",
        M"(interface Fl: Copy { fn lerp(a: Self, b: Self, t: Self) Self; }
extend f32 as Fl { pub fn lerp(a: f32, b: f32, t: f32) f32 { return a + (b - a) * t; } }
interface Mix<A>: Copy { fn mix(self: Self, y: Self, a: A) Self; }
extend<U: Fl> f32 as Mix<U> { pub fn mix(self: f32, y: f32, a: U) f32 { let _ = a; return self + y; } }
extend f32 as Mix<bool> { pub fn mix(self: f32, y: f32, a: bool) f32 { return if a { y } else { self }; } }
fn mix<G: Mix<A>, A>(x: G, y: G, a: A) G { return x.mix(y, a); }
fn gen<T: Fl>(x: f32, t: T) f32 { return mix(x, 2.0, t); }
fn main() i32 { return (mix(1.0f32, 6.0f32, true) + gen(1.0, 0.5f32)) as i32; }
)",
        9,
    );
}

// Through a generic type named without arguments (`V::new(..)`), the argument count picks among
// associated functions of disjoint extends, and the instance follows from the chosen one.
fn argument_count_picks_an_associated_function(b: &mut h::ExitBatch) {
    b.add(
        "V::new with 2 and 3 arguments",
        "struct V<T, const N: usize> { pub e: [T; N] }\nextend<T: Copy> V<T, 2> { pub fn new(x: T, y: T) V<T, 2> { return V::<T, 2> { e: [x, y] }; } }\nextend<T: Copy> V<T, 3> { pub fn new(x: T, y: T, z: T) V<T, 3> { return V::<T, 3> { e: [x, y, z] }; } }\nfn main() i32 { let a = V::new(1, 2); let b = V::new(1, 2, 3); return a.e[1] + b.e[2] * 10; }\n",
        32,
    );
    // Called, not inlined: each instance's symbol names the argument its extend fixes.
    b.add(
        "V::new with 2 and 3 arguments, not inlined",
        "struct V<T, const N: usize> { pub e: [T; N] }\nextend<T: Copy> V<T, 2> { @noinline pub fn new(x: T, y: T) V<T, 2> { return V::<T, 2> { e: [x, y] }; } }\nextend<T: Copy> V<T, 3> { @noinline pub fn new(x: T, y: T, z: T) V<T, 3> { return V::<T, 3> { e: [x, y, z] }; } }\nfn main() i32 { let a = V::new(1, 2); let b = V::new(1, 2, 3); return a.e[1] + b.e[2] * 10; }\n",
        32,
    );
}

fn operators_of_generic_shapes(b: &mut h::ExitBatch) {
    // An overloaded operator from an extend whose parameter only the interface solves (`K`), a
    // scalar-on-the-left operator through a type parameter's generic conformance, and more than eight
    // same-named operator methods on one type.
    exit_case(
        b,
        "keyed operators and a generic conformance through a type parameter",
        "struct M<const C: usize, const R: usize> { pub v: [[i32; R]; C] }\nextend<const C: usize, const R: usize, const K: usize> M<C, R> as Mul<M<K, C>> {\n    type Output = M<K, R>;\n    pub fn mul(self: &M<C, R>, b: &M<K, C>) M<K, R> {\n        let mut m = M::<K, R> { v: [[0; R]; K] };\n        for k in 0..K { for r in 0..R { for i in 0..C { unsafe { m.v[k][r] = m.v[k][r] + self.v[i][r] * b.v[k][i]; } } } }\n        return m;\n    }\n}\nextend<const C: usize, const R: usize> M<C, R> as Mul<i32> {\n    type Output = M<C, R>;\n    pub fn mul(self: &M<C, R>, s: &i32) M<C, R> {\n        let mut m = *self;\n        for k in 0..C { for r in 0..R { unsafe { m.v[k][r] = self.v[k][r] * *s; } } }\n        return m;\n    }\n}\nextend<const C: usize, const R: usize> M<C, R> as Mul<bool> {\n    type Output = M<C, R>;\n    pub fn mul(self: &M<C, R>, s: &bool) M<C, R> { return *self; }\n}\nstruct D { pub x: i32 }\nextend D as Div<i8> { type Output = i32; pub fn div(self: &D, o: &i8) i32 { return 1; } }\nextend D as Div<i16> { type Output = i32; pub fn div(self: &D, o: &i16) i32 { return 2; } }\nextend D as Div<i32> { type Output = i32; pub fn div(self: &D, o: &i32) i32 { return self.x / *o; } }\nextend D as Div<i64> { type Output = i32; pub fn div(self: &D, o: &i64) i32 { return 4; } }\nextend D as Div<u8> { type Output = i32; pub fn div(self: &D, o: &u8) i32 { return 5; } }\nextend D as Div<u16> { type Output = i32; pub fn div(self: &D, o: &u16) i32 { return 6; } }\nextend D as Div<u32> { type Output = i32; pub fn div(self: &D, o: &u32) i32 { return 7; } }\nextend D as Div<u64> { type Output = i32; pub fn div(self: &D, o: &u64) i32 { return 8; } }\nextend D as Div<f32> { type Output = i32; pub fn div(self: &D, o: &f32) i32 { return 9; } }\nextend D as Div<f64> { type Output = i32; pub fn div(self: &D, o: &f64) i32 { return 10; } }\ninterface Sc: Copy { fn sub(self: &Self, o: &Self) Self; }\nextend i32 as Sc { pub fn sub(self: &i32, o: &i32) i32 { return *self - *o; } }\nstruct V { pub x: i32 }\nextend<T: Sc> T as Sub<V> { type Output = V; pub fn sub(self: &T, v: &V) V { return V { x: 100 - v.x }; } }\nfn lhs<T: Sc>(t: T, v: V) V { return t - v; }\nfn main() i32 {\n    let a = M::<2, 3> { v: [[1, 2, 3], [4, 5, 6]] };\n    let b = M::<3, 2> { v: [[1, 0], [0, 1], [1, 1]] };\n    let p = a * b * 2;\n    let d = D { x: 12 } / 4;\n    unsafe exit(p.v[2][2] + d + lhs(7, V { x: 90 }).x);\n}\n",
        31,
    );
    // In a generic body, a fixed argument of the right operand's type (`3` in `V<T, 3>`) chooses the
    // conformance whose parameter has it.
    exit_case(
        b,
        "a right operand over a type parameter",
        "struct V<T, const N: usize> { pub e: [T; N] }\nstruct G<T> { pub k: T }\nextend<T: Copy> G<T> as Mul<V<T, 3>> {\n    type Output = i32;\n    pub fn mul(self: &G<T>, v: &V<T, 3>) i32 { return 30; }\n}\nextend<T: Copy> G<T> as Mul<V<T, 4>> {\n    type Output = i32;\n    pub fn mul(self: &G<T>, v: &V<T, 4>) i32 { return 40; }\n}\nfn g<T: Copy>(x: G<T>, t: T) i32 {\n    return x * V::<T, 3> { e: [t, t, t] } + x * V::<T, 4> { e: [t, t, t, t] };\n}\nfn main() i32 {\n    unsafe exit(g(G::<i32> { k: 1 }, 2));\n}\n",
        70,
    );
    // A compound assignment chooses its overload as the plain operator does: `v += 1` takes
    // `Add<i32>`, a by-value shift count stays by value, and an unsuffixed literal takes the
    // conformance's type (`w * 3` with `Mul<u8>`).
    exit_case(
        b,
        "compound assignments and literal right operands",
        "struct V { pub x: i32 }\nextend V as Add { type Output = V; pub fn add(self: &V, o: &V) V { return V { x: self.x + o.x }; } }\nextend V as Add<i32> { type Output = V; pub fn add(self: &V, s: &i32) V { return V { x: self.x + *s }; } }\nextend V as Shl<V> { type Output = V; pub fn shl(self: &V, n: V) V { return V { x: self.x << n.x }; } }\nstruct W { pub x: u8 }\nextend W as Mul { type Output = W; pub fn mul(self: &W, o: &W) W { return W { x: self.x * o.x }; } }\nextend W as Mul<u8> { type Output = W; pub fn mul(self: &W, s: &u8) W { return W { x: self.x * *s }; } }\nfn main() i32 {\n    let mut v = V { x: 1 };\n    v += 1;\n    v += V { x: 1 };\n    v <<= V { x: 2 };\n    let w = W { x: 2 } * 3;\n    let mut u = W { x: 1 };\n    u *= 5;\n    unsafe exit(v.x + w.x as i32 + u.x as i32);\n}\n",
        23,
    );
}

fn escaped_names_stay_distinct(b: &mut h::ExitBatch) {
    // An escaped name gains a `_` (`sqrt` is a <tgmath.h> macro, `int` a keyword, `printf` a library
    // symbol), so a name that already ends in `_` after such a stem gains one too: each pair below
    // links as two symbols.
    exit_case(
        b,
        "escaped and underscored names",
        "fn sqrt(x: i32) i32 { return x + 1; }\nfn sqrt_(x: i32) i32 { return x + 2; }\nfn printf(x: i32) i32 { return x + 3; }\nfn printf_(x: i32) i32 { return x + 4; }\nstruct S { pub v: i32 }\nextend S {\n    pub fn int(self: &S) i32 { return self.v; }\n    pub fn int_(self: &S) i32 { return self.v * 2; }\n}\ninterface Root { fn sqrt_(self: Self) Self; }\nextend f32 as Root { pub fn sqrt_(self: f32) f32 { return self + 1.0; } }\nfn main() i32 {\n    let s = S { v: 5 };\n    unsafe exit(sqrt(0) + sqrt_(0) + printf(0) + printf_(0) + s.int() + s.int_() + (4.0f32.sqrt() + 4.0f32.sqrt_()) as i32);\n}\n",
        32,
    );
}

@test
fn prelude_names_stay_distinct() {
    // A program of one user module spells its symbols without a module prefix, as the prelude does,
    // so a top-level name a prelude item also has (`format`, `likely`, `Global`, `FpClass`) gains a
    // `_`, and so does a name that ends in `_` after such a stem: the program builds and both sides
    // keep their own symbols (std's `likely` and `Global__alloc`, the prelude `FpClass`).
    run_exit(
        "user items named as prelude items",
        "@noinline\nfn format(buf: *mut char, n: usize, fmt: *const char, ...) i32 { unsafe *buf = 0 as char; return n as i32 + (unsafe *fmt == 0 as char) as i32; }\n@noinline\nfn format_(x: i32) i32 { return x + 1; }\n@noinline\nfn likely(c: i32) i32 { return c + 2; }\nstruct Global { pub a: i32 }\nextend Global { @noinline pub fn alloc(self: &Global) i32 { return self.a; } }\nenum FpClass { FP_ZERO, FP_NAN }\n@noinline\nfn pick(n: i32) FpClass { if n > 0 { return FpClass::FP_NAN; } return FpClass::FP_ZERO; }\nfn main() i32 {\n    let mut b: [char; 4] = [1 as char; 4];\n    let mut v = Vector::<i32>::new();\n    v.push(Global { a: 3 }.alloc());\n    let f = switch f16::from_f32(0.0).classify() { FP_ZERO => 16, _ => 0, };\n    let e = switch pick(1) { FP_ZERO => 0, FP_NAN => 8, };\n    println(\"{}\", v[0]);\n    return format(&mut b[0], 4, \"\\0\".ptr() as *const char, 7) + format_(1) + likely(1) + v[0] + e + f;\n}\n",
        37,
    );
}

fn matchertext(b: &mut h::ExitBatch) {
    // Plain literals decode verbatim (embedded quotes, no escape processing); interpolation
    // desugars through the sugar_fmt_* path; format() accepts a matchertext template with `{}`
    // placeholders; interp segments keep doubled braces (they are matchers, not escapes).
    exit_case(
        b,
        "matchertext literals and interpolation",
        "fn main() i32 {\n    let a = M\"(ab\"cd)\";\n    let b = M[]\"(v=[10 + 4] q=[a.len() as i32])\";\n    let mut r = 0;\n    if a.len() == 5 { r += 1; }\n    if a[2] == 34u8 { r += 2; }\n    if b.as_str() == \"v=14 q=5\" { r += 4; }\n    if M\"[mix {a} (b)]\" == \"mix {a} (b)\" { r += 8; }\n    let f = format(M\"(x={} {{lit}})\", 9);\n    if f.as_str() == \"x=9 {lit}\" { r += 16; }\n    const K: str = M\"(k)\";\n    if K == \"k\" { r += 32; }\n    let g = M[]\"(brace {{x}} [1])\";\n    if g.as_str() == \"brace {{x}} 1\" { r += 64; }\n    return r - 127;\n}\n",
        0,
    );
    // The runtime hole guard: a spliced value must itself be matchertext; compliant values
    // (matched matchers) pass, a breakout value panics; format() args stay unchecked.
    exit_case(
        b,
        "matchertext hole guard accepts compliant values",
        "fn main() i32 { let ok = \"(a) [b] {c}\"; let s = M{}\"(v={ok})\"; let f = format(\"{}\", \"loose (\"); let mut r = s.len() as i32; if f.len() == 7 { r += 1; } return r - 14; }\n",
        0,
    );
    b.add_trap(
        "a non-matchertext hole value panics, not splices",
        "fn main() i32 { let evil = \"Eve(\"; let s = M{}\"(Hi {evil})\"; return s.len() as i32; }\n",
        "panic: matchertext interpolation: value is not matchertext",
    );
}

fn inlined_callee_keeps_its_guarded_drop(b: &mut h::ExitBatch) {
    // `f` is small enough to inline into `main` and carries a flag-guarded drop: the splice must
    // rebase the flag local with the callee's locals, or the guard reads a caller local. Under the
    // leak gate a wrong guard is a leak or a double free, both nonzero exits.
    exit_case(
        b,
        "inlined guarded drop",
        "pub fn take(s: String) { s.free(); }\npub fn f(c: bool) i32 { let s = String::from_str(\"abc\"); if c { take(s); return 1; } return s.len() as i32; }\nfn main() i32 { unsafe exit(f(true) + f(false)); }\n",
        4,
    );
}

fn arithmetic(b: &mut h::ExitBatch) {
    exit_case(b, "precedence", "fn main() i32 { unsafe exit(1 + 2 * 3 - 4 / 2); }\n", 5);
    exit_case(b, "mixed precedence", "fn main() i32 { unsafe exit(17 % 5 + 100 / 7 + 6 & 3); }\n", 2);
    exit_case(
        b,
        "bitwise",
        "fn main() i32 { let a: i32 = 6 & 3; let b: i32 = 6 | 1; let c: i32 = 1 << 4; unsafe exit(a + b + c); }\n",
        25,
    );
    exit_case(b, "right shift", "fn main() i32 { let mut x: i32 = 32; x >>= 2; unsafe exit(x + (16 >> 2)); }\n", 12);
    exit_case(b, "unary neg", "fn main() i32 { let y: i32 = -5; unsafe exit(0 - y); }\n", 5);
    exit_case(b, "unary not", "fn main() i32 { unsafe exit(switch !false { true => 7, _ => 0, }); }\n", 7);
}

fn control_flow(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "while break",
        "fn main() i32 { let mut i: i32 = 0; while true { if i >= 5 { break; } i = i + 1; } unsafe exit(i); }\n",
        5,
    );
    exit_case(
        b,
        "for continue",
        "fn main() i32 { let mut t: i32 = 0; for i in 0..5 { if i == 2 { continue; } t = t + i; } unsafe exit(t); }\n",
        8,
    );
    exit_case(
        b,
        "nested for",
        "fn main() i32 { let mut t: i32 = 0; for i in 0..3 { for j in 0..3 { t = t + 1; } } unsafe exit(t); }\n",
        9,
    );
    exit_case(
        b,
        "do while",
        "fn main() i32 { let mut i: i32 = 0; let mut s: i32 = 0; do { s = s + i; i = i + 1; } while i < 5; unsafe exit(s); }\n",
        10,
    );
    exit_case(
        b,
        "do while runs once",
        "fn main() i32 { let mut n: i32 = 0; do { n = n + 7; } while false; unsafe exit(n); }\n",
        7,
    );
    // A loop over a `static mut` steps it in the body: a `for` header cannot spell the static.
    exit_case(
        b,
        "while over a static",
        "static mut N: i32 = 0;\nfn more() bool { return true; }\nfn drain() { while unsafe N > 1 { if !more() { return; } unsafe N -= 1; } unsafe N = 0; }\nfn main() i32 { unsafe N = 5; drain(); unsafe exit(unsafe N + 3); }\n",
        3,
    );
    // An exit from a range loop inside `loop` reads the index after the C loops close.
    exit_case(
        b,
        "range index read past an infinite loop",
        "fn find(xs: []i32, n: i32) i32 { let mut k: i32 = 0; loop { k += 1; if k > 100 { return -1; } for i in 0..n { if k == xs[i as usize] { return i; } } } }\nfn main() i32 { unsafe exit(find([9, 4, 7], 3)); }\n",
        1,
    );
}

fn float_constants_exact(b: &mut h::ExitBatch) {
    // Folded float consts and static float slots keep every bit: each is compared at run time with
    // the value libc parses (or computes) from the same text, and infinity and NaN stay valid C.
    exit_case(
        b,
        "exact float consts and statics",
        "extern \"C\" { fn strtod(s: *const char, e: *mut *mut char) f64; }\nstruct P { pub a: f64, pub b: f32 }\nconst PI: f64 = 3.14159265358979;\nconst TAU: f64 = PI * 2.0;\nconst F: f32 = 0.1;\nconst PINF: f64 = PI * 1e308;\nconst QNAN: f64 = PINF - PINF;\nstatic mut SP: P = P { a: PI / 7.0, b: 0.1 };\nfn rd(s: str) f64 { return unsafe strtod(s.ptr() as *const char, null); }\nfn main() i32 {\n    let pi = rd(\"3.14159265358979\");\n    let q = QNAN + pi;\n    let mut bad = 0;\n    if PI != pi { bad |= 1; }\n    if TAU != pi * 2.0 { bad |= 2; }\n    if F != rd(\"0.1\") as f32 { bad |= 4; }\n    if PINF <= pi * 1e300 || q == q { bad |= 8; }\n    if unsafe SP.a != pi / 7.0 || unsafe SP.b != rd(\"0.1\") as f32 { bad |= 16; }\n    unsafe exit(bad);\n}\n",
        0,
    );
}

// Below 1, `acosh` is NaN (C Annex F). On wasm the C library is std's (`std::rt::libm`), also from -2
// down, where musl's cancels to -inf or a number for a large magnitude (-8192 gives -inf).
fn acosh_domain(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "acosh below 1",
        "fn main() i32 {\n    let xs: [f64; 6] = [0.5, -1.0, -2.0, -8192.0, -1.0e7, -6.0e7];\n    let mut bad = 0;\n    for i in 0..6 {\n        if !xs[i].acosh().is_nan() { bad |= 1 << i; }\n    }\n    unsafe exit(bad);\n}\n",
        0,
    );
}

fn switches(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "switch literal + name binding",
        "fn classify(c: i32) i32 { return switch c { 0 => 100, 7 => 7, n => n + 1, }; }\nfn main() i32 { unsafe exit(classify(41)); }\n",
        42,
    );
    exit_case(
        b,
        "switch ranges",
        "fn s(n: i32) i32 { return switch n { 0..10 => 1, 10..=20 => 2, _ => 3, }; }\nfn main() i32 { unsafe exit(s(15)); }\n",
        2,
    );
    exit_case(
        b,
        "switch char range",
        "fn d(c: char) i32 { return switch c { '0'..='9' => 1, _ => 0, }; }\nfn main() i32 { unsafe exit(d('7')); }\n",
        1,
    );
    exit_case(
        b,
        "switch or-pattern",
        "fn k(c: i32) i32 { return switch c { 1 | 2 | 3 => 10, 4..=9 | 20 => 20, _ => 0, }; }\nfn main() i32 { unsafe exit(k(2) + k(20) + k(99)); }\n",
        30,
    );
}

// An explicit discriminant may name an earlier variant of its own enum, a variant of another enum,
// or a constant: the value is the same in a constant, a static_assert, the emitted C enum, a cast and
// a switch, and the next implicit discriminant follows it.
fn enum_discriminant_references(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "discriminants that reference variants and constants",
        M"(enum E { A = 1, D = E::A as i32 + 20, F }
const K: i32 = 5;
enum G { X = K * 2, Y = E::D as i32 + 1, Z }
const CD: i32 = E::D as i32;
static_assert(E::D as i32 == 21);
static_assert(E::F as i32 == 22);
static_assert(G::Z as i32 == 23);
fn pick(e: E) i32 { return switch e { A => 1, D => 2, F => 3 }; }
fn main() i32 {
    let d = E::D;
    let f = E::F;
    let z = G::Z;
    let mut bad = 0;
    if CD != 21 { bad = 1; }
    if d as i32 != 21 { bad = 2; }
    if f as i32 != 22 { bad = 3; }
    if G::X as i32 != 10 { bad = 4; }
    if G::Y as i32 != 22 { bad = 5; }
    if z as i32 != 23 { bad = 6; }
    if pick(d) != 2 || pick(f) != 3 { bad = 7; }
    unsafe exit(bad);
}
)",
        0,
    );
}

// An empty string literal inside a constant aggregate that the engine evaluates (a field names a
// constant) is static data: a pointer to a byte array and length 0.
fn constant_aggregate_holds_empty_string(b: &mut h::ExitBatch) {
    b.add(
        "empty string in an evaluated constant aggregate",
        "struct S { pub a: str<'static>, pub n: u32 }\nconst K: u32 = 0xFF;\nconst T: [S; 2] = [S { a: \"\", n: K }, S { a: \"z\", n: K + 1 }];\nfn main() i32 {\n  let t: []S = T;\n  if t[0].a.len() != 0 || t[0].n != 255 || t[1].a != \"z\" || t[1].n != 256 {\n    return 1;\n  }\n  return 0;\n}\n",
        0,
    );
}

// A reference inside a constant or static to another constant or static is the address of that
// item's emitted storage: a whole item, an element or a field of it, a slice of it, a `str`, a chain
// of references, one returned by a `const fn`, and a `static mut`. A temporary gets its own storage.
const CONST_REFS: str = M"(extern "C" { fn exit(code: i32) void; }
struct R<'a> { pub r: &'a [i32; 2] }
struct P { pub x: i32, pub y: [i32; 3] }
struct N<'a> { pub p: &'a P, pub e: &'a i32, pub s: []'a i32, pub t: &'a str<'a> }
enum E { A(P), B }
const K: [i32; 2] = [5, 6];
const CR: R<'static> = R { r: &K };
const A: i32 = 7;
const QA: &i32 = &A;
const PP: P = P { x: 1, y: [2, 3, 4] };
const B: [i32; 3] = [10, 20, 30];
const CA: &[i32; 3] = &B;
const CC: &&[i32; 3] = &CA;
const T: str = "hello";
const N1: N<'static> = N { p: &PP, e: &PP.y[2], s: B[1..3], t: &T };
const SL: []i32 = K[0..1];
const TMP: &[i32; 2] = &[8, 9];
const P5: &i32 = &5;
const PQ: &&i32 = &&A;
const EV: E = E::A(P { x: 3, y: [4, 5, 6] });
const fn py(e: &E) &i32 {
    return switch e {
        A(p) => &p.y[1],
        B => &K[0],
    };
}
const PY: &i32 = py(&EV);
static mut SM: &[i32; 2] = &K;
static mut CNT: i32 = 1;
static mut PC: *mut i32 = unsafe &mut CNT;
fn main() i32 {
    let mut bad = 0;
    if CR.r[1] != 6 { bad += 1; }
    if *QA != 7 || CC[2] != 30 { bad += 2; }
    if N1.p.y[1] != 3 || *N1.e != 4 || N1.s[1] != 30 || N1.s.len() != 2 || N1.t.len() != 5 { bad += 4; }
    if SL.len() != 1 || SL[0] != 5 || TMP[1] != 9 || *PY != 5 || *P5 != 5 || **PQ != 7 { bad += 8; }
    if unsafe SM[0] != 5 { bad += 16; }
    unsafe *PC = 4;
    if unsafe CNT != 4 { bad += 32; }
    if CR.r as *const [i32; 2] != &K as *const [i32; 2] || SL.as_ptr() != &K[0] as *const i32 { bad += 64; }
    unsafe exit(bad); return 0;
}
)";

fn constant_references_address_items(b: &mut h::ExitBatch) {
    b.add("references to constants and statics inside constants", CONST_REFS, 0);
}

@test
fn constant_references_emit_addresses() {
    let c = h::compile_c(CONST_REFS);
    assert(c.ok(), "the program compiles");
    assert(c.code_has("R CR = { .r = (void *)&K };"), "a reference to a constant addresses its storage");
    assert(c.code_has("int32_t *PC = (void *)&CNT;"), "a reference to a static addresses its storage");
    assert(c.code_has(".e = (void *)&PP.y[2]"), "a field reference addresses the field");
}

const GENERIC_ENUM_CONSTANTS_SRC: str = M"(struct Z {}
enum E<T> { A(T), B }
struct S { pub o: Option<i32>, pub r: &'static Option<i32> }
const OK: Option<i32> = Option::Some(3);
const NO: Option<i32> = Option::None;
const NN: Option<Option<i32>> = Option::Some(Option::Some(4));
const R: Result<i32, u8> = Result::Err(7u8);
const UE: E<i64> = E::A(9);
const P: &Option<i32> = &OK;
const ARR: [Option<i32>; 2] = [Option::Some(1), Option::None];
const OS: Option<str> = Option::Some("hey");
const SS: S = S { o: Option::Some(6), r: &OK };
const OZ: Option<Z> = Option::Some(Z {});
const fn wrap<T>(x: T) Option<T> { return Option::Some(x); }
const WR: Option<u64> = wrap(11u64);
static mut SO: Option<i32> = Option::Some(5);
fn main() i32 {
    let mut s = 0;
    if let Some(x) = OK { s += x; }
    if let None = NO { s += 1; }
    if let Some(Some(y)) = NN { s += y; }
    if let Err(e) = R { s += e; }
    if let A(z) = UE { s += z as i32; }
    if let Some(x) = *P { s += x; }
    if let Some(x) = ARR[0] { s += x; }
    if let Some(t) = OS { s += t.len() as i32; }
    if let Some(x) = SS.o { s += x; }
    if let Some(x) = *SS.r { s += x; }
    if let Some(_) = OZ { s += 1; }
    if let Some(w) = WR { s += w as i32; }
    if let Some(w) = unsafe SO { s += w; }
    return s - (3 + 1 + 4 + 7 + 9 + 3 + 1 + 3 + 6 + 3 + 1 + 11 + 5);
}
)";

// A constant of a generic enum instance is static data like any other aggregate: the standard
// and user enums, nested instances, one inside an array, a struct and a
// `static mut`, one a `const fn` builds, and a zero-sized payload (it has no C member).
@test
fn generic_enum_constants() {
    h::expect_c(
        "a generic enum constant",
        GENERIC_ENUM_CONSTANTS_SRC,
        "Option__i32 OK = { .tag = Option_Some, .payload.Some = { ._0 = 3 } };",
    );
    h::expect_c(
        "a zero-sized payload takes no initializer",
        GENERIC_ENUM_CONSTANTS_SRC,
        "Option__Z OZ = { .tag = Option_Some };",
    );
}

fn generic_enum_constants_cases(b: &mut h::ExitBatch) {
    b.add("generic enum constants", GENERIC_ENUM_CONSTANTS_SRC, 0);
}

// A two-variant enum whose one payload is a reference or a `Box` of a value that is not `dyn` keeps
// its discriminant in the payload's pointer word (null is the variant without payload): it has no
// tag and the size of the payload. Every read and write agrees on it in the native backend and in C:
// construction, matching through references and in generic code, drop, constants and `zeroed`.
@test
fn niche_enums() {
    const SRC: str = M"(interface Shape { fn area(self: &Self) i32; }
struct Sq { pub s: i32 }
extend Sq as Shape { fn area(self: &Self) i32 { return self.s * self.s; } }
struct Node { pub v: i32 }
enum Rev<T> { Empty, Full(T) }
enum Named<T> { Has { r: T }, Not }
const K: i32 = 5;
const NR: Option<&i32> = Option::None;
const SR: Option<&i32> = Option::Some(&K);
fn first(v: &Vector<Node>) Option<&Node> {
    if v.len() == 0 { return Option::None; }
    return Option::Some(&v[0]);
}
fn count<T>(os: &[Option<T>; 3]) i32 {
    return os[0].is_some() as i32 + os[1].is_some() as i32 + os[2].is_some() as i32;
}
fn main() i32 {
    let x = 7;
    let n = Node { v: 4 };
    let mut m = Node { v: 1 };
    let a: Option<&i32> = Option::Some(&x);
    let mut b: Option<&mut Node> = Option::Some(&mut m);
    let c: Option<Box<Node>> = Option::Some(Box::<Node>::new(Node { v: 3 }));
    let d: Rev<&Node> = Rev::Full(&n);
    let e: Named<&Node> = Named::Has { r: &n };
    let f: Option<i64> = Option::Some(9);
    let g: Option<Box<dyn Shape>> = Option::Some(Box::<Sq>::new(Sq { s: 3 }));
    static_assert(sizeof(a) == sizeof(usize), "Option<&T> is a pointer");
    static_assert(sizeof(b) == sizeof(usize), "Option<&mut T> is a pointer");
    static_assert(sizeof(c) == sizeof(usize), "Option<Box<T>> is a pointer");
    static_assert(sizeof(d) == sizeof(usize), "a user enum with the variant without payload first");
    static_assert(sizeof(e) == sizeof(usize), "a struct payload");
    static_assert(sizeof(f) == 16, "an integer payload keeps its tag");
    let mut s = 0;
    if let Some(p) = a { s += *p; }
    if let Some(r) = b { r.v += 10; }
    s += m.v;
    b = Option::None;
    if b.is_none() { s += 100; }
    if let Some(bx) = &c { s += bx.v; }
    if let Full(r) = d { s += r.v; }
    if let Has { r } = e { s += r.v * 10; }
    if let Some(v) = f { s += v as i32; }
    if let Some(sh) = &g { s += sh.area(); }
    let bd: Box<dyn Shape> = Box::<Sq>::new(Sq { s: 1 });
    if sizeof(g) > sizeof(bd) { s += 30000; } // a box of a dyn value keeps its tag
    let mut v = Vector::<Node>::new();
    if first(&v).is_none() { s += 1000; }
    v.push(Node { v: 2 });
    if let Some(r) = first(&v) { s += r.v; }
    let arr: [Option<&i32>; 3] = [Option::None, Option::Some(&x), Option::Some(&K)];
    s += count(&arr) * 10000;
    if NR.is_none() { s += 100000; }
    if let Some(k) = SR { s += *k; }
    let z = unsafe Reflect::zeroed::<Option<&Node>>();
    if z.is_none() { s += 1000000; }
    let pa = &a;
    if pa.is_some() { s += 2000000; }
    return s - (7 + 11 + 100 + 3 + 4 + 40 + 9 + 9 + 1000 + 2 + 20000 + 30000 + 100000 + 5 + 1000000 + 2000000);
}
)";
    let r = h::compile_and_run(SRC);
    assert(r.built && r.exit == 0, "niche enums through the native backend");
    if cli::has_cc() {
        let rc = h::compile_and_run_c(SRC);
        assert(rc.built && rc.exit == 0, "niche enums through C");
    }
    h::expect_c(
        "a niche enum has no tag",
        SRC,
        "struct Option__ptr_i32 {\n  union {\n    struct { const int32_t *_0; } Some;\n  } payload;\n};",
    );
    h::expect_c("a niche constant", SRC, "Option__ptr_i32 NR = {0};");
}

// A two-variant enum whose one payload is a `bool`, a payload-less enum of implicit discriminants or a
// view (`str`, `[]T`, `[]mut T`) keeps its discriminant in a value no payload holds: the `bool`'s byte 2,
// the enum's count of values, a length of `usize::MAX`. It has no tag and the size of the payload. Every
// read and write agrees on it in the native backend and in C: construction, matching, a write through
// the payload, generic code, vectors of them, constants. An enum of explicit discriminants keeps its tag.
@test
fn invalid_value_niches() {
    const SRC: str = M"(enum Color { R, G, B }
enum Code { A = 1, B = 2 }
const NB: Option<bool> = Option::None;
const SB: Option<bool> = Option::Some(false);
const NC: Option<Color> = Option::None;
const SC: Option<Color> = Option::Some(Color::B);
const NS: Option<str> = Option::None;
const SS: Option<str> = Option::Some("abc");
fn pick(k: i32) Option<bool> {
    if k == 0 { return Option::None; }
    return Option::Some(k == 2);
}
fn view(s: str, k: usize) Option<str> {
    if k == 0 { return Option::None; }
    return Option::Some(s.slice(0, k));
}
fn bytes(v: []mut u8, k: i32) Option<[]mut u8> {
    if k == 0 { return Option::None; }
    return Option::Some(v);
}
fn some_count<T>(v: &Vector<Option<T>>) i32 {
    let mut n = 0;
    for i in 0..v.len() { n += v[i].is_some() as i32; }
    return n;
}
fn main() i32 {
    static_assert(sizeof(Option<bool>) == 1, "Option<bool> is a byte");
    static_assert(sizeof(Option<Color>) == sizeof(Color), "Option<Color> is a Color");
    static_assert(sizeof(Option<str>) == sizeof(str), "Option<str> is a str");
    static_assert(sizeof(Option<[]u8>) == sizeof([]u8), "Option<[]u8> is a view");
    static_assert(sizeof(Option<Code>) > sizeof(Code), "explicit discriminants keep the tag");
    let mut s = 0;
    for k in 0..3 {
        if let Some(b) = pick(k) { s += 1 + b as i32; } else { s += 10; }
    }
    let mut o = pick(2);
    if let Some(r) = &mut o { *r = false; }
    if let Some(b) = o { s += 100 * (!b) as i32; }
    if NB.is_none() { s += 1000; }
    if let Some(b) = SB { s += 2000 * (!b) as i32; }
    if NC.is_none() { s += 10000; }
    if let Some(c) = SC { s += 20000 * c as i32; }
    if let Some(t) = view("hello", 3) { s += 100000 * t.len() as i32; }
    if view("hello", 0).is_none() { s += 1000000; }
    if NS.is_none() { s += 2000000; }
    if let Some(t) = SS { s += 4000000 * t.len() as i32; }
    let mut buf = Vector::<u8>::new();
    buf.push(5);
    if let Some(w) = bytes(buf.index_range_mut(0..1), 1) { w[0] = 9; }
    if bytes(buf.index_range_mut(0..0), 1).is_some() && bytes(buf.index_range_mut(0..1), 0).is_none() { s += buf[0] as i32 * 100000000; }
    let mut v = Vector::<Option<bool>>::new();
    for k in 0..7 { v.push(pick(k % 3)); }
    let mut w = Vector::<Option<Color>>::new();
    w.push(Option::Some(Color::R));
    w.push(Option::None);
    if some_count(&v) != 4 || some_count(&w) != 1 { return 1; }
    return s - (10 + 1 + 2 + 100 + 1000 + 2000 + 10000 + 40000 + 300000 + 1000000 + 2000000 + 12000000 + 900000000);
}
)";
    let r = h::compile_and_run(SRC);
    assert(r.built && r.exit == 0, "invalid-value niches through the native backend");
    if cli::has_cc() {
        let rc = h::compile_and_run_c(SRC);
        assert(rc.built && rc.exit == 0, "invalid-value niches through C");
    }
    h::expect_c("a bool niche's byte", SRC, "    uint8_t __sc_niche;\n  } payload;");
    h::expect_c("a bool niche constant", SRC, "Option__bool NB = { .payload.__sc_niche = 2 };");
    h::expect_c("a view niche constant", SRC, ".len = (size_t)-1 };");
}

// Constants local to different bodies may share a name: each has its own C symbol.
fn local_constants_of_one_name(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "local constants of one name",
        "fn a() str<'static> { const S: str = \"first\"; return S; }\nfn b() str<'static> { const S: str = \"second!\"; return S; }\nfn c() i32 { const N: i32 = 1; return N; }\nfn d() i32 { const N: i32 = 2; return N; }\nfn main() i32 { unsafe exit((a().len() as i32) * 10 + (b().len() as i32) + c() * 20 + d() * 40 - 157); }\n",
        0,
    );
}

const RESULTS_SPELLED_AROUND_THE_DECLARATOR_SRC: str = M"(const A: [i32; 2] = [1, 2];
const M: [[i32; 2]; 2] = [[3, 4], [5, 6]];
struct S { pub a: [i32; 2] }
interface Get { fn get(self: &Self) &[i32; 2]; }
extend S as Get {
    pub fn get(self: &S) &[i32; 2] { return &self.a; }
}
fn dbl(x: i32) i32 { return x * 2; }
fn pick() fn(i32) i32 { return dbl; }
fn first<'a, T>(x: &'a [T; 2]) &'a [T; 2] { return x; }
fn mat() &'static [[i32; 2]; 2] { return &M; }
fn raw() *const [i32; 2] { return &A; }
fn mk() fn() &'static [i32; 2] { return || &A; }
fn main() i32 {
    let s = S { a: [7, 8] };
    let d: &dyn Get = &s;
    let g = || dbl;
    let c = || &A;
    let h: &dyn fn() &'static [i32; 2] = &|| &A;
    let r = raw();
    let mut sum = d.get()[1] + pick()(3) + g()(4) + c()[1] + h()[0] + first(&A)[1] + mat()[1][0] + mk()()[0];
    sum += unsafe (*r)[1];
    return sum - (8 + 6 + 8 + 2 + 1 + 2 + 5 + 1 + 2);
}
)";

// C spells a result that is a pointer to an array or to a function around the declarator
// (`T (*f(void))[N]`): function and closure definitions and prototypes, dyn vtable slots and their
// thunks. A dyn call whose result is a reference has no symbol to reserve.
@test
fn results_spelled_around_the_declarator() {
    // A pointer to an array spells its element with no qualifier: C11 converts no `int32_t (*)[2]`
    // into a `const int32_t (*)[2]`.
    h::expect_c(
        "a function returning a pointer to an array",
        RESULTS_SPELLED_AROUND_THE_DECLARATOR_SRC,
        "int32_t (*mat(void))[2][2] {",
    );
    h::expect_c_absent(
        "the element takes no qualifier",
        RESULTS_SPELLED_AROUND_THE_DECLARATOR_SRC,
        "const int32_t (*mat(void))",
    );
    h::expect_c(
        "a function returning a function pointer",
        RESULTS_SPELLED_AROUND_THE_DECLARATOR_SRC,
        "int32_t (*pick(void))(int32_t) {",
    );
    h::expect_c(
        "a dyn slot returning a pointer to an array",
        RESULTS_SPELLED_AROUND_THE_DECLARATOR_SRC,
        "int32_t (*(*get)(void *self))[2];",
    );
}

fn results_spelled_around_the_declarator_cases(b: &mut h::ExitBatch) {
    b.add("results spelled around the declarator", RESULTS_SPELLED_AROUND_THE_DECLARATOR_SRC, 0);
}

// A payload enum honors explicit discriminants: the stored tag, every match, `if let`, the derived
// Eq/Hash/Format/Ord (Ord compares discriminants first), constant evaluation, statics and
// reflection all take the discriminant, negative ones included. Owning payloads free on every path.
fn payload_enum_discriminants(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "payload enum with explicit discriminants",
        M"(const BASE: i32 = 40;
enum Other { X = 7, Y }
@derive(Eq, Hash, Format, Ord)
enum P { A(i32), B = 9, C, D(String), E = BASE + Other::Y as i32, F = -3, G, H { s: String, n: i32 } }
enum Q { A(i64), B = 5, C(i32), D = -7 }
const QS: [Q; 4] = [Q::C(7), Q::B, Q::A(1), Q::D];
static_assert(Reflect::type_info::<P>().variant("A").unwrap().tag == 0);
static_assert(Reflect::type_info::<P>().variant("C").unwrap().tag == 10);
static_assert(Reflect::type_info::<P>().variant("D").unwrap().tag == 11);
static_assert(Reflect::type_info::<P>().variant("E").unwrap().tag == 48);
static_assert(Reflect::type_info::<P>().variant("G").unwrap().tag == -2);
static_assert(Reflect::type_info::<P>().variant("H").unwrap().tag == -1);
const fn code(p: &P) i32 {
    return switch p { A(x) => *x, B => 1, C => 2, D(_) => 3, E => 4, F => 5, G => 6, H { s: _, n } => *n };
}
const fn code_v(p: P) i32 { return code(&p); }
static_assert(code_v(P::A(70)) == 70 && code_v(P::G) == 6 && code_v(P::F) == 5 && code_v(P::E) == 4);
fn tag_of(p: &P) i32 {
    let mut t = 0;
    inline for v in Reflect::variants(p) {
        if v.is_active {
            t = v.tag;
        }
    }
    return t;
}
fn q_val(q: &Q) i64 { return switch q { A(x) => *x, B => 50, C(y) => *y, D => 70 }; }
fn check(n: usize) i32 {
    let all = [P::A(5), P::B, P::C, P::D(String::from_str("hi")), P::E, P::F, P::G, P::H { s: String::from_str("x"), n: 8 }];
    let want = [5, 1, 2, 3, 4, 5, 6, 8];
    let tags = [0, 9, 10, 11, 48, -3, -2, -1];
    for i in 0..8 {
        if code(unsafe &all[i]) != unsafe want[i] { return 10 + i; }
        if tag_of(unsafe &all[i]) != unsafe tags[i] { return 20 + i; }
        if unsafe all[i] != unsafe all[i] { return 30 + i; }
    }
    let c = P::C;
    if let C = &c {} else { return 40; }
    if let F = &c { return 41; }
    if let D(s) = P::D(String::from_str("abc")) { if s.len() != 3 { return 42; } } else { return 43; }
    if P::B == P::C || P::G != P::G || P::A(1) == P::A(2) || P::A(1) != P::A(1) { return 44; }
    if hash(&P::G) != hash(&P::G) || hash(&P::G) == hash(&P::F) { return 45; }
    if format("{} {} {}", P::G, P::A(3), P::D(String::from_str("q"))).as_str() != "G A(3) D(q)" { return 46; }
    if !(P::F < P::G && P::G < P::A(0) && P::A(9) < P::B && P::B < P::E && P::A(1) < P::A(2)) { return 47; }
    if unsafe *(&c as *const P as *const i32) != 10 { return 48; }
    if q_val(unsafe &QS[n]) != 7 || q_val(unsafe &QS[n + 1]) != 50 || q_val(unsafe &QS[n + 2]) != 1 || q_val(unsafe &QS[n + 3]) != 70 { return 49; }
    return 0;
}
fn main(argv: Vector<str>) i32 { return check(argv.len() - 1); }
)",
        0,
    );
    // a negative discriminant of a bare enum is a signed switch case
    exit_case(
        b,
        "negative bare enum discriminants in a switch",
        M"(enum N { A = -3, B, C = 7 }
fn f(n: N) i32 { return switch n { A => 1, B => 2, C => 3 }; }
fn main() i32 { return f(N::A) + f(N::B) * 4 + f(N::C) * 16 + N::B as i32 + 2; }
)",
        57,
    );
}

// A char literal has one value in every pass: the UTF-8 spelling, the `\u{..}` escape and the `\x..`
// escape of U+00E9 are all the byte 233, at run time and in constant evaluation.
fn non_ascii_char_literals(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "non-ASCII char literals",
        "const K: u8 = '\\u{e9}' as u8;\nfn main() i32 { let c: char = 'é'; let d: char = '\\u{e9}'; let e: char = '\\xe9'; unsafe exit(if c as u8 == K && d as u8 == K && e as u8 == K { K as i32 - 200 } else { 1 }); }\n",
        33,
    );
}

fn structs_and_methods(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "method dispatch (&self / &mut self)",
        "struct Point { pub x: i32, pub y: i32, }\nextend Point {\n  fn sum(self: &Point) i32 { return unsafe self.x + self.y; }\n  fn shift(self: &mut Point, d: i32) { unsafe self.x = unsafe self.x + d; self.y = self.y + d; }\n}\nfn main() i32 { let mut p: Point = Point { x: 3, y: 4, }; p.shift(10); unsafe exit(p.sum()); }\n",
        27,
    );
    exit_case(
        b,
        "nested struct field access",
        "struct Inner { pub v: i32, }\nstruct Outer { pub inner: Inner, }\nfn main() i32 { let o: Outer = Outer { inner: Inner { v: 7, }, }; unsafe exit(o.inner.v); }\n",
        7,
    );
}

fn const_generics(b: &mut h::ExitBatch) {
    // 1 + 4 + 9 + a.cap()=4 + c.cap()=8.
    exit_case(
        b,
        "distinct const-generic instances + value use",
        "struct Buff<T, const N: usize> { pub b: [T; N] }\nextend<T, const N: usize> Buff<T, N> { fn cap(self: &Self) usize { return N; } }\nfn main() i32 {\n  let a = Buff::<i32, 4> { b: [1, 2, 3, 4] };\n  let c = Buff::<i32, 8> { b: [0, 0, 0, 0, 0, 0, 0, 9] };\n  unsafe exit(a.b[0] + a.b[3] + c.b[7] + a.cap() as i32 + c.cap() as i32);\n}\n",
        26,
    );
    // A NAMED const as the argument, not only a literal. The grammar parses every non-literal argument as a
    // type, so this only works if the resolver notices the name is a value and the typechecker then folds
    // it: in a field type and in a turbofish alike, which are separate paths. The `[i64]` elements also
    // pin the contextual typing of an array literal: written as bare integers, they are i32 on their own.
    // 3 + 7 + cap()=4.
    exit_case(
        b,
        "a named const as a const-generic argument",
        "const N: usize = 4;\nstruct Holder { pub cells: Buff<i64, N> }\nstruct Buff<T, const M: usize> { pub b: [T; M] }\nextend<T, const M: usize> Buff<T, M> { fn cap(self: &Self) usize { return M; } }\nfn main() i32 {\n  let h = Holder { cells: Buff::<i64, N> { b: [3, 0, 0, 7] } };\n  unsafe exit(h.cells.b[0] as i32 + h.cells.b[3] as i32 + h.cells.cap() as i32);\n}\n",
        14,
    );
    // Radix-prefixed literals in a symbolic field length fold at their own base: 5 + 2 elements.
    // b[4]=5 + c[1]=7 + sizeof=7.
    exit_case(
        b,
        "binary and octal literals in a const-generic array length",
        "struct R<const N: usize> { pub b: [u8; N + 0b100], pub c: [u8; N * 0o2] }\nfn main() i32 {\n  let r = R::<1> { b: [1, 2, 3, 4, 5], c: [6, 7] };\n  return unsafe (r.b[4] + r.c[1]) as i32 + sizeof(R<1>) as i32;\n}\n",
        19,
    );
}

// A generic alias expands with its parameters bound to the arguments, and an alias named in its
// body expands first, at any depth: `Q2<i32>` is `Pair<Pair<i32, i32>, Pair<i32, i32>>`.
fn generic_type_aliases(b: &mut h::ExitBatch) {
    // q.a.a=1 + q.b.b=4 + 3*3 + 7 + 6 + 8 + 11 + 2 + 3.
    exit_case(
        b,
        "nested generic aliases substitute at every depth",
        M"(struct Pair<A, B> { pub a: A, pub b: B }
extend<A, B> Pair<A, B> { pub fn mk(a: A, b: B) Pair<A, B> { return Pair::<A, B> { a: a, b: b }; } }
struct Buf<T, const N: usize> { pub d: [T; N] }
type Q1<T> = Pair<T, T>;
type Q2<T> = Q1<Q1<T>>;
type Q3<T> = Q2<Q1<T>>;
type P2<T> = Pair<Q1<T>, Q1<T>>;
type R<T> = Pair<T, i64>;
type RR<T> = R<R<T>>;
type S<A, B> = Q1<Pair<B, A>>;
type D<T = u8> = Q1<T>;
type Arr<T, const N: usize> = Buf<T, N>;
type Arr3<T> = Arr<T, 3>;
struct Holder { pub f: Q2<i32> }
fn first(q: Q2<i32>) i32 { return q.a.a; }
fn mk(x: i32) Q1<i32> { return Q1::<i32> { a: x, b: x + 1 }; }
fn get<U: Copy>(q: Q2<U>) U { return q.b.a; }
static_assert(sizeof(Arr<u8, 5>) == 5, "a const parameter substitutes");
fn main() i32 {
    let q: Q2<i32> = Pair::<Pair<i32, i32>, Pair<i32, i32>> { a: mk(1), b: Pair::<i32, i32> { a: 3, b: 4 } };
    let q2: P2<i32> = q;
    let h = Holder { f: q2 };
    let q3: Q3<i32> = Pair::<Q2<i32>, Q2<i32>> { a: h.f, b: q };
    let r: RR<i32> = Pair::<Pair<i32, i64>, i64> { a: Pair::<i32, i64> { a: 5, b: 6 }, b: 7 };
    let s: S<i32, u8> = Pair::<Pair<u8, i32>, Pair<u8, i32>> { a: Pair::<u8, i32> { a: 8u8, b: 9 }, b: Pair::<u8, i32> { a: 10u8, b: 11 } };
    let d: D = Q1::<u8>::mk(2u8, 2u8);
    let ar: Arr3<i32> = Buf::<i32, 3> { d: [1, 2, 3] };
    let ar2: Arr<i32, 3> = ar;
    return first(h.f) + h.f.b.b + get(q) + q3.b.b.a + q3.a.b.a + r.b as i32 + r.a.b as i32 + s.a.a as i32 + s.b.b + d.a as i32 + (unsafe ar2.d[2]);
}
)",
        1 + 4 + 3 + 3 + 3 + 7 + 6 + 8 + 11 + 2 + 3,
    );
}

fn mut_match_binding(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "mut binding: &mut self method + reassign",
        "struct C { pub n: i32 }\nextend C { fn bump(self: &mut C) { self.n = self.n + 1; } fn get(self: &C) i32 { return self.n; } }\nenum Opt { None, Some(C), }\nfn main() i32 {\n  let o = Opt::Some(C { n: 5 });\n  unsafe exit(switch o { Some(mut c) => { c.bump(); c.bump(); c = C { n: c.get() + 1 }; c.get() }, None => { 0 }, });\n}\n",
        8,
    );
}

// `[v; N]`: N copies of one value. The count is part of the type, so it must be constant, and a value
// that owns resources cannot be copied into more than one slot; both are rejected rather than emitted. A
// zero fill emits `{0}` so the C does not grow with N.
fn array_repeat_literal(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "repeat literal as a binding, a field and a slice argument",
        "struct Buf { pub b: [u8; 8] }\nfn sum(s: []u8) i32 { let mut t = 0; for i in 0..s.len() { t = t + *s.get(i) as i32; } return t; }\nconst N: usize = 4;\nfn main() i32 {\n  let zeros: [u8; 8] = [0u8; 8];\n  let ones: [i32; 3] = [1; 3];\n  let sized: [u8; 4] = [2u8; N];\n  let b = Buf { b: [9u8; 8] };\n  unsafe exit(sum(zeros) + ones[0] + ones[2] + sum(sized) + sum(b.b) - 40);\n}\n",
        42,
    );
}

// `[v; N]` with a const-generic count is the symbolic array `[T; N]`: each instance folds the count and
// fills its own length. A repeat of an array copies the element array into every slot (C cannot assign
// arrays), at every nesting and past the unrolled small counts.
fn array_repeat_symbolic_count(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "generic fn, generic struct method, Copy value and nested repeats at several counts",
        "struct B<const N: usize> { pub d: [u8; N] }\nextend<const N: usize> B<N> { fn fill(v: u8) B<N> { return B::<N> { d: [v; N] }; } }\nstruct P { pub a: i32, pub b: i32 }\nfn zeros<const N: usize>() [u8; N] { return [0u8; N]; }\nfn rep<T: Copy, const N: usize>(v: T) [T; N] { return [v; N]; }\nfn grid<const N: usize>() [[i32; N]; 2] { return [[1; N]; 2]; }\nfn big<const N: usize>() [[u8; N]; 20] { return [[3u8; N]; 20]; }\nfn main() i32 {\n  let z = zeros::<4>();\n  let r3 = rep::<i32, 3>(7);\n  let r5 = rep::<i32, 5>(2);\n  let p = rep::<P, 2>(P { a: 4, b: 5 });\n  let g = grid::<3>();\n  let w = big::<17>();\n  let x = B::<6>::fill(9);\n  let y = B::<2>::fill(1);\n  let mut s: i32 = 0;\n  for i in 0..4 { s = s + unsafe z[i] as i32; }\n  for i in 0..3 { s = s + unsafe r3[i]; }\n  for i in 0..5 { s = s + unsafe r5[i]; }\n  for i in 0..2 { s = s + unsafe p[i].a + unsafe p[i].b; }\n  for i in 0..2 { for j in 0..3 { s = s + unsafe g[i][j]; } }\n  for i in 0..20 { for j in 0..17 { s = s + unsafe w[i][j] as i32; } }\n  for i in 0..6 { s = s + unsafe x.d[i] as i32; }\n  for i in 0..2 { s = s + unsafe y.d[i] as i32; }\n  unsafe exit(s - 21 - 10 - 18 - 6 - 1020 - 54 - 2 + 42);\n}\n",
        42,
    );
}

// An unsigned literal has its type's width, which decides the width C computes at: a `u32` constant is
// `unsigned`, so `x - 1` wraps at 32 bits (a `long long` spelling lifted it to 64). A float literal next
// to an `f32` operand is a `float`, so `x * 0.1` rounds like `x * 0.1f32` (a `double` spelling computed
// it at double precision).
fn literals_compute_at_their_declared_width(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "u32 wrap and f32 product",
        "static mut X: f32 = 2.433180571;\nfn id32(x: u32) u32 { return x; }\nfn main() i32 {\n  let q = id32(0).wrapping_sub(1) / 2;\n  let a = unsafe X * 0.1;\n  let b = unsafe X * 0.1f32;\n  let mut r = 2;\n  if q == 2147483647 { r += 20; }\n  if a == b { r += 20; }\n  unsafe exit(r);\n}\n",
        42,
    );
}

// An unsuffixed integer literal past i32 takes the first type that holds it (i64, then u64), and of two
// literal operands the narrower takes the wider's type: typed i32, `3000000000` truncated at run time and
// `4000000000 * 2` overflowed. A negated negative constant spells `-(-5.0)`, not the decrement `--5.0`.
fn wide_literals_and_negated_constants(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "literal defaults past i32 and double negation",
        "fn m() i64 { return 4000000000 * 2; }\nfn main() i32 {\n  let x = 3000000000;\n  let y = 1 + 3000000000;\n  let z = 18446744073709551615;\n  let f: f64 = -5.0;\n  let g = -f;\n  let i: i64 = -5;\n  let j = -i;\n  let mut r = 0;\n  if x == 3000000000 && y - x == 1 { r += 10; }\n  if m() == 8000000000 && z == 18446744073709551615 { r += 12; }\n  if g == 5.0 && j == 5 { r += 20; }\n  unsafe exit(r);\n}\n",
        42,
    );
}

// A designated array literal carries only its SPELLED elements; the destination's tail is zero. In a
// struct-literal field the emitted temp is that short array, so the copy into the field must be sized
// by the source: sized by the field, it read past the temp. And the constant evaluator's value for
// the literal kept the short length through field-init and return positions, so a constant index into
// the zero tail was reported as out of bounds.
fn designated_array_literal_short_tail(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "short designated literals in field, binding and return positions; constant reads of the zero tail",
        "struct Env { pub args: [u32; 8], pub n: u8 }\nfn mk() [u32; 8] { return [[0] = 7]; }\nfn main() i32 {\n  let e = Env { args: [[1] = 5], n: 1 };\n  let local: [u32; 8] = [[2] = 3];\n  let r = mk();\n  unsafe exit((e.args[1] + e.args[7] + local[2] + local[7] + r[0] + r[7]) as i32 + 27);\n}\n",
        42,
    );
}

// An array whose element is a POINTER or a FUNCTION POINTER, and an array binding whose type is inferred.
// Three separate defects met here. C cannot initialize an array from an array value, so the compound
// literal every inferred array binding was emitted with (`const T x[N] = (T[N]){..}`) was rejected outright
// `let v = [1, 2];` did not compile at all. The cast for an array of function pointers was built by
// appending `[N]` to the element's spelling, producing `T (*)(..)[N]`: a function returning an array,
// which is not a type. And an immutable binding took its `const` as a prefix, which for these element types
// binds to the POINTEE (or the return type), not to the binding: writing through such a pointer then fails.
fn array_of_pointers_and_functions(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "inferred array bindings, an array of fn pointers, and writing through an array of pointers",
        "fn one() i32 { return 1; }\nfn two() i32 { return 2; }\nfn main() i32 {\n  let inferred = [10, 20];\n  let fs = [one, two];\n  let mut a = 3;\n  let mut b = 4;\n  let ps = [&mut a, &mut b];\n  unsafe { *ps[0] = 5; }\n  unsafe { *ps[1] = 6; }\n  let mut t = 0;\n  for i in 0..2 { let f = unsafe fs[i]; t = t + f(); }\n  unsafe exit(unsafe inferred[0] + unsafe inferred[1] + t + a + b);\n}\n",
        44,
    );
}

// `Reflect::type_info::<T>().qualified_name` spells an instance's type with the trailing arguments that equal their parameter's
// default dropped, at run time per instance and folded in a constant.
fn qualified_name_spells_each_instance(b: &mut h::ExitBatch) {
    b.add(
        "qualified_name spells each instance",
        "struct P {\n    pub x: i32,\n}\n@derive(Copy)\nstruct Arena {}\nextend Arena as Allocator {\n    spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }\n    pub unsafe fn alloc(self: &mut Self, size: usize, align: usize) *mut void {\n        return unsafe Global {}.alloc(size, align);\n    }\n    pub unsafe fn realloc(self: &mut Self, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void {\n        return unsafe Global {}.realloc(ptr, old_size, new_size, align);\n    }\n    pub unsafe fn dealloc(self: &mut Self, ptr: *mut void, size: usize, align: usize) {\n        unsafe Global {}.dealloc(ptr, size, align);\n    }\n}\nfn qn<T>() str<'static> {\n    return Reflect::type_info::<T>().qualified_name;\n}\nconst K: str = Reflect::type_info::<Vector<P>>().qualified_name;\nfn main() i32 {\n    let t = Reflect::type_info::<Vector<P>>();\n    let ok = qn::<Vector<i32>>() == \"Vector<i32>\" && qn::<Vector<Vector<str>>>() == \"Vector<Vector<str>>\" && qn::<Vector<i32, Arena>>() == \"Vector<i32, Arena>\" && qn::<Array<P, 4>>() == \"Array<P, 4>\" && qn::<String>() == \"String\" && qn::<[i64; 3]>() == \"[i64; 3]\" && qn::<&mut Vector<u8>>() == \"&mut Vector<u8>\" && t.name == \"Vector\" && t.qualified_name == \"Vector<P>\" && K == \"Vector<P>\";\n    return if ok { 0 } else { 1 };\n}\n",
        0,
    );
}

// A method of an instance that is called, not inlined, spells `Self` through the instance's bindings: the
// shared lowering names `W<T>`, the instance `W<u32>`.
fn qualified_name_of_self_in_a_called_method(b: &mut h::ExitBatch) {
    b.add(
        "qualified_name of Self in a called method",
        "struct W<T> {\n    pub x: T,\n}\nextend<T> W<T> {\n    @noinline\n    pub fn name(self: &W<T>) str {\n        return Reflect::type_info::<Self>().qualified_name;\n    }\n}\nfn main() i32 {\n    let w = W::<u32> { x: 1 };\n    return if w.name() == \"W<u32>\" { 0 } else { 1 };\n}\n",
        0,
    );
}

// An omitted field is zero-filled where its type is valid as zero: std's containers assert `Zeroable`
// for their private fields, a program's type does the same with `unsafe extend`, and nothing else does.
fn zeroable_std_containers(b: &mut h::ExitBatch) {
    b.add(
        "std's containers zero-fill",
        "struct W {\n    pub v: Vector<i32>,\n    pub s: String,\n    pub m: Map<i32, i32>,\n    pub t: Set<i32>,\n    pub a: Array<i32, 3>,\n    pub r: str<'static>,\n}\nfn main() i32 {\n    let w = W {};\n    return (w.v.len() + w.s.len() + w.m.len() + w.t.len() + w.r.len()) as i32 + w.a[0];\n}\n",
        0,
    );
}

@test
fn zeroable_asserts_private_fields() {
    h::expect_err_msg(
        "the assertion without unsafe",
        "struct Z {\n    n: usize,\n}\nextend Z as Zeroable {}\nfn main() i32 {\n    return 0;\n}\n",
        "asserting 'Zeroable' requires 'unsafe extend'",
    );
    // A private field another file declares: zero-filled only under the assertion.
    let main = "import z;\nstruct W {\n    pub z: z::Z,\n}\nfn main() i32 {\n    let w = W {};\n    return 0;\n}\n";
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", main);
    p.mkfile("src/z.spc", "pub struct Z {\n    n: usize,\n}\nunsafe extend Z as Zeroable {}\n");
    let ok = cli::superc_in(p.dir(), "run");
    assert_eq(ok.exit, 0);
    p.mkfile("src/z.spc", "pub struct Z {\n    n: usize,\n}\n");
    let bad = cli::superc_in(p.dir(), "build");
    assert(bad.exit != 0 && bad.out_has("missing field 'z'"), "a private field without the assertion");
}

fn compile_time_layout_and_zero_sized_maps(b: &mut h::ExitBatch) {
    // Nested instances of one generic lay out at compile time (they are no by-value cycle), and a
    // map or box of zero-sized values folds: its storage is the dangling sentinel.
    b.add(
        "nested instances and zero-sized values at compile time",
        "struct W<T> { pub v: T }\nstruct Z {}\nstatic_assert(sizeof(W<W<W<i32>>>) == 4, \"nested instances lay out\");\nconst fn count() usize {\n    let mut m = Map::<u32, Z>::new();\n    for i in 0..40u32 {\n        m.insert(i % 20, Z {});\n    }\n    let mut b = Box::<Z>::new(Z {});\n    b.set(Z {});\n    return m.len();\n}\nstatic_assert(count() == 20, \"a map of zero-sized values folds\");\nfn main() i32 { let w = W::<W<i32>> { v: W::<i32> { v: 5 } }; return w.v.v - 5; }\n",
        0,
    );
}

// A closure inside a generic function carries its enclosing generic arguments in its type
// (`FN_INST`), so it monomorphizes per instantiation and passes cleanly to other generic functions,
// generic structs, trait objects, interface defaults, and CTFE.
fn closures_in_generic_fns_cases(b: &mut h::ExitBatch) {
    b.add(
        "a closure over the type parameter, at two instantiations",
        "fn twice<T>(v: T) T {\n    let f = fn(x: T) T { return x; };\n    return f(v);\n}\nfn main() i32 { return twice(3) - 3 + (twice(4i64) as i32) - 4; }\n",
        0,
    );
    b.add(
        "a closure capturing a generic value",
        "fn hold<T: Copy>(v: T) T {\n    let f = fn() T { return v; };\n    return f();\n}\nfn main() i32 { return hold(7) - 7; }\n",
        0,
    );
    b.add(
        "a closure that ignores the type parameter",
        "fn gen<T>(v: T) i32 {\n    let f = fn() i32 { return 1; };\n    return f();\n}\nfn main() i32 { return gen(9) - 1 + gen(true) - 1; }\n",
        0,
    );
    b.add(
        "passing a non-capturing generic closure to another generic function at two instantiations",
        M"(fn apply<T, F: fn(T) T>(f: F, v: T) T { return f(v); }
fn twice<T>(v: T) T { return apply(fn(x: T) T { return x; }, v); }
fn main() i32 { return twice(3i32) - 3 + (twice(4i64) as i32) - 4; }
)",
        0,
    );
    b.add(
        "passing a capturing generic closure (value and mut) to another generic function at two sizes",
        M"(fn run_twice<F: fn() i32>(f: F) i32 { return f() + f(); }
fn make<const N: usize>(seed: u8) i32 {
    let arr: [u8; N] = [seed; N];
    let mut acc: i32 = 0;
    let c = fn() i32 {
        acc = acc + arr[0] as i32 + arr[N - 1] as i32;
        return acc;
    };
    return run_twice(c);
}
fn main() i32 {
    let a = make::<4>(2);
    let b = make::<64>(3);
    return a + b;
}
)",
        30,
    );
    b.add(
        "forwarding a generic closure through two nested generic callees",
        M"(fn leaf<T, G: fn(T) T>(g: G, v: T) T { return g(v); }
fn mid<T, F: fn(T) T>(f: F, v: T) T { return leaf(f, v); }
fn outer<T: Copy>(base: T, v: T) T {
    let c = fn(x: T) T { let _ = x; return base; };
    return mid(c, v);
}
fn main() i32 { return outer(11i32, 1i32) + (outer(22i64, 2i64) as i32); }
)",
        33,
    );
    b.add(
        "storing a generic closure in a generic struct at two instantiations",
        M"(struct Wrap<F> { f: F }
fn run_wrap<T, F: fn(T) i32>(w: Wrap<F>, v: T) i32 { return (w.f)(v); }
fn make<T: Copy>(k: T, v: T) i32 {
    let w = Wrap { f: fn(x: T) i32 { let _ = x; let _ = k; return sizeof(T) as i32; } };
    return run_wrap(w, v);
}
fn main() i32 { return make(1u8, 2u8) + make(1u64, 2u64); }
)",
        9,
    );
    b.add(
        "generic method on generic extend passes closure using both extend and method params",
        M"(fn run0<F: fn() i32>(f: F) i32 { return f(); }
struct Box2<T> { x: T }
extend<T> Box2<T> {
    fn mix<U>(self: &Self, u: U) i32 {
        let _ = u;
        let c = fn() i32 { return (sizeof(T) + sizeof(U)) as i32; };
        return run0(c);
    }
}
fn main() i32 {
    let a = Box2::<u8> { x: 1 };
    let b = Box2::<u64> { x: 2 };
    return a.mix(1u16) + a.mix(1u64) + b.mix(1u8);
}
)",
        21,
    );
    b.add(
        "owning move closure from generic fn dropped uncalled inside generic callee",
        M"(fn maybe_call<F: fn move() i32>(f: F, run: bool) i32 {
    if run { return f(); }
    return 0;
}
fn make<T: Copy>(v: T, run: bool) i32 {
    let b = Box::new(v);
    let c = fn() i32 {
        let _x = *b;
        return sizeof(T) as i32;
    };
    return maybe_call(c, run);
}
fn main() i32 {
    return make(1i32, true) + make(2i32, false) + make(3i64, true) + make(4i64, false);
}
)",
        12,
    );
    b.add(
        "erasing a generic closure to Box<dyn fn> at two instantiations",
        M"(fn make<T: Copy>(v: T) Box<dyn fn(i32) i32> {
    let b: Box<dyn fn(i32) i32> = move |x: i32| { let _ = v; return x + sizeof(T) as i32; };
    return b;
}
fn main() i32 {
    let f1 = make(1u8);
    let f2 = make(1u64);
    return f1(10) + f2(20);
}
)",
        39,
    );
    b.add(
        "closure in interface default method passed to generic helper for two implementors",
        M"(fn call0<F: fn() i32>(f: F) i32 { return f(); }
interface SizedTag {
    fn tag(self: &Self) i32 {
        let c = fn() i32 { return sizeof(Self) as i32; };
        return call0(c);
    }
}
struct S1 { a: u8 }
struct S8 { a: u64 }
extend S1 as SizedTag {}
extend S8 as SizedTag {}
fn main() i32 {
    let s1 = S1 { a: 1 };
    let s8 = S8 { a: 2 };
    return s1.tag() + s8.tag();
}
)",
        9,
    );
    b.add(
        "generic closure returning a tuple passed to another generic function",
        M"(fn apply_pair<T, F: fn(T) (T, i32)>(f: F, v: T) (T, i32) { return f(v); }
fn make<T: Copy>(v: T) (T, i32) {
    let tag = sizeof(T) as i32;
    return apply_pair(fn(x: T) (T, i32) { return (x, tag); }, v);
}
fn main() i32 {
    let (a, sa) = make(5u16);
    let (b, sb) = make(7u64);
    return a as i32 + sa + b as i32 + sb;
}
)",
        22,
    );
    b.add(
        "const fn generic closure passed to another const fn generic in CTFE",
        M"(const fn apply_c<const N: usize, F: fn(usize) usize>(f: F, x: usize) usize { return f(x); }
const fn add_n<const N: usize>(x: usize) usize { return apply_c::<N>(|v: usize| v + N, x); }
const R: usize = add_n::<3>(10) + add_n::<7>(20);
fn main() i32 { return R as i32; }
)",
        40,
    );
}

@test
fn closures_in_generic_fns() {
    // More than 8 enclosing generic parameters cannot fit in one TyInstance record.
    h::expect_err_msg(
        "passing a closure from a generic with more than 8 enclosing parameters is rejected",
        M"(fn apply<F: fn() i32>(f: F) i32 { return f(); }
struct S<A, B, C, D, E> { a: A, b: B, c: C, d: D, e: E }
extend<A, B, C, D, E> S<A, B, C, D, E> {
    fn f<G, H, I, J>(self: &Self) i32 { return apply(|| 1); }
}
fn main() i32 { return 0; }
)",
        "cannot be passed to another generic function",
    );
}

// A temporary that OWNS memory is freed whichever way it is used. A method call on one already bound
// and freed it; a field read did not, so the owner was dropped on the floor and its allocation leaked.
fn free_temporary_field_read_cases(b: &mut h::ExitBatch) {
    b.add(
        "a field read from an owning temporary frees it",
        "struct R { pub v: i32, pub buf: Vector<i32> }\nextend R { pub fn get(self: &R) i32 { return self.v; } }\nfn mk() R {\n    let mut b = Vector::<i32>::new();\n    b.push(1);\n    return R { v: 7, buf: b };\n}\nfn main() i32 { return mk().v - 7; }\n",
        0,
    );
    b.add(
        "a method call on one still does",
        "struct R { pub v: i32, pub buf: Vector<i32> }\nextend R { pub fn get(self: &R) i32 { return self.v; } }\nfn mk() R {\n    let mut b = Vector::<i32>::new();\n    b.push(1);\n    return R { v: 7, buf: b };\n}\nfn main() i32 { return mk().get() - 7; }\n",
        0,
    );
}

@test
fn free_temporary_field_read() {
    h::expect_c(
        "the temporary is bound around the field read",
        "struct R { pub v: i32, pub buf: Vector<i32> }\nextend R { pub fn get(self: &R) i32 { return self.v; } }\nfn mk() R {\n    let mut b = Vector::<i32>::new();\n    b.push(1);\n    return R { v: 7, buf: b };\n}\nfn main() i32 { return mk().v - 7; }\n",
        "R__free__d(&",
    );
}

// Inline assembly is a pass-through to the C compiler's extended asm: the checker owns the SHAPE (string
// literals, assignable outputs, an `unsafe` context) and never reads the template. `@arch` picks the
// variant for the instruction set being built for.
fn inline_asm_cases(b: &mut h::ExitBatch) {
    b.add(
        "assembly runs, and @arch picks the variant",
        "@arch(aarch64)\nfn triple(x: i64) i64 {\n    let mut out: i64 = 0;\n    unsafe { asm(\"add %0, %1, %1, lsl #1\" : \"=r\"(out) : \"r\"(x)); }\n    return out;\n}\n@arch(x86_64)\nfn triple(x: i64) i64 {\n    let mut out: i64 = x;\n    unsafe {\n        asm(\"addq %1, %0\" : \"+r\"(out) : \"r\"(x));\n        asm(\"addq %1, %0\" : \"+r\"(out) : \"r\"(x));\n    }\n    return out;\n}\n@arch(wasm32)\nfn triple(x: i64) i64 { return x * 3; }\nfn main() i32 { unsafe { asm(\"\" : : : \"memory\"); } return (triple(7) - 21) as i32; }\n",
        0,
    );
}

@test
fn inline_asm() {
    h::expect_c(
        "it lowers to volatile extended asm",
        "fn main() i32 {\n    let mut o: i64 = 0;\n    unsafe { asm(\"mov %0, #7\" : \"=r\"(o) : : \"memory\"); }\n    return (o - 7) as i32;\n}\n",
        "__asm__ volatile (\"mov %0, #7\" : \"=r\"(",
    );
    h::expect_err_msg(
        "it needs an unsafe context",
        "fn main() i32 {\n    asm(\"nop\");\n    return 0;\n}\n",
        "inline assembly requires an 'unsafe' block",
    );
    h::expect_err_msg(
        "an output must be assignable",
        "fn main() i32 {\n    let x = 1;\n    unsafe { asm(\"nop\" : \"=r\"(x + 1)); }\n    return 0;\n}\n",
        "asm output must be an assignable place",
    );
    h::expect_err_msg(
        "a constraint must be a literal",
        "fn main() i32 {\n    let c = \"r\";\n    unsafe { asm(\"nop\" : : c(1)); }\n    return 0;\n}\n",
        "asm constraint must be a string literal",
    );
}

fn tuple_structs_byte_strings_and_slice_for(b: &mut h::ExitBatch) {
    // Tuple-struct construction lowers to positional aggregate init; reads spell `._N` in C.
    b.add(
        "tuple struct positional fields",
        "struct Wrap(i32, bool);\nfn main() i32 { let w = Wrap(30, true); let mut r = w.0; if w.1 { r += 5; } return r - 35; }\n",
        0,
    );
    // Generic tuple struct: element types bind under the instance's generic args.
    b.add(
        "generic tuple struct",
        "struct Pair<A, B>(A, B);\nfn main() i32 { let p = Pair::<i32, i32>(9, 4); return p.0 - p.1 - 5; }\n",
        0,
    );
    // `for value in slice` reads the length through the slice's runtime `.len`, not a static count.
    b.add(
        "for value in slice",
        "fn main() i32 {\n    let a: [i32; 4] = [1, 2, 3, 4];\n    let s: []i32 = a[0..4];\n    let mut t = 0;\n    for v in s { t += v; }\n    return t - 10;\n}\n",
        0,
    );
    // Byte-string literal: the `b` prefix is stripped and the bytes re-emit as a valid C string view.
    b.add("byte string literal", "fn main() i32 { let b = b\"AB\"; return (b[0] as i32) + (b[1] as i32) - 131; }\n", 0);
    // Tuple index then method: `0.len` must lex as an index access, not a malformed float.
    b.add(
        "tuple index chained method",
        "struct Words<'a>([]'a i32);\nfn main() i32 { let a: [i32; 3] = [4, 5, 6]; let w = Words(a[0..3]); return w.0.len() as i32 - 3; }\n",
        0,
    );
    // A tuple struct wrapping an owner gets an auto-derived destructor; the leak gate would fail if
    // the field were skipped. The string must be long enough to HEAP-allocate (past SSO), or a leak
    // of the field would be invisible.
    b.add(
        "tuple struct frees its owner",
        "struct Owned(String);\nfn main() i32 { let o = Owned(String::from_str(\"abcdefghijklmnopqrstuvwxyz0123456789\")); return o.0.len() as i32 - 36; }\n",
        0,
    );
    // escape decoding: `\\xNN` is exactly two hex digits (C would read `\\x41B` greedily); `\\u{..}`
    // becomes UTF-8 bytes (C rejects the syntax outright).
    b.add(
        "byte-string escapes decode to bytes",
        "fn main() i32 { let b = b\"\\x41B\"; let u = b\"\\u{41}\"; return (b[0] as i32) + (b[1] as i32) + (u[0] as i32) - 196; }\n",
        0,
    );
    // A tuple-struct constructor folds at compile time (a `const`/`static_assert` requires it).
    b.add(
        "tuple struct const-evaluates",
        "struct Pt(i32, i32);\nconst C: Pt = Pt(20, 22);\nstatic_assert(C.0 + C.1 == 42, \"tuple const eval\");\nfn main() i32 { return C.0 + C.1 - 42; }\n",
        0,
    );
    // Reflect::zeroed::<TupleStruct>() must allocate one slot per positional member (a field-count of 0 wrote
    // out of bounds and crashed the compiler).
    b.add(
        "zeroed tuple struct",
        "struct Zt(i32, i32);\nconst Z: Zt = unsafe Reflect::zeroed::<Zt>();\nstatic_assert(Z.0 == 0 && Z.1 == 0, \"zeroed tuple\");\nfn main() i32 { return Z.0 + Z.1; }\n",
        0,
    );
    // A fixed-array tuple member: constructing it needs the array-store path, and coercing `w.0` to a
    // slice needs the positional array-length recovery (both were struct-only).
    b.add(
        "tuple struct fixed-array member coerces to slice",
        "struct Wrap([i32; 3]);\nfn sum(s: []i32) i32 { return s[0] + s[1] + s[2]; }\nfn main() i32 { let w = Wrap([1, 2, 3]); return sum(w.0) - 6; }\n",
        0,
    );
}

@test
fn tuple_struct_reference_field_obeys_lifetimes() {
    // A reference stored in a tuple member is subject to the same stored-borrow rule as a named field.
    h::expect_err_msg(
        "reference tuple member needs a named lifetime",
        "struct RefT(&i32);\nfn main() i32 { return 0; }\n",
        "must name a lifetime",
    );
    // And a borrow of a local must not escape through a tuple constructor.
    h::expect_err_msg(
        "tuple constructor cannot leak a local borrow",
        "struct RefT<'a>(&'a i32);\nfn bad<'a>() RefT<'a> { let x = 5; return RefT::<'a>(&x); }\nfn main() i32 { return 0; }\n",
        "does not outlive",
    );
    // A tuple struct is recognized as Free when a member owns, so moving one member out is rejected
    // exactly as for a named struct (else the destructor double-frees at scope exit).
    h::expect_err_msg(
        "tuple partial move rejected like a named field",
        "struct Two(String, String);\nfn main() i32 { let t = Two(String::from_str(\"aaaaaaaaaaaaaaaaaaaaaaaaaa\"), String::from_str(\"bbbbbbbbbbbbbbbbbbbbbbbbbb\")); let a = t.0; return a.len() as i32; }\n",
        "cannot move a field out of a value implementing Free",
    );
}

// Every aggregate that stores a fixed-array value copies it: a variant payload (positional and
// named), a tuple element, a struct field, a closure capture, an array element and a return value,
// also when the source is a by-value array parameter (a pointer in C).
fn array_values_copy_into_aggregates(b: &mut h::ExitBatch) {
    b.add(
        "array payloads, elements, captures and parameters",
        M"(enum E { A([i32; 3]), B { tag: i32, v: [i32; 2] }, C }
struct W { pub a: [i32; 3], pub n: i32 }
@export("sc_arr_param")
fn from_param(a: [i32; 3]) i32 {
    let mut b: [i32; 3] = [0, 0, 0];
    b = a;
    let w = W { a: a, n: 1 };
    let e = E::A(a);
    let g = [a, a];
    let t = (a, 1);
    let c = || a[2] * 2;
    let x = switch e { A(v) => v[2], _ => 0 };
    return b[2] + w.a[2] + x + g[1][2] + t.0[2] + c();
}
fn ret(a: [i32; 2]) [i32; 2] {
    return a;
}
fn main() i32 {
    let mut arr: [i32; 3] = [1, 2, 3];
    arr[1] = 7;
    let mut two: [i32; 2] = [4, 5];
    two[0] = 8;
    let e = E::A(arr);
    let f = E::B { tag: 3, v: two };
    let o = Option::<[i32; 2]>::Some(two);
    let c = || two[1] + arr[2];
    let r = ret(two);
    two[1] = 100;
    let s1 = switch e { A(a) => a[1], _ => 0 };
    let s2 = switch f { B { tag, v } => tag + v[0], _ => 0 };
    let s3 = switch o { Some(v) => v[1], None => 0 };
    let names = [String::from_str("a heap string longer than twenty-three bytes"), String::from_str("y")];
    let n = || names[0].len();
    if s1 != 7 || s2 != 11 || s3 != 5 || c() != 8 || r[1] != 5 || n() != 44 {
        return 1;
    }
    return from_param(arr) - 21;
}
)",
        0,
    );
}

// An explicit conditional `Free` extend covers only the instances whose `Free`-bounded arguments
// own memory; any other instance still frees its owning members through the derived destructor:
// at scope exit, inside a container, through a generic `free` and through an explicit `.free()`.
// The user `free` counts its calls: only the two covered instances reach it.
fn uncovered_conditional_free_instances_derive(b: &mut h::ExitBatch) {
    b.add(
        "conditional Free extends and uncovered instances",
        M"(static mut CALLS: i32 = 0;
struct P<T> { pub a: T, pub s: String }
extend<T: Free> P<T> as Free {
    pub fn free(self: &mut P<T>) {
        unsafe CALLS += 1;
        self.a.free();
        self.s.free();
    }
}
enum X<T, E> { A(T), B(E), C }
extend<T: Free, E> X<T, E> as Free {
    pub fn free(self: &mut X<T, E>) {
        unsafe CALLS += 10;
        switch self {
            A(v) => v.free(),
            B(e) => e.free(),
            C => {},
        }
    }
}
fn heap(tag: str) String {
    let mut s = String::from_str("a heap string longer than twenty-three bytes: ");
    s.push_str(tag);
    return s;
}
fn take(p: P<i32>) i32 {
    return p.a;
}
fn drop_it<T: Free>(x: T) {
    x.free();
}
fn main() i32 {
    {
        let p = P::<i32> { a: 1, s: heap("p") };
        let q = P::<String> { a: heap("qa"), s: heap("qs") };
        let x = X::<i32, String>::B(heap("x"));
        let y = X::<String, i32>::A(heap("y"));
        let mut v = Vector::<P<i32>>::new();
        v.push(P::<i32> { a: 2, s: heap("v") });
        let o = Option::<X<i32, String>>::Some(X::<i32, String>::B(heap("o")));
        drop_it(X::<i32, String>::B(heap("g")));
        let z = X::<i32, String>::B(heap("z"));
        z.free();
        if take(p) != 1 || q.a.len() != 48 || v.len() != 1 {
            return 1;
        }
    }
    return unsafe CALLS - 11;
}
)",
        0,
    );
}

// A function whose result is a function pointer names it through a `<fn>_ret` typedef (C spells
// such a result around the declarator), and `&&` in a type or an expression is two references:
// a shared reference to a `&mut` spells its pointer const (`T *const *`), never its pointee.
fn function_pointer_results_and_double_references(b: &mut h::ExitBatch) {
    b.add(
        "function-pointer results and double references",
        M"(fn one() i32 {
    return 1;
}
fn two() i32 {
    return 2;
}
@export("sc_pick_fn")
fn pick(b: bool) fn() i32 {
    if b {
        return one;
    }
    return two;
}
fn rr(r: &&i32) i32 {
    return **r;
}
fn rm(r: &&mut i32) i32 {
    return **r;
}
fn main() i32 {
    let a = 3;
    let mut b = 4;
    let both = a > 2 && b > 3;
    let r = &&a;
    let s: &&mut i32 = &&mut b;
    return pick(true)() + pick(false)() * 10 + rr(r) * 100 + rm(s) * 1000 + both as i32 * 10000 - 14321;
}
)",
        0,
    );
}

// A by-value `switch` (and the `if let`, `while let` and `for` patterns built on it) owns its
// scrutinee: at the end of the arm that ran, what the arm's bindings did not move out is freed. An
// enum frees the members of the variant the arm matched; a guard that fails hands its bindings back
// to the scrutinee, so a later arm sees the whole value.
fn switch_frees_unbound_scrutinee_parts(b: &mut h::ExitBatch) {
    b.add(
        "switch arms that bind part of an owned scrutinee",
        M"(fn heap(tag: str) String {
    let mut s = String::from_str("a heap string longer than twenty-three bytes: ");
    s.push_str(tag);
    return s;
}
enum E { A(String, String), B { x: String, y: String }, N(Option<String>, String), C }
enum W { V(String, String) }
struct S { pub a: String, pub b: String, pub n: i32 }
fn mk(k: i32) E {
    if k == 0 { return E::A(heap("a0"), heap("a1")); }
    if k == 1 { return E::B { x: heap("bx"), y: heap("by") }; }
    if k == 2 { return E::N(Option::<String>::Some(heap("n0")), heap("n1")); }
    return E::C;
}
fn arms(k: i32) usize {
    return switch mk(k) {
        A(a, _) => a.len(),
        B { y, .. } => y.len(),
        N(Some(s), _) => s.len(),
        N(None, t) => t.len(),
        C => 0,
    };
}
fn guarded(k: i32, lim: usize) usize {
    return switch mk(k) {
        A(a, _) if a.len() > lim => 1,
        A(_, b) => b.len(),
        B { x, .. } if x.len() > lim => 2,
        _ => 3,
    };
}
fn early(k: i32) usize {
    switch mk(k) {
        A(_, b) => {
            if b.len() > 3 {
                return b.len();
            }
        },
        _ => {},
    }
    return 0;
}
fn main() i32 {
    let o = Option::<String>::Some(heap("o"));
    let r1 = switch o { Some(_) => 1, None => 0 };
    let res = Result::<String, String>::Err(heap("e"));
    let r2 = switch res { Ok(_) => 0, Err(_) => 1 };
    let t = (heap("t0"), heap("t1"));
    let r3 = switch t { (a, _) => a.len() };
    let s = S { a: heap("sa"), b: heap("sb"), n: 4 };
    let r4 = switch s { S { a, .. } => a.len() };
    let mut n: usize = 0;
    for k in 0..4 {
        n += arms(k) + guarded(k, 100) + guarded(k, 1) + early(k);
    }
    let e = mk(0);
    if let A(x, _) = e {
        n += x.len();
    }
    let mut v = Vector::<Option<(String, String)>>::new();
    v.push(Option::<(String, String)>::None);
    v.push(Option::<(String, String)>::Some((heap("p0"), heap("p1"))));
    while let Some(Some((a, _))) = v.pop() {
        n += a.len();
        break;
    }
    let ws = [W::V(heap("w0"), heap("w1"))];
    for V(a, _) in ws {
        n += a.len();
    }
    return r1 + r2 + (r3 + r4 + n) as i32 - 500;
}
)",
        0,
    );
}

// An array literal's expected element type reaches the elements that take their type from the
// context: a generic variant without type arguments, a generic fn named as a value, a closure.
fn array_literal_elements_take_the_expected_type(b: &mut h::ExitBatch) {
    b.add(
        "generic variants in annotated array literals and array or slice arguments",
        M"(fn sum(xs: []Option<i32>) i32 {
    let mut s = 0;
    for x in xs { s += x.unwrap_or(0); }
    return s;
}
fn arr(xs: [Option<i32>; 2]) i32 { return xs[0].unwrap_or(0) + xs[1].unwrap_or(0); }
fn main() i32 {
    let a: [Option<i32>; 2] = [Option::Some(1), Option::None];
    let b = arr([Option::Some(2), Option::None]);
    let c = sum([Option::Some(3), Option::None, Option::Some(4)]);
    let d: []Option<i32> = [Option::None, Option::Some(5)];
    return a[0].unwrap() + b + c + sum(d) - 15;
}
)",
        0,
    );
    b.add(
        "function values in an annotated array literal",
        M"(fn twice(x: i32) i32 { return x * 2; }
fn id<T>(x: T) T { return x; }
fn main() i32 {
    let fs: [fn(i32) i32; 3] = [twice, id, |x| x + 1];
    let mut s = 0;
    for f in fs { s += f(3); }
    return s - 13;
}
)",
        0,
    );
}

// A body whose drops need a move flag gets its statement runs rewritten; the emitter reads the
// statement pool as a whole, so the superseded runs must be gone: an array local copied into a
// `for` loop keeps its one C name.
fn flagged_drop_keeps_array_local_names(b: &mut h::ExitBatch) {
    b.add(
        "for over an array local with a conditionally moved element",
        M"(fn heap(tag: str) String {
    let mut s = String::from_str("a heap string longer than twenty-three bytes: ");
    s.push_str(tag);
    return s;
}
fn eat(s: String) usize { return s.len(); }
fn main() i32 {
    let mut n: usize = 0;
    let ws = [heap("a"), heap("b")];
    for w in ws { if n == 0 { n += eat(w); } }
    return n as i32 - 47;
}
)",
        0,
    );
}

// A prototype with an array parameter needs its element type complete (C rejects an array of an
// incomplete type), so the module's prototype header includes the element's definition header.
fn array_parameter_element_is_complete_in_prototype_header(b: &mut h::ExitBatch) {
    b.add(
        "array of str parameter",
        M"(struct Pool<'a> { pub v: Vector<str<'a>> }
fn f(p: &mut Pool, arr: [str; 1]) usize { let _ = p; return arr[0].len(); }
fn main() i32 {
    let mut p = Pool { v: Vector::new() };
    return (f(&mut p, ["ab"]) - 2) as i32;
}
)",
        0,
    );
}

// C rejects an array of an incomplete type, and an aggregate is incomplete inside its own definition:
// a pointer to an array of aggregates is a pointer to the array's wrapper struct (`Node__a2`, defined
// after `Node`), so reads, writes, indexing through it, pointer arithmetic, a function-pointer member
// taking one and the layout check keep the array's type and layout.
fn pointer_to_array_of_enclosing_aggregate(b: &mut h::ExitBatch) {
    b.add(
        "self-referential tree",
        M"(struct Node { pub kids: *mut [Node; 2], pub v: i32 }
fn sum(n: *const Node) i32 {
    let k = unsafe (*n).kids;
    if k == null {
        return unsafe (*n).v;
    }
    return unsafe (*n).v + sum(unsafe &(*k)[0]) + sum(unsafe &(*k)[1]);
}
fn main() i32 {
    let mut leaves: [Node; 2] = [Node { kids: null, v: 1 }, Node { kids: null, v: 2 }];
    let mut mid: [Node; 2] = [Node { kids: &mut leaves, v: 10 }, Node { kids: null, v: 20 }];
    let root = Node { kids: &mut mid, v: 100 };
    if sum(&root) != 133 { return 1; }
    if unsafe (*unsafe (*root.kids)[0].kids)[1].v != 2 { return 2; }
    let mut r2 = root;
    r2.kids = &mut leaves;
    unsafe (*r2.kids)[1].v = 7;
    if leaves[1].v != 7 { return 3; }
    let pk = &r2.kids;
    if unsafe (**pk)[0].v != 1 { return 4; }
    let mut two: [[Node; 2]; 2] = [leaves, mid];
    let p0: *mut [Node; 2] = &mut two[0];
    let r3 = Node { kids: unsafe (p0 + 1), v: 0 };
    if unsafe (*r3.kids)[0].v != 10 { return 5; }
    if unsafe (*(r3.kids - 1))[1].v != 7 { return 6; }
    return 0;
}
)",
        0,
    );
    b.add(
        "mutually recursive aggregates",
        M"(struct A { pub bs: *const [B; 2], pub x: i32 }
struct B { pub a: *mut [A; 3], pub y: i32 }
enum T { Leaf(i32), Pair(*mut [T; 2]) }
struct H { pub hs: [*mut [H; 2]; 2], pub o: Option<*mut [H; 2]>, pub w: i32 }
fn tsum(t: &T) i32 {
    return switch *t {
        Leaf(v) => v,
        Pair(p) => tsum(unsafe &(*p)[0]) + tsum(unsafe &(*p)[1]),
    };
}
fn main() i32 {
    let mut as3: [A; 3] = [A { bs: null, x: 1 }, A { bs: null, x: 2 }, A { bs: null, x: 3 }];
    let bs: [B; 2] = [B { a: &mut as3, y: 5 }, B { a: null, y: 6 }];
    as3[2].bs = &bs;
    if unsafe (*unsafe (*as3[2].bs)[0].a)[2].x != 3 { return 1; }
    if unsafe (*as3[2].bs)[1].y != 6 { return 2; }
    let mut tl: [T; 2] = [T::Leaf(3), T::Leaf(4)];
    let t = T::Pair(&mut tl);
    if tsum(&t) != 7 { return 3; }
    let mut hh: [H; 2] = [
        H { hs: [null, null], o: Option::None, w: 1 },
        H { hs: [null, null], o: Option::None, w: 2 },
    ];
    let h = H { hs: [null, &mut hh], o: Option::Some(&mut hh), w: 0 };
    if unsafe (*h.hs[1])[1].w != 2 { return 4; }
    if unsafe (*h.o.unwrap())[0].w != 1 { return 5; }
    return 0;
}
)",
        0,
    );
    b.add(
        "function-pointer members taking a pointer to an array of the enclosing aggregate",
        M"(struct F { pub f: fn(*mut [F; 2]) i32, pub g: fn(&[F; 2]) i32, pub v: i32 }
fn first(p: *mut [F; 2]) i32 { return unsafe (*p)[0].v; }
fn second(p: &[F; 2]) i32 { return p[1].v; }
fn main() i32 {
    let mut fs: [F; 2] = [F { f: first, g: second, v: 3 }, F { f: first, g: second, v: 4 }];
    let a = (fs[0].f)(&mut fs);
    let b = (fs[1].g)(&fs);
    return a + b - 7;
}
)",
        0,
    );
    // Container storage of arrays of aggregates holds wrapper pointers the same way: indexing and
    // slicing offset it as the array type.
    b.add(
        "container storage",
        M"(struct P { pub x: i32, pub y: i32 }
fn total(s: [][P; 2]) i32 {
    let mut t = 0;
    for pr in s {
        t += pr[0].x + pr[1].y;
    }
    return t;
}
fn main() i32 {
    let mut v = Vector::<[P; 2]>::new();
    v.push([P { x: 1, y: 2 }, P { x: 3, y: 4 }]);
    v.push([P { x: 5, y: 6 }, P { x: 7, y: 8 }]);
    if v[1][0].x != 5 { return 1; }
    v[0][1].y = 40;
    let s = v[0..2];
    if total(s) != 54 { return 2; }
    if s[1..2][0][1].x != 7 { return 3; }
    let b = Box::new([P { x: 9, y: 10 }, P { x: 11, y: 12 }]);
    if (*b)[1].x != 11 { return 4; }
    let mut arr = [P { x: 1, y: 1 }, P { x: 2, y: 2 }];
    let mut w = Vector::<*mut [P; 2]>::new();
    w.push(&mut arr);
    if unsafe (*w[0])[1].y != 2 { return 5; }
    return 0;
}
)",
        0,
    );
}

// `return pair();` forwards a multi-value call's results as the return list: owned results move
// through without a leak, in a generic function and in a constant evaluation.
fn multi_value_call_forwarded_by_return_cases(b: &mut h::ExitBatch) {
    b.add(
        "return pair();",
        M"(fn pair(n: i32) (String, i32) { let mut s = String::new(); s.push_str("abc"); return (s, n); }
fn forward(n: i32) (String, i32) { if n > 10 { return pair(1); } return pair(n); }
fn gen<T: Copy>(t: T) (T, T) { return (t, t); }
fn gfwd<T: Copy>(t: T) (T, T) { return gen(t); }
const fn cp() (i32, i32) { return (3, 4); }
const fn cf() (i32, i32) { return cp(); }
const fn sum() i32 { let (a, b) = cf(); return a + b; }
const S: i32 = sum();
fn main() i32 {
    let (s, n) = forward(2);
    let (x, y) = gfwd(5i64);
    return s.len() as i32 + n + (x + y) as i32 + S;
}
)",
        22,
    );
    // Array results fill the carrier by copy, also when forwarded.
    b.add(
        "array results",
        M"(fn pair(k: u32) ([u32; 2], i64, [String; 1]) { let v: [u32; 2] = [1, k]; return (v, 7, [String::from_str("xy")]); }
fn fwd() ([u32; 2], i64, [String; 1]) { return pair(4); }
fn main() i32 {
    let (v, n, s) = fwd();
    return (v[0] + v[1]) as i32 + n as i32 + s[0].len() as i32;
}
)",
        14,
    );
}

@test
fn multi_value_call_forwarded_by_return() {
    h::expect_err_msg(
        "a forwarded result of another type",
        "fn pair() (i32, i64) { return (1, 2); }\nfn forward() (i32, i32) { return pair(); }\nfn main() i32 { let (a, b) = forward(); return a + b; }\n",
        "mismatched types: expected '(i32, i32)', found '(i32, i64)'",
    );
}

// A generic extend's constant a parallel seed task references is defined: the shard's demand reaches
// the master (the fresh build of a program over std::math seeds in parallel).
fn generic_extend_constant_from_a_parallel_seed(b: &mut h::ExitBatch) {
    b.add(
        "Quat::<f32>::LEN through std::math::all",
        "import std::math::all as *;\nfn main() i32 { return Quat::<f32>::LEN as i32 + vec3::LEN as i32; }\n",
        7,
    );
}

// An enum value rebuilt from its own payload (a variant whose members leave payload bytes, which are
// zeroed after them), and an `Option` built again on each iteration of a loop.
fn enum_payloads_rebuilt(b: &mut h::ExitBatch) {
    exit_case(
        b,
        "enum rebuilt from its payload",
        "enum E { A(u64, u64), B(u64), C }\n@noinline\nfn flip(e: E) E {\n    return switch e {\n        A(x, y) => E::B(x + y),\n        B(x) => E::A(x, x + 1),\n        C => E::C,\n    };\n}\nfn main() i32 {\n    let mut e = E::A(5, 6);\n    e = switch e {\n        A(x, y) => E::B(x + y),\n        B(x) => E::A(x, x),\n        C => E::C,\n    };\n    e = switch e {\n        A(x, y) => E::B(x * y),\n        B(x) => E::A(x, x + 1),\n        C => E::C,\n    };\n    e = flip(flip(e));\n    let mut sum: u64 = 0;\n    for i in 0..10u64 {\n        let o = if i % 3 == 0 {\n            Option::<u64>::None\n        } else {\n            Option::<u64>::Some(i)\n        };\n        if let Some(v) = o {\n            sum += v;\n        }\n    }\n    return switch e {\n        A(x, y) => (x + y + sum) as i32,\n        _ => 1,\n    };\n}\n",
        74,
    );
}

// The exit-code cases of the provider functions above, one program per group (`h::ExitBatch`):
// a group builds once where each case built alone.
@test
fn exit_cases_00() {
    let mut b = h::ExitBatch::new();
    operator_overload_lowering(&mut b);
    user_index_on_concrete_structs(&mut b);
    user_index_range_on_concrete_structs(&mut b);
    operator_candidates_respect_extend_bounds(&mut b);
    conformance_chosen_by_bounds(&mut b);
    argument_count_picks_an_associated_function(&mut b);
    operators_of_generic_shapes(&mut b);
    escaped_names_stay_distinct(&mut b);
    inlined_callee_keeps_its_guarded_drop(&mut b);
    enum_payloads_rebuilt(&mut b);
    qualified_name_spells_each_instance(&mut b);
    qualified_name_of_self_in_a_called_method(&mut b);
    zeroable_std_containers(&mut b);
    closures_in_generic_fns_cases(&mut b);
    b.run();
}

@test
fn exit_cases_01() {
    let mut b = h::ExitBatch::new();
    arithmetic(&mut b);
    control_flow(&mut b);
    float_constants_exact(&mut b);
    acosh_domain(&mut b);
    switches(&mut b);
    enum_discriminant_references(&mut b);
    constant_aggregate_holds_empty_string(&mut b);
    local_constants_of_one_name(&mut b);
    compile_time_layout_and_zero_sized_maps(&mut b);
    constant_references_address_items(&mut b);
    free_temporary_field_read_cases(&mut b);
    inline_asm_cases(&mut b);
    tuple_structs_byte_strings_and_slice_for(&mut b);
    b.run();
}

// A generic body consumes an array of `T` when `T` owns: the instance over `String` frees the elements
// a `break` skips, the one over `i32` frees nothing.
fn for_over_generic_array_consumes_owning_elements(b: &mut h::ExitBatch) {
    b.add(
        "for over [T; 3] with String and i32",
        M"(fn count<T>(xs: [T; 3], stop: usize) usize {
    let mut n: usize = 0;
    for x in xs {
        n += 1;
        if n == stop {
            break;
        }
    }
    return n;
}
fn heap(tag: str) String {
    let mut s = String::from_str("a heap string longer than twenty-three bytes: ");
    s.push_str(tag);
    return s;
}
fn main() i32 {
    let a = count([heap("1"), heap("2"), heap("3")], 2);
    let b = count([1, 2, 3], 5);
    return (a + b) as i32 - 5;
})",
        0,
    );
}

// An array of references owns nothing: an early return from a `for` over it frees no vector it names.
fn for_over_reference_array_frees_nothing(b: &mut h::ExitBatch) {
    b.add(
        "for over [&Vector<u32>; 2] with an early return",
        M"(fn first(a: &Vector<u32>, b: &Vector<u32>) usize {
    for v in [a, b] {
        if v.len() > 0 {
            return v.len();
        }
    }
    return 0;
}
fn main() i32 {
    let mut a = Vector::<u32>::new();
    a.push(1);
    let mut b = Vector::<u32>::new();
    b.push(2);
    b.push(3);
    return first(&a, &b) as i32 + b.len() as i32 + 39;
})",
        42,
    );
}

// An array of Free elements frees each element: as a local, a struct field and an enum payload.
fn array_of_free_elements_drops_each(b: &mut h::ExitBatch) {
    b.add(
        "array drops in locals, fields and payloads",
        M"(fn heap(tag: str) String {
    let mut s = String::from_str("a heap string longer than twenty-three bytes: ");
    s.push_str(tag);
    return s;
}
struct Pair { pub names: [String; 2] }
enum E { A([String; 2]), B }
fn main() i32 {
    let arr = [heap("a"), heap("bb")];
    let p = Pair { names: [heap("c"), heap("d")] };
    let e = E::B;
    let z = switch e {
        A(_) => 1,
        B => 0,
    };
    if arr[1].len() != 48 || p.names[0].len() != 47 {
        return 1;
    }
    return z;
})",
        0,
    );
}

// A closure that mutates a capture holds a pointer to the binding (an implicit `&mut`), also through
// an `F: fn(..)` bound; an owning capture it only reads is borrowed when it meets a plain `fn(..)`
// bound. The outer bindings see every change and still own (and free) their values.
fn closures_mutate_and_borrow_captures_through_bounds(b: &mut h::ExitBatch) {
    b.add(
        "mutated and borrowed captures through fn bounds",
        M"(fn heap(tag: str) String {
    let mut s = String::from_str("a heap string longer than twenty-three bytes: ");
    s.push_str(tag);
    return s;
}
fn apply<F: fn(i32)>(f: F) {
    f(1);
    f(2);
}
fn each<F: fn(i32)>(xs: []i32, f: F) {
    for x in xs {
        f(x);
    }
}
fn run<F: fn()>(f: F) {
    f();
}
fn main() i32 {
    let mut s: i32 = 0;
    apply(|x: i32| {
        s += x;
    });
    let arr = [1, 2, 3];
    let mut t: i32 = 0;
    each(arr, |x| t += x);
    let mut v = Vector::<String>::new();
    let tag = heap("t");
    apply(|x: i32| {
        v.push(heap("p"));
        if x == 2 {
            v.push(tag.clone());
        }
    });
    let mut total: usize = 0;
    let mut count: i32 = 0;
    run(|| {
        for e in v.iter() {
            total += e.len();
        }
        let inner = || {
            count += 1;
        };
        run(inner);
    });
    let mut w = heap("w");
    run(|| w.push_str("x"));
    let key = String::from_str("keep");
    let mut names = Vector::<String>::new();
    names.push(String::from_str("keep"));
    names.push(String::from_str("drop"));
    names.retain(|n: &String| n.as_str() == key.as_str());
    if s != 3 || t != 6 || v.len() != 3 || total != 141 || count != 1 || w.len() != 48 || names.len() != 1 || tag.len() != 47 {
        return 1;
    }
    return 0;
})",
        0,
    );
}

// A nested array literal stores each inner array into its slot (C cannot initialize an array from
// a variable), at any depth, with runtime and constant elements, with and without a type
// annotation, and a designated inner literal zero-fills the rest of its slot.
fn nested_array_literals_store_by_slot(b: &mut h::ExitBatch) {
    b.add(
        "nested array literals",
        M"(fn mk(x: i32) [[i32; 1]; 2] {
    return [[x], [x + 1]];
}
fn main() i32 {
    let x: i32 = 5;
    let g: [[i32; 1]; 2] = [[x], [x + 1]];
    let h = mk(x);
    let k = [[[x, 1], [2, x]], [[3, 4], [x, 7]]];
    let mut t: [[i32; 2]; 2] = [[9, 9], [9, 9]];
    t = [[x, x], [1, 2]];
    let v: [[i32; 4]; 2] = [[1, 2, 3, 4], [[1] = x]];
    let mut w: [[i32; 4]; 2] = [[9, 9, 9, 9], [9, 9, 9, 9]];
    w = [[1, 2, 3, 4], [[2] = x]];
    let s = [[String::from_str("a heap string longer than twenty-three bytes")], [String::from_str("x")]];
    let c = k;
    if g[1][0] != 6 || h[0][0] != 5 || k[1][1][0] != 5 || c[0][1][1] != 5 || t[0][1] != 5 || t[1][1] != 2 {
        return 1;
    }
    if v[1][0] != 0 || v[1][1] != 5 || v[1][3] != 0 || w[1][0] != 0 || w[1][2] != 5 || w[1][3] != 0 {
        return 2;
    }
    return s[0][0].len() as i32 + s[1][0].len() as i32 - 45;
}
)",
        0,
    );
}

@test
fn exit_cases_03() {
    let mut b = h::ExitBatch::new();
    for_over_generic_array_consumes_owning_elements(&mut b);
    for_over_reference_array_frees_nothing(&mut b);
    array_of_free_elements_drops_each(&mut b);
    closures_mutate_and_borrow_captures_through_bounds(&mut b);
    nested_array_literals_store_by_slot(&mut b);
    array_values_copy_into_aggregates(&mut b);
    uncovered_conditional_free_instances_derive(&mut b);
    function_pointer_results_and_double_references(&mut b);
    switch_frees_unbound_scrutinee_parts(&mut b);
    array_literal_elements_take_the_expected_type(&mut b);
    flagged_drop_keeps_array_local_names(&mut b);
    array_parameter_element_is_complete_in_prototype_header(&mut b);
    pointer_to_array_of_enclosing_aggregate(&mut b);
    multi_value_call_forwarded_by_return_cases(&mut b);
    generic_extend_constant_from_a_parallel_seed(&mut b);
    b.run();
}

// An integer literal keeps its value in every spelling where an inlined callee passes it on: a `u8`
// parameter the checker widens to a C `int` parameter receives `0x01`, `5u8` and `0b11`.
fn literal_spellings_reach_a_c_parameter(b: &mut h::ExitBatch) {
    b.add(
        "hex, suffixed and binary literals through an inlined u8 parameter",
        "extern \"C\" { fn memset(dst: *mut void, value: i32, n: usize) *mut void; }\nfn fill(dst: *mut u8, byte: u8, n: usize) { unsafe memset(dst, byte, n); }\nfn main() i32 {\n    let mut a: [u8; 4] = [9, 9, 9, 9];\n    fill(&mut a[0], 0x01, 2);\n    fill(&mut a[2], 5u8, 1);\n    fill(&mut a[3], 0b11, 1);\n    return a[0] as i32 + a[1] as i32 + a[2] as i32 + a[3] as i32 - 10;\n}\n",
        0,
    );
}

// An owning temporary of a loop condition drops on every evaluation: the loop ends by its condition, by
// `break` or by a `do`-while condition, and the leak check of the run finds nothing.
fn loop_condition_temporaries_drop_per_evaluation(b: &mut h::ExitBatch) {
    b.add(
        "owning temporaries of while and do-while conditions",
        "fn heap(n: i32) Option<String> {\n    let mut x = String::from_str(\"a string long enough to live on the heap\");\n    x.push_str(\"!\");\n    if n > 3 {\n        return Option::<String>::None;\n    }\n    return Option::<String>::Some(x);\n}\nfn main() i32 {\n    let mut n = 0;\n    while heap(0).is_some() {\n        n += 1;\n        if n == 5 {\n            break;\n        }\n    }\n    let mut k = 0;\n    while heap(k).is_some() && k < 9 {\n        k += 1;\n    }\n    let mut j = 0;\n    do {\n        j += 1;\n    } while heap(j).is_some();\n    return n + k + j - 13;\n}\n",
        0,
    );
}

// A reference to a zero-sized field of a generic instance is the owner's address plus the field's
// offset, in a method over the instance's parameters and through a raw pointer in a `Free` conformance.
fn zero_sized_fields_of_generic_instances(b: &mut h::ExitBatch) {
    b.add(
        "&mut self.alloc of a zero-sized allocator",
        M"(struct Holder<A> {
    pub n: usize,
    pub alloc: A,
}
fn release<A: Allocator>(alloc: &mut A, p: *mut void) usize
    requires A::owns(p, 8, 8)
{
    unsafe alloc.dealloc(p, 8, 8);
    return alloc as *mut A as usize;
}
extend<A: Allocator> Holder<A> {
    fn drop_block(self: &mut Holder<A>, p: *mut void) usize
        requires A::owns(p, 8, 8)
        panics if true
    {
        return release(&mut self.alloc, p) - (self as *mut Holder<A> as usize);
    }
}
fn main() i32 {
    let mut h = Holder::<Global> { n: 0, alloc: Global {} };
    let p = unsafe h.alloc.alloc(8, 8);
    return (h.drop_block(p) - sizeof(usize)) as i32;
}
)",
        0,
    );
    b.add(
        "&mut (*self.ptr).value of a zero-sized T in Free",
        M"(struct Inner<T> {
    pub n: usize,
    pub value: T,
}
struct Handle<T> {
    pub ptr: *mut Inner<T>,
    pub off: *mut usize,
}
extend<T> Handle<T> as Free {
    pub fn free(self: &mut Handle<T>) {
        let vp = &mut unsafe (*self.ptr).value;
        unsafe *self.off = vp as *mut T as usize - self.ptr as usize;
    }
}
fn main() i32 {
    let mut off: usize = 0;
    let mut x = Inner::<Unit> { n: 1, value: Unit {} };
    {
        let _h = Handle::<Unit> { ptr: &mut x, off: &mut off };
    }
    return (off - sizeof(usize)) as i32;
}
)",
        0,
    );
    b.add(
        "Arc of a zero-sized value",
        "import std::parallel::arc as *;\nfn main() i32 { let a = Arc::<Unit>::new(Unit {}); let c = a.clone(); return a.strong_count() as i32 - 2; }\n",
        0,
    );
}

// The results of a call that are all zero-sized at its instance have no C storage, as the callee
// returns C `void`: a generic function, a forwarded call, a method of a generic extend, a function value,
// a `dyn` method, and a call whose results are discarded.
fn zero_sized_results_of_multi_value_calls(b: &mut h::ExitBatch) {
    b.add(
        "multi-value calls with zero-sized results",
        M"(struct Zst {}
extend Zst as Copy {}
struct H<A> { pub a: A }
extend<A: Copy> H<A> {
    @noinline
    fn two(self: &H<A>) (A, A) { return (self.a, self.a); }
}
fn both<A, B>(a: A, b: B) (A, B) { return (a, b); }
@noinline
fn keep<A, B>(a: A, b: B) (A, B) {
    let mut x = a;
    let mut y = b;
    for _ in 0..2 {
        let (p, q) = both(x, y);
        x = p;
        y = q;
    }
    return (x, y);
}
@noinline
fn fwd<A, B>(a: A, b: B) (A, B) { return keep(a, b); }
interface Two { fn two(self: &Self) (Zst, Zst); }
struct T2 { pub k: i32 }
extend T2 as Two { fn two(self: &Self) (Zst, Zst) { return (Zst {}, Zst {}); } }
fn main() i32 {
    let (x, y) = keep(Zst {}, Zst {});
    let (p, q) = fwd(Zst {}, 3);
    keep(Zst {}, Zst {});
    let (u, v) = H::<Zst> { a: Zst {} }.two();
    let f = keep::<Zst, Zst>;
    let (c, d) = f(Zst {}, Zst {});
    let t = T2 { k: 1 };
    let r: &dyn Two = &t;
    let (e, g) = r.two();
    let (m, n) = fwd(1, 2);
    return m + n + q - 6;
}
)",
        0,
    );
}

// A view of zero-sized elements needs no pointer arithmetic and no storage: a range of a `Vector<Z>`
// starts at its pointer, and an array of them, whole or a range, points at the aligned sentinel.
fn zero_sized_element_views(b: &mut h::ExitBatch) {
    b.add(
        "slices of zero-sized elements",
        M"(struct Z {}
fn count(s: []Z) usize {
    let mut n: usize = 0;
    for _ in s {
        n += 1;
    }
    return n + s.len;
}
fn units(s: []Unit) usize { return s.len; }
fn main() i32 {
    let mut v = Vector::<Z>::new();
    for _ in 0..5 {
        v.push(Z {});
    }
    let a: [Z; 4] = [Z {}, Z {}, Z {}, Z {}];
    let u: [Unit; 3] = [Unit {}, Unit {}, Unit {}];
    let mut w = Vector::<Unit>::new();
    w.push(Unit {});
    let n = count(v[1..4]) + count(a[1..]) + count(a) + count(v[0..]) + units(u) + units(w[0..]);
    return n as i32 - 34;
}
)",
        0,
    );
}

// A closure that writes no capture its env holds takes its env as a pointer to const: a call through a
// shared reference to it (`(*cmp)(a, b)` with `cmp: &F`) passes that env, for captures by value, by
// reference and of an array.
fn closure_called_through_a_shared_reference(b: &mut h::ExitBatch) {
    b.add(
        "(*f)(..) with f: &F",
        M"(fn apply<F: fn(i32, i32) i32>(f: &F, a: i32, b: i32) i32 {
    return (*f)(a, b);
}
fn twice<F: fn(i32, i32) i32>(f: F) i32 {
    return apply(&f, 1, 2) + apply(&f, 3, 4);
}
fn main() i32 {
    let k = 2;
    let s = String::from_str("abc");
    let t = [1, 2, 3];
    let mut hits = 0;
    let r = twice(|a: i32, b: i32| a * k + b + s.len() as i32 + t[2]);
    let w = twice(move |a: i32, b: i32| a + b + t[0]);
    let m = twice(fn(a: i32, b: i32) i32 {
        hits += 1;
        return a - b;
    });
    return r + w + m + hits - 38;
}
)",
        0,
    );
}

// The Map entry API folds at compile time to the value it gives at run time: an extend over a lifetime
// parameter binds from its receiver, and a receiver borrowed implicitly and stored in the entry
// (`Entry { map: self }`) stays the map, so the writes through the entry reach it.
fn map_entry_api_folds(b: &mut h::ExitBatch) {
    b.add(
        "entry API in a constant",
        M"(const fn f() i64 {
    let mut m = Map::<i64, i64>::new();
    m.insert(4, 1);
    let mut r: i64 = 0;
    switch m.entry(4) {
        Occupied(o) => {
            r = *o.get();
        },
        Vacant(_) => {},
    }
    *m.entry(4).or_insert(0) += 10;
    *m.entry(7).or_insert(5) += 1;
    m.entry(7).and_modify(fn(v: &mut i64) { *v *= 2; });
    *m.entry(9).or_default() += 3;
    switch m.entry(9) {
        Occupied(mut o) => {
            r += o.insert(100);
            *o.get_mut() += 1;
        },
        Vacant(_) => {},
    }
    switch m.entry(11) {
        Occupied(_) => {},
        Vacant(v) => {
            r += *v.key();
            let _ = v.insert(2);
        },
    }
    switch m.entry(4) {
        Occupied(o) => {
            r += o.remove();
        },
        Vacant(_) => {},
    }
    return r * 1000 + *m.get(&7).unwrap() * 100 + *m.get(&9).unwrap() + m.len() as i64;
}
const A: i64 = f();
fn main() i32 {
    static_assert(A == 27304, "the entry API folds");
    return (A != f()) as i32;
}
)",
        0,
    );
}

// A generic value bound to a reference or a pointer owns nothing: the inlined callee's drop of it
// frees no referent, and the referent stays usable (the leak check would also report a double free).
fn inlined_drop_of_a_borrowed_generic_value(b: &mut h::ExitBatch) {
    b.add(
        "drop of a T = &String parameter",
        M"(fn drop_it<T>(x: T) {}
fn arm<T>(o: Option<T>) i32 {
    return switch o {
        Some(v) => 1,
        None => 0,
    };
}
fn main() i32 {
    let mut b = String::from_str("a string long enough to live on the heap");
    drop_it(&b);
    drop_it(&mut b);
    drop_it(&mut b as *mut String);
    let k = arm(Option::<&String>::Some(&b));
    b.push_str("!");
    return (b.len() as i32) + k - 42;
}
)",
        0,
    );
}

// A method call on a receiver behind several references reads through the extra ones: `&&String`,
// `&&&String`, `&mut &mut Vector` and a by-value `self` behind `&&u32`, at run time and in a constant.
fn method_receiver_behind_several_references(b: &mut h::ExitBatch) {
    b.add(
        "s.len() with s: &&String",
        M"(fn f3(s: &&&String) usize { return s.len(); }
fn bump(v: &mut &mut Vector<i32>) { v.push(4); }
const fn cw(x: &&u32) u32 { return x.wrapping_add(1); }
const C: u32 = cw(&&5);
fn main() i32 {
    let a = String::from_str("abc");
    let r = &a;
    let rr = &r;
    let mut v = Vector::<i32>::new();
    v.push(String::from_str("xy").len() as i32);
    let mut mv = &mut v;
    bump(&mut mv);
    let mut w = Vector::<String>::new();
    w.push(String::from_str("abc"));
    let n = count(filter(w.iter(), |s: &&String| s.len() > 1));
    return (f3(&rr) + v.len() + n) as i32 + cw(&&2) as i32 + C as i32 - 15;
}
)",
        0,
    );
}

@test
fn exit_cases_09() {
    let mut b = h::ExitBatch::new();
    inlined_drop_of_a_borrowed_generic_value(&mut b);
    method_receiver_behind_several_references(&mut b);
    map_entry_api_folds(&mut b);
    closure_called_through_a_shared_reference(&mut b);
    zero_sized_element_views(&mut b);
    zero_sized_results_of_multi_value_calls(&mut b);
    zero_sized_fields_of_generic_instances(&mut b);
    literal_spellings_reach_a_c_parameter(&mut b);
    loop_condition_temporaries_drop_per_evaluation(&mut b);
    rare_paths_set_the_frame_up(&mut b);
    matchertext(&mut b);
    generic_enum_constants_cases(&mut b);
    results_spelled_around_the_declarator_cases(&mut b);
    payload_enum_discriminants(&mut b);
    non_ascii_char_literals(&mut b);
    structs_and_methods(&mut b);
    const_generics(&mut b);
    generic_type_aliases(&mut b);
    mut_match_binding(&mut b);
    array_repeat_literal(&mut b);
    array_repeat_symbolic_count(&mut b);
    literals_compute_at_their_declared_width(&mut b);
    wide_literals_and_negated_constants(&mut b);
    designated_array_literal_short_tail(&mut b);
    array_of_pointers_and_functions(&mut b);
    b.run();
}

// Code an `unlikely` branch, a `@cold` call or a failure path makes rare runs out of line: a body whose
// calls are all there keeps no frame on its other paths and sets it up on the edges into them
// (shrink-wrapping). Each path runs: a rare call that returns, one in a loop that goes on in the warm
// code, and failing checks whose messages the run prints (a bounds check, a division's zero divisor).
fn rare_paths_set_the_frame_up(b: &mut h::ExitBatch) {
    let src = "@cold\n@noinline\nfn report(x: i64) i64 { return x * 3; }\n@noinline\nfn pick(p: []i64, k: i64) i64 { if unlikely(k < 0) { return report(k); } return p[k as usize] + k; }\n@noinline\nfn sum(p: []i64) i64 { let mut s: i64 = 0; for v in p { if unlikely(v < 0) { s += report(v); } else { s += v; } } return s; }\nfn main() i32 { let mut v = Vector::<i64>::new(); v.push(4); v.push(-2); v.push(9); let a = pick(v.as_slice(), 2) + pick(v.as_slice(), -5) + sum(v.as_slice()); unsafe exit(a as i32 + 20); }\n";
    exit_case(b, "rare calls set the frame up", src, 23);
    b.add_trap(
        "a rare failure sets the frame up",
        "@noinline\nfn at(p: []i32, i: usize) i32 { return p[i] + 1; }\nfn main(args: Vector<str>) i32 { let mut v = Vector::<i32>::new(); v.push(1); return at(v.as_slice(), args.len() + 2); }\n",
        "index out of bounds",
    );
    b.add_trap(
        "a rare division panic sets the frame up",
        "@noinline\nfn dm(a: u32, d: u32) u32 { return a / d + a % d; }\nfn main(args: Vector<str>) i32 { return dm(7, args.len() as u32 - 1) as i32 - 7; }\n",
        "divide by zero",
    );
}
