// Ghost code, `Seq`/view/container/trigger/nonlinear rules, `@refines`, Peano/DAG,
// and `calc` rewrite/polynomial/BV soundness proof tests.
import tests::harness as h;
import tests::cli_harness as cli;

fn prover_rules(b: &mut h::ExitBatch) {
    // A bool argument against its literal under its condition; a division by a negated divisor; a wide
    // sign-changing cast, also of a call; a lemma's call that writes through `&mut`; shifts by a computed
    // count, of wide integers and of their bit operations; a wide integer's exact `int` value; a literal
    // past 2^63 as `int`; a counted loop's function, whose `ensures` ghost code assumes; a disjunction of a
    // disequality, the equality a fact; a division by 2.0 as the product by 0.5; a generic call's own type
    // argument under a conversion of its result.
    b.add(
        "the prover's rules of literals, negated divisors, wide casts and shifts, writes and loops",
        M"(const fn pick(c: bool, a: u64, b: u64) u64 {
    if c {
        return a;
    }
    return b;
}
const fn opaque(v: u64, x: bool) u64 {
    let mut s: u64 = 0;
    for i in 0..3u64 {
        s += pick(x, v, i);
    }
    return s;
}
lemma at_true(v: u64)
    requires v < 100
    ensures opaque(v, true) == 3 * v
{}
lemma at_false(v: u64)
    requires v < 100
    ensures opaque(v, false) == 3
{}
lemma both(v: u64, x: bool)
    requires v < 100
    ensures opaque(v, x) == if x {
        3 * v
    } else {
        3
    }
{
    if x {
        at_true(v);
    } else {
        at_false(v);
    }
}
lemma neg_divisor(n: int, d: int)
    requires d > 0
    ensures n / -d == -(n / d) && n % -d == n % d
{}
lemma round_trip(x: u128, y: i128)
    ensures (x as i128) as u128 == x && (y as u128) as i128 == y
{}
const fn wide(l: u64, h: u64) u128 {
    return (h as u128) << 64usize | l;
}
lemma wide_cast(l: u64, h: u64)
    ensures wide(l, h) as i128 == ((h as u128) << 64usize | l) as i128
{}
const fn set(v: u64, out: &mut u64) u8 {
    *out = v + 1;
    return 3;
}
lemma written(v: u64)
    requires v < 100
{
    let mut r: u64 = 0;
    let s = set(v, &mut r);
    assert s == 3 && r == v + 1 by {};
}
lemma chain(lo: u64, m: u64)
    requires m >= 1 && m < 64
    ensures lo >> 1 >> 63 - m == lo >> 64 - m
{}
lemma wide_chain(a: u128, i: usize)
    requires i < 127
    ensures a >> i >> 1usize == a >> i + 1
{}
lemma spread(q: u128, p: u128, i: usize)
    requires i < 128
    ensures (q | p) >> i == (q >> i | p >> i)
{}
lemma exact_int(x: u128)
    requires x == 1267650600228229401496703205376
    ensures x as int == 1267650600228229401496703205376
{}
spec fn id(x: int) int {
    return x;
}
lemma magnitude()
    ensures id(9223372036854775808) == 9223372036854775808
{}
const fn count(n: u32) u32
    ensures |r| r == 7
{
    let mut s: u32 = 0;
    for i in 0..n {
        let _ = i;
        s = s | 0;
    }
    return 7;
}
lemma counted(n: u32)
    ensures count(n) == 7
{}
spec fn cube(t: u8, x: u64) u64 {
    return x.wrapping_mul(x).wrapping_mul(x).wrapping_mul(t as u64 + 3);
}
lemma implied(ty: u8, x: u64)
    ensures ty != 4 || cube(ty, x) == cube(4, x)
{}
lemma halves(v: f64)
    ensures v != v || (v / 2.0).to_bits() == (v * 0.5).to_bits()
{}
const fn size_of<T>(x: T) u128 {
    let _ = x;
    return sizeof(T) as u64;
}
fn main() i32 {
    let a = size_of::<u16>(3u16) as i128;
    let b = size_of(7u32) as i128;
    return (a * 10 + b) as i32;
}
)",
        24,
    );
    // A claim over a value that selects a width, `wrap`'s `t`: it holds at each of the values the facts leave
    // it (`fits`: 1 to 4), proved case by case with the constant in place of `t`.
    b.add(
        "a lemma over a width proved at each width",
        M"(const fn width(t: u8) u32 {
    if t == 1 {
        return 8;
    }
    if t == 2 {
        return 16;
    }
    if t == 3 {
        return 32;
    }
    return 64;
}
const fn wrap(t: u8, x: u64) u64 {
    let w = width(t);
    if w >= 64 {
        return x;
    }
    return x & ((1u64 << w as u64) - 1);
}
spec fn fits(t: u8, x: u64) bool {
    return t >= 1 && t <= 4 && wrap(t, x) == x;
}
lemma wrap_add(t: u8, x: u64, y: u64)
    requires fits(t, x) && fits(t, y)
    ensures wrap(t, wrap(t, x.wrapping_add(y)).wrapping_sub(y)) == x
{}
fn main() i32 {
    return wrap(1, 300) as i32;
}
)",
        44,
    );
    // A `requires` that bounds a parameter by the least or greatest value next to its type's end: the entry
    // range's bound is one past the constant.
    b.add(
        "a parameter required above -1",
        M"(fn above_m1(x: i32) i32
    requires x > -1
{
    return x;
}
fn below_0(x: i32) i32
    requires x < 0
{
    return x + 8;
}
fn main() i32 {
    return above_m1(4) + below_0(-4);
}
)",
        8,
    );
    // A shift of an `u8` by an `u32` count keeps 8 bits: `255 << 3` is 248, and `248 >> 3` is 31.
    b.add(
        "a shift of an u8 by a wider count",
        M"(lemma narrow_shift(x: u8, n: u32)
    requires x == 255 && n == 3
    ensures (x << n) >> n == 31
{}
fn main() i32 {
    return 31;
}
)",
        31,
    );
    // A narrowing cast of a shift count wraps it: `257 as u8` is 1, so `4 >> 1 >> 1` is 1.
    b.add(
        "a shift by a narrowed count",
        M"(lemma narrowed(x: u64, n: u32)
    requires n == 257 && x == 4
    ensures (x >> (n as u8)) >> 1u8 == 1
{}
fn main() i32 {
    return 9;
}
)",
        9,
    );
    // Two calls of a `const fn` that reads through a raw pointer, with no write between: one value.
    b.add(
        "two reads through a raw pointer by a const fn",
        M"(struct W {
    p: *mut u32,
}
const fn rd(w: &W) u32 {
    return unsafe *w.p;
}
fn same(w: W) bool
    ensures |r| r
{
    let a = rd(&w);
    return a == rd(&w);
}
fn main() i32 {
    let mut v: u32 = 1;
    return same(W { p: &mut v as *mut u32 }) as i32 + 4;
}
)",
        5,
    );
    // The values and blocks a free keeps: a call's value from the epoch a callee's `ensures` names it on an
    // equal pointer, where the frame's condition needs a size's definition; the other blocks of a sequence
    // held; a value where the goal's antecedent makes its block another.
    b.add(
        "the values and blocks a free keeps",
        M"(import std::spec::seq as *;
struct S {
    x: u32,
}
struct H {
    ghost ps: Seq<*mut S>,
}
spec fn sz(h: int) usize {
    return if h == 0 {
        4usize
    } else {
        8usize
    };
}
spec fn val(p: *mut S) u32 {
    return unsafe (*p).x;
}
fn set(p: *mut S, v: u32)
    requires Global::owns(p, 8, 4)
    ensures val(p) == v && Global::owns(p, 8, 4)
{
    unsafe (*p).x = v;
}
fn kept(g: &mut Global, h: &H, p: *mut S, r: *mut S)
    requires h.ps.len() == 1 && h.ps[0] == p && p != r
    requires Global::owns(p, sz(1), 4) && Global::owns(r, 8, 4)
    ensures val(h.ps[0]) == 3
{
    set(p, 3);
    unsafe g.dealloc(r, 8, 4);
}
fn others(g: &mut Global, h: &H, k: usize, r: *mut S)
    requires (k as int) < h.ps.len() && h.ps[k as int] == r
    requires forall i in 0..h.ps.len() { Global::owns(h.ps[i], 8, 4) }
    requires forall i in 0..h.ps.len() { forall j in 0..h.ps.len() { i == j || h.ps[i] != h.ps[j] } }
    ensures forall i in 0..h.ps.len() { i == k as int || Global::owns(h.ps[i], 8, 4) }
{
    unsafe g.dealloc(r, 8, 4);
}
fn cond(g: &mut Global, p: *mut S, r: *mut S, x: u32)
    requires x > 0 ==> p != r && Global::owns(p, 8, 4)
    requires x == 0 ==> p == r
    requires Global::owns(r, 8, 4)
    ensures x > 0 ==> val(p) == 3
{
    if x > 0 {
        set(p, 3);
    }
    unsafe g.dealloc(r, 8, 4);
}
fn main() i32 {
    return 6;
}
)",
        6,
    );
    // A signed range check as one unsigned comparison of wrapping differences: the quotients of the casts
    // are 0 or 1 (`wrap_facts`), so the linear facts prove it without a search over the bits.
    b.add(
        "a signed range check by its wrapping differences",
        M"(lemma range_signed(x: u64, lo: u64, hi: u64)
    ensures !(lo as i64 <= hi as i64) || (lo as i64 <= x as i64 && x as i64 <= hi as i64) == (x.wrapping_sub(lo) <= hi.wrapping_sub(lo))
{}
fn main() i32 {
    return 7;
}
)",
        7,
    );
    // A value a clause equates with a variant literal has that variant: a pattern of another variant does
    // not match it, and one of that variant reads the literal's payload.
    b.add(
        "the variant of a value equal to a variant literal",
        M"(enum E {
    A,
    B(u64),
}
fn payload(e: E, x: u64) u64
    requires e == E::B(x)
    ensures |r| r == x
{
    if let E::B(y) = e {
        return y;
    }
    assert false by {};
    return 0;
}
fn other(e: E, x: u64)
    requires e == E::B(x)
{
    if let E::A = e {
        assert false by {};
    }
}
fn either(e: E, x: u64)
    requires e == E::A || e == E::B(x)
{
    if let E::B(y) = e {
        assert y == x by {};
    }
}
fn main() i32 {
    other(E::B(3), 3);
    either(E::A, 1);
    return payload(E::B(8), 8) as i32;
}
)",
        8,
    );
}

@test
fn exit_cases_01() {
    let mut b = h::ExitBatch::new();
    spec_syntax_proofs(&mut b);
    seq_proofs(&mut b);
    view_proofs(&mut b);
    container_proofs(&mut b);
    nonlinear_proofs(&mut b);
    trigger_proofs(&mut b);
    ghost_proofs(&mut b);
    prover_rules(&mut b);
    b.run();
}

// The instances of quantifiers: at a match of a trigger deep in the body; where the formulas hold more
// integer terms than the wide stage takes, at those the model puts in range (`model`), and at the
// matches of a user's trigger the body's value does not hold (`user`).
fn trigger_proofs(b: &mut h::ExitBatch) {
    b.add(
        "quantifier instances at triggers and at the model's terms",
        M"(import std::spec::quant as *;
@trusted
spec fn f(x: int) int;
@trusted
spec fn g(x: int) int;
@trusted
spec fn h(x: int) int;
@trusted
spec fn u(x: int) int;
lemma deep(a: int)
    requires forall k in 0 as int..10 { f(g(k) + 1) >= 3 }
    requires 0 <= a && a < 10
    ensures f(g(a) + 1) >= 3
{}
lemma model(p0: int, p1: int, p2: int, p3: int, p4: int, p5: int, p6: int, p7: int, p8: int, p9: int, p10: int, p11: int, p12: int, p13: int, p14: int, p15: int, p16: int, p17: int, p18: int, p19: int, p20: int, p21: int, p22: int, p23: int, p24: int, p25: int, p26: int, p27: int, p28: int, p29: int, p30: int, p31: int, p32: int, p33: int, p34: int, p35: int, p36: int, p37: int, p38: int, p39: int, a: int, b: int, c: int)
    requires 0 <= c && c < 100 && a <= c && c < b
    requires forall k in 0 as int..100 { k < a || k >= b }
    requires p0 >= 200
    requires p1 >= 201
    requires p2 >= 202
    requires p3 >= 203
    requires p4 >= 204
    requires p5 >= 205
    requires p6 >= 206
    requires p7 >= 207
    requires p8 >= 208
    requires p9 >= 209
    requires p10 >= 210
    requires p11 >= 211
    requires p12 >= 212
    requires p13 >= 213
    requires p14 >= 214
    requires p15 >= 215
    requires p16 >= 216
    requires p17 >= 217
    requires p18 >= 218
    requires p19 >= 219
    requires p20 >= 220
    requires p21 >= 221
    requires p22 >= 222
    requires p23 >= 223
    requires p24 >= 224
    requires p25 >= 225
    requires p26 >= 226
    requires p27 >= 227
    requires p28 >= 228
    requires p29 >= 229
    requires p30 >= 230
    requires p31 >= 231
    requires p32 >= 232
    requires p33 >= 233
    requires p34 >= 234
    requires p35 >= 235
    requires p36 >= 236
    requires p37 >= 237
    requires p38 >= 238
    requires p39 >= 239
    ensures h(p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10 + p11 + p12 + p13 + p14 + p15 + p16 + p17 + p18 + p19 + p20 + p21 + p22 + p23 + p24 + p25 + p26 + p27 + p28 + p29 + p30 + p31 + p32 + p33 + p34 + p35 + p36 + p37 + p38 + p39) == 7
{}
lemma user(p0: int, p1: int, p2: int, p3: int, p4: int, p5: int, p6: int, p7: int, p8: int, p9: int, p10: int, p11: int, p12: int, p13: int, p14: int, p15: int, p16: int, p17: int, p18: int, p19: int, p20: int, p21: int, p22: int, p23: int, p24: int, p25: int, p26: int, p27: int, p28: int, p29: int, p30: int, p31: int, p32: int, p33: int, p34: int, p35: int, p36: int, p37: int, p38: int, p39: int, a: int, b: int, c: int, d: int)
    requires u(c * d) == 1
    requires forall k in 0 as int..100 { (k < a || k >= b) && trigger(u(k)) * 0 == 0 }
    requires p0 >= 200
    requires p1 >= 201
    requires p2 >= 202
    requires p3 >= 203
    requires p4 >= 204
    requires p5 >= 205
    requires p6 >= 206
    requires p7 >= 207
    requires p8 >= 208
    requires p9 >= 209
    requires p10 >= 210
    requires p11 >= 211
    requires p12 >= 212
    requires p13 >= 213
    requires p14 >= 214
    requires p15 >= 215
    requires p16 >= 216
    requires p17 >= 217
    requires p18 >= 218
    requires p19 >= 219
    requires p20 >= 220
    requires p21 >= 221
    requires p22 >= 222
    requires p23 >= 223
    requires p24 >= 224
    requires p25 >= 225
    requires p26 >= 226
    requires p27 >= 227
    requires p28 >= 228
    requires p29 >= 229
    requires p30 >= 230
    requires p31 >= 231
    requires p32 >= 232
    requires p33 >= 233
    requires p34 >= 234
    requires p35 >= 235
    requires p36 >= 236
    requires p37 >= 237
    requires p38 >= 238
    requires p39 >= 239
    ensures c * d < 0 || c * d >= 100 || c * d < a || c * d >= b || h(p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10 + p11 + p12 + p13 + p14 + p15 + p16 + p17 + p18 + p19 + p20 + p21 + p22 + p23 + p24 + p25 + p26 + p27 + p28 + p29 + p30 + p31 + p32 + p33 + p34 + p35 + p36 + p37 + p38 + p39) == 7
{}
fn main() i32 {
    return 0;
}
)",
        0,
    );
}

// Products of unknowns over `int`: monotonicity, a product of two bounds, signs, a square.
fn nonlinear_proofs(b: &mut h::ExitBatch) {
    b.add(
        "products of unknowns",
        M"(lemma mono(a: int, b: int, c: int)
    requires 0 <= b && a <= c
    ensures a * b <= c * b
{}
lemma mono2(a: int, b: int, c: int, d: int)
    requires 0 <= a && a <= c && 0 <= b && b <= d
    ensures a * b <= c * d
{}
lemma box(a: int, b: int)
    requires 0 <= a && a <= 10 && 0 <= b && b <= 20
    ensures a * b <= 200
{}
lemma sign(a: int, b: int)
    requires 1 <= a && 1 <= b
    ensures a * b >= 1
{}
lemma sq(a: int)
    requires 3 <= a
    ensures a * a >= 9
{}
fn main() i32 { return 0; }
)",
        0,
    );
}

// Containers held in members: a callee's contract through `&mut q.v`, a method of `p.v` behind `&mut p`;
// and the methods that change a vector or a string, each by its effect on the view.
fn container_proofs(b: &mut h::ExitBatch) {
    b.add(
        "containers held in members",
        M"(import std::spec::seq as *;
struct P {
    x: u32,
    v: Vector<u8>,
}
fn put(v: &mut Vector<u8>)
    requires v.len() < 100
    ensures v.view() == old(v.view()).push(1)
{
    v.push(1);
}
fn c(p: &mut P)
    requires p.v.len() < 100
    ensures p.v.view() == old(p.v.view()).push(1) && p.x == old(p.x)
{
    put(&mut p.v);
}
fn d() u32
    ensures |r| r == 2
{
    let mut q = P { x: 2, v: Vector::<u8>::new() };
    put(&mut q.v);
    assert q.v.view().len() == 1 by {};
    return q.x;
}
fn e(p: &mut P) u8
    requires p.v.len() == 0
    ensures |r| r == 6 && p.x == old(p.x)
{
    p.v.push(5);
    p.v.push(6);
    return p.v[1];
}
fn main() i32 {
    let mut p = P { x: 1, v: Vector::<u8>::new() };
    c(&mut p);
    let mut q = P { x: 0, v: Vector::<u8>::new() };
    return (p.x + d() + e(&mut q) as u32) as i32;
}
)",
        9,
    );
    b.add(
        "the methods that change a vector or a string",
        M"(import std::spec::seq as *;
fn t_set() u8
    ensures |r| r == 9
{
    let mut v = Vector::<u8>::new();
    v.push(1);
    v.push(2);
    v.set(1, 9);
    return v[1];
}
fn t_trunc() usize
    ensures |r| r == 1
{
    let mut v = Vector::<u8>::new();
    v.push(1);
    v.push(2);
    v.truncate(1);
    v.truncate(5);
    return v.len();
}
fn t_insert() u8
    ensures |r| r == 7
{
    let mut v = Vector::<u8>::new();
    v.push(1);
    v.push(2);
    v.insert(1, 7);
    assert v.len() == 3 by {};
    return v[1];
}
fn t_remove() u8
    ensures |r| r == 2
{
    let mut v = Vector::<u8>::new();
    v.push(1);
    v.push(2);
    let _ = v.remove(0);
    let _ = v.remove(5);
    assert v.len() == 1 by {};
    return v[0];
}
fn t_swap() u8
    ensures |r| r == 2
{
    let mut v = Vector::<u8>::new();
    v.push(1);
    v.push(2);
    v.swap(0, 1);
    return v[0];
}
fn t_extend() usize
    ensures |r| r == 4
{
    let mut v = Vector::<u8>::new();
    v.push(1);
    let mut w = Vector::<u8>::new();
    w.push(2);
    w.push(3);
    v.extend_copy(&w);
    v.extend_from_slice(&w[0..1]);
    v.reserve(10);
    return v.len();
}
fn t_same() usize
    ensures |r| r == 2
{
    let mut v = Vector::<u8>::new();
    v.push(3);
    v.push(1);
    v.reverse();
    v.dedup();
    return v.len() + (2 - v.len());
}
// A sort keeps the length; it may panic (an order that is not total).
fn t_sort() usize
    ensures |r| r == 2
    panics if true
{
    let mut v = Vector::<u8>::new();
    v.push(3);
    v.push(1);
    v.sort();
    return v.len();
}
fn t_str() u8
    ensures |r| r == 66
{
    let mut s = String::new();
    s.push_byte(65);
    s.push_byte(66);
    s.insert_byte(0, 64);
    s.set_byte(0, 1);
    let x = s.pop_byte();
    let y = s.remove_byte(0);
    assert y == 1 && s.len() == 1 by {};
    s.truncate(0);
    assert s.len() == 0 by {};
    return x;
}
fn t_resize() usize
    ensures |r| r == 4
{
    let mut v = Vector::<u8>::new();
    v.push(5);
    v.resize_default(4);
    let _ = v.swap_remove(9);
    return v.len();
}
fn main() i32 {
    return (t_set() as usize + t_trunc() + t_insert() as usize + t_remove() as usize + t_swap() as usize + t_extend() + t_same() + t_sort() + t_str() as usize + t_resize()) as i32;
}
)",
        99,
    );
}

// Views and the values a proof keeps: an `old` value that is not `Copy`, a range of a view or a vector, a `[]mut` parameter a call or a
// loop's writes through another cannot reach, a `[]mut` read as `[]T`, a drop beside a written view, a
// choice of equal booleans, a named constant's value.
fn view_proofs(b: &mut h::ExitBatch) {
    b.add(
        "ranges of a view and of a vector",
        M"(import std::spec::seq as *;
fn mid(v: []u8) u8
    requires v.len() == 4
    ensures |r| r == v.view()[1]
{
    let s = &v[1..4];
    return s[0];
}
fn tail_sum(v: &Vector<u8>) u32
    requires v.len() == 3
{
    let s = &v[1..=2];
    return s[0] as u32 + s[1] as u32;
}
fn main() i32 {
    let a: [u8; 4] = [1, 5, 2, 3];
    let mut v = Vector::<u8>::new();
    v.push(1);
    v.push(2);
    v.push(4);
    if v.len() != 3 {
        return 1;
    }
    return mid(&a[0..4]) as i32 + tail_sum(&v) as i32;
}
)",
        11,
    );
    b.add(
        "a named constant and a choice of equal booleans",
        M"(import std::spec::seq as *;
spec fn h(c: bool, a: Seq<u8>, n: int) Seq<u8>
    decreases n
{
    return if n <= 0 || n > a.len() { a } else { h(c, a, n - 1).push(a[n - 1]) };
}
lemma same_choice(c1: bool, c2: bool, a: Seq<u8>)
    requires c1 == c2
    ensures h(c1, a, 3) == h(c2, a, 3)
{}
const N: usize = 4;
fn at_most_four(k: usize) usize
    requires k <= 4
{
    return k;
}
fn total() usize {
    let mut s = 0usize;
    for k in 2..N + 1 {
        s += at_most_four(k);
    }
    return s;
}
fn main() i32 {
    return total() as i32;
}
)",
        9,
    );
    b.add(
        "old values that are not Copy",
        M"(import std::spec::seq as *;
struct P {
    x: u32,
    v: Vector<u8>,
}
fn c(p: &mut P)
    requires p.x < 100
    ensures p.x == old(*p).x + 1 && p.v.view() == old(*p).v.view()
{
    p.x += 1;
}
fn d(v: &mut Vector<u8>)
    requires v.len() < 100
    ensures v.view() == old(*v).view().push(3)
{
    v.push(3);
}
fn main() i32 {
    let mut p = P { x: 1, v: Vector::<u8>::new() };
    c(&mut p);
    let mut v = Vector::<u8>::new();
    d(&mut v);
    return (p.x as usize + v.len()) as i32;
}
)",
        3,
    );
    b.add(
        "a view a loop's writes through another parameter keep",
        M"(import std::spec::seq as *;
fn clear(a: []mut u8, b: []mut u8)
    requires a.len() == 3 && b.len() == 3
    ensures a.view()[2] == 0 && b.view()[1] == 5
{
    b[1] = 5;
    for i in 0usize..3
        invariant a.len() == 3 && b.len() == 3 && b.view()[1] == 5
        invariant i > 2 ==> a.view()[2] == 0
    {
        let mut v = Vector::<u8>::new();
        v.push(0);
        a[i] = v[0];
    }
}
fn main() i32 {
    let mut x: [u8; 3] = [1, 1, 1];
    let mut y: [u8; 3] = [0, 0, 0];
    clear(&mut x[0..3], &mut y[0..3]);
    return (x[0] + x[1] + x[2] + y[1]) as i32;
}
)",
        5,
    );
    b.add(
        "views a call or a drop cannot change",
        M"(import std::spec::seq as *;
fn set0(b: []mut u8)
    requires b.len() == 2
    ensures b.len() == 2 && b.view()[0] == 7
{
    b[0] = 7;
}
fn both(a: []mut u8, b: []mut u8)
    requires a.len() == 2 && b.len() == 2
    ensures a.view()[0] == 7 && b.view()[0] == 7
{
    set0(a);
    set0(b);
}
fn first(x: []u8) u8
    requires x.len() == 2
    ensures |r| r == x.view()[0]
{
    return x[0];
}
fn shared(a: []mut u8) u8
    requires a.len() == 2
    ensures |r| r == 9
{
    a[0] = 9;
    return first(a);
}
fn kept(a: []mut u8) u32
    requires a.len() == 2
    ensures |r| r == 3
{
    let mut v = Vector::<u8>::new();
    v.push(1);
    a[1] = 3;
    return a[1] as u32;
}
fn main() i32 {
    let mut x: [u8; 2] = [0, 0];
    let mut y: [u8; 2] = [0, 0];
    both(&mut x[0..2], &mut y[0..2]);
    let s = shared(&mut y[0..2]);
    return (x[0] + y[0] + s) as i32 + kept(&mut x[0..2]) as i32;
}
)",
        28,
    );
}

// `==>`, `forall` and `exists` (their instances, a witness, a nested one, a loop invariant), `old`
// through `&mut`, a ghost variable, and a signed index whose bounds check stays.
fn spec_syntax_proofs(b: &mut h::ExitBatch) {
    // A function whose body no proof follows states it as `@trusted` contracts: callers assume its `ensures`.
    b.add(
        "a trusted function's ensures",
        "@trusted\nfn three(a: u32) u32\n    ensures |r| r == 3\n{\n    return a;\n}\nfn main() i32 {\n    let x = three(3);\n    assert x == 3 by {};\n    return x as i32;\n}\n",
        3,
    );
    b.add(
        "quantifiers and implications",
        M"(fn get(xs: []u32, i: usize) u32
    requires i < xs.len()
    requires forall k in 0..xs.len() { xs[k] > 0 }
    ensures |r| r > 0
{
    return xs[i];
}
fn find(xs: []u32, v: u32) usize
    requires exists k in 0..xs.len() { xs[k] == v }
    ensures |r| r < xs.len() && xs[r] == v
{
    for i in 0..xs.len()
        invariant forall k in 0..i { xs[k] != v }
    {
        if xs[i] == v {
            return i;
        }
    }
    // No index is left: the loop's invariant and the requires exclude this end.
    return 0;
}
fn first_pos(xs: []u32) u32
    requires xs.len() > 0
    requires forall k in 0..xs.len() { xs[k] > 0 }
    ensures |r| exists k in 0..xs.len() { xs[k] == r }
{
    return xs[0];
}
fn zero(a: [u32; 4]) [u32; 4]
    ensures |r| forall k in 0..4 { r[k] == 0 }
{
    let mut r = a;
    for i in 0..4
        invariant forall k in 0..i { r[k] == 0 }
    {
        r[i] = 0;
    }
    return r;
}
fn imp(x: u32, y: u32) u32
    requires x > 10 ==> y > 5
    requires x > 10
    ensures |r| r > 5
{
    return y;
}
fn sorted3(xs: []u32) bool
    requires forall i in 0..xs.len() { forall j in 0..i { xs[j] <= xs[i] } }
    requires xs.len() >= 3
    ensures |r| r
{
    return xs[0] <= xs[2];
}
fn main() i32 {
    let a: [u32; 3] = [4, 5, 6];
    let z = zero([1, 2, 3, 4]);
    return (get(a, 1) + find(a, 6) as u32 + first_pos(a) + z[2] + imp(11, 6)) as i32 + sorted3(a) as i32;
}
)",
        18,
    );
    b.add(
        "old values through mutable references and a ghost counter",
        M"(struct Acc {
    n: u32,
}
extend Acc {
    fn add(self: &mut Acc, k: u32)
        requires self.n < 1000 && k < 1000
        ensures self.n == old(self.n) + k
    {
        self.n += k;
    }
}
fn bump(x: &mut u32)
    requires *x < 100
    ensures *x == old(*x) + 1
{
    *x += 1;
}
fn twice(x: &mut u32)
    requires *x < 50
    ensures *x == old(*x) + 2
{
    bump(x);
    bump(x);
}
fn count(xs: []u32) usize
    ensures |r| r == xs.len()
{
    ghost let mut seen: int = 0;
    let mut n: usize = 0;
    for i in 0..xs.len()
        invariant n == i
        invariant seen == i as int
    {
        n += 1;
        ghost seen = seen + 1;
    }
    return n;
}
fn main() i32 {
    let mut x: u32 = 5;
    twice(&mut x);
    let mut a = Acc { n: 1 };
    a.add(3);
    let v: [u32; 3] = [1, 2, 3];
    return (x + a.n) as i32 + count(v) as i32;
}
)",
        14,
    );
}

// std::spec::seq: `Seq` operations, the views of vectors, strings, slices and arrays and the methods
// that change them, extensionality, trusted and generic spec functions, and a spec function's reference.
fn seq_proofs(b: &mut h::ExitBatch) {
    b.add(
        "the views of vectors and arrays and the sequence operations",
        M"(import std::spec::seq as *;
fn add(v: &mut Vector<u32>, x: u32)
    requires v.len() as int < Vector::<u32>::max_len()
    ensures v.view() == old(v.view()).push(x)
    ensures v.len() as int == old(v.len()) as int + 1
{
    v.push(x);
}
fn set0(v: &mut Vector<u32>)
    requires v.len() > 0
    ensures v.view()[0] == 7
    ensures v.view().len() == old(v.view()).len()
{
    v[0] = 7;
}
fn shrink(v: &mut Vector<u32>)
    requires v.len() > 0
    ensures v.view() == old(v.view()).subrange(0, old(v.view()).len() - 1)
{
    let _ = v.pop();
}
fn build() Vector<u32>
    ensures |r| r.view() == Seq::<u32>::empty().push(1).push(2)
{
    let mut v = Vector::<u32>::new();
    v.push(1);
    v.push(2);
    return v;
}
fn third(v: &Vector<u32>) u32
    requires v.len() > 2
    ensures |r| r == v.view()[2]
{
    return v[2];
}
spec fn sum(s: Seq<u32>, n: nat) int
    requires n <= s.len()
    decreases n
{
    return if n == 0 {
        0
    } else {
        sum(s, n - 1) + s[n - 1] as int
    };
}
fn total(xs: []u32) u64
    requires xs.len() <= 1000
    ensures |r| r as int == sum(xs.view(), xs.len() as nat)
{
    let mut acc: u64 = 0;
    for i in 0..xs.len()
        invariant acc as int == sum(xs.view(), i as nat)
        invariant acc <= i as u64 * 4294967295
    {
        acc += xs[i];
    }
    return acc;
}
fn split(xs: []u32) bool
    requires xs.len() >= 2
    ensures |r| xs.view().subrange(0, 1).concat(xs.view().subrange(1, xs.view().len())) == xs.view()
    ensures |r| xs.view().take(1).len() == 1 && xs.view().skip(1)[0] == xs[1]
{
    return true;
}
fn main() i32 {
    let mut v = build();
    add(&mut v, 3);
    set0(&mut v);
    let t = third(&v);
    shrink(&mut v);
    let a: [u32; 3] = [1, 2, 3];
    let s: [u32; 2] = [4, 5];
    return (v[0] + v[1] + t) as i32 + total(a) as i32 + split(s) as i32;
}
)",
        19,
    );
    b.add(
        "the views of strings and mutable slices, ghost sequences and spec functions",
        M"(import std::spec::seq as *;
fn greet(s: &mut String)
    requires s.view().len() < 1000
    ensures s.view() == old(s.view()).concat("hi".view())
{
    s.push_str("hi");
}
fn put(s: &mut String)
    requires s.view().len() < 1000
    ensures s.view().len() == old(s.view()).len() + 3
{
    s.push('A');
    s.push('\u{e9}');
}
fn fill(xs: []mut u32)
    ensures forall k in 0..xs.len() { xs.view()[k as int] == 0 }
{
    for i in 0..xs.len()
        invariant forall k in 0..i { xs.view()[k as int] == 0 }
    {
        xs[i] = 0;
    }
}
@trusted
spec fn grows(x: int) int
    requires x >= 0
    ensures |r| r >= x;
lemma grows_pos(x: int)
    requires x >= 1
    ensures grows(x) >= 1
{
}
spec fn head(s: &Seq<u32>) &u32
    requires s.len() > 0
{
    return &s[0];
}
spec fn same<U>(x: U) U {
    return x;
}
fn first(xs: []u32) u32
    requires xs.len() > 0
    ensures |r| same(xs.view()) == xs.view() && same::<u32>(r) == xs[0]
{
    ghost let s: Seq<u32> = xs.view();
    assert *head(&s) == xs[0] by {};
    grows_pos(xs.len() as int);
    return xs[0];
}
fn main() i32 {
    let mut s = String::new();
    greet(&mut s);
    put(&mut s);
    let mut a: [u32; 3] = [1, 2, 3];
    fill(&mut a[0..3]);
    let b: [u32; 2] = [9, 8];
    return s.len() as i32 + a[1] as i32 + first(b) as i32;
}
)",
        14,
    );
    b.add(
        "the laws of finite maps",
        M"(import std::spec::dict as *;
lemma get_put(d: Dict<u32, u64>, k: u32, j: u32, v: u64)
    requires j != k && d.has(j)
    ensures d.insert(k, v).get(k) == v && d.insert(k, v).get(j) == d.get(j)
    ensures d.insert(k, v).has(j) && !d.remove(k).has(k) && !Dict::<u32, u64>::empty().has(k)
{}
lemma put_twice(d: Dict<u32, u64>, k: u32, j: u32, v: u64, w: u64)
    requires j != k
    ensures d.insert(k, v).insert(k, w) == d.insert(k, w)
    ensures d.insert(k, v).insert(j, w) == d.insert(j, w).insert(k, v)
{}
lemma put_remove(d: Dict<u32, u64>, k: u32, v: u64)
    requires !d.has(k)
    ensures d.insert(k, v).remove(k) == d
{}
@derive(Copy)
struct ModKey {
    v: u32,
}
extend ModKey as Eq {
    spec fn equiv(self: &ModKey, other: &ModKey) bool {
        return self.v % 10 == other.v % 10;
    }
    pub fn eq(self: &ModKey, other: &ModKey) bool {
        return self.v % 10 == other.v % 10;
    }
    lemma equiv_refl(a: &ModKey) {}
    lemma equiv_sym(a: &ModKey, b: &ModKey) {}
    lemma equiv_trans(a: &ModKey, b: &ModKey, c: &ModKey) {}
}
lemma equiv_keys_share_slot(d: Dict<ModKey, u64>, k1: ModKey, k2: ModKey, v: u64, w: u64)
    requires ModKey::equiv(&k1, &k2)
    ensures d.insert(k1, v).has(k2) && d.insert(k1, v).get(k2) == v
    ensures d.insert(k1, v).insert(k2, w) == d.insert(k1, w)
    ensures d.insert(k1, v).remove(k2) == d.remove(k1)
{}
fn main() i32 {
    return 3;
}
)",
        3,
    );
}

// Ghost code no build runs: spec functions and their definitions, lemmas by induction, `assert .. by`,
// `int` and `nat`, and std::spec.
fn ghost_proofs(b: &mut h::ExitBatch) {
    // A definition's variant result names its tag and payload; bits a mask or a constant fixes give a bit
    // count; a wide integer's `as` of a built-in integer is its low 64 bits; a loop of a function a task
    // reaches, cut into chunks, still runs as often as its trip count in a definition.
    b.add(
        "variant results, known bits, wide narrowing and a task's loop in ghost code",
        M"(import std::parallel::runtime as runtime;
const fn below(x: u8) Option<u8> {
    if x > 3 {
        return Some(x - 3);
    }
    return None;
}
lemma variant_value(x: u8)
    ensures below(x).is_none() == (x <= 3)
    ensures x <= 3 || below(x).unwrap() == x - 3
{}
lemma known_bits(x: u32)
    ensures (x & 0xFF | 0x100).leading_zeros() == 23 && (x | 1).trailing_zeros() == 0
    ensures (x << 4 | 8).trailing_zeros() == 3 && (x & 0xF0F0 | 0x0F0F).count_ones() >= 8
{}
lemma narrow(x: u64, y: u64)
    ensures (x as u128) as u64 == x && ((x as u128) << 64usize | y) as u64 == y
{}
const fn five(v: u64) u64 {
    let mut s: u64 = 0;
    for _ in 0..5 {
        s += 1;
    }
    return s + v - v;
}
lemma five_is(v: u64)
    requires v < 100
    ensures five(v) == 5
{}
fn work(x: u32) {
    let _ = five(x);
}
fn spawn_work() {
    launch || {
        work(3);
    };
    runtime::shutdown();
}
fn main(args: Vector<str>) i32 {
    // A task reaches `work`; none runs (wasm has one thread).
    if args.len() > 9 {
        spawn_work();
    }
    return below(45).unwrap() as i32;
}
)",
        42,
    );
    // A sequence's equality from a callee met no read of an array view's element (a read of the array's
    // member), two instances of one layout had two sizes, and a write to a header lost every member of the
    // larger struct around it.
    b.add(
        "array view reads after a callee's ensures, sizes of one layout, and a header write's frame",
        M"(import std::spec::seq as *;
struct E {
    bits: usize,
}
struct EG<A> {
    bits: usize,
}
struct L<K> {
    len: u16,
    keys: [K; 3],
}
struct I<K, A> {
    @ordered
    data: L<K>,
    edges: [EG<A>; 4],
}
struct IE {
    @ordered
    data: L<u32>,
    edges: [E; 4],
}
spec fn es(n: *mut L<u32>) Seq<E> {
    let v: []E = unsafe (*(n as *mut IE)).edges;
    return v.view();
}
spec fn eg<K>(n: *mut L<K>) Seq<EG<u8>> {
    let v: []EG<u8> = unsafe (*(n as *mut I<K, u8>)).edges;
    return v.view();
}
fn take(n: *mut L<u32>, i: usize) E
    requires i < 4
    ensures |r| r == old(es(n))[i as int]
    ensures es(n) == old(es(n)).update(i as int, E { bits: 0 })
{
    let e = unsafe (*(n as *mut IE)).edges[i];
    unsafe (*(n as *mut IE)).edges[i] = E { bits: 0 };
    return e;
}
fn put(n: *mut L<u32>, i: usize, e: E)
    requires i < 4
    ensures es(n) == old(es(n)).update(i as int, e)
{
    unsafe (*(n as *mut IE)).edges[i] = e;
}
fn set_len<K>(n: *mut L<K>, v: u16)
    ensures unsafe (*n).len == v
{
    unsafe (*n).len = v;
}
fn shift(n: *mut L<u32>, i: usize) u32
    requires i < 3
{
    let e = take(n, i);
    put(n, i + 1, e);
    assert es(n)[i as int] == (E { bits: 0 }) by {};
    return unsafe (*(n as *mut IE)).edges[i].bits as u32;
}
fn apart<K, A>(p: *mut L<K>, q: *mut L<K>)
    requires p != q && Global::owns(p as *mut void, sizeof(I<K, A>), alignof(I<K, A>))
    requires Global::owns(q as *mut void, sizeof(I<K, A>), alignof(I<K, A>))
{
    ghost let s0 = eg::<K>(q);
    set_len::<K>(p, 3);
    assert eg::<K>(q) == s0 by {};
}
fn main() i32 {
    let mut a = IE { data: L::<u32> { len: 0, keys: [0, 0, 0] }, edges: [E { bits: 5 }, E { bits: 6 }, E { bits: 7 }, E { bits: 8 }] };
    let p = &mut a.data as *mut L<u32>;
    return shift(p, 1) as i32 + a.edges[2].bits as i32;
}
)",
        6,
    );
    // Proof-only heap-framing, quantified-claim, and generic-spec regressions combined in one program.
    b.add(
        "quantified heap framing, restated index-dependent claims, spares, and generic spec arguments",
        M"(import std::spec::seq as *;
// Raw write frame over held blocks and call frame at a pointer a place holds.
struct N1 {
    a: i32,
    b: i32,
}
struct H1 {
    ghost ps: Seq<*mut N1>,
    ghost as_: Seq<i32>,
}
spec fn held1(p: *mut N1) bool {
    return Global::owns(p as *mut void, sizeof(N1), alignof(N1));
}
fn bump1(p: *mut N1)
    requires held1(p)
    ensures held1(p) && unsafe (*p).b == 1
{
    unsafe (*p).b = 1;
}
fn write_one(h: &mut H1, p: *mut N1, g: usize)
    requires (g as int) < h.ps.len() && h.as_.len() == h.ps.len() && p == h.ps[g as int]
    requires forall i in 0..h.ps.len() { held1(h.ps[i]) }
    requires forall i in 0..h.ps.len() { i == g as int || h.ps[i] != p }
    requires forall i in 0..h.ps.len() { unsafe (*h.ps[i]).a == h.as_[i] }
{
    unsafe (*p).a = 7;
    assert forall i in 0..h.ps.len() { i == g as int || unsafe (*h.ps[i]).a == h.as_[i] } by {};
}
fn call_one(ps: []*mut N1, g: usize, j: usize) i32
    requires g < ps.len && j < ps.len && g != j && ps[g] != ps[j]
    requires forall i in 0..ps.len { held1(ps[i]) }
    requires unsafe (*ps[j]).a == 5
{
    bump1(ps[g]);
    assert unsafe (*ps[j]).a == 5 by {};
    return unsafe (*ps[j]).a + unsafe (*ps[g]).b;
}

// Quantified fact over memory after a write elsewhere, at a point and for every index.
struct E2<A> {
    bits: usize,
}
struct L2 {
    len: u16,
    parent: *mut L2,
    edges: [E2<u8>; 4],
}
spec fn held2(p: *mut L2) bool {
    return Global::owns(p, sizeof(L2), alignof(L2));
}
spec fn em2(n: *mut L2, es: Seq<usize>) bool
    requires held2(n)
{
    let v: []E2<u8> = unsafe (*n).edges;
    return es.len() <= v.view().len() && forall e in 0..es.len() { v.view()[e].bits == es[e] };
}
spec fn nm2(n: *mut L2, h: int, par: *mut L2, es: Seq<usize>) bool {
    if h < 0 || !held2(n) {
        return false;
    }
    return unsafe (*n).parent == par && (h == 0 || em2(n, es));
}
spec fn body2(ns: Seq<*mut L2>, ess: Seq<Seq<usize>>, i: int) bool {
    if i < 0 || i >= ns.len() || i >= ess.len() {
        return false;
    }
    let n = ns[i];
    return nm2(n, 1, unsafe (*n).parent, ess[i]);
}
struct W2 {
    ghost ns: Seq<*mut L2>,
    ghost ess: Seq<Seq<usize>>,
}
fn setl2(c: *mut L2, x: u16)
    ensures unsafe (*c).len == x
{
    unsafe (*c).len = x;
}
fn one2(w: &W2, c: *mut L2, y: usize)
    requires (y as int) < w.ns.len() && held2(c) && c != w.ns[y as int]
    requires forall i in 0..w.ns.len() { body2(w.ns, w.ess, i) }
{
    setl2(c, 1);
    assert body2(w.ns, w.ess, y as int) by {};
}
fn every2(w: &W2, c: *mut L2, x: usize)
    requires (x as int) < w.ns.len() && c == w.ns[x as int]
    requires forall i in 0..w.ns.len() { i == x as int || w.ns[i] != c }
    requires forall i in 0..w.ns.len() { body2(w.ns, w.ess, i) }
{
    setl2(c, 1);
    assert forall i in 0..w.ns.len() { i == x as int || body2(w.ns, w.ess, i) } by {};
}

// Struct with a pointer member as a spec argument, and blocks a quantified claim lends and gives back.
struct L3 {
    len: u16,
    parent: *mut L3,
    keys: [u32; 3],
    ghost gi: int,
}
struct W3 {
    ghost ns: Seq<*mut L3>,
    ghost ls: Seq<int>,
}
spec fn hdr3(d: L3, n: int) bool {
    return (d.len as int) == n;
}
spec fn body3(w: &W3, i: int) bool {
    if i < 0 || i >= w.ns.len() || i >= w.ls.len() {
        return false;
    }
    let n = w.ns[i];
    return Global::owns(n, sizeof(L3), alignof(L3)) && unsafe (*n).gi == i && hdr3(unsafe *n, w.ls[i]);
}
fn one3(w: W3, y: usize)
    requires (y as int) < w.ns.len() && body3(&w, y as int)
{
    assert hdr3(unsafe *w.ns[y as int], w.ls[y as int]) by {};
}
fn keep3(w: W3)
    requires forall i in 0..w.ns.len() { body3(&w, i) }
    ensures forall i in 0..w.ns.len() { body3(&w, i) }
{}
fn setl3(c: *mut L3, x: u16)
    ensures unsafe (*c).len == x
{
    unsafe (*c).len = x;
}
fn others3(w: W3, c: *mut L3, x: usize)
    requires (x as int) < w.ns.len() && c == w.ns[x as int]
    requires forall i in 0..w.ns.len() { body3(&w, i) }
    ensures forall i in 0..w.ns.len() { i == x as int || body3(&w, i) }
{
    setl3(c, 1);
}

// Quantified claims of index-dependent sizes restated by a lemma.
pub struct M4 {
    ghost ns: Seq<*mut u64>,
    ghost vs: Seq<u64>,
    ghost hs: Seq<int>,
}
pub spec fn held4(m: &M4, i: int) bool {
    return 0 <= i && i < m.ns.len() && i < m.hs.len() && Global::owns(m.ns[i], if m.hs[i] == 0 { 8 } else { 16 }, 8);
}
pub spec fn p4(m: &M4, i: int) bool {
    return held4(m, i) && i < m.vs.len() && unsafe *m.ns[i] == m.vs[i];
}
pub spec fn q4(m: &M4, i: int) bool {
    return held4(m, i) && i < m.vs.len() && unsafe *m.ns[i] <= m.vs[i];
}
pub lemma weaken4(m: &M4)
    requires forall i in 0..m.ns.len() { p4(m, i) }
    ensures forall i in 0..m.ns.len() { q4(m, i) }
{
    assert forall i in 0..m.ns.len() { p4(m, i) && q4(m, i) } by {};
}

// Claim kept across a write to another block and a call that writes it.
pub struct S5 {
    x: u32,
}
pub spec fn val_ok5(p: *mut S5) bool {
    return Global::owns(p, sizeof(S5), alignof(S5)) && unsafe (*p).x == 1;
}
pub fn set5(q: *mut S5)
    requires Global::owns(q, sizeof(S5), alignof(S5))
    ensures Global::owns(q, sizeof(S5), alignof(S5))
{
    unsafe (*q).x = 2;
}
pub fn f5(p: *mut S5, q: *mut S5)
    requires val_ok5(p) && Global::owns(q, sizeof(S5), alignof(S5))
    ensures val_ok5(p) && Global::owns(q, sizeof(S5), alignof(S5))
{
    unsafe (*q).x = 2;
    assert val_ok5(p) by {};
    set5(q);
}

// Block beside a quantified claim, and one quantified claim from call to call.
struct L6 {
    len: u16,
    ghost gi: int,
}
struct W6 {
    ghost ns: Seq<*mut L6>,
}
spec fn ok6(w: &W6, i: int) bool {
    if i < 0 || i >= w.ns.len() {
        return false;
    }
    let n = w.ns[i];
    return Global::owns(n, sizeof(L6), alignof(L6)) && unsafe (*n).gi == i;
}
fn spare6(w: W6, pr: *mut L6)
    requires Global::owns(pr, sizeof(L6), alignof(L6)) && forall i in 0..w.ns.len() { w.ns[i] != pr }
    requires forall i in 0..w.ns.len() { ok6(&w, i) }
    ensures Global::owns(pr, sizeof(L6), alignof(L6)) && unsafe (*pr).gi == w.ns.len()
    ensures forall i in 0..w.ns.len() { ok6(&w, i) }
{
    ghost unsafe (*pr).gi = w.ns.len();
}
fn chain6(w: W6)
    requires forall i in 0..w.ns.len() { ok6(&w, i) }
    ensures forall i in 0..w.ns.len() { ok6(&w, i) }
{
    keep6(w);
    keep6(w);
}
fn keep6(w: W6)
    requires forall i in 0..w.ns.len() { ok6(&w, i) }
    ensures forall i in 0..w.ns.len() { ok6(&w, i) }
{}

// Spec function over a value of a type parameter.
spec fn grows<K>(s: Seq<K>, t: Seq<K>, k: K) bool {
    return t == s.push(k);
}
lemma grown<K>(s: Seq<K>, t: Seq<K>, k: K)
    requires grows::<K>(s, t, k)
    ensures t.len() == s.len() + 1
{}
lemma grown_twice<K>(s: Seq<K>, t: Seq<K>, k: K)
    requires grows::<K>(s, t, k)
    ensures t.len() == s.len() + 1
{
    grown::<K>(s, t, k);
}

fn main() i32 {
    return 6;
}
)",
        6,
    );
    // A load of a struct and of its first member at one pointer were two values: a write into the larger
    // struct lost the header. Two struct values compared whole met no fact of their members.
    b.add(
        "a header after a write into its larger struct, and views of struct elements",
        M"(import std::spec::seq as *;
struct L {
    len: u16,
    keys: [u32; 3],
}
struct E {
    bits: usize,
}
struct I {
    @ordered
    data: L,
    edges: [E; 4],
}
spec fn es(n: *mut L) Seq<E> {
    let v: []E = unsafe (*(n as *mut I)).edges;
    return v.view();
}
fn put(n: *mut L, i: usize, e: E)
    requires i < 4
    ensures unsafe (*n).len == old(unsafe (*n).len) && es(n) == old(es(n)).update(i as int, e)
{
    unsafe (*(n as *mut I)).edges[i] = e;
}
fn same(n: *mut L) bool
    ensures |r| r
{
    return unsafe (*n).len == unsafe (*(n as *mut I)).data.len;
}
lemma upd_of(s0: Seq<E>, w: Seq<E>, i: int, e: E)
    requires 0 <= i && i < s0.len() && w.len() == s0.len() && w[i] == e
    requires forall j in 0..s0.len() { j == i || w[j] == s0[j] }
    ensures w == s0.update(i, e)
{}
fn main() i32 {
    let mut a = I { data: L { len: 5, keys: [0, 0, 0] }, edges: [E { bits: 0 }, E { bits: 0 }, E { bits: 0 }, E { bits: 0 }] };
    let p = &mut a.data as *mut L;
    put(p, 2, E { bits: 9 });
    let one = if same(p) {
        1
    } else {
        0
    };
    return unsafe (*p).len as i32 + one;
}
)",
        6,
    );
    // The lemma call is a statement of the assert's own site: the build counted its blocks twice and the
    // inliner's size of `f` underflowed.
    b.add(
        "a lemma call inside an 'assert .. by' block",
        M"(lemma pos(x: u32)
    requires x > 0
    ensures x >= 1
{}
fn f(x: u32) u32
    requires x > 0
    ensures |r| r >= 1
{
    assert x >= 1 by {
        pos(x);
    };
    return x;
}
fn main() i32 {
    return f(3) as i32;
}
)",
        3,
    );
    b.add(
        "a spec function, a lemma by induction and a loop invariant over int",
        M"(spec fn sum_spec(xs: []u32, n: usize) int
    requires n <= xs.len()
    decreases n
{
    return if n == 0 {
        0
    } else {
        sum_spec(xs, n - 1) + xs[n - 1] as int
    };
}
lemma sum_bound(xs: []u32, n: usize)
    requires n <= xs.len()
    ensures sum_spec(xs, n) <= n as int * 4294967295
    decreases n
{
    if n > 0 {
        sum_bound(xs, n - 1);
    }
}
fn sum(xs: []u32) u64
    requires xs.len() <= 1000
    ensures |r| r as int == sum_spec(xs, xs.len())
{
    let mut acc: u64 = 0;
    for i in 0..xs.len()
        invariant acc as int == sum_spec(xs, i)
    {
        sum_bound(xs, i + 1);
        acc += xs[i];
    }
    return acc;
}
fn main() i32 {
    let v: [u32; 3] = [4, 5, 6];
    return sum(v) as i32;
}
)",
        15,
    );
    b.add(
        "assert by, calls over constants and nat",
        M"(spec fn pow2(n: nat) nat
    decreases n
{
    return if n == 0 {
        1
    } else {
        2 * pow2(n - 1)
    };
}
spec fn pred(n: nat) nat
    requires n > 0
{
    return n - 1;
}
lemma pred_less(n: nat)
    requires n > 0
    ensures pred(n) < n
{
}
fn halve(x: u32) u32
    ensures |r| r as int * 2 <= x as int
{
    assert pow2(5) == 32 by {};
    pred_less(x as nat + 1);
    return x / 2;
}
fn main() i32 {
    return halve(9) as i32;
}
)",
        4,
    );
    b.add(
        "std::spec from a function",
        M"(import std::spec::arith as *;
fn mulmod(a: u32, b: u32, m: u32) u32
    requires m > 0
    ensures |r| r as int == a as int * (b as int) % (m as int)
{
    mod_mul(a as int, b as int, m as int);
    return (a as u64 * b as u64 % m as u64) as u32;
}
fn shifted(x: u32) u64
    ensures |r| r as int == x as int * pow2(8)
{
    return x as u64 << 8;
}
fn main() i32 {
    return mulmod(3, 5, 7) as i32 + (shifted(1) >> 4) as i32;
}
)",
        17,
    );
}

@test
fn prover_generic_iface_and_inliner_contracts() {
    let ok_src = M"(import std::math::scalar as *;
import std::math::vec as *;
import std::math::common as *;
import std::math::integer as *;
import std::simd as *;

// Blanket conformance spec fn dispatch, pure const fn generic arg determinism,
// mut_self_const_iface local-only footprint, and bind_params return-type unification.
const fn double_u32<G: Gen<u32>>(x: G) G
    ensures |r| forall i in 0..G::gen_len() { r.gen_at(i) == x.gen_at(i).wrapping_add(x.gen_at(i)) }
    panics if false
{
    let mut r = x;
    for i in 0..G::len()
        invariant forall k in 0..i { r.gen_at(k) == x.gen_at(k).wrapping_add(x.gen_at(k)) }
    {
        let a = x.at(i);
        r.put(i, a.wrapping_add(a));
    }
    return r;
}

// Re-lowered generic callee with panics if false + symbolic-N SIMD return local.
@always_inline
const fn generic_inlined_simd_xor<const N: usize>(a: Simd<u32, N>, b: Simd<u32, N>) Simd<u32, N>
    ensures |r| forall i in 0..N { r[i] == (a[i] ^ b[i]) }
    panics if false
{
    return a ^ b;
}

@always_inline
const fn generic_inlined_simd_abs<const N: usize>(a: Simd<f32, N>) Simd<f32, N>
    ensures |r| forall i in 0..N { r[i].to_bits() == a[i].abs().to_bits() }
    panics if false
{
    return a.abs();
}

// Pure const fn interface conformance unfolding in contract clauses.
const fn unit_clamped_f32(x: f32) f32
    requires !x.is_nan()
    ensures |r| 0.0f32 <= r && r <= 1.0f32
    panics if false
{
    clamp_unit_f32_range(x);
    return clamp_unit(x);
}

const fn step_zero_or_one(edge: f32, x: f32) f32
    ensures |r| r == 0.0f32 || r == 1.0f32
    panics if false
{
    step_f32_range(edge, x);
    return step(edge, x);
}

fn main() i32 {
    let d1 = double_u32(7u32);
    let d2 = double_u32(Vec::<u32, 2>::new(3u32, 5u32));
    let (s, c) = uadd_carry(0xFFFF_FFFFu32, 2u32);
    let v = generic_inlined_simd_xor::<4>(u32x4::splat(10u32), u32x4::splat(20u32));
    let vf = generic_inlined_simd_abs::<4>(f32x4::splat(-3.5f32));
    let cl = unit_clamped_f32(2.5f32);
    let st = step_zero_or_one(1.0f32, 0.5f32);
    if d1 != 14u32 || d2.e[0] != 6u32 || d2.e[1] != 10u32 || s != 1u32 || c != 1u32 || v[0] != 30u32 || vf[0] != 3.5f32 || cl != 1.0f32 || st != 0.0f32 {
        return 1;
    }
    return 0;
}
)";
    h::expect_exit(
        "blanket spec fn, local mut iface, return-type unification, and generic SIMD inline verify and run",
        ok_src,
        0,
    );
}

// `@refines(target)` binds scalar, branchless, SIMD, and generic variants to one canonical `spec fn`
// or contracted function, forwarding contracts and proved facts to callers and rejecting drift or
// invalid targets.
@test
fn refines_shared_contracts_and_specs() {
    let ok_src = M"(import std::simd as *;

spec fn abs_spec(x: i32) i32
    requires x > i32::MIN
{
    if x < 0 {
        return -x;
    }
    return x;
}

@refines(abs_spec)
fn abs_branchless(x: i32) i32 {
    let mask = x >> 31;
    return (x ^ mask) - mask;
}

// Caller relies solely on `@refines(abs_spec)` to prove its own `ensures`.
fn caller_positive_abs(x: i32) i32
    requires x > 0
    ensures |r| r == x
{
    return abs_branchless(x);
}

spec fn simd_add_spec(a: i32x4, b: i32x4) i32x4
    requires forall i in 0..4 { a[i] >= -1000 && a[i] <= 1000 && b[i] >= -1000 && b[i] <= 1000 }
{
    return a + b;
}

@refines(simd_add_spec)
fn simd_add_variant(a: i32x4, b: i32x4) i32x4 {
    return b + a;
}

fn scale_canon(x: u32) u32
    requires x <= 1000
    ensures |r| r == x * 2
{
    return x * 2;
}

@refines(scale_canon)
fn scale_shift(x: u32) u32 {
    return x << 1;
}

@refines(scale_canon)
fn scale_stronger(x: u32) u32
    requires x <= 2000
    ensures |r| r == x * 2 && r <= 4000
{
    return x + x;
}

spec fn id_spec<T: Copy>(x: T) T {
    return x;
}

@refines(id_spec)
fn id_fast<T: Copy>(x: T) T {
    let y = x;
    return y;
}

// Variant inherits `requires a.len() == b.len()` from canonical scalar fn without repeating it.
fn sum_pair_canon(a: []i32, b: []i32) i32
    requires a.len() == b.len() && a.len() <= 16
    requires forall i in 0..a.len() { a[i] >= -100 && a[i] <= 100 && b[i] >= -100 && b[i] <= 100 }
    ensures |r| r >= -3200 && r <= 3200
{
    let mut acc: i32 = 0;
    for i in 0..a.len()
        invariant acc >= -(i as i32) * 200 && acc <= (i as i32) * 200
    {
        acc = acc + a[i] + b[i];
    }
    return acc;
}

@refines(sum_pair_canon)
fn sum_pair_variant(a: []i32, b: []i32) i32 {
    let mut acc: i32 = 0;
    for i in 0..a.len()
        invariant acc >= -(i as i32) * 200 && acc <= (i as i32) * 200
    {
        acc = acc + (b[i] + a[i]);
    }
    return acc;
}

fn main() i32 {
    if abs_branchless(-42) != 42 || abs_branchless(0) != 0 || caller_positive_abs(17) != 17 {
        return 1;
    }
    let v = simd_add_variant(i32x4::from_array([1, 2, 3, 4]), i32x4::from_array([10, 20, 30, 40]));
    if v[0] != 11 || v[3] != 44 {
        return 2;
    }
    if scale_shift(25) != 50 || scale_stronger(1500) != 3000 || id_fast::<u32>(99) != 99 {
        return 3;
    }
    let xs: [i32; 4] = [1, 2, 3, 4];
    let ys: [i32; 4] = [10, 20, 30, 40];
    if sum_pair_variant(&xs[0..4], &ys[0..4]) != 110 {
        return 4;
    }
    return 0;
}
)";
    h::expect_exit("valid @refines scalar, SIMD, generic, and caller-spec cases prove and run", ok_src, 0);

    // Cross-module `@refines(spec_mod::twice_spec)` + formatter round-trip.
    let p = cli::proj_new();
    p.mkfile("spec_mod.spc", M"(pub spec fn twice_spec(x: u32) u32
    requires x < 10000
{
    return x + x;
}
)");
    let main_src = M"(import spec_mod;

@refines(spec_mod::twice_spec)
fn twice_fast(x: u32) u32 {
    return x << 1;
}

fn main() i32 {
    if twice_fast(123) != 246 {
        return 1;
    }
    return 0;
}
)";
    p.mkfile("main.spc", main_src);
    let r = p.native_build("", "main.spc");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "cross-module @refines builds");
    assert_eq(p.run_bin(), 0);
    if !cli::on_wasm() {
        let fchk = cli::superc_in(p.dir(), "fmt --check main.spc");
        if !fchk.ok() {
            fchk.show();
        }
        assert(fchk.ok(), "super-c fmt preserves @refines(mod::fn)");
    }
    p.free();

    // Negative cases: proof failure, stronger requires, signature mismatch, uncontracted target,
    // self/cycle, forbidden owner, and caller violating inherited requires.
    let mut bad = cli::Batch::new("", "");
    bad.add(
        "wrong return value fails @refines(spec_fn)",
        M"(spec fn inc_spec(x: u32) u32 requires x < 100 { return x + 1; }
@refines(inc_spec)
fn inc_bad(x: u32) u32 { return x + 2; }
fn main() i32 { return inc_bad(1) as i32; }
)",
        "cannot prove that the return value matches 'inc_spec'",
    );
    bad.add(
        "wrong return value fails @refines(canon_fn)",
        M"(fn canon(x: u32) u32 requires x < 100 ensures |r| r == x + 1 { return x + 1; }
@refines(canon)
fn bad_impl(x: u32) u32 { return x + 2; }
fn main() i32 { return bad_impl(1) as i32; }
)",
        "cannot prove the refined function's 'ensures' at this return",
    );
    bad.add(
        "stronger requires fails @refines",
        M"(fn canon(x: u32) u32 requires x < 100 ensures |r| r == x { return x; }
@refines(canon)
fn too_strict(x: u32) u32 requires x < 50 { return x; }
fn main() i32 { return too_strict(1) as i32; }
)",
        "cannot prove this 'requires' from the refined function's 'requires'",
    );
    bad.add(
        "signature mismatch in @refines",
        M"(spec fn s(x: u32) u32 { return x; }
@refines(s)
fn wrong_sig(x: u64) u64 { return x; }
fn main() i32 { return wrong_sig(1) as i32; }
)",
        "signature does not match the '@refines' target",
    );
    bad.add(
        "uncontracted non-spec target in @refines",
        M"(fn plain(x: u32) u32 { return x; }
@refines(plain)
fn f(x: u32) u32 { return x; }
fn main() i32 { return f(1) as i32; }
)",
        "'@refines' target must be a 'spec fn' with a body or a function with contracts",
    );
    bad.add(
        "self-refinement rejected",
        M"(@refines(f)
fn f(x: u32) u32 requires x < 10 { return x; }
fn main() i32 { return f(1) as i32; }
)",
        "a function cannot refine itself",
    );
    bad.add(
        "cyclic @refines rejected",
        M"(@refines(b)
fn a(x: u32) u32 requires x < 10 { return x; }
@refines(a)
fn b(x: u32) u32 requires x < 10 { return x; }
fn main() i32 { return a(1) as i32; }
)",
        "cyclic '@refines' chain",
    );
    bad.add(
        "@refines on spec fn rejected",
        M"(spec fn s(x: u32) u32 { return x; }
@refines(s)
spec fn t(x: u32) u32 { return x; }
fn main() i32 { return 0; }
)",
        "may only be applied to a function with a body, not a spec function or a lemma",
    );
    bad.add(
        "@refines on conformance method rejected",
        M"(interface I { fn m(self: &Self) u32; }
struct S { v: u32 }
spec fn s(x: &S) u32 { return x.v; }
extend S as I {
    @refines(s)
    fn m(self: &Self) u32 { return self.v; }
}
fn main() i32 { let x = S { v: 0 }; return x.m() as i32; }
)",
        "a conformance or interface method cannot use '@refines'",
    );
    bad.add(
        "caller violating inherited requires of @refines",
        M"(spec fn bound_spec(x: u32) u32 requires x < 10 { return x + 1; }
@refines(bound_spec)
fn bound_impl(x: u32) u32 { return x + 1; }
fn main() i32 { return bound_impl(20) as i32; }
)",
        "cannot prove the 'requires' of 'bound_impl' at this call",
    );
    h::expect_build_errs(bad);
}

// End-to-end proved-fact forwarding: cross-module, generic, nested, and remainder struct invariants,
// cast-peeled `owns`/`owns_array` disjointness, and soundness regression ensuring `||` invariants are
// never misread as `&&` conjuncts under release optimization.
@test
fn proved_facts_struct_inv_and_owns_noalias() {
    let p = cli::proj_new();
    p.mkfile(
        "inv_mod.spc",
        M"(pub struct CrossInv
    invariant self.len >= 4 && self.len % 4 == 0
{
    pub(read) len: usize,
}

extend CrossInv {
    pub fn new(len: usize) CrossInv
        requires len >= 4 && len % 4 == 0
    {
        return CrossInv { len: len };
    }
}
)",
    );
    p.mkfile(
        "main.spc",
        M"(import inv_mod;

struct Inner {
    n: usize,
}

struct Outer
    invariant self.inner.n >= 8 && self.inner.n <= 64
{
    inner: Inner,
}

struct GenBox<T>
    invariant self.len >= 4 && (self.len & 3) == 0
{
    val: T,
    len: usize,
}

// Disjunctive invariant: must NOT assume `self.a == 0` when `self.b == 0`.
struct OrPair
    invariant self.a == 0 || self.b == 0
{
    a: i32,
    b: i32,
}

@noinline
fn check_or_pair(p: &OrPair) i32 {
    if p.a == 0 {
        return 1;
    }
    return 0;
}

@noinline
fn read_all(c: &inv_mod::CrossInv, o: &Outer, g: &GenBox<i32>) usize {
    return c.len + o.inner.n + g.len;
}

@noinline
fn disjoint_writes(a: *mut i32, b: *mut i32) i32
    requires a != null && Global::owns(a, 4, 4)
    requires b != null && Global::owns(b, 4, 4)
    ensures Global::owns(a, 4, 4) && Global::owns(b, 4, 4)
{
    unsafe {
        *a = 10;
        *b = 20;
        return *a + *b;
    }
}

fn main() i32 {
    let c = inv_mod::CrossInv::new(12);
    let o = Outer { inner: Inner { n: 16 } };
    let g = GenBox::<i32> { val: 1, len: 8 };
    if read_all(&c, &o, &g) != 36 {
        return 1;
    }
    let pair = OrPair { a: 7, b: 0 };
    if check_or_pair(&pair) != 0 {
        return 2;
    }
    let pa = unsafe Global {}.alloc(4, 4) as *mut i32;
    let pb = unsafe Global {}.alloc(4, 4) as *mut i32;
    if pa == null || pb == null {
        return 4;
    }
    let sum = disjoint_writes(pa, pb);
    unsafe Global {}.dealloc(pa, 4, 4);
    unsafe Global {}.dealloc(pb, 4, 4);
    if sum != 30 {
        return 3;
    }
    return 0;
}
)",
    );
    let r = p.native_build("--profile=release", "main.spc");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "cross-module/generic/nested/or invariants and owns_noalias build under --release");
    assert_eq(p.run_bin(), 0);
    p.free();
}

@test
fn peano_and_deep_dag_proofs() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(spec fn padd(a: nat, b: nat) nat
    decreases a
{
    return if a == 0 { b } else { 1 + padd(a - 1, b) };
}

spec fn pmul(a: nat, b: nat) nat
    decreases a
{
    return if a == 0 { 0 } else { padd(b, pmul(a - 1, b)) };
}

lemma padd_zero(a: nat)
    ensures padd(a, 0) == a
    decreases a
{
    if a > 0 { padd_zero(a - 1); }
}

lemma padd_succ(a: nat, b: nat)
    ensures 1 + padd(a, b) == padd(a, 1 + b)
    decreases a
{
    if a > 0 { padd_succ(a - 1, b); }
}

lemma padd_comm(a: nat, b: nat)
    ensures padd(a, b) == padd(b, a)
    decreases a
{
    if a == 0 {
        padd_zero(b);
    } else {
        padd_succ(b, a - 1);
        padd_comm(a - 1, b);
    }
}

lemma padd_assoc(a: nat, b: nat, c: nat)
    ensures padd(padd(a, b), c) == padd(a, padd(b, c))
    decreases a
{
    if a > 0 { padd_assoc(a - 1, b, c); }
}

lemma pmul_zero(a: nat)
    ensures pmul(a, 0) == 0
    decreases a
{
    if a > 0 { pmul_zero(a - 1); }
}

lemma pmul_succ(a: nat, b: nat)
    ensures padd(a, pmul(a, b)) == pmul(a, 1 + b)
    decreases a
{
    if a > 0 {
        pmul_succ(a - 1, b);
        padd_assoc(a - 1, b, pmul(a - 1, b));
        padd_comm(a - 1, b);
        padd_assoc(b, a - 1, pmul(a - 1, b));
    }
}

lemma pmul_comm(a: nat, b: nat)
    ensures pmul(a, b) == pmul(b, a)
    decreases a
{
    if a == 0 {
        pmul_zero(b);
    } else {
        pmul_succ(b, a - 1);
        pmul_comm(a - 1, b);
    }
}

spec fn pair_sum(a: int, b: int) int { return a + b; }
spec fn f0(x: int) int { return x; }
spec fn f1(x: int) int { return pair_sum(f0(x), f0(x)); }
spec fn f2(x: int) int { return pair_sum(f1(x), f1(x)); }
spec fn f3(x: int) int { return pair_sum(f2(x), f2(x)); }
spec fn f4(x: int) int { return pair_sum(f3(x), f3(x)); }
spec fn f5(x: int) int { return pair_sum(f4(x), f4(x)); }
spec fn f6(x: int) int { return pair_sum(f5(x), f5(x)); }
spec fn f7(x: int) int { return pair_sum(f6(x), f6(x)); }
spec fn f8(x: int) int { return pair_sum(f7(x), f7(x)); }
spec fn f9(x: int) int { return pair_sum(f8(x), f8(x)); }
spec fn f10(x: int) int { return pair_sum(f9(x), f9(x)); }
spec fn f11(x: int) int { return pair_sum(f10(x), f10(x)); }
spec fn f12(x: int) int { return pair_sum(f11(x), f11(x)); }
spec fn f13(x: int) int { return pair_sum(f12(x), f12(x)); }
spec fn f14(x: int) int { return pair_sum(f13(x), f13(x)); }
spec fn f15(x: int) int { return pair_sum(f14(x), f14(x)); }
spec fn f16(x: int) int { return pair_sum(f15(x), f15(x)); }
spec fn f17(x: int) int { return pair_sum(f16(x), f16(x)); }
spec fn f18(x: int) int { return pair_sum(f17(x), f17(x)); }
spec fn f19(x: int) int { return pair_sum(f18(x), f18(x)); }
spec fn f20(x: int) int { return pair_sum(f19(x), f19(x)); }

lemma dag12(x: int) ensures f12(x) == 4096 * x {}
lemma dag20(x: int) ensures f20(x) == 1048576 * x {}

fn main() i32 { return 0; }
)",
    );
    let r = p.compile("main.spc");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "Peano induction lemmas and deep DAG specs (f12, f20) prove");
    p.free();
}

@test
fn syntactic_descend_and_pure_lemma_soundness() {
    // Positive cases: x - k under x >= k, nat x - 1 under x > 0, Seq skip/take descent,
    // and enum structural size descent, plus consecutive pure math lemmas.
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::spec::seq as *;

enum Step {
    Done,
    More(u32),
}

spec fn steps_left(s: Step) nat {
    return switch s {
        Step::Done => 0,
        Step::More(k) => 1 + (k as nat),
    };
}

lemma sum_step2(n: int)
    requires n >= 0
    ensures n >= 0
    decreases n
{
    if n >= 2 {
        sum_step2(n - 2);
    }
}

lemma nat_dec(n: nat)
    ensures n >= 0
    decreases n
{
    if n > 0 {
        nat_dec(n - 1);
    }
}

lemma seq_skip_dec(s: Seq<int>)
    ensures s.len() >= 0
    decreases s.len()
{
    if s.len() > 0 {
        seq_skip_dec(s.skip(1));
    }
}

lemma seq_take_dec(s: Seq<int>)
    ensures s.len() >= 0
    decreases s.len()
{
    if s.len() > 0 {
        seq_take_dec(s.take(s.len() - 1));
    }
}

lemma step_dec(s: Step)
    ensures steps_left(s) >= 0
    decreases steps_left(s)
{
    switch s {
        Step::Done => {},
        Step::More(k) => {
            if k > 0 {
                step_dec(Step::More(k - 1));
            } else {
                step_dec(Step::Done);
            }
        },
    }
}

lemma pure_a(x: int, y: int)
    requires x >= 0 && y >= 0
    ensures x + y >= 0
{}

lemma pure_b(x: int)
    requires x >= 5
    ensures x >= 1
{}

fn main() i32 { return 0; }
)",
    );
    let r = p.compile("main.spc");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "valid structural descent patterns and pure math lemmas prove");
    p.free();

    // Negative soundness cases: every invalid descent must be rejected.
    let mut b = cli::Batch::new("", "");
    b.add(
        "step 2 under n >= 1 can violate n - 2 >= 0",
        "lemma bad_step(n: int) requires n >= 0 decreases n { if n >= 1 { bad_step(n - 2); } }\nfn main() i32 { return 0; }\n",
        "cannot prove",
    );
    b.add(
        "skip(0) does not strictly decrease Seq length",
        "import std::spec::seq as *;\nlemma bad_skip0(s: Seq<int>) decreases s.len() { if s.len() > 0 { bad_skip0(s.skip(0)); } }\nfn main() i32 { return 0; }\n",
        "cannot prove that the 'decreases' measure decreases at this call",
    );
    b.add(
        "take(s.len()) does not strictly decrease Seq length",
        "import std::spec::seq as *;\nlemma bad_take_same(s: Seq<int>) decreases s.len() { if s.len() > 0 { bad_take_same(s.take(s.len())); } }\nfn main() i32 { return 0; }\n",
        "cannot prove that the 'decreases' measure decreases at this call",
    );
    h::expect_build_errs(b);
}

// Explicit equational/relational `calc` blocks (`by unfold(...)`, `by rewrite(...)`, `by { ... }`,
// bare steps), contextual identifier compatibility, formatter round-trip, and negative soundness checks.
@test
fn calc_rewrite_and_unfold_soundness() {
    let p = cli::proj_new();
    let src = M"(spec fn padd(a: nat, b: nat) nat
    decreases a
{
    return if a == 0 { b } else { 1 + padd(a - 1, b) };
}

lemma padd_zero(a: nat)
    ensures padd(a, 0) == a
    decreases a
{
    if a == 0 {
        calc {
            padd(0, 0)
            == 0 by unfold(padd);
        }
    } else {
        calc {
            padd(a, 0)
            == 1 + padd(a - 1, 0) by unfold(padd);
            == 1 + (a - 1) by rewrite(padd_zero(a - 1));
            == a;
        }
    }
}

lemma padd_succ(a: nat, b: nat)
    ensures 1 + padd(a, b) == padd(a, 1 + b)
    decreases a
{
    if a == 0 {
        calc {
            1 + padd(0, b)
            == 1 + b by unfold(padd);
            == padd(0, 1 + b) by unfold(padd);
        }
    } else {
        calc {
            1 + padd(a, b)
            == 1 + (1 + padd(a - 1, b)) by unfold(padd);
            == 1 + padd(a - 1, 1 + b) by rewrite(padd_succ(a - 1, b));
            == padd(a, 1 + b) by unfold(padd);
        }
    }
}

lemma padd_comm(a: nat, b: nat)
    ensures padd(a, b) == padd(b, a)
    decreases a
{
    if a == 0 {
        calc {
            padd(0, b)
            == b by unfold(padd);
            == padd(b, 0) by rewrite(padd_zero(b));
        }
    } else {
        calc {
            padd(a, b)
            == 1 + padd(a - 1, b) by unfold(padd);
            == 1 + padd(b, a - 1) by rewrite(padd_comm(a - 1, b));
            == padd(b, a) by rewrite(padd_succ(b, a - 1));
        }
    }
}

lemma ineq_chain(x: int, y: int, z: int)
    requires x <= y && y < z
    ensures x < z + 1
{
    calc {
        x
        <= y by {};
        < z;
        <= z + 1;
    }
}

lemma desc_chain(x: int, y: int, z: int)
    requires x >= y && y > z
    ensures x > z - 1
{
    calc {
        x
        >= y;
        > z;
        >= z - 1;
    }
}

fn runtime_calc_and_contextual_names(x: i32) i32
    requires x >= 0 && x < 100
    ensures |r| r == x + 2
{
    let calc: i32 = x + 1;
    let unfold: i32 = 1;
    let rewrite: i32 = calc + unfold;
    calc {
        rewrite as int
        == calc as int + 1;
        == x as int + 2;
    }
    assert rewrite == x + 2 by {
        calc {
            rewrite as int
            == x as int + 2;
        }
    };
    return rewrite;
}

fn main() i32 {
    return runtime_calc_and_contextual_names(5) - 7;
}
)";
    p.mkfile("main.spc", src);
    let r = p.native_build("", "main.spc");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "valid calc blocks with unfold, rewrite, inequalities, and contextual names prove");
    assert_eq(p.run_bin(), 0);

    // Formatter round-trip idempotence on `calc`.
    if !cli::on_wasm() {
        let f1 = cli::superc_in(p.dir(), "fmt main.spc");
        assert(f1.ok(), "fmt succeeds on file with calc blocks");
        let f2 = cli::superc_in(p.dir(), "fmt --check main.spc");
        assert(f2.ok(), "fmt --check is idempotent on calc blocks");
        let r2 = p.native_build("", "main.spc");
        assert(r2.ok(), "formatted file with calc blocks still compiles and proves");
    }
    p.free();

    // Negative soundness and typecheck rejections.
    let mut b = cli::Batch::new("", "");
    b.add(
        "false calc equality step is rejected",
        "lemma bad_eq(x: int) ensures x == x + 1 { calc { x == x + 1; } }\nfn main() i32 { return 0; }\n",
        "cannot prove",
    );
    b.add(
        "calc step whose rewrite does not prove RHS is rejected",
        "lemma id_lem(x: int) ensures x == x {}\nlemma bad_rw(x: int, y: int) ensures x == y { calc { x == y by rewrite(id_lem(x)); } }\nfn main() i32 { return 0; }\n",
        "cannot prove",
    );
    b.add(
        "mixed ascending and descending calc operators are rejected",
        "lemma bad_mix(x: int, y: int) requires x <= y { calc { x <= y; >= x; } }\nfn main() i32 { return 0; }\n",
        "cannot mix",
    );
    b.add(
        "by unfold on a non-spec function is rejected",
        "fn rt_f(x: i64) i64 { return x; }\nlemma bad_unfold(x: int) { calc { x == x by unfold(rt_f); } }\nfn main() i32 { return 0; }\n",
        "'unfold' in a 'calc' step requires a 'spec fn'",
    );
    b.add(
        "by unfold on an opaque spec fn does not reveal its body in a regular fn",
        "@opaque\nspec fn secret(x: int) int { return x + 1; }\nfn leak(x: i32) ensures secret(x as int) == x as int + 1 { calc { secret(x as int) == x as int + 1 by unfold(secret); } }\nfn main() i32 { return 0; }\n",
        "cannot prove",
    );
    h::expect_build_errs(b);
}

// `calc` bounded polynomial ring normalizer (`Z[vars]`) and sound bitvector fast paths
// (shift composition, unit shift cancellation, disjoint-bit OR, shift distribution) plus
// negative soundness tests for wrapping arithmetic, signed shifts, and missing guards.
@test
fn calc_poly_and_bv_fast_paths_soundness() {
    let p = cli::proj_new();
    let src = M"(lemma poly_ring_identities(n: int, p: int, e: int, a: int, b: int, q2: int, r2: int, x0: int, x1: int, y0: int, y1: int)
    ensures n * (p + e) == n * p + n * e
    ensures a * (q2 * b + r2) == q2 * (a * b) + r2 * a
    ensures (x1 * 1000000000000 + x0) * (y1 * 1000000000000 + y0) == x1 * y1 * 1000000000000000000000000 + (x1 * y0 + x0 * y1) * 1000000000000 + x0 * y0
{
    calc {
        n * (p + e)
        == n * p + n * e;
    }
    calc {
        a * (q2 * b + r2)
        == q2 * (a * b) + r2 * a;
    }
    calc {
        (x1 * 1000000000000 + x0) * (y1 * 1000000000000 + y0)
        == x1 * y1 * 1000000000000000000000000 + (x1 * y0 + x0 * y1) * 1000000000000 + x0 * y0;
    }
}

lemma poly_eclass_and_ineq(t: int, k: int, d: int, p: int, a: int, b: int, c: int, q: int)
    requires p == t * k && a >= 0 && c >= 0 && d > 0
    ensures t * (k - d) == p - t * d
    ensures a * b <= a * (b + c)
    ensures q * d < (q + 1) * d
{
    calc {
        t * (k - d)
        == t * k - t * d;
        == p - t * d;
    }
    calc {
        a * b
        <= a * (b + c);
    }
    calc {
        q * d
        < (q + 1) * d;
    }
}

lemma bv_shift_and_or_identities(x: u64, sx: i64, q: u128, a: u64, b: u64, sa: i64, sb: i64, i: usize, u: u64, v: u64)
    requires a < 64 && b < 64 && a + b < 64 && sa >= 0 && sa < 64 && sb >= 0 && sb < 64 && sa + sb < 64 && i < 127 && (u & v) == 0
    ensures x << a << b == x << a + b
    ensures x >> a >> b == x >> a + b
    ensures sx >> sa >> sb == sx >> sa + sb
    ensures 1u128 << i >> i == 1
    ensures (q | 1u128 << i) >> i == (q >> i | 1)
    ensures (q >> i | 1) << i == (q >> i << i | 1u128 << i)
    ensures (u | v) as int == u as int + v as int
{
    calc {
        x << a << b
        == x << a + b;
    }
    calc {
        x >> a >> b
        == x >> a + b;
    }
    calc {
        sx >> sa >> sb
        == sx >> sa + sb;
    }
    calc {
        1u128 << i >> i
        == 1;
    }
    calc {
        (q | 1u128 << i) >> i
        == (q >> i | 1);
    }
    calc {
        (q >> i | 1) << i
        == (q >> i << i | 1u128 << i);
    }
    calc {
        (u | v) as int
        == u as int + v as int;
    }
}

lemma bv_shift_alias_eclass(x: u64, k: u64)
    requires k >= 1 && k < 64
    ensures x << k - 1 << 1 == x << k
{
    let y = x << k - 1;
    calc {
        y << 1
        == x << k;
    }
}

fn main() i32 {
    return 0;
}
)";
    p.mkfile("main.spc", src);
    let r = p.native_build("", "main.spc");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "valid calc poly ring and BV fast-path identities prove");
    if !cli::on_wasm() {
        let f1 = cli::superc_in(p.dir(), "fmt main.spc");
        assert(f1.ok(), "fmt succeeds on file with calc bitwise/poly steps");
        let f2 = cli::superc_in(p.dir(), "fmt --check main.spc");
        assert(f2.ok(), "fmt --check is idempotent on calc bitwise/poly steps");
        let r2 = p.native_build("", "main.spc");
        assert(r2.ok(), "formatted calc bitwise/poly steps still parse and prove");
    }
    p.free();

    let mut b = cli::Batch::new("", "");
    b.add(
        "wrapping u64 add is not equated to exact int sum by calc_poly_check",
        "lemma bad_wrap(a: u64) ensures a.wrapping_add(1) as int == a as int + 1 { calc { a.wrapping_add(1) as int == a as int + 1; } }\nfn main() i32 { return 0; }\n",
        "cannot prove this 'calc' step",
    );
    b.add(
        "signed unit shift cancellation (1i8 << 7) >> 7 == 1i8 is rejected",
        "lemma bad_signed_unit() ensures (1i8 << 7) >> 7 == 1i8 { calc { (1i8 << 7) >> 7 == 1i8; } }\nfn main() i32 { return 0; }\n",
        "cannot prove this 'calc' step",
    );
    b.add(
        "disjoint-bit OR without (a & b) == 0 is rejected",
        "lemma bad_or(u: u64, v: u64) ensures (u | v) as int == u as int + v as int { calc { (u | v) as int == u as int + v as int; } }\nfn main() i32 { return 0; }\n",
        "cannot prove this 'calc' step",
    );
    b.add(
        "strict poly inequality fails when factor may be zero",
        "lemma bad_strict(q: int, d: int) requires d >= 0 ensures q * d < (q + 1) * d { calc { q * d < (q + 1) * d; } }\nfn main() i32 { return 0; }\n",
        "cannot prove this 'calc' step",
    );
    b.add(
        "non-negative poly inequality fails when factor may be negative",
        "lemma bad_sign(a: int, b: int, c: int) requires c >= 0 ensures a * b <= a * (b + c) { calc { a * b <= a * (b + c); } }\nfn main() i32 { return 0; }\n",
        "cannot prove this 'calc' step",
    );
    b.add(
        "shift composition fails when sum of shift counts can reach bit width",
        "lemma bad_shift(x: u64, a: u64, b: u64) requires a <= 32 && b <= 32 ensures x << a << b == x << a + b { calc { x << a << b == x << a + b; } }\nfn main() i32 { return 0; }\n",
        "cannot prove that this check of ghost code holds",
    );
    b.add(
        "shift composition fails when combined shift count does not equal a + b",
        "lemma bad_shift_sum(x: u64, a: u64, b: u64) requires a < 30 && b < 30 ensures x << a << b == x << a + b + 1 { calc { x << a << b == x << a + b + 1; } }\nfn main() i32 { return 0; }\n",
        "cannot prove this 'calc' step",
    );
    h::expect_build_errs(b);
}
