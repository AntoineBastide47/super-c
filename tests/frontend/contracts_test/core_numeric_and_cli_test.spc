// Core/exhaustive/theory/bit/float `ExitBatch` proofs, SIMD/scalar elision proofs,
// CLI contract flags, parallel reporting, and per-item proof caching tests.
import tests::harness as h;
import tests::cli_harness as cli;

fn proved_contracts(b: &mut h::ExitBatch) {
    // Orders: a derived struct order its own `cmp` decides, an enum's law through `if let` on its second
    // variant, a generic comparison after a law, and the orders of `str` and of a tuple.
    // A spec function whose type parameters have no bounds reads no memory through them: its value at a moved
    // parameter holds after a call that may write memory.
    b.add(
        "an unbounded spec function across a move",
        M"(import std::spec::seq as *;

@opaque
spec fn first_is<K>(a: Seq<K>, k: K) bool {
    return a.len() == 1 && a[0] == k;
}

fn consume<K>(k: K) {}

fn keep<K>(key: K, s: Seq<K>)
    requires first_is::<K>(s, key)
    ensures first_is::<K>(s, key)
{
    consume::<K>(key);
}

fn main() i32 {
    return 0;
}
)",
        0,
    );
    // Tuples of type parameters' values are equal where their members are.
    b.add(
        "tuples equal by members",
        M"(import std::spec::seq as *;

lemma same<K, V>(a: Seq<K>, b: Seq<V>, s: Seq<(K, V)>, t: Seq<(K, V)>)
    requires a.len() == 2 && b.len() == 2 && s.len() == 2 && t.len() == 2
    requires forall j in 0..s.len() { s[j] == (a[j], b[j]) && t[j] == (a[j], b[j]) }
    ensures forall j in 0..s.len() { s[j] == t[j] }
{}

lemma by_members<K, V>(x: (K, V), y: (K, V))
    requires x.0 == y.0 && x.1 == y.1
    ensures x == y
{}

fn main() i32 {
    return 0;
}
)",
        0,
    );
    // A comparison writes no memory: a block the body holds keeps its value across a generic `cmp`.
    b.add(
        "a block kept across a generic comparison",
        M"(fn keep<T: Ord>(x: &T, z: &T, p: *mut u32)
    requires Global::owns(p as *mut void, 4, 4) && unsafe *p == 5
    ensures Global::owns(p as *mut void, 4, 4)
{
    let _c = x.cmp(z);
    assert unsafe *p == 5 by {};
}

fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "orders and their laws",
        M"(struct P {
    pub a: u8,
    pub b: u8,
}

extend P as Eq {}

extend P as Ord {
    pub fn cmp(self: &P, other: &P) i32 {
        if self.a != other.a {
            return if self.a < other.a {
                -1
            } else {
                1
            };
        }
        return if self.b < other.b {
            -1
        } else if self.b > other.b {
            1
        } else {
            0
        };
    }
}

enum R<T, E> {
    A(T),
    B(E),
}

spec fn r_less<T: Ord, E: Ord>(s: &R<T, E>, o: &R<T, E>) bool {
    return switch s {
        A(a) => switch o {
            A(b) => T::less(a, b),
            B(_) => true,
        },
        B(a) => switch o {
            A(_) => false,
            B(b) => E::less(a, b),
        },
    };
}

lemma r_irrefl<T: Ord, E: Ord>(a: &R<T, E>)
    ensures !r_less(a, a)
{
    if let A(x) = a {
        T::less_irrefl(x);
    }
    if let B(x) = a {
        E::less_irrefl(x);
    }
}

fn least<T: Ord>(x: &T, y: &T, z: &T) bool
    requires T::less(x, y) && T::less(y, z)
    ensures |r| r
{
    T::less_trans(x, y, z);
    let c = x.cmp(z);
    return c < 0;
}

fn main() i32 {
    let p = P { a: 1, b: 2 };
    let q = P { a: 1, b: 3 };
    let r = P { a: 2, b: 0 };
    if !least(&p, &q, &r) {
        return 1;
    }
    let s = "ab";
    let t = "abc";
    let u = (1u8, 2i32, 3u64);
    let v = (1u8, 2i32, 4u64);
    return p.cmp(&q) + s.cmp(&t) + u.cmp(&v) + 3;
})",
        0,
    );
    // An interface's spec function with a default body: a conformance that defines none takes it, with
    // its `Self` the conformance's type; one that defines it overrides it.
    b.add(
        "an interface spec function's default body and an override",
        M"(interface Sized {
    spec fn cap() u32;
    spec fn fits(x: u32) bool {
        return x < Self::cap();
    }
    fn put(self: &Self, x: u32) u32
        requires Self::fits(x);
}
struct Small {}
extend Small as Sized {
    spec fn cap() u32 {
        return 4;
    }
    fn put(self: &Small, x: u32) u32
        requires Self::fits(x)
    {
        return x;
    }
}
struct Wide {}
extend Wide as Sized {
    spec fn cap() u32 {
        return 100;
    }
    spec fn fits(x: u32) bool {
        return x <= Self::cap();
    }
    fn put(self: &Wide, x: u32) u32
        requires Self::fits(x)
    {
        return x;
    }
}
fn main(args: Vector<str>) i32 {
    let k = args.len() as u32;
    let mut r = Small {}.put(3) + Wide {}.put(100);
    if k < 4 {
        r += Small {}.put(k);
    }
    return r as i32;
}
)",
        104,
    );
    // A function with contracts calls ones without: a `const fn` where its walk at the arguments returns
    // (over constants, a size; under the caller's `requires`), and a body with no operation that may panic
    // (a shift and a division by constants).
    b.add(
        "calls of functions without contracts that cannot panic there",
        M"(struct Big {
    a: [u64; 5],
}
const AL: usize = 64;
const fn bytes() usize {
    return (sizeof(Big) + AL - 1) / AL * AL;
}
const fn inc(x: u32) u32 {
    return x + 1;
}
fn mix(x: u64) u64 {
    return (x >> 3) / 5;
}
fn f(x: u32) u32
    requires x < 10
    ensures |r| r == x + 1
{
    return inc(x);
}
fn main() i32 {
    return (bytes() as u64 + mix(40) + f(1) as u64) as i32;
}
)",
        67,
    );
    // Ghost code reads a `const fn` that ends as its body: a law over the program's own functions, a
    // recursion under `decreases` by induction, an operation where it fits; a lemma call gives real code
    // the law.
    b.add(
        "lemmas over const fns read their bodies",
        M"(const fn clamp(x: u32, hi: u32) u32 {
    if x > hi {
        return hi;
    }
    return x;
}
const fn double(x: u32) u32 {
    return x * 2;
}
const fn sum_to(n: u32) u64
    requires n <= 1000
    ensures |r| r <= n as u64 * 1000
    decreases n
{
    if n == 0 {
        return 0;
    }
    return n as u64 + sum_to(n - 1);
}
lemma clamp_le(x: u32, hi: u32)
    ensures clamp(x, hi) <= hi
{}
lemma double_even(x: u32)
    requires x < 1000
    ensures double(x) % 2 == 0
{}
lemma sum_ge(n: u32)
    requires n <= 1000
    ensures sum_to(n) >= n as u64
{}
fn main(args: Vector<str>) i32 {
    let k = args.len() as u32;
    let c = clamp(k + 40, 7);
    clamp_le(k + 40, 7);
    let a: [u32; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
    sum_ge(4);
    return (a[c as usize] + double(3) + sum_to(4) as u32) as i32;
}
)",
        23,
    );
    // A literal of a generic struct with an array member is the value of its elements, and a narrowing cast
    // inside a function without clauses keeps every value in its definition: a round trip proves both ways.
    b.add(
        "lemmas over generic struct values and narrowing casts",
        M"(struct Pair<T, const N: usize> {
    e: [T; N],
}
const fn pack(v: Pair<i16, 2>) i32 {
    return ((v.e[0] as u16) as u32 | (v.e[1] as u16) as u32 << 16) as i32;
}
const fn unpack(p: i32) Pair<i16, 2> {
    return Pair::<i16, 2> { e: [p as i16, (p as u32 >> 16) as i16] };
}
lemma round_trip(v: Pair<i16, 2>, p: i32)
    ensures unpack(pack(v)).e == v.e
    ensures pack(unpack(p)) == p
{}
fn main(args: Vector<str>) i32 {
    let v = Pair::<i16, 2> { e: [-3, args.len() as i16 + 30] };
    return unpack(pack(v)).e[1];
}
)",
        31,
    );
    // A spec function's or a lemma's body never runs: a value of a type parameter is read there as often as
    // the proof needs, as in a clause.
    b.add(
        "a lemma reads a value of a type parameter twice",
        M"(import std::spec::seq as *;

lemma pushed_twice<T>(s: Seq<T>, x: T)
    ensures s.push(x).len() == s.len() + 1
{
    ghost let a = s.push(x);
    ghost let b = s.push(x);
    assert a == b by {};
}
fn main(args: Vector<str>) i32 {
    return args.len() as i32 + 4;
}
)",
        5,
    );
    // In ghost code a call through a built-in type reaches its conformance, a blanket `extend<T: Int> T` too,
    // and the generic body's operators and `T::one()` reach the built-in's `const fn` conformances.
    b.add(
        "lemmas through blanket conformances of built-in types",
        M"(import std::math::scalar as *;
import std::math::vec as *;

pub interface Dec: Elem {
    fn dec(x: Self) Self;
    fn three(x: Self) Vec<Self, 3>;
}
extend<T: Int> T as Dec {
    pub const fn dec(x: T) T {
        return x - T::one();
    }
    pub const fn three(x: T) Vec<T, 3> {
        return Vec::<T, 3>::new(x, x, x);
    }
}
lemma dec_i16(a: i16)
    requires a > 0
    ensures i16::dec(a) == a - 1
{}
lemma three_u32(a: u32)
    ensures u32::three(a).e[2] == a
{}
fn main(args: Vector<str>) i32 {
    return i32::dec(args.len() as i32 + 6);
}
)",
        6,
    );
    // Ghost code unfolds a `const fn` with a loop by running the loop, and a call that writes through a
    // `&mut` argument (an automatic one too) gives its referent the value the callee leaves.
    b.add(
        "lemmas over loops and writes through `&mut` arguments",
        M"(const fn set_low(x: &mut u32, v: u32) {
    if *x > 10 {
        *x = *x - 10;
    }
    *x = *x & ~0xFu32 | v & 0xF;
}
const fn twice(v: u32) u32 {
    let mut r = v;
    for _i in 0..2 {
        set_low(&mut r, 3);
    }
    return r;
}
struct C { n: u32 }
extend C {
    const fn bump(self: &mut C) {
        self.n = self.n + 1;
    }
}
const fn bumped(n: u32) u32 {
    let mut c = C { n: n };
    c.bump();
    c.bump();
    return c.n;
}
lemma twice_small(v: u32)
    requires v <= 10
    ensures twice(v) == (v & ~0xFu32 | 3)
{}
lemma bumped_adds(n: u32)
    requires n < 100
    ensures bumped(n) == n + 2
{}
fn main(args: Vector<str>) i32 {
    return twice(args.len() as u32) as i32 + bumped(1) as i32;
}
)",
        6,
    );
    // A clause's `==` through an `Eq` conformance is that conformance's body: `Option`'s, then the payload's.
    b.add(
        "clauses that compare through Eq conformances",
        M"(struct P { a: u32, b: i16 }
extend P as Eq {
    pub const fn eq(self: &P, other: &P) bool {
        return self.a == other.a && self.b == other.b;
    }
}
fn pick(v: u64) Option<u64>
    ensures |r| (r == Option::<u64>::None) == (v != 0)
    ensures |r| v != 0 || r == Some(v)
{
    if v != 0 {
        return None;
    }
    return Some(v);
}
fn point(v: u32) Option<P>
    ensures |r| r == Some(P { a: v, b: -1 })
{
    return Some(P { a: v, b: -1 });
}
fn main(args: Vector<str>) i32 {
    return pick(args.len() as u64 - 1).is_some() as i32 + point(3).is_some() as i32 + 5;
}
)",
        7,
    );
    // A raw read through a slice's `ptr`, or a `str` made of it, is the slice's element where the index is
    // below the lengths.
    b.add(
        "lemmas over raw reads of slices and strings",
        M"(const fn first(s: []u8) u8 {
    return unsafe s.ptr[0];
}
const fn ascii2(s: []u8) bool {
    let t = unsafe str::from_raw(s.ptr, 2);
    return unsafe t.ptr()[0] < 0x80 && unsafe t.ptr()[1] < 0x80;
}
lemma first_is_the_element(s: []u8)
    requires s.len() >= 1
    ensures first(s) == s[0]
{}
lemma two_ascii_bytes_are_utf8(s: []u8)
    requires s.len() == 2 && s[0] < 0x80 && s[1] < 0x80
    ensures ascii2(s)
{}
fn main(args: Vector<str>) i32 {
    let b: [u8; 2] = [0x41, 0x42];
    return first(b) as i32 - 0x40 + ascii2(b) as i32 + args.len() as i32 - 1;
}
)",
        2,
    );
    // Ghost code assumes the `ensures` of a function whose loops have measures (its `decreases`), also
    // through an interface at a type: the conformance's clauses.
    b.add(
        "lemmas over the clauses of measured loops through conformances",
        M"(pub interface Sum: Copy {
    fn sum_to(self: Self) Self;
}
spec fn tri(n: u32) int
    decreases n
{
    if n == 0 {
        return 0;
    }
    return tri(n - 1) + n as int;
}
extend u32 as Sum {
    pub const fn sum_to(self: u32) u32
        ensures |r| self > 1000 || r as int == tri(self)
        decreases self
    {
        let mut s: u32 = 0;
        let mut i: u32 = 0;
        while i < self && i < 1000
            invariant i <= self && i <= 1000 && s as int == tri(i) && s as int <= i as int * 1000
            decreases self - i
        {
            i += 1;
            s += i;
        }
        return s;
    }
}
const fn total<T: Sum>(x: T) T {
    return x.sum_to();
}
lemma total_is_tri(n: u32)
    requires n <= 1000
    ensures total(n) as int == tri(n)
{}
fn main(args: Vector<str>) i32 {
    return total(args.len() as u32 + 2) as i32;
}
)",
        6,
    );
    // `count_ones` is the sum of the bits, and a complement's count the width less the count; a remainder by
    // an unknown divisor has the dividend's sign and lies strictly inside the divisor's magnitude.
    b.add(
        "bit counts and remainders by unknown divisors",
        M"(fn bits(x: u64) usize
    ensures |r| r <= 64
{
    return x.count_ones();
}
fn rem_in(x: i32, d: i32) i32
    requires d != 0 && !(x == i32::MIN && d == -1)
    ensures |r| d > 0 ==> r < d && r as i64 > -(d as i64)
    ensures |r| d < 0 ==> r > d && (r as i64) < -(d as i64)
    ensures |r| x >= 0 ==> r >= 0
{
    return x % d;
}
lemma ones_split(x: u32)
    ensures x.count_zeros() + x.count_ones() == 32
{}
fn main(args: Vector<str>) i32 {
    return bits(0xFF) as i32 + rem_in(-7, 3) + args.len() as i32 - 1;
}
)",
        7,
    );
    // Twenty branches in a row make 2^20 paths: the walk that merges them at each join proves the call's
    // `requires` past the exact walk's budget.
    b.add(
        "a call after twenty branches in a row",
        M"(fn quarter(i: usize) usize
    requires i < 1000
    ensures |r| r < 4
{
    return i % 4;
}
fn many(a: &[u32; 4], x: u32, n: usize) u32 {
    let mut s: u32 = 0;
    if (x & 1) != 0 { s += 1; }
    if (x & 2) != 0 { s += 1; }
    if (x & 4) != 0 { s += 1; }
    if (x & 8) != 0 { s += 1; }
    if (x & 16) != 0 { s += 1; }
    if (x & 32) != 0 { s += 1; }
    if (x & 64) != 0 { s += 1; }
    if (x & 128) != 0 { s += 1; }
    if (x & 256) != 0 { s += 1; }
    if (x & 512) != 0 { s += 1; }
    if (x & 1024) != 0 { s += 1; }
    if (x & 2048) != 0 { s += 1; }
    if (x & 4096) != 0 { s += 1; }
    if (x & 8192) != 0 { s += 1; }
    if (x & 16384) != 0 { s += 1; }
    if (x & 32768) != 0 { s += 1; }
    if (x & 65536) != 0 { s += 1; }
    if (x & 131072) != 0 { s += 1; }
    if (x & 262144) != 0 { s += 1; }
    if (x & 524288) != 0 { s += 1; }
    return s + a[quarter(n % 1000)];
}
fn main() i32 {
    let a = [1u32, 2, 3, 4];
    return many(&a, 5, 1002) as i32;
}
)",
        5,
    );
    // A clause's `const fn` call through a `&mut` parameter (`c.get()`) reads the caller's value at the
    // call; a call that only reads leaves the parameter's target as it was (`old(c.get())`).
    b.add(
        "a const fn of a mutable parameter in clauses",
        M"(struct C { n: u32 }
extend C {
    const fn get(self: &C) u32 ensures |r| r == self.n { return self.n; }
    fn need(self: &mut C) requires self.n < u32::MAX { self.n += 1; }
}
fn f(c: &mut C)
    requires c.get() < u32::MAX
    ensures old(c.get()) < u32::MAX
{
    c.need();
}
fn g(c: &mut C) u32 requires c.get() < u32::MAX {
    return 1;
}
fn main() i32 {
    let mut c = C { n: 0 };
    let mut d = C { n: 5 };
    let k = g(&mut d);
    f(&mut c);
    return (c.n + k) as i32;
}
)",
        2,
    );
    // A trusted extern function's `ensures` holds at its calls; a `@noreturn` one ends the path.
    b.add(
        "trusted extern contracts",
        M"(extern "C" {
    @trusted
    fn llabs(x: i64) i64 requires x > -1000, x < 1000 ensures |r| r >= 0 && r < 1000;
    @noreturn
    fn abort() void;
}
fn small(a: i64) u8 requires a > -1000, a < 1000 ensures |r| r < 250 {
    let k = unsafe llabs(a);
    if k >= 250 {
        unsafe abort();
    }
    return k as u8;
}
fn main() i32 {
    return small(-7);
}
)",
        7,
    );
    b.add(
        "a sum modulo a bound",
        M"(fn add_mod(a: u32, b: u32, m: u32) u32
    requires m > 0, m <= 1000, a < m, b < m
    ensures |r| r < m
{
    let s = a + b;
    return if s >= m { s - m } else { s };
}
fn main() i32 {
    return add_mod(3, 4, 5) as i32;
}
)",
        2,
    );
    b.add(
        "a counting loop and its invariants",
        M"(fn count(n: u32) u32
    ensures |r| r == n
{
    let mut acc: u32 = 0;
    for i in 0..n
        invariant i <= n
        invariant acc == i
    {
        acc += 1;
    }
    return acc;
}
fn main() i32 {
    return count(7) as i32;
}
)",
        7,
    );
    b.add(
        "a callee's ensures and a slice's length",
        M"(fn inc(x: u32) u32
    requires x < 100
    ensures |r| r == x + 1
{
    return x + 1;
}
fn twice(x: u32) u32
    requires x < 50
    ensures |r| r == x + 2
{
    return inc(inc(x));
}
fn get(xs: []u32, i: usize) u32
    requires i < xs.len()
{
    return xs[i];
}
fn first(xs: []u32) u32
    requires xs.len() > 0
{
    return get(xs, 0);
}
fn main() i32 {
    let xs: [u32; 3] = [4, 5, 6];
    let mut t: u32 = 0;
    for i in 0..10u32 {
        t = inc(i);
    }
    return (twice(3) + t + xs[0]) as i32;
}
)",
        19,
    );
    b.add(
        "a recursion with a measure and a casted difference",
        M"(fn down(n: u64) u64
    ensures |r| r == 0
    decreases n
{
    if n == 0 {
        return 0;
    }
    return down(n - 1);
}
fn gap(a: i32, b: i32) u32
    ensures |r| a == b || r > 0
{
    if a > b {
        return (a as i64 - b as i64) as u32;
    }
    return (b as i64 - a as i64) as u32;
}
fn main() i32 {
    return (down(100000) + gap(2, 9) as u64) as i32;
}
)",
        7,
    );
    b.add(
        "fields, a method through a mutable reference, arrays and their views",
        M"(struct P {
    v: u32,
    w: u32,
}
extend P {
    fn bump(self: &mut P)
        requires self.v < 10
    {
        self.v += 1;
    }
}
fn first(xs: []u32) u32
    requires xs.len() > 0
{
    return xs[0];
}
fn pick(a: [u32; 4], i: usize) u32
    requires i < 4
{
    return a[i];
}
fn field_sum(p: P) u32
    requires p.v < 100
    requires p.w < 100
    ensures |r| r < 200
{
    return p.v + p.w;
}
fn set_field() u32
    ensures |r| r == 3
{
    let mut p = P { v: 1, w: 2 };
    p.v = 3;
    return p.v;
}
fn main() i32 {
    let mut p = P { v: 1, w: 2 };
    p.bump();
    let xs: [u32; 3] = [4, 5, 6];
    return (first(xs) + pick([1, 2, 3, 4], 2) + field_sum(P { v: 1, w: 2 }) + set_field() + p.v) as i32;
}
)",
        15,
    );
    b.add(
        "bit operations over small domains, proved by enumeration",
        M"(fn low_nibble(x: u8) u8
    ensures |r| r < 16
{
    return x & 15;
}
fn parity(x: u8) bool
    ensures |r| r == ((x & 1) == 1)
{
    return x % 2 == 1;
}
fn rot(x: u8) u8
    ensures |r| r >> 1 == (x & 127)
{
    return x << 1 | x >> 7;
}
fn main() i32 {
    return (low_nibble(0x3c) as u32 + parity(3) as u32 + rot(1) as u32) as i32;
}
)",
        15,
    );
    b.add(
        "loop measures and a mutual recursion",
        M"(fn even(n: u32) bool
    decreases n
{
    if n == 0 {
        return true;
    }
    return odd(n - 1);
}
fn odd(n: u32) bool
    decreases n
{
    if n == 0 {
        return false;
    }
    return even(n - 1);
}
fn down(n: u32) u32
    decreases n
{
    let mut k = n;
    while k > 0
        decreases k
    {
        k -= 1;
    }
    for i in 0..n {
        k += 0;
    }
    return k;
}
fn main() i32 {
    return even(4) as i32 * 10 + down(5) as i32;
}
)",
        10,
    );
    b.add(
        "interface contracts through generic and dyn calls, and conformances that refine them",
        M"(interface Counter {
    fn get(self: &Self, k: u32) u32
        requires k < 10
        ensures |r| r <= k;
}
struct A {
    v: u32,
}
extend A as Counter {
    fn get(self: &Self, k: u32) u32 {
        return k;
    }
}
struct B {
    v: u32,
}
extend B as Counter {
    fn get(self: &Self, k: u32) u32
        requires k < 20
        ensures |r| r == 0
    {
        return 0;
    }
}
fn via_generic<T: Counter>(x: &T) u32
    ensures |r| r <= 3
{
    return x.get(3);
}
fn via_dyn(x: &dyn Counter) u32
    ensures |r| r <= 5
{
    return x.get(5);
}
fn main() i32 {
    let a = A { v: 0 };
    let b = B { v: 0 };
    return (via_generic(&a) + via_dyn(&a) + via_generic(&b) + via_dyn(&b)) as i32;
}
)",
        8,
    );
}

// `@prove_exhaustive`: each function's runs over all its inputs hold, so the build proves it and runs.
fn exhaustive_proofs(b: &mut h::ExitBatch) {
    // A comparison reads each operand at its own type, in a constant as at run time: `0u32 < -1i64` is false.
    b.add(
        "a constant that compares an u32 with an i64",
        "const fn lt(x: u32, y: i64) bool {\n    return x < y;\n}\nconst C: bool = lt(0, 0 - 1);\nfn main() i32 {\n    return C as i32;\n}\n",
        0,
    );
    b.add(
        "a table and its inverse, proved as a lemma with an empty body",
        M"(const S: [u8; 4] = [2, 0, 3, 1];
const INV: [u8; 4] = [1, 3, 0, 2];
@prove_exhaustive
fn inverse(x: u8)
    requires x < 4
    ensures INV[S[x as usize] as usize] == x
{}
fn main() i32 {
    return S[INV[2] as usize];
}
)",
        2,
    );
    b.add(
        "an enum's variants, a bool, and a method that takes its enum by reference",
        M"(enum Color {
    Red,
    Green = 5,
    Blue,
}
extend Color {
    @prove_exhaustive
    fn code(self: &Self) u8
        ensures |r| r < 3
    {
        return switch *self {
            Color::Red => 0,
            Color::Green => 1,
            Color::Blue => 2,
        };
    }
}
@prove_exhaustive
fn choose(c: Color, b: bool) u8
    ensures |r| r != 7
{
    if b && c == Color::Blue {
        return 6;
    }
    return c.code();
}
fn main() i32 {
    return choose(Color::Blue, false) + Color::Green.code();
}
)",
        3,
    );
    b.add(
        "a usize narrowed by its requires, and inputs its requires excludes",
        M"(const T: [u8; 300] = [3; 300];
@prove_exhaustive
fn look(i: usize) u8
    requires i < 300
    ensures |r| r < 7
{
    return T[i];
}
@prove_exhaustive
fn share(x: u8) u8
    requires x != 0
    ensures |r| r <= 100
{
    return 100 / x;
}
fn main() i32 {
    return look(299) + share(7);
}
)",
        17,
    );
    b.add(
        "a loop invariant, a callee's requires and a function without contracts",
        M"(fn half(x: u8) u8
    requires x % 2 == 0
{
    return x / 2;
}
@prove_exhaustive
fn twice_half(x: u8) u8
    requires x < 100
{
    return half(x * 2);
}
@prove_exhaustive
fn tri(n: u8) u32
    ensures |r| r <= 32385
{
    let mut s: u32 = 0;
    let mut i: u8 = 0;
    while i < n
        invariant s <= 32385
    {
        s += i;
        i += 1;
    }
    return s;
}
@prove_exhaustive
fn mix(a: u8, b: bool) u8 {
    return if b { a / 2 } else { a ^ 0x5A };
}
@prove_exhaustive
fn three() u8
    ensures |r| r == 3
{
    return 3;
}
fn main() i32 {
    return (twice_half(3) as u32 + tri(4) + mix(10, true) as u32 + three() as u32) as i32;
}
)",
        17,
    );
    b.add(
        "a cycle with a measure through a function each of whose runs ended",
        M"(fn even(n: u8) bool
    requires n < 40
    decreases n
{
    if n == 0 {
        return true;
    }
    return odd(n - 1);
}
@prove_exhaustive
fn odd(n: u8) bool
    requires n < 40
{
    if n == 0 {
        return false;
    }
    return even(n - 1);
}
fn main() i32 {
    return even(4) as i32 + odd(3) as i32 * 2;
}
)",
        3,
    );
    b.add(
        "an enum's conformance that refines its interface",
        M"(interface Area {
    fn area(self: &Self, k: u8) u8
        requires k < 10
        ensures |r| r < 100;
}
enum Kind {
    A,
    B,
}
extend Kind as Area {
    @prove_exhaustive
    fn area(self: &Self, k: u8) u8
        requires k < 12
        ensures |r| r < 133
    {
        return k * 11;
    }
}
fn main() i32 {
    return Kind::B.area(2);
}
)",
        22,
    );
    b.add(
        "a looped exhaustive proof with requires, ghost code, direct callee and wrapping ops",
        M"(fn step_mix(v: u32, k: u32) u32 {
    return v.wrapping_mul(3u32).wrapping_add(k ^ 7u32);
}
@prove_exhaustive
fn loop_vm_mix(x: u8) u32
    requires x >= 4 && x < 200
    ensures |r| r == loop_vm_ref(x)
{
    ghost let mut _g: int = x as int + 1;
    ghost _g = _g + 1;
    let mut acc: u32 = x as u32;
    let mut i: u32 = 0;
    while i < 8
        invariant i <= 8
    {
        acc = step_mix(acc, i);
        i += 1;
    }
    return acc;
}
const fn loop_vm_ref(x: u8) u32 {
    let mut acc: u32 = x as u32;
    let mut i: u32 = 0;
    while i < 8 {
        acc = acc.wrapping_mul(3u32).wrapping_add(i ^ 7u32);
        i += 1;
    }
    return acc;
}
fn main() i32 {
    return (loop_vm_mix(10) == loop_vm_ref(10)) as i32;
}
)",
        1,
    );
}

// Proofs the theory solvers make together: congruence over equal operands (a `const fn` call, a
// division, an array read, one at an index narrower than `usize` or under a bit operation), equalities
// the arithmetic implies (`x <= y, y <= x`), a product bounded by its operands' ranges, and an integer
// equality with no solution (`x == 2 * y` against an odd value).
fn theory_proofs(b: &mut h::ExitBatch) {
    b.add(
        "reads at narrow indexes and bit operations over reads",
        M"(fn read32(a: [u32; 4], i: u32, j: u32) u32
    requires i == j, i < 4
    ensures |r| r == a[j]
{
    return a[i];
}
fn read_signed(a: [u32; 4], i: i32, j: i32) u32
    requires i == j, i >= 0, i < 4
    ensures |r| r == a[j]
{
    return a[i];
}
fn low_bits(a: [u32; 4], i: usize, j: usize) bool
    requires i == j, i < 4
    ensures |r| r
{
    return (a[i] & 1) == (a[j] & 1);
}
fn main() i32 {
    let a: [u32; 4] = [1, 2, 3, 4];
    return (read32(a, 2, 2) + read_signed(a, 1, 1)) as i32 + low_bits(a, 3, 3) as i32;
}
)",
        6,
    );
    b.add(
        "congruence and implied equalities",
        M"(const fn half(x: u32) u32 {
    return x / 2 + 1;
}
fn calls(a: u32, b: u32) bool
    requires a == b
    ensures |r| r
{
    return half(a) == half(b);
}
fn thirds(x: u64, y: u64) u64
    requires x == y
    ensures |r| r == y / 3
{
    return x / 3;
}
fn read(a: [u32; 4], i: usize, j: usize) u32
    requires i == j, i < 4
    ensures |r| r == a[j]
{
    return a[i];
}
fn sevens(x: u64, y: u64) bool
    requires x <= y, y <= x
    ensures |r| r
{
    return x % 7 == y % 7;
}
// The remainders' facts leave rational points with no integer one (`r_x - r_y` a multiple of 7 that is
// not 0, between -6 and 6): Gomory cuts end them, where splits of one atom do not.
fn shift7(x: u64, y: u64) bool
    requires x < 1000, y == x + 7
    ensures |r| r
{
    return x % 7 == y % 7;
}
fn shift13(x: i64, y: i64) bool
    requires x > -1000, x < -100, y == x + 26
    ensures |r| r
{
    return x % 13 == y % 13;
}
fn main() i32 {
    let r = read([1, 2, 3, 4], 2, 2);
    return calls(3, 3) as i32 + (thirds(9, 9) == 3) as i32 + r as i32 + sevens(8, 8) as i32 + shift7(3, 10) as i32 + shift13(-500, -474) as i32;
}
)",
        8,
    );
    b.add(
        "products and integer equalities",
        M"(fn area(w: u16, h: u16) u64
    ensures |r| r <= 4294836225
{
    return (w as u64) * (h as u64);
}
fn odd_off(x: u32, y: u32, z: u32) bool
    requires y < 1000, z < 1000, x == 2 * y
    ensures |r| r
{
    return x != 2 * z + 1;
}
fn main() i32 {
    return (area(3, 4) - 12) as i32 + odd_off(4, 2, 7) as i32;
}
)",
        1,
    );
    // `u128` and `i128` (`UInt<128>`, `Int<128>`) are integers to the prover: their comparisons,
    // `+`, `-`, `*`, implicit conversions and literals past 64 bits.
    b.add(
        "wide integers",
        M"(fn sum(a: u128, b: u128) u128
    requires a < 1000, b < 1000
    ensures |r| r < 2000
    ensures |r| r >= a
{
    return a + b;
}
fn above(a: u128) u128
    requires a > 18446744073709551615, a < 100000000000000000000
    ensures |r| r > 18446744073709551616
{
    return a + 1;
}
fn neg(a: i128, b: i128) i128
    requires a < 0, b < 0, a > -100, b > -100
    ensures |r| r > -200
    ensures |r| r < a
{
    return a + b;
}
fn scale(a: u128) bool
    requires a < 1000
    ensures |r| r
{
    return a * 3 - a == a * 2 && a != a + 1;
}
fn main() i32 {
    let x: u128 = 18446744073709551616;
    return (sum(1, 2) - 3) as i32 + (above(x) > x) as i32 + (neg(-1, -2) + 3) as i32 + scale(7) as i32;
}
)",
        2,
    );
    // Division and remainder (by a constant: the quotient's bounds), bit operations and shifts of
    // wide integers.
    b.add(
        "wide division, bit operations and shifts",
        M"(fn half(a: u128) u128
    requires a < 1000
    ensures |r| r < 500
{
    return a / 2;
}
fn low(a: u128) u128
    ensures |r| r < 16
{
    return a % 16;
}
fn mask(a: u128) u128
    ensures |r| r <= 255
{
    return a & 255;
}
fn same(a: u128, b: u128) bool
    requires a == b
    ensures |r| r
{
    return (a ^ 5) == (b ^ 5) && (a << 3) == (b << 3) && (a >> 2) == (b >> 2) && ~a == ~b;
}
fn sdiv(a: i128) i128
    requires a > -1000, a < 1000
    ensures |r| r > -500
    ensures |r| r < 500
{
    return a / 2;
}
fn main() i32 {
    return (half(10) + low(17) + mask(300) - 50) as i32 + same(9, 9) as i32 + sdiv(-7) as i32 + 4;
}
)",
        2,
    );
    // `k == 3` makes `a * k` the linear `3 * a`, on built-in and wide integers.
    b.add(
        "a product by an operand the requires fix",
        M"(fn scale(a: u128, k: u128) bool
    requires a < 1000, k == 3
    ensures |r| r
{
    return a * k - a == a * 2;
}
fn sc64(a: u64, k: u64) u64
    requires a < 1000, k == 3
    ensures |r| r < 3000
{
    return a * k;
}
fn neg(a: i32, k: i32) i32
    requires a > -100, a < 100, k == -2
    ensures |r| r > -200
{
    return k * a;
}
fn main() i32 {
    return scale(7, 3) as i32 + (sc64(5, 3) - 15) as i32 + neg(3, -2) + 6;
}
)",
        1,
    );
    b.add(
        "integers wider than 128 bits",
        M"(type U256 = UInt<256>;
type I512 = Int<512>;
fn add256(a: U256, b: U256) U256
    requires a < 1000, b < 1000
    ensures |r| r < 2000
{
    return a + b;
}
fn big(a: U256) U256
    requires a > 340282366920938463463374607431768211455, a < 340282366920938463463374607431768211457000
    ensures |r| r > 340282366920938463463374607431768211456
{
    return a + 1;
}
fn neg512(a: I512) I512
    requires a < 0, a > -1000
    ensures |r| r < 1
{
    return a * 2 + 1;
}
fn shr256(a: U256) U256
    requires a < 1024
    ensures |r| r < 64
{
    return a >> 4;
}
fn main() i32 {
    let x: U256 = 340282366920938463463374607431768211456;
    return (add256(1, 2) - 3) as i32 + (big(x) > x) as i32 + (neg512(-1) + 1) as i32 + shr256(100) as i32 - 3;
}
)",
        4,
    );
}

// Goals the arithmetic reads only as atoms, refuted by the bits of their terms (a SAT refutation).
fn bit_proofs(b: &mut h::ExitBatch) {
    // An `int` of fixed-width values has the bits of its exact value: a midpoint without overflow, and the
    // quotient and remainder truncated toward zero.
    b.add(
        "exact integers of fixed-width values, proved by their bits",
        M"(lemma mid(a: u64, b: u64)
    ensures ((a & b) + ((a ^ b) >> 1)) as int == (a as int + b as int) / 2
{}
lemma truncated(a: i8, b: i8)
    requires b != 0
    ensures (a as int) / (b as int) * (b as int) + (a as int) % (b as int) == a as int
    ensures (a as int) % (b as int) == 0 || ((a as int) % (b as int) < 0) == (a < 0)
{}
fn main(args: Vector<str>) i32 {
    return args.len() as i32 - 1;
}
)",
        0,
    );
    b.add(
        "bit operations and shifts, proved by their bits",
        M"(fn xor_back(x: u32, y: u32) u32
    ensures |r| r == x
{
    return x ^ y ^ y;
}
fn mask_le(x: u32) u32
    ensures |r| r <= x
{
    return x & 0xF0F0;
}
fn low_clear(x: u32) u32
    requires x > 0
    ensures |r| r < x
{
    return x & (x - 1);
}
fn even(x: u32) bool
    ensures |r| r == (x % 2 == 0)
{
    return (x & 1) == 0;
}
fn split_join(x: u64) u64
    ensures |r| r == x
{
    let h = x >> 32;
    let l = x & 0xFFFFFFFF;
    return h << 32 | l;
}
fn main() i32 {
    return (xor_back(5, 9) + mask_le(0x34) + low_clear(12) + even(4) as u32) as i32 + (split_join(7) - 7) as i32;
}
)",
        62,
    );
    b.add(
        "wrapping and rotating operations",
        M"(fn wrap_back(x: u32, y: u32) u32
    ensures |r| r == x
{
    return x.wrapping_add(y).wrapping_sub(y);
}
fn rot_back(x: u32, n: u32) u32
    ensures |r| r == x
{
    return x.rotate_left(n).rotate_right(n);
}
fn quarter(a: u32, b: u32, d: u32) u32
    ensures |r| (r.rotate_right(16) ^ a.wrapping_add(b)) == d
{
    return (d ^ a.wrapping_add(b)).rotate_left(16);
}
fn odd_times(x: u32) u32
    ensures |r| (r & 1) == (x & 1)
{
    return x.wrapping_mul(3);
}
fn signed_rot(x: i32) i32
    ensures |r| r.rotate_right(3) == x
{
    return x.rotate_left(3);
}
fn negated(x: i64) i64
    ensures |r| r.wrapping_add(x) == 0
{
    return x.wrapping_neg();
}
lemma regrouped(a: u64, b: u64, c: u64, d: u64)
    ensures a.wrapping_add(b).wrapping_add(c).wrapping_add(d) == d.wrapping_add(c.wrapping_add(b).wrapping_add(a))
    ensures a.wrapping_add(3).wrapping_add(b).wrapping_add(4) == b.wrapping_add(a.wrapping_add(7))
{}
fn main() i32 {
    let q = quarter(1, 2, 3);
    return (wrap_back(7, 4294967295) + rot_back(2, 33) + odd_times(5) % 2 + (q >> 16 ^ 3)) as i32 + signed_rot(-2) + negated(5) as i32 + 5;
}
)",
        4,
    );
}

@test
fn exit_cases_00() {
    let mut b = h::ExitBatch::new();
    proved_contracts(&mut b);
    exhaustive_proofs(&mut b);
    b.run();
}

// `@prove_exhaustive`: the first input whose run fails, reported where it fails, and the functions
// whose inputs cannot run.
@test
fn exhaustive_failures_are_reported() {
    let mut b = cli::Batch::new("", "fn main() i32 {\n    return 0;\n}\n");
    b.add_at(
        "an ensures over a table",
        "const S: [u8; 4] = [2, 0, 3, 1];\n@prove_exhaustive\nfn inv(x: u8) requires x < 4 ensures S[S[x as usize] as usize] == x {}\n",
        "this 'ensures' clause does not hold",
        "3:38",
    );
    b.add_at(
        "a loop invariant",
        "@prove_exhaustive\nfn sum(n: u8) u32 {\n    let mut s: u32 = 0;\n    let mut i: u8 = 0;\n    while i < n invariant s <= 1000 {\n        s += i;\n        i += 1;\n    }\n    return s;\n}\n",
        "this 'invariant' does not hold",
        "5:27",
    );
    b.add_at(
        "a looped ensures failure after requires and ghost code",
        "@prove_exhaustive\nfn loop_bad(x: u8) u32\n    requires x >= 2 && x < 20\n    ensures |r| r < 100\n{\n    ghost let _g: int = x as int;\n    let mut s: u32 = 0;\n    let mut i: u32 = 0;\n    while i < x as u32 {\n        s += i;\n        i += 1;\n    }\n    return s;\n}\n",
        "this 'ensures' clause does not hold",
        "4:17",
    );
    b.add_at(
        "a callee's requires",
        "fn half(x: u8) u8 requires x % 2 == 0 { return x / 2; }\n@prove_exhaustive\nfn calls(x: u8) u8 { return half(x); }\n",
        "the 'requires' of 'half' does not hold at this call",
        "3:29",
    );
    b.add_at(
        "an overflow",
        "@prove_exhaustive\nfn add1(x: u8) u8 { return x + 1; }\n",
        "undefined behavior for some arguments: arithmetic overflow",
        "2:28",
    );
    b.add_at(
        "an overflow in a callee",
        "fn inner(x: u8) u8 { return x * 2; }\n@prove_exhaustive\nfn outer(x: u8) u8 { return inner(x); }\n",
        "undefined behavior for some arguments: arithmetic overflow (in inner)",
        "3:29",
    );
    b.add_at(
        "an index past the end",
        "@prove_exhaustive\nfn idx(i: u8) u8 {\n    let t: [u8; 10] = [0; 10];\n    return t[i as usize];\n}\n",
        "undefined behavior for some arguments: index out of bounds",
        "4:12",
    );
    b.add_at(
        "a division by zero",
        "@prove_exhaustive\nfn dv(x: u8, y: u8) u8 requires x < 4 { return x / y; }\n",
        "undefined behavior for some arguments: division by zero",
        "2:48",
    );
    b.add_at(
        "a panic",
        "@prove_exhaustive\nfn pan(x: u8) u8 {\n    if x == 77 {\n        panic(\"no\");\n    }\n    return x;\n}\n",
        "this statement panics for some arguments: no\n",
        "4:9",
    );
    b.add_at(
        "an assertion",
        "@prove_exhaustive\nfn asrt(x: i8) i8 {\n    assert(x != -3, \"x\");\n    return x;\n}\n",
        "this assertion fails",
        "3:12",
    );
    b.add_at(
        "a callee's ensures",
        "fn g(x: u8) u8 ensures |r| r < 200 { return x; }\n@prove_exhaustive\nfn h(x: u8) u8 { return g(x); }\n",
        "the 'ensures' of 'g' does not hold in this call",
        "3:25",
    );
    b.add_at(
        "a run that does not end",
        "@prove_exhaustive\nfn spin(x: u8) u8 {\n    let mut y = x;\n    while y != 3 {\n        y = y;\n    }\n    return y;\n}\n",
        "cannot prove that this function ends: its evaluation takes more than 262144 steps",
        "2:4",
    );
    b.add_at(
        "a generic function",
        "@prove_exhaustive\nfn gen<T>(x: T) T { return x; }\n",
        "'@prove_exhaustive' cannot evaluate a generic function",
        "2:4",
    );
    b.add_at(
        "a measure",
        "@prove_exhaustive\nfn dec(x: u8) u8 decreases x { return x; }\n",
        "a '@prove_exhaustive' function takes no 'decreases' measure",
        "2:28",
    );
    b.add_at(
        "a parameter without a small set of values",
        "@prove_exhaustive\nfn strp(s: str) usize { return s.len(); }\n",
        "'@prove_exhaustive' cannot enumerate the values of parameter 's'",
        "2:9",
    );
    b.add_at(
        "too many inputs",
        "@prove_exhaustive\nfn two(x: u16, y: u8) u16 { return x + y; }\n",
        "'x' takes 65536 values, 'y' takes 256 values",
        "2:4",
    );
    b.add_at(
        "a call the evaluator cannot run",
        "import stdlib;\n@prove_exhaustive\nfn env(x: u8) u8 {\n    let p = stdlib::getenv(\"HOME\");\n    return x + (p == null) as u8;\n}\n",
        "'@prove_exhaustive' cannot evaluate this at compile time",
        "4:13",
    );
    b.add_at(
        "a contract that calls a function that is not a const fn",
        "fn big(x: u8) bool { return x > 3; }\n@prove_exhaustive\nfn f(x: u8) u8 requires big(x) { return x; }\n",
        "a contract must only compute its condition",
        "3:25",
    );
    b.add_at(
        "a function with a requires used as a value",
        "fn half(x: u8) u8 requires x % 2 == 0 { return x / 2; }\n@prove_exhaustive\nfn v(x: u8) u8 {\n    let f = half;\n    return x;\n}\n",
        "a function with a 'requires' clause cannot be used as a value",
        "4:13",
    );
    b.add_at(
        "an enum's conformance weaker than its interface",
        "interface Area {\n    fn area(self: &Self, k: u8) u8 requires k < 10 ensures |r| r < 100;\n}\nenum Kind {\n    A,\n}\nextend Kind as Area {\n    @prove_exhaustive\n    fn area(self: &Self, k: u8) u8 requires k < 12 ensures |r| r < 133 { return k * 12; }\n}\n",
        "cannot prove the interface's 'ensures' at this return",
        "9:74",
    );
    // A run holds what the program computes on every target, or it refuses: `nat` stays at least 0, `int`
    // holds an `u64` past `i64::MAX`, a comparison reads each operand at its own type, and the runs never
    // read a NaN's bits, call a C function that rounds per library, compute floats under fast-math or
    // give two references one object.
    b.add(
        "a nat below 0",
        "@prove_exhaustive\nlemma bad(x: u8) requires x == 1 ensures ((x as int) - 5) as nat < 0 {}\n",
        "a nat below 0",
    );
    b.add(
        "an u64 past i64::MAX as an int",
        "@prove_exhaustive\nlemma neg(x: u64) requires x == 18446744073709551615 ensures x as int < 0 {}\n",
        "'@prove_exhaustive' cannot evaluate this at compile time",
    );
    b.add(
        "an unsigned operand below a wider signed one",
        "@prove_exhaustive\nfn lt(x: u8) bool requires x == 0 ensures |r| r { return (x as u32) < (x as i64) - 1; }\n",
        "this 'ensures' clause does not hold",
    );
    b.add(
        "the bits of a NaN",
        "@prove_exhaustive\nfn f(x: u8) f64 requires x == 0 ensures |r| r.to_bits() == 0x7FF8000000000000 {\n    let z = x as f64;\n    return z / z;\n}\n",
        "'@prove_exhaustive' cannot evaluate this at compile time",
    );
    // The wasm target's `sin` is std's own code (`std/rt/libm.spc`), which the run evaluates.
    if !h::target_lane() {
        b.add(
            "a sine",
            "@prove_exhaustive\nfn f(x: u8) f64 requires x == 0 ensures |r| r.to_bits() == 4596071417487880053 {\n    return (0.1928f64 + x as f64).sin();\n}\n",
            "'@prove_exhaustive' cannot evaluate this at compile time",
        );
    }
    b.add(
        "two references compared",
        "@prove_exhaustive\nfn same(a: &bool, b: &bool) bool ensures |r| !r {\n    return (a as *const bool) == (b as *const bool);\n}\n",
        "'@prove_exhaustive' cannot evaluate this at compile time",
    );
    h::expect_build_errs(b);
    let fm = h::diff_build(
        "@prove_exhaustive\nfn f(x: u8) f64 requires x == 1 ensures |r| r.to_bits() == 0 {\n    let a = x as f64 * 0.1;\n    let p: f64 = 0.010000000000000002;\n    return a * a - p;\n}\nfn main() i32 {\n    return 0;\n}\n",
        ["-ffast-math"],
    );
    assert(
        !fm.built && cli::diag_has(&fm.diag, "'@prove_exhaustive' cannot evaluate this at compile time"),
        "a float product under fast-math",
    );
}

// A build checks no contract at run time unless `-fcontract-checks` asks: with the proofs skipped,
// a false `ensures` returns its value in one build and traps in the other.
@test
fn contract_checks_run_on_request() {
    let src = "fn f(x: u32) u32 ensures |r| r > x { return x; }\nfn main() i32 { return f(3) as i32; }\n";
    let plain = h::diff_build(src, ["-fno-prove"]);
    assert(plain.built, "a build without proofs accepts a false contract");
    assert_eq(h::diff_run(&plain, "").exit, 3);
    // One build with `-fno-prove -fcontract-checks` tests ensures traps, `panics if` (no check),
    // quantifiers, and `old` via argument count dispatch.
    let checked = h::diff_build(
        M"(fn bad_ensures(x: u32) u32 ensures |r| r > x {
    return x;
}
fn pan(x: u32) u32 panics if x > 3 {
    return x;
}
fn get(xs: []u32, i: usize) u32
    requires i < xs.len()
    requires forall k in 0..xs.len() { xs[k] > 0 }
    requires exists k in 0..=i { xs[k] == 1 }
{
    return xs[i];
}
fn bump(x: &mut u32)
    requires *x < 100
    ensures *x == old(*x) + 1
{
    *x += 2;
}
fn main(args: Vector<str>) i32 {
    let a: [u32; 3] = [1, 2, 3];
    let b: [u32; 3] = [5, 0, 3];
    let mut x: u32 = 5;
    if args.len() > 4 {
        return bad_ensures(3) as i32;
    }
    if args.len() > 3 {
        return pan(5) as i32;
    }
    if args.len() > 2 {
        return get(b, 2) as i32;
    }
    if args.len() > 1 {
        bump(&mut x);
    }
    return get(a, 2) as i32 + x as i32;
}
)",
        ["-fno-prove", "-fcontract-checks"],
    );
    assert(checked.built, "a build with checks accepts quantifiers, old, panics if, and unproved ensures");
    assert_eq(h::diff_run(&checked, "").exit, 8);
    let orun = h::diff_run(&checked, "x");
    assert(orun.exit != 0 && orun.err.contains("assertion failed: `ensures *x == old(*x) + 1`"), "the old check traps");
    let qr = h::diff_run(&checked, "x y");
    assert(
        qr.exit != 0 && qr.err.contains("assertion failed: `requires forall k in 0..xs.len() { xs[k] > 0 }`"),
        "the forall check traps",
    );
    assert_eq(h::diff_run(&checked, "x y z").exit, 5);
    let r = h::diff_run(&checked, "x y z w");
    assert(r.exit != 0 && r.err.contains("assertion failed: `ensures |r| r > x`"), "the ensures check traps");
    // Clauses that cannot run as checks (`int`/`nat`, spec calls, non-Eq equality, non-Copy `old`).
    let mut b = cli::Batch::new("", "");
    b.flags = String::from_str("-fcontract-checks");
    b.add(
        "a conversion into int",
        "fn f(x: u32) u32 requires x as int < 10 { return x; }\nfn main() i32 { return f(1) as i32; }\n",
        "this contract converts into 'int' or 'nat'",
    );
    b.add(
        "a spec function's call",
        "spec fn s(x: u32) u32 { return x; }\nfn f(x: u32) u32 requires s(x) < 10 { return x; }\nfn main() i32 { return f(1) as i32; }\n",
        "this contract calls a spec function",
    );
    b.add(
        "a sequence's equality",
        "import std::spec::seq as *;\nfn f(v: &mut Vector<u32>, x: u32) ensures v.view() == old(v.view()).push(x) { v.push(x); }\nfn main() i32 { let mut v = Vector::<u32>::new(); f(&mut v, 1); return 0; }\n",
        "this contract compares values of a type without 'eq'",
    );
    b.add(
        "an old value that is not Copy in a run clause",
        "struct P {\n    x: u32,\n    v: Vector<u8>,\n}\nfn c(p: &mut P) requires p.x < 100 ensures p.x == old(*p).x + 1 { p.x += 1; }\nfn main() i32 { let mut p = P { x: 1, v: Vector::<u8>::new() }; c(&mut p); return 0; }\n",
        "'old' in a clause '-fcontract-checks' runs copies its value: 'P' is not 'Copy'",
    );
    h::expect_build_errs(b);
}

// The proof record of a build tree: a later build takes the proofs of each unchanged module from it,
// an edit of a module proves it and its importers again, and a failed proof is never recorded. The
// records every build tree shares give a new project std's proofs, and a budget outside the default is
// part of the key. A cache of its own: the suite's holds other tests' records.
@test
fn proofs_are_recorded_per_module() {
    let p = cli::proj_new();
    let cache = format("{}/cache", p.dir());
    let _env = cli::set_env("SC_CACHE_DIR", &cache);
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/lib.spc", "pub fn inc(x: u32) u32 requires x < 100 ensures |r| r == x + 1 { return x + 1; }\n");
    p.mkfile(
        "src/main.spc",
        "import lib;\nfn twice(x: u32) u32 requires x < 50 ensures |r| r == x + 2 { return lib::inc(lib::inc(x)); }\nfn main() i32 { return twice(3) as i32; }\n",
    );
    let root = p.dir();
    let first = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(first.ok() && first.out_has(", 0 from the proof record"), "the first build proves every module");
    // Another project's tree with an edited root: it proves the root alone; the unchanged `lib` and std
    // take their proofs from the records every tree shares.
    let q = cli::proj_new();
    q.mkfile("build.toml", "bin = \"other\"\nroot = \"src/main.spc\"\n");
    q.mkfile("src/lib.spc", "pub fn inc(x: u32) u32 requires x < 100 ensures |r| r == x + 1 { return x + 1; }\n");
    q.mkfile(
        "src/main.spc",
        "import lib;\nfn twice(x: u32) u32 requires x < 50 ensures |r| r == x + 2 { return lib::inc(lib::inc(x)); }\nfn main() i32 { return twice(4) as i32; }\n",
    );
    let other = cli::superc_env_in(q.dir(), "SC_CEMIT_STATS", "1", "build");
    assert(
        other.ok() && other.out_has("prove: 1 to prove"),
        "a new project takes the unchanged modules' proofs from the shared records",
    );
    // A comment-only edit hits the AST-normalized canonical proof record (0 modules re-proved).
    p.mkfile(
        "src/main.spc",
        "import lib;\n// twice\nfn twice(x: u32) u32 requires x < 50 ensures |r| r == x + 2 { return lib::inc(lib::inc(x)); }\nfn main() i32 { return twice(3) as i32; }\n",
    );
    let comment_only = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(
        comment_only.ok() && comment_only.out_has("prove: 0 to prove"),
        "a comment-only edit hits the canonical proof record",
    );
    // A semantic edit to the root re-proves the root module alone; other modules stay cached.
    p.mkfile(
        "src/main.spc",
        "import lib;\n// twice\nfn twice(x: u32) u32 requires x < 50 ensures |r| r == x + 2 { return lib::inc(lib::inc(x)); }\nfn main() i32 { return twice(5) as i32; }\n",
    );
    let again = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(again.ok() && again.out_has("prove: 1 to prove"), "the other modules take their proofs from the record");
    // build.toml's `prove-steps` is part of the key of each module outside std: those prove again under
    // it, std does not, and the default's records hold once it is gone.
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\nprove-steps = 1\n");
    let starved = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(starved.exit != 0 && starved.out_has("prove: 2 to prove"), "the two modules outside std prove again");
    assert(starved.out_has("raise build.toml's 'prove-steps' (now 1)"), "1 step is too few");
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    let back = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(back.ok() && back.out_has("prove: 0 to prove"), "the default budget's records hold");
    p.mkfile(
        "src/lib.spc",
        "pub fn inc(x: u32) u32 requires x < 100 ensures |r| r == x + 1 || x == 7 { return x + 1; }\n",
    );
    let edited = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(edited.exit != 0 && edited.out_has("prove: 2 to prove"), "the edited module and its importer prove again");
    assert(edited.out_has("cannot prove this 'ensures' clause"), "the importer's proof fails on the weaker ensures");
    let still = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(still.exit != 0 && still.out_has("prove: 1 to prove"), "only the module whose proof failed proves again");
    assert(still.out_has("cannot prove this 'ensures' clause"), "a failed proof is not recorded");
}

// A `@prove_exhaustive` function's module depends on the functions its runs call, not on every module:
// an edit of another function's body proves its own module alone, an edit of a called one proves the
// caller's module again.
@test
fn exhaustive_proofs_record_what_they_run() {
    let p = cli::proj_new();
    let cache = format("{}/cache", p.dir());
    let _env = cli::set_env("SC_CACHE_DIR", &cache);
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/lib.spc", "pub fn sq(x: u8) u32 { return x as u32 * x as u32; }\n");
    p.mkfile("src/other.spc", "pub const K: i32 = 0;\npub fn id(x: u32) u32 { return x; }\n");
    p.mkfile(
        "src/main.spc",
        "import lib;\nimport other;\n@prove_exhaustive\nfn bound(x: u8) {\n    assert(lib::sq(x) <= 65025);\n}\nfn main() i32 { return other::K; }\n",
    );
    let root = p.dir();
    let first = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(first.ok() && first.out_has(", 0 from the proof record"), "the first build proves every module");
    p.mkfile("src/other.spc", "pub const K: i32 = 0;\npub fn id(x: u32) u32 { return x + 0; }\n");
    let other = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(other.ok() && other.out_has("prove: 1 to prove"), "a function the runs do not call proves its module alone");
    p.mkfile("src/lib.spc", "pub fn sq(x: u8) u32 { return x as u32 * x as u32 + 1; }\n");
    let called = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(
        called.exit != 0 && called.out_has("prove: 2 to prove"),
        "an edit of a called function proves the caller again",
    );
}

// A struct's invariant is a fact of each of its values in another module: a proof there uses it.
@test
fn invariants_hold_in_other_modules() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/counter.spc",
        "pub struct Counter\n    invariant self.n <= self.max\n{\n    n: u32,\n    max: u32,\n}\nextend Counter {\n    pub fn new(max: u32) Counter {\n        return Counter { n: 0, max: max };\n    }\n    pub spec fn count(self: &Counter) u32 {\n        return self.n;\n    }\n    pub spec fn limit(self: &Counter) u32 {\n        return self.max;\n    }\n}\n",
    );
    p.mkfile(
        "src/main.spc",
        "import counter as *;\nfn check(c: &Counter) ensures c.count() <= c.limit() {}\nfn wrong(c: &Counter) ensures c.count() < c.limit() {}\nfn main() i32 {\n    let c = Counter::new(3);\n    check(&c);\n    wrong(&c);\n    return 0;\n}\n",
    );
    let r = cli::superc_in(p.dir(), "build");
    assert(r.exit != 0 && r.out_has("main.spc:3:"), "the false ensures is reported");
    assert(!r.out_has("main.spc:2:"), "the invariant proves the true one");
}

// The diagnostics of a build's output: its error, location and note lines.
fn diags(out: str) String {
    let mut s = String::new();
    for line in out.lines() {
        if line.starts_with("error") || line.starts_with("-->") || line.trim_start().starts_with("= note") {
            s.push_str(line);
            s.push_str("\n");
        }
    }
    return s;
}

// The proofs run on several workers and report as one: the same diagnostics, in the same order.
@test
fn parallel_proofs_report_like_one() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        cli::par_sized(
            "fn a(x: u32) u32 ensures |r| r > x { return x; }\nfn b(x: u32) u32 requires x < 9 { return x; }\nfn c(x: u8) bool ensures |r| r { return x != 4; }\nfn main() i32 { return (a(1) + b(20) + c(2) as u32) as i32; }\n",
        ).as_str(),
    );
    let root = p.dir();
    let one = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build --jobs=1");
    let many = cli::superc_env_in(root, "SC_CEMIT_STATS", format("1 {}", cli::NO_JOBSERVER).as_str(), "build --jobs=4");
    assert(one.exit != 0 && one.out_has("for example: x = 4"), "the serial build reports the failed proofs");
    assert(one.out_has(", 1 workers\n") && many.out_has(", 4 workers\n"), "the builds prove on one worker and on four");
    assert(many.exit != 0 && diags(one.text()) == diags(many.text()), "the parallel build reports the same text");
}

// `@prove_exhaustive` names the first failed input by its arguments, in parameter order, and reports
// the same on one worker as on four, whose parts of the inputs run in parallel.
@test
fn exhaustive_proofs_report_like_one() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        cli::par_sized(
            M"(enum Color {
    Red,
    Blue,
}
extend Color {
    @prove_exhaustive
    fn code(self: &Self) u8
        ensures |r| r < 1
    {
        return *self as u8;
    }
}
@prove_exhaustive
fn choose(c: Color, b: bool) u8
    ensures |r| r != 7
{
    return if b && c == Color::Blue { 7 } else { 1 };
}
@prove_exhaustive
fn sum2(a: u8, b: u8) bool
    ensures |r| r
{
    return a as u32 + 2 * b as u32 <= 300;
}
const T: [u8; 299] = [1; 299];
@prove_exhaustive
fn look(i: usize) u8
    requires i < 300
{
    return T[i];
}
@prove_exhaustive
fn neg(x: i8) i8 {
    assert(x != -3, "x");
    return x;
}
@prove_exhaustive
fn spin(x: u8) u8 {
    let mut y = x;
    while y != 200 {
        y = y;
    }
    return y;
}
fn main() i32 {
    return 0;
}
)",
        ).as_str(),
    );
    let root = p.dir();
    let one = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build --jobs=1");
    let many = cli::superc_env_in(root, "SC_CEMIT_STATS", format("1 {}", cli::NO_JOBSERVER).as_str(), "build --jobs=4");
    assert(one.out_has("= note: for example: self = Color::Blue\n"), "an enum by reference names its variant");
    assert(one.out_has("= note: for example: c = Color::Blue, b = true\n"), "an enum and a bool");
    assert(one.out_has("= note: for example: a = 0, b = 151\n"), "the first parameter varies slowest");
    assert(one.out_has("= note: for example: i = 299\n"), "a usize runs over the range its requires gives");
    assert(one.out_has("= note: for example: x = -3\n"), "a signed value");
    assert(one.out_has("= note: for example: x = 0\n"), "the first run that does not end");
    assert(!one.out_has("unused function"), "a function proved by evaluation is used");
    assert(one.out_has(", 1 workers\n") && many.out_has(", 4 workers\n"), "the builds prove on one worker and on four");
    assert(many.exit != 0 && diags(one.text()) == diags(many.text()), "the parallel build reports the same text");
}

// Float proofs: IEEE 754 operations, conversions and the C library's exact functions, each a circuit of
// the value's bits.
fn float_proofs(b: &mut h::ExitBatch) {
    b.add(
        "a product's bounds and a saturating conversion",
        M"(fn scale(x: f32) i32
    requires x >= 0.0 && x <= 1.0
    ensures |r| r >= 0 && r <= 100
{
    return (x * 100.0) as i32;
}
fn main() i32 {
    return scale(0.42);
}
)",
        42,
    );
    b.add(
        "a square root's unchecked conversion",
        M"(fn root(n: u32) u32
    ensures |r| r <= 65536
{
    return unsafe (n as f64).sqrt().to_int_unchecked::<u32>();
}
fn main() i32 {
    return root(1764) as i32;
}
)",
        42,
    );
    b.add(
        "a NaN takes the branch whose comparison fails",
        M"(fn clamp01(x: f64) f64
    ensures |r| r >= 0.0 && r <= 1.0
{
    if !(x >= 0.0) {
        return 0.0;
    }
    if x > 1.0 {
        return 1.0;
    }
    return x;
}
fn main() i32 {
    return (clamp01(0.42) * 100.0 + 0.5) as i32;
}
)",
        42,
    );
    b.add(
        "a fused multiply-add, a rounding, a widening and back, a negation",
        M"(fn f(x: f64) f64
    requires x == 2.0
    ensures |r| r == 42.0
{
    return x.mul_add(20.0, 1.5).round();
}
fn wide(x: f32) f32
    ensures |r| r == x || x != x
{
    return (x as f64) as f32;
}
fn neg(x: f32) f32
    ensures |r| r.abs() == x.abs() || x != x
{
    return -x;
}
fn main() i32 {
    return f(2.0) as i32 + wide(0.0) as i32 + neg(0.0) as i32;
}
)",
        42,
    );
}

// Claims a SAT search over the circuits alone does not reach: the facts of rounded operations relate a
// result to its operands, to its kind's other results and to its operands' bounds; `Float<E, F, FAMILY>`
// (std's total order, the FINITE_ONLY family's saturation) proves as the built-in floats do.
fn float_relations(b: &mut h::ExitBatch) {
    b.add(
        "a sum grows with a nonnegative addend and keeps its operands' order",
        M"(fn grow(x: f32, y: f32) f32
    requires y >= 0.0 && x.is_finite() && y.is_finite()
    ensures |r| r >= x
{
    return x + y;
}
fn keep(x: f64, y: f64, z: f64) bool
    requires x <= y && x.is_finite() && y.is_finite() && !z.is_nan()
    ensures |r| r
{
    return x + z <= y + z;
}
fn main() i32 {
    return grow(40.0, 2.0) as i32 + keep(1.0, 2.0, 3.0) as i32 - 1;
}
)",
        42,
    );
    b.add(
        "a product by at least one, and a remainder below its divisor",
        M"(fn times(x: f64, y: f64) f64
    requires x >= 0.0 && y >= 1.0 && x.is_finite() && y.is_finite()
    ensures |r| r >= x
{
    return x * y;
}
fn rem(x: f32, y: f32) f32
    requires x.is_finite() && y.is_finite() && y != 0.0
    ensures |r| r.abs() < y.abs() && r.abs() <= x.abs()
{
    return x % y;
}
fn main() i32 {
    return times(20.0, 2.0) as i32 + rem(-7.5, 2.0) as i32 + 3;
}
)",
        42,
    );
    b.add(
        "a polynomial's bounds from its operands' intervals",
        M"(fn cubic(x: f64) f64
    requires x >= 0.0 && x <= 1.0
    ensures |r| r >= 0.0 && r <= 4.0
{
    return x * x * x + 2.0 * x * x + x;
}
fn main() i32 {
    return (cubic(1.0) * 10.0) as i32 + 2;
}
)",
        42,
    );
    b.add(
        "f16 in std's total order, and f8e4m3fn's saturating product",
        M"(fn lower(x: f16, y: f16) f16
    requires y <= f16::zero() && x.is_finite() && y.is_finite()
    ensures |r| r <= x || r.is_zero()
{
    return x + y;
}
fn square(x: f8e4m3fn) f8e4m3fn
    requires x.is_finite()
    ensures |r| r.is_finite()
{
    return x * x;
}
fn main() i32 {
    let a = lower(f16::from_f32(44.0), f16::from_f32(-2.0)).to_f32();
    let s = square(f8e4m3fn::from_f32(448.0)).to_f32();
    return a as i32 + (s - 448.0) as i32;
}
)",
        42,
    );
    b.add(
        "wide integer bit_length, limb, wrapping ops, T_CLZ, and float_bits proofs",
        M"(fn clz_and_bits(x: u32) usize
    ensures |r| r == 32
{
    let w = UInt::<32>::from_u64(x);
    return x.leading_zeros() + w.bit_length();
}
fn wide_limb_roundtrip(x: u64) u64
    ensures |r| r == x
{
    let mut w = UInt::<64>::zero();
    w.set_limb(0, x);
    let one = UInt::<64>::one();
    let q = w.wrapping_add(&one).wrapping_sub(&one);
    return q.limb(0);
}
fn float_bits_roundtrip(x: f32) bool
    requires !x.is_nan()
    ensures |r| r
{
    return f32_from_bits(f32_bits(x)) == x;
}
fn main() i32 {
    let a = clz_and_bits(12345);
    let b = wide_limb_roundtrip(10);
    if !float_bits_roundtrip(1.5) {
        return 1;
    }
    return a as i32 + b as i32;
}
)",
        42,
    );
    b.add(
        "soft-float bit equivalence and clamp/min/max/signum contracts",
        M"(fn my_e5m2_is_nan(x: f8e5m2) bool
    ensures |r| r == x.is_nan()
{
    let raw = x.to_raw().to_u64();
    let exp = raw >> 2 & 0x1F;
    let frac = raw & 3;
    return exp == 31 && frac != 0;
}
fn clamped_f16(x: f16) f16
    requires !x.is_nan()
    ensures |r| !r.is_nan()
{
    let lo = f16::from_f32(-1.0);
    let hi = f16::from_f32(1.0);
    return x.clamp(&lo, &hi);
}
fn main() i32 {
    if !my_e5m2_is_nan(f8e5m2::nan()) || my_e5m2_is_nan(f8e5m2::one()) {
        return 1;
    }
    let c = clamped_f16(f16::from_f32(5.0)).to_f32();
    let z = f16::neg_zero();
    let m = f16::zero().min(&z);
    if !m.is_negative() {
        return 2;
    }
    return c as i32 + 41;
}
)",
        42,
    );
    b.add(
        "const-expr generic arguments and wide integer returns in contracts",
        M"(struct Buf<const N: usize> {
    data: [u64; (N + 1) / 2],
}
extend<const N: usize> Buf<N> {
    fn half_len(self: &Buf<N>) usize
        requires N < usize::MAX
        ensures |r| r == (N + 1) / 2
    {
        return (N + 1) / 2;
    }
}
fn doubled_len<const M: usize>(x: &Buf<{M * 2}>) usize
    requires M >= 1 && M <= 1024
    ensures |r| r == M
{
    return x.half_len();
}
fn keep_slot0(v: u64, i: usize) u64
    requires i >= 1 && i < 4
    ensures |r| r == v
{
    let mut a: [u64; 4] = [0; 4];
    a[0] = v;
    a[i] = 99;
    return a[0];
}
fn wide_roundtrip(v: i64) u64
    ensures |r| r == v as u64
{
    let w = Int::<256>::from(v);
    return w.limb(0);
}
fn main() i32 {
    let b = Buf::<6> { data: [0; 3] };
    let n = doubled_len::<3>(&b);
    let u = wide_roundtrip(keep_slot0(39, 2) as i64);
    return (n + u as usize) as i32;
}
)",
        42,
    );
}

@test
fn exit_cases_03() {
    let mut b = h::ExitBatch::new();
    float_proofs(&mut b);
    float_relations(&mut b);
    theory_proofs(&mut b);
    bit_proofs(&mut b);
    b.run();
}

// Discharged obligations stamp every proved scalar, slice-SIMD, and lane-SIMD check (including
// `x + (b as u32)` inside a function with `forall` contracts) so emitted C drops every proved bounds
// check (native LIR lowering drops `RVF_NUW`/`RVF_NSW` arithmetic checks as well, tested in `bce_test`).
@test
fn proved_scalar_and_simd_obligations_elide_all_checks() {
    let src = M"(import std::simd;

pub fn bool_add_with_quant(xs: []u32, i: usize, b: bool) u32
    requires i < xs.len() && forall k in 0..xs.len() { xs[k] <= 1000 }
    ensures |r| r <= 1001
{
    return xs[i] + (b as u32);
}

pub fn simd_slice_and_lanes(src: []u32, dst: []mut u32, j: usize, a: u32, b: u32)
    requires src.len() >= 4 && dst.len() >= 4 && j <= src.len() - 4 && j <= dst.len() - 4 && a <= 1000 && b <= 1000
{
    let loaded = simd::load::<u32, 4>(src, j);
    let va = u32x4::splat(a);
    let vb = u32x4::splat(b);
    let sum = va + vb;
    let diff = (va + vb) - va;
    let pick = va.equal(vb).choose(sum, diff);
    let swz = simd::swizzle::<u32, 4>(pick, [3, 2, 1, 0]);
    simd::store(dst, j, swz.min(loaded));
}

fn main() i32 {
    let a: [u32; 4] = [10, 20, 30, 40];
    let mut dst: [u32; 4] = [0; 4];
    simd_slice_and_lanes(a, dst, 0, 100, 200);
    return (bool_add_with_quant(a, 1, true) != 21 || dst[0] != 10) as i32;
}
)";
    let c = h::compile_c(src);
    assert(c.ok(), "proved scalar and SIMD functions compile cleanly");
    let code = unsafe str::from_cstr(c.code);
    let f1 = h::c_fn(code, "bool_add_with_quant(Slice__u32 xs, size_t i, bool b) {");
    assert(f1.len() != 0, "bool_add_with_quant emitted");
    assert(!f1.contains("__sc_bounds"), "bool_add_with_quant drops bounds checks");
    let f2 = h::c_fn(code, "simd_slice_and_lanes__r(");
    assert(f2.len() != 0, "simd_slice_and_lanes emitted");
    assert(
        !f2.contains("__sc_bounds") && !f2.contains("__sc_fits"),
        "simd_slice_and_lanes drops SIMD slice bounds checks",
    );
}

// Contract-free Wagner-Fischer Levenshtein: all 3 loop invariants (permuted slice lengths,
// `left <= i + 1 + j` difference bound, and row buffer element upper bound `<= 0xFFFFFFFE`) are
// inferred without user loop invariants or refinement cell types, leaving only the entry length guard.
@test
fn levenshtein_inferred_proofs_elide_loop_checks() {
    let src = M"(const LEN_MAX: usize = 0xFFFFFFFD;

fn distance(s1: str, s2: str) u32
    panics if s1.len() > LEN_MAX || s2.len() > LEN_MAX
{
    let (cols, rows) = if s1.len() <= s2.len() {
        (s1, s2)
    } else {
        (s2, s1)
    };
    let m = cols.len();
    let n = rows.len();
    if n > LEN_MAX {
        panic("string too long");
    }
    let mut prev_row = Vector::<u32>::new();
    let mut curr_row = Vector::<u32>::new();
    prev_row.assign_fill(m + 1, 0);
    curr_row.assign_fill(m + 1, 0);
    let mut prev = prev_row.as_mut_slice();
    let mut curr = curr_row.as_mut_slice();
    for j in 0..=m {
        prev[j] = j as u32;
    }
    for i in 0..n {
        let c = rows.byte_at(i);
        let mut left: u32 = (i + 1) as u32;
        curr[0] = left;
        let mut diag: u32 = prev[0];
        for j in 0..m {
            let up = prev[j + 1];
            let sub = diag + (cols.byte_at(j) != c) as u32;
            left = (up + 1).min(left + 1).min(sub);
            curr[j + 1] = left;
            diag = up;
        }
        let filled = curr;
        curr = prev;
        prev = filled;
    }
    return prev[m];
}

fn main() i32 {
    return (distance("kitten", "sitting") != 3) as i32;
}
)";
    let c = h::compile_c(src);
    assert(c.ok(), "contract-free Levenshtein proves cleanly");
    let code = unsafe str::from_cstr(c.code);
    let f = h::c_fn(code, "uint32_t distance(");
    assert(f.len() != 0, "distance emitted");
    assert(
        !f.contains("__sc_bounds") && !f.contains("add_overflow") && !f.contains("sub_overflow"),
        "distance elides all bounds and arithmetic overflow checks via inferred proofs",
    );
}

// Bounded-step inductive accumulator proofs on local scalars and local fixed-size array elements
// (including outer-loop array framing over large `[0; 10000]` arrays) discharge overflow obligations
// without user loop invariants, while rejecting sums whose upper bound can exceed `u32::MAX`.
@test
fn gap8_inductive_accumulator_scalar_and_array() {
    let ok_src = M"(fn scalar_acc(u: u32) u32
    requires u >= 1 && u <= 10000
{
    let mut s: u32 = 0;
    for j in 0..10000u32 {
        s = s + j % u;
    }
    return s + 9999;
}

fn arr_nested(u: u32) u32
    requires u >= 1 && u <= 10000
{
    let mut a: [u32; 10000] = [0; 10000];
    for i in 0..10000usize {
        for j in 0..10000u32 {
            a[i] = a[i] + j % u;
        }
        a[i] += 9999;
    }
    return a[0];
}

fn main() i32 {
    return (scalar_acc(40) != arr_nested(40)) as i32;
}
)";
    h::expect_exit("bounded-step scalar and nested array accumulators prove cleanly", ok_src, 0);

    let bad_src = M"(fn arr_overflow(u: u32) u32
    requires u >= 1 && u <= 10000
{
    let mut a: [u32; 10000] = [0; 10000];
    for i in 0..10000usize {
        for j in 0..1000000u32 {
            a[i] = a[i] + j % u;
        }
    }
    return a[0];
}
fn main() i32 { return arr_overflow(10000) as i32; }
)";
    h::expect_build_err(
        "accumulator whose bound exceeds u32::MAX is rejected",
        bad_src,
        "cannot prove that this operation does not overflow",
    );
}

// Wrapping nanosecond conversion (`sc_rt_now_ns` pattern) emits no checked multiply or add traps.
@test
fn gap7_now_ns_no_overflow_traps() {
    let src = M"(@noinline
pub fn ts_to_ns(sec: i64, nsec: i64) u64 {
    return (sec as u64).wrapping_mul(1000000000).wrapping_add(nsec as u64);
}

fn main() i32 {
    return (ts_to_ns(1, 5) != 1000000005u64) as i32;
}
)";
    let c = h::compile_c(src);
    assert(c.ok(), "wrapping timestamp arithmetic compiles cleanly");
    let code = unsafe str::from_cstr(c.code);
    let f = h::c_fn(code, "uint64_t ts_to_ns(");
    assert(f.len() != 0, "ts_to_ns emitted");
    assert(!f.contains("__sc_mul_u64") && !f.contains("__sc_add_u64"), "ts_to_ns emits no checked multiply or add");
}

// Float-lane SIMD, symbolic-N SIMD, Mask bit/lane semantics, bitcast + swizzle_or_zero + const LUT,
// unaligned slice load/store, full-slice mut-to-const views, and type_info type-identity bridges.
@test
fn simd_prover_float_symbolic_lut_and_type_id() {
    let ok_src = M"(import std::simd as simd;
import std::spec::seq as *;

const TEST_PERM4: [u8; 32] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11,
];

const fn f32x4_abs_nonneg(v: f32x4) f32x4
    requires !v[0].is_nan() && !v[1].is_nan() && !v[2].is_nan() && !v[3].is_nan()
    ensures |r| r[0] >= 0.0f32 && r[1] >= 0.0f32 && r[2] >= 0.0f32 && r[3] >= 0.0f32
{
    return v.abs();
}

const fn f32x4_cmp_choose(a: f32x4, b: f32x4) f32x4
    ensures |r| r[0].to_bits() == (if a[0] < b[0] { a[0] } else { b[0] }).to_bits()
{
    return a.less_than(b).choose(a, b);
}

const fn sym_f32_add<const N: usize>(a: Simd<f32, N>, b: Simd<f32, N>, i: usize) f32
    requires i < N
    ensures |r| r.to_bits() == (a[i] + b[i]).to_bits()
{
    let c = a + b;
    return c[i];
}

const fn sym_i32_min<const N: usize>(a: Simd<i32, N>, b: Simd<i32, N>, i: usize) i32
    requires i < N
    ensures |r| r <= a[i] && r <= b[i] && (r == a[i] || r == b[i])
{
    let c = a.min(b);
    return c[i];
}

const fn mask_any_eq(a: i32x4, b: i32x4) bool
    ensures |r| r == (a[0] > b[0] || a[1] > b[1] || a[2] > b[2] || a[3] > b[3])
{
    return a.greater_than(b).any();
}

const fn lut_perm_test<T: SimdElement>(cur: Simd<T, 4>, flip: bool) Simd<T, 4>
    requires sizeof(T) == 4
    ensures |r| (flip ==> (r[0] == cur[1] && r[1] == cur[0] && r[2] == cur[3] && r[3] == cur[2]))
        && (!flip ==> (r[0] == cur[0] && r[1] == cur[1] && r[2] == cur[2] && r[3] == cur[3]))
{
    let idx: usize = if flip { 1usize } else { 0usize };
    let perm = unsafe simd::load_unaligned::<u8, 16>((&TEST_PERM4[0]) as *const u8 + idx * 16);
    return simd::swizzle_or_zero(cur.bitcast::<u8, 16>(), perm).bitcast::<T, 4>();
}

const fn raw_load_store_roundtrip(v: []mut u32, off: usize)
    requires off <= v.len() && 4 <= v.len() - off
    ensures v.view().len() == old(v.view()).len()
    ensures v.view()[off as int] == old(v.view())[off as int]
    ensures v.view()[off as int + 3] == old(v.view())[off as int + 3]
{
    let x = unsafe simd::load_unaligned::<u32, 4>(v.ptr + off);
    unsafe simd::store_unaligned::<u32, 4>(v.ptr + off, x);
}

const fn mut_to_const_view<T: Ord>(v: []mut T) bool
    ensures |r| r == seq_sorted(v.view())
{
    let cv = unsafe Slice::<T> { ptr: v.ptr, len: v.len };
    return cv.is_sorted();
}

const fn inner_u32_first(v: []u32) u32
    requires v.len() > 0
    ensures |r| r == v.view()[0]
{
    return v[0];
}

const fn sym_mask_any_none<const N: usize>(m: Mask<N>) bool
    ensures |r| r == exists i in 0..N { m.get(i) }
    panics if false
{
    return !m.none();
}

const fn bridge_read<T>(v: []T) T
    requires v.len() > 0
    requires sizeof(T) == sizeof(u32)
    requires Reflect::type_info::<T>().kind == TypeTag::Uint && Reflect::type_info::<T>().name.len() <= 3
    ensures |r| r == v.view()[0]
{
    let sv = unsafe Slice::<u32> { ptr: v.ptr as *const u32, len: v.len };
    let res = inner_u32_first(sv);
    return unsafe *(&res as *const u32 as *const T);
}

fn main() i32 {
    let a = f32x4::from_array([-1.0f32, 2.0f32, -3.0f32, 4.0f32]);
    let b = f32x4::from_array([1.0f32, 1.0f32, 1.0f32, 1.0f32]);
    let ab = f32x4_abs_nonneg(a);
    let cc = f32x4_cmp_choose(a, b);
    let s1 = sym_f32_add::<4>(a, b, 1);
    let m1 = sym_i32_min::<4>(i32x4::from_array([1, 5, 3, 4]), i32x4::from_array([2, 2, 2, 2]), 1);
    let ma = mask_any_eq(i32x4::from_array([1, 5, 3, 4]), i32x4::from_array([2, 2, 2, 2]));
    let lp = lut_perm_test::<u32>(Simd::<u32, 4>::from_array([10, 20, 30, 40]), true);
    let mut arr: [u32; 4] = [1, 2, 3, 4];
    raw_load_store_roundtrip(&mut arr[0..4], 0);
    let ok_s = mut_to_const_view::<u32>(&mut arr[0..4]);
    let br = bridge_read::<u32>(&arr[0..4]);
    let sm = sym_mask_any_none::<4>(i32x4::from_array([1, 2, 3, 4]).equal(i32x4::from_array([0, 2, 0, 0])));
    if ab[0] != 1.0f32 || cc[0] != -1.0f32 || s1 != 3.0f32 || m1 != 2 || !ma || lp[0] != 20 || !ok_s || br != 1 || !sm {
        return 1;
    }
    return 0;
}
)";
    h::expect_exit("SIMD float, symbolic-N, LUT, and type_info proofs verify and run cleanly", ok_src, 0);

    // Negative check: omitting name.len() <= 3 allows usize/u64 ambiguity so type-identity bridge must fail.
    let bad_bridge = M"(import std::spec::seq as *;
const fn inner_u64_first(v: []u64) u64
    requires v.len() > 0
    ensures |r| r == v.view()[0]
{
    return v[0];
}

const fn bad_bridge_read<T>(v: []T) T
    requires v.len() > 0
    requires sizeof(T) == sizeof(u64)
    requires Reflect::type_info::<T>().kind == TypeTag::Uint
    ensures |r| r == v.view()[0]
{
    let sv = unsafe Slice::<u64> { ptr: v.ptr as *const u64, len: v.len };
    let res = inner_u64_first(sv);
    return unsafe *(&res as *const u64 as *const T);
}

fn main() i32 {
    let a: [u64; 1] = [7];
    return (bad_bridge_read::<u64>(&a[0..1]) != 7) as i32;
}
)";
    h::expect_build_err(
        "type_info bridge without name.len() <= 3 is rejected",
        bad_bridge,
        "cannot prove this 'ensures' clause",
    );

    // Negative check: wrong float SIMD abs ensures without !is_nan() must fail.
    let bad_f32_abs = M"(const fn bad_abs(v: f32x4) f32x4
    ensures |r| r[0] >= 0.0f32
{
    return v.abs();
}
fn main() i32 {
    let r = bad_abs(f32x4::splat(1.0f32));
    return (r[0] < 0.0f32) as i32;
}
)";
    h::expect_build_err(
        "f32x4 abs >= 0 without !is_nan() is rejected",
        bad_f32_abs,
        "cannot prove this 'ensures' clause",
    );
}

// Per-item (`DefId`) proof caching inside modified modules: editing 1 lemma re-proves only that item,
// inserting a lemma at line 1 preserves downstream hits, failed items are never cached, and callee
// contract or transparent spec fn edits invalidate dependents soundly.
@test
fn per_item_proof_cache_incremental_and_soundness() {
    let p = cli::proj_new();
    let cache = format("{}/cache", p.dir());
    let _env = cli::set_env("SC_CACHE_DIR", &cache);
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    let mk_src = |top: str, spec_base: str, succ_ens: str, a_ens: str, a_body: str| {
        return format(
            "{}spec fn padd(a: nat, b: nat) nat\n    decreases a\n{{\n    return if a == 0 {{ {} }} else {{ 1 + padd(a - 1, b) }};\n}}\n\nlemma padd_zero(a: nat)\n    ensures padd(a, 0) == a\n    decreases a\n{{\n    if a > 0 {{ padd_zero(a - 1); }}\n}}\n\nlemma padd_succ(a: nat, b: nat)\n    ensures {}\n    decreases a\n{{\n    if a > 0 {{ padd_succ(a - 1, b); }}\n}}\n\nlemma padd_comm(a: nat, b: nat)\n    ensures padd(a, b) == padd(b, a)\n    decreases a\n{{\n    if a == 0 {{\n        padd_zero(b);\n    }} else {{\n        padd_comm(a - 1, b);\n        padd_succ(b, a - 1);\n    }}\n}}\n\nlemma indep_a(x: int)\n    requires x >= 0\n    ensures {}\n{{{}}}\n\nlemma indep_b(x: int)\n    requires x >= 2\n    ensures x >= 1\n{{}}\n\nfn main() i32 {{ return 0; }}\n",
            top,
            spec_base,
            succ_ens,
            a_ens,
            a_body,
        );
    };
    let base_src = mk_src("", "b", "1 + padd(a, b) == padd(a, 1 + b)", "x + 1 >= 1", "");
    p.mkfile("src/main.spc", &base_src);
    let root = p.dir();

    // 1. Cold build populates both module and per-item proof caches.
    let r1 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(r1.ok() && r1.out_has(", 0 from the proof record"), "cold build proves all modules");

    // 2. Edit 1 independent lemma's body: only that 1 item re-proves; the other 6 items hit cache.
    let edited_a = mk_src("", "b", "1 + padd(a, b) == padd(a, 1 + b)", "x + 1 >= 1", "\n    let _t: int = x;\n");
    p.mkfile("src/main.spc", &edited_a);
    let r2 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(
        r2.ok() && r2.out_has("prove: 1 to prove") && r2.out_has("prove items: 1 to prove, 6 from the item cache"),
        "editing 1 lemma re-proves only that 1 item",
    );

    // 3. Insert a brand new lemma at line 1: symbol-based hashing preserves all 7 existing item hits.
    let top_l = "lemma inserted_top(z: int) requires z > 0 ensures z >= 1 {}\n\n";
    let inserted = mk_src(top_l, "b", "1 + padd(a, b) == padd(a, 1 + b)", "x + 1 >= 1", "\n    let _t: int = x;\n");
    p.mkfile("src/main.spc", &inserted);
    let r3 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(
        r3.ok() && r3.out_has("prove: 1 to prove") && r3.out_has("prove items: 1 to prove, 7 from the item cache"),
        "inserting a lemma at line 1 preserves cache hits for all downstream items",
    );

    // 4. Soundness: breaking 1 lemma fails immediately and is never cached across retries.
    let broken_a = mk_src(top_l, "b", "1 + padd(a, b) == padd(a, 1 + b)", "x + 1 >= 99", "\n    let _t: int = x;\n");
    p.mkfile("src/main.spc", &broken_a);
    let r4 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(
        r4.exit != 0 && r4.out_has("cannot prove this 'ensures' clause") && r4.out_has(
            "prove items: 1 to prove, 7 from the item cache",
        ),
        "breaking 1 lemma fails while keeping untouched items cached",
    );
    let r4b = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(
        r4b.exit != 0 && r4b.out_has("cannot prove this 'ensures' clause") && r4b.out_has(
            "prove items: 1 to prove, 7 from the item cache",
        ),
        "a failed item is never cached on retry",
    );

    // 5. Soundness: weakening a callee lemma's `ensures` invalidates and rejects its caller.
    let weak_callee = mk_src(
        top_l,
        "b",
        "1 + padd(a, b) == padd(a, 1 + b) || a == 7",
        "x + 1 >= 1",
        "\n    let _t: int = x;\n",
    );
    p.mkfile("src/main.spc", &weak_callee);
    let r5 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(
        r5.exit != 0 && r5.out_has("cannot prove this 'ensures' clause"),
        "weakening a callee lemma contract invalidates its caller",
    );

    // 6. Soundness: editing a transparent `spec fn`'s body invalidates and rejects lemmas depending on it.
    let broken_spec = mk_src(
        top_l,
        "b + 1",
        "1 + padd(a, b) == padd(a, 1 + b)",
        "x + 1 >= 1",
        "\n    let _t: int = x;\n",
    );
    p.mkfile("src/main.spc", &broken_spec);
    let r6 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(
        r6.exit != 0 && r6.out_has("cannot prove this 'ensures' clause"),
        "editing a transparent spec fn body invalidates dependent lemmas",
    );
}
