// Heap ownership, allocator contracts, struct invariants, and B-tree ownership
// `ExitBatch` proof tests.
import tests::harness as h;

@test
fn exit_cases_02() {
    let mut b = h::ExitBatch::new();
    invariant_proofs(&mut b);
    allocator_proofs(&mut b);
    heap_proofs(&mut b);
    prover_btree_proofs(&mut b);
    b.run();
}

// The facts the allocator contracts and their containers need: a `&self` call of a generic struct keeps
// its members, a bit count's facts at the last attempt, union members as one set of bytes, a slice
// literal's length, a clause's `const fn` over constants, an invariant of two disjunctive clauses kept
// by a member update, a byte size from a helper's `ensures`, a loop that calls a clause's `const fn`.
fn allocator_proofs(b: &mut h::ExitBatch) {
    b.add(
        "a shared call of a generic struct and a power of two from the leading zeros",
        M"(import std::spec::seq as *;

struct S<T>
    invariant block(self.p).len() == self.a as int && self.n <= self.a
{
    a: usize,
    n: usize,
    @owned
    p: *mut T,
}

extend<T> S<T> {
    fn get(self: &S<T>, k: usize) usize
        requires self.a > 0 && k <= self.a
        ensures |r| r < self.a
    {
        return k % self.a;
    }

    fn two(self: &mut S<T>, i: usize, j: usize) usize {
        if i >= self.n || j >= self.n {
            panic("out");
        }
        let x = self.get(i);
        let y = self.get(j);
        return x + y;
    }
}

const fn next_pow2(n: usize, limit: usize) usize
    requires limit >= 1 && (limit & (limit - 1)) == 0 && n <= limit
    ensures |r| r >= n && r >= 1 && (r & (r - 1)) == 0 && r <= limit
{
    if n <= 1 {
        return 1;
    }
    return 1 as usize << sizeof(usize) * 8 - (n - 1).leading_zeros();
}

fn main() i32 {
    let mut s = S::<u32> { a: 0, n: 0, p: null };
    let _ = s;
    return next_pow2(5, 8) as i32 - 8;
}
)",
        0,
    );
    b.add(
        "union members that share bytes and a slice literal's length",
        M"(struct L {
    ptr: *mut u8,
    len: usize,
    cap: usize,
}

struct M {
    data: [u8; sizeof(L) - 1],
    len: u8,
}

union R {
    large: L,
    small: M,
}

const BIG: usize = 1 << sizeof(usize) * 8 - 1;

fn large_after_cap(c: usize) bool
    requires c < BIG
    ensures |r| r
{
    let mut u = R { small: M { len: 0 } };
    unsafe u.large.ptr = null;
    unsafe u.large.len = 0;
    unsafe u.large.cap = c | BIG;
    return (unsafe u.small.len & 0x80) != 0;
}

fn small_cap(n: u8) usize
    requires n < 24
    ensures |r| r < BIG
{
    let u = R { small: M { len: n } };
    return unsafe u.large.cap;
}

union U {
    a: u32,
    b: u32,
}

fn same_bytes(x: u32) u32
    ensures |r| r == x
{
    let mut u = U { b: 7 };
    unsafe u.a = x;
    return unsafe u.b;
}

fn take(s: []u32) usize
    requires s.len <= 4
    ensures |r| r == s.len
{
    return s.len;
}

fn literal_len(p: *const u32, n: usize) usize
    requires n <= 4
    ensures |r| r == n
{
    return take(unsafe Slice::<u32> { ptr: p, len: n });
}

fn main() i32 {
    let a: [u32; 2] = [1, 2];
    // The small form's length is the top byte of the large form's capacity, at every pointer width.
    let top = small_cap(2) >> sizeof(usize) * 8 - 8;
    return large_after_cap(3) as i32 + top as i32 + same_bytes(1) as i32 - 4 + literal_len(&a[0], 2) as i32 - 2;
}
)",
        0,
    );
    b.add(
        "a ring buffer over an allocator: byte sizes, a moved head, a copy loop",
        M"(import std::spec::seq as *;

extern "C" {
    fn memmove(dst: *mut void, src: *const void, n: usize) *mut void;
}

struct S<T, A: Allocator = Global>
    invariant self.len <= self.cap && block(self.p).len() >= self.cap as int && self.head < self.cap.max(1)
    invariant self.cap <= S::<T, A>::max_cap() && (sizeof(T) != 0 || self.cap == 1)
    invariant sizeof(T) == 0 || self.cap == 0 || A::owns(self.p, S::<T, A>::bytes(self.cap), alignof(T))
{
    @owned
    p: *mut T,
    head: usize,
    len: usize,
    cap: usize,
    alloc: A,
}

extend<T, A: Allocator> S<T, A> {
    const fn max_cap() usize
        ensures |r| r >= 1 && (r & (r - 1)) == 0
        ensures |r| sizeof(T) == 0 && r == 1 || sizeof(T) != 0 && r as int <= isize::MAX as int / sizeof(T) as int
    {
        if sizeof(T) == 0 {
            return 1;
        }
        let m = isize::MAX as usize / sizeof(T);
        return 1 as usize << sizeof(usize) * 8 - 1 - m.leading_zeros();
    }

    const fn bytes(n: usize) usize
        requires n <= S::<T, A>::max_cap()
        ensures |r| r as int == n as int * sizeof(T) as int && r as int <= isize::MAX as int
    {
        return n * sizeof(T);
    }
}

extend<T, A: Allocator> S<T, A> {
    fn with_cap(mut alloc: A, cap: usize) S<T, A>
        panics if sizeof(T) != 0 && cap > S::<T, A>::max_cap()
        ensures |r| r.len == 0 && (sizeof(T) == 0 || r.cap >= cap)
    {
        if sizeof(T) == 0 {
            return S::<T, A> { p: dangling::<T>(), head: 0, len: 0, cap: 1, alloc: alloc };
        }
        if cap == 0 {
            return S::<T, A> { p: dangling::<T>(), head: 0, len: 0, cap: 0, alloc: alloc };
        }
        if cap > S::<T, A>::max_cap() {
            panic("capacity");
        }
        let p = (unsafe alloc.alloc(S::<T, A>::bytes(cap), alignof(T))) as *mut T;
        return S::<T, A> { p: p, head: 0, len: 0, cap: cap, alloc: alloc };
    }

    fn push_front(self: &mut S<T, A>, v: T)
        requires self.len < self.cap
        ensures self.cap == old(self.cap)
    {
        self.head = if self.head == 0 {
            self.cap - 1
        } else {
            self.head - 1
        };
        unsafe self.p[self.head] = v;
        self.len += 1;
    }

    fn shift(self: &mut S<T, A>, src: usize, dst: usize, n: usize)
        requires src < self.cap && dst < self.cap && n <= self.cap
    {
        let cap = self.cap;
        let mut left = n;
        let mut s = src;
        let mut t = dst;
        while left > 0
            invariant s < cap && t < cap && cap <= S::<T, A>::max_cap()
        {
            let c = left.min(cap - s.max(t));
            unsafe memmove(self.p + t, self.p + s, S::<T, A>::bytes(c));
            s = (s + c) % cap;
            t = (t + c) % cap;
            left -= c;
        }
    }
}

extend<T, A: Allocator> S<T, A> as Free {
    fn free(self: &mut S<T, A>) {
        if sizeof(T) != 0 && self.cap != 0 {
            unsafe self.alloc.dealloc(self.p, S::<T, A>::bytes(self.cap), alignof(T));
        }
    }
}

struct Q
    invariant self.cap <= Q::mc()
{
    cap: usize,
}

extend Q {
    const fn mc() usize {
        return isize::MAX as usize / sizeof(u64);
    }
}

fn main() i32 {
    let mut s = S::<u32, Global>::with_cap(Global {}, 4);
    s.push_front(7);
    s.shift(0, 1, 1);
    let q = Q { cap: 4 };
    return s.len as i32 + q.cap as i32 - 5;
}
)",
        0,
    );
}

// Heap ownership the proofs give: counted units (`rc_share`), a handoff (`pre_of`), a chain of records
// each holding the next, two arrays of one record from two allocations, writes through a pointer that
// later reads see, a static's invariant holding its block, a block kept across a call that borrows
// another field, an overwrite whose old value's destructor may panic (the place then holds the new value),
// and quantified claims of distinct holders where a panic may unwind. Each run's leak check frees every
// block once.
fn heap_proofs(b: &mut h::ExitBatch) {
    b.add(
        "an overwrite whose old value's destructor may panic",
        M"(struct B
    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8)
{
    p: *mut u64,
}
fn tick(n: u32) u32 {
    return n + 1;
}
extend B as Free {
    fn free(self: &mut B) {
        let mut g = Global {};
        unsafe g.dealloc(self.p as *mut void, 8, 8);
        let _ = tick(4000000000);
    }
}
fn make() B {
    let mut g = Global {};
    let q = unsafe g.alloc(8, 8) as *mut u64;
    if q == null {
        panic("out of memory");
    }
    return B { p: q };
}
fn reset(x: &mut B) {
    *x = make();
}
fn main() i32 {
    let mut b = make();
    reset(&mut b);
    return 0;
}
)",
        0,
    );
    b.add(
        "the quantified claims of a call's result and of values a loop carries, where a drop may panic",
        M"(import std::spec::seq as *;
struct QN {
    v: u64,
    ghost gi: int,
}
struct QS
    invariant forall i in 0..self.ns.len() { Global::owns(self.ns[i] as *mut void, 16, 8) && unsafe (*self.ns[i]).gi == i }
{
    n: u64,
    ghost ns: Seq<*mut QN>,
}
fn tick(n: u32) u32 {
    return n + 1;
}
extend QS as Free {
    fn free(self: &mut QS) {
        let _ = tick(9);
    }
}
fn step(h: QS) QS {
    let _ = tick(7);
    return h;
}
fn make() QS {
    let _ = tick(3);
    let mut h = QS { n: 0 };
    ghost h.ns = Seq::<*mut QN>::empty();
    return h;
}
fn after_loop(t: &mut QS, a: QS, b: QS) {
    let mut x = a;
    let mut y = b;
    let mut i: u32 = 0;
    while i < 3 {
        x = step(x);
        y = step(y);
        i += 1;
    }
    *t = make();
}
fn beside(t: &mut QS, a: QS) {
    let x = a;
    *t = make();
}
fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "the reference a const fn returns on its one returning path",
        M"(const fn key_of<K, V>(o: &Option<(K, V)>) &K
    requires o.is_some()
    panics if false
{
    if let Some(t) = o {
        return &t._0;
    }
    panic("absent");
}
fn f<K: Ord, V>(pa: Option<(K, V)>, pb: Option<(K, V)>)
    requires pa.is_some() && pb.is_some()
{
    let c = key_of::<K, V>(&pa).cmp(key_of::<K, V>(&pb));
    if c == 0 {
        if let Some(a) = &pa {
            if let Some(b) = &pb {
                assert K::equiv(&a.0, &b.0) by {};
            }
        }
    }
}
fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "a local's value across a later call once the borrows of it ended",
        M"(struct D<K, V>
    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8)
{
    n: usize,
    p: *mut u64,
}
extend<K, V> D<K, V> {
    @trusted
    fn next(self: &mut D<K, V>) Option<(K, V)>
        ensures |r| old(self.n) == 0 || r.is_some()
        panics if false
    {
        unsafe *self.p = 1;
        return None;
    }
}
const fn key_of<K, V>(o: &Option<(K, V)>) &K
    requires o.is_some()
    panics if false
{
    if let Some(t) = o {
        return &t._0;
    }
    panic("absent");
}
fn look<K, V>(o: &Option<(K, V)>) bool {
    return o.is_some();
}
fn d<K: Ord, V>(da: &mut D<K, V>, db: &mut D<K, V>) {
    let mut pa = da.next();
    let mut pb = db.next();
    let r = look::<K, V>(&pa);
    ghost let n1 = da.n;
    pa = da.next();
    pb = db.next();
    assert n1 == 0 || pa.is_some() by {};
}
fn e<K: Ord, V>(da: &mut D<K, V>, db: &mut D<K, V>) {
    let mut pa = da.next();
    let mut pb = db.next();
    if pa.is_some() && pb.is_some() {
        let c = key_of::<K, V>(&pa).cmp(key_of::<K, V>(&pb));
    }
    ghost let n1 = da.n;
    pa = da.next();
    pb = db.next();
    assert n1 == 0 || pa.is_some() by {};
}
fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "a member of a variant literal's payload, read through a pattern",
        M"(import std::spec::seq as *;
struct W<K, V> {
    ghost gk: Seq<(K, V)>,
    ghost i: int,
}
fn g<K: Ord, V>(x: &K, pa: Option<(K, V)>, w: &W<K, V>)
    requires 0 <= w.i && w.i < w.gk.len() && pa == Some(w.gk[w.i]) && K::less(x, &w.gk[w.i].0)
{
    if let Some(t) = pa {
        assert t == w.gk[w.i] by {};
    }
}
fn g2<K: Ord, V>(x: &K, pa: Option<(K, V)>, w: &W<K, V>)
    requires 0 <= w.i && w.i < w.gk.len() && pa == Some(w.gk[w.i]) && K::less(x, &w.gk[w.i].0)
{
    if let Some(t) = pa {
        assert K::less(x, &t.0) by {};
    }
}
fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "a value's invariant across a call given only another value",
        M"(struct T
    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8) && unsafe *self.p == 7
{
    p: *mut u64,
}
fn f<F: fn(&mut T)>(a: &mut T, b: &mut T, h: F) {
    h(b);
}
fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "a local value a method returning `Option<T>` updates, across a generic clone in a loop",
        M"(struct Bag<T> {
    n: usize,
    last: Option<T>,
}
extend<T> Bag<T> {
    fn put(self: &mut Bag<T>, x: T) Option<T>
        requires self.n < 1000
        ensures self.n == old(self.n) + 1
    {
        self.n += 1;
        return replace(&mut self.last, Some(x));
    }
}
fn fill<T: Clone>(xs: []T) usize
    requires xs.len() < 1000
    ensures |r| r == xs.len()
{
    let mut b = Bag::<T> { n: 0, last: None };
    for i in 0..xs.len()
        invariant b.n == i
    {
        let c = xs[i].clone();
        let _ = b.put(c);
    }
    return b.n;
}
fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "a fact on one block across a closure given a mutable borrow into another",
        M"(struct O {
    x: u64,
}
spec fn xa(p: *mut O) u64 {
    return unsafe (*p).x;
}
fn g<F: fn(&mut u64)>(a: *mut O, b: *mut O, h: F)
    requires a != b && Global::owns(a as *mut void, 8, 8) && Global::owns(b as *mut void, 8, 8)
{
    ghost let v = xa(a);
    h(&mut unsafe (*b).x);
    assert xa(a) == v by {};
}
fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "a recursive reader given a pointer into a shared parameter's block",
        M"(struct T
    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8) && unsafe *self.p == 7
{
    p: *mut u64,
}
fn sum(p: *const u64, n: u32) u64 {
    if n == 0 {
        return 0;
    }
    return unsafe *p + sum(p, n - 1);
}
fn f(t: &T) u64 {
    return sum(t.p, 3);
}
fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "counted units: a new value, a copy, the last release frees",
        M"(struct C
    invariant self.p == null || rc_share(self.p, 0, 1)
{
    p: *mut void,
    pad: u64,
}

@trusted
lemma c_new(p: *mut void)
    requires Global::owns(p, 8, 8)
    ensures rc_share(p, 0, 1);

@trusted
lemma c_clone(p: *mut void)
    requires rc_units(p, 0) >= 1
    ensures rc_share(p, 0, 1);

@trusted
lemma c_drop(p: *mut void, prev: usize)
    requires rc_share(p, 0, 1)
    ensures prev == 1 ==> rc_units(p, 0) == 0 && Global::owns(p, 8, 8);

fn make() C {
    let mut g = Global {};
    let p = unsafe g.alloc(8, 8);
    c_new(p);
    return C { p: p, pad: 0 };
}

fn dup(c: &C) C {
    if c.p == null {
        return C { p: null, pad: 0 };
    }
    c_clone(c.p);
    return C { p: c.p, pad: 0 };
}

fn release(c: C, prev: usize) {
    let p = c.p;
    forget(c);
    if p == null {
        return;
    }
    c_drop(p, prev);
    if prev == 1 {
        let mut g = Global {};
        unsafe g.dealloc(p, 8, 8);
    }
}

fn main() i32 {
    let c = make();
    let d = dup(&c);
    release(d, 2);
    release(c, 1);
    return 3;
}
)",
        3,
    );
    b.add(
        "a counter field: a start, an increase, a lock, the last decrease frees",
        M"(import atomic;

struct Blk {
    @counter("blk_guard")
    @counter_lock
    n: usize,
}

spec fn blk_guard(p: *mut Blk) bool {
    return Global::owns(p, sizeof(Blk), alignof(Blk));
}

struct C
    invariant self.p == null || rc_share(self.p, 0, 1)
{
    p: *mut Blk,
}

fn make() C {
    let mut g = Global {};
    let p = (unsafe g.alloc(sizeof(Blk), alignof(Blk))) as *mut Blk;
    unsafe *p = Blk { n: 1 };
    return C { p: p };
}

fn dup(c: &C) C {
    let p = c.p;
    if p == null {
        return C { p: null };
    }
    let old = unsafe atomic::add_usize(&mut (*p).n, 1, 4);
    if old > 1000 {
        panic("count");
    }
    return C { p: p };
}

fn alone(c: &mut C) bool {
    let p = c.p;
    if p == null || !unsafe atomic::cas_usize(&mut (*p).n, 1, ~(0 as usize), false, 4, 4) {
        return false;
    }
    unsafe atomic::store_usize(&mut (*p).n, 1, 4);
    return true;
}

fn release(c: C) {
    let p = c.p;
    forget(c);
    if p == null {
        return;
    }
    if unsafe atomic::sub_usize(&mut (*p).n, 1, 4) == 1 {
        let mut g = Global {};
        unsafe g.dealloc(p, sizeof(Blk), alignof(Blk));
    }
}

fn main() i32 {
    let mut c = make();
    let d = dup(&c);
    let a = alone(&mut c);
    release(d);
    let b = alone(&mut c);
    release(c);
    return if !a && b {
        5
    } else {
        1
    };
}
)",
        5,
    );
    b.add(
        "a handoff gives the block to the entry",
        M"(struct Job {
    entry: fn(*mut void) void,
    env: *mut void,
}

fn hand(entry: fn(*mut void) void, env: *mut void) Job
    requires pre_of(entry, env)
{
    return Job { entry: entry, env: env };
}

fn job(env: *mut void)
    requires Global::owns(env, 16, 8)
{
    let mut g = Global {};
    unsafe g.dealloc(env, 16, 8);
}

fn main() i32 {
    let mut g = Global {};
    let p = unsafe g.alloc(16, 8);
    let j = hand(job, p);
    let f = j.entry;
    f(j.env);
    return 4;
}
)",
        4,
    );
    // Bit splits, products of split values, wrapping arithmetic and boolean casts: the portable 64 by 64 bit
    // product, an addition with its carry, a subtraction with its borrow, a wrapping product's low half.
    b.add(
        "a wide product from its halves, and carries",
        M"(fn mul_wide(a: u64, b: u64, hi: *mut u64) u64
    requires hi != null
    ensures |r| (unsafe *hi) as int * 18446744073709551616 + r as int == a as int * b as int
{
    let a0 = a & 0xFFFFFFFFu64;
    let a1 = a >> 32;
    let b0 = b & 0xFFFFFFFFu64;
    let b1 = b >> 32;
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let mid = (p00 >> 32) + (p01 & 0xFFFFFFFFu64) + (p10 & 0xFFFFFFFFu64);
    unsafe *hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
    return p00 & 0xFFFFFFFFu64 | mid << 32;
}

fn add_carry(a: u64, b: u64, c: *mut u64) u64
    requires c != null
    ensures |r| (unsafe *c) as int * 18446744073709551616 + r as int == a as int + b as int
{
    let s = a.wrapping_add(b);
    unsafe *c = (s < a) as u64;
    return s;
}

fn sub_borrow(a: u64, b: u64, c: *mut u64) u64
    requires c != null
    ensures |r| r as int - (unsafe *c) as int * 18446744073709551616 == a as int - b as int
{
    let s = a.wrapping_sub(b);
    unsafe *c = (a < b) as u64;
    return s;
}

fn low(a: u64, b: u64) u64
    ensures |r| r as int == a as int * b as int % 18446744073709551616
{
    return a.wrapping_mul(b);
}

fn join(x: u64, y: u64) u64
    requires y < 0x100000000
    ensures |r| r as int == (x >> 32) as int + y as int * 4294967296
{
    return x >> 32 ^ y << 32;
}

fn main() i32 {
    let mut h: u64 = 0;
    let l = mul_wide(0xFFFFFFFFFFFFFFFF, 3, &mut h);
    let mut c: u64 = 0;
    let s = add_carry(0xFFFFFFFFFFFFFFFF, 2, &mut c);
    let mut d: u64 = 0;
    let t = sub_borrow(1, 2, &mut d);
    let ok = h == 2 && l == 0xFFFFFFFFFFFFFFFD && c == 1 && s == 1 && d == 1 && t == 0xFFFFFFFFFFFFFFFF;
    let ok2 = low(0x100000001, 0x100000001) == 0x200000001 && join(0x500000000, 2) == 0x200000005;
    return if ok && ok2 {
        6
    } else {
        1
    };
}
)",
        6,
    );
    // Moller and Granlund's 2-by-1 division by the divisor's reciprocal: the estimate's remainder bounds,
    // the remainder word modulo 2^64, and the two corrections, each step a lemma of few facts.
    b.add(
        "a 128 by 64 bit division by a reciprocal",
        M"(spec fn bb() int {
    return 18446744073709551616;
}

lemma mul_eq(x: int, y: int, z: int)
    requires x == y
    ensures x * z == y * z
{}

lemma mul_le(a: int, b: int, c: int, e: int)
    requires 0 <= a && a <= c && 0 <= b && b <= e
    ensures a * b <= c * e
{}

// The estimate's remainder `rt = u1 * 2^64 + u0 - (qq + 1) * d` times 2^64, by the reciprocal's defect
// `k = 2^128 - (2^64 + v) * d`, where `qq * 2^64 + s0 == (2^64 + v) * u1 + u0`.
lemma identity(u1: int, u0: int, d: int, v: int, qq: int, s0: int)
    requires qq * bb() + s0 == (bb() + v) * u1 + u0
    ensures bb() * (u1 * bb() + u0 - (qq + 1) * d) == u1 * (bb() * bb() - (bb() + v) * d) + u0 * (bb() - d) + s0 * d - bb() * d
{
    mul_eq(qq * bb() + s0, (bb() + v) * u1 + u0, d);
}

// The estimate fits a word.
lemma est_q(u1: int, u0: int, d: int, v: int, qq: int, s0: int)
    requires 0 <= u1 && u1 < d && 0 <= u0 && u0 < bb() && 0 <= s0 && s0 < bb() && 0 <= v
    requires (bb() + v) * d <= bb() * bb() - 1
    requires qq * bb() + s0 == (bb() + v) * u1 + u0
    ensures qq < bb()
{
    mul_le(u1, bb() + v, d - 1, bb() + v);
}

// The estimate's remainder is above `s0 - 2^64` and at least `-d`.
lemma est_lo(u1: int, u0: int, d: int, v: int, qq: int, s0: int)
    requires bb() / 2 <= d && d < bb() && 0 <= u1 && u1 < d && 0 <= u0 && u0 < bb() && 0 <= s0 && s0 < bb()
    requires (bb() + v) * d <= bb() * bb() - 1
    requires qq * bb() + s0 == (bb() + v) * u1 + u0
    ensures u1 * bb() + u0 - (qq + 1) * d > s0 - bb() && u1 * bb() + u0 - (qq + 1) * d >= 0 - d
{
    identity(u1, u0, d, v, qq, s0);
    mul_le(0, 0, u1, bb() * bb() - (bb() + v) * d);
    mul_le(0, 0, u0, bb() - d);
    mul_le(1, 1, bb() - s0, bb() - d);
}

// The estimate's remainder is below `s0` or below `2^64 - d`.
lemma est_hi(u1: int, u0: int, d: int, v: int, qq: int, s0: int)
    requires bb() / 2 <= d && d < bb() && 0 <= u1 && u1 < d && 0 <= u0 && u0 < bb() && 0 <= s0 && s0 < bb()
    requires (bb() + v) * d <= bb() * bb() - 1 && bb() * bb() - 1 < (bb() + v + 1) * d
    requires qq * bb() + s0 == (bb() + v) * u1 + u0
    ensures u1 * bb() + u0 - (qq + 1) * d < s0 || u1 * bb() + u0 - (qq + 1) * d < bb() - d
{
    identity(u1, u0, d, v, qq, s0);
    mul_le(u1, bb() * bb() - (bb() + v) * d, d - 1, d);
    mul_le(u0, bb() - d, bb() - 1, bb() - d);
    if s0 >= bb() - d {
        mul_le(bb() - d, bb() - d, bb() - d, s0);
    } else {
        mul_le(s0, d, bb() - d, d);
    }
}

// An estimate of 2^64 leaves a negative remainder: the dividend is below `d * 2^64`.
lemma top(u1: int, u0: int, d: int, qq: int)
    requires 0 <= u1 && u1 < d && 0 <= u0 && u0 < bb()
    ensures qq + 1 == bb() ==> u1 * bb() + u0 - (qq + 1) * d < 0
{}

// The first correction taken (the remainder word above `s0`): the estimate less one, its remainder plus d.
lemma taken(rt: int, r0: int, rn: int, qn: int, qq: int, s0: int, d: int)
    requires 0 <= r0 && r0 < bb() && 0 <= rn && rn < bb() && 0 <= qn && qn < bb() && 0 <= qq && qq < bb()
    requires bb() / 2 <= d && d < bb() && 0 <= s0 && s0 < bb() && r0 > s0
    requires rt > s0 - bb() && rt >= 0 - d && (rt < s0 || rt < bb() - d)
    requires (r0 - rt) % bb() == 0 && (rn - rt - d) % bb() == 0 && (qn - qq) % bb() == 0
    ensures qn == qq && rn == rt + d && rn < 2 * d
{}

// The first correction not taken: the estimate and its remainder.
lemma kept(rt: int, r0: int, q0: int, qq: int, s0: int, d: int)
    requires 0 <= r0 && r0 < bb() && 0 <= q0 && q0 < bb() && 0 <= qq && qq < bb()
    requires bb() / 2 <= d && d < bb() && 0 <= s0 && s0 < bb() && r0 <= s0
    requires rt > s0 - bb() && (rt < s0 || rt < bb() - d) && (qq + 1 == bb() ==> rt < 0)
    requires (r0 - rt) % bb() == 0 && (q0 - qq - 1) % bb() == 0
    ensures q0 == qq + 1 && r0 == rt && r0 < 2 * d
{}

// A quotient whose remainder is at least the divisor is below the most a word holds, less one.
lemma no_carry(q: int, r: int, d: int, n: int)
    requires q * d + r == n && n < d * bb() && r >= d && 0 <= q && 0 < d
    ensures q + 1 < bb()
{
    if q + 1 >= bb() {
        mul_le(bb(), d, q + 1, d);
    }
}

fn mul_wide(a: u64, b: u64, hi: *mut u64) u64
    requires hi != null
    ensures |r| (unsafe *hi) as int * 18446744073709551616 + r as int == a as int * b as int
{
    let a0 = a & 0xFFFFFFFFu64;
    let a1 = a >> 32;
    let b0 = b & 0xFFFFFFFFu64;
    let b1 = b >> 32;
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let mid = (p00 >> 32) + (p01 & 0xFFFFFFFFu64) + (p10 & 0xFFFFFFFFu64);
    unsafe *hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
    return p00 & 0xFFFFFFFFu64 | mid << 32;
}

fn div2by1_pre(u1: u64, u0: u64, d: u64, v: u64, r: *mut u64) u64
    requires r != null && d >= 0x8000000000000000 && u1 < d
    requires (18446744073709551616 + v as int) * d as int <= 340282366920938463463374607431768211455
    requires 340282366920938463463374607431768211455 < (18446744073709551617 + v as int) * d as int
    ensures |q| q as int * d as int + (unsafe *r) as int == u1 as int * 18446744073709551616 + u0 as int
    ensures (unsafe *r) < d
{
    let mut q1: u64 = 0;
    let q0 = mul_wide(v, u1, &mut q1);
    ghost let h = q1 as int;
    let s0 = q0.wrapping_add(u0);
    let c1 = (s0 < q0) as u64;
    q1 = q1.wrapping_add(u1).wrapping_add(c1).wrapping_add(1);
    ghost let qq = h + u1 as int + c1 as int;
    ghost let rt = u1 as int * bb() + u0 as int - (qq + 1) * d as int;
    est_q(u1 as int, u0 as int, d as int, v as int, qq, s0 as int);
    est_lo(u1 as int, u0 as int, d as int, v as int, qq, s0 as int);
    est_hi(u1 as int, u0 as int, d as int, v as int, qq, s0 as int);
    top(u1 as int, u0 as int, d as int, qq);
    let mut rem = u0.wrapping_sub(q1.wrapping_mul(d));
    ghost let r0 = rem as int;
    assert (r0 - rt) % bb() == 0 by {};
    assert (q1 as int - qq - 1) % bb() == 0 by {};
    if rem > s0 {
        q1 = q1.wrapping_sub(1);
        rem = rem.wrapping_add(d);
        assert (rem as int - rt - d as int) % bb() == 0 && (q1 as int - qq) % bb() == 0 by {};
        taken(rt, r0, rem as int, q1 as int, qq, s0 as int, d as int);
    } else {
        kept(rt, r0, q1 as int, qq, s0 as int, d as int);
    }
    if rem >= d {
        no_carry(q1 as int, rem as int, d as int, u1 as int * bb() + u0 as int);
        q1 = q1 + 1;
        rem = rem - d;
    }
    unsafe *r = rem;
    return q1;
}

fn main() i32 {
    let mut r1: u64 = 0;
    let q1 = div2by1_pre(5, 7, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF, &mut r1);
    let mut r2: u64 = 0;
    let q2 = div2by1_pre(3, 5, 0xFFFFFFFFFFFFFFFF, 1, &mut r2);
    return (q1 + r1 + q2 + r2) as i32;
}
)",
        28,
    );
    b.add(
        "wrapping chains modulo 2^64",
        M"(fn w3(h: u64, u: u64, c: u64) u64
    ensures |r| r as int == (h as int + u as int + c as int + 1) % 18446744073709551616
{
    return h.wrapping_add(u).wrapping_add(c).wrapping_add(1);
}

fn rem_word(u0: u64, h: u64, u1: u64, d: u64) u64
    ensures |r| (r as int - (u0 as int - (h as int + u1 as int + 1) * d as int)) % 18446744073709551616 == 0
{
    let q1 = h.wrapping_add(u1).wrapping_add(1);
    return u0.wrapping_sub(q1.wrapping_mul(d));
}

fn main() i32 {
    let a = w3(0xFFFFFFFFFFFFFFFF, 2, 3);
    let b = rem_word(100, 1, 2, 5);
    return (a + b) as i32;
}
)",
        85,
    );
    // A write through a pointer parameter reaches no local of the body, whose address a call took.
    b.add(
        "a local past a write through a parameter",
        M"(fn put(a: u64, hi: *mut u64) u64
    requires hi != null
{
    unsafe *hi = a;
    return a;
}

fn kept(r: *mut u64, c: bool) u64
    requires r != null
    ensures |q| q == 6
{
    let mut q1: u64 = 0;
    let _ = put(1, &mut q1);
    q1 = 5;
    if c {
        q1 = q1 + 1;
    } else {
        q1 = 6;
    }
    unsafe *r = 1;
    return q1;
}

fn main() i32 {
    let mut x: u64 = 0;
    return (kept(&mut x, true) + x) as i32;
}
)",
        7,
    );
    // A `memset` sets its bytes to its value's low byte, in a block a field takes after it and in a
    // field's block, and keeps the others.
    b.add(
        "the bytes a memset sets",
        M"(import std::spec::seq as *;
import string;

struct B {
    @owned
    p: *mut u8,
    cap: usize,
}

fn zero(n: usize) B
    requires n > 3 && n < 1000
    ensures |r| block(r.p).len() == n as nat && block(r.p)[2] == 0 && block(r.p)[n as int - 1] == 0
    ensures |r| Global::owns(r.p, n, 1)
{
    let mut g = Global {};
    let p = (unsafe g.alloc(n, 1)) as *mut u8;
    unsafe string::memset(p, 0, n);
    return B { p: p, cap: n };
}

fn part(b: &mut B, x: i32)
    requires block(b.p).len() >= 8 && Global::owns(b.p, 8, 1)
    ensures Global::owns(b.p, 8, 1)
    ensures block(b.p).len() == old(block(b.p)).len() && block(b.p)[1] == x as u8 && block(b.p)[4] == old(block(b.p))[4]
{
    unsafe string::memset(b.p, x, 4);
}

fn main() i32 {
    let mut b = zero(8);
    part(&mut b, 0x1205);
    let r = unsafe b.p[1] + unsafe b.p[4];
    let mut g = Global {};
    unsafe g.dealloc(b.p, 8, 1);
    return r as i32;
}
)",
        5,
    );
    // `pre_any`: the entry's `requires` hold of every argument, so the callee may call it with storage of
    // its own.
    b.add(
        "an entry for any argument",
        M"(fn hand(entry: fn(*mut void) void) bool
    requires pre_any(entry)
{
    let mut x: u64 = 7;
    entry(((&mut x) as *mut u64) as *mut void);
    return x == 1;
}

fn any_job(env: *mut void)
    requires env == null || env != null
{
    if env != null {
        unsafe *(env as *mut u64) = 1;
    }
}

fn plain_job(env: *mut void) {
    let _ = env;
}

fn main() i32 {
    let a = hand(any_job);
    let b = hand(plain_job);
    return if a && !b {
        3
    } else {
        1
    };
}
)",
        3,
    );
    // A struct whose invariant a write through its pointer breaks: restored before a write through
    // another pointer, which may reach it.
    b.add(
        "an invariant restored before a write through another pointer",
        M"(struct S
    invariant self.lo <= self.hi
{
    lo: u32,
    hi: u32,
}

fn widen(p: *mut S, q: *mut u32)
    requires p != null
{
    unsafe (*p).hi = 20;
    unsafe (*p).lo = 10;
    unsafe *q = 1;
}

fn main() i32 {
    let mut s = S { lo: 0, hi: 1 };
    let mut x: u32 = 0;
    widen((&mut s) as *mut S, (&mut x) as *mut u32);
    return (s.hi - s.lo + x) as i32;
}
)",
        11,
    );
    b.add(
        "a chain of records: each holds the next",
        M"(struct Node
    invariant self.next == null || Global::owns(self.next, sizeof(Node), alignof(Node))
{
    next: *mut Node,
    val: u64,
}

fn push(first: *mut Node, v: u64) {
    let mut g = Global {};
    let m = (unsafe g.alloc(sizeof(Node), alignof(Node))) as *mut Node;
    let old = unsafe (*first).next;
    unsafe (*first).next = m;
    unsafe m[0] = Node { next: old, val: v };
}

fn release(first: *mut Node) {
    let mut m = unsafe (*first).next;
    unsafe (*first).next = null;
    let mut g = Global {};
    while m != null
        invariant m == null || Global::owns(m, sizeof(Node), alignof(Node))
    {
        let nx = unsafe (*m).next;
        unsafe (*m).next = null;
        unsafe g.dealloc(m, sizeof(Node), alignof(Node));
        m = nx;
    }
}

fn main() i32 {
    let mut first = Node { next: null, val: 0 };
    let p = (&mut first) as *mut Node;
    push(p, 1);
    push(p, 2);
    let n = unsafe (*(*p).next).val;
    release(p);
    return n as i32;
}
)",
        2,
    );
    b.add(
        "two arrays of one record, freed after their fields are cleared",
        M"(struct R
    invariant self.n as int <= isize::MAX as int / 384
    invariant self.a == null || Global::owns(self.a, array_bytes::<u64>(self.n), 128)
    invariant self.b == null || Global::owns(self.b, array_bytes::<u32>(self.n), 128)
{
    a: *mut u64,
    n: usize,
    b: *mut u32,
}

fn release(s: *mut R) {
    let mut g = Global {};
    let n = unsafe (*s).n;
    let pa = unsafe (*s).a;
    let pb = unsafe (*s).b;
    unsafe (*s).a = null;
    unsafe (*s).b = null;
    if pa != null {
        unsafe g.dealloc(pa, array_bytes::<u64>(n), 128);
    }
    if pb != null {
        unsafe g.dealloc(pb, array_bytes::<u32>(n), 128);
    }
}

fn main() i32 {
    let mut g = Global {};
    let a = (unsafe g.alloc(array_bytes::<u64>(4), 128)) as *mut u64;
    let b = (unsafe g.alloc(array_bytes::<u32>(4), 128)) as *mut u32;
    let mut r = R { a: a, n: 4, b: b };
    release((&mut r) as *mut R);
    return 5;
}
)",
        5,
    );
    b.add(
        "writes through a pointer reach later reads",
        M"(struct P<F> {
    body: F,
    cell: *mut void,
}

struct C {
    a: u64,
    m: Array<u64, 2>,
}

fn need(c: *mut C)
    requires Global::owns(c, sizeof(C), alignof(C))
{
    let mut g = Global {};
    unsafe g.dealloc(c, sizeof(C), alignof(C));
}

fn put<F>(f: F, c: *mut void) bool
    requires c != null
{
    let mut g = Global {};
    let env = (unsafe g.alloc(sizeof(P<F>), alignof(P<F>))) as *mut P<F>;
    unsafe env[0] = P::<F> { body: f, cell: c };
    let mut h: *mut void = null;
    assert(unsafe (*env).cell != null);
    h = c;
    let ok = unsafe (*env).cell == h;
    unsafe g.dealloc(env, sizeof(P<F>), alignof(P<F>));
    return ok;
}

fn main() i32 {
    let mut g = Global {};
    let co = (unsafe g.alloc(sizeof(C), alignof(C))) as *mut C;
    unsafe co[0] = C { a: 1, m: Array::<u64, 2>::new() };
    let x = &mut unsafe (*co).m[0];
    *x = 7;
    let v = unsafe (*co).m[0];
    need(co);
    let mut y: u64 = 3;
    let ok = put::<u64>(1, ((&mut y) as *mut u64) as *mut void);
    if !ok {
        return 1;
    }
    return v as i32 - 1;
}
)",
        6,
    );
    b.add(
        "a static's invariant holds the block it points to",
        M"(static mut H: *mut u64 = null
    invariant H == null || Global::owns(H, 8, 8);

fn set(v: u64) {
    if unsafe H == null {
        let mut g = Global {};
        let p = (unsafe g.alloc(8, 8)) as *mut u64;
        unsafe p[0] = v;
        unsafe H = p;
    }
}

fn clear() {
    let p = unsafe H;
    if p != null {
        unsafe H = null;
        let mut g = Global {};
        unsafe g.dealloc(p, 8, 8);
    }
}

fn main() i32 {
    set(9);
    let v = unsafe *H;
    clear();
    return v as i32 - 2;
}
)",
        7,
    );
    // A struct value that holds a `&mut` of a local lends it to the call it is given to, for that call.
    b.add(
        "a struct's borrow lent to one call",
        M"(struct M
    invariant Global::owns(self.a, 8, 1) && Global::owns(self.b, 8, 1)
{
    a: *mut u8,
    b: *mut u8,
}

extend M {
    fn touch(self: &mut M) {
        unsafe *self.a = 1;
    }
}

struct E<'x> {
    m: &'x mut M,
}

extend<'x> E<'x> {
    fn run(self: E<'x>) {
        self.m.touch();
    }
}

fn main() i32 {
    let mut g = Global {};
    let a = unsafe g.alloc(8, 1) as *mut u8;
    let b = unsafe g.alloc(8, 1) as *mut u8;
    unsafe *a = 0;
    unsafe *b = 0;
    let mut m = M { a: a, b: b };
    E { m: &mut m }.run();
    let (pa, pb) = (m.a, m.b);
    let v = unsafe *pa;
    forget(m);
    unsafe g.dealloc(pa as *mut void, 8, 1);
    unsafe g.dealloc(pb as *mut void, 8, 1);
    return v as i32 - 1;
}
)",
        0,
    );
    // In a struct's own file, a value a call's result holds (`Some(b)` of `pop()`) satisfies its invariant,
    // and a value whose storage ended needs none.
    b.add(
        "a record a vector gives back, freed in a loop",
        M"(struct Held
    invariant Global::owns(self.ptr, 8, 8)
{
    ptr: *mut void,
}

fn main() i32 {
    let mut g = Global {};
    let mut held = Vector::<Held>::new();
    for _i in 0..3 {
        let p = unsafe g.alloc(8, 8);
        held.push(Held { ptr: p });
    }
    while let Some(b) = held.pop() {
        unsafe g.dealloc(b.ptr, 8, 8);
    }
    return 0;
}
)",
        0,
    );
    // A `dealloc` of a struct with an invariant gives the caller the blocks the struct owned: a list frees
    // its nodes without clearing their links.
    b.add(
        "a list node freed with its link, which the caller then frees",
        M"(struct N
    invariant self.next == null || Global::owns(self.next, sizeof(N), alignof(N))
{
    next: *mut N,
    v: u32,
}

fn push(head: *mut N, v: u32) *mut N
    requires head == null || Global::owns(head, sizeof(N), alignof(N))
    ensures |r| r != null && Global::owns(r, sizeof(N), alignof(N))
{
    let mut g = Global {};
    let p = (unsafe g.alloc(sizeof(N), alignof(N))) as *mut N;
    unsafe *p = N { next: head, v: v };
    return p;
}

fn main() i32 {
    let mut g = Global {};
    let mut h: *mut N = null;
    for i in 0u32..3
        invariant h == null || Global::owns(h, sizeof(N), alignof(N))
    {
        h = push(h, i);
    }
    while h != null
        invariant h == null || Global::owns(h, sizeof(N), alignof(N))
    {
        let nx = unsafe (*h).next;
        unsafe g.dealloc(h, sizeof(N), alignof(N));
        h = nx;
    }
    return 0;
})",
        0,
    );
    // A generic spec function's call is one term in every module: `pre_of` of a `*mut void` result here and
    // in std's `spawn`.
    b.add(
        "an entry's precondition handed on to another module",
        M"(import std::platform::thread;

fn work(_a: *mut void) *mut void {
    return null;
}

fn start(entry: fn(*mut void) *mut void, arg: *mut void) bool
    requires pre_of(entry, arg)
    panics if true
{
    let t = unsafe thread::spawn(entry, arg);
    if t.is_err() {
        return false;
    }
    return t.unwrap().join().is_ok();
}

fn main() i32 {
    let _ = start(work, null);
    return 0;
}
)",
        0,
    );
    // A spec function's `switch` over a value of an enum that is not generic reads the variant of a literal.
    b.add(
        "a spec function over the variants of an enum that is not generic",
        M"(enum R {
    Ok(usize),
    Err(u8),
}

spec fn ok_of(r: R) bool {
    return switch r {
        Ok(_) => true,
        Err(_) => false,
    };
}

fn get(x: usize) R
    ensures |r| ok_of(r) == (x <= 5)
{
    if x > 5 {
        return R::Err(1);
    }
    return R::Ok(x);
}

fn main() i32 {
    let _r = get(3);
    return 0;
}
)",
        0,
    );
    // A const generic parameter is one value in a body and its clauses, a call's argument at the call, and
    // the extend's parameter in the invariant of `Self`.
    b.add(
        "a const generic parameter in clauses, a body and an invariant",
        M"(struct Al<const K: usize>
    invariant K < 9 && (self.p & (16usize << K) - 1) == 0
{
    p: usize,
}

extend<const K: usize> Al<K> {
    fn next(self: &mut Self) usize
        requires self.p as int + (16usize << K) as int <= usize::MAX as int
        ensures |r| (r & (16usize << K) - 1) == 0
    {
        let r = self.p;
        self.p = self.p + (16usize << K);
        return r;
    }
}

fn width<const K: usize>() usize
    requires K < 9
    ensures |r| r == 16usize << K
{
    return 16usize << K;
}

fn main() i32 {
    let mut a = Al::<2> { p: 64 };
    let x = a.next();
    return (x + width::<1>()) as i32 - 96;
}
)",
        0,
    );
    b.add(
        "a write through a pointer read through an equal one",
        M"(struct S {
    x: u32,
    y: u32,
}

fn put(p: *mut S, q: *mut S) u32
    requires p == q && p != null
    ensures |r| r == 11
{
    unsafe (*p).x = 5;
    unsafe (*p).y = 6;
    return unsafe (*q).x + unsafe (*q).y;
}

fn main() i32 {
    let mut s = S { x: 0, y: 0 };
    return put(&mut s, &mut s) as i32 - 11;
}
)",
        0,
    );
    b.add(
        "member addresses through raw pointers, a header inside a larger struct, and distinct blocks",
        M"(import std::spec::seq as *;

extern "C" {
    fn memmove(dst: *mut void, src: *const void, n: usize) *mut void;
}

struct L {
    len: usize,
    keys: [u32; 3],
}

struct I {
    @ordered
    data: L,
    edges: [usize; 4],
}

const fn keys(n: *mut L) *mut u32
    ensures |r| r == (&mut unsafe (*n).keys[0]) as *mut u32
{
    return &mut unsafe (*n).keys[0];
}

spec fn key_at(n: *mut L, i: usize) u32
    requires i < 3
{
    return unsafe keys(n)[i];
}

fn put(n: *mut L, k: u32) u32
    requires n != null
    ensures |r| r == k
{
    unsafe keys(n)[2] = k;
    assert key_at(n, 2) == k by {};
    return unsafe (*n).keys[2];
}

fn head(n: *mut L) usize
    requires n != null
    ensures |r| r == 12
{
    let i = n as *mut I;
    unsafe (*n).len = 3;
    unsafe (*i).edges[1] = 9;
    return unsafe (*i).data.len + unsafe (*i).edges[1];
}

struct E<T> {
    bits: usize,
}

fn phantom(p: *mut E<u8>) usize
    requires p != null
    ensures |r| r == 7
{
    unsafe (*p).bits = 7;
    return unsafe (*(p as *mut E<u64>)).bits;
}

struct H<T> {
    n: u32,
    e: [E<T>; 4],
}

const fn es<T>(p: *mut H<T>) *mut E<T>
    ensures |r| r == (&mut unsafe (*p).e[0]) as *mut E<T>
{
    return &mut unsafe (*p).e[0];
}

fn word<T>(p: *mut H<T>) usize
    requires p != null
    ensures |r| r == 7
{
    unsafe (*p).e[2].bits = 7;
    let w = es::<u8>(p as *mut H<u8>) as *mut usize;
    return unsafe w[2];
}

struct N {
    len: u16,
    keys: [u32; 3],
}

struct NI {
    @ordered
    data: N,
    edges: [E<u8>; 4],
}

const fn node_edges(n: *mut N) *mut E<u8>
    ensures |r| r == (&mut unsafe (*(n as *mut NI)).edges[0]) as *mut E<u8>
{
    let i = n as *mut NI;
    return &mut unsafe (*i).edges[0];
}

fn put_edge(n: *mut N, i: usize, e: E<u8>)
    requires n != null && i < 4
{
    let ep = node_edges(n);
    unsafe ep[i] = e;
}

fn heads(n: *mut N, c: *mut N) u16
    requires n != c && Global::owns(n as *mut void, 48, 8) && Global::owns(c as *mut void, 48, 8)
    ensures |r| r == 7 && Global::owns(n as *mut void, 48, 8) && Global::owns(c as *mut void, 48, 8)
{
    unsafe (*n).len = 2;
    unsafe (*c).len = 5;
    put_edge(n, 1, E::<u8> { bits: 7 });
    return unsafe (*n).len + unsafe (*c).len;
}

struct GN<K> {
    len: u16,
    keys: [K; 3],
}

struct GI<K, T> {
    @ordered
    data: GN<K>,
    edges: [E<T>; 4],
}

const fn g_edges<K, T>(n: *mut GN<K>) *mut E<T>
    ensures |r| r == (&mut unsafe (*(n as *mut GI<K, T>)).edges[0]) as *mut E<T>
{
    let i = n as *mut GI<K, T>;
    return &mut unsafe (*i).edges[0];
}

const fn g_put<K, T>(n: *mut GN<K>, i: usize, e: E<T>)
    requires n != null && i < 4
{
    let ep = g_edges::<K, T>(n);
    unsafe ep[i] = e;
}

fn g_head<K, T>(n: *mut GN<K>, e: E<T>) u16
    requires n != null
    ensures |r| r == 3
{
    unsafe (*n).len = 3;
    g_put::<K, T>(n, 2, e);
    return unsafe (*n).len;
}

struct Counted
    invariant self.n as int == self.count
{
    n: u32,
    ghost count: int,
}

fn bump(c: &mut Counted)
    requires c.n < 100
    ensures c.count == old(c.count) + 1
{
    c.n += 1;
    ghost c.count = c.count + 1;
}

struct GT {
    len: u16,
    ghost total: int,
}

struct VN {
    keys: [u32; 4],
    ghost gk: Seq<u32>,
}

spec fn vn_ok(n: *mut VN) bool {
    let ks: []u32 = unsafe (*n).keys;
    return unsafe (*n).gk == ks.view();
}

struct SN {
    len: u16,
    keys: [u32; 4],
    ghost gk: Seq<u32>,
}

spec fn sn_ok(n: *mut SN) bool {
    let l = unsafe (*n).len as int;
    return l <= 4 && unsafe (*n).gk.len() == l && forall j in 0..l { unsafe (*n).gk[j] == unsafe (*n).keys[j as usize] };
}

struct SS {
    a: *mut SN,
    ghost nodes: Seq<*mut SN>,
    ghost at: int,
}

// One node of a set changes; every node of the set keeps its predicate, the written one read through the
// set (equal to `a` by a fact) too.
fn ss_put(s: &SS, k: u32)
    requires 0 <= s.at && s.at < s.nodes.len() && s.a == s.nodes[s.at] && (unsafe (*s.a).len) > 0
    requires forall j in 0..s.nodes.len() { sn_ok(s.nodes[j]) && Global::owns(s.nodes[j] as *mut void, 32, 8) }
    requires forall j in 0..s.nodes.len() { j == s.at || s.nodes[j] != s.a }
    ensures forall j in 0..s.nodes.len() { sn_ok(s.nodes[j]) && Global::owns(s.nodes[j] as *mut void, 32, 8) }
{
    let a = s.a;
    unsafe (*a).keys[0] = k;
    ghost unsafe (*a).gk = unsafe (*a).gk.update(0, k);
    assert sn_ok(a) by {};
    assert forall j in 0..s.nodes.len() { j == s.at || sn_ok(s.nodes[j]) } by {};
}

struct IN<K> {
    len: u16,
    keys: [K; 4],
    ghost gk: Seq<K>,
}

spec fn in_ok<K>(n: *mut IN<K>) bool {
    let l = (unsafe (*n).len) as usize;
    return l <= 4 && unsafe (*n).gk.len() == l as int && forall j in 0..l { unsafe (*n).gk[j as int] == unsafe (*n).keys[j] };
}

// Insert into a node with room: the keys after `idx` move up one slot (a `memmove` of member array
// elements), and the ghost keys take the key at `idx`.
fn in_insert<K>(n: *mut IN<K>, idx: usize, k: K)
    requires n != null && in_ok::<K>(n) && (unsafe (*n).len) < 4 && idx <= (unsafe (*n).len) as usize
    ensures in_ok::<K>(n)
    ensures unsafe (*n).gk == old(unsafe (*n).gk).take(idx as int).push(k).concat(old(unsafe (*n).gk).skip(idx as int))
{
    let l = (unsafe (*n).len) as usize;
    ghost let g0 = unsafe (*n).gk;
    let p = &mut unsafe (*n).keys[0] as *mut K;
    unsafe memmove(p + idx + 1, p + idx, (l - idx) * sizeof(K));
    unsafe (*n).keys[idx] = k;
    unsafe (*n).len = (l + 1) as u16;
    ghost unsafe (*n).gk = unsafe (*n).gk.take(idx as int).push(k).concat(unsafe (*n).gk.skip(idx as int));
    assert forall j in idx + 1..l + 1 { unsafe (*n).keys[j] == g0[(j - 1) as int] } by {};
    assert forall j in idx + 1..l + 1 { unsafe (*n).gk[j as int] == g0[(j - 1) as int] } by {};
    assert forall j in 0..idx { unsafe (*n).gk[j as int] == unsafe (*n).keys[j] } by {};
    assert unsafe (*n).gk[idx as int] == unsafe (*n).keys[idx] by {};
}

struct KV<K, V> {
    keys: [K; 4],
    vals: [V; 4],
}

spec fn kv_keys<K, V>(n: *mut KV<K, V>) Seq<K> {
    let ks: []K = unsafe (*n).keys;
    return ks.view();
}

extend<K, V> KV<K, V> {
    const fn keys(self: *mut KV<K, V>) *mut K
        ensures |r| r == (&mut unsafe (*self).keys[0]) as *mut K
    {
        return &mut unsafe (*self).keys[0];
    }

    const fn vals(self: *mut KV<K, V>) *mut V
        ensures |r| r == (&mut unsafe (*self).vals[0]) as *mut V
    {
        return &mut unsafe (*self).vals[0];
    }

    // Two copies inside one value: the keys the first one leaves stay past the second.
    const fn shift(self: *mut KV<K, V>, di: usize, si: usize, n: usize)
        requires n <= 4 && di <= 4 - n && si <= 4 - n
        ensures kv_keys::<K, V>(self) == old(kv_keys::<K, V>(self)).take(di as int).concat(
            old(kv_keys::<K, V>(self)).subrange(si as int, (si + n) as int),
        ).concat(old(kv_keys::<K, V>(self)).skip((di + n) as int))
    {
        unsafe memmove(self.keys() + di, self.keys() + si, n * sizeof(K));
        unsafe memmove(self.vals() + di, self.vals() + si, n * sizeof(V));
    }
}

// An invariant that reads the memory of the block it holds; a mutable borrow keeps it.
struct OM
    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8) && unsafe *self.p == 7
{
    p: *mut u64,
}

struct MN<K> {
    k: K,
    ks: [u64; 4],
}

extend<K> MN<K> {
    fn mn_take<A: Allocator>(self: *mut MN<K>, b: *mut MN<K>)
        requires A::owns(self as *mut void, sizeof(MN<K>), alignof(MN<K>)) && A::owns(b as *mut void, sizeof(MN<K>), alignof(MN<K>))
        ensures A::owns(self as *mut void, sizeof(MN<K>), alignof(MN<K>)) && A::owns(b as *mut void, sizeof(MN<K>), alignof(MN<K>))
    {
    }

    // A method's own type argument binds the callee's clauses: `A::owns` is the caller's.
    fn mn_call<A: Allocator>(self: *mut MN<K>, q: *mut MN<K>)
        requires A::owns(self as *mut void, sizeof(MN<K>), alignof(MN<K>)) && A::owns(q as *mut void, sizeof(MN<K>), alignof(MN<K>))
        ensures A::owns(self as *mut void, sizeof(MN<K>), alignof(MN<K>)) && A::owns(q as *mut void, sizeof(MN<K>), alignof(MN<K>))
    {
        self.mn_take::<A>(q);
    }
}

spec fn mn_view<K>(n: *mut MN<K>) Seq<u64> {
    let ks: []u64 = unsafe (*n).ks;
    return ks.view();
}

fn mn_put<K>(q: *mut MN<K>, p: *mut MN<K>)
    requires Global::owns(p as *mut void, sizeof(MN<K>), alignof(MN<K>)) && Global::owns(q as *mut void, sizeof(MN<K>), alignof(MN<K>))
    ensures Global::owns(p as *mut void, sizeof(MN<K>), alignof(MN<K>)) && Global::owns(q as *mut void, sizeof(MN<K>), alignof(MN<K>))
    ensures mn_view::<K>(p) == old(mn_view::<K>(p))
{
    unsafe (*q).ks[0] = 3;
}

// An element of an array whose view a call keeps: the element of the earlier view.
fn mn_keep<K>(p: *mut MN<K>, q: *mut MN<K>, i: usize)
    requires i < 4 && Global::owns(p as *mut void, sizeof(MN<K>), alignof(MN<K>)) && Global::owns(q as *mut void, sizeof(MN<K>), alignof(MN<K>))
    ensures Global::owns(p as *mut void, sizeof(MN<K>), alignof(MN<K>)) && Global::owns(q as *mut void, sizeof(MN<K>), alignof(MN<K>))
{
    ghost let k0 = mn_view::<K>(p);
    mn_put::<K>(q, p);
    assert mn_view::<K>(p)[i as int] == k0[i as int] by {};
}

// Several results: the binder names their tuple.
fn res2(x: u32) (u32, u32)
    requires x < 9
    ensures |r| r.0 == x && r.1 == x + 1
{
    return x, x + 1;
}

struct QN {
    v: u64,
    ghost gi: int,
}

// A quantified claim: each node knows its index, so two indexes name two blocks.
struct QS
    invariant forall i in 0..self.ns.len() { Global::owns(self.ns[i] as *mut void, 16, 8) && unsafe (*self.ns[i]).gi == i }
{
    ghost ns: Seq<*mut QN>,
}

fn om_keep(t: &mut OM) {
    let q = t.p;
    unsafe *q = 7;
}

fn om_read(t: &OM) u64
    ensures |r| r == 7
{
    return unsafe *t.p;
}

fn vn_first(n: *mut VN) u32
    requires n != null && vn_ok(n)
    ensures |r| r == unsafe (*n).gk[0]
{
    return unsafe (*n).keys[0];
}

fn g_set(p: *mut GT, v: u16)
    requires p != null
    ensures unsafe (*p).total == v as int
{
    unsafe (*p).len = v;
    ghost unsafe (*p).total = v as int;
}

fn g_len(p: *mut GT) {
    unsafe (*p).len = 1;
}

// A call that writes another field of the value keeps its ghost field.
fn g_keep(p: *mut GT)
    requires p != null && unsafe (*p).total == 4
    panics if true
{
    g_len(p);
    assert unsafe (*p).total == 4 by {};
}

// Writes into one node's array through a pointer a generic method gives, moved by elements, keep
// another node.
struct FL<K> {
    len: u16,
    keys: [K; 4],
}

extend<K> FL<K> {
    const fn keys(self: *mut FL<K>) *mut K
        ensures |r| r == (&mut unsafe (*self).keys[0]) as *mut K
    {
        return &mut unsafe (*self).keys[0];
    }

    fn shift(self: *mut FL<K>) {
        unsafe memmove(self.keys() + 1, self.keys(), 2 * sizeof(K));
    }

    fn put(self: *mut FL<K>, x: K) {
        unsafe (*self).keys[1] = x;
    }
}

// The keys of a held node, none for another: a spec function of two paths.
spec fn fl_keys<K>(n: *mut FL<K>) Seq<K> {
    if !Global::owns(n as *mut void, sizeof(FL<K>), alignof(FL<K>)) {
        return Seq::<K>::empty();
    }
    let ks: []K = unsafe (*n).keys;
    return ks.view();
}

struct FS<K> {
    ghost ns: Seq<*mut FL<K>>,
    ghost ks: Seq<Seq<K>>,
}

// A call that writes into one node keeps the keys of every other node, a quantified fact through that
// function.
fn fl_all<K>(s: &mut FS<K>, a: *mut FL<K>, g: usize, x: K)
    requires (g as int) < s.ns.len() && s.ks.len() == s.ns.len() && a == s.ns[g as int]
    requires forall i in 0..s.ns.len() { Global::owns(s.ns[i] as *mut void, sizeof(FL<K>), alignof(FL<K>)) }
    requires forall i in 0..s.ns.len() { i == g as int || s.ns[i] != a }
    requires forall i in 0..s.ns.len() { fl_keys::<K>(s.ns[i]) == s.ks[i] }
    panics if true
{
    a.put(x);
    assert forall i in 0..s.ns.len() { i == g as int || fl_keys::<K>(s.ns[i]) == s.ks[i] } by {};
}

fn fl_frame<K, A: Allocator>(a: *mut FL<K>, b: *mut FL<K>, x: K)
    requires A::owns(a as *mut void, sizeof(FL<K>), alignof(FL<K>)) && A::owns(b as *mut void, sizeof(FL<K>), alignof(FL<K>))
    requires a != b && unsafe (*b).len == 3
    panics if true
{
    a.shift();
    let k = a.keys();
    unsafe k[1] = x;
    assert unsafe (*b).len == 3 by {};
}

fn two(p: *mut L, q: *mut L) usize
    requires p != q && Global::owns(p as *mut void, 32, 8) && Global::owns(q as *mut void, 32, 8)
    ensures |r| r == 5 && Global::owns(p as *mut void, 32, 8) && Global::owns(q as *mut void, 32, 8)
{
    unsafe (*p).len = 5;
    unsafe (*q).len = 6;
    return unsafe (*p).len;
}

fn main() i32 {
    let mut a = I { data: L { len: 0, keys: [0, 0, 0] }, edges: [0, 0, 0, 0] };
    let p = &mut a.data as *mut L;
    let mut c = Counted { n: 0 };
    ghost c.count = 0;
    bump(&mut c);
    let mut t = GT { len: 0 };
    g_set(&mut t, 4);
    let (u, w) = res2(3);
    assert u == 3 && w == 4 by {};
    return (put(p, 7) as usize + head(p)) as i32 - 19 + c.n as i32 + t.len as i32 - 5 + (w - u) as i32 - 1;
}
)",
        0,
    );
    // A write to one field after a call that borrowed another keeps the block the call gave back.
    b.add(
        "a block kept across a call that borrows another field",
        M"(struct Mp {
    n: u64,
    alloc: Global,
}

fn lend(a: &mut Global, p: *mut u64)
    requires Global::owns(p as *mut void, 8, 8) && unsafe *p == 3
    ensures Global::owns(p as *mut void, 8, 8) && unsafe *p == 3
    panics if false
{
}

fn f(m: &mut Mp, p: *mut u64) u64
    requires Global::owns(p as *mut void, 8, 8) && unsafe *p == 3
    ensures |r| r == 3 && Global::owns(p as *mut void, 8, 8)
    panics if false
{
    lend(&mut m.alloc, p);
    m.n = 1;
    return unsafe *p;
}

fn main() i32 {
    let mut g0 = Global {};
    let p = unsafe g0.alloc(8, 8) as *mut u64;
    if p == null {
        return 1;
    }
    unsafe *p = 3;
    let mut m = Mp { n: 0, alloc: Global {} };
    let r = f(&mut m, p);
    unsafe g0.dealloc(p as *mut void, 8, 8);
    return r as i32;
})",
        3,
    );
}

// A struct's invariant, which its own file's code keeps, and the blocks of `@owned` fields: an allocation,
// a `realloc` that keeps the elements, null, a generic element type.
fn invariant_proofs(b: &mut h::ExitBatch) {
    b.add(
        "functions that may panic where their 'panics if' holds, called where it does not",
        "fn at(xs: []u32, i: usize) u32\n    panics if i >= xs.len()\n{\n    if i >= xs.len() {\n        panic(\"at: out of bounds\");\n    }\n    return xs[i];\n}\n\nfn inc(x: u8) u8\n    panics if x == 255\n    ensures |r| r as int == x as int + 1\n{\n    if x == 255 {\n        panic(\"inc: overflow\");\n    }\n    return x + 1;\n}\n\nfn user(xs: []u32) u32\n    requires xs.len() > 2\n{\n    return at(xs, 1) / 2 + inc(3) as u32;\n}\n\ninterface C {\n    fn get(self: &Self, k: u32) u32 panics if k > 9;\n}\n\nstruct A {}\n\nextend A as C {\n    fn get(self: &Self, k: u32) u32\n        panics if k > 20\n    {\n        if k > 20 {\n            panic(\"big\");\n        }\n        return k;\n    }\n}\n\nfn main() i32 {\n    let mut v = Vector::<u32>::new();\n    v.push(1);\n    v.push(2);\n    v.push(3);\n    let a = A {};\n    return user(v.as_slice()) as i32 + a.get(1) as i32 - 6;\n}\n",
        0,
    );
    b.add(
        "an invariant broken after the only operation that may panic",
        "struct C\n    invariant self.n <= self.max\n{\n    n: u32,\n    max: u32,\n}\nextend C {\n    fn reset(self: &mut C, k: u32)\n        panics if k == 0\n    {\n        let q = 10 / k;\n        self.n = 1;\n        self.max = 0;\n        self.n = q - q;\n    }\n}\nfn main() i32 {\n    let mut c = C { n: 0, max: 3 };\n    c.reset(2);\n    return c.n as i32;\n}\n",
        0,
    );
    b.add(
        "a box with an invariant over its block: zero-sized values, a destructor, shared parameters",
        "import std::spec::seq as *;\n\nstruct Bx<T, A: Allocator = Global>\n    invariant sizeof(T) == 0 || block(self.ptr).len() == 1 && A::owns(self.ptr, sizeof(T), alignof(T))\n{\n    @owned\n    ptr: *mut T,\n    alloc: A,\n}\n\nextend<T, A: Allocator> Bx<T, A> {\n    fn new_in(alloc: A, value: T) Bx<T, A> {\n        let mut a = alloc;\n        let p = if sizeof(T) == 0 {\n            dangling::<T>()\n        } else {\n            (unsafe a.alloc(sizeof(T), alignof(T))) as *mut T\n        };\n        unsafe p[0] = value;\n        return Bx::<T, A> { ptr: p, alloc: a };\n    }\n\n    fn get(self: &Bx<T, A>) &T\n        ensures |r| *r == unsafe self.ptr[0]\n    {\n        return unsafe &self.ptr[0];\n    }\n\n    fn set(self: &mut Bx<T, A>, value: T) {\n        unsafe self.ptr[0].free();\n        unsafe self.ptr[0] = value;\n    }\n}\n\nextend<T, A: Allocator> Bx<T, A> as Free {\n    fn free(self: &mut Bx<T, A>) {\n        self.ptr.free();\n        if sizeof(T) != 0 {\n            unsafe self.alloc.dealloc(self.ptr, sizeof(T), alignof(T));\n        }\n    }\n}\n\nextend<T: Eq, A: Allocator> Bx<T, A> as Eq {\n    spec fn equiv(self: &Bx<T, A>, other: &Bx<T, A>) bool {\n        return T::equiv(&unsafe self.ptr[0], &unsafe other.ptr[0]);\n    }\n\n    fn eq(self: &Bx<T, A>, other: &Bx<T, A>) bool {\n        return unsafe self.ptr[0] == unsafe other.ptr[0];\n    }\n\n    fn ne(self: &Bx<T, A>, other: &Bx<T, A>) bool {\n        return !self.eq(other);\n    }\n\n    lemma equiv_refl(a: &Bx<T, A>) {\n        T::equiv_refl(&unsafe a.ptr[0]);\n    }\n\n    lemma equiv_sym(a: &Bx<T, A>, b: &Bx<T, A>) {\n        T::equiv_sym(&unsafe a.ptr[0], &unsafe b.ptr[0]);\n    }\n\n    lemma equiv_trans(a: &Bx<T, A>, b: &Bx<T, A>, c: &Bx<T, A>) {\n        T::equiv_trans(&unsafe a.ptr[0], &unsafe b.ptr[0], &unsafe c.ptr[0]);\n    }\n}\n\nstruct E {}\n\nfn main() i32 {\n    let mut b = Bx::<u32, Global>::new_in(Global {}, 3);\n    b.set(4);\n    let c = Bx::<u32, Global>::new_in(Global {}, 4);\n    let _z = Bx::<E, Global>::new_in(Global {}, E {});\n    if !(b == c) {\n        return 1;\n    }\n    return *b.get() as i32 - 4;\n}\n",
        0,
    );
    b.add(
        "an invariant broken across a call that cannot panic",
        "struct C\n    invariant self.n <= self.max\n{\n    n: u32,\n    max: u32,\n}\n\nfn other()\n    ensures true\n{\n    let _x = 1;\n}\n\nfn good() u32\n    ensures |r| r == 2\n{\n    let mut c = C { n: 0, max: 5 };\n    c.n = 100;\n    other();\n    c.n = 0;\n    return 2 + c.n;\n}\n\nfn main() i32 {\n    return good() as i32 - 2;\n}\n",
        0,
    );
    b.add(
        "a write through a copy of an owned field keeps the block's length",
        "import std::spec::seq as *;\n\nstruct B\n    invariant block(self.p).len() == 4\n{\n    @owned\n    p: *mut u32,\n}\n\nextend B {\n    fn poke(self: &mut B) u32 {\n        let q = self.p;\n        unsafe q[1] = 5;\n        return unsafe self.p[3];\n    }\n}\n\nfn main() i32 {\n    return 0;\n}\n",
        0,
    );
    b.add(
        "a receiver lent to a call that keeps no borrow keeps its facts past later calls",
        "struct P {\n    x: u32,\n    v: Vector<u32>,\n}\nextend P {\n    fn bump(self: &mut P) requires self.x < 10 ensures self.x == old(self.x) + 1 {\n        self.x += 1;\n    }\n}\nfn other() {\n    print(\"\");\n}\nfn kept() u32 ensures |r| r == 2 {\n    let mut p = P { x: 1, v: Vector::<u32>::new() };\n    p.bump();\n    other();\n    return p.x;\n}\nfn main() i32 {\n    return kept() as i32 - 2;\n}\n",
        0,
    );
    b.add(
        "struct invariants and owned blocks",
        M"(import std::spec::seq as *;

pub struct Counter
    invariant self.n <= self.max
{
    n: u32,
    max: u32,
}

extend Counter {
    pub fn new(max: u32) Counter {
        return Counter { n: 0, max: max };
    }

    pub fn bump(self: &mut Counter) {
        if self.n < self.max {
            self.n += 1;
        }
    }

    pub const fn get(self: &Counter) u32 {
        return self.n;
    }

    pub fn reset(self: &mut Counter, m: u32) {
        self.max = m;
        self.n = 0;
    }
}

fn within(c: &Counter)
    ensures c.n <= c.max
{}

spec fn small(c: &Counter) bool {
    return c.n <= 100;
}

lemma same(c: &Counter)
    requires small(c)
    ensures small(c)
{}

pub struct Buf {
    @owned
    p: *mut u32,
    cap: usize,
}

extend Buf {
    pub fn make(n: usize) Buf
        requires n > 0 && n < 1000
        ensures |r| block(r.p).len() == n as nat && r.cap == n && (r.p as usize & 3) == 0
        ensures |r| Global::owns(r.p, n * 4, 4)
    {
        let mut g = Global {};
        let p = unsafe g.alloc(n * 4, 4) as *mut u32;
        return Buf { p: p, cap: n };
    }

    pub fn grow(self: &mut Buf, x: u32)
        requires block(self.p).len() == self.cap as nat && self.cap > 0 && self.cap < 1000 && (self.p as usize & 3) == 0
        requires Global::owns(self.p, self.cap * 4, 4)
        ensures block(self.p).len() == old(self.cap) as nat * 2 && self.cap == old(self.cap) * 2
        ensures block(self.p)[0] == x && (self.p as usize & 3) == 0
        ensures Global::owns(self.p, self.cap * 4, 4)
    {
        unsafe self.p[0] = x;
        let mut g = Global {};
        let np = unsafe g.realloc(self.p, self.cap * 4, self.cap * 8, 4) as *mut u32;
        self.p = np;
        self.cap = self.cap * 2;
    }

    pub const fn first(self: &Buf) u32
        requires block(self.p).len() >= 1
        ensures |r| r == block(self.p)[0]
    {
        return unsafe self.p[0];
    }

    pub fn set0(self: &mut Buf, x: u32)
        requires block(self.p).len() >= 1 && self.cap < 1000 && Global::owns(self.p, self.cap * 4, 4)
        ensures Global::owns(self.p, self.cap * 4, 4)
        ensures block(self.p)[0] == x && block(self.p).len() == old(block(self.p).len()) && self.cap == old(self.cap)
    {
        unsafe self.p[0] = x;
    }

    pub fn release(self: &mut Buf)
        requires self.cap < 1000 && Global::owns(self.p, self.cap * 4, 4)
        ensures block(self.p).len() == 0
    {
        let mut g = Global {};
        unsafe g.dealloc(self.p, self.cap * 4, 4);
        self.p = null;
        self.cap = 0;
    }
}

pub struct Many<T> {
    @owned
    p: *mut T,
    cap: usize,
}

extend<T> Many<T> {
    pub fn make(n: usize) Many<T>
        requires n > 0 && n < 1000 && sizeof(T) < 1000
        ensures |r| block(r.p).len() == n as nat && r.cap == n
        ensures |r| Global::owns(r.p, n * sizeof(T), alignof(T))
    {
        let mut g = Global {};
        let p = unsafe g.alloc(n * sizeof(T), alignof(T)) as *mut T;
        return Many::<T> { p: p, cap: n };
    }

    pub fn release(self: &mut Many<T>)
        requires self.cap < 1000 && sizeof(T) < 1000 && Global::owns(self.p, self.cap * sizeof(T), alignof(T))
    {
        let mut g = Global {};
        unsafe g.dealloc(self.p, self.cap * sizeof(T), alignof(T));
        self.p = null;
        self.cap = 0;
    }
}

fn main() i32 {
    let mut c = Counter::new(3);
    c.bump();
    c.bump();
    within(&c);
    let mut m = Many::<u64>::make(3);
    m.release();
    let mut b = Buf::make(2);
    b.grow(7);
    b.release();
    let mut d = Buf::make(1);
    d.set0(5);
    let v = unsafe d.p[0];
    d.release();
    return (c.get() + v) as i32 - 7;
}
)",
        0,
    );
    b.add(
        "a wrapper struct inherits a field's invariant across construction, reads, and autoref calls",
        M"(struct Tag {}
struct Inner<K, V>
    invariant self.x >= 0
{
    x: i32,
    k: *mut K,
    v: *mut V,
}
extend<K, V> Inner<K, V> {
    const fn new() Inner<K, V> {
        return Inner::<K, V> { x: 0, k: null, v: null };
    }
    fn bump(self: &mut Inner<K, V>)
        requires self.x < 100
        ensures self.x == old(self.x) + 1
        panics if true
    {
        self.x += 1;
    }
}
struct Wrap<T> {
    m: Inner<T, Tag>,
}
extend<T> Wrap<T> {
    const fn new() Wrap<T> {
        return Wrap::<T> { m: Inner::<T, Tag>::new() };
    }
    const fn get(self: &Wrap<T>) i32
        ensures |r| r >= 0
    {
        return self.m.x;
    }
    fn bump(self: &mut Wrap<T>)
        requires self.m.x < 100
        ensures self.m.x == old(self.m.x) + 1
        panics if true
    {
        self.m.bump();
    }
}
fn main() i32 {
    let mut w = Wrap::<u32>::new();
    w.bump();
    return w.get() - 1;
}
)",
        0,
    );
}

// Positive regressions for prover completeness and cost rules: same-linear-form congruence,
// inner loop decreases inside recursive functions, opposite unit rows at loop exit,
// large-invariant unconditional conjuncts, unit-difference bound refutation,
// slice-index aggregate eta, panics-if-true overflow cap, read-only loop call and autoref frame,
// update-chain select folding, Drain free loop, raw-pointer writes through &mut struct,
// raw-pointer element clone, ghost borrow in ptr_cast body, pointer difference on invariant holders,
// fresh builder beside lent map, and static-writing Ord::cmp.
fn prover_btree_proofs(b: &mut h::ExitBatch) {
    b.add(
        "prover completeness and cost rules on pure, loop, and seq code",
        M"(import std::spec::seq as *;

@trusted
spec fn f_u(x: int) int;

// Same linear form a + (b - 1) vs (a + b) - 1 without an intermediate equality assert.
lemma same_linear_form(a: int, b: int)
    ensures f_u(a + (b - 1)) == f_u(a + b - 1)
{}

// Recursive function with an inner loop carrying its own decreases measure.
fn rec_inner_loop(d: usize, n: usize) usize
    requires d < 100 && n < 100
    decreases d
    ensures |r| r == d + n || d == 0 && r == n
{
    let mut i: usize = 0;
    while i < n
        invariant i <= n
        decreases n - i
    {
        i += 1;
    }
    if d == 0 {
        return i;
    }
    let _ = rec_inner_loop(d - 1, n);
    return d + i;
}

// while e < n invariant e <= n exits with e == n merged in CC without an explicit assert.
fn loop_exit_eq(n: usize)
    ensures f_u(n as int) == f_u(n as int)
{
    let mut e: usize = 0;
    while e < n
        invariant e <= n
    {
        e += 1;
    }
    assert f_u(e as int) == f_u(n as int) by {};
}

// A large (> 8-leaf) struct invariant surfaces its unconditional conjunct at top-level goals.
spec fn sorted2(s: Seq<int>) bool {
    return forall i in 0..s.len() { s[i] >= 0 };
}

struct BigInv
    invariant (self.a == 0 && self.b == 0 && self.c == 0 || self.a > 0 && self.b >= 0 && self.c >= 0 && self.d >= 0 && self.e >= 0) && sorted2(self.s) && self.a as int <= self.b as int + 10
{
    a: usize,
    b: usize,
    c: usize,
    d: usize,
    e: usize,
    ghost s: Seq<int>,
}

fn large_inv_conjunct(x: &BigInv)
    ensures sorted2(x.s)
{}

// Unit-difference bound chain across many inequalities.
lemma unit_diff_chain(
    x0: int, x1: int, x2: int, x3: int, x4: int, x5: int, x6: int, x7: int,
    y0: int, y1: int, y2: int, y3: int, y4: int, y5: int, y6: int, y7: int,
)
    requires x0 <= x1 && x1 <= x2 && x2 <= x3 && x3 <= x4 && x4 <= x5 && x5 <= x6 && x6 <= x7
    requires y0 <= y1 && y1 <= y2 && y2 <= y3 && y3 <= y4 && y4 <= y5 && y5 <= y6 && y6 <= y7
    requires x7 <= y0 && y7 <= x0
    ensures x0 == y7
{}

// Read-only loop call (no decreases) writes no memory.
fn readonly_spin(n: usize) usize
    requires n < 1000
{
    let mut i: usize = 0;
    while i < n
        invariant i <= n
    {
        i += 1;
    }
    return i;
}

fn readonly_loop_keeps_mem(p: &u64, n: usize) u64
    requires n < 1000
    ensures |r| r == *p
{
    let v = *p;
    let _ = readonly_spin(n);
    assert *p == v by {};
    return *p;
}

// frame_call names an auto-borrowed place's reference.
struct Counter {
    n: usize,
}

extend Counter {
    fn bump(self: &mut Counter)
        requires self.n < 100
        ensures self.n == old(self.n) + 1
    {
        self.n += 1;
    }
}

fn autoref_frame(a: &mut Counter, b: &Counter)
    requires a.n < 50
    ensures b.n == old(b.n)
{
    let old_b = b.n;
    a.bump();
    assert b.n == old_b by {};
}

// panics if false keeps exact checked addition.
fn no_panic_exact_add(x: usize) usize
    requires x < 100
    panics if false
    ensures |r| r == x + 1
{
    return x + 1;
}

// Reading an untouched field through an update-chain equality.
struct State {
    a: u64,
    b: u64,
    c: u64,
}

struct Wrap {
    m: State,
}

fn upd_chain_sel(w: Wrap) Wrap
    requires w.m.a < 100
    ensures |r| r.m == (State { a: w.m.a + 1, b: w.m.b, c: w.m.c })
{
    let mut s = w.m;
    s.a += 1;
    return Wrap { m: s };
}

fn upd_chain_caller(w: Wrap)
    requires w.m.a < 50
{
    let r = upd_chain_sel(w);
    assert r.m.b == w.m.b && r.m.c == w.m.c by {};
}

// Slice-index aggregate eta matches Seq::index.
@derive(Copy)
struct ByteWrap {
    v: u8,
}

spec fn copied_w(out: Seq<ByteWrap>, oo: int, src: Seq<ByteWrap>, c: int) Seq<ByteWrap>
    decreases src.len() - c
{
    return if c >= src.len() || c < 0 || oo < 0 || oo + src.len() > out.len() {
        out
    } else {
        copied_w(out.update(oo + c, src[c]), oo, src, c + 1)
    };
}

fn slice_eta_copy(out: []mut ByteWrap, oo: usize, src: []ByteWrap)
    requires oo as int + src.len() as int <= out.len() as int
    ensures out.len() == old(out.len()) && out.view() == copied_w(old(out.view()), oo as int, src.view(), 0)
{
    for c in 0..src.len()
        invariant out.len() == old(out.len()) && copied_w(out.view(), oo as int, src.view(), c as int) == copied_w(
            old(out.view()),
            oo as int,
            src.view(),
            0,
        )
    {
        ghost let o0 = out.view();
        out[oo + c] = src[c];
        assert copied_w(o0, oo as int, src.view(), c as int) == copied_w(out.view(), oo as int, src.view(), c as int + 1) by {};
    }
    assert copied_w(out.view(), oo as int, src.view(), src.len() as int) == out.view() by {};
}

// panics if true with an unprovable checked addition finishes cheaply.
fn panics_true_ovf(k: usize) usize
    panics if true
    ensures |r| r == k || r != k
{
    return k + 1;
}

// Nested counted for-loop with invariant inside an `assert .. by` block (no contract-block double-count).
fn assert_by_inner_for(n: usize) usize
    requires n < 16
    ensures |r| r == n
{
    assert n < 16 by {
        for j in 0..n
            invariant j <= n
        {}
    };
    return n;
}

// Nested pure call inside a lemma argument reading a ghost variable.
const fn ghost_id(x: i64) i64 {
    return x;
}

lemma ghost_take(x: i64)
    ensures x == x
{}

fn nested_ghost_arg(n: usize) {
    ghost let g: i64 = n as i64;
    ghost_take(ghost_id(g));
}

// Parenthesized raw-pointer ghost-field assignment.
struct GhostCell {
    x: u64,
    ghost g: int,
}

fn write_paren_ghost(p: *mut GhostCell)
    requires p != null && Global::owns(p, sizeof(GhostCell), alignof(GhostCell))
    ensures Global::owns(p, sizeof(GhostCell), alignof(GhostCell)) && unsafe (*p).g == 7
{
    unsafe {
        ghost (*p).g = 7;
    }
}

// Custom `Eq::equiv` + `Eq::eq` inherits default `Eq::ne` without rewriting it.
struct CustomEq {
    a: u32,
    b: u32,
}

extend CustomEq as Eq {
    spec fn equiv(self: &CustomEq, other: &CustomEq) bool {
        return self.a == other.a;
    }

    pub fn eq(self: &CustomEq, other: &CustomEq) bool {
        return self.a == other.a;
    }

    lemma equiv_refl(a: &CustomEq) {}

    lemma equiv_sym(a: &CustomEq, b: &CustomEq) {}

    lemma equiv_trans(a: &CustomEq, b: &CustomEq, c: &CustomEq) {}
}

// Transitive superinterface `MyKey: Hash` satisfies cell-free `Hash` conformance.
interface MyKey: Hash {}

@derive(Eq, Hash)
struct WrapKey<K: MyKey> {
    k: K,
}

fn main() i32 {
    same_linear_form(3, 5);
    let _ = rec_inner_loop(2, 3);
    loop_exit_eq(4);
    let mut bi = BigInv { a: 0, b: 0, c: 0, d: 0, e: 0 };
    ghost bi.s = Seq::<int>::empty();
    large_inv_conjunct(&bi);
    let mut c = Counter { n: 1 };
    let b = Counter { n: 7 };
    autoref_frame(&mut c, &b);
    let x: u64 = 9;
    let _ = readonly_loop_keeps_mem(&x, 2);
    let _ = no_panic_exact_add(10);
    upd_chain_caller(Wrap { m: State { a: 1, b: 2, c: 3 } });
    let mut out = [ByteWrap { v: 0 }; 4];
    let src = [ByteWrap { v: 1 }, ByteWrap { v: 2 }];
    slice_eta_copy(out[0..4], 1, src[0..2]);
    let _ = panics_true_ovf(5);
    let _ = assert_by_inner_for(4);
    nested_ghost_arg(3);
    let ce1 = CustomEq { a: 1, b: 2 };
    let ce2 = CustomEq { a: 1, b: 9 };
    assert(!(ce1 != ce2));
    return 0;
})",
        0,
    );
    b.add(
        "prover heap, Drain, raw-pointer, ghost-borrow, and static-Ord rules",
        M"(import std::spec::seq as *;

// Drain-like Free::free with a natural while-let loop dropping a generic value.
struct DrainLike<T>
    invariant self.rem == 0 && self.p == null || self.rem > 0 && self.p != null && Global::owns(self.p, sizeof(T), alignof(T))
{
    p: *mut T,
    rem: usize,
}

extend<T> DrainLike<T> {
    fn next(self: &mut DrainLike<T>) Option<T>
        panics if false
    {
        if self.rem == 0 {
            return None;
        }
        let v = unsafe *self.p;
        let mut g = Global {};
        unsafe g.dealloc(self.p, sizeof(T), alignof(T));
        self.p = null;
        self.rem = 0;
        return Some(v);
    }
}

extend<T> DrainLike<T> as Free {
    fn free(self: &mut DrainLike<T>) {
        while let Some(_) = self.next() {}
    }
}

// Raw-pointer writes through a &mut struct parameter forward and frame.
struct BoxVal {
    x: u64,
}

struct PairPtr {
    a: *mut u64,
    b: *mut u64,
}

struct BoxPair {
    ba: *mut BoxVal,
    bb: *mut BoxVal,
}

fn raw_mut_write_u64(s: &mut PairPtr)
    requires s.a != null && s.b != null && Global::owns(s.a, 8, 8) && Global::owns(s.b, 8, 8) && unsafe *s.a == 7
    ensures Global::owns(s.a, 8, 8) && Global::owns(s.b, 8, 8) && unsafe *s.a == 7 && unsafe *s.b == 3
{
    unsafe *s.b = 3;
}

fn raw_mut_write_field(s: &mut BoxPair)
    requires s.ba != null && s.bb != null && Global::owns(s.ba, sizeof(BoxVal), alignof(BoxVal)) && Global::owns(s.bb, sizeof(BoxVal), alignof(BoxVal)) && unsafe (*s.ba).x == 9
    ensures Global::owns(s.ba, sizeof(BoxVal), alignof(BoxVal)) && Global::owns(s.bb, sizeof(BoxVal), alignof(BoxVal)) && unsafe (*s.ba).x == 9 && unsafe (*s.bb).x == 4
{
    unsafe (*s.bb).x = 4;
}

// Auto-borrowed raw-pointer element clone keeps the pointer across V::clone.
struct NodeV<V> {
    vals: [V; 2],
}

extend<V> NodeV<V> {
    const fn vals(self: *mut NodeV<V>) *mut V
        ensures |r| r == (&mut unsafe (*self).vals[0]) as *mut V
    {
        return &mut unsafe (*self).vals[0];
    }
}

fn raw_elem_clone<V: Clone>(n: *mut NodeV<V>) V
    requires n != null
{
    return unsafe n.vals()[0].clone();
}

// Shared borrow of a &mut self field to a ghost lemma in a ptr_cast body does not escape self.m.
struct GMod {
    n: u64,
}

lemma touch_mod(m: &GMod)
    ensures m.n == m.n
{}

struct GhostHolder
    invariant self.p != null && Global::owns(self.p, 8, 8) && self.m.n == unsafe *self.p
{
    p: *mut u64,
    ghost m: GMod,
}

extend GhostHolder {
    fn update(self: &mut GhostHolder, v: u64)
        panics if false
    {
        let q = self.p as *mut void;
        let _ = q;
        touch_mod(&self.m);
        unsafe *self.p = v;
        ghost self.m = GMod { n: v };
    }
}

extend GhostHolder as Free {
    fn free(self: &mut GhostHolder) {
        let mut g = Global {};
        unsafe g.dealloc(self.p, 8, 8);
    }
}

// Pointer difference returned from an invariant-holding struct is allowed.
struct SpanHolder
    invariant self.base != null && self.base as usize <= self.cur as usize && Global::owns(self.base, 16, 8)
{
    base: *mut u8,
    cur: *mut u8,
}

extend SpanHolder {
    const fn used(self: &SpanHolder) usize {
        return self.cur as usize - self.base as usize;
    }
}

extend SpanHolder as Free {
    fn free(self: &mut SpanHolder) {
        let mut g = Global {};
        unsafe g.dealloc(self.base, 16, 8);
    }
}

// Fresh owning builder value beside a lent holder across a panicking call.
struct OwnOne
    invariant self.p == null || Global::owns(self.p, 8, 8)
{
    p: *mut u64,
}

extend OwnOne as Free {
    fn free(self: &mut OwnOne) {
        if self.p != null {
            let mut g = Global {};
            unsafe g.dealloc(self.p, 8, 8);
            self.p = null;
        }
    }
}

fn fresh_beside_lent(src: &OwnOne) OwnOne
    panics if true
{
    let mut dst = OwnOne { p: null };
    if src.p != null {
        let mut g = Global {};
        let q = (unsafe g.alloc(8, 8)) as *mut u64;
        unsafe *q = unsafe *src.p;
        dst.p = q;
    }
    return dst;
}

// Ord::cmp writing a static counter directly proves, and generic K::cmp preserves heap memory
// while keeping an invariant static's invariant.
static mut CMP_COUNT: u64 = 0;
static mut INV_CNT: u64 = 1 invariant INV_CNT > 0;

struct CntKey {
    v: u64,
}

extend CntKey as Eq {
    pub fn eq(self: &CntKey, other: &CntKey) bool {
        return self.v == other.v;
    }
}

extend CntKey as Ord {
    pub fn cmp(self: &CntKey, other: &CntKey) i32 {
        unsafe CMP_COUNT += 1;
        return self.v.cmp(&other.v);
    }
}

fn generic_cmp_keeps_heap<K: Ord>(a: &K, b: &K, p: &u64) i32
    ensures *p == old(*p)
{
    let c = a.cmp(b);
    let g = unsafe INV_CNT;
    assert g > 0 by {};
    return c;
}

extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
    fn memmove(dst: *mut void, src: *const void, n: usize) *mut void;
}

fn slice_memcpy_typed<T>(dst: []mut T, src: []mut T)
    requires dst.len() >= 2 && src.len() >= 2 && sizeof(T) > 0
    ensures dst.view()[0] == src.view()[0] && dst.view()[1] == src.view()[1] && src.view() == old(src.view())
    panics if false
{
    unsafe {
        memcpy(dst.ptr, src.ptr, 2 * sizeof(T));
    }
}

fn slice_memmove_typed<T>(v: []mut T)
    requires v.len() >= 3 && sizeof(T) > 0
    ensures v.view()[1] == old(v.view())[0] && v.view()[2] == old(v.view())[1]
    panics if false
{
    unsafe {
        memmove(v.ptr + 1, v.ptr, 2 * sizeof(T));
    }
}

interface ProbeCmp<T>: Copy {
    fn cmp(self: Self, a: &T, b: &T) i32
        panics if true;
}

@derive(Copy)
struct ProbeU64 {}

extend ProbeU64 as ProbeCmp<u64> {
    fn cmp(self: ProbeU64, a: &u64, b: &u64) i32
        panics if true
    {
        return a.cmp(b);
    }
}

fn cell_free_dual_walk<T, C: ProbeCmp<T>>(v: []mut T, c: C) i32
    requires v.len() >= 2
    ensures cell_free::<T>() ==> v.view() == old(v.view())
    panics if true
{
    return c.cmp(&unsafe v.ptr[0], &unsafe v.ptr[1]);
}

fn as_mut_slice_relink(v: &mut Vector<u64>)
    requires v.view().len() >= 2
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view())) && seq_sorted(v.view())
    panics if true
{
    ghost let s0 = v.view();
    v.as_mut_slice().swap(0, 1);
    ghost let s1 = v.view();
    assert s1[0] == s0[1] && s1[1] == s0[0] by {};
    v.sort();
    seq_perm_trans(v.view(), s1, s0);
}

fn alloc_dealloc_fresh_keeps_slice<T, A: Allocator>(v: []mut T, alloc0: A)
    requires v.len() >= 1 && sizeof(T) > 0 && v.len() as int <= isize::MAX as int / sizeof(T) as int
    ensures v.view() == old(v.view())
    panics if true
{
    let mut alloc = alloc0;
    let buf = (unsafe alloc.alloc(v.len() * sizeof(T), alignof(T))) as *mut T;
    unsafe alloc.dealloc(buf, v.len() * sizeof(T), alignof(T));
}

fn method_turbofish_sort_by_key<T, K: Ord, F: fn(&T) K>(v: &mut Vector<T>, key: F)
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    panics if true
{
    v.as_mut_slice().sort_by_key::<K, F>(key);
}

struct OwnedBuf<T>
    invariant self.cap >= 4 && block(self.ptr).len() == self.cap as int
{
    @owned ptr: *mut T,
    cap: usize,
}

extend<T> OwnedBuf<T> {
    fn copy_pair_typed(self: &mut OwnedBuf<T>)
        requires sizeof(T) > 0 && 2 * sizeof(T) as int <= isize::MAX as int
        ensures block(self.ptr)[2] == old(block(self.ptr))[0]
        ensures block(self.ptr)[3] == old(block(self.ptr))[1]
        ensures block(self.ptr)[1] == old(block(self.ptr))[1]
        panics if false
    {
        unsafe {
            memcpy(self.ptr + 2, self.ptr, 2 * sizeof(T));
        }
    }
}

lemma builtin_and_mask_type_path_equiv(a: u32, m: Mask<4>)
    ensures u32::equiv(&a, &a) && Mask::<4>::equiv(&m, &m)
{
    u32::equiv_refl(&a);
    Mask::<4>::equiv_refl(&m);
}

lemma res_if_let_laws<T: Eq, E: Eq>(a: &Result<T, E>, b: &Result<T, E>)
    requires Result::<T, E>::equiv(a, b)
    ensures Result::<T, E>::equiv(a, a) && Result::<T, E>::equiv(b, a)
{
    if let Ok(x) = a {
        T::equiv_refl(x);
        if let Ok(y) = b {
            T::equiv_sym(x, y);
        }
    }
    if let Err(x) = a {
        E::equiv_refl(x);
        if let Err(y) = b {
            E::equiv_sym(x, y);
        }
    }
}

struct GFloat<const E: usize, const F: usize> {
    bits: UInt<{1 + E + F}>,
}

lemma gfloat_member_and_method_equiv<const E: usize, const F: usize>(a: &GFloat<E, F>, b: &GFloat<E, F>)
    requires UInt::<{1 + E + F}>::equiv(&a.bits, &b.bits)
    ensures a.bits == a.bits && a.bits.equiv(&b.bits)
{}

fn gfloat_method_hash_into<const E: usize, const F: usize, H: Hasher>(a: &GFloat<E, F>, h: &mut H)
    ensures *h == after_all(&old(*h), UInt::<{1 + E + F}>::hash_chunks(&a.bits))
{
    a.bits.hash_into(h);
}

struct RefWrap<T> {
    @owned ptr: *mut T,
}

extend<T> RefWrap<T> {
    const fn get(self: &RefWrap<T>) &T {
        return &unsafe self.ptr[0];
    }
}

extend<T: Eq> RefWrap<T> as Eq {
    spec fn equiv(self: &RefWrap<T>, other: &RefWrap<T>) bool {
        return T::equiv(self.get(), other.get());
    }
    lemma equiv_refl(a: &RefWrap<T>) {
        T::equiv_refl(a.get());
    }
    lemma equiv_sym(a: &RefWrap<T>, b: &RefWrap<T>) {
        T::equiv_sym(a.get(), b.get());
    }
    lemma equiv_trans(a: &RefWrap<T>, b: &RefWrap<T>, c: &RefWrap<T>) {
        T::equiv_trans(a.get(), b.get(), c.get());
    }
    pub const fn eq(self: &RefWrap<T>, other: &RefWrap<T>) bool {
        return *self.get() == *other.get();
    }
}

struct AllocRefWrap<T, A: Allocator>
    invariant block(self.ptr).len() == 1
{
    @owned ptr: *mut T,
    alloc: A,
}

extend<T, A: Allocator> AllocRefWrap<T, A> {
    const fn get(self: &AllocRefWrap<T, A>) &T {
        return unsafe &self.ptr[0];
    }
}

extend<T: Eq, A: Allocator> AllocRefWrap<T, A> as Eq {
    spec fn equiv(self: &AllocRefWrap<T, A>, other: &AllocRefWrap<T, A>) bool {
        return T::equiv(self.get(), other.get());
    }
    lemma equiv_refl(a: &AllocRefWrap<T, A>) {
        T::equiv_refl(a.get());
    }
    lemma equiv_sym(a: &AllocRefWrap<T, A>, b: &AllocRefWrap<T, A>) {
        T::equiv_sym(a.get(), b.get());
    }
    lemma equiv_trans(a: &AllocRefWrap<T, A>, b: &AllocRefWrap<T, A>, c: &AllocRefWrap<T, A>) {
        T::equiv_trans(a.get(), b.get(), c.get());
    }
    pub const fn eq(self: &AllocRefWrap<T, A>, other: &AllocRefWrap<T, A>) bool {
        return *self.get() == *other.get();
    }
}

extend<T: Hash, A: Allocator> AllocRefWrap<T, A> as Hash {
    spec fn hash_chunks(self: &AllocRefWrap<T, A>) Seq<Seq<u8>> {
        return self.get().hash_chunks();
    }
    lemma hash_equiv(a: &AllocRefWrap<T, A>, b: &AllocRefWrap<T, A>) {
        T::hash_equiv(a.get(), b.get());
    }
    pub fn hash_into<H: Hasher>(self: &AllocRefWrap<T, A>, h: &mut H) {
        self.get().hash_into(h);
    }
}

lemma float_general_laws(a: f64, b: f64, f: f32, u: u64, v: u64)
    requires !a.is_nan() && !b.is_nan() && !f.is_nan()
    requires u < 4294967296 && v < 4294967296
    ensures a * a >= 0.0
    ensures a.is_finite() && a != 0.0 ==> a / a == 1.0
    ensures a.is_normal() && a > 0.0 ==> a.sqrt().is_normal() && a.sqrt() > 0.0
    ensures a >= 0.0 && (a * a).is_normal() ==> (a * a).sqrt() == a
    ensures f >= 0.0 && (f * f).is_normal() ==> (f * f).sqrt() == f
    ensures a >= 0.0 && (a * a).is_normal() && a * a <= b ==> a <= b.sqrt()
    ensures a >= 0.0 && (a * a).is_normal() && 0.0 <= b && b <= a * a ==> b.sqrt() <= a
    ensures b.is_normal() && b > 0.0 ==> b.to_bits() - 1 <= (b.sqrt() * b.sqrt()).to_bits()
        && (b.sqrt() * b.sqrt()).to_bits() <= b.to_bits() + 1
    ensures (u as f64) * (v as f64) == (u * v) as f64
    ensures (u as f64) + (v as f64) == (u + v) as f64
{}

lemma float_ftoi_exact_bracket(y: f64, s: u64)
    requires s <= 4294967295
    requires s as f64 <= y && y < (s + 1) as f64
    ensures unsafe y.to_int_unchecked::<u64>() == s
{}

fn main() i32 {
    let mut d = DrainLike::<u64> { p: null, rem: 0 };
    let _ = d.next();
    let mut g = Global {};
    let pa = (unsafe g.alloc(8, 8)) as *mut u64;
    let pb = (unsafe g.alloc(8, 8)) as *mut u64;
    unsafe *pa = 7;
    unsafe *pb = 0;
    let mut pr = PairPtr { a: pa, b: pb };
    raw_mut_write_u64(&mut pr);
    unsafe g.dealloc(pr.a, 8, 8);
    unsafe g.dealloc(pr.b, 8, 8);
    let pba = (unsafe g.alloc(sizeof(BoxVal), alignof(BoxVal))) as *mut BoxVal;
    let pbb = (unsafe g.alloc(sizeof(BoxVal), alignof(BoxVal))) as *mut BoxVal;
    unsafe (*pba).x = 9;
    unsafe (*pbb).x = 0;
    let mut bp = BoxPair { ba: pba, bb: pbb };
    raw_mut_write_field(&mut bp);
    unsafe g.dealloc(bp.ba, sizeof(BoxVal), alignof(BoxVal));
    unsafe g.dealloc(bp.bb, sizeof(BoxVal), alignof(BoxVal));
    let mut nv = NodeV::<u64> { vals: [5, 6] };
    let _ = raw_elem_clone::<u64>(&mut nv);
    let hp = (unsafe g.alloc(8, 8)) as *mut u64;
    unsafe *hp = 1;
    let mut hd = GhostHolder { p: hp };
    ghost hd.m = GMod { n: 1 };
    hd.update(42);
    let sp = (unsafe g.alloc(16, 8)) as *mut u8;
    let sh = SpanHolder { base: sp, cur: sp };
    let _ = sh.used();
    let o = OwnOne { p: null };
    let o2 = fresh_beside_lent(&o);
    let _ = o2;
    let a: u64 = 7;
    let k1 = CntKey { v: 1 };
    let k2 = CntKey { v: 2 };
    let _ = generic_cmp_keeps_heap(&k1, &k2, &a);
    let mut s1: [u64; 3] = [1, 2, 3];
    let mut s2: [u64; 3] = [4, 5, 6];
    slice_memcpy_typed(&mut s1[0..3], &mut s2[0..3]);
    slice_memmove_typed(&mut s1[0..3]);
    let _ = cell_free_dual_walk(&mut s1[0..3], ProbeU64 {});
    let mut vv = Vector::<u64>::new();
    vv.push(5);
    vv.push(2);
    as_mut_slice_relink(&mut vv);
    alloc_dealloc_fresh_keeps_slice(&mut s1[0..3], Global {});
    method_turbofish_sort_by_key(&mut vv, |x: &u64| *x);
    return 0;
})",
        0,
    );
}
