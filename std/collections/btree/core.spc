// B-tree node layouts, edge allocation, model types, and core sequence lemmas.
import std::spec::quant as *;
import std::mem::ptr;
import std::mem::volatile as vol;
import std::spec::seq as *;
import std::spec::dict as *;

extern "C" {
    fn memmove(dst: *mut void, src: *const void, n: usize) *mut void;
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
}

pub(module) const B: usize = 8;
pub(module) const CAPACITY: usize = 2 * B - 1;
pub(module) const MIN_LEN: usize = B - 1;

pub(module) const APPEND_INSERT_RATIO: usize = 16;

static_assert(B >= 2, "a B-tree node splits into two nodes of at least one key");

@platform(linux | android | windows)
@always_inline
pub(module) const fn prefetch_node<K, V>(p: *const Leaf<K, V>)
    panics if false
{
    vol::prefetch_read::<Leaf<K, V>>(p, vol::Locality::T1);
    if sizeof(Leaf<K, V>) > 64 {
        vol::prefetch_read::<u8>(unsafe (p as *const u8 + 64), vol::Locality::T1);
    }
}

@platform(macos | ios | wasm)
@always_inline
pub(module) const fn prefetch_node<K, V>(_p: *const Leaf<K, V>)
    panics if false
{}

// B-tree leaf node header and inline sorted key/value arrays (`0..len` initialized).
// Also embedded as the `@ordered` prefix of `Internal` so generic navigation works via `*mut Leaf`.
pub(module) struct Leaf<K, V> {
    pub(module) parent: *mut Leaf<K, V>, // parent `Internal`'s `data` prefix, or null at the root
    pub(module) parent_idx: u16, // edge index of this node in `parent` (`0..=parent.len`)
    pub(module) len: u16, // initialized entry count (`0..=CAPACITY`)
    pub(module) keys: [K; CAPACITY],
    pub(module) vals: [V; CAPACITY],
    pub(module) ghost gi: int, // ghost index of this node in `Model.nodes`
}

// B-tree internal node: a `Leaf` prefix followed by `CAPACITY + 1` tagged child `Edge`s.
// `@ordered` guarantees `data` sits at offset 0 so `*mut Internal` casts cleanly to `*mut Leaf`.
pub(module) struct Internal<K, V, A: Allocator> {
    @ordered
    pub(module) data: Leaf<K, V>,
    pub(module) edges: [Edge<K, V, A>; CAPACITY + 1], // `0..=data.len` active child edges
}

// Tagged owning child pointer: bit 0 is `1` for a `Leaf` allocation and `0` for an `Internal`;
// `bits == 0` represents an empty tree/edge. Aligned pointers keep bit 0 free for the tag.
pub(module) struct Edge<K, V, A: Allocator> {
    pub(module) bits: usize, // `(ptr as usize) | is_leaf_bit`, or `0` for empty
}

pub(module) spec fn edge_ok<K, V, A: Allocator>(bits: usize) bool {
    return bits == 0 || A::owns(
        ptr::from_addr_mut::<Leaf<K, V>>(bits - (bits & 1)),
        node_bytes::<K, V, A>(bits),
        alignof(Internal<K, V, A>),
    );
}

spec fn node_bytes<K, V, A: Allocator>(bits: usize) usize {
    if (bits & 1) == 1 {
        return sizeof(Leaf<K, V>);
    }
    return sizeof(Internal<K, V, A>);
}

@always_inline
const fn node_size<K, V, A: Allocator>(bits: usize) usize
    ensures |r| r == node_bytes::<K, V, A>(bits)
{
    return if (bits & 1) == 1 {
        sizeof(Leaf<K, V>)
    } else {
        sizeof(Internal<K, V, A>)
    };
}

@always_inline
pub(module) const fn edge_node<K, V>(bits: usize) *mut Leaf<K, V>
    ensures |r| r == ptr::from_addr_mut::<Leaf<K, V>>(bits - (bits & 1))
{
    return ptr::from_addr_mut::<Leaf<K, V>>(bits - (bits & 1));
}

pub(module) spec fn node_at<K, V>(bits: usize) *mut Leaf<K, V> {
    return ptr::from_addr_mut::<Leaf<K, V>>(bits - (bits & 1));
}

pub(module) spec fn raw_len<K, V>(n: *mut Leaf<K, V>) u16 {
    return unsafe (*n).len;
}

pub(module) spec fn raw_gi<K, V>(n: *mut Leaf<K, V>) int {
    return unsafe (*n).gi;
}

pub(module) spec fn raw_parent<K, V>(n: *mut Leaf<K, V>) *mut Leaf<K, V> {
    return unsafe (*n).parent;
}

pub(module) spec fn raw_pidx<K, V>(n: *mut Leaf<K, V>) u16 {
    return unsafe (*n).parent_idx;
}

spec fn node_len<K, V>(n: *mut Leaf<K, V>) int {
    let l = raw_len(n) as int;
    return if l > CAPACITY as int {
        CAPACITY as int
    } else {
        l
    };
}

pub(module) spec fn node_keys<K, V>(n: *mut Leaf<K, V>) Seq<K> {
    let ks: []K = unsafe (*n).keys;
    return ks.view().take(node_len(n));
}

pub(module) spec fn node_vals<K, V>(n: *mut Leaf<K, V>) Seq<V> {
    let vs: []V = unsafe (*n).vals;
    return vs.view().take(node_len(n));
}

pub(module) spec fn slot_keys<K, V>(n: *mut Leaf<K, V>) Seq<K> {
    let ks: []K = unsafe (*n).keys;
    return ks.view();
}

pub(module) spec fn slot_vals<K, V>(n: *mut Leaf<K, V>) Seq<V> {
    let vs: []V = unsafe (*n).vals;
    return vs.view();
}

pub(module) spec fn moved<T>(s: Seq<T>, di: int, t: Seq<T>, si: int, n: int) Seq<T>
    requires 0 <= di && 0 <= si && 0 <= n && di + n <= s.len() && si + n <= t.len()
{
    return s.take(di).concat(t.subrange(si, si + n)).concat(s.skip(di + n));
}

spec fn shifted_to<T>(s: Seq<T>, r: Seq<T>, si: int, j: int, n: int, z: T) bool {
    if r.len() != s.len() || si < 0 || j < 0 || j > n || si + n >= s.len() {
        return false;
    }
    return (j == n || r[si + j] == z) && forall t in 0..s.len() { t <= si + j || t > si + n || r[t] == s[t - 1] } && forall t in 0..s.len() {
        si + j <= t && t <= si + n && j < n || r[t] == s[t]
    };
}

lemma shift_step<T>(s: Seq<T>, c: Seq<T>, r: Seq<T>, si: int, j: int, n: int, z: T, i1: int, i2: int, e: T)
    requires 0 <= j && j < n && shifted_to::<T>(s, c, si, j + 1, n, z) && i1 == si + j && i2 == si + j + 1
    requires 0 <= i1 && i1 < c.len() && e == c[i1] && r == c.update(i1, z).update(i2, e)
    ensures shifted_to::<T>(s, r, si, j, n, z)
{
    assert c[si + j] == s[si + j] by {};
}

lemma shifted_none<T>(s: Seq<T>, r: Seq<T>, si: int, z: T)
    requires shifted_to::<T>(s, r, si, 0, 0, z)
    ensures r == s
{}

lemma shifted_all<T>(s: Seq<T>, r: Seq<T>, si: int, n: int, z: T)
    requires 0 < n && shifted_to::<T>(s, r, si, 0, n, z)
    ensures r == moved(s, si + 1, s, si, n).update(si, z)
{}

spec fn copied_to<T>(s: Seq<T>, r: Seq<T>, di: int, t: Seq<T>, si: int, j: int) bool {
    if r.len() != s.len() || di < 0 || si < 0 || j < 0 || di + j > s.len() || si + j > t.len() {
        return false;
    }
    return forall x in 0..s.len() { x < di || x >= di + j || r[x] == t[x - di + si] } && forall x in 0..s.len() {
        di <= x && x < di + j || r[x] == s[x]
    };
}

lemma copy_step<T>(
    s: Seq<T>,
    c: Seq<T>,
    r: Seq<T>,
    di: int,
    t: Seq<T>,
    u: Seq<T>,
    u2: Seq<T>,
    si: int,
    j: int,
    n: int,
    z: T,
    i1: int,
    i2: int,
    e: T,
)
    requires 0 <= j && j < n && di + n <= s.len() && si + n <= t.len() && copied_to::<T>(s, c, di, t, si, j) && i1 == si + j && i2 == di + j
    requires u.len() == t.len() && kept_out::<T>(t, u, si, si + j)
    requires 0 <= i1 && i1 < u.len() && e == u[i1] && u2 == u.update(i1, z) && r == c.update(i2, e)
    ensures copied_to::<T>(s, r, di, t, si, j + 1) && kept_out::<T>(t, u2, si, si + j + 1)
{}

spec fn kept_out<T>(t: Seq<T>, u: Seq<T>, lo: int, hi: int) bool {
    return u.len() == t.len() && forall x in 0..t.len() { lo <= x && x < hi || u[x] == t[x] };
}

lemma kept_take<T>(t: Seq<T>, u: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= t.len() && kept_out::<T>(t, u, lo, hi)
    ensures u.take(lo) == t.take(lo)
{}

lemma moved_from<T>(s: Seq<T>, r: Seq<T>, di: int, t: Seq<T>, si: int, n: int)
    requires 0 <= n && di + n <= s.len() && si + n <= t.len() && copied_to::<T>(s, r, di, t, si, n)
    ensures r == moved(s, di, t, si, n)
{}

lemma upd_twice<T>(s: Seq<T>, i: int, x: T, y: T)
    requires 0 <= i && i < s.len()
    ensures s.update(i, x).update(i, y) == s.update(i, y)
{}

pub(module) lemma moved_none<T>(s: Seq<T>, di: int, si: int)
    requires 0 <= di && di <= s.len() && 0 <= si && si <= s.len()
    ensures moved(s, di, s, si, 0) == s
{}

pub(module) lemma moved_up<K>(s0: Seq<K>, s1: Seq<K>, idx: int, l: int)
    requires 0 <= idx && idx <= l && l < s0.len()
    requires s1 == moved(s0, idx + 1, s0, idx, l - idx)
    ensures forall j in idx + 1..l + 1 { s1[j] == s0[j - 1] }
{}

pub(module) lemma moved_below<K>(s0: Seq<K>, s1: Seq<K>, idx: int, l: int)
    requires 0 <= idx && idx <= l && l < s0.len()
    requires s1 == moved(s0, idx + 1, s0, idx, l - idx)
    ensures s1.len() == s0.len()
    ensures forall j in 0..idx { s1[j] == s0[j] }
{}

pub(module) lemma moved_front<T>(s: Seq<T>, t: Seq<T>, si: int, n: int)
    requires 0 <= si && 0 <= n && n <= s.len() && si + n <= t.len()
    ensures moved(s, 0, t, si, n).take(n) == t.subrange(si, si + n)
{}

lemma moved_at<T>(s: Seq<T>, r: Seq<T>, t: Seq<T>, si: int, n: int)
    requires 0 <= si && 0 <= n && n <= s.len() && si + n <= t.len() && r == moved(s, 0, t, si, n)
    ensures r.len() == s.len()
    ensures forall q in 0..n { r[q] == t[si + q] }
    ensures forall q in 0..s.len() - n { r[n + q] == s[n + q] }
{}

lemma take_skip<T>(t: Seq<T>, lo: int, m: int)
    requires 0 <= lo && lo <= m && m <= t.len()
    ensures t.take(m).skip(lo) == t.subrange(lo, m)
{}

pub(module) lemma insert_empty<K>(s: Seq<K>, k: K)
    requires s.len() == 0
    ensures s.take(0).push(k).concat(s.skip(0)) == Seq::<K>::empty().push(k)
{}

lemma inserted<K>(s0: Seq<K>, s1: Seq<K>, idx: int, l: int, k: K)
    requires 0 <= idx && idx <= l && l < s0.len() && s1.len() == s0.len()
    requires forall j in 0..idx { s1[j] == s0[j] }
    requires forall j in idx + 1..l + 1 { s1[j] == s0[j - 1] }
    ensures s1.update(idx, k).take(l + 1) == s0.take(l).take(idx).push(k).concat(s0.take(l).skip(idx))
{}

spec fn kind_h(internal: bool) int {
    return if internal {
        1
    } else {
        0
    };
}

pub(module) spec fn slot_edges<K, V>(n: *mut Leaf<K, V>) Seq<Edge<K, V, Global>> {
    let es: []Edge<K, V, Global> = unsafe (*(n as *mut Internal<K, V, Global>)).edges;
    return es.view();
}

pub(module) const CLIMB: usize = usize::MAX;

pub(module) spec fn climb_node<K, V>(n: *mut Leaf<K, V>, i: int, f: int) *mut Leaf<K, V>
    decreases f
{
    return if f <= 0 || i < raw_len(n) as int {
        n
    } else {
        climb_node(raw_parent(n), raw_pidx(n) as int, f - 1)
    };
}

pub(module) spec fn climb_idx<K, V>(n: *mut Leaf<K, V>, i: int, f: int) int
    decreases f
{
    return if f <= 0 || i < raw_len(n) as int {
        i
    } else {
        climb_idx(raw_parent(n), raw_pidx(n) as int, f - 1)
    };
}

pub(module) spec fn climb_up<K, V>(n: *mut Leaf<K, V>, i: int, f: int) int
    decreases f
{
    return if f <= 0 || i < raw_len(n) as int {
        0
    } else {
        climb_up(raw_parent(n), raw_pidx(n) as int, f - 1) + 1
    };
}

pub(module) spec fn climb_ends<K, V>(n: *mut Leaf<K, V>, i: int, f: int) bool {
    let c = climb_node::<K, V>(n, i, f);
    return climb_idx::<K, V>(n, i, f) < raw_len(c) as int && raw_len(c) as int <= CAPACITY as int;
}

pub(module) spec fn first_at<K, V>(n: *mut Leaf<K, V>, h: int) *mut Leaf<K, V>
    decreases h
{
    return if h <= 0 {
        n
    } else {
        first_at(node_at::<K, V>(slot_edges::<K, V>(n)[0].bits), h - 1)
    };
}

pub(module) spec fn last_at<K, V>(n: *mut Leaf<K, V>, h: int) *mut Leaf<K, V>
    decreases h
{
    return if h <= 0 {
        n
    } else {
        last_at(node_at::<K, V>(slot_edges::<K, V>(n)[node_len::<K, V>(n)].bits), h - 1)
    };
}

pub(module) spec fn last_path<K, V>(n: *mut Leaf<K, V>, h: int) bool
    decreases h
{
    return h <= 0 || raw_len(n) as int <= CAPACITY as int && last_path(
        node_at::<K, V>(slot_edges::<K, V>(n)[raw_len(n) as int].bits),
        h - 1,
    );
}

pub(module) spec fn next_front<K, V>(n: *mut Leaf<K, V>, j: int) *mut Leaf<K, V> {
    let cn = climb_node::<K, V>(n, j, CLIMB as int);
    let up = climb_up::<K, V>(n, j, CLIMB as int);
    let ci = climb_idx::<K, V>(n, j, CLIMB as int);
    if up == 0 || ci < 0 || ci >= CAPACITY as int {
        return cn;
    }
    return first_at::<K, V>(node_at::<K, V>(slot_edges::<K, V>(cn)[ci + 1].bits), up - 1);
}

pub(module) spec fn next_idx<K, V>(n: *mut Leaf<K, V>, j: int) int {
    return if climb_up::<K, V>(n, j, CLIMB as int) == 0 {
        climb_idx::<K, V>(n, j, CLIMB as int) + 1
    } else {
        0
    };
}

spec fn node_edge<K, V, A: Allocator>(n: *mut Leaf<K, V>, i: int) usize
    requires 0 <= i && i <= CAPACITY as int
{
    let es: []Edge<K, V, A> = unsafe (*(n as *mut Internal<K, V, A>)).edges;
    return es.view()[i].bits;
}

pub(module) spec fn nheld<K, V, A: Allocator>(n: *mut Leaf<K, V>, h: int) bool {
    return A::owns(n, height_bytes::<K, V, A>(h), alignof(Internal<K, V, A>));
}

pub(module) spec fn height_bytes<K, V, A: Allocator>(h: int) usize {
    return if h == 0 {
        sizeof(Leaf<K, V>)
    } else {
        sizeof(Internal<K, V, A>)
    };
}

pub(module) spec fn bits_of<K, V>(s: Seq<Edge<K, V, Global>>, n: int) Seq<usize>
    requires 0 <= n && n <= s.len()
    decreases n
{
    return if n == 0 {
        Seq::<usize>::empty()
    } else {
        bits_of::<K, V>(s, n - 1).push(s[n - 1].bits)
    };
}

pub(module) lemma bits_at<K, V>(s: Seq<Edge<K, V, Global>>, n: int)
    requires 0 <= n && n <= s.len()
    ensures bits_of::<K, V>(s, n).len() == n && forall j in 0..n { bits_of::<K, V>(s, n)[j] == s[j].bits }
{
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && bits_of::<K, V>(s, i).len() == i && forall j in 0..i {
            bits_of::<K, V>(s, i)[j] == s[j].bits
        }
        decreases n - i
    {
        assert bits_of::<K, V>(s, i + 1) == bits_of::<K, V>(s, i).push(s[i].bits) by {};
        i = i + 1;
    }
}

pub(module) lemma bits_eq_at<K, V>(s: Seq<Edge<K, V, Global>>, n: int, es: Seq<usize>)
    requires 0 <= n && n <= s.len() && bits_of::<K, V>(s, n) == es
    ensures es.len() == n && forall q in 0..n { s[q].bits == es[q] }
{
    bits_at::<K, V>(s, n);
}

pub(module) lemma bits_ext<K, V>(s: Seq<Edge<K, V, Global>>, n: int, es: Seq<usize>)
    requires 0 <= n && n <= s.len() && es.len() == n && forall j in 0..n { s[j].bits == es[j] }
    ensures bits_of::<K, V>(s, n) == es
{
    bits_at::<K, V>(s, n);
}

pub(module) spec fn edges_match<K, V, A: Allocator>(n: *mut Leaf<K, V>, h: int, es: Seq<usize>) bool
    requires h > 0 && nheld::<K, V, A>(n, h)
{
    let ev: []Edge<K, V, Global> = unsafe (*(n as *mut Internal<K, V, Global>)).edges;
    return es.len() <= CAPACITY as int + 1 && bits_of::<K, V>(ev.view(), es.len()) == es;
}

@opaque
pub(module) spec fn pairs<K, V>(a: Seq<K>, b: Seq<V>) Seq<(K, V)>
    decreases a.len()
{
    if a.len() == 0 || b.len() < a.len() {
        return Seq::<(K, V)>::empty();
    }
    let n = a.len() - 1;
    return pairs::<K, V>(a.take(n), b.take(n)).push((a[n], b[n]));
}

pub(module) lemma pairs_nil<K, V>(a: Seq<K>, b: Seq<V>)
    requires a.len() == 0 && b.len() == 0
    ensures pairs::<K, V>(a, b) == Seq::<(K, V)>::empty()
{
    pairs_at::<K, V>(a, b);
    assert pairs::<K, V>(a, b) == Seq::<(K, V)>::empty() by {};
}

pub(module) lemma pairs_at<K, V>(a: Seq<K>, b: Seq<V>)
    requires a.len() == b.len()
    ensures pairs::<K, V>(a, b).len() == a.len()
    ensures forall j in 0..a.len() { pairs::<K, V>(a, b)[j] == (a[j], b[j]) }
    decreases a.len()
{
    if a.len() != 0 {
        let n = a.len() - 1;
        pairs_at::<K, V>(a.take(n), b.take(n));
        assert forall j in 0..n { a.take(n)[j] == a[j] && b.take(n)[j] == b[j] } by {};
    }
}

pub(module) lemma pairs_take<K, V>(a: Seq<K>, b: Seq<V>, n: int)
    requires a.len() == b.len() && 0 <= n && n <= a.len()
    ensures pairs::<K, V>(a.take(n), b.take(n)) == pairs::<K, V>(a, b).take(n)
{
    pairs_at::<K, V>(a, b);
    pairs_at::<K, V>(a.take(n), b.take(n));

    assert forall j in 0..n {
        a.take(n)[j] == a[j] && b.take(n)[j] == b[j] && pairs::<K, V>(a, b).take(n)[j] == pairs::<K, V>(a, b)[j]
    } by {};
    assert forall j in 0..n { pairs::<K, V>(a.take(n), b.take(n))[j] == pairs::<K, V>(a, b).take(n)[j] } by {};
    assert pairs::<K, V>(a.take(n), b.take(n)) == pairs::<K, V>(a, b).take(n) by {};
}

pub(module) lemma pairs_skip<K, V>(a: Seq<K>, b: Seq<V>, n: int)
    requires a.len() == b.len() && 0 <= n && n <= a.len()
    ensures pairs::<K, V>(a.skip(n), b.skip(n)) == pairs::<K, V>(a, b).skip(n)
{
    pairs_at::<K, V>(a, b);
    pairs_at::<K, V>(a.skip(n), b.skip(n));

    assert forall j in 0..a.len() - n {
        a.skip(n)[j] == a[j + n] && b.skip(n)[j] == b[j + n] && pairs::<K, V>(a, b).skip(n)[j] == pairs::<K, V>(a, b)[j + n]
    } by {};
    assert forall j in 0..a.len() - n { pairs::<K, V>(a.skip(n), b.skip(n))[j] == pairs::<K, V>(a, b).skip(n)[j] } by {};
    assert pairs::<K, V>(a.skip(n), b.skip(n)) == pairs::<K, V>(a, b).skip(n) by {};
}

lemma pairs_push<K, V>(a: Seq<K>, b: Seq<V>, k: K, v: V)
    requires a.len() == b.len()
    ensures pairs::<K, V>(a.push(k), b.push(v)) == pairs::<K, V>(a, b).push((k, v))
{
    pairs_at::<K, V>(a, b);
    pairs_at::<K, V>(a.push(k), b.push(v));
    assert forall j in 0..a.len() + 1 { pairs::<K, V>(a.push(k), b.push(v))[j] == pairs::<K, V>(a, b).push((k, v))[j] } by {};
    assert pairs::<K, V>(a.push(k), b.push(v)) == pairs::<K, V>(a, b).push((k, v)) by {};
}

lemma pairs_concat<K, V>(a: Seq<K>, b: Seq<V>, c: Seq<K>, d: Seq<V>)
    requires a.len() == b.len() && c.len() == d.len()
    ensures pairs::<K, V>(a.concat(c), b.concat(d)) == pairs::<K, V>(a, b).concat(pairs::<K, V>(c, d))
{
    pairs_at::<K, V>(a, b);
    pairs_at::<K, V>(c, d);
    pairs_at::<K, V>(a.concat(c), b.concat(d));

    assert forall j in 0..a.len() + c.len() {
        pairs::<K, V>(a.concat(c), b.concat(d))[j] == pairs::<K, V>(a, b).concat(pairs::<K, V>(c, d))[j]
    } by {};
    assert pairs::<K, V>(a.concat(c), b.concat(d)) == pairs::<K, V>(a, b).concat(pairs::<K, V>(c, d)) by {};
}

pub(module) lemma pairs_parts<K, V>(a: Seq<K>, b: Seq<V>, j: int)
    requires a.len() == b.len() && 0 <= j && j < a.len()
    ensures pairs::<K, V>(a, b)[j].0 == a[j] && pairs::<K, V>(a, b)[j].1 == b[j]
{
    pairs_at::<K, V>(a, b);
}

pub(module) lemma pairs_set<K, V>(a: Seq<K>, b: Seq<V>, i: int, v: V)
    requires a.len() == b.len() && 0 <= i && i < a.len()
    ensures pairs::<K, V>(a, b.update(i, v)) == pairs::<K, V>(a, b).update(i, (a[i], v))
{
    pairs_at::<K, V>(a, b);
    pairs_at::<K, V>(a, b.update(i, v));
    let p = pairs::<K, V>(a, b).update(i, (a[i], v));
    assert p.len() == a.len() && forall q in 0..a.len() { pairs::<K, V>(a, b.update(i, v))[q] == p[q] } by {};
}

pub(module) lemma pairs_put<K, V>(a: Seq<K>, b: Seq<V>, i: int, x: (K, V))
    requires a.len() == b.len() && 0 <= i && i < a.len()
    ensures pairs::<K, V>(a.update(i, x.0), b.update(i, x.1)) == pairs::<K, V>(a, b).update(i, x)
{
    pairs_at::<K, V>(a, b);
    pairs_at::<K, V>(a.update(i, x.0), b.update(i, x.1));
    let p = pairs::<K, V>(a, b).update(i, x);
    assert p.len() == a.len() && forall q in 0..a.len() { pairs::<K, V>(a.update(i, x.0), b.update(i, x.1))[q] == p[q] } by {};
}

lemma pairs_ins<K, V>(a: Seq<K>, b: Seq<V>, i: int, k: K, v: V)
    requires a.len() == b.len() && 0 <= i && i <= a.len()
    ensures pairs::<K, V>(a.take(i).push(k).concat(a.skip(i)), b.take(i).push(v).concat(b.skip(i))) == pairs::<K, V>(
        a,
        b,
    ).take(i).push((k, v)).concat(pairs::<K, V>(a, b).skip(i))
{
    pairs_take::<K, V>(a, b, i);
    pairs_skip::<K, V>(a, b, i);
    pairs_push::<K, V>(a.take(i), b.take(i), k, v);
    pairs_concat::<K, V>(a.take(i).push(k), b.take(i).push(v), a.skip(i), b.skip(i));
}

lemma pairs_del<K, V>(a: Seq<K>, b: Seq<V>, i: int)
    requires a.len() == b.len() && 0 <= i && i < a.len()
    ensures pairs::<K, V>(del::<K>(a, i), del::<V>(b, i)) == del::<(K, V)>(pairs::<K, V>(a, b), i)
{
    pairs_at::<K, V>(a, b);
    pairs_take::<K, V>(a, b, i);
    pairs_skip::<K, V>(a, b, i + 1);
    pairs_concat::<K, V>(a.take(i), b.take(i), a.skip(i + 1), b.skip(i + 1));
}

lemma removed<T>(s0: Seq<T>, s1: Seq<T>, idx: int, l: int)
    requires 0 <= idx && idx < l && l <= s0.len() && s1 == moved(s0, idx, s0, idx + 1, l - idx - 1)
    ensures s1.take(l - 1) == del::<T>(s0.take(l), idx)
{
    let n = l - idx - 1;
    del_at::<T>(s0.take(l), idx);
    let a = s0.take(idx);
    let b = s0.subrange(idx + 1, idx + 1 + n);
    let c = s0.skip(idx + n);
    let ab = a.concat(b);
    assert s1 == ab.concat(c) && a.len() == idx && b.len() == n && ab.len() == l - 1 by {};
    assert forall j in 0..l - 1 { s1[j] == ab[j] } by {};
    assert forall j in 0..idx { ab[j] == s0[j] } by {};
    assert forall j in idx..l - 1 { ab[j] == b[j - idx] } by {};
    assert forall q in 0..n { b[q] == s0[idx + 1 + q] } by {};
    assert s1.take(l - 1).len() == l - 1 by {};
    assert forall j in 0..l - 1 { s1.take(l - 1)[j] == del::<T>(s0.take(l), idx)[j] } by {};
}

pub(module) spec fn kvs_take<K, V>(n: *mut Leaf<K, V>, l: int) Seq<(K, V)>
    requires 0 <= l && l <= CAPACITY as int
{
    return pairs::<K, V>(slot_keys::<K, V>(n).take(l), slot_vals::<K, V>(n).take(l));
}

pub(module) spec fn node_kvs<K, V>(n: *mut Leaf<K, V>) Seq<(K, V)> {
    return kvs_take::<K, V>(n, node_len::<K, V>(n));
}

pub(module) lemma kvs_def<K, V>(n: *mut Leaf<K, V>)
    ensures node_kvs::<K, V>(n) == pairs::<K, V>(node_keys::<K, V>(n), node_vals::<K, V>(n))
    ensures node_keys::<K, V>(n).len() == node_len::<K, V>(n) && node_vals::<K, V>(n).len() == node_len::<K, V>(n)
{}

pub(module) spec fn node_matches<K, V, A: Allocator>(
    n: *mut Leaf<K, V>,
    h: int,
    len: int,
    keys: Seq<(K, V)>,
    par: *mut Leaf<K, V>,
    pidx: int,
    es: Seq<usize>,
) bool {
    if h < 0 || !nheld::<K, V, A>(n, h) {
        return false;
    }
    let l = (unsafe (*n).len) as int;
    let ks: []K = unsafe (*n).keys;
    let vs: []V = unsafe (*n).vals;
    return l == len && l <= CAPACITY as int && pairs::<K, V>(ks.view().take(l), vs.view().take(l)) == keys && unsafe (*n).parent == par && (unsafe (*n).parent_idx) as int == pidx && (h == 0 || edges_match::<
        K,
        V,
        A
    >(n, h, es));
}

pub(module) lemma ins_before<T>(s: Seq<T>, p: int, x: T, k: int)
    requires 0 <= k && k < p && p <= s.len()
    ensures s.take(p).push(x).concat(s.skip(p))[k] == s[k]
{
    ins_seq::<T>(s, p, x);
}

pub(module) lemma ins_after<T>(s: Seq<T>, p: int, x: T, k: int)
    requires 0 <= p && p < k && k <= s.len()
    ensures s.take(p).push(x).concat(s.skip(p))[k] == s[k - 1]
{
    ins_seq::<T>(s, p, x);
}

pub(module) lemma ins_shifted<T>(s: Seq<T>, t: Seq<T>, p: int, x: T, o: int, o2: int, n: int, ks: Seq<T>, ks2: Seq<T>)
    requires 0 <= p && p < o && o2 == o + 1 && 0 <= n && o + n <= s.len() && ks.len() >= n && ks2 == ks
    requires t == s.take(p).push(x).concat(s.skip(p)) && forall j in 0..n { s[o + j] == ks[j] }
    ensures forall j in 0..n { t[o2 + j] == ks2[j] }
{
    ins_seq::<T>(s, p, x);
}

pub(module) lemma ins_kept<T>(s: Seq<T>, t: Seq<T>, p: int, x: T, o: int, o2: int, n: int, ks: Seq<T>, ks2: Seq<T>)
    requires 0 <= o && o2 == o && 0 <= n && o + n <= p && p <= s.len() && ks.len() >= n && ks2 == ks
    requires t == s.take(p).push(x).concat(s.skip(p)) && forall j in 0..n { s[o + j] == ks[j] }
    ensures forall j in 0..n { t[o2 + j] == ks2[j] }
{
    ins_seq::<T>(s, p, x);
}

pub(module) lemma ins_leaf_keys<T>(
    s: Seq<T>,
    t: Seq<T>,
    p: int,
    x: T,
    o: int,
    o2: int,
    idx: int,
    n: int,
    k0: Seq<T>,
    k1: Seq<T>,
)
    requires 0 <= o && o2 == o && 0 <= idx && idx <= n && p == o + idx && o + n <= s.len() && k0.len() == n
    requires t == s.take(p).push(x).concat(s.skip(p)) && k1 == k0.take(idx).push(x).concat(k0.skip(idx))
    requires forall j in 0..n { s[o + j] == k0[j] }
    ensures forall j in 0..n + 1 { t[o2 + j] == k1[j] }
{
    ins_seq::<T>(s, p, x);
    ins_seq::<T>(k0, idx, x);
    assert forall j in 0..idx { t[o2 + j] == k1[j] } by {};
    assert t[o2 + idx] == k1[idx] by {};
    assert forall j in idx + 1..n + 1 { t[o2 + j] == s[o2 + j - 1] } by {};
    assert forall j in idx + 1..n + 1 { k1[j] == k0[j - 1] } by {};
    assert forall j in idx + 1..n + 1 { s[o2 + j - 1] == k0[j - 1] } by {};
    assert forall j in idx + 1..n + 1 { t[o2 + j] == k1[j] } by {};
}

pub(module) lemma upd_keep<T>(s: Seq<T>, t: Seq<T>, g: int, x: T)
    requires 0 <= g && g < s.len() && t == s.update(g, x)
    ensures t.len() == s.len() && forall i in 0..s.len() { i == g || t[i] == s[i] }
{}

pub(module) lemma upd_same<T>(s: Seq<T>, t: Seq<T>, g: int, x: T)
    requires 0 <= g && g < s.len() && t == s.update(g, x)
    ensures t[g] == x && t.len() == s.len()
{}

pub(module) lemma push_at<T>(s: Seq<T>, x: T, i: int)
    requires 0 <= i && i < s.len()
    ensures s.push(x)[i] == s[i] && s.push(x).len() == s.len() + 1
{}

pub(module) lemma push_last<T>(s: Seq<T>, x: T)
    ensures s.push(x)[s.len()] == x && s.push(x).len() == s.len() + 1
{}

pub(module) lemma take_keys<T>(g: Seq<T>, g2: Seq<T>, o: int, n: int, ks: Seq<T>, t: int, ks2: Seq<T>)
    requires 0 <= t && t <= n && ks.len() == n && ks2 == ks.take(t) && g2 == g
    requires forall j in 0..n { g[o + j] == ks[j] }
    ensures forall j in 0..t { g2[o + j] == ks2[j] }
{
    assert forall j in 0..t { ks2[j] == ks[j] } by {};
}

pub(module) lemma skip_keys<T>(g: Seq<T>, g2: Seq<T>, o: int, o2: int, n: int, ks: Seq<T>, t: int, ks2: Seq<T>)
    requires 0 <= t && t <= n && ks.len() == n && ks2 == ks.skip(t) && g2 == g && o2 == o + t
    requires forall j in 0..n { g[o + j] == ks[j] }
    ensures forall j in 0..n - t { g2[o2 + j] == ks2[j] }
{
    assert forall j in 0..n - t { ks2[j] == ks[t + j] } by {};
    assert forall j in 0..n - t { g[o + (t + j)] == ks[t + j] } by {};
}

pub(module) lemma one_seq<T>(x: T)
    ensures Seq::<T>::empty().push(x).len() == 1 && Seq::<T>::empty().push(x)[0] == x
{}

pub(module) lemma keys_same<T>(g: Seq<T>, g2: Seq<T>, o: int, o2: int, n: int, ks: Seq<T>, ks2: Seq<T>)
    requires g2 == g && o2 == o && ks2 == ks && forall j in 0..n { g[o + j] == ks[j] }
    ensures forall j in 0..n { g2[o2 + j] == ks2[j] }
{}

pub(module) lemma key_at<T>(g: Seq<T>, o: int, n: int, ks: Seq<T>, j: int)
    requires 0 <= j && j < n && forall x in 0..n { g[o + x] == ks[x] }
    ensures g[o + j] == ks[j]
{}

pub(module) lemma upd_other<T>(s: Seq<T>, t: Seq<T>, g: int, x: T, i: int)
    requires 0 <= g && g < s.len() && 0 <= i && i < s.len() && i != g && t == s.update(g, x)
    ensures t[i] == s[i] && t.len() == s.len()
{}

pub(module) lemma ins_seq<T>(s: Seq<T>, p: int, x: T)
    requires 0 <= p && p <= s.len()
    ensures s.take(p).push(x).concat(s.skip(p)).len() == s.len() + 1
    ensures forall k in 0..p { s.take(p).push(x).concat(s.skip(p))[k] == s[k] }
    ensures s.take(p).push(x).concat(s.skip(p))[p] == x
    ensures forall k in p + 1..s.len() as int + 1 { s.take(p).push(x).concat(s.skip(p))[k] == s[k - 1] }
{}

pub(module) lemma del_kept<T>(s: Seq<T>, p: int, o: int, l: int, ks: Seq<T>)
    requires 0 <= p && p < s.len() && 0 <= o && 0 <= l && o + l <= p && ks.len() >= l
    requires forall j in 0..l { s[o + j] == ks[j] }
    ensures forall j in 0..l { del::<T>(s, p)[o + j] == ks[j] }
{
    del_at::<T>(s, p);
}

pub(module) lemma del_shifted<T>(s: Seq<T>, p: int, o: int, l: int, ks: Seq<T>)
    requires 0 <= p && p < o && o + l <= s.len() && 0 <= l && ks.len() >= l
    requires forall j in 0..l { s[o + j] == ks[j] }
    ensures forall j in 0..l { del::<T>(s, p)[o - 1 + j] == ks[j] }
{
    del_at::<T>(s, p);
}

pub(module) lemma run_at<T>(gk1: Seq<T>, o1: int, ks1: Seq<T>, l1: int, gk: Seq<T>, o: int, ks: Seq<T>, l: int)
    requires gk1 == gk && o1 == o && ks1 == ks && l1 == l && forall q in 0..l { gk[o + q] == ks[q] }
    ensures forall q in 0..l1 { gk1[o1 + q] == ks1[q] }
{}

pub(module) lemma del_leaf_keys<T>(s: Seq<T>, o: int, j: int, l: int, ks: Seq<T>)
    requires 0 <= o && 0 <= j && j < l && o + l <= s.len() && ks.len() == l
    requires forall q in 0..l { s[o + q] == ks[q] }
    ensures del::<T>(ks, j).len() == l - 1
    ensures forall q in 0..l - 1 { del::<T>(s, o + j)[o + q] == del::<T>(ks, j)[q] }
{
    del_at::<T>(s, o + j);
    del_at::<T>(ks, j);
}

pub(module) lemma run_cat<T>(
    g: Seq<T>,
    o: int,
    a: Seq<T>,
    x: T,
    b: Seq<T>,
    ox: int,
    ob: int,
    na: int,
    nb: int,
    s: Seq<T>,
)
    requires a.len() == na && b.len() == nb && 0 <= o && ox == o + na && ob == ox + 1 && ob + nb <= g.len()
    requires forall j in 0..na { g[o + j] == a[j] } && g[ox] == x
    requires forall j in 0..nb { g[ob + j] == b[j] } && s == a.push(x).concat(b)
    ensures s.len() == na + 1 + nb
    ensures forall j in 0..s.len() { g[o + j] == s[j] }
{
    let n = a.len();
    assert s.len() == n + 1 + b.len() by {};
    assert forall j in 0..n { s[j] == a[j] } by {};
    assert s[n] == x by {};
    assert forall j in 0..b.len() { s[n + 1 + j] == b[j] } by {};
    assert forall j in n + 1..s.len() { g[o + j] == s[j] } by {
        assert forall q in 0..b.len() { g[o + n + 1 + q] == s[n + 1 + q] } by {};
    };
}

pub(module) lemma run_take<T>(g: Seq<T>, o: int, s: Seq<T>, a: int)
    requires 0 <= a && a < s.len() && forall j in 0..s.len() { g[o + j] == s[j] }
    ensures s.take(a).len() == a && forall j in 0..a { g[o + j] == s.take(a)[j] } && g[o + a] == s[a]
{}

pub(module) lemma run_skip<T>(g: Seq<T>, o: int, s: Seq<T>, a: int)
    requires 0 <= a && a < s.len() && forall j in 0..s.len() { g[o + j] == s[j] }
    ensures s.skip(a + 1).len() == s.len() - a - 1 && forall j in 0..s.len() - a - 1 {
        g[o + a + 1 + j] == s.skip(a + 1)[j]
    }
{
    assert forall j in 0..s.len() - a - 1 { s.skip(a + 1)[j] == s[a + 1 + j] } by {};
}

pub(module) spec fn ren(i: int, x: int, n: int) int {
    return if i == n - 1 {
        x
    } else {
        i
    };
}

pub(module) spec fn src(i: int, x: int, n: int) int {
    return if i == x {
        n - 1
    } else {
        i
    };
}

pub(module) spec fn ren_seq(b: Seq<int>, x: int, n: int, k: int) Seq<int>
    requires 0 <= k && k <= b.len()
    decreases k
{
    return if k == 0 {
        Seq::<int>::empty()
    } else {
        ren_seq(b, x, n, k - 1).push(ren(b[k - 1], x, n))
    };
}

lemma ren_seq_at(b: Seq<int>, x: int, n: int, k: int)
    requires 0 <= k && k <= b.len()
    ensures ren_seq(b, x, n, k).len() == k && forall e in 0..k { ren_seq(b, x, n, k)[e] == ren(b[e], x, n) }
    decreases k
{
    if k > 0 {
        ren_seq_at(b, x, n, k - 1);
    }
}

@opaque
pub(module) spec fn ren_all(a: Seq<int>, b: Seq<int>, x: int, n: int) bool {
    return a.len() == b.len() && forall e in 0..b.len() { a[e] == ren(b[e], x, n) };
}

pub(module) lemma ren_get(a: Seq<int>, b: Seq<int>, x: int, n: int, e: int)
    requires ren_all(a, b, x, n) && 0 <= e && e < b.len()
    ensures a.len() == b.len() && a[e] == ren(b[e], x, n)
{}

pub(module) lemma ren_len(a: Seq<int>, b: Seq<int>, x: int, n: int)
    requires ren_all(a, b, x, n)
    ensures a.len() == b.len()
{}

pub(module) lemma ren_mk(b: Seq<int>, x: int, n: int)
    ensures ren_all(ren_seq(b, x, n, b.len()), b, x, n)
{
    ren_seq_at(b, x, n, b.len());
}

pub(module) spec fn mg_par(q: int, i: int, r: int, l: int) int {
    return if i == r {
        -1
    } else if q == r {
        l
    } else {
        q
    };
}

pub(module) spec fn mg_pidx(q: int, x: int, i: int, p: int, k: int, r: int, ln: int) int {
    return if i == r {
        x
    } else if q == r {
        x + ln + 1
    } else if q == p && x > k + 1 {
        x - 1
    } else {
        x
    };
}

pub(module) lemma mgp_case(
    q: int,
    x: int,
    i: int,
    p: int,
    k: int,
    r: int,
    l: int,
    ln: int,
    rn: int,
    pn: int,
    q1: int,
    x1: int,
    hr: int,
)
    requires q1 == mg_par(q, i, r, l) && x1 == mg_pidx(q, x, i, p, k, r, ln) && i != r && r != p
    requires q == r ==> 0 <= x && x <= rn && hr > 0
    requires q == p ==> x <= pn
    ensures q1 == q && x1 == x && q != r || q == r && hr > 0 && q1 == l && ln + 1 <= x1 && x1 < ln + rn + 2 || q == p && q1 == p && k + 1 <= x1 && x1 < pn
{}

pub(module) lemma mgp_p(q: int, x: int, i: int, p: int, k: int, r: int, l: int, ln: int)
    requires i != r && q == p && p != r && x > k + 1
    ensures mg_par(q, i, r, l) == p && mg_pidx(q, x, i, p, k, r, ln) == x - 1
{}

pub(module) lemma mgp_r(q: int, x: int, i: int, p: int, k: int, r: int, l: int, ln: int)
    requires i != r && q == r
    ensures mg_par(q, i, r, l) == l && mg_pidx(q, x, i, p, k, r, ln) == x + ln + 1
{}

pub(module) lemma mgp_o(q: int, x: int, i: int, p: int, k: int, r: int, l: int, ln: int)
    requires i != r && q != r && (q != p || x <= k + 1)
    ensures mg_par(q, i, r, l) == q && mg_pidx(q, x, i, p, k, r, ln) == x
{}

pub(module) spec fn sh_par(q: int, i: int, c: int) int {
    return if i == c {
        -1
    } else if q == c {
        0
    } else {
        q
    };
}

pub(module) spec fn ird_par(q: int, x: int, l: int, r: int, ln: int, a: int) int {
    if q != l && q != r {
        return q;
    }
    let pos = if q == l {
        x
    } else {
        ln + 1 + x
    };
    return if pos <= a {
        l
    } else {
        r
    };
}

pub(module) spec fn ird_pidx(q: int, x: int, l: int, r: int, ln: int, a: int) int {
    if q != l && q != r {
        return x;
    }
    let pos = if q == l {
        x
    } else {
        ln + 1 + x
    };
    return if pos <= a {
        pos
    } else {
        pos - a - 1
    };
}

pub(module) lemma irdp_lo(q: int, x: int, l: int, r: int, ln: int, a: int, j: int)
    requires l != r && j <= a && (q == l && x == j && j <= ln || q == r && x == j - ln - 1 && j > ln)
    ensures ird_par(q, x, l, r, ln, a) == l && ird_pidx(q, x, l, r, ln, a) == j
{}

pub(module) lemma irdp_hi(q: int, x: int, l: int, r: int, ln: int, a: int, j: int)
    requires l != r && j > a && (q == l && x == j && j <= ln || q == r && x == j - ln - 1 && j > ln)
    ensures ird_par(q, x, l, r, ln, a) == r && ird_pidx(q, x, l, r, ln, a) == j - a - 1
{}

pub(module) lemma irdp_o(q: int, x: int, l: int, r: int, ln: int, a: int)
    requires q != l && q != r
    ensures ird_par(q, x, l, r, ln, a) == q && ird_pidx(q, x, l, r, ln, a) == x
{}

pub(module) lemma ird_case(q: int, x: int, l: int, r: int, ln: int, rn: int, a: int, right: bool, p1: int, x1: int)
    requires l != r && 0 <= ln && 0 <= rn && (q == l ==> 0 <= x && x <= ln) && (q == r ==> 0 <= x && x <= rn)
    requires right ==> a == ln + 1 && rn >= 1
    requires !right ==> 0 <= a && a < ln
    requires p1 == ird_par(q, x, l, r, ln, a) && x1 == ird_pidx(q, x, l, r, ln, a)
    ensures p1 == q && x1 == x || p1 == r && 0 <= x1 && (right && x1 < rn || !right && x1 < rn + ln - a + 1) || right && p1 == l && x1 == a
{
    if q != l && q != r {
        irdp_o(q, x, l, r, ln, a);
    } else if q == l {
        if x <= a {
            irdp_lo(q, x, l, r, ln, a, x);
        } else {
            irdp_hi(q, x, l, r, ln, a, x);
        }
    } else {
        if ln + 1 + x <= a {
            irdp_lo(q, x, l, r, ln, a, ln + 1 + x);
        } else {
            irdp_hi(q, x, l, r, ln, a, ln + 1 + x);
        }
    }
}

pub(module) lemma take_at<T>(b: Seq<T>, n: int, j: int)
    requires 0 <= j && j < n && n <= b.len()
    ensures b.take(n).len() == n && b.take(n)[j] == b[j]
{}

pub(module) lemma skip_to<T>(b: Seq<T>, n: int, j: int, t: int)
    requires 0 <= n && n <= b.len() && 0 <= j && j < b.len() - n && t == n + j
    ensures b.skip(n).len() == b.len() - n && b.skip(n)[j] == b[t]
{}

pub(module) lemma del_lo<T>(s: Seq<T>, i: int, q: int)
    requires 0 <= q && q < i && i < s.len()
    ensures del::<T>(s, i).len() == s.len() - 1 && del::<T>(s, i)[q] == s[q]
{
    del_at::<T>(s, i);
}

pub(module) lemma del_hi<T>(s: Seq<T>, i: int, q: int)
    requires 0 <= i && i <= q && q + 1 < s.len()
    ensures del::<T>(s, i).len() == s.len() - 1 && del::<T>(s, i)[q] == s[q + 1]
{
    del_at::<T>(s, i);
}

pub(module) lemma del_len<T>(s: Seq<T>, i: int)
    requires 0 <= i && i < s.len()
    ensures del::<T>(s, i).len() == s.len() - 1
{
    del_at::<T>(s, i);
}

pub(module) lemma run_eq<T>(g: Seq<T>, g1: Seq<T>, o: int, s: Seq<T>)
    requires g1 == g && forall j in 0..s.len() { g[o + j] == s[j] }
    ensures forall j in 0..s.len() { g1[o + j] == s[j] }
{}

pub(module) lemma cat_lo<T>(a: Seq<T>, b: Seq<T>, q: int)
    requires 0 <= q && q < a.len()
    ensures a.concat(b).len() == a.len() + b.len() && a.concat(b)[q] == a[q]
{}

pub(module) lemma cat_hi<T>(a: Seq<T>, b: Seq<T>, q: int, t: int)
    requires 0 <= q && q < b.len() && t == a.len() + q
    ensures a.concat(b).len() == a.len() + b.len() && a.concat(b)[t] == b[q]
{}

lemma cat_all<T>(a: Seq<T>, b: Seq<T>, s: Seq<T>)
    requires s == a.concat(b)
    ensures s.len() == a.len() + b.len()
    ensures forall q in 0..a.len() { s[q] == a[q] }
    ensures forall q in 0..b.len() { s[a.len() + q] == b[q] }
{
    let m = a.len();
    let n = b.len();
    let mut q: int = 0;
    while q < n
        invariant 0 <= q && q <= n && s.len() == m + n
        invariant forall i in 0..q { s[m + i] == b[i] }
        decreases n - q
    {
        cat_hi::<T>(a, b, q, m + q);
        q += 1;
    }
}

pub(module) lemma run3_at<T>(a: Seq<T>, x: T, b: Seq<T>, s: Seq<T>)
    requires s == a.push(x).concat(b)
    ensures s.len() == a.len() + 1 + b.len() && s[a.len()] == x
    ensures forall q in 0..a.len() { s[q] == a[q] }
    ensures forall q in 0..b.len() { s[a.len() + 1 + q] == b[q] }
{
    assert forall q in 0..b.len() { s[a.len() + 1 + q] == b[q] } by {};
}

lemma mv_out<T>(s: Seq<T>, di: int, t: Seq<T>, si: int, n: int, q: int)
    requires 0 <= di && 0 <= si && 0 <= n && di + n <= s.len() && si + n <= t.len() && 0 <= q && q < s.len()
    requires q < di || q >= di + n
    ensures moved(s, di, t, si, n).len() == s.len() && moved(s, di, t, si, n)[q] == s[q]
{}

lemma mv_all<T>(s: Seq<T>, di: int, t: Seq<T>, si: int, n: int)
    requires 0 <= di && 0 <= si && 0 <= n && di + n <= s.len() && si + n <= t.len()
    ensures moved(s, di, t, si, n).len() == s.len()
    ensures forall q in 0..n { moved(s, di, t, si, n)[di + q] == t[si + q] }
    ensures forall q in 0..di { moved(s, di, t, si, n)[q] == s[q] }
    ensures forall q in di + n..s.len() as int { moved(s, di, t, si, n)[q] == s[q] }
{}

lemma sl_slots<T>(s0: Seq<T>, l0: Seq<T>, s1: Seq<T>, s2: Seq<T>, s3: Seq<T>, x: T, ln: int, rn: int, c: int)
    requires s0.len() == CAPACITY as int && l0.len() == CAPACITY as int && 0 <= rn && rn + c <= CAPACITY as int && 0 < c && c <= ln && ln <= CAPACITY as int
    requires s1 == moved(s0, c, s0, 0, rn) && s2 == s1.update(c - 1, x) && s3 == moved(s2, 0, l0, ln - c + 1, c - 1)
    ensures s3.len() == CAPACITY as int && s3[c - 1] == x
    ensures forall q in 0..c - 1 { s3[q] == l0[ln - c + 1 + q] }
    ensures forall q in 0..rn { s3[c + q] == s0[q] }
{
    mv_all::<T>(s0, c, s0, 0, rn);
    upd_keep::<T>(s1, s2, c - 1, x);
    upd_same::<T>(s1, s2, c - 1, x);
    mv_all::<T>(s2, 0, l0, ln - c + 1, c - 1);
    mv_out::<T>(s2, 0, l0, ln - c + 1, c - 1, c - 1);
    assert forall q in 0..rn { s1[c + q] == s0[q] } by {};
    assert forall q in 0..rn { s2[c + q] == s0[q] } by {};
}

lemma sl_pairs<K, V>(
    lk: Seq<(K, V)>,
    rk: Seq<(K, V)>,
    x: (K, V),
    lks: Seq<K>,
    lvs: Seq<V>,
    rks: Seq<K>,
    rvs: Seq<V>,
    ks: Seq<K>,
    vs: Seq<V>,
    ln: int,
    rn: int,
    c: int,
)
    requires lk.len() == ln && rk.len() == rn && 0 < c && c <= ln && ks.len() >= rn + c && vs.len() >= rn + c
    requires forall q in 0..ln { lks[q] == lk[q].0 && lvs[q] == lk[q].1 }
    requires forall q in 0..rn { rks[q] == rk[q].0 && rvs[q] == rk[q].1 }
    requires forall q in 0..c - 1 { ks[q] == lks[ln - c + 1 + q] && vs[q] == lvs[ln - c + 1 + q] }
    requires ks[c - 1] == x.0 && vs[c - 1] == x.1
    requires forall q in 0..rn { ks[c + q] == rks[q] && vs[c + q] == rvs[q] }
    ensures pairs::<K, V>(ks.take(rn + c), vs.take(rn + c)) == lk.skip(ln - c + 1).push(x).concat(rk)
{
    let a = lk.skip(ln - c + 1);
    skip_len::<(K, V)>(lk, ln - c + 1);
    assert forall q in 0..c - 1 { a[q] == lk[ln - c + 1 + q] } by {};
    assert forall q in 0..c - 1 { ks[q] == a[q].0 && vs[q] == a[q].1 } by {};
    pairs_eq_triple::<K, V>(ks, vs, a, x, rk, c - 1, rn);
}

lemma pairs_eq_triple<K, V>(ks: Seq<K>, vs: Seq<V>, a: Seq<(K, V)>, x: (K, V), b: Seq<(K, V)>, n1: int, n2: int)
    requires 0 <= n1 && 0 <= n2 && ks.len() >= n1 + 1 + n2 && vs.len() >= n1 + 1 + n2 && a.len() == n1 && b.len() == n2
    requires forall q in 0..n1 { ks[q] == a[q].0 && vs[q] == a[q].1 }
    requires ks[n1] == x.0 && vs[n1] == x.1
    requires forall q in 0..n2 { ks[n1 + 1 + q] == b[q].0 && vs[n1 + 1 + q] == b[q].1 }
    ensures pairs::<K, V>(ks.take(n1 + 1 + n2), vs.take(n1 + 1 + n2)) == a.push(x).concat(b)
{
    let n = n1 + 1 + n2;
    let t = a.push(x).concat(b);
    run3_at::<(K, V)>(a, x, b, t);
    assert forall q in 0..n1 { ks[q] == t[q].0 && vs[q] == t[q].1 } by {};
    assert ks[n1] == t[n1].0 && vs[n1] == t[n1].1 by {};
    assert forall q in 0..n2 { ks[n1 + 1 + q] == t[n1 + 1 + q].0 && vs[n1 + 1 + q] == t[n1 + 1 + q].1 } by {};
    assert forall q in 0..n { ks[q] == t[q].0 && vs[q] == t[q].1 } by {
        assert forall q in n1 + 1..n {
            ks[n1 + 1 + (q - n1 - 1)] == t[n1 + 1 + (q - n1 - 1)].0 && vs[n1 + 1 + (q - n1 - 1)] == t[n1 + 1 + (q - n1 - 1)].1
        } by {};
    };
    pairs_eq::<K, V>(ks, vs, t, n);
}

lemma pairs_eq<K, V>(a: Seq<K>, b: Seq<V>, t: Seq<(K, V)>, n: int)
    requires 0 <= n && n <= a.len() && n <= b.len() && t.len() == n
    requires forall q in 0..n { a[q] == t[q].0 && b[q] == t[q].1 }
    ensures pairs::<K, V>(a.take(n), b.take(n)) == t
{
    pairs_at::<K, V>(a.take(n), b.take(n));
    assert forall q in 0..n { pairs::<K, V>(a.take(n), b.take(n))[q] == t[q] } by {};
}

lemma kvs_slots<K, V>(n: *mut Leaf<K, V>, t: Seq<(K, V)>, l: int)
    requires node_kvs::<K, V>(n) == t && raw_len(n) as int == l && l <= CAPACITY as int
    ensures t.len() == l && slot_keys::<K, V>(n).len() == CAPACITY as int && slot_vals::<K, V>(n).len() == CAPACITY as int
    ensures forall q in 0..l { slot_keys::<K, V>(n)[q] == t[q].0 && slot_vals::<K, V>(n)[q] == t[q].1 }
{
    kvs_def::<K, V>(n);
    pairs_at::<K, V>(node_keys::<K, V>(n), node_vals::<K, V>(n));

    assert forall q in 0..l {
        node_keys::<K, V>(n)[q] == slot_keys::<K, V>(n)[q] && node_vals::<K, V>(n)[q] == slot_vals::<K, V>(n)[q]
    } by {};
}

lemma kvs_upd<K, V>(t: Seq<(K, V)>, ks: Seq<K>, vs: Seq<V>, ks1: Seq<K>, vs1: Seq<V>, i: int, x: (K, V), n: int)
    requires t.len() == n && 0 <= i && i < n && n <= ks.len() && n <= vs.len()
    requires forall q in 0..n { ks[q] == t[q].0 && vs[q] == t[q].1 }
    requires ks1 == ks.update(i, x.0) && vs1 == vs.update(i, x.1)
    ensures pairs::<K, V>(ks1.take(n), vs1.take(n)) == t.update(i, x)
{
    upd_keep::<K>(ks, ks1, i, x.0);
    upd_keep::<V>(vs, vs1, i, x.1);
    let u = t.update(i, x);
    assert forall q in 0..n { ks1[q] == u[q].0 && vs1[q] == u[q].1 } by {};
    pairs_eq::<K, V>(ks1, vs1, u, n);
}

lemma kvs_push<K, V>(t: Seq<(K, V)>, ks: Seq<K>, vs: Seq<V>, ks1: Seq<K>, vs1: Seq<V>, x: (K, V), n: int)
    requires t.len() == n && 0 <= n && n < ks.len() && n < vs.len()
    requires forall q in 0..n { ks[q] == t[q].0 && vs[q] == t[q].1 }
    requires ks1 == ks.update(n, x.0) && vs1 == vs.update(n, x.1)
    ensures pairs::<K, V>(ks1.take(n + 1), vs1.take(n + 1)) == t.push(x)
{
    upd_keep::<K>(ks, ks1, n, x.0);
    upd_keep::<V>(vs, vs1, n, x.1);
    let u = t.push(x);
    assert forall q in 0..n + 1 { ks1[q] == u[q].0 && vs1[q] == u[q].1 } by {};
    pairs_eq::<K, V>(ks1, vs1, u, n + 1);
}

lemma kvs_down<K, V>(t: Seq<(K, V)>, ks: Seq<K>, vs: Seq<V>, ks1: Seq<K>, vs1: Seq<V>, d: int, n: int)
    requires t.len() == n && 0 <= d && d <= n && n <= ks.len() && n <= vs.len()
    requires forall q in 0..n { ks[q] == t[q].0 && vs[q] == t[q].1 }
    requires ks1 == moved(ks, 0, ks, d, n - d) && vs1 == moved(vs, 0, vs, d, n - d)
    ensures pairs::<K, V>(ks1.take(n - d), vs1.take(n - d)) == t.skip(d)
{
    mv_all::<K>(ks, 0, ks, d, n - d);
    mv_all::<V>(vs, 0, vs, d, n - d);
    let u = t.skip(d);
    assert forall q in 0..n - d { ks1[0 + q] == ks[d + q] && vs1[0 + q] == vs[d + q] } by {};
    assert forall q in 0..n - d { ks1[q] == u[q].0 && vs1[q] == u[q].1 } by {};
    pairs_eq::<K, V>(ks1, vs1, u, n - d);
}

lemma kvs_cat<K, V>(
    lk: Seq<(K, V)>,
    x: (K, V),
    rk: Seq<(K, V)>,
    lks: Seq<K>,
    lvs: Seq<V>,
    rks: Seq<K>,
    rvs: Seq<V>,
    ks1: Seq<K>,
    vs1: Seq<V>,
    ks2: Seq<K>,
    vs2: Seq<V>,
    ln: int,
    rn: int,
)
    requires lk.len() == ln && rk.len() == rn && 0 <= ln && 0 <= rn && ln + 1 + rn <= lks.len() && lks.len() == lvs.len() && rn <= rks.len() && rn <= rvs.len()
    requires forall q in 0..ln { lks[q] == lk[q].0 && lvs[q] == lk[q].1 }
    requires forall q in 0..rn { rks[q] == rk[q].0 && rvs[q] == rk[q].1 }
    requires ks1 == lks.update(ln, x.0) && vs1 == lvs.update(ln, x.1)
    requires ks2 == moved(ks1, ln + 1, rks, 0, rn) && vs2 == moved(vs1, ln + 1, rvs, 0, rn)
    ensures pairs::<K, V>(ks2.take(ln + 1 + rn), vs2.take(ln + 1 + rn)) == lk.push(x).concat(rk)
{
    upd_keep::<K>(lks, ks1, ln, x.0);
    upd_keep::<V>(lvs, vs1, ln, x.1);
    mv_all::<K>(ks1, ln + 1, rks, 0, rn);
    mv_all::<V>(vs1, ln + 1, rvs, 0, rn);
    assert forall q in 0..ln { ks2[q] == lk[q].0 && vs2[q] == lk[q].1 } by {};
    upd_same::<K>(lks, ks1, ln, x.0);
    upd_same::<V>(lvs, vs1, ln, x.1);
    mv_out::<K>(ks1, ln + 1, rks, 0, rn, ln);
    mv_out::<V>(vs1, ln + 1, rvs, 0, rn, ln);
    assert forall q in 0..rn { ks2[ln + 1 + q] == rk[q].0 && vs2[ln + 1 + q] == rk[q].1 } by {};
    pairs_eq_triple::<K, V>(ks2, vs2, lk, x, rk, ln, rn);
}

pub(module) lemma kvs_is<K, V>(n: *mut Leaf<K, V>, ks: Seq<K>, vs: Seq<V>, m: int)
    requires slot_keys::<K, V>(n) == ks && slot_vals::<K, V>(n) == vs && raw_len(n) as int == m && 0 <= m && m <= CAPACITY as int
    ensures node_kvs::<K, V>(n) == pairs::<K, V>(ks.take(m), vs.take(m))
{
    kvs_def::<K, V>(n);
}

lemma kvs_shrink<K, V>(n: *mut Leaf<K, V>, t: Seq<(K, V)>, ks: Seq<K>, vs: Seq<V>, l: int, m: int)
    requires slot_keys::<K, V>(n) == ks && slot_vals::<K, V>(n) == vs && raw_len(n) as int == m && 0 <= m && m <= l && t.len() == l
    requires l <= CAPACITY as int && forall q in 0..l { ks[q] == t[q].0 && vs[q] == t[q].1 }
    ensures node_kvs::<K, V>(n) == t.take(m)
{
    assert forall q in 0..m { ks[q] == t.take(m)[q].0 && vs[q] == t.take(m)[q].1 } by {};
    slots_kvs::<K, V>(n, t.take(m), m);
}

lemma slots_kvs<K, V>(n: *mut Leaf<K, V>, t: Seq<(K, V)>, l: int)
    requires raw_len(n) as int == l && 0 <= l && l <= CAPACITY as int && t.len() == l
    requires forall q in 0..l { slot_keys::<K, V>(n)[q] == t[q].0 && slot_vals::<K, V>(n)[q] == t[q].1 }
    ensures node_kvs::<K, V>(n) == t
{
    pairs_eq::<K, V>(slot_keys::<K, V>(n), slot_vals::<K, V>(n), t, l);
}

pub(module) lemma take_len<T>(b: Seq<T>, n: int)
    requires 0 <= n && n <= b.len()
    ensures b.take(n).len() == n
{}

pub(module) lemma skip_len<T>(b: Seq<T>, n: int)
    requires 0 <= n && n <= b.len()
    ensures b.skip(n).len() == b.len() - n
{}

pub(module) lemma skip_at<T>(b: Seq<T>, n: int, j: int)
    requires 0 <= n && n <= b.len() && 0 <= j && j < b.len() - n
    ensures b.skip(n).len() == b.len() - n && b.skip(n)[j] == b[n + j]
{}

pub(module) lemma cut_in<T>(x: Seq<T>, s: int, h: int)
    requires h != 0 && 0 <= s && s + 1 <= x.len()
    ensures cut_low::<T>(x, s, h) == x.take(s + 1) && cut_high::<T>(x, s, h) == x.skip(s + 1)
{}

pub(module) spec fn cut_low<T>(x: Seq<T>, s: int, h: int) Seq<T> {
    return if h == 0 || s < 0 || s + 1 > x.len() {
        x
    } else {
        x.take(s + 1)
    };
}

pub(module) spec fn cut_high<T>(x: Seq<T>, s: int, h: int) Seq<T> {
    return if h == 0 || s < 0 || s + 1 > x.len() {
        Seq::<T>::empty()
    } else {
        x.skip(s + 1)
    };
}

pub(module) lemma tag_up(b: usize, h: int, h2: int)
    requires h2 == h + 1 && (b & 1) == 1 == (h == 0)
    ensures (b & 1) == 1 == (h2 == 1)
{}

pub(module) lemma tag_same(b: usize, b2: usize, h: int, h2: int)
    requires b2 == b && h2 == h && b != 0 && (b & 1) == 1 == (h == 1)
    ensures b2 != 0 && (b2 & 1) == 1 == (h2 == 1)
{}

// Ghost verification model of one B-tree node: pointer identity, height, keys, tagged edges,
// parent/child graph indices, and global in-order slice range `[off, off + sz)`.
pub(module) struct NodeModel<E, K, V> {
    pub(module) ghost ptr: *mut Leaf<K, V>,
    pub(module) ghost h: int,
    pub(module) ghost len: int,
    pub(module) ghost keys: Seq<E>,
    pub(module) ghost edge: Seq<usize>,
    pub(module) ghost par: int,
    pub(module) ghost pidx: int,
    pub(module) ghost ch: Seq<int>,
    pub(module) ghost off: int,
    pub(module) ghost sz: int,
}

extend<E, K, V> NodeModel<E, K, V> {
    pub(module) spec fn new(
        ptr: *mut Leaf<K, V>,
        h: int,
        len: int,
        keys: Seq<E>,
        edge: Seq<usize>,
        par: int,
        pidx: int,
        ch: Seq<int>,
        off: int,
        sz: int,
    ) NodeModel<E, K, V> {
        let mut n = NodeModel::<E, K, V> {};
        n.ptr = ptr;
        n.h = h;
        n.len = len;
        n.keys = keys;
        n.edge = edge;
        n.par = par;
        n.pidx = pidx;
        n.ch = ch;
        n.off = off;
        n.sz = sz;
        return n;
    }

    pub(module) spec fn with_keys(self: &NodeModel<E, K, V>, keys: Seq<E>) NodeModel<E, K, V> {
        let mut n = NodeModel::<E, K, V> {};
        n.ptr = self.ptr;
        n.h = self.h;
        n.len = self.len;
        n.keys = keys;
        n.edge = self.edge;
        n.par = self.par;
        n.pidx = self.pidx;
        n.ch = self.ch;
        n.off = self.off;
        n.sz = self.sz;
        return n;
    }
}

pub(module) lemma nm_eq<E, K, V>(a: NodeModel<E, K, V>, b: NodeModel<E, K, V>)
    requires a == b
    ensures a.ptr == b.ptr && a.h == b.h && a.len == b.len && a.keys == b.keys && a.edge == b.edge
    ensures a.par == b.par && a.pidx == b.pidx && a.ch == b.ch && a.off == b.off && a.sz == b.sz
{}

// Ghost verification model of an entire B-tree pairing `nodes` (root at index `0`) with its
// flattened sorted in-order key-value sequence `gk`.
pub(module) struct Model<E, K, V> {
    pub(module) ghost nodes: Seq<NodeModel<E, K, V>>,
    pub(module) ghost gk: Seq<E>,
}

pub(module) const fn take_edge<K, V, A: Allocator>(n: *mut Leaf<K, V>, i: usize) Edge<K, V, A>
    requires i <= CAPACITY
    ensures |r| r.bits == old(slot_edges::<K, V>(n))[i as int].bits
    ensures slot_edges::<K, V>(n) == old(slot_edges::<K, V>(n)).update(i as int, Edge::<K, V, Global> { bits: 0 })
    ensures slot_keys::<K, V>(n) == old(slot_keys::<K, V>(n)) && slot_vals::<K, V>(n) == old(slot_vals::<K, V>(n))
    ensures raw_len(n) == old(raw_len(n)) && raw_parent(n) == old(raw_parent(n)) && raw_pidx(n) == old(raw_pidx(n)) && raw_gi(
        n,
    ) == old(raw_gi(n))
{
    let e = unsafe (*(n as *mut Internal<K, V, A>)).edges[i];
    unsafe (*(n as *mut Internal<K, V, A>)).edges[i] = Edge::<K, V, A> { bits: 0 };
    return e;
}

pub(module) const fn put_edge<K, V, A: Allocator>(n: *mut Leaf<K, V>, i: usize, e: Edge<K, V, A>)
    requires i <= CAPACITY
    ensures node_edge::<K, V, A>(n, i as int) == old(e.bits)
    ensures slot_edges::<K, V>(n) == old(slot_edges::<K, V>(n)).update(
        i as int,
        Edge::<K, V, Global> { bits: old(e.bits) },
    )
    ensures slot_keys::<K, V>(n) == old(slot_keys::<K, V>(n)) && slot_vals::<K, V>(n) == old(slot_vals::<K, V>(n))
    ensures raw_len(n) == old(raw_len(n)) && raw_parent(n) == old(raw_parent(n)) && raw_pidx(n) == old(raw_pidx(n)) && raw_gi(
        n,
    ) == old(raw_gi(n))
{
    unsafe (*(n as *mut Internal<K, V, A>)).edges[i] = e;
}

lemma bits_one<K, V>(s: Seq<Edge<K, V, Global>>, t: Seq<Edge<K, V, Global>>, a: int, b: int, j: int)
    requires 0 <= a && 0 <= b && 0 <= j && a + j < s.len() && b + j < t.len()
    requires forall q in 0..j { s[a + q].bits == t[b + q].bits } && s[a + j].bits == t[b + j].bits
    ensures forall q in 0..j + 1 { s[a + q].bits == t[b + q].bits }
{}

lemma bits_lo<K, V>(s: Seq<Edge<K, V, Global>>, t: Seq<Edge<K, V, Global>>, a: int, b: int, j: int, c: int)
    requires 0 <= a && 0 <= b && 0 <= j && j < c && a + c <= s.len() && b + c <= t.len()
    requires forall q in j + 1..c { s[a + q].bits == t[b + q].bits } && s[a + j].bits == t[b + j].bits
    ensures forall q in j..c { s[a + q].bits == t[b + q].bits }
{}

const fn move_edge<K, V, A: Allocator>(n: *mut Leaf<K, V>, d: usize, s: usize)
    requires d <= CAPACITY && s <= CAPACITY
    ensures slot_edges::<K, V>(n) == old(slot_edges::<K, V>(n)).update(s as int, Edge::<K, V, Global> { bits: 0 }).update(
        d as int,
        Edge::<K, V, Global> { bits: old(slot_edges::<K, V>(n))[s as int].bits },
    )
    ensures slot_keys::<K, V>(n) == old(slot_keys::<K, V>(n)) && slot_vals::<K, V>(n) == old(slot_vals::<K, V>(n))
    ensures raw_len(n) == old(raw_len(n)) && raw_parent(n) == old(raw_parent(n)) && raw_pidx(n) == old(raw_pidx(n)) && raw_gi(
        n,
    ) == old(raw_gi(n))
    panics if false
{
    let e = take_edge::<K, V, A>(n, s);
    put_edge::<K, V, A>(n, d, e);
}

lemma upd_two<T>(s: Seq<T>, t: Seq<T>, a: int, x: T, b: int, y: T)
    requires 0 <= a && a < s.len() && 0 <= b && b < s.len() && t == s.update(a, x).update(b, y)
    ensures t.len() == s.len() && t[b] == y && forall i in 0..s.len() { i == a || i == b || t[i] == s[i] }
{
    upd_keep::<T>(s, s.update(a, x), a, x);
    upd_keep::<T>(s.update(a, x), t, b, y);
    upd_same::<T>(s.update(a, x), t, b, y);
}

lemma edel_seq<K, V>(
    t: Seq<Edge<K, V, Global>>,
    e1: Seq<Edge<K, V, Global>>,
    ep: Seq<Edge<K, V, Global>>,
    bs: Seq<usize>,
    k: int,
    pn: int,
    di: int,
    si: int,
    c: int,
)
    requires 0 <= k && k < pn && pn <= CAPACITY as int && ep.len() == CAPACITY as int + 1 && di == k + 1 && si == k + 2 && c == pn - k - 1
    requires e1 == ep.update(k + 1, Edge::<K, V, Global> { bits: 0 }) && t.len() == e1.len() && bs == bits_of::<K, V>(
        ep,
        pn + 1,
    )
    requires forall q in 0..c { t[di + q].bits == e1[si + q].bits }
    requires forall q in 0..t.len() { q >= di || q >= si || t[q] == e1[q] }
    ensures bits_of::<K, V>(t, pn) == del::<usize>(bs, k + 1)
{
    bits_at::<K, V>(ep, pn + 1);
    del_at::<usize>(bs, k + 1);
    let es = del::<usize>(bs, k + 1);
    let mut q: int = 0;
    while q < pn
        invariant 0 <= q && q <= pn && forall j in 0..q { t[j].bits == es[j] }
        decreases pn - q
    {
        if q <= k {
            upd_other::<Edge<K, V, Global>>(ep, e1, k + 1, Edge::<K, V, Global> { bits: 0 }, q);
            assert t[q] == e1[q] by {};
        } else {
            upd_other::<Edge<K, V, Global>>(ep, e1, k + 1, Edge::<K, V, Global> { bits: 0 }, q + 1);
            assert t[di + (q - k - 1)].bits == e1[si + (q - k - 1)].bits by {};
        }
        q += 1;
    }
    bits_eq::<K, V>(t, es, pn);
}

lemma ecat_seq<K, V>(
    t: Seq<Edge<K, V, Global>>,
    el: Seq<Edge<K, V, Global>>,
    er: Seq<Edge<K, V, Global>>,
    ln: int,
    rn: int,
    di: int,
    c: int,
)
    requires 0 <= ln && 0 <= rn && ln + rn + 2 <= CAPACITY as int + 1 && el.len() == CAPACITY as int + 1 && er.len() == CAPACITY as int + 1
    requires di == ln + 1 && c == rn + 1 && t == moved::<Edge<K, V, Global>>(el, di, er, 0, c)
    ensures bits_of::<K, V>(t, ln + rn + 2) == bits_of::<K, V>(el, ln + 1).concat(bits_of::<K, V>(er, rn + 1))
{
    bits_at::<K, V>(el, ln + 1);
    bits_at::<K, V>(er, rn + 1);
    let es = bits_of::<K, V>(el, ln + 1).concat(bits_of::<K, V>(er, rn + 1));
    let mut q: int = 0;
    while q < ln + rn + 2
        invariant 0 <= q && q <= ln + rn + 2 && forall j in 0..q { t[j].bits == es[j] }
        decreases ln + rn + 2 - q
    {
        if q <= ln {
            cat_lo::<Edge<K, V, Global>>(el.take(di), er.subrange(0, c), q);
            cat_lo::<Edge<K, V, Global>>(el.take(di).concat(er.subrange(0, c)), el.skip(di + c), q);
            cat_lo::<usize>(bits_of::<K, V>(el, ln + 1), bits_of::<K, V>(er, rn + 1), q);
        } else {
            cat_hi::<Edge<K, V, Global>>(el.take(di), er.subrange(0, c), q - di, q);
            cat_lo::<Edge<K, V, Global>>(el.take(di).concat(er.subrange(0, c)), el.skip(di + c), q);
            cat_hi::<usize>(bits_of::<K, V>(el, ln + 1), bits_of::<K, V>(er, rn + 1), q - ln - 1, q);
        }
        q += 1;
    }
    bits_eq::<K, V>(t, es, ln + rn + 2);
}

pub(module) const fn merge_nodes<K, V, A: Allocator>(
    p: *mut Leaf<K, V>,
    k: usize,
    l: *mut Leaf<K, V>,
    r: *mut Leaf<K, V>,
    h: usize,
) Edge<K, V, A>
    requires nheld::<K, V, A>(p, h as int + 1) && nheld::<K, V, A>(l, h as int) && nheld::<K, V, A>(r, h as int) && p != l && p != r && l != r
    requires k < raw_len(p) as usize && raw_len(p) as usize <= CAPACITY && raw_len(l) as int + 1 + raw_len(r) as int <= CAPACITY as int
    ensures |g| g.bits == old(bits_of::<K, V>(slot_edges::<K, V>(p), raw_len(p) as int + 1))[k as int + 1]
    ensures node_kvs::<K, V>(l) == old(node_kvs::<K, V>(l)).push(old(node_kvs::<K, V>(p))[k as int]).concat(
        old(node_kvs::<K, V>(r)),
    )
    ensures node_kvs::<K, V>(p) == del::<(K, V)>(old(node_kvs::<K, V>(p)), k as int)
    ensures raw_len(l) as int == old(raw_len(l) as int) + 1 + old(raw_len(r) as int) && raw_len(p) as int == old(raw_len(
        p,
    ) as int) - 1
    ensures bits_of::<K, V>(slot_edges::<K, V>(p), old(raw_len(p) as int)) == del::<usize>(
        old(bits_of::<K, V>(slot_edges::<K, V>(p), raw_len(p) as int + 1)),
        k as int + 1,
    )
    ensures h > 0 ==> bits_of::<K, V>(slot_edges::<K, V>(l), old(raw_len(l) as int) + old(raw_len(r) as int) + 2) == old(bits_of::<
        K,
        V
    >(slot_edges::<K, V>(l), raw_len(l) as int + 1)).concat(
        old(bits_of::<K, V>(slot_edges::<K, V>(r), raw_len(r) as int + 1)),
    )
    ensures raw_parent(p) == old(raw_parent(p)) && raw_pidx(p) == old(raw_pidx(p)) && raw_gi(p) == old(raw_gi(p))
    ensures raw_parent(l) == old(raw_parent(l)) && raw_pidx(l) == old(raw_pidx(l)) && raw_gi(l) == old(raw_gi(l))
    ensures raw_gi(r) == old(raw_gi(r))
    ensures nheld::<K, V, A>(p, h as int + 1) && nheld::<K, V, A>(l, h as int) && nheld::<K, V, A>(r, h as int)
    panics if false
{
    let ln = l.len();
    let rn = r.len();
    let pn = p.len();
    hb_int::<K, V, A>(h as int + 1);
    if h > 0 {
        hb_int::<K, V, A>(h as int);
    }
    assert nheld::<K, V, A>(p, 1) by {};
    p.merge_kv::<A>(k, l, r);
    let g = edges_del::<K, V, A>(p, k, pn);
    if h > 0 {
        assert nheld::<K, V, A>(l, 1) && nheld::<K, V, A>(r, 1) by {};
        edges_cat::<K, V, A>(l, r, ln, rn);
    }
    assert nheld::<K, V, A>(p, h as int + 1) && nheld::<K, V, A>(l, h as int) && nheld::<K, V, A>(r, h as int) by {};
    return g;
}

const fn edges_del<K, V, A: Allocator>(p: *mut Leaf<K, V>, k: usize, pn: usize) Edge<K, V, A>
    requires nheld::<K, V, A>(p, 1) && k < pn && pn <= CAPACITY
    ensures |g| g.bits == old(bits_of::<K, V>(slot_edges::<K, V>(p), pn as int + 1))[k as int + 1]
    ensures bits_of::<K, V>(slot_edges::<K, V>(p), pn as int) == del::<usize>(
        old(bits_of::<K, V>(slot_edges::<K, V>(p), pn as int + 1)),
        k as int + 1,
    )
    ensures nheld::<K, V, A>(p, 1)
    ensures slot_keys::<K, V>(p) == old(slot_keys::<K, V>(p)) && slot_vals::<K, V>(p) == old(slot_vals::<K, V>(p))
    ensures raw_len(p) == old(raw_len(p)) && raw_parent(p) == old(raw_parent(p)) && raw_pidx(p) == old(raw_pidx(p)) && raw_gi(
        p,
    ) == old(raw_gi(p))
    panics if false
{
    ghost let ep = slot_edges::<K, V>(p);
    ghost let bs = bits_of::<K, V>(ep, pn as int + 1);
    bits_at::<K, V>(ep, pn as int + 1);
    let g = take_edge::<K, V, A>(p, k + 1);
    ghost let e1 = slot_edges::<K, V>(p);
    assert e1 == ep.update(k as int + 1, Edge::<K, V, Global> { bits: 0 }) by {};
    move_edges::<K, V, A>(p, k + 1, p, k + 2, pn - k - 1);
    edges_shifted_open::<K, V>(slot_edges::<K, V>(p), e1, (k + 1) as int, (k + 2) as int, (pn - k - 1) as int);
    edel_seq::<K, V>(
        slot_edges::<K, V>(p),
        e1,
        ep,
        bs,
        k as int,
        pn as int,
        (k + 1) as int,
        (k + 2) as int,
        (pn - k - 1) as int,
    );
    return g;
}

const fn edges_cat<K, V, A: Allocator>(l: *mut Leaf<K, V>, r: *mut Leaf<K, V>, ln: usize, rn: usize)
    requires nheld::<K, V, A>(l, 1) && nheld::<K, V, A>(r, 1) && l != r && ln as int + rn as int + 2 <= CAPACITY as int + 1
    ensures bits_of::<K, V>(slot_edges::<K, V>(l), ln as int + rn as int + 2) == old(bits_of::<K, V>(
        slot_edges::<K, V>(l),
        ln as int + 1,
    )).concat(old(bits_of::<K, V>(slot_edges::<K, V>(r), rn as int + 1)))
    ensures nheld::<K, V, A>(l, 1) && nheld::<K, V, A>(r, 1)
    ensures slot_keys::<K, V>(l) == old(slot_keys::<K, V>(l)) && slot_vals::<K, V>(l) == old(slot_vals::<K, V>(l))
    ensures raw_len(l) == old(raw_len(l)) && raw_parent(l) == old(raw_parent(l)) && raw_pidx(l) == old(raw_pidx(l)) && raw_gi(
        l,
    ) == old(raw_gi(l))
    panics if false
{
    ghost let el = slot_edges::<K, V>(l);
    ghost let er = slot_edges::<K, V>(r);
    bits_at::<K, V>(el, ln as int + 1);
    bits_at::<K, V>(er, rn as int + 1);
    move_edges::<K, V, A>(l, ln + 1, r, 0, rn + 1);
    ecat_seq::<K, V>(slot_edges::<K, V>(l), el, er, ln as int, rn as int, (ln + 1) as int, (rn + 1) as int);
}

const fn edges_right<K, V, A: Allocator>(l: *mut Leaf<K, V>, r: *mut Leaf<K, V>, a: usize, b: usize)
    requires nheld::<K, V, A>(l, 1) && nheld::<K, V, A>(r, 1) && l != r && a <= CAPACITY && b <= CAPACITY
    ensures nheld::<K, V, A>(l, 1) && nheld::<K, V, A>(r, 1)
    ensures bits_of::<K, V>(slot_edges::<K, V>(l), a as int + 1) == old(bits_of::<K, V>(slot_edges::<K, V>(l), a as int)).push(
        old(slot_edges::<K, V>(r))[0].bits,
    )
    ensures bits_of::<K, V>(slot_edges::<K, V>(r), b as int) == old(bits_of::<K, V>(slot_edges::<K, V>(r), b as int + 1)).skip(
        1,
    )
    ensures slot_keys::<K, V>(l) == old(slot_keys::<K, V>(l)) && slot_vals::<K, V>(l) == old(slot_vals::<K, V>(l))
    ensures slot_keys::<K, V>(r) == old(slot_keys::<K, V>(r)) && slot_vals::<K, V>(r) == old(slot_vals::<K, V>(r))
    ensures raw_len(l) == old(raw_len(l)) && raw_parent(l) == old(raw_parent(l)) && raw_pidx(l) == old(raw_pidx(l)) && raw_gi(
        l,
    ) == old(raw_gi(l))
    ensures raw_len(r) == old(raw_len(r)) && raw_parent(r) == old(raw_parent(r)) && raw_pidx(r) == old(raw_pidx(r)) && raw_gi(
        r,
    ) == old(raw_gi(r))
    panics if false
{
    ghost let el = slot_edges::<K, V>(l);
    ghost let er = slot_edges::<K, V>(r);
    bits_at::<K, V>(el, a as int);
    bits_at::<K, V>(er, b as int + 1);
    let e = take_edge::<K, V, A>(r, 0);
    ghost let r1 = slot_edges::<K, V>(r);
    upd_keep::<Edge<K, V, Global>>(er, r1, 0, Edge::<K, V, Global> { bits: 0 });
    put_edge::<K, V, A>(l, a, e);
    move_edges::<K, V, A>(r, 0, r, 1, b);
    edges_shifted_open::<K, V>(slot_edges::<K, V>(r), r1, 0, 1, b as int);
    assert forall q in 0..b as int { slot_edges::<K, V>(r)[q].bits == r1[q + 1].bits } by {};
    ghost let rs = bits_of::<K, V>(er, b as int + 1).skip(1);
    assert rs.len() == b as int && forall q in 0..b as int { rs[q] == er[q + 1].bits } by {};
    assert forall q in 0..b as int { slot_edges::<K, V>(r)[q].bits == rs[q] } by {};
    assert slot_edges::<K, V>(l) == el.update(a as int, Edge::<K, V, Global> { bits: er[0].bits }) by {};
    ghost let es = bits_of::<K, V>(el, a as int).push(er[0].bits);
    assert es.len() == a as int + 1 && es[a as int] == er[0].bits by {};
    assert forall q in 0..a as int { es[q] == el[q].bits } by {};
    upd_below::<Edge<K, V, Global>>(
        el,
        slot_edges::<K, V>(l),
        a as int,
        Edge::<K, V, Global> { bits: er[0].bits },
        a as int,
    );
    assert forall q in 0..a as int { slot_edges::<K, V>(l)[q].bits == es[q] } by {};
    bits_pt::<K, V>(slot_edges::<K, V>(l), es, a as int);
    bits_eq::<K, V>(slot_edges::<K, V>(l), es, a as int + 1);
    bits_eq::<K, V>(slot_edges::<K, V>(r), rs, b as int);
}

const fn edges_left<K, V, A: Allocator>(l: *mut Leaf<K, V>, r: *mut Leaf<K, V>, a: usize, b: usize, c: usize)
    requires nheld::<K, V, A>(l, 1) && nheld::<K, V, A>(r, 1) && l != r && 0 < c && c <= a && a <= CAPACITY && b <= CAPACITY - c
    ensures nheld::<K, V, A>(l, 1) && nheld::<K, V, A>(r, 1)
    ensures bits_of::<K, V>(slot_edges::<K, V>(l), a as int + 1 - c as int) == old(bits_of::<K, V>(
        slot_edges::<K, V>(l),
        a as int + 1,
    )).take(a as int + 1 - c as int)
    ensures bits_of::<K, V>(slot_edges::<K, V>(r), b as int + 1 + c as int) == old(bits_of::<K, V>(
        slot_edges::<K, V>(l),
        a as int + 1,
    )).skip(a as int + 1 - c as int).concat(old(bits_of::<K, V>(slot_edges::<K, V>(r), b as int + 1)))
    ensures slot_keys::<K, V>(l) == old(slot_keys::<K, V>(l)) && slot_vals::<K, V>(l) == old(slot_vals::<K, V>(l))
    ensures slot_keys::<K, V>(r) == old(slot_keys::<K, V>(r)) && slot_vals::<K, V>(r) == old(slot_vals::<K, V>(r))
    ensures raw_len(l) == old(raw_len(l)) && raw_parent(l) == old(raw_parent(l)) && raw_pidx(l) == old(raw_pidx(l)) && raw_gi(
        l,
    ) == old(raw_gi(l))
    ensures raw_len(r) == old(raw_len(r)) && raw_parent(r) == old(raw_parent(r)) && raw_pidx(r) == old(raw_pidx(r)) && raw_gi(
        r,
    ) == old(raw_gi(r))
    panics if false
{
    ghost let el = slot_edges::<K, V>(l);
    ghost let er = slot_edges::<K, V>(r);
    bits_at::<K, V>(el, a as int + 1);
    bits_at::<K, V>(er, b as int + 1);
    move_edges::<K, V, A>(r, c, r, 0, b + 1);
    edges_shifted_open::<K, V>(slot_edges::<K, V>(r), er, c as int, 0, (b + 1) as int);
    ghost let sh = slot_edges::<K, V>(r);
    assert forall q in 0..b as int + 1 { sh[c as int + q].bits == er[q].bits } by {};
    move_edges::<K, V, A>(r, 0, l, a + 1 - c, c);
    ghost let k = a as int + 1 - c as int;
    ghost let lt = bits_of::<K, V>(el, a as int + 1).take(k);
    assert slot_edges::<K, V>(l).take(k) == el.take(k) by {};

    assert lt.len() == k && forall q in 0..k {
        slot_edges::<K, V>(l)[q] == slot_edges::<K, V>(l).take(k)[q] && el[q] == el.take(k)[q] && lt[q] == el[q].bits
    } by {};
    bits_eq::<K, V>(slot_edges::<K, V>(l), lt, k);
    ghost let x = bits_of::<K, V>(el, a as int + 1).skip(k);
    ghost let y = bits_of::<K, V>(er, b as int + 1);
    ghost let es = x.concat(y);
    assert x.len() == c as int && forall q in 0..c as int { x[q] == el[k + q].bits } by {};
    assert y.len() == b as int + 1 && forall q in 0..b as int + 1 { y[q] == er[q].bits } by {};
    cat_all::<usize>(x, y, es);
    ghost let sr = slot_edges::<K, V>(r);
    moved_at::<Edge<K, V, Global>>(sh, sr, el, k, c as int);
    assert forall q in 0..c as int { sr[q].bits == es[q] } by {};
    assert forall q in 0..b as int + 1 { sr[c as int + q].bits == es[c as int + q] } by {};

    assert forall q in c as int..b as int + 1 + c as int {
        sr[c as int + (q - c as int)].bits == es[c as int + (q - c as int)] && sr[q].bits == es[q]
    } by {};
    assert forall q in 0..b as int + 1 + c as int { sr[q].bits == es[q] } by {};
    bits_eq::<K, V>(sr, es, b as int + 1 + c as int);
}

lemma bits_pt<K, V>(s: Seq<Edge<K, V, Global>>, es: Seq<usize>, n: int)
    requires 0 <= n && n < s.len() && n < es.len() && forall q in 0..n { s[q].bits == es[q] } && s[n].bits == es[n]
    ensures forall q in 0..n + 1 { s[q].bits == es[q] }
{}

lemma upd_below<T>(s: Seq<T>, t: Seq<T>, i: int, x: T, n: int)
    requires 0 <= i && i < s.len() && 0 <= n && n <= i && t == s.update(i, x)
    ensures forall q in 0..n { t[q] == s[q] }
{}

lemma bits_eq<K, V>(s: Seq<Edge<K, V, Global>>, es: Seq<usize>, n: int)
    requires 0 <= n && n <= s.len() && es.len() == n && forall q in 0..n { s[q].bits == es[q] }
    ensures bits_of::<K, V>(s, n) == es
{
    bits_at::<K, V>(s, n);
    assert forall q in 0..n { bits_of::<K, V>(s, n)[q] == es[q] } by {};
}

@opaque
spec fn edges_shifted<K, V>(s: Seq<Edge<K, V, Global>>, s0: Seq<Edge<K, V, Global>>, di: int, si: int, count: int) bool {
    return s.len() == s0.len() && forall q in 0..count { s[di + q].bits == s0[si + q].bits } && forall q in 0..s0.len() as int {
        q >= di || q >= si || s[q] == s0[q]
    };
}

lemma edges_shifted_intro<K, V>(s: Seq<Edge<K, V, Global>>, s0: Seq<Edge<K, V, Global>>, di: int, si: int, count: int)
    requires s.len() == s0.len()
    requires forall q in 0..count { s[di + q].bits == s0[si + q].bits }
    requires forall q in 0..s0.len() as int { q >= di || q >= si || s[q] == s0[q] }
    ensures edges_shifted::<K, V>(s, s0, di, si, count)
{}

lemma edges_shifted_open<K, V>(s: Seq<Edge<K, V, Global>>, s0: Seq<Edge<K, V, Global>>, di: int, si: int, count: int)
    requires edges_shifted::<K, V>(s, s0, di, si, count)
    ensures s.len() == s0.len()
    ensures forall q in 0..count { s[di + q].bits == s0[si + q].bits }
    ensures forall q in 0..s0.len() as int { q >= di || q >= si || s[q] == s0[q] }
{}

const fn move_edges<K, V, A: Allocator>(dst: *mut Leaf<K, V>, di: usize, src: *mut Leaf<K, V>, si: usize, count: usize)
    requires di as int + count as int <= CAPACITY as int + 1 && si as int + count as int <= CAPACITY as int + 1
    requires dst == src || nheld::<K, V, A>(dst, 1) && nheld::<K, V, A>(src, 1)
    ensures dst == src ==> edges_shifted::<K, V>(
        slot_edges::<K, V>(dst),
        old(slot_edges::<K, V>(dst)),
        di as int,
        si as int,
        count as int,
    )
    ensures dst == src && di as int == si as int + 1 && count > 0 ==> slot_edges::<K, V>(dst) == moved(
        old(slot_edges::<K, V>(dst)),
        si as int + 1,
        old(slot_edges::<K, V>(dst)),
        si as int,
        count as int,
    ).update(si as int, Edge::<K, V, Global> { bits: 0 })
    ensures dst == src && di as int == si as int + 1 && count == 0 ==> slot_edges::<K, V>(dst) == old(slot_edges::<K, V>(
        dst,
    ))
    ensures dst != src ==> slot_edges::<K, V>(dst) == moved(
        old(slot_edges::<K, V>(dst)),
        di as int,
        old(slot_edges::<K, V>(src)),
        si as int,
        count as int,
    )
    ensures dst != src ==> slot_edges::<K, V>(src).take(si as int) == old(slot_edges::<K, V>(src)).take(si as int)
    ensures slot_keys::<K, V>(dst) == old(slot_keys::<K, V>(dst)) && slot_vals::<K, V>(dst) == old(slot_vals::<K, V>(
        dst,
    ))
    ensures slot_keys::<K, V>(src) == old(slot_keys::<K, V>(src)) && slot_vals::<K, V>(src) == old(slot_vals::<K, V>(
        src,
    ))
    ensures raw_len(dst) == old(raw_len(dst)) && raw_parent(dst) == old(raw_parent(dst)) && raw_pidx(dst) == old(raw_pidx(
        dst,
    )) && raw_gi(dst) == old(raw_gi(dst))
    ensures raw_len(src) == old(raw_len(src)) && raw_parent(src) == old(raw_parent(src)) && raw_pidx(src) == old(raw_pidx(
        src,
    )) && raw_gi(src) == old(raw_gi(src))
    ensures old(nheld::<K, V, A>(dst, 1)) ==> nheld::<K, V, A>(dst, 1)
    ensures old(nheld::<K, V, A>(src, 1)) ==> nheld::<K, V, A>(src, 1)
    panics if false
{
    ghost let d0 = slot_edges::<K, V>(dst);
    ghost let s0 = slot_edges::<K, V>(src);
    if dst == src && di > si {
        let mut j = count;
        while j > 0
            invariant j <= count && slot_edges::<K, V>(dst).len() == d0.len()
            invariant forall q in 0..j as int { slot_edges::<K, V>(dst)[si as int + q] == d0[si as int + q] }
            invariant forall q in j as int..count as int {
                slot_edges::<K, V>(dst)[di as int + q].bits == d0[si as int + q].bits
            }
            invariant forall q in 0..d0.len() as int {
                q >= di as int || q >= si as int || slot_edges::<K, V>(dst)[q] == d0[q]
            }
            invariant di as int == si as int + 1 ==> shifted_to::<Edge<K, V, Global>>(
                d0,
                slot_edges::<K, V>(dst),
                si as int,
                j as int,
                count as int,
                Edge::<K, V, Global> { bits: 0 },
            )
            invariant slot_keys::<K, V>(dst) == old(slot_keys::<K, V>(dst)) && slot_vals::<K, V>(dst) == old(slot_vals::<
                K,
                V
            >(dst))
            invariant raw_len(dst) == old(raw_len(dst)) && raw_parent(dst) == old(raw_parent(dst)) && raw_pidx(dst) == old(raw_pidx(
                dst,
            )) && raw_gi(dst) == old(raw_gi(dst))
        {
            j -= 1;
            ghost let c0 = slot_edges::<K, V>(dst);
            move_edge::<K, V, A>(dst, di + j, si + j);
            upd_two::<Edge<K, V, Global>>(
                c0,
                slot_edges::<K, V>(dst),
                si as int + j as int,
                Edge::<K, V, Global> { bits: 0 },
                di as int + j as int,
                Edge::<K, V, Global> { bits: c0[si as int + j as int].bits },
            );
            assert forall q in 0..j as int { slot_edges::<K, V>(dst)[si as int + q] == c0[si as int + q] } by {};

            assert forall q in j as int + 1..count as int {
                slot_edges::<K, V>(dst)[di as int + q] == c0[di as int + q]
            } by {};

            assert forall q in j as int + 1..count as int {
                slot_edges::<K, V>(dst)[di as int + q].bits == d0[si as int + q].bits
            } by {};
            assert slot_edges::<K, V>(dst)[di as int + j as int].bits == d0[si as int + j as int].bits by {};
            bits_lo::<K, V>(slot_edges::<K, V>(dst), d0, di as int, si as int, j as int, count as int);
            if di == si + 1 {
                shift_step::<Edge<K, V, Global>>(
                    d0,
                    c0,
                    slot_edges::<K, V>(dst),
                    si as int,
                    j as int,
                    count as int,
                    Edge::<K, V, Global> { bits: 0 },
                    (si + j) as int,
                    (di + j) as int,
                    Edge::<K, V, Global> { bits: c0[si as int + j as int].bits },
                );
            }
        }
        if di == si + 1 {
            if count > 0 {
                shifted_all::<Edge<K, V, Global>>(
                    d0,
                    slot_edges::<K, V>(dst),
                    si as int,
                    count as int,
                    Edge::<K, V, Global> { bits: 0 },
                );
            } else {
                shifted_none::<Edge<K, V, Global>>(
                    d0,
                    slot_edges::<K, V>(dst),
                    si as int,
                    Edge::<K, V, Global> { bits: 0 },
                );
            }
        }
        edges_shifted_intro::<K, V>(slot_edges::<K, V>(dst), d0, di as int, si as int, count as int);
    } else if dst == src {
        for j in 0..count
            invariant slot_edges::<K, V>(dst).len() == d0.len()
            invariant forall q in 0..j as int { slot_edges::<K, V>(dst)[di as int + q].bits == d0[si as int + q].bits }
            invariant forall q in j as int..count as int { slot_edges::<K, V>(dst)[si as int + q] == d0[si as int + q] }
            invariant forall q in 0..d0.len() as int { q >= di as int || slot_edges::<K, V>(dst)[q] == d0[q] }
            invariant slot_keys::<K, V>(dst) == old(slot_keys::<K, V>(dst)) && slot_vals::<K, V>(dst) == old(slot_vals::<
                K,
                V
            >(dst))
            invariant raw_len(dst) == old(raw_len(dst)) && raw_parent(dst) == old(raw_parent(dst)) && raw_pidx(dst) == old(raw_pidx(
                dst,
            )) && raw_gi(dst) == old(raw_gi(dst))
        {
            ghost let c0 = slot_edges::<K, V>(dst);
            move_edge::<K, V, A>(dst, di + j, si + j);
            upd_two::<Edge<K, V, Global>>(
                c0,
                slot_edges::<K, V>(dst),
                si as int + j as int,
                Edge::<K, V, Global> { bits: 0 },
                di as int + j as int,
                Edge::<K, V, Global> { bits: c0[si as int + j as int].bits },
            );

            assert forall q in j as int + 1..count as int {
                slot_edges::<K, V>(dst)[si as int + q] == c0[si as int + q]
            } by {};
            assert forall q in 0..j as int { slot_edges::<K, V>(dst)[di as int + q] == c0[di as int + q] } by {};
            assert slot_edges::<K, V>(dst)[di as int + j as int].bits == d0[si as int + j as int].bits by {};
            bits_one::<K, V>(slot_edges::<K, V>(dst), d0, di as int, si as int, j as int);
        }
        edges_shifted_intro::<K, V>(slot_edges::<K, V>(dst), d0, di as int, si as int, count as int);
    } else {
        for j in 0..count
            invariant slot_edges::<K, V>(dst).len() == d0.len() && slot_edges::<K, V>(src).len() == s0.len()
            invariant copied_to::<Edge<K, V, Global>>(d0, slot_edges::<K, V>(dst), di as int, s0, si as int, j as int)
            invariant kept_out::<Edge<K, V, Global>>(s0, slot_edges::<K, V>(src), si as int, si as int + j as int)
            invariant slot_keys::<K, V>(dst) == old(slot_keys::<K, V>(dst)) && slot_vals::<K, V>(dst) == old(slot_vals::<
                K,
                V
            >(dst))
            invariant raw_len(dst) == old(raw_len(dst)) && raw_parent(dst) == old(raw_parent(dst)) && raw_pidx(dst) == old(raw_pidx(
                dst,
            )) && raw_gi(dst) == old(raw_gi(dst))
            invariant slot_keys::<K, V>(src) == old(slot_keys::<K, V>(src)) && slot_vals::<K, V>(src) == old(slot_vals::<
                K,
                V
            >(src))
            invariant raw_len(src) == old(raw_len(src)) && raw_parent(src) == old(raw_parent(src)) && raw_pidx(src) == old(raw_pidx(
                src,
            )) && raw_gi(src) == old(raw_gi(src))
        {
            ghost let c0 = slot_edges::<K, V>(dst);
            ghost let t0 = slot_edges::<K, V>(src);
            let e = take_edge::<K, V, A>(src, si + j);
            put_edge::<K, V, A>(dst, di + j, e);
            copy_step::<Edge<K, V, Global>>(
                d0,
                c0,
                slot_edges::<K, V>(dst),
                di as int,
                s0,
                t0,
                slot_edges::<K, V>(src),
                si as int,
                j as int,
                count as int,
                Edge::<K, V, Global> { bits: 0 },
                (si + j) as int,
                (di + j) as int,
                Edge::<K, V, Global> { bits: e.bits },
            );
        }
        moved_from::<Edge<K, V, Global>>(d0, slot_edges::<K, V>(dst), di as int, s0, si as int, count as int);
        kept_take::<Edge<K, V, Global>>(s0, slot_edges::<K, V>(src), si as int, si as int + count as int);
    }
}

pub(module) fn new_leaf<K, V, A: Allocator>(alloc: &mut A) Edge<K, V, A>
    panics if false
    ensures |r| (r.bits & 1) == 1 && r.bits != 1 && nheld::<K, V, A>(node_at::<K, V>(r.bits), 0)
    ensures |r| raw_len(node_at::<K, V>(r.bits)) == 0 && raw_parent(node_at::<K, V>(r.bits)) == null
    ensures |r| raw_pidx(node_at::<K, V>(r.bits)) == 0
{
    let n = (unsafe alloc.alloc(sizeof(Leaf<K, V>), alignof(Internal<K, V, A>))) as *mut Leaf<K, V>;
    n.set_parent(null, 0);
    n.set_len(0);
    return Edge::<K, V, A> { bits: n as usize + 1 };
}

pub(module) fn new_internal<K, V, A: Allocator>(alloc: &mut A) Edge<K, V, A>
    panics if false
    ensures |r| (r.bits & 1) == 0 && r.bits != 0 && nheld::<K, V, A>(node_at::<K, V>(r.bits), 1)
    ensures |r| raw_parent(node_at::<K, V>(r.bits)) == null
{
    let node = (unsafe alloc.alloc(sizeof(Internal<K, V, A>), alignof(Internal<K, V, A>))) as *mut Internal<K, V, A>;
    let n: *mut Leaf<K, V> = &mut unsafe (*node).data;
    n.set_parent(null, 0);
    n.set_len(0);
    unsafe (*node).edges = [Edge::<K, V, A> { bits: 0 }; CAPACITY + 1];
    return Edge::<K, V, A> { bits: node as usize };
}

pub(module) fn free_edge<K, V, A: Allocator>(alloc: &mut A, e: Edge<K, V, A>)
    requires edge_ok::<K, V, A>(e.bits)
{
    let b = e.bits;
    if b != 0 {
        unsafe alloc.dealloc(edge_node::<K, V>(b), node_size::<K, V, A>(b), alignof(Internal<K, V, A>));
    }
}

/// Endpoint bound for a key range passed to `BTreeMap::range` or `BTreeSet::range`.
pub enum Bound<T> {
    /// Inclusive bound containing the endpoint value.
    Included(T),
    /// Exclusive bound omitting the endpoint value.
    Excluded(T),
    /// Unbounded endpoint with no limit in this direction.
    Unbounded,
}

pub(module) spec fn sorted_kv<K: Ord, V>(s: Seq<(K, V)>) bool {
    return forall i in 1..s.len() { K::less(&s[i - 1].0, &s[i].0) };
}

@opaque
pub(module) spec fn dict_of<K: Ord, V>(s: Seq<(K, V)>) Dict<K, V>
    decreases s.len()
{
    if s.len() == 0 {
        return Dict::<K, V>::empty();
    }
    let n = s.len() - 1;
    return dict_of::<K, V>(s.take(n)).insert(s[n].0, s[n].1);
}

pub(module) lemma dict_def<K: Ord, V>(s: Seq<(K, V)>)
    ensures s.len() == 0 ==> dict_of::<K, V>(s) == Dict::<K, V>::empty()
    ensures s.len() > 0 ==> dict_of::<K, V>(s) == dict_of::<K, V>(s.take(s.len() - 1)).insert(
        s[s.len() - 1].0,
        s[s.len() - 1].1,
    )
{}

pub(module) lemma sorted_at<K: Ord, V>(s: Seq<(K, V)>, i: int, j: int)
    requires sorted_kv::<K, V>(s) && 0 <= i && i < j && j < s.len()
    ensures K::less(&s[i].0, &s[j].0) && !K::equiv(&s[i].0, &s[j].0)
    decreases j - i
{
    if j == i + 1 {
        K::less_irrefl(&s[i].0);
        if K::equiv(&s[i].0, &s[j].0) {
            K::less_equiv(&s[i].0, &s[j].0, &s[j].0);
            K::less_irrefl(&s[j].0);
        }
    } else {
        sorted_at::<K, V>(s, i, j - 1);
        K::less_trans(&s[i].0, &s[j - 1].0, &s[j].0);
        if K::equiv(&s[i].0, &s[j].0) {
            K::less_equiv(&s[i].0, &s[j].0, &s[j].0);
            K::less_irrefl(&s[j].0);
        }
    }
}

lemma sorted_take<K: Ord, V>(s: Seq<(K, V)>, n: int)
    requires sorted_kv::<K, V>(s) && 0 <= n && n <= s.len()
    ensures sorted_kv::<K, V>(s.take(n))
{
    assert forall i in 1..n { s.take(n)[i - 1] == s[i - 1] && s.take(n)[i] == s[i] } by {};
}

pub(module) lemma dict_at<K: Ord, V>(s: Seq<(K, V)>, i: int, k: K)
    requires sorted_kv::<K, V>(s) && 0 <= i && i < s.len() && K::equiv(&s[i].0, &k)
    ensures dict_of::<K, V>(s).has(k) && dict_of::<K, V>(s).get(k) == s[i].1
    decreases s.len()
{
    let n = s.len() - 1;
    let d0 = dict_of::<K, V>(s.take(n));
    dict_def::<K, V>(s);
    assert dict_of::<K, V>(s) == d0.insert(s[n].0, s[n].1) by {};
    if i == n {
        assert d0.insert(s[n].0, s[n].1).has(k) && d0.insert(s[n].0, s[n].1).get(k) == s[n].1 by {};
    }
    if i < n {
        sorted_take::<K, V>(s, n);
        assert s.take(n)[i] == s[i] by {};
        dict_at::<K, V>(s.take(n), i, k);
        sorted_at::<K, V>(s, i, n);
        if K::equiv(&s[n].0, &k) {
            K::equiv_sym(&s[n].0, &k);
            K::equiv_trans(&s[i].0, &k, &s[n].0);
        }
        assert d0.has(k) && d0.get(k) == s[i].1 by {};
        assert d0.insert(s[n].0, s[n].1).has(k) && d0.insert(s[n].0, s[n].1).get(k) == s[i].1 by {};
    }
}

pub(module) lemma dict_none<K: Ord, V>(s: Seq<(K, V)>, k: K)
    requires forall i in 0..s.len() { !K::equiv(&s[i].0, &k) }
    ensures !dict_of::<K, V>(s).has(k)
    decreases s.len()
{
    if s.len() != 0 {
        let n = s.len() - 1;
        assert forall i in 0..n { s.take(n)[i] == s[i] } by {};
        dict_none::<K, V>(s.take(n), k);
        let d0 = dict_of::<K, V>(s.take(n));
        dict_def::<K, V>(s);
        assert dict_of::<K, V>(s) == d0.insert(s[n].0, s[n].1) by {};
        assert !d0.insert(s[n].0, s[n].1).has(k) by {};
    } else {
        dict_def::<K, V>(s);
        assert dict_of::<K, V>(s) == Dict::<K, V>::empty() by {};
        assert !Dict::<K, V>::empty().has(k) by {};
    }
}

pub(module) spec fn gap_ok<K: Ord, V>(s: Seq<(K, V)>, p: int, k: K) bool {
    return 0 <= p && p <= s.len() && (p == 0 || K::less(&s[p - 1].0, &k)) && (p == s.len() || K::less(&k, &s[p].0));
}

pub(module) lemma sorted_del<K: Ord, V>(s: Seq<(K, V)>, p: int)
    requires sorted_kv::<K, V>(s) && 0 <= p && p < s.len()
    ensures sorted_kv::<K, V>(del::<(K, V)>(s, p)) && gap_ok::<K, V>(del::<(K, V)>(s, p), p, s[p].0)
{
    let t = del::<(K, V)>(s, p);
    del_at::<(K, V)>(s, p);
    let n = s.len();
    if p > 0 && p < n - 1 {
        sorted_at::<K, V>(s, p - 1, p + 1);
    }
    assert forall i in 1..t.len() { K::less(&t[i - 1].0, &t[i].0) } by {};
    if p > 0 {
        assert t[p - 1] == s[p - 1] by {};
    }
    if p < n - 1 {
        assert t[p] == s[p + 1] by {};
    }
}

pub(module) lemma dict_del<K: Ord, V>(s: Seq<(K, V)>, p: int)
    requires sorted_kv::<K, V>(s) && 0 <= p && p < s.len()
    ensures dict_of::<K, V>(del::<(K, V)>(s, p)) == dict_of::<K, V>(s).remove(s[p].0)
{
    let t = del::<(K, V)>(s, p);
    let k = s[p].0;
    let v = s[p].1;
    sorted_del::<K, V>(s, p);
    undel_kv::<K, V>(s, p, k, v);
    assert ins_kv::<K, V>(t, p, (k, v)) == s by {};
    dict_ins::<K, V>(t, p, k, v);
    gap_none::<K, V>(t, p, k);
    dict_none::<K, V>(t, k);
    let d = dict_of::<K, V>(t);
    assert d.insert(k, v).remove(k) == d by {};
}

spec fn ins_kv<K, V>(s: Seq<(K, V)>, p: int, x: (K, V)) Seq<(K, V)>
    requires 0 <= p && p <= s.len()
{
    return s.take(p).push(x).concat(s.skip(p));
}

@opaque
pub(module) spec fn gk_ins<K, V>(a: Seq<(K, V)>, b: Seq<(K, V)>, p: int, x: (K, V)) bool {
    return 0 <= p && p <= b.len() && a == ins_kv::<K, V>(b, p, x);
}

pub(module) lemma gk_ins_intro<K, V>(a: Seq<(K, V)>, b: Seq<(K, V)>, p: int, x: (K, V))
    requires 0 <= p && p <= b.len() && a == ins_kv::<K, V>(b, p, x)
    ensures gk_ins::<K, V>(a, b, p, x)
{}

pub(module) lemma ins_kv_end<K, V>(s: Seq<(K, V)>, x: (K, V))
    ensures ins_kv::<K, V>(s, s.len(), x) == s.push(x)
{
    assert s.take(s.len()) == s && s.skip(s.len()).len() == 0 by {};
}

pub(module) lemma gk_ins_elim<K, V>(a: Seq<(K, V)>, b: Seq<(K, V)>, p: int, x: (K, V))
    requires gk_ins::<K, V>(a, b, p, x)
    ensures 0 <= p && p <= b.len() && a == ins_kv::<K, V>(b, p, x)
{}

lemma sorted_ins<K: Ord, V>(s: Seq<(K, V)>, p: int, k: K, v: V)
    requires sorted_kv::<K, V>(s) && gap_ok::<K, V>(s, p, k)
    ensures sorted_kv::<K, V>(ins_kv::<K, V>(s, p, (k, v)))
{
    let t = ins_kv::<K, V>(s, p, (k, v));
    assert t.len() == s.len() + 1 by {};
    assert forall i in 0..p { t[i] == s[i] } by {};
    assert t[p] == (k, v) by {};
    assert forall i in p + 1..s.len() as int + 1 { t[i] == s[i - 1] } by {};
}

pub(module) lemma sorted_ins_kv<K: Ord, V>(s: Seq<(K, V)>, p: int, x: (K, V))
    requires sorted_kv::<K, V>(s) && gap_ok::<K, V>(s, p, x.0)
    ensures sorted_kv::<K, V>(ins_kv::<K, V>(s, p, x))
{
    sorted_ins::<K, V>(s, p, x.0, x.1);
    assert (x.0, x.1) == x by {};
}

pub(module) lemma dict_ins_kv<K: Ord, V>(s: Seq<(K, V)>, p: int, x: (K, V))
    requires sorted_kv::<K, V>(s) && gap_ok::<K, V>(s, p, x.0)
    ensures dict_of::<K, V>(ins_kv::<K, V>(s, p, x)) == dict_of::<K, V>(s).insert(x.0, x.1)
{
    dict_ins::<K, V>(s, p, x.0, x.1);
    assert (x.0, x.1) == x by {};
}

pub(module) lemma dict_one<K: Ord, V>(x: (K, V))
    ensures dict_of::<K, V>(Seq::<(K, V)>::empty()) == Dict::<K, V>::empty()
    ensures dict_of::<K, V>(Seq::<(K, V)>::empty().push(x)) == Dict::<K, V>::empty().insert(x.0, x.1)
{
    let t = Seq::<(K, V)>::empty().push(x);
    assert t.len() == 1 && t.take(0) == Seq::<(K, V)>::empty() && t[0] == x by {};
    dict_def::<K, V>(t);
    dict_def::<K, V>(Seq::<(K, V)>::empty());
    assert dict_of::<K, V>(t) == dict_of::<K, V>(t.take(0)).insert(t[0].0, t[0].1) by {};
}

lemma dict_ins<K: Ord, V>(s: Seq<(K, V)>, p: int, k: K, v: V)
    requires sorted_kv::<K, V>(s) && gap_ok::<K, V>(s, p, k)
    ensures dict_of::<K, V>(ins_kv::<K, V>(s, p, (k, v))) == dict_of::<K, V>(s).insert(k, v)
    decreases s.len()
{
    let t = ins_kv::<K, V>(s, p, (k, v));
    let n = s.len();
    if p == n {
        assert t == s.push((k, v)) && t.take(n) == s by {};
        dict_def::<K, V>(t);
        assert dict_of::<K, V>(t) == dict_of::<K, V>(s).insert(k, v) by {};
    } else {
        let s0 = s.take(n - 1);
        sorted_take::<K, V>(s, n - 1);
        assert s0.len() == n - 1 && forall i in 0..n - 1 { s0[i] == s[i] } by {};
        assert gap_ok::<K, V>(s0, p, k) by {
            if p < n - 1 {
                sorted_at::<K, V>(s, p, n - 1);
            }
        };
        dict_ins::<K, V>(s0, p, k, v);
        let t0 = ins_kv::<K, V>(s0, p, (k, v));
        assert t.len() == n + 1 && t.take(n) == t0 && t[n] == s[n - 1] by {};
        dict_def::<K, V>(t);
        dict_def::<K, V>(s);
        assert dict_of::<K, V>(t) == dict_of::<K, V>(t0).insert(s[n - 1].0, s[n - 1].1) by {};
        assert dict_of::<K, V>(s) == dict_of::<K, V>(s0).insert(s[n - 1].0, s[n - 1].1) by {};
        if p < n - 1 {
            sorted_at::<K, V>(s, p, n - 1);
            K::less_trans(&k, &s[p].0, &s[n - 1].0);
        }
        K::less_irrefl(&s[n - 1].0);
        if K::equiv(&k, &s[n - 1].0) {
            K::less_equiv(&k, &s[n - 1].0, &s[n - 1].0);
        }

        assert dict_of::<K, V>(s0).insert(k, v).insert(s[n - 1].0, s[n - 1].1) == dict_of::<K, V>(s0).insert(
            s[n - 1].0,
            s[n - 1].1,
        ).insert(k, v) by {};
    }
}

pub(module) lemma dict_set<K: Ord, V>(s: Seq<(K, V)>, i: int, v: V)
    requires sorted_kv::<K, V>(s) && 0 <= i && i < s.len()
    ensures dict_of::<K, V>(s.update(i, (s[i].0, v))) == dict_of::<K, V>(s).insert(s[i].0, v)
    decreases s.len()
{
    let n = s.len();
    let t = s.update(i, (s[i].0, v));
    let s0 = s.take(n - 1);

    assert t.len() == n && t.take(n - 1) == if i == n - 1 {
        s0
    } else {
        s0.update(i, (s[i].0, v))
    } by {};
    dict_def::<K, V>(s);
    dict_def::<K, V>(t);
    assert dict_of::<K, V>(s) == dict_of::<K, V>(s0).insert(s[n - 1].0, s[n - 1].1) by {};
    assert dict_of::<K, V>(t) == dict_of::<K, V>(t.take(n - 1)).insert(t[n - 1].0, t[n - 1].1) by {};
    if i == n - 1 {
        assert dict_of::<K, V>(s0).insert(s[i].0, v) == dict_of::<K, V>(s0).insert(s[i].0, s[i].1).insert(s[i].0, v) by {};
    } else {
        sorted_take::<K, V>(s, n - 1);
        assert s0[i] == s[i] by {};
        dict_set::<K, V>(s0, i, v);
        sorted_at::<K, V>(s, i, n - 1);

        assert dict_of::<K, V>(s0).insert(s[i].0, v).insert(s[n - 1].0, s[n - 1].1) == dict_of::<K, V>(s0).insert(
            s[n - 1].0,
            s[n - 1].1,
        ).insert(s[i].0, v) by {};
    }
}

pub(module) lemma dict_len<K: Ord, V>(s: Seq<(K, V)>)
    requires sorted_kv::<K, V>(s)
    ensures dict_of::<K, V>(s).len() == s.len()
    decreases s.len()
{
    let n = s.len();
    if n == 0 {
        dict_def::<K, V>(s);
        assert dict_of::<K, V>(s) == Dict::<K, V>::empty() && Dict::<K, V>::empty().len() == 0 by {};
    } else {
        let s0 = s.take(n - 1);
        sorted_take::<K, V>(s, n - 1);
        dict_len::<K, V>(s0);
        assert forall j in 0..n - 1 { s0[j] == s[j] } by {};
        assert forall j in 0..n - 1 { !K::equiv(&s0[j].0, &s[n - 1].0) } by {
            assert forall j in 0..n - 1 { !K::equiv(&s[j].0, &s[n - 1].0) } by {
                sorted_all::<K, V>(s, n - 1);
            };
        };
        dict_none::<K, V>(s0, s[n - 1].0);
        dict_def::<K, V>(s);
        assert dict_of::<K, V>(s) == dict_of::<K, V>(s0).insert(s[n - 1].0, s[n - 1].1) by {};
        assert dict_of::<K, V>(s0).insert(s[n - 1].0, s[n - 1].1).len() == dict_of::<K, V>(s0).len() + 1 by {};
    }
}

lemma sorted_all<K: Ord, V>(s: Seq<(K, V)>, j: int)
    requires sorted_kv::<K, V>(s) && 0 <= j && j < s.len()
    ensures forall i in 0..j { K::less(&s[i].0, &s[j].0) && !K::equiv(&s[i].0, &s[j].0) }
{
    let mut k: int = 0;
    while k < j
        invariant 0 <= k && k <= j && forall i in 0..k { K::less(&s[i].0, &s[j].0) && !K::equiv(&s[i].0, &s[j].0) }
        decreases j - k
    {
        sorted_at::<K, V>(s, k, j);
        k += 1;
    }
}

pub(module) lemma gap_none<K: Ord, V>(s: Seq<(K, V)>, p: int, k: K)
    requires sorted_kv::<K, V>(s) && gap_ok::<K, V>(s, p, k)
    ensures forall q in 0..s.len() { !K::equiv(&s[q].0, &k) }
{
    let n = s.len();
    let mut q: int = 0;
    while q < n
        invariant 0 <= q && q <= n && forall r in 0..q { !K::equiv(&s[r].0, &k) }
        decreases n - q
    {
        if q < p {
            if q < p - 1 {
                sorted_at::<K, V>(s, q, p - 1);
                K::less_trans(&s[q].0, &s[p - 1].0, &k);
            }
            K::less_irrefl(&k);
            if K::equiv(&s[q].0, &k) {
                K::less_equiv(&s[q].0, &k, &k);
            }
        } else {
            if q > p {
                sorted_at::<K, V>(s, p, q);
                K::less_trans(&k, &s[p].0, &s[q].0);
            }
            K::less_irrefl(&k);
            if K::equiv(&s[q].0, &k) {
                K::less_equiv(&s[q].0, &k, &k);
            }
        }
        q += 1;
    }
}

extend<K, V> Leaf<K, V> {
    pub(module) const fn first_leaf(self: *mut Leaf<K, V>, h: usize) *mut Leaf<K, V>
        ensures |r| r == first_at::<K, V>(self, h as int)
        panics if false
    {
        let mut n = self;
        for k in 0..h
            invariant first_at::<K, V>(n, h as int - k as int) == first_at::<K, V>(self, h as int)
        {
            n = n.edge(0);
        }
        return n;
    }

    pub(module) const fn last_leaf(self: *mut Leaf<K, V>, h: usize) *mut Leaf<K, V>
        requires last_path::<K, V>(self, h as int)
        ensures |r| r == last_at::<K, V>(self, h as int)
        panics if false
    {
        let mut n = self;
        for k in 0..h
            invariant last_at::<K, V>(n, h as int - k as int) == last_at::<K, V>(self, h as int) && last_path::<K, V>(
                n,
                h as int - k as int,
            )
        {
            n = n.edge(n.len());
        }
        return n;
    }

    @always_inline
    pub(module) const fn keys(self: *mut Leaf<K, V>) *mut K
        ensures |r| r == (&mut unsafe (*self).keys[0]) as *mut K
    {
        return &mut unsafe (*self).keys[0];
    }

    @always_inline
    pub(module) const fn vals(self: *mut Leaf<K, V>) *mut V
        ensures |r| r == (&mut unsafe (*self).vals[0]) as *mut V
    {
        return &mut unsafe (*self).vals[0];
    }

    @always_inline
    pub(module) const fn key_ref<'a>(self: *mut Leaf<K, V>, i: usize) &'a K {
        unsafe {
            let p = (&(*self).keys[0]) as *const K;
            return &p[i];
        }
    }

    @always_inline
    pub(module) const fn val_ref<'a>(self: *mut Leaf<K, V>, i: usize) &'a V {
        unsafe {
            let p = (&(*self).vals[0]) as *const V;
            return &p[i];
        }
    }

    @always_inline
    pub(module) const fn val_mut<'a>(self: *mut Leaf<K, V>, i: usize) &'a mut V {
        unsafe {
            let p = (&mut (*self).vals[0]) as *mut V;
            return &mut p[i];
        }
    }

    @always_inline
    pub(module) const fn len(self: *mut Leaf<K, V>) usize
        ensures |r| r == raw_len(self) as usize
    {
        return (unsafe (*self).len) as usize;
    }

    @always_inline
    pub(module) const fn parent(self: *mut Leaf<K, V>) *mut Leaf<K, V>
        ensures |r| r == raw_parent(self)
    {
        return unsafe (*self).parent;
    }

    @always_inline
    pub(module) const fn parent_idx(self: *mut Leaf<K, V>) usize
        ensures |r| r == raw_pidx(self) as usize
    {
        return (unsafe (*self).parent_idx) as usize;
    }

    @always_inline
    pub(module) const fn edge(self: *mut Leaf<K, V>, i: usize) *mut Leaf<K, V>
        ensures |r| r == node_at::<K, V>(slot_edges::<K, V>(self)[i as int].bits)
        panics if i > CAPACITY
    {
        return edge_node::<K, V>(unsafe (*(self as *mut Internal<K, V, Global>)).edges[i].bits);
    }

    @always_inline
    pub(module) const fn put_val(self: *mut Leaf<K, V>, idx: usize, value: V) V
        requires idx < CAPACITY
        ensures |r| r == old(slot_vals::<K, V>(self))[idx as int]
        ensures slot_vals::<K, V>(self) == old(slot_vals::<K, V>(self)).update(idx as int, value)
        ensures slot_keys::<K, V>(self) == old(slot_keys::<K, V>(self)) && slot_edges::<K, V>(self) == old(slot_edges::<
            K,
            V
        >(self))
        ensures raw_len(self) == old(raw_len(self)) && raw_parent(self) == old(raw_parent(self)) && raw_pidx(self) == old(raw_pidx(
            self,
        )) && raw_gi(self) == old(raw_gi(self))
    {
        let v = unsafe self.vals()[idx];
        unsafe self.vals()[idx] = value;
        return v;
    }

    @always_inline
    pub(module) const fn set_len(self: *mut Leaf<K, V>, n: usize)
        requires n <= CAPACITY
        ensures raw_len(self) as usize == n
        ensures slot_keys::<K, V>(self) == old(slot_keys::<K, V>(self))
        ensures slot_vals::<K, V>(self) == old(slot_vals::<K, V>(self))
        ensures raw_parent(self) == old(raw_parent(self)) && raw_pidx(self) == old(raw_pidx(self)) && raw_gi(self) == old(raw_gi(
            self,
        ))
        ensures slot_edges::<K, V>(self) == old(slot_edges::<K, V>(self))
    {
        unsafe (*self).len = n as u16;
    }

    @always_inline
    pub(module) const fn set_parent(self: *mut Leaf<K, V>, parent: *mut Leaf<K, V>, idx: usize)
        requires idx <= CAPACITY
        ensures raw_parent(self) == parent && raw_pidx(self) as usize == idx
        ensures raw_len(self) == old(raw_len(self)) && raw_gi(self) == old(raw_gi(self))
        ensures slot_keys::<K, V>(self) == old(slot_keys::<K, V>(self))
        ensures slot_vals::<K, V>(self) == old(slot_vals::<K, V>(self))
        ensures slot_edges::<K, V>(self) == old(slot_edges::<K, V>(self))
        panics if false
    {
        unsafe (*self).parent = parent;
        unsafe (*self).parent_idx = idx as u16;
    }

    @always_inline
    pub(module) const fn set_pidx(self: *mut Leaf<K, V>, idx: u16)
        ensures raw_pidx(self) == idx && raw_parent(self) == old(raw_parent(self))
        ensures raw_len(self) == old(raw_len(self)) && raw_gi(self) == old(raw_gi(self))
        ensures slot_keys::<K, V>(self) == old(slot_keys::<K, V>(self))
        ensures slot_vals::<K, V>(self) == old(slot_vals::<K, V>(self))
        ensures slot_edges::<K, V>(self) == old(slot_edges::<K, V>(self))
        panics if false
    {
        unsafe (*self).parent_idx = idx;
    }

    @always_inline
    pub(module) const fn shift_kvs(self: *mut Leaf<K, V>, di: usize, si: usize, n: usize)
        requires n <= CAPACITY && di <= CAPACITY - n && si <= CAPACITY - n
        ensures slot_keys::<K, V>(self) == moved(
            old(slot_keys::<K, V>(self)),
            di as int,
            old(slot_keys::<K, V>(self)),
            si as int,
            n as int,
        )
        ensures slot_vals::<K, V>(self) == moved(
            old(slot_vals::<K, V>(self)),
            di as int,
            old(slot_vals::<K, V>(self)),
            si as int,
            n as int,
        )
        ensures raw_len(self) == old(raw_len(self))
        ensures raw_parent(self) == old(raw_parent(self)) && raw_pidx(self) == old(raw_pidx(self)) && raw_gi(self) == old(raw_gi(
            self,
        ))
        ensures slot_edges::<K, V>(self) == old(slot_edges::<K, V>(self))
    {
        unsafe memmove(self.keys() + di, self.keys() + si, n * sizeof(K));
        unsafe memmove(self.vals() + di, self.vals() + si, n * sizeof(V));
    }

    pub(module) const fn copy_kvs<A: Allocator>(
        self: *mut Leaf<K, V>,
        di: usize,
        src: *mut Leaf<K, V>,
        si: usize,
        n: usize,
    )
        requires nheld::<K, V, A>(self, 0) && nheld::<K, V, A>(src, 0) || nheld::<K, V, A>(self, 1) && nheld::<K, V, A>(
            src,
            1,
        )
        requires self != src && n <= CAPACITY && di <= CAPACITY - n && si <= CAPACITY - n
        ensures slot_keys::<K, V>(self) == moved(
            old(slot_keys::<K, V>(self)),
            di as int,
            old(slot_keys::<K, V>(src)),
            si as int,
            n as int,
        )
        ensures slot_vals::<K, V>(self) == moved(
            old(slot_vals::<K, V>(self)),
            di as int,
            old(slot_vals::<K, V>(src)),
            si as int,
            n as int,
        )
        ensures slot_keys::<K, V>(src) == old(slot_keys::<K, V>(src)) && slot_vals::<K, V>(src) == old(slot_vals::<K, V>(
            src,
        ))
        ensures raw_len(self) == old(raw_len(self)) && raw_len(src) == old(raw_len(src))
        ensures raw_parent(self) == old(raw_parent(self)) && raw_pidx(self) == old(raw_pidx(self)) && raw_gi(self) == old(raw_gi(
            self,
        ))
        ensures raw_parent(src) == old(raw_parent(src)) && raw_pidx(src) == old(raw_pidx(src)) && raw_gi(src) == old(raw_gi(
            src,
        ))
        ensures old(nheld::<K, V, A>(self, 0)) ==> nheld::<K, V, A>(self, 0)
        ensures old(nheld::<K, V, A>(self, 1)) ==> nheld::<K, V, A>(self, 1)
        ensures old(nheld::<K, V, A>(src, 0)) ==> nheld::<K, V, A>(src, 0)
        ensures old(nheld::<K, V, A>(src, 1)) ==> nheld::<K, V, A>(src, 1)
        ensures nheld::<K, V, A>(self, 1) && nheld::<K, V, A>(src, 1) ==> slot_edges::<K, V>(self) == old(slot_edges::<
            K,
            V
        >(self))
        ensures nheld::<K, V, A>(self, 1) && nheld::<K, V, A>(src, 1) ==> slot_edges::<K, V>(src) == old(slot_edges::<
            K,
            V
        >(src))
    {
        unsafe memcpy(self.keys() + di, src.keys() + si, n * sizeof(K));
        unsafe memcpy(self.vals() + di, src.vals() + si, n * sizeof(V));
    }

    pub(module) const fn insert_fit_edge<A: Allocator>(
        self: *mut Leaf<K, V>,
        idx: usize,
        key: K,
        value: V,
        edge: Edge<K, V, A>,
    )
        requires nheld::<K, V, A>(self, 1)
        requires raw_len(self) as usize < CAPACITY && idx <= raw_len(self) as usize
        ensures nheld::<K, V, A>(self, 1)
        ensures node_keys::<K, V>(self) == old(node_keys::<K, V>(self)).take(idx as int).push(key).concat(
            old(node_keys::<K, V>(self)).skip(idx as int),
        )
        ensures node_vals::<K, V>(self) == old(node_vals::<K, V>(self)).take(idx as int).push(value).concat(
            old(node_vals::<K, V>(self)).skip(idx as int),
        )
        ensures node_kvs::<K, V>(self) == old(node_kvs::<K, V>(self)).take(idx as int).push((key, value)).concat(
            old(node_kvs::<K, V>(self)).skip(idx as int),
        )
        ensures slot_edges::<K, V>(self) == moved(
            old(slot_edges::<K, V>(self)),
            idx as int + 2,
            old(slot_edges::<K, V>(self)),
            idx as int + 1,
            old(raw_len(self)) as int - idx as int,
        ).update(idx as int + 1, Edge::<K, V, Global> { bits: old(edge.bits) })
        ensures raw_len(self) == old(raw_len(self)) + 1
        ensures raw_parent(self) == old(raw_parent(self)) && raw_pidx(self) == old(raw_pidx(self)) && raw_gi(self) == old(raw_gi(
            self,
        ))
        panics if false
    {
        let n = self.len();
        ghost let e0 = slot_edges::<K, V>(self);
        self.insert_fit::<A>(idx, key, value);
        move_edges::<K, V, A>(self, idx + 2, self, idx + 1, n - idx);
        ghost let e1 = slot_edges::<K, V>(self);
        put_edge::<K, V, A>(self, idx + 1, edge);
        if n > idx {
            assert e1 == moved(e0, idx as int + 2, e0, idx as int + 1, n as int - idx as int).update(
                idx as int + 1,
                Edge::<K, V, Global> { bits: 0 },
            ) by {};
            upd_twice::<Edge<K, V, Global>>(
                moved(e0, idx as int + 2, e0, idx as int + 1, n as int - idx as int),
                idx as int + 1,
                Edge::<K, V, Global> { bits: 0 },
                Edge::<K, V, Global> { bits: edge.bits },
            );
        } else {
            assert e1 == e0 by {};
            moved_none::<Edge<K, V, Global>>(e0, idx as int + 2, idx as int + 1);
        }
    }

    pub(module) const fn split<A: Allocator>(self: *mut Leaf<K, V>, right: *mut Leaf<K, V>, mid: usize, internal: bool) (
        K,
        V
    )
        requires nheld::<K, V, A>(self, kind_h(internal)) && nheld::<K, V, A>(right, kind_h(internal)) && self != right
        requires raw_len(self) as usize == CAPACITY && mid < CAPACITY
        ensures |r| r.0 == old(node_keys::<K, V>(self))[mid as int] && r.1 == old(node_vals::<K, V>(self))[mid as int]
        ensures node_keys::<K, V>(self) == old(node_keys::<K, V>(self)).take(mid as int)
        ensures node_vals::<K, V>(self) == old(node_vals::<K, V>(self)).take(mid as int)
        ensures node_keys::<K, V>(right) == old(node_keys::<K, V>(self)).skip(mid as int + 1)
        ensures node_vals::<K, V>(right) == old(node_vals::<K, V>(self)).skip(mid as int + 1)
        ensures raw_len(self) as usize == mid && raw_len(right) as usize == CAPACITY - mid - 1
        ensures internal ==> slot_edges::<K, V>(self).take(mid as int + 1) == old(slot_edges::<K, V>(self)).take(
            mid as int + 1,
        )
        ensures internal ==> slot_edges::<K, V>(right) == moved(
            old(slot_edges::<K, V>(right)),
            0,
            old(slot_edges::<K, V>(self)),
            mid as int + 1,
            CAPACITY as int - mid as int,
        )
        ensures nheld::<K, V, A>(self, kind_h(internal)) && nheld::<K, V, A>(right, kind_h(internal))
        ensures raw_parent(self) == old(raw_parent(self)) && raw_pidx(self) == old(raw_pidx(self)) && raw_gi(self) == old(raw_gi(
            self,
        ))
        ensures raw_parent(right) == old(raw_parent(right)) && raw_pidx(right) == old(raw_pidx(right)) && raw_gi(right) == old(raw_gi(
            right,
        ))
        panics if false
    {
        let n = self.len();
        let rn = n - mid - 1;
        ghost let k0 = slot_keys::<K, V>(self);
        ghost let v0 = slot_vals::<K, V>(self);
        ghost let rk0 = slot_keys::<K, V>(right);
        ghost let rv0 = slot_vals::<K, V>(right);
        right.copy_kvs::<A>(0, self, mid + 1, rn);
        let k = unsafe self.keys()[mid];
        let v = unsafe self.vals()[mid];
        self.set_len(mid);
        right.set_len(rn);
        moved_front::<K>(rk0, k0, mid as int + 1, rn as int);
        moved_front::<V>(rv0, v0, mid as int + 1, rn as int);
        take_skip::<K>(k0, mid as int + 1, n as int);
        take_skip::<V>(v0, mid as int + 1, n as int);
        if internal {
            move_edges::<K, V, A>(right, 0, self, mid + 1, rn + 1);
        }
        return (k, v);
    }

    pub(module) const fn remove_fit<A: Allocator>(self: *mut Leaf<K, V>, idx: usize) (K, V)
        requires nheld::<K, V, A>(self, 0) || nheld::<K, V, A>(self, 1)
        requires idx < raw_len(self) as usize && raw_len(self) as usize <= CAPACITY
        ensures old(nheld::<K, V, A>(self, 0)) ==> nheld::<K, V, A>(self, 0)
        ensures old(nheld::<K, V, A>(self, 1)) ==> nheld::<K, V, A>(self, 1) && slot_edges::<K, V>(self) == old(slot_edges::<
            K,
            V
        >(self))
        ensures |r| r.0 == old(slot_keys::<K, V>(self))[idx as int] && r.1 == old(slot_vals::<K, V>(self))[idx as int]
        ensures node_kvs::<K, V>(self) == del::<(K, V)>(old(node_kvs::<K, V>(self)), idx as int)
        ensures raw_len(self) as int == old(raw_len(self) as int) - 1
        ensures raw_parent(self) == old(raw_parent(self)) && raw_pidx(self) == old(raw_pidx(self)) && raw_gi(self) == old(raw_gi(
            self,
        ))
        panics if false
    {
        let n = self.len();
        ghost let k0 = slot_keys::<K, V>(self);
        ghost let v0 = slot_vals::<K, V>(self);
        let k = unsafe self.keys()[idx];
        let v = unsafe self.vals()[idx];
        self.shift_kvs(idx, idx + 1, n - idx - 1);
        self.set_len(n - 1);
        removed::<K>(k0, slot_keys::<K, V>(self), idx as int, n as int);
        removed::<V>(v0, slot_vals::<K, V>(self), idx as int, n as int);
        pairs_del::<K, V>(k0.take(n as int), v0.take(n as int), idx as int);
        return (k, v);
    }

    @always_inline
    pub(module) const fn move_kv<A: Allocator>(self: *mut Leaf<K, V>, di: usize, src: *mut Leaf<K, V>, si: usize)
        requires (nheld::<K, V, A>(self, 0) || nheld::<K, V, A>(self, 1)) && (nheld::<K, V, A>(src, 0) || nheld::<
            K,
            V,
            A
        >(src, 1))
        requires self != src && di < CAPACITY && si < CAPACITY
        ensures slot_keys::<K, V>(self) == old(slot_keys::<K, V>(self)).update(
            di as int,
            old(slot_keys::<K, V>(src))[si as int],
        )
        ensures slot_vals::<K, V>(self) == old(slot_vals::<K, V>(self)).update(
            di as int,
            old(slot_vals::<K, V>(src))[si as int],
        )
        ensures slot_keys::<K, V>(src) == old(slot_keys::<K, V>(src)) && slot_vals::<K, V>(src) == old(slot_vals::<K, V>(
            src,
        ))
        ensures raw_len(self) == old(raw_len(self)) && raw_parent(self) == old(raw_parent(self)) && raw_pidx(self) == old(raw_pidx(
            self,
        )) && raw_gi(self) == old(raw_gi(self))
        ensures raw_len(src) == old(raw_len(src)) && raw_parent(src) == old(raw_parent(src)) && raw_pidx(src) == old(raw_pidx(
            src,
        )) && raw_gi(src) == old(raw_gi(src))
        ensures old(nheld::<K, V, A>(self, 0)) ==> nheld::<K, V, A>(self, 0)
        ensures old(nheld::<K, V, A>(self, 1)) ==> nheld::<K, V, A>(self, 1) && slot_edges::<K, V>(self) == old(slot_edges::<
            K,
            V
        >(self))
        ensures old(nheld::<K, V, A>(src, 0)) ==> nheld::<K, V, A>(src, 0)
        ensures old(nheld::<K, V, A>(src, 1)) ==> nheld::<K, V, A>(src, 1) && slot_edges::<K, V>(src) == old(slot_edges::<
            K,
            V
        >(src))
        panics if false
    {
        unsafe self.keys()[di] = unsafe src.keys()[si];
        unsafe self.vals()[di] = unsafe src.vals()[si];
    }

    pub(module) const fn swap_kv<A: Allocator>(self: *mut Leaf<K, V>, di: usize, src: *mut Leaf<K, V>, si: usize)
        requires (nheld::<K, V, A>(self, 0) || nheld::<K, V, A>(self, 1)) && (nheld::<K, V, A>(src, 0) || nheld::<
            K,
            V,
            A
        >(src, 1))
        requires self != src && di < CAPACITY && si < CAPACITY
        ensures slot_keys::<K, V>(self) == old(slot_keys::<K, V>(self)).update(
            di as int,
            old(slot_keys::<K, V>(src))[si as int],
        )
        ensures slot_vals::<K, V>(self) == old(slot_vals::<K, V>(self)).update(
            di as int,
            old(slot_vals::<K, V>(src))[si as int],
        )
        ensures slot_keys::<K, V>(src) == old(slot_keys::<K, V>(src)).update(
            si as int,
            old(slot_keys::<K, V>(self))[di as int],
        )
        ensures slot_vals::<K, V>(src) == old(slot_vals::<K, V>(src)).update(
            si as int,
            old(slot_vals::<K, V>(self))[di as int],
        )
        ensures raw_len(self) == old(raw_len(self)) && raw_parent(self) == old(raw_parent(self)) && raw_pidx(self) == old(raw_pidx(
            self,
        )) && raw_gi(self) == old(raw_gi(self))
        ensures raw_len(src) == old(raw_len(src)) && raw_parent(src) == old(raw_parent(src)) && raw_pidx(src) == old(raw_pidx(
            src,
        )) && raw_gi(src) == old(raw_gi(src))
        ensures old(nheld::<K, V, A>(self, 0)) ==> nheld::<K, V, A>(self, 0)
        ensures old(nheld::<K, V, A>(self, 1)) ==> nheld::<K, V, A>(self, 1) && slot_edges::<K, V>(self) == old(slot_edges::<
            K,
            V
        >(self))
        ensures old(nheld::<K, V, A>(src, 0)) ==> nheld::<K, V, A>(src, 0)
        ensures old(nheld::<K, V, A>(src, 1)) ==> nheld::<K, V, A>(src, 1) && slot_edges::<K, V>(src) == old(slot_edges::<
            K,
            V
        >(src))
        panics if false
    {
        let k = unsafe self.keys()[di];
        let v = unsafe self.vals()[di];
        self.move_kv::<A>(di, src, si);
        unsafe src.keys()[si] = k;
        unsafe src.vals()[si] = v;
    }

    // Rotate `c` key-value entries clockwise from left sibling `l` through parent separator `self[kv]`
    // into the front of right sibling `r` (caller adjusts child edges separately when `l`/`r` are internal).
    // Precondition: `self`, `l`, `r` are distinct; `0 < c <= l.len` and `r.len + c <= CAPACITY`.
    pub(module) const fn steal_left_kv<A: Allocator>(
        self: *mut Leaf<K, V>,
        kv: usize,
        l: *mut Leaf<K, V>,
        r: *mut Leaf<K, V>,
        c: usize,
    )
        requires nheld::<K, V, A>(self, 1) && (nheld::<K, V, A>(l, 0) && nheld::<K, V, A>(r, 0) || nheld::<K, V, A>(
            l,
            1,
        ) && nheld::<K, V, A>(r, 1))
        requires self != l && self != r && l != r
        requires kv < raw_len(self) as usize && raw_len(self) as usize <= CAPACITY
        requires 0 < c && c <= raw_len(l) as usize && raw_len(l) as usize <= CAPACITY && raw_len(r) as usize + c <= CAPACITY
        ensures node_kvs::<K, V>(l) == old(node_kvs::<K, V>(l)).take(old(raw_len(l) as int) - c as int)
        ensures node_kvs::<K, V>(r) == old(node_kvs::<K, V>(l)).skip(old(raw_len(l) as int) - c as int + 1).push(
            old(node_kvs::<K, V>(self))[kv as int],
        ).concat(old(node_kvs::<K, V>(r)))
        ensures node_kvs::<K, V>(self) == old(node_kvs::<K, V>(self)).update(
            kv as int,
            old(node_kvs::<K, V>(l))[old(raw_len(l) as int) - c as int],
        )
        ensures raw_len(l) as int == old(raw_len(l) as int) - c as int && raw_len(r) as int == old(raw_len(r) as int) + c as int
        ensures raw_len(self) == old(raw_len(self)) && raw_parent(self) == old(raw_parent(self)) && raw_pidx(self) == old(raw_pidx(
            self,
        )) && raw_gi(self) == old(raw_gi(self))
        ensures raw_parent(l) == old(raw_parent(l)) && raw_pidx(l) == old(raw_pidx(l)) && raw_gi(l) == old(raw_gi(l))
        ensures raw_parent(r) == old(raw_parent(r)) && raw_pidx(r) == old(raw_pidx(r)) && raw_gi(r) == old(raw_gi(r))
        ensures nheld::<K, V, A>(self, 1) && slot_edges::<K, V>(self) == old(slot_edges::<K, V>(self))
        ensures old(nheld::<K, V, A>(l, 0)) ==> nheld::<K, V, A>(l, 0) && nheld::<K, V, A>(r, 0)
        ensures old(nheld::<K, V, A>(l, 1)) ==> nheld::<K, V, A>(l, 1) && nheld::<K, V, A>(r, 1) && slot_edges::<K, V>(
            l,
        ) == old(slot_edges::<K, V>(l)) && slot_edges::<K, V>(r) == old(slot_edges::<K, V>(r))
        panics if false
    {
        let ln = l.len();
        let rn = r.len();
        let pn = self.len();
        ghost let lk = node_kvs::<K, V>(l);
        ghost let rk = node_kvs::<K, V>(r);
        ghost let pk = node_kvs::<K, V>(self);
        kvs_slots::<K, V>(l, lk, ln as int);
        kvs_slots::<K, V>(r, rk, rn as int);
        kvs_slots::<K, V>(self, pk, pn as int);
        ghost let lks = slot_keys::<K, V>(l);
        ghost let lvs = slot_vals::<K, V>(l);
        ghost let rks = slot_keys::<K, V>(r);
        ghost let rvs = slot_vals::<K, V>(r);
        ghost let pks = slot_keys::<K, V>(self);
        ghost let pvs = slot_vals::<K, V>(self);
        r.shift_kvs(c, 0, rn);
        ghost let rk1 = slot_keys::<K, V>(r);
        ghost let rv1 = slot_vals::<K, V>(r);

        assert slot_keys::<K, V>(l) == lks && slot_vals::<K, V>(l) == lvs && slot_keys::<K, V>(self) == pks && slot_vals::<
            K,
            V
        >(self) == pvs by {};
        r.move_kv::<A>(c - 1, self, kv);
        ghost let rk2 = slot_keys::<K, V>(r);
        ghost let rv2 = slot_vals::<K, V>(r);

        assert slot_keys::<K, V>(l) == lks && slot_vals::<K, V>(l) == lvs && slot_keys::<K, V>(self) == pks && slot_vals::<
            K,
            V
        >(self) == pvs by {};
        r.copy_kvs::<A>(0, l, ln - c + 1, c - 1);
        ghost let rk3 = slot_keys::<K, V>(r);
        ghost let rv3 = slot_vals::<K, V>(r);

        assert slot_keys::<K, V>(l) == lks && slot_vals::<K, V>(l) == lvs && slot_keys::<K, V>(self) == pks && slot_vals::<
            K,
            V
        >(self) == pvs by {};
        self.move_kv::<A>(kv, l, ln - c);
        ghost let pk1 = slot_keys::<K, V>(self);
        ghost let pv1 = slot_vals::<K, V>(self);

        assert slot_keys::<K, V>(l) == lks && slot_vals::<K, V>(l) == lvs && slot_keys::<K, V>(r) == rk3 && slot_vals::<
            K,
            V
        >(r) == rv3 by {};
        l.set_len(ln - c);

        assert slot_keys::<K, V>(l) == lks && slot_vals::<K, V>(l) == lvs && slot_keys::<K, V>(r) == rk3 && slot_vals::<
            K,
            V
        >(r) == rv3 by {};
        assert slot_keys::<K, V>(self) == pk1 && slot_vals::<K, V>(self) == pv1 by {};
        r.set_len(rn + c);

        assert slot_keys::<K, V>(l) == lks && slot_vals::<K, V>(l) == lvs && slot_keys::<K, V>(r) == rk3 && slot_vals::<
            K,
            V
        >(r) == rv3 by {};
        assert slot_keys::<K, V>(self) == pk1 && slot_vals::<K, V>(self) == pv1 by {};
        sl_slots::<K>(rks, lks, rk1, rk2, rk3, pks[kv as int], ln as int, rn as int, c as int);
        sl_slots::<V>(rvs, lvs, rv1, rv2, rv3, pvs[kv as int], ln as int, rn as int, c as int);
        sl_pairs::<K, V>(lk, rk, pk[kv as int], lks, lvs, rks, rvs, rk3, rv3, ln as int, rn as int, c as int);
        kvs_is::<K, V>(r, rk3, rv3, rn as int + c as int);
        kvs_shrink::<K, V>(l, lk, lks, lvs, ln as int, ln as int - c as int);
        assert lks[ln as int - c as int] == lk[ln as int - c as int].0 && lvs[ln as int - c as int] == lk[ln as int - c as int].1 by {};
        kvs_upd::<K, V>(pk, pks, pvs, pk1, pv1, kv as int, lk[ln as int - c as int], pn as int);
        kvs_is::<K, V>(self, pk1, pv1, pn as int);
    }

    pub(module) const fn steal_right_in<A: Allocator>(
        self: *mut Leaf<K, V>,
        kv: usize,
        l: *mut Leaf<K, V>,
        r: *mut Leaf<K, V>,
        h: usize,
    )
        requires h >= 1 && nheld::<K, V, A>(self, h as int + 1) && nheld::<K, V, A>(l, h as int) && nheld::<K, V, A>(
            r,
            h as int,
        ) && self != l && self != r && l != r
        requires kv < raw_len(self) as usize && raw_len(self) as usize <= CAPACITY
        requires 0 < raw_len(r) as usize && raw_len(r) as usize <= CAPACITY && raw_len(l) as usize < CAPACITY
        ensures node_kvs::<K, V>(l) == old(node_kvs::<K, V>(l)).push(old(node_kvs::<K, V>(self))[kv as int])
        ensures node_kvs::<K, V>(r) == old(node_kvs::<K, V>(r)).skip(1)
        ensures node_kvs::<K, V>(self) == old(node_kvs::<K, V>(self)).update(kv as int, old(node_kvs::<K, V>(r))[0])
        ensures raw_len(l) as int == old(raw_len(l) as int) + 1 && raw_len(r) as int == old(raw_len(r) as int) - 1
        ensures raw_len(self) == old(raw_len(self)) && raw_parent(self) == old(raw_parent(self)) && raw_pidx(self) == old(raw_pidx(
            self,
        )) && raw_gi(self) == old(raw_gi(self))
        ensures raw_parent(l) == old(raw_parent(l)) && raw_pidx(l) == old(raw_pidx(l)) && raw_gi(l) == old(raw_gi(l))
        ensures raw_parent(r) == old(raw_parent(r)) && raw_pidx(r) == old(raw_pidx(r)) && raw_gi(r) == old(raw_gi(r))
        ensures nheld::<K, V, A>(self, h as int + 1) && nheld::<K, V, A>(l, h as int) && nheld::<K, V, A>(r, h as int) && slot_edges::<
            K,
            V
        >(self) == old(slot_edges::<K, V>(self))
        ensures bits_of::<K, V>(slot_edges::<K, V>(l), old(raw_len(l) as int) + 2) == old(bits_of::<K, V>(
            slot_edges::<K, V>(l),
            raw_len(l) as int + 1,
        )).push(old(bits_of::<K, V>(slot_edges::<K, V>(r), raw_len(r) as int + 1))[0])
        ensures bits_of::<K, V>(slot_edges::<K, V>(r), old(raw_len(r) as int)) == old(bits_of::<K, V>(
            slot_edges::<K, V>(r),
            raw_len(r) as int + 1,
        )).skip(1)
        panics if false
    {
        hb_int::<K, V, A>(h as int);
        hb_int::<K, V, A>(h as int + 1);
        assert nheld::<K, V, A>(self, 1) && nheld::<K, V, A>(l, 1) && nheld::<K, V, A>(r, 1) by {};
        let ln = l.len();
        let rn = r.len();
        ghost let es = slot_edges::<K, V>(self);
        bits_at::<K, V>(slot_edges::<K, V>(r), rn as int + 1);
        edges_right::<K, V, A>(l, r, ln + 1, rn);
        ghost let el = slot_edges::<K, V>(l);
        ghost let er = slot_edges::<K, V>(r);
        assert slot_edges::<K, V>(self) == es by {};
        self.steal_right_kv::<A>(kv, l, r);
        assert slot_edges::<K, V>(l) == el && slot_edges::<K, V>(r) == er && slot_edges::<K, V>(self) == es by {};
        assert nheld::<K, V, A>(self, h as int + 1) && nheld::<K, V, A>(l, h as int) && nheld::<K, V, A>(r, h as int) by {};
    }

    pub(module) const fn steal_left_in<A: Allocator>(
        self: *mut Leaf<K, V>,
        kv: usize,
        l: *mut Leaf<K, V>,
        r: *mut Leaf<K, V>,
        h: usize,
        c: usize,
    )
        requires h >= 1 && nheld::<K, V, A>(self, h as int + 1) && nheld::<K, V, A>(l, h as int) && nheld::<K, V, A>(
            r,
            h as int,
        ) && self != l && self != r && l != r
        requires kv < raw_len(self) as usize && raw_len(self) as usize <= CAPACITY
        requires 0 < c && c <= raw_len(l) as usize && raw_len(l) as usize <= CAPACITY && raw_len(r) as usize + c <= CAPACITY
        ensures node_kvs::<K, V>(l) == old(node_kvs::<K, V>(l)).take(old(raw_len(l) as int) - c as int)
        ensures node_kvs::<K, V>(r) == old(node_kvs::<K, V>(l)).skip(old(raw_len(l) as int) - c as int + 1).push(
            old(node_kvs::<K, V>(self))[kv as int],
        ).concat(old(node_kvs::<K, V>(r)))
        ensures node_kvs::<K, V>(self) == old(node_kvs::<K, V>(self)).update(
            kv as int,
            old(node_kvs::<K, V>(l))[old(raw_len(l) as int) - c as int],
        )
        ensures raw_len(l) as int == old(raw_len(l) as int) - c as int && raw_len(r) as int == old(raw_len(r) as int) + c as int
        ensures raw_len(self) == old(raw_len(self)) && raw_parent(self) == old(raw_parent(self)) && raw_pidx(self) == old(raw_pidx(
            self,
        )) && raw_gi(self) == old(raw_gi(self))
        ensures raw_parent(l) == old(raw_parent(l)) && raw_pidx(l) == old(raw_pidx(l)) && raw_gi(l) == old(raw_gi(l))
        ensures raw_parent(r) == old(raw_parent(r)) && raw_pidx(r) == old(raw_pidx(r)) && raw_gi(r) == old(raw_gi(r))
        ensures nheld::<K, V, A>(self, h as int + 1) && nheld::<K, V, A>(l, h as int) && nheld::<K, V, A>(r, h as int) && slot_edges::<
            K,
            V
        >(self) == old(slot_edges::<K, V>(self))
        ensures bits_of::<K, V>(slot_edges::<K, V>(l), old(raw_len(l) as int) + 1 - c as int) == old(bits_of::<K, V>(
            slot_edges::<K, V>(l),
            raw_len(l) as int + 1,
        )).take(old(raw_len(l) as int) + 1 - c as int)
        ensures bits_of::<K, V>(slot_edges::<K, V>(r), old(raw_len(r) as int) + 1 + c as int) == old(bits_of::<K, V>(
            slot_edges::<K, V>(l),
            raw_len(l) as int + 1,
        )).skip(old(raw_len(l) as int) + 1 - c as int).concat(
            old(bits_of::<K, V>(slot_edges::<K, V>(r), raw_len(r) as int + 1)),
        )
        panics if false
    {
        hb_int::<K, V, A>(h as int);
        hb_int::<K, V, A>(h as int + 1);
        assert nheld::<K, V, A>(self, 1) && nheld::<K, V, A>(l, 1) && nheld::<K, V, A>(r, 1) by {};
        let ln = l.len();
        let rn = r.len();
        ghost let es = slot_edges::<K, V>(self);
        self.steal_left_kv::<A>(kv, l, r, c);
        edges_left::<K, V, A>(l, r, ln, rn, c);
        assert slot_edges::<K, V>(self) == es by {};
        assert nheld::<K, V, A>(self, h as int + 1) && nheld::<K, V, A>(l, h as int) && nheld::<K, V, A>(r, h as int) by {};
    }

    pub(module) const fn steal_right_kv<A: Allocator>(
        self: *mut Leaf<K, V>,
        kv: usize,
        l: *mut Leaf<K, V>,
        r: *mut Leaf<K, V>,
    )
        requires nheld::<K, V, A>(self, 1) && (nheld::<K, V, A>(l, 0) && nheld::<K, V, A>(r, 0) || nheld::<K, V, A>(
            l,
            1,
        ) && nheld::<K, V, A>(r, 1))
        requires self != l && self != r && l != r
        requires kv < raw_len(self) as usize && raw_len(self) as usize <= CAPACITY
        requires 0 < raw_len(r) as usize && raw_len(r) as usize <= CAPACITY && raw_len(l) as usize < CAPACITY
        ensures node_kvs::<K, V>(l) == old(node_kvs::<K, V>(l)).push(old(node_kvs::<K, V>(self))[kv as int])
        ensures node_kvs::<K, V>(r) == old(node_kvs::<K, V>(r)).skip(1)
        ensures node_kvs::<K, V>(self) == old(node_kvs::<K, V>(self)).update(kv as int, old(node_kvs::<K, V>(r))[0])
        ensures raw_len(l) as int == old(raw_len(l) as int) + 1 && raw_len(r) as int == old(raw_len(r) as int) - 1
        ensures raw_len(self) == old(raw_len(self)) && raw_parent(self) == old(raw_parent(self)) && raw_pidx(self) == old(raw_pidx(
            self,
        )) && raw_gi(self) == old(raw_gi(self))
        ensures raw_parent(l) == old(raw_parent(l)) && raw_pidx(l) == old(raw_pidx(l)) && raw_gi(l) == old(raw_gi(l))
        ensures raw_parent(r) == old(raw_parent(r)) && raw_pidx(r) == old(raw_pidx(r)) && raw_gi(r) == old(raw_gi(r))
        ensures nheld::<K, V, A>(self, 1) && slot_edges::<K, V>(self) == old(slot_edges::<K, V>(self))
        ensures old(nheld::<K, V, A>(l, 0)) ==> nheld::<K, V, A>(l, 0) && nheld::<K, V, A>(r, 0)
        ensures old(nheld::<K, V, A>(l, 1)) ==> nheld::<K, V, A>(l, 1) && nheld::<K, V, A>(r, 1) && slot_edges::<K, V>(
            l,
        ) == old(slot_edges::<K, V>(l)) && slot_edges::<K, V>(r) == old(slot_edges::<K, V>(r))
        panics if false
    {
        let ln = l.len();
        let rn = r.len();
        let pn = self.len();
        ghost let lk = node_kvs::<K, V>(l);
        ghost let rk = node_kvs::<K, V>(r);
        ghost let pk = node_kvs::<K, V>(self);
        kvs_slots::<K, V>(l, lk, ln as int);
        kvs_slots::<K, V>(r, rk, rn as int);
        kvs_slots::<K, V>(self, pk, pn as int);
        ghost let lks = slot_keys::<K, V>(l);
        ghost let lvs = slot_vals::<K, V>(l);
        ghost let rks = slot_keys::<K, V>(r);
        ghost let rvs = slot_vals::<K, V>(r);
        ghost let pks = slot_keys::<K, V>(self);
        ghost let pvs = slot_vals::<K, V>(self);
        l.move_kv::<A>(ln, self, kv);
        ghost let lk1 = slot_keys::<K, V>(l);
        ghost let lv1 = slot_vals::<K, V>(l);

        assert slot_keys::<K, V>(r) == rks && slot_vals::<K, V>(r) == rvs && slot_keys::<K, V>(self) == pks && slot_vals::<
            K,
            V
        >(self) == pvs by {};
        self.move_kv::<A>(kv, r, 0);
        ghost let pk1 = slot_keys::<K, V>(self);
        ghost let pv1 = slot_vals::<K, V>(self);

        assert slot_keys::<K, V>(r) == rks && slot_vals::<K, V>(r) == rvs && slot_keys::<K, V>(l) == lk1 && slot_vals::<
            K,
            V
        >(l) == lv1 by {};
        r.shift_kvs(0, 1, rn - 1);
        ghost let rk1 = slot_keys::<K, V>(r);
        ghost let rv1 = slot_vals::<K, V>(r);

        assert slot_keys::<K, V>(self) == pk1 && slot_vals::<K, V>(self) == pv1 && slot_keys::<K, V>(l) == lk1 && slot_vals::<
            K,
            V
        >(l) == lv1 by {};
        l.set_len(ln + 1);

        assert slot_keys::<K, V>(self) == pk1 && slot_vals::<K, V>(self) == pv1 && slot_keys::<K, V>(r) == rk1 && slot_vals::<
            K,
            V
        >(r) == rv1 by {};
        r.set_len(rn - 1);

        assert slot_keys::<K, V>(self) == pk1 && slot_vals::<K, V>(self) == pv1 && slot_keys::<K, V>(l) == lk1 && slot_vals::<
            K,
            V
        >(l) == lv1 by {};
        assert pks[kv as int] == pk[kv as int].0 && pvs[kv as int] == pk[kv as int].1 by {};
        kvs_push::<K, V>(lk, lks, lvs, lk1, lv1, pk[kv as int], ln as int);
        kvs_is::<K, V>(l, lk1, lv1, ln as int + 1);
        kvs_down::<K, V>(rk, rks, rvs, rk1, rv1, 1, rn as int);
        kvs_is::<K, V>(r, rk1, rv1, rn as int - 1);
        assert rks[0] == rk[0].0 && rvs[0] == rk[0].1 by {};
        kvs_upd::<K, V>(pk, pks, pvs, pk1, pv1, kv as int, rk[0], pn as int);
        kvs_is::<K, V>(self, pk1, pv1, pn as int);
    }

    pub(module) const fn merge_kv<A: Allocator>(
        self: *mut Leaf<K, V>,
        kv: usize,
        l: *mut Leaf<K, V>,
        r: *mut Leaf<K, V>,
    )
        requires nheld::<K, V, A>(self, 1) && (nheld::<K, V, A>(l, 0) && nheld::<K, V, A>(r, 0) || nheld::<K, V, A>(
            l,
            1,
        ) && nheld::<K, V, A>(r, 1))
        requires self != l && self != r && l != r
        requires kv < raw_len(self) as usize && raw_len(self) as usize <= CAPACITY
        requires raw_len(l) as usize + 1 + raw_len(r) as usize <= CAPACITY
        ensures node_kvs::<K, V>(l) == old(node_kvs::<K, V>(l)).push(old(node_kvs::<K, V>(self))[kv as int]).concat(
            old(node_kvs::<K, V>(r)),
        )
        ensures node_kvs::<K, V>(self) == del::<(K, V)>(old(node_kvs::<K, V>(self)), kv as int)
        ensures raw_len(l) as int == old(raw_len(l) as int) + 1 + old(raw_len(r) as int)
        ensures raw_len(self) as int == old(raw_len(self) as int) - 1
        ensures raw_parent(self) == old(raw_parent(self)) && raw_pidx(self) == old(raw_pidx(self)) && raw_gi(self) == old(raw_gi(
            self,
        ))
        ensures raw_parent(l) == old(raw_parent(l)) && raw_pidx(l) == old(raw_pidx(l)) && raw_gi(l) == old(raw_gi(l))
        ensures raw_gi(r) == old(raw_gi(r))
        ensures nheld::<K, V, A>(self, 1) && slot_edges::<K, V>(self) == old(slot_edges::<K, V>(self))
        ensures old(nheld::<K, V, A>(l, 0)) ==> nheld::<K, V, A>(l, 0) && nheld::<K, V, A>(r, 0)
        ensures old(nheld::<K, V, A>(l, 1)) ==> nheld::<K, V, A>(l, 1) && nheld::<K, V, A>(r, 1) && slot_edges::<K, V>(
            l,
        ) == old(slot_edges::<K, V>(l)) && slot_edges::<K, V>(r) == old(slot_edges::<K, V>(r))
        panics if false
    {
        let ln = l.len();
        let rn = r.len();
        let pn = self.len();
        ghost let lk = node_kvs::<K, V>(l);
        ghost let rk = node_kvs::<K, V>(r);
        ghost let rg = raw_gi(r);
        ghost let pk = node_kvs::<K, V>(self);
        kvs_slots::<K, V>(l, lk, ln as int);
        kvs_slots::<K, V>(r, rk, rn as int);
        kvs_slots::<K, V>(self, pk, pn as int);
        kvs_is::<K, V>(self, slot_keys::<K, V>(self), slot_vals::<K, V>(self), pn as int);
        ghost let lks = slot_keys::<K, V>(l);
        ghost let lvs = slot_vals::<K, V>(l);
        ghost let rks = slot_keys::<K, V>(r);
        ghost let rvs = slot_vals::<K, V>(r);
        ghost let pks = slot_keys::<K, V>(self);
        ghost let pvs = slot_vals::<K, V>(self);
        l.move_kv::<A>(ln, self, kv);
        ghost let lk1 = slot_keys::<K, V>(l);
        ghost let lv1 = slot_vals::<K, V>(l);

        assert slot_keys::<K, V>(r) == rks && slot_vals::<K, V>(r) == rvs && slot_keys::<K, V>(self) == pks && slot_vals::<
            K,
            V
        >(self) == pvs && raw_gi(r) == rg by {};
        l.copy_kvs::<A>(ln + 1, r, 0, rn);
        ghost let lk2 = slot_keys::<K, V>(l);
        ghost let lv2 = slot_vals::<K, V>(l);
        assert slot_keys::<K, V>(self) == pks && slot_vals::<K, V>(self) == pvs && raw_gi(r) == rg by {};
        l.set_len(ln + 1 + rn);

        assert slot_keys::<K, V>(self) == pks && slot_vals::<K, V>(self) == pvs && slot_keys::<K, V>(l) == lk2 && slot_vals::<
            K,
            V
        >(l) == lv2 && raw_gi(r) == rg by {};
        self.shift_kvs(kv, kv + 1, pn - kv - 1);
        ghost let pk1 = slot_keys::<K, V>(self);
        ghost let pv1 = slot_vals::<K, V>(self);
        assert slot_keys::<K, V>(l) == lk2 && slot_vals::<K, V>(l) == lv2 && raw_gi(r) == rg by {};
        self.set_len(pn - 1);
        assert slot_keys::<K, V>(l) == lk2 && slot_vals::<K, V>(l) == lv2 && raw_gi(r) == rg by {};
        assert pks[kv as int] == pk[kv as int].0 && pvs[kv as int] == pk[kv as int].1 by {};
        kvs_cat::<K, V>(lk, pk[kv as int], rk, lks, lvs, rks, rvs, lk1, lv1, lk2, lv2, ln as int, rn as int);
        kvs_is::<K, V>(l, lk2, lv2, ln as int + 1 + rn as int);
        removed::<K>(pks, pk1, kv as int, pn as int);
        removed::<V>(pvs, pv1, kv as int, pn as int);
        pairs_del::<K, V>(pks.take(pn as int), pvs.take(pn as int), kv as int);
        kvs_is::<K, V>(self, pk1, pv1, pn as int - 1);
    }

    pub(module) const fn insert_fit<A: Allocator>(self: *mut Leaf<K, V>, idx: usize, key: K, value: V)
        requires nheld::<K, V, A>(self, 0) || nheld::<K, V, A>(self, 1)
        requires raw_len(self) as usize < CAPACITY && idx <= raw_len(self) as usize
        ensures old(nheld::<K, V, A>(self, 0)) ==> nheld::<K, V, A>(self, 0)
        ensures old(nheld::<K, V, A>(self, 1)) ==> nheld::<K, V, A>(self, 1) && slot_edges::<K, V>(self) == old(slot_edges::<
            K,
            V
        >(self))
        ensures node_keys::<K, V>(self) == old(node_keys::<K, V>(self)).take(idx as int).push(key).concat(
            old(node_keys::<K, V>(self)).skip(idx as int),
        )
        ensures node_vals::<K, V>(self) == old(node_vals::<K, V>(self)).take(idx as int).push(value).concat(
            old(node_vals::<K, V>(self)).skip(idx as int),
        )
        ensures node_kvs::<K, V>(self) == old(node_kvs::<K, V>(self)).take(idx as int).push((key, value)).concat(
            old(node_kvs::<K, V>(self)).skip(idx as int),
        )
        ensures raw_len(self) == old(raw_len(self)) + 1
        ensures raw_parent(self) == old(raw_parent(self)) && raw_pidx(self) == old(raw_pidx(self)) && raw_gi(self) == old(raw_gi(
            self,
        ))
    {
        pairs_ins::<K, V>(node_keys::<K, V>(self), node_vals::<K, V>(self), idx as int, key, value);
        let n = self.len();
        ghost let fr = (raw_parent(self), raw_pidx(self), raw_gi(self));
        ghost let k0 = slot_keys::<K, V>(self);
        ghost let v0 = slot_vals::<K, V>(self);
        self.shift_kvs(idx + 1, idx, n - idx);
        assert raw_parent(self) == fr.0 && raw_pidx(self) == fr.1 && raw_gi(self) == fr.2 by {};
        ghost let k1 = slot_keys::<K, V>(self);
        ghost let v1 = slot_vals::<K, V>(self);
        assert forall j in 0..idx as int { k1[j] == k0[j] && v1[j] == v0[j] } by {
            moved_below::<K>(k0, k1, idx as int, n as int);
            moved_below::<V>(v0, v1, idx as int, n as int);
        };
        assert forall j in idx as int + 1..n as int + 1 { k1[j] == k0[j - 1] && v1[j] == v0[j - 1] } by {
            moved_up::<K>(k0, k1, idx as int, n as int);
            moved_up::<V>(v0, v1, idx as int, n as int);
        };
        unsafe self.keys()[idx] = key;
        assert raw_parent(self) == fr.0 && raw_pidx(self) == fr.1 && raw_gi(self) == fr.2 by {};
        assert slot_keys::<K, V>(self) == k1.update(idx as int, key) by {};
        unsafe self.vals()[idx] = value;
        assert raw_parent(self) == fr.0 && raw_pidx(self) == fr.1 && raw_gi(self) == fr.2 by {};
        assert slot_keys::<K, V>(self) == k1.update(idx as int, key) by {};
        assert slot_vals::<K, V>(self) == v1.update(idx as int, value) by {};
        self.set_len(n + 1);
        assert raw_parent(self) == fr.0 && raw_pidx(self) == fr.1 && raw_gi(self) == fr.2 by {};

        assert node_keys::<K, V>(self) == k0.take(n as int).take(idx as int).push(key).concat(
            k0.take(n as int).skip(idx as int),
        ) by {
            inserted::<K>(k0, k1, idx as int, n as int, key);
        };

        assert node_vals::<K, V>(self) == v0.take(n as int).take(idx as int).push(value).concat(
            v0.take(n as int).skip(idx as int),
        ) by {
            inserted::<V>(v0, v1, idx as int, n as int, value);
        };
    }
}

pub(module) spec fn del<T>(s: Seq<T>, i: int) Seq<T>
    requires 0 <= i && i < s.len()
{
    return s.take(i).concat(s.skip(i + 1));
}

pub(module) lemma del_at<T>(s: Seq<T>, i: int)
    requires 0 <= i && i < s.len()
    ensures del::<T>(s, i).len() == s.len() - 1
    ensures forall q in 0..i { del::<T>(s, i)[q] == s[q] }
    ensures forall q in i..s.len() as int - 1 { del::<T>(s, i)[q] == s[q + 1] }
{}

pub(module) lemma del_ins<T>(s: Seq<T>, i: int, x: T)
    requires 0 <= i && i <= s.len()
    ensures s.take(i).push(x).concat(s.skip(i)).len() == s.len() + 1 && del::<T>(s.take(i).push(x).concat(s.skip(i)), i) == s
{}

pub(module) lemma undel_kv<K, V>(s: Seq<(K, V)>, i: int, key: K, value: V)
    requires 0 <= i && i < s.len() && s[i] == (key, value)
    ensures del(s, i).take(i).push((key, value)).concat(del(s, i).skip(i)) == s
{
    undel::<(K, V)>(s, i);
}

pub(module) lemma idx_eq<T>(a: Seq<T>, b: Seq<T>, i: int, x: T)
    requires a == b && 0 <= i && i < b.len() && b[i] == x
    ensures a[i] == x
{}

lemma undel<T>(s: Seq<T>, i: int)
    requires 0 <= i && i < s.len()
    ensures del(s, i).take(i).push(s[i]).concat(del(s, i).skip(i)) == s
{}

lemma hb_int<K, V, A: Allocator>(h: int)
    requires h > 0
    ensures height_bytes::<K, V, A>(h) == height_bytes::<K, V, A>(1)
{}
