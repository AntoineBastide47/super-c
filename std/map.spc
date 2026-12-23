// Map<K, V, A = Global, S = DefaultHash>: an open-addressing hash map (linear probing, backward-shift
// deletion), monomorphized per (K, V, allocator, hash builder). The key type must be `Hash + Eq`; `get`
// borrows the value (`Option<&V>`), `remove` moves it out (`Option<V>`). The three parallel arrays are
// obtained through allocator `A` (stored in the map; zero bytes when it is the zero-sized `Global`).
// Auto-`Free` (deep-frees keys and values at scope exit). Auto-imported (prelude). `new()` uses a
// default-constructed allocator and hash builder; pass a stateful arena or pool with `new_in`, a keyed
// builder with `with_hasher`, or pick a zero-sized allocator with a turbofish: `Map::<K, V, MyAlloc>::new()`.
//
// Hashing: the builder `S` turns a key into the 64-bit hash whose low bits pick the slot. The default,
// `DefaultHash`, feeds the key's `hash_into` to a `DefaultHasher`: deterministic, so the
// iteration order of a program is the same on every run, and unkeyed, so keys chosen to collide make
// probing linear in the map's size. A map whose keys come from untrusted input takes the keyed builder
// of `std::hash::keyed`.
//
// Complexity (n entries): insert, get, get_mut, contains_key, remove and entry are O(1) on average and
// O(n) in the worst case (colliding keys); the table doubles past a load factor of 3/4, so n inserts move
// O(n) entries in total. Iteration visits every slot: O(capacity). clear is O(capacity) and keeps the
// storage. One allocation per array per growth, none per entry.
//
// Invalidation: insert, entry (when the key is absent), reserve and remove may move entries: they end
// every borrow of the map, so no reference or iterator survives them (the borrow checker enforces it).
// Iteration order is slot order: deterministic for a given sequence of operations and hash builder, but
// not insertion order, and it changes when the table grows.
//
// Thread safety: no internal synchronization; a Map is Send / Sync when its parts are.

import std::spec::seq as *;
import std::spec::dict as *;

extern "C" {
    fn memset(dst: *mut void, value: i32, n: usize) *mut void;
}

// One round of `DefaultHasher`: word `v` into state `h`.
@always_inline
const fn hash_mix(h: u64, v: u64) u64 {
    let x = h ^ v;
    return (x ^ x >> 32).wrapping_mul(0x9E3779B97F4A7C15u64);
}

// The state `DefaultHasher::write` leaves from state `h` with `b[i..]` still to write: 8 bytes a round, a
// shorter last word with its byte count in the top byte.
spec fn absorb(h: u64, b: Seq<u8>, i: int) u64
    requires 0 <= i && i <= b.len()
    decreases b.len() - i
{
    return if i + 8 <= b.len() {
        absorb(hash_mix(h, le_word(b, i, 8)), b, i + 8)
    } else if i < b.len() {
        hash_mix(h, (b.len() - i) as u64 << 56 | le_word(b, i, b.len() - i))
    } else {
        h
    };
}

// `absorb` from the end: nothing left.
lemma absorb_end(h: u64, b: Seq<u8>)
    ensures absorb(h, b, b.len()) == h
{}

// `absorb` with 8 bytes left from `i` or more: one round, then the rest.
lemma absorb_round(h: u64, b: Seq<u8>, i: int)
    requires 0 <= i && i + 8 <= b.len()
    ensures absorb(h, b, i) == absorb(hash_mix(h, le_word(b, i, 8)), b, i + 8)
{}

// `absorb` with fewer than 8 bytes left from `i`: the last word, its byte count in the top byte.
lemma absorb_tail(h: u64, b: Seq<u8>, i: int)
    requires 0 <= i && i < b.len() && b.len() < i + 8
    ensures absorb(h, b, i) == hash_mix(h, (b.len() - i) as u64 << 56 | le_word(b, i, b.len() - i))
{}

/// The prelude's unkeyed, deterministic hasher. Each 64-bit word is xored into the state, the state's
/// high half is folded into its low half, and the result is spread by a multiply by 2^64 / phi; `finish`
/// folds once more. An integer key costs one fold and one multiply, and a caller that packs two ids into
/// one key still spreads both, because the low bits a table indexes by see the high half. Bytes go in
/// as little-endian words, 8 per round; a partial last word carries its byte count in its top byte, so
/// trailing zero bytes change the hash.
pub struct DefaultHasher {
    h: u64,
}

extend DefaultHasher {
    /// A hasher in its initial state.
    @always_inline
    pub const fn new() DefaultHasher {
        return DefaultHasher { h: 0 };
    }
}

extend DefaultHasher as Hasher {
    spec fn after(self: &DefaultHasher, bytes: Seq<u8>) DefaultHasher {
        return DefaultHasher { h: absorb(self.h, bytes, 0) };
    }

    @always_inline
    pub const fn write_u64(self: &mut DefaultHasher, v: u64) {
        le_word_u64(v);
        absorb_round(self.h, le_u64(v), 0);
        absorb_end(hash_mix(self.h, v), le_u64(v));
        self.h = hash_mix(self.h, v);
    }

    /// `write` of the one byte: a last word of one byte.
    @always_inline
    pub const fn write_u8(self: &mut DefaultHasher, v: u8) {
        le_word_u8(v);
        absorb_tail(self.h, Seq::<u8>::empty().push(v), 0);
        self.h = hash_mix(self.h, 1u64 << 56 | v as u64);
    }

    pub const fn write(self: &mut DefaultHasher, bytes: []u8) {
        let n = bytes.len;
        let h0 = self.h;
        let mut i: usize = 0;
        while i + 8 <= n
            invariant i <= n && n == bytes.len() && absorb(self.h, bytes.view(), i as int) == absorb(
                h0,
                bytes.view(),
                0,
            )
        {
            // Assembled from bytes, which C compilers turn into one unaligned load.
            let mut w: u64 = 0;
            for k in 0..8usize
                invariant w == le_word(bytes.view(), i as int, k as int)
            {
                w = w | bytes[i + k] as u64 << (8 * k) as u64;
            }
            self.h = hash_mix(self.h, w);
            i += 8;
        }
        if i < n {
            let mut w: u64 = 0;
            for k in 0..n - i
                invariant w == le_word(bytes.view(), i as int, k as int)
            {
                w = w | bytes[i + k] as u64 << (8 * k) as u64;
            }
            self.h = hash_mix(self.h, (n - i) as u64 << 56 | w);
        }
    }

    @always_inline
    pub const fn finish(self: &DefaultHasher) u64 {
        return self.h ^ self.h >> 32;
    }
}

/// The prelude's 64-bit hash of `value`: its `hash_into` through a fresh `DefaultHasher`. Deterministic
/// and unkeyed; equal values hash alike.
@always_inline
pub const fn hash<T: Hash>(value: &T) u64
    ensures |r| r == default_hashed(value.hash_chunks())
{
    let mut h = DefaultHasher::new();
    value.hash_into(&mut h);
    return h.finish();
}

/// The hash of a value whose `hash_into` writes `chunks`: what `hash` returns.
pub spec fn default_hashed(chunks: Seq<Seq<u8>>) u64 {
    let s = DefaultHasher::new();
    return after_all(&s, chunks).finish();
}

/// The unkeyed, deterministic hash builder: `hash(key)`. Zero bytes.
@derive(Copy)
pub struct DefaultHash {}

extend DefaultHash as BuildHasher {
    spec fn hashed(self: &DefaultHash, chunks: Seq<Seq<u8>>) u64 {
        return default_hashed(chunks);
    }

    @always_inline
    pub const fn hash_one<K: Hash>(self: &DefaultHash, key: &K) u64 {
        return hash(key);
    }
}

extend DefaultHash as Default {
    pub const fn default() DefaultHash {
        return DefaultHash {};
    }
}

/// Which entries `Map::retain_with` keeps. Passed by value, so the rule's call is direct.
pub(package) interface MapKeep<K, V>: Copy {
    fn keep(self: Self, key: &K, value: &mut V) bool;
}

// A caller's rule over the key and the value.
struct FnKeep<F> {
    pub f: F,
}

extend<K, V, F: fn(&K, &mut V) bool> FnKeep<F> as MapKeep<K, V> {
    @always_inline
    pub fn keep(self: FnKeep<F>, key: &K, value: &mut V) bool {
        return self.f(key, value);
    }
}

/// A caller's rule over the key alone (`Set::retain`).
pub(package) struct KeyKeep<F> {
    pub f: F,
}

extend<K, V, F: fn(&K) bool> KeyKeep<F> as MapKeep<K, V> {
    @always_inline
    pub fn keep(self: KeyKeep<F>, key: &K, value: &mut V) bool {
        return self.f(key);
    }
}

// Proofs over a table's slots: occupancy bytes `u` (0: empty), keys `k`, values `v`, `c` slots.

// The used slots among the first `n` of `u`.
@opaque
spec fn used_count(u: Seq<u8>, n: usize) int
    requires n as int <= u.len()
    decreases n
{
    return if n == 0 {
        0
    } else if u[(n - 1) as int] != 0 {
        used_count(u, n - 1) + 1
    } else {
        used_count(u, n - 1)
    };
}

// Slot `n - 1` used: one more than the first `n - 1` count.
lemma count_in(u: Seq<u8>, n: usize)
    requires n > 0 && n as int <= u.len() && u[(n - 1) as int] != 0
    ensures used_count(u, n) == used_count(u, n - 1) + 1
{}

// Slot `n - 1` empty: what the first `n - 1` count.
lemma count_out(u: Seq<u8>, n: usize)
    requires n > 0 && n as int <= u.len() && u[(n - 1) as int] == 0
    ensures used_count(u, n) == used_count(u, n - 1)
{}

// More slots count at least as many.
lemma count_mono(u: Seq<u8>, a: usize, b: usize)
    requires a <= b && b as int <= u.len()
    ensures used_count(u, a) <= used_count(u, b)
    decreases b
{
    if b > a {
        count_mono(u, a, b - 1);
    }
}

// None counted: no slot used.
lemma count_zero_all(u: Seq<u8>, n: usize)
    requires n as int <= u.len() && used_count(u, n) == 0
    ensures forall x in 0..n { u[x as int] == 0 }
    decreases n
{
    if n > 0 {
        count_bounds(u, n - 1);
        count_zero_all(u, n - 1);
    }
}

// No slots: none counted.
lemma count_none(u: Seq<u8>)
    ensures used_count(u, 0) == 0
{}

lemma count_bounds(u: Seq<u8>, n: usize)
    requires n as int <= u.len()
    ensures 0 <= used_count(u, n) && used_count(u, n) <= n as int
    decreases n
{
    if n > 0 {
        count_bounds(u, n - 1);
    }
}

// Occupancy that agrees below `n` counts alike.
lemma count_same(u: Seq<u8>, w: Seq<u8>, n: usize)
    requires n as int <= u.len() && n as int <= w.len() && forall x in 0..n { u[x as int] != 0 == (w[x as int] != 0) }
    ensures used_count(u, n) == used_count(w, n)
    decreases n
{
    if n > 0 {
        count_same(u, w, n - 1);
    }
}

// Setting slot `i` to `b` changes the count by its change of occupancy.
lemma count_upd(u: Seq<u8>, n: usize, i: usize, b: u8)
    requires i < n && n as int <= u.len()
    ensures used_count(u.update(i as int, b), n) == used_count(u, n) + if b != 0 {
        1
    } else {
        0
    } - if u[i as int] != 0 {
        1
    } else {
        0
    }
    decreases n
{
    let w = u.update(i as int, b);
    if n - 1 > i {
        count_upd(u, n - 1, i, b);
        assert w[(n - 1) as int] == u[(n - 1) as int] by {};
    } else {
        count_same(u, w, n - 1);
        assert w[i as int] == b by {};
    }
}

// No slot used: none counted.
lemma count_zero(u: Seq<u8>, n: usize)
    requires n as int <= u.len() && forall x in 0..n { u[x as int] == 0 }
    ensures used_count(u, n) == 0
    decreases n
{
    if n > 0 {
        count_zero(u, n - 1);
    }
}

// The slot `key` hashes to among `c` slots, a power of two.
spec fn home_s<K: Hash + Eq, S: BuildHasher>(h: &S, key: &K, c: usize) usize {
    return if c == 0 {
        0
    } else {
        h.hashed(key.hash_chunks()) as usize & c - 1
    };
}

// No two used slots hold equivalent keys.
@opaque
spec fn distinct_s<K: Eq>(u: Seq<u8>, k: Seq<K>, c: usize) bool {
    return c as int <= u.len() && c as int <= k.len() && forall i in 0..c { apart_row(u, k, c, i) };
}

// No used slot but `i` holds a key equivalent to slot `i`'s, if used.
@opaque
spec fn apart_row<K: Eq>(u: Seq<u8>, k: Seq<K>, c: usize, i: usize) bool {
    return c as int <= u.len() && c as int <= k.len() && i < c && forall j in 0..c {
        u[i as int] != 0 && u[j as int] != 0 && i != j ==> !K::equiv(&k[i as int], &k[j as int])
    };
}

// No used slot holds a key equivalent to `key`.
spec fn absent_s<K: Eq>(u: Seq<u8>, k: Seq<K>, c: usize, key: &K) bool
    requires c as int <= u.len() && c as int <= k.len()
{
    return forall x in 0..c { u[x as int] != 0 ==> !K::equiv(&k[x as int], key) };
}

// Every slot from the home of slot `j`'s key up to `j` is used.
spec fn chained_s<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize) bool
    requires j < c && c as int <= u.len() && c as int <= k.len()
{
    let a = home_s(h, &k[j as int], c);
    return forall x in 0..c { in_run(a, j, x) ==> u[x as int] != 0 };
}

// Every entry is reached from its key's home through used slots alone, so a probe from the home finds it
// before an empty slot.
@opaque
spec fn probed_s<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S) bool {
    return c as int <= u.len() && c as int <= k.len() && forall j in 0..c {
        u[j as int] != 0 ==> chained_s(u, k, c, h, j)
    };
}

// Every slot from `key`'s home up to `i` holds a key not equivalent to it.
spec fn misses_s<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, key: &K, i: usize) bool
    requires c as int <= u.len() && c as int <= k.len()
{
    let a = home_s(h, key, c);
    return forall x in 0..c { in_run(a, i, x) ==> u[x as int] != 0 && !K::equiv(&k[x as int], key) };
}

// The 7-bit hash tag stored in `used[i]` for an occupied slot: bit 7 is always set so a tag is never 0.
@always_inline
const fn tag_of(h: u64) u8
    ensures |r| r != 0
{
    return (h >> 57) as u8 | 0x80u8;
}

// The hash tag of `key` under `h`.
spec fn tag_s<K: Hash + Eq, S: BuildHasher>(h: &S, key: &K) u8 {
    return tag_of(h.hashed(key.hash_chunks()));
}

// Every used slot's control byte holds its key's hash tag.
@opaque
spec fn tagged_s<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S) bool {
    return c as int <= u.len() && c as int <= k.len() && forall j in 0..c {
        u[j as int] != 0 ==> u[j as int] == tag_s(h, &k[j as int])
    };
}

// A table with no used slot is tagged.
lemma tagged_none<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S)
    requires c as int <= u.len() && c as int <= k.len() && forall x in 0..c { u[x as int] == 0 }
    ensures tagged_s(u, k, c, h)
{}

// Placing `key` with its hash tag at slot `r` keeps the table tagged.
lemma tagged_place<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, key: K, r: usize, b: u8)
    requires tagged_s(u, k, c, h) && r < c && b == tag_s(h, &key)
    ensures tagged_s(u.update(r as int, b), k.update(r as int, key), c, h)
{}

// Emptying slot `j` keeps the table tagged.
lemma tagged_clear<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize)
    requires tagged_s(u, k, c, h) && j < c
    ensures tagged_s(u.update(j as int, 0), k, c, h)
{}

// A slot-for-slot copy of a tagged table with equivalent keys and identical tags is tagged.
lemma tagged_copy<K: Hash + Eq, S: BuildHasher>(us: Seq<u8>, ks: Seq<K>, uo: Seq<u8>, ko: Seq<K>, c: usize, h: &S)
    requires tagged_s(us, ks, c, h) && c as int <= uo.len() && c as int <= ko.len()
    requires forall y in 0..c { uo[y as int] == us[y as int] }
    requires forall y in 0..c { uo[y as int] != 0 ==> K::equiv(&ks[y as int], &ko[y as int]) }
    ensures tagged_s(uo, ko, c, h)
{
    for j in 0..c
        invariant forall y in 0..j { uo[y as int] != 0 ==> uo[y as int] == tag_s(h, &ko[y as int]) }
    {
        if uo[j as int] != 0 {
            K::hash_equiv(&ks[j as int], &ko[j as int]);
        }
    }
}

// A used slot whose tag differs from `key`'s cannot hold a key equivalent to `key`.
lemma tag_miss<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, key: &K, i: usize)
    requires tagged_s(u, k, c, h) && i < c && u[i as int] != 0 && u[i as int] != tag_s(h, key)
    ensures !K::equiv(&k[i as int], key)
{
    if K::equiv(&k[i as int], key) {
        K::hash_equiv(&k[i as int], key);
    }
}

// Masking `i + 1` by `c - 1` for power-of-two `c` equals `nx(i, c)`.
lemma pow2_next(i: usize, c: usize)
    requires c > 0 && (c & c - 1) == 0 && i < c
    ensures (i + 1 & c - 1) == nx(i, c)
{}

// A table with no used slot is distinct and probed.
lemma none_used<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S)
    requires c as int <= u.len() && c as int <= k.len() && forall x in 0..c { u[x as int] == 0 }
    ensures distinct_s(u, k, c) && probed_s(u, k, c, h)
{
    for i in 0..c
        invariant forall y in 0..i { apart_row(u, k, c, y) }
    {
        row_none(u, k, c, i);
    }
}

// A slot of a table with no used slot: its row.
lemma row_none<K: Eq>(u: Seq<u8>, k: Seq<K>, c: usize, i: usize)
    requires c as int <= u.len() && c as int <= k.len() && i < c && forall x in 0..c { u[x as int] == 0 }
    ensures apart_row(u, k, c, i)
{}

// Of three slots, the third lies in the run from the first to the second, the second in the run from the
// first to the third, or the two are one.
lemma run_cover(a: usize, b: usize, j: usize)
    ensures in_run(a, b, j) || in_run(a, j, b) || b == j
{}

// A probe that ends at an empty slot after missing `key` all the way from its home: no used slot holds a key
// equivalent to `key`, as every entry lies on a run of used slots from its home.
lemma absent_of<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, key: &K, r: usize)
    requires probed_s(u, k, c, h) && r < c && u[r as int] == 0 && misses_s(u, k, c, h, key, r)
    ensures absent_s(u, k, c, key)
{
    for j in 0..c
        invariant forall y in 0..j { u[y as int] != 0 ==> !K::equiv(&k[y as int], key) }
    {
        absent_at(u, k, c, h, key, r, j);
    }
}

// `absent_of` at slot `j`.
lemma absent_at<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, key: &K, r: usize, j: usize)
    requires probed_s(u, k, c, h) && r < c && j < c && u[r as int] == 0 && misses_s(u, k, c, h, key, r)
    ensures u[j as int] != 0 ==> !K::equiv(&k[j as int], key)
{
    if u[j as int] != 0 && K::equiv(&k[j as int], key) {
        K::hash_equiv(&k[j as int], key);
        let a = home_s(h, key, c);
        assert home_s(h, &k[j as int], c) == a by {};
        assert chained_s(u, k, c, h, j) by {};
        run_cover(a, r, j);
        if in_run(a, r, j) {
            assert !K::equiv(&k[j as int], key) by {};
        } else if in_run(a, j, r) {
            assert u[r as int] != 0 by {};
        }
    }
}

// An entry placed at empty slot `r` with nonzero tag `b` at the end of a probe that missed its key all the
// way from its home, and whose key no slot holds: the table stays distinct and probed.
lemma place<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, key: K, r: usize, b: u8)
    requires distinct_s(u, k, c) && probed_s(u, k, c, h) && r < c && u[r as int] == 0 && b != 0 && misses_s(
        u,
        k,
        c,
        h,
        &key,
        r,
    )
    requires absent_s(u, k, c, &key)
    ensures distinct_s(u.update(r as int, b), k.update(r as int, key), c) && probed_s(
        u.update(r as int, b),
        k.update(r as int, key),
        c,
        h,
    )
{
    place_probed(u, k, c, h, key, r, b);
    place_distinct(u, k, c, key, r, b);
}

// `place`: every chain.
lemma place_probed<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, key: K, r: usize, b: u8)
    requires probed_s(u, k, c, h) && r < c && u[r as int] == 0 && b != 0 && misses_s(u, k, c, h, &key, r)
    ensures probed_s(u.update(r as int, b), k.update(r as int, key), c, h)
{
    let u1 = u.update(r as int, b);
    let k1 = k.update(r as int, key);
    for j in 0..c
        invariant forall y in 0..j { u1[y as int] != 0 ==> chained_s(u1, k1, c, h, y) }
    {
        if j == r {
            chain_new(u, k, c, h, key, r, b);
        } else if u[j as int] != 0 {
            chain_of(u, k, c, h, j);
            chain_kept(u, k, c, h, key, r, j, b);
        }
    }
}

// `place`: every pair of keys.
lemma place_distinct<K: Eq>(u: Seq<u8>, k: Seq<K>, c: usize, key: K, r: usize, b: u8)
    requires distinct_s(u, k, c) && r < c && u[r as int] == 0 && b != 0 && absent_s(u, k, c, &key)
    ensures distinct_s(u.update(r as int, b), k.update(r as int, key), c)
{
    let u1 = u.update(r as int, b);
    let k1 = k.update(r as int, key);
    for i in 0..c
        invariant forall y in 0..i { apart_row(u1, k1, c, y) }
    {
        row_apart(u, k, c, key, r, i, b);
    }
}

// `place_distinct` at slot `i`: its key against every other.
lemma row_apart<K: Eq>(u: Seq<u8>, k: Seq<K>, c: usize, key: K, r: usize, i: usize, b: u8)
    requires distinct_s(u, k, c) && r < c && i < c && u[r as int] == 0 && b != 0 && absent_s(u, k, c, &key)
    ensures apart_row(u.update(r as int, b), k.update(r as int, key), c, i)
{
    let u1 = u.update(r as int, b);
    let k1 = k.update(r as int, key);
    if i != r {
        row_of(u, k, c, i);
    }
    for j in 0..c
        invariant forall y in 0..j {
            u1[i as int] != 0 && u1[y as int] != 0 && i != y ==> !K::equiv(&k1[i as int], &k1[y as int])
        }
    {
        pair_apart(u, k, c, key, r, i, j, b);
    }
}

// The chain of used slot `j` of a probed table.
lemma chain_of<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize)
    requires probed_s(u, k, c, h) && j < c && u[j as int] != 0
    ensures chained_s(u, k, c, h, j)
{}

// Filling slot `r` keeps the chain of another slot `j`.
lemma chain_kept<K: Hash + Eq, S: BuildHasher>(
    u: Seq<u8>,
    k: Seq<K>,
    c: usize,
    h: &S,
    key: K,
    r: usize,
    j: usize,
    b: u8,
)
    requires c as int <= u.len() && c as int <= k.len() && r < c && j < c && j != r && b != 0 && chained_s(
        u,
        k,
        c,
        h,
        j,
    )
    ensures chained_s(u.update(r as int, b), k.update(r as int, key), c, h, j)
{}

// A key placed at slot `r` after a probe that missed it all the way from its home: its chain.
lemma chain_new<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, key: K, r: usize, b: u8)
    requires c as int <= u.len() && c as int <= k.len() && r < c && b != 0 && misses_s(u, k, c, h, &key, r)
    ensures chained_s(u.update(r as int, b), k.update(r as int, key), c, h, r)
{}

// Placing an absent key at empty slot `r` keeps slots `i` and `j` apart.
lemma pair_apart<K: Eq>(u: Seq<u8>, k: Seq<K>, c: usize, key: K, r: usize, i: usize, j: usize, b: u8)
    requires distinct_s(u, k, c) && r < c && i < c && j < c && u[r as int] == 0 && b != 0 && absent_s(u, k, c, &key)
    requires i == r || apart_row(u, k, c, i)
    ensures u.update(r as int, b)[i as int] != 0 && u.update(r as int, b)[j as int] != 0 && i != j ==> !K::equiv(
        &k.update(r as int, key)[i as int],
        &k.update(r as int, key)[j as int],
    )
{
    if i == r && j != r && u[j as int] != 0 && K::equiv(&key, &k[j as int]) {
        K::equiv_sym(&key, &k[j as int]);
    }
}

// A clone: every slot of table `us`, `ks` copied to the same slot in `uo`, `ko`, each key equivalent to its
// source, preserves distinctness and probe chains.

// A slot-for-slot copy of a distinct table with equivalent keys is distinct.
lemma copy_distinct<K: Eq>(us: Seq<u8>, ks: Seq<K>, uo: Seq<u8>, ko: Seq<K>, c: usize)
    requires distinct_s(us, ks, c) && c as int <= uo.len() && c as int <= ko.len()
    requires forall y in 0..c { uo[y as int] != 0 == (us[y as int] != 0) }
    requires forall y in 0..c { uo[y as int] != 0 ==> K::equiv(&ks[y as int], &ko[y as int]) }
    ensures distinct_s(uo, ko, c)
{
    for i in 0..c
        invariant forall x in 0..i { apart_row(uo, ko, c, x) }
    {
        row_of(us, ks, c, i);
        copy_row(us, ks, uo, ko, c, i);
    }
}

// `copy_distinct` for slot `i`'s row.
lemma copy_row<K: Eq>(us: Seq<u8>, ks: Seq<K>, uo: Seq<u8>, ko: Seq<K>, c: usize, i: usize)
    requires apart_row(us, ks, c, i) && c as int <= uo.len() && c as int <= ko.len()
    requires forall y in 0..c { uo[y as int] != 0 == (us[y as int] != 0) }
    requires forall y in 0..c { uo[y as int] != 0 ==> K::equiv(&ks[y as int], &ko[y as int]) }
    ensures apart_row(uo, ko, c, i)
{
    for j in 0..c
        invariant forall x in 0..j {
            uo[i as int] != 0 && uo[x as int] != 0 && i != x ==> !K::equiv(&ko[i as int], &ko[x as int])
        }
    {
        if uo[i as int] != 0 && uo[j as int] != 0 && i != j && K::equiv(&ko[i as int], &ko[j as int]) {
            K::equiv_trans(&ks[i as int], &ko[i as int], &ko[j as int]);
            K::equiv_sym(&ks[j as int], &ko[j as int]);
            K::equiv_trans(&ks[i as int], &ko[j as int], &ks[j as int]);
        }
    }
}

// `copy_probed` for one slot `j`.
lemma copy_chain<K: Hash + Eq, S: BuildHasher>(
    us: Seq<u8>,
    ks: Seq<K>,
    uo: Seq<u8>,
    ko: Seq<K>,
    c: usize,
    h: &S,
    j: usize,
)
    requires j < c && c as int <= us.len() && c as int <= ks.len() && c as int <= uo.len() && c as int <= ko.len()
    requires chained_s(us, ks, c, h, j) && uo[j as int] != 0
    requires forall y in 0..c { uo[y as int] != 0 == (us[y as int] != 0) }
    requires K::equiv(&ks[j as int], &ko[j as int])
    ensures chained_s(uo, ko, c, h, j)
{
    K::hash_equiv(&ks[j as int], &ko[j as int]);
    let a = home_s(h, &ko[j as int], c);
    assert a == home_s(h, &ks[j as int], c) by {};
    assert forall x in 0..c { in_run(a, j, x) ==> uo[x as int] != 0 } by {};
}

// A slot-for-slot copy of a probed table with equivalent keys is probed.
lemma copy_probed<K: Hash + Eq, S: BuildHasher>(us: Seq<u8>, ks: Seq<K>, uo: Seq<u8>, ko: Seq<K>, c: usize, h: &S)
    requires probed_s(us, ks, c, h) && c as int <= uo.len() && c as int <= ko.len()
    requires forall y in 0..c { uo[y as int] != 0 == (us[y as int] != 0) }
    requires forall y in 0..c { uo[y as int] != 0 ==> K::equiv(&ks[y as int], &ko[y as int]) }
    ensures probed_s(uo, ko, c, h)
{
    for j in 0..c
        invariant forall y in 0..j { uo[y as int] != 0 ==> chained_s(uo, ko, c, h, y) }
    {
        if uo[j as int] != 0 {
            chain_of(us, ks, c, h, j);
            copy_chain(us, ks, uo, ko, c, h, j);
        }
    }
}

// Filling empty slot `x` of the copy with clones `key` and `val` of the source's: each used slot's key and value
// still kept by its clone.
lemma keep_take<K, V>(
    ks: Seq<K>,
    vs: Seq<V>,
    uo: Seq<u8>,
    ko: Seq<K>,
    vo: Seq<V>,
    c: usize,
    x: usize,
    b: u8,
    key: K,
    val: V,
)
    requires x < c && b != 0 && c as int <= ks.len() && c as int <= vs.len() && c as int <= uo.len() && c as int <= ko.len() && c as int <= vo.len()
    requires forall y in 0..c {
        uo[y as int] != 0 ==> clone_keeps(&ks[y as int], &ko[y as int]) && clone_keeps(&vs[y as int], &vo[y as int])
    }
    requires clone_keeps(&ks[x as int], &key) && clone_keeps(&vs[x as int], &val)
    ensures forall y in 0..c {
        uo.update(x as int, b)[y as int] != 0 ==> clone_keeps(&ks[y as int], &ko.update(x as int, key)[y as int]) && clone_keeps(
            &vs[y as int],
            &vo.update(x as int, val)[y as int],
        )
    }
{}

// The row of slot `i` of a distinct table.
lemma row_of<K: Eq>(u: Seq<u8>, k: Seq<K>, c: usize, i: usize)
    requires distinct_s(u, k, c) && i < c
    ensures apart_row(u, k, c, i)
{}

// Removal (`shift_out`): the gap a removed entry leaves moves forward along its run of used slots, each
// entry after it placed again at the first empty slot from its home.

// The slot after `x` among `c`.
spec fn nx(x: usize, c: usize) usize
    requires x < c
{
    return if x + 1 >= c {
        0
    } else {
        x + 1
    };
}

// The slots from `a` forward to `b` among `c`, `a` included and `b` not.
@opaque
spec fn dist(a: usize, b: usize, c: usize) int {
    return if a <= b {
        b as int - a as int
    } else {
        b as int + c as int - a as int
    };
}

// Fewer than all the slots.
lemma dist_bound(a: usize, b: usize, c: usize)
    requires a < c && b < c
    ensures 0 <= dist(a, b, c) && dist(a, b, c) < c as int
{}

// One slot nearer.
lemma dist_next(a: usize, b: usize, c: usize)
    requires a < c && b < c && a != b
    ensures dist(nx(a, c), b, c) == dist(a, b, c) - 1
{}

// The slots from `j` up to `p`, both included, are used.
@opaque
spec fn run_to(u: Seq<u8>, c: usize, j: usize, p: usize) bool
    requires c as int <= u.len() && p < c
{
    return u[p as int] != 0 && forall y in 0..c { in_run(j, p, y) ==> u[y as int] != 0 };
}

// The first slot of a run is used.
lemma run_first(u: Seq<u8>, c: usize, j: usize, p: usize)
    requires c as int <= u.len() && j < c && p < c && run_to(u, c, j, p)
    ensures u[j as int] != 0
{
    if p != j {
        assert in_run(j, p, j) by {};
    }
}

// A run with its first slot emptied: the run from the next slot.
lemma run_next(u: Seq<u8>, c: usize, j: usize, p: usize)
    requires c as int <= u.len() && j < c && p < c && p != j && run_to(u, c, j, p)
    ensures run_to(u.update(j as int, 0), c, nx(j, c), p)
{}

// A run with one more slot used stays one.
lemma run_more(u: Seq<u8>, c: usize, j: usize, p: usize, r: usize, b: u8)
    requires c as int <= u.len() && r < c && p < c && b != 0 && run_to(u, c, j, p)
    ensures run_to(u.update(r as int, b), c, j, p)
{}

// A used slot `p` whose chain passes slot `j`: the slots from `j` up to `p` are used.
lemma run_of_chain<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize, p: usize)
    requires c as int <= u.len() && c as int <= k.len() && j < c && p < c && u[p as int] != 0 && chained_s(
        u,
        k,
        c,
        h,
        p,
    )
    requires in_run(home_s(h, &k[p as int], c), p, j)
    ensures run_to(u, c, j, p)
{}

// Every used slot but those of the run of used slots from `j` (the entries not placed again yet) lies on
// its chain.
@opaque
spec fn pending_s<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize) bool {
    return c as int <= u.len() && c as int <= k.len() && forall p in 0..c {
        u[p as int] != 0 && !run_to(u, c, j, p) ==> chained_s(u, k, c, h, p)
    };
}

// No chain of a used slot from `j` up to empty slot `e` passes `e`.
@opaque
spec fn aside_s<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize, e: usize) bool {
    return c as int <= u.len() && c as int <= k.len() && forall p in 0..c {
        in_run(j, e, p) && u[p as int] != 0 ==> !in_run(home_s(h, &k[p as int], c), p, e)
    };
}

// The last empty slot below `n`; 0 if none.
@opaque
spec fn gap_below(u: Seq<u8>, n: usize) usize
    requires n as int <= u.len()
    decreases n
{
    return if n == 0 {
        0
    } else if u[(n - 1) as int] == 0 {
        n - 1
    } else {
        gap_below(u, n - 1)
    };
}

// Fewer used slots than slots: `gap_below` is an empty one.
lemma gap_of(u: Seq<u8>, n: usize)
    requires n as int <= u.len() && used_count(u, n) < n as int
    ensures gap_below(u, n) < n && u[gap_below(u, n) as int] == 0
    decreases n
{
    if u[(n - 1) as int] != 0 {
        count_in(u, n);
        gap_of(u, n - 1);
    }
}

// A probed table: every chain, none pending.
lemma pending_all<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize)
    requires probed_s(u, k, c, h)
    ensures pending_s(u, k, c, h, j)
{}

// No entry pending past an empty slot `j`: the table is probed.
lemma pending_none<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize)
    requires pending_s(u, k, c, h, j) && j < c && u[j as int] == 0
    ensures probed_s(u, k, c, h)
{
    for p in 0..c
        invariant forall y in 0..p { u[y as int] != 0 ==> chained_s(u, k, c, h, y) }
    {
        none_row(u, k, c, h, j, p);
    }
}

// `pending_none` at slot `p`.
lemma none_row<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize, p: usize)
    requires pending_s(u, k, c, h, j) && j < c && p < c && u[j as int] == 0
    ensures u[p as int] != 0 ==> chained_s(u, k, c, h, p)
{
    if run_to(u, c, j, p) {
        run_first(u, c, j, p);
    }
}

// Emptying used slot `j`, the first of the run of pending entries: the run starts after it.
lemma pending_clear<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize)
    requires pending_s(u, k, c, h, j) && j < c && u[j as int] != 0
    ensures pending_s(u.update(j as int, 0), k, c, h, nx(j, c))
{
    let w = u.update(j as int, 0);
    for p in 0..c
        invariant forall y in 0..p { w[y as int] != 0 && !run_to(w, c, nx(j, c), y) ==> chained_s(w, k, c, h, y) }
    {
        clear_row(u, k, c, h, j, p);
    }
}

// `pending_clear` at slot `p`.
lemma clear_row<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize, p: usize)
    requires c as int <= u.len() && c as int <= k.len() && j < c && p < c && u[j as int] != 0
    requires u[p as int] != 0 && !run_to(u, c, j, p) ==> chained_s(u, k, c, h, p)
    ensures u.update(j as int, 0)[p as int] != 0 && !run_to(u.update(j as int, 0), c, nx(j, c), p) ==> chained_s(
        u.update(j as int, 0),
        k,
        c,
        h,
        p,
    )
{
    let w = u.update(j as int, 0);
    if w[p as int] != 0 && !run_to(w, c, nx(j, c), p) {
        if run_to(u, c, j, p) {
            run_next(u, c, j, p);
        }
        if in_run(home_s(h, &k[p as int], c), p, j) {
            run_of_chain(u, k, c, h, j, p);
        }
        chain_clear(u, k, c, h, j, p);
    }
}

// Emptying slot `j`, which the chain of slot `p` does not pass: the chain stays.
lemma chain_clear<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize, p: usize)
    requires c as int <= u.len() && c as int <= k.len() && j < c && p < c && chained_s(u, k, c, h, p)
    requires !in_run(home_s(h, &k[p as int], c), p, j)
    ensures chained_s(u.update(j as int, 0), k, c, h, p)
{}

// An entry placed at empty slot `r` with nonzero tag `b` after a probe that missed its key from its home:
// no pending entry more.
lemma pending_place<K: Hash + Eq, S: BuildHasher>(
    u: Seq<u8>,
    k: Seq<K>,
    c: usize,
    h: &S,
    j: usize,
    key: K,
    r: usize,
    b: u8,
)
    requires pending_s(u, k, c, h, j) && r < c && u[r as int] == 0 && b != 0 && misses_s(u, k, c, h, &key, r)
    ensures pending_s(u.update(r as int, b), k.update(r as int, key), c, h, j)
{
    let u1 = u.update(r as int, b);
    let k1 = k.update(r as int, key);
    for p in 0..c
        invariant forall y in 0..p { u1[y as int] != 0 && !run_to(u1, c, j, y) ==> chained_s(u1, k1, c, h, y) }
    {
        place_row(u, k, c, h, j, key, r, p, b);
    }
}

// `pending_place` at slot `p`.
lemma place_row<K: Hash + Eq, S: BuildHasher>(
    u: Seq<u8>,
    k: Seq<K>,
    c: usize,
    h: &S,
    j: usize,
    key: K,
    r: usize,
    p: usize,
    b: u8,
)
    requires pending_s(u, k, c, h, j) && r < c && p < c && u[r as int] == 0 && b != 0 && misses_s(u, k, c, h, &key, r)
    ensures u.update(r as int, b)[p as int] != 0 && !run_to(u.update(r as int, b), c, j, p) ==> chained_s(
        u.update(r as int, b),
        k.update(r as int, key),
        c,
        h,
        p,
    )
{
    if p == r {
        chain_new(u, k, c, h, key, r, b);
    } else if u[p as int] != 0 && !run_to(u.update(r as int, b), c, j, p) {
        if run_to(u, c, j, p) {
            run_more(u, c, j, p, r, b);
        }
        assert chained_s(u, k, c, h, p) by {};
        chain_kept(u, k, c, h, key, r, p, b);
    }
}

// Emptying used slot `j`, not `e`: the chains of the used slots after it up to `e` still miss `e`.
lemma aside_clear<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize, e: usize)
    requires aside_s(u, k, c, h, j, e) && j < c && e < c && j != e
    ensures aside_s(u.update(j as int, 0), k, c, h, nx(j, c), e)
{}

// An entry placed at empty slot `r` other than `e` after a probe that missed its key from its home, `e`
// empty: its chain misses `e`.
lemma aside_place<K: Hash + Eq, S: BuildHasher>(
    u: Seq<u8>,
    k: Seq<K>,
    c: usize,
    h: &S,
    j: usize,
    e: usize,
    key: K,
    r: usize,
    b: u8,
)
    requires aside_s(u, k, c, h, j, e) && r < c && e < c && r != e && u[e as int] == 0 && b != 0 && misses_s(
        u,
        k,
        c,
        h,
        &key,
        r,
    )
    ensures aside_s(u.update(r as int, b), k.update(r as int, key), c, h, j, e)
{}

// `shift_one` at empty slot `e`, which no chain from `j` reaches: the entry of used slot `j` moved to slot
// `r`, found by a probe that missed its key from its home once `j` was empty. `e` stays empty, and no chain
// from the next slot reaches it.
lemma aside_step<K: Hash + Eq, S: BuildHasher>(
    u: Seq<u8>,
    k: Seq<K>,
    c: usize,
    h: &S,
    j: usize,
    e: usize,
    r: usize,
    b: u8,
)
    requires aside_s(u, k, c, h, j, e) && j < c && e < c && r < c && u[j as int] != 0 && u[e as int] == 0 && b != 0
    requires misses_s(u.update(j as int, 0), k, c, h, &k[j as int], r)
    ensures u.update(j as int, 0).update(r as int, b)[e as int] == 0
    ensures aside_s(u.update(j as int, 0).update(r as int, b), k.update(r as int, k[j as int]), c, h, nx(j, c), e)
{
    probe_not_gap(u, k, c, h, j, e, r);
    aside_clear(u, k, c, h, j, e);
    aside_place(u.update(j as int, 0), k, c, h, nx(j, c), e, k[j as int], r, b);
}

// The chains of a probed table miss empty slot `e`.
lemma aside_all<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize, e: usize)
    requires probed_s(u, k, c, h) && e < c && u[e as int] == 0
    ensures aside_s(u, k, c, h, j, e)
{
    for p in 0..c
        invariant forall y in 0..p { in_run(j, e, y) && u[y as int] != 0 ==> !in_run(home_s(h, &k[y as int], c), y, e) }
    {
        if u[p as int] != 0 {
            chain_of(u, k, c, h, p);
            aside_row(u, k, c, h, e, p);
        }
    }
}

// The chain of slot `p` misses empty slot `e`.
lemma aside_row<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, e: usize, p: usize)
    requires c as int <= u.len() && c as int <= k.len() && p < c && e < c && u[e as int] == 0 && chained_s(
        u,
        k,
        c,
        h,
        p,
    )
    ensures !in_run(home_s(h, &k[p as int], c), p, e)
{}

// Emptying slot `i` keeps a table's chains elsewhere off `e`.
lemma aside_keep<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize, e: usize, i: usize)
    requires aside_s(u, k, c, h, j, e) && i < c
    ensures aside_s(u.update(i as int, 0), k, c, h, j, e)
{}

// The probe from the home of the key of used slot `j`, its chains off empty slot `e`, ends before `e`
// once `j` is empty.
lemma probe_not_gap<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize, e: usize, r: usize)
    requires aside_s(u, k, c, h, j, e) && j < c && e < c && r < c && j != e && u[j as int] != 0
    requires misses_s(u.update(j as int, 0), k, c, h, &k[j as int], r)
    ensures r != e
{
    let a = home_s(h, &k[j as int], c);
    assert !in_run(a, j, e) by {};
    assert !in_run(a, r, j) by {};
    run_cover(a, r, j);
}

// A key no slot of a distinct table holds but used slot `j`: once `j` is empty, none.
lemma absent_once<K: Eq>(u: Seq<u8>, k: Seq<K>, c: usize, j: usize)
    requires distinct_s(u, k, c) && j < c && u[j as int] != 0
    ensures absent_s(u.update(j as int, 0), k, c, &k[j as int]) && distinct_s(u.update(j as int, 0), k, c)
{
    row_of(u, k, c, j);
    let w = u.update(j as int, 0);
    for x in 0..c
        invariant forall y in 0..x { w[y as int] != 0 ==> !K::equiv(&k[y as int], &k[j as int]) }
    {
        if x != j && u[x as int] != 0 {
            apart_at2(u, k, c, j, x);
        }
    }
    distinct_clear(u, k, c, j);
}

// Emptying a slot keeps a table distinct.
lemma distinct_clear<K: Eq>(u: Seq<u8>, k: Seq<K>, c: usize, j: usize)
    requires distinct_s(u, k, c) && j < c
    ensures distinct_s(u.update(j as int, 0), k, c)
{
    let w = u.update(j as int, 0);
    for i in 0..c
        invariant forall y in 0..i { apart_row(w, k, c, y) }
    {
        row_of(u, k, c, i);
        row_clear(u, k, c, j, i);
    }
}

// `distinct_clear` at row `i`.
lemma row_clear<K: Eq>(u: Seq<u8>, k: Seq<K>, c: usize, j: usize, i: usize)
    requires apart_row(u, k, c, i) && j < c
    ensures apart_row(u.update(j as int, 0), k, c, i)
{}

// Emptying used slot `j` of a distinct table: its key is no key of the entries.
lemma view_clear<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, c: usize, j: usize)
    requires distinct_s(u, k, c) && c as int <= v.len() && j < c && u[j as int] != 0
    ensures view_s(u.update(j as int, 0), k, v, c) == view_s(u, k, v, c).remove(k[j as int])
{
    row_of(u, k, c, j);
    view_clear_n(u, k, v, c, j, c);
}

// `view_clear` over the first `n` slots.
lemma view_clear_n<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, c: usize, j: usize, n: usize)
    requires apart_row(u, k, c, j) && c as int <= v.len() && j < c && u[j as int] != 0 && n <= c
    ensures j < n ==> view_s(u.update(j as int, 0), k, v, n) == view_s(u, k, v, n).remove(k[j as int])
    ensures j >= n ==> view_s(u.update(j as int, 0), k, v, n) == view_s(u, k, v, n)
    decreases n
{
    let w = u.update(j as int, 0);
    if n == 0 {
        view_zero(w, k, v);
        view_zero(u, k, v);
    } else {
        view_clear_n(u, k, v, c, j, n - 1);
        let d = view_s(u, k, v, n - 1);
        if n - 1 == j {
            view_out(w, k, v, n);
            view_in(u, k, v, n);
            not_before_row(u, k, v, c, j);
            assert !d.has(k[j as int]) by {};
            assert d.insert(k[j as int], v[j as int]).remove(k[j as int]) == d by {};
        } else if u[(n - 1) as int] == 0 {
            view_out(w, k, v, n);
            view_out(u, k, v, n);
        } else {
            view_in(w, k, v, n);
            view_in(u, k, v, n);
            if j < n - 1 {
                apart_at2(u, k, c, j, n - 1);

                assert d.remove(k[j as int]).insert(k[(n - 1) as int], v[(n - 1) as int]) == d.insert(
                    k[(n - 1) as int],
                    v[(n - 1) as int],
                ).remove(k[j as int]) by {};
            }
        }
    }
}

// A probe for a key no entry has ends at an empty slot `i`.
lemma empty_at<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, c: usize, i: usize, key: K)
    requires c as int <= u.len() && c as int <= k.len() && c as int <= v.len() && i < c && !view_s(u, k, v, c).has(key)
    requires u[i as int] != 0 && K::equiv(&k[i as int], &key) || u[i as int] == 0
    ensures u[i as int] == 0
{
    if u[i as int] != 0 {
        view_has(u, k, v, c, i, key);
    }
}

// The value of used slot `j` of a distinct table is its key's.
lemma view_at<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, c: usize, j: usize)
    requires distinct_s(u, k, c) && c as int <= v.len() && j < c && u[j as int] != 0
    ensures view_s(u, k, v, c).has(k[j as int]) && view_s(u, k, v, c).get(k[j as int]) == v[j as int]
{
    let d = view_s(u, k, v, c);
    view_set(u, k, v, c, j, v[j as int]);
    assert v.update(j as int, v[j as int]) == v by {};
    assert d.insert(k[j as int], v[j as int]).has(k[j as int]) by {};
    assert d.insert(k[j as int], v[j as int]).get(k[j as int]) == v[j as int] by {};
}

// The view of a distinct table holds a key equivalent to the key of each slot `w` marks (used in the table),
// with that slot's value.
lemma copied_view<K: Eq, V>(u: Seq<u8>, ks: Seq<K>, ko: Seq<K>, vs: Seq<V>, c: usize, w: Seq<u8>)
    requires distinct_s(u, ks, c) && c as int <= vs.len() && c as int <= ko.len() && c as int <= w.len()
    requires forall j in 0..c { w[j as int] != 0 ==> u[j as int] != 0 && K::equiv(&ks[j as int], &ko[j as int]) }
    ensures forall j in 0..c {
        w[j as int] != 0 ==> view_s(u, ks, vs, c).has(ko[j as int]) && view_s(u, ks, vs, c).get(ko[j as int]) == vs[j as int]
    }
{
    for j in 0..c
        invariant forall z in 0..j {
            w[z as int] != 0 ==> view_s(u, ks, vs, c).has(ko[z as int]) && view_s(u, ks, vs, c).get(ko[z as int]) == vs[z as int]
        }
    {
        if w[j as int] != 0 {
            view_at(u, ks, vs, c, j);
            read_equiv(view_s(u, ks, vs, c), ks[j as int], ko[j as int]);
        }
    }
}

// From slot `i`'s row, the key of used slot `i` is no key of the entries below `i`.
lemma not_before_row<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, c: usize, i: usize)
    requires apart_row(u, k, c, i) && c as int <= v.len() && i < c && u[i as int] != 0
    ensures !view_s(u, k, v, i).has(k[i as int])
{
    for x in 0..i
        invariant forall y in 0..x { u[y as int] != 0 ==> !K::equiv(&k[y as int], &k[i as int]) }
    {
        if u[x as int] != 0 {
            apart_at2(u, k, c, i, x);
        }
    }
    view_absent(u, k, v, i, k[i as int]);
}

// The entries of the first `n` slots.
@opaque
spec fn view_s<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, n: usize) Dict<K, V>
    requires n as int <= u.len() && n as int <= k.len() && n as int <= v.len()
    decreases n
{
    return if n == 0 {
        Dict::<K, V>::empty()
    } else if u[(n - 1) as int] != 0 {
        view_s(u, k, v, n - 1).insert(k[(n - 1) as int], v[(n - 1) as int])
    } else {
        view_s(u, k, v, n - 1)
    };
}

// A key no used slot below `n` holds an equivalent of is no key of their entries.
lemma view_absent<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, n: usize, key: K)
    requires n as int <= u.len() && n as int <= k.len() && n as int <= v.len()
    requires forall x in 0..n { u[x as int] != 0 ==> !K::equiv(&k[x as int], &key) }
    ensures !view_s(u, k, v, n).has(key)
    decreases n
{
    if n == 0 {
        assert view_s(u, k, v, 0) == Dict::<K, V>::empty() by {};
        assert !Dict::<K, V>::empty().has(key) by {};
    } else {
        view_absent(u, k, v, n - 1, key);
        if u[(n - 1) as int] != 0 {
            view_in(u, k, v, n);
            assert !view_s(u, k, v, n - 1).insert(k[(n - 1) as int], v[(n - 1) as int]).has(key) by {};
        } else {
            view_out(u, k, v, n);
        }
    }
}

// The entries of the first `n` slots, slot `n - 1` used: those of the first `n - 1` and its.
lemma view_in<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, n: usize)
    requires n > 0 && n as int <= u.len() && n as int <= k.len() && n as int <= v.len() && u[(n - 1) as int] != 0
    ensures view_s(u, k, v, n) == view_s(u, k, v, n - 1).insert(k[(n - 1) as int], v[(n - 1) as int])
{}

// The entries of the first `n` slots, slot `n - 1` empty: those of the first `n - 1`.
lemma view_out<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, n: usize)
    requires n > 0 && n as int <= u.len() && n as int <= k.len() && n as int <= v.len() && u[(n - 1) as int] == 0
    ensures view_s(u, k, v, n) == view_s(u, k, v, n - 1)
{}

// A key equivalent to the key of a used slot below `n` is a key of their entries.
lemma view_has<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, n: usize, x: usize, key: K)
    requires n as int <= u.len() && n as int <= k.len() && n as int <= v.len() && x < n && u[x as int] != 0
    requires K::equiv(&k[x as int], &key)
    ensures view_s(u, k, v, n).has(key)
    decreases n
{
    if n - 1 > x {
        view_has(u, k, v, n - 1, x, key);
        if u[(n - 1) as int] != 0 {
            view_in(u, k, v, n);
            assert view_s(u, k, v, n - 1).insert(k[(n - 1) as int], v[(n - 1) as int]).has(key) by {};
        } else {
            view_out(u, k, v, n);
        }
    } else {
        view_in(u, k, v, n);
        assert view_s(u, k, v, n - 1).insert(k[x as int], v[x as int]).has(key) by {};
    }
}

// No slots: no entry.
lemma view_zero<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>)
    ensures view_s(u, k, v, 0) == Dict::<K, V>::empty()
{}

// A new value at used slot `i` of a distinct table: its key maps to it.
lemma view_set<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, c: usize, i: usize, val: V)
    requires distinct_s(u, k, c) && c as int <= v.len() && i < c && u[i as int] != 0
    ensures view_s(u, k, v.update(i as int, val), c) == view_s(u, k, v, c).insert(k[i as int], val)
{
    row_of(u, k, c, i);
    view_set_n(u, k, v, c, i, val, c);
}

// `view_set` over the first `n` slots.
lemma view_set_n<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, c: usize, i: usize, val: V, n: usize)
    requires apart_row(u, k, c, i) && c as int <= v.len() && i < c && u[i as int] != 0 && n <= c
    ensures i < n ==> view_s(u, k, v.update(i as int, val), n) == view_s(u, k, v, n).insert(k[i as int], val)
    ensures i >= n ==> view_s(u, k, v.update(i as int, val), n) == view_s(u, k, v, n)
    decreases n
{
    let v1 = v.update(i as int, val);
    if n == 0 {
        view_zero(u, k, v1);
        view_zero(u, k, v);
    } else {
        view_set_n(u, k, v, c, i, val, n - 1);
        if u[(n - 1) as int] == 0 {
            view_out(u, k, v1, n);
            view_out(u, k, v, n);
        } else {
            view_in(u, k, v1, n);
            view_in(u, k, v, n);
            let d = view_s(u, k, v, n - 1);
            if n - 1 == i {
                assert d.insert(k[i as int], v[i as int]).insert(k[i as int], val) == d.insert(k[i as int], val) by {};
            } else if i < n - 1 {
                apart_at2(u, k, c, i, n - 1);

                assert d.insert(k[i as int], val).insert(k[(n - 1) as int], v[(n - 1) as int]) == d.insert(
                    k[(n - 1) as int],
                    v[(n - 1) as int],
                ).insert(k[i as int], val) by {};
            }
        }
    }
}

// Row `i` of a table at used slot `x` other than `i`: the keys are not equivalent, either way.
lemma apart_at2<K: Eq>(u: Seq<u8>, k: Seq<K>, c: usize, i: usize, x: usize)
    requires apart_row(u, k, c, i) && x < c && x != i && u[i as int] != 0 && u[x as int] != 0
    ensures !K::equiv(&k[x as int], &k[i as int]) && !K::equiv(&k[i as int], &k[x as int])
{
    if K::equiv(&k[x as int], &k[i as int]) {
        K::equiv_sym(&k[x as int], &k[i as int]);
    }
}

// No used slot: no entry.
lemma view_none<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, n: usize)
    requires n as int <= u.len() && n as int <= k.len() && n as int <= v.len() && forall x in 0..n { u[x as int] == 0 }
    ensures view_s(u, k, v, n) == Dict::<K, V>::empty()
    decreases n
{
    if n == 0 {
        assert view_s(u, k, v, 0) == Dict::<K, V>::empty() by {};
    } else {
        view_none(u, k, v, n - 1);
        view_out(u, k, v, n);
    }
}

// A key that is no key of the entries below `n`: no used slot below `n` holds an equivalent of it.
lemma absent_of_view<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, n: usize, key: K)
    requires n as int <= u.len() && n as int <= k.len() && n as int <= v.len() && !view_s(u, k, v, n).has(key)
    ensures forall x in 0..n { u[x as int] != 0 ==> !K::equiv(&k[x as int], &key) }
{
    for x in 0..n
        invariant forall y in 0..x { u[y as int] != 0 ==> !K::equiv(&k[y as int], &key) }
    {
        if u[x as int] != 0 && K::equiv(&k[x as int], &key) {
            view_has(u, k, v, n, x, key);
        }
    }
}

// Filling empty slot `r` with nonzero tag `b` and a key no used slot holds an equivalent of: the entries with
// that one more.
lemma view_place<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, n: usize, r: usize, b: u8, key: K, val: V)
    requires n as int <= u.len() && n as int <= k.len() && n as int <= v.len() && r as int < u.len() && r as int < k.len() && r as int < v.len()
    requires u[r as int] == 0 && b != 0 && forall x in 0..n { u[x as int] != 0 ==> !K::equiv(&k[x as int], &key) }
    ensures r < n ==> view_s(u.update(r as int, b), k.update(r as int, key), v.update(r as int, val), n) == view_s(
        u,
        k,
        v,
        n,
    ).insert(key, val)
    ensures r >= n ==> view_s(u.update(r as int, b), k.update(r as int, key), v.update(r as int, val), n) == view_s(
        u,
        k,
        v,
        n,
    )
    decreases n
{
    if n == 0 {
        assert view_s(u.update(r as int, b), k.update(r as int, key), v.update(r as int, val), 0) == Dict::<K, V>::empty() by {};
        assert view_s(u, k, v, 0) == Dict::<K, V>::empty() by {};
    } else {
        let u1 = u.update(r as int, b);
        let k1 = k.update(r as int, key);
        let v1 = v.update(r as int, val);
        view_place(u, k, v, n - 1, r, b, key, val);
        if n - 1 == r {
            view_in(u1, k1, v1, n);
            view_out(u, k, v, n);
        } else if u[(n - 1) as int] != 0 {
            view_in(u1, k1, v1, n);
            view_in(u, k, v, n);
            if r < n - 1 {
                let d = view_s(u, k, v, n - 1);

                assert d.insert(key, val).insert(k[(n - 1) as int], v[(n - 1) as int]) == d.insert(
                    k[(n - 1) as int],
                    v[(n - 1) as int],
                ).insert(key, val) by {};
            }
        } else {
            view_out(u1, k1, v1, n);
            view_out(u, k, v, n);
        }
    }
}

// Mirror bytes at `c..c+16` equal `0..16` for any non-empty table, allowing branchless 16-byte SIMD
// group loads from any slot `i < c`.
const GROUP_WIDTH: usize = 16;

@always_inline
const fn used_bytes(cap: usize) usize {
    return if cap == 0 {
        0
    } else {
        cap + GROUP_WIDTH
    };
}

// Tiered load-factor predicate: 3/4 while `cap < 64` (16 -> 11, 32 -> 23), 7/8 once `cap >= 64`
// (64 -> 55, 128 -> 111, ...), matching SwissTable density without hurting tiny tables.
spec fn fits_load_s(want: int, cap: int) bool {
    return cap >= 16 && if cap < 64 {
        want * 4 < cap * 3
    } else {
        want * 8 < cap * 7
    };
}

@always_inline
const fn fits_load(want: usize, cap: usize) bool
    requires cap <= ~(0 as usize) / 8 && want <= ~(0 as usize) / 8
    ensures |r| r == fits_load_s(want as int, cap as int)
{
    if cap < 16 {
        return false;
    }
    if cap < 64 {
        return want * 4 < cap * 3;
    }
    return want * 8 < cap * 7;
}

@opaque
spec fn mirrored_s(u: Seq<u8>, c: usize) bool {
    return c == 0 || c >= GROUP_WIDTH && u.len() >= c as int + GROUP_WIDTH as int && forall j in 0..GROUP_WIDTH {
        u[c as int + j as int] == u[j as int]
    };
}

// Control sequence after writing `b` to slot `i` and mirroring to `c + i` when `i < 16`.
spec fn used_upd(u: Seq<u8>, c: usize, i: usize, b: u8) Seq<u8>
    requires c >= GROUP_WIDTH && i < c && u.len() >= c as int + GROUP_WIDTH as int
{
    return if i < GROUP_WIDTH {
        u.update(i as int, b).update(c as int + i as int, b)
    } else {
        u.update(i as int, b)
    };
}

// An empty or all-zero control array satisfies `mirrored_s`.
lemma mirrored_zero(u: Seq<u8>, c: usize)
    requires c == 0 || c >= GROUP_WIDTH && c <= ~(0 as usize) - GROUP_WIDTH && u.len() >= c as int + GROUP_WIDTH as int && forall x in 0..c + GROUP_WIDTH {
        u[x as int] == 0
    }
    ensures mirrored_s(u, c)
{
    if c > 0 {
        for j in 0..GROUP_WIDTH
            invariant forall x in 0..j { u[c as int + x as int] == u[x as int] }
        {
            assert u[(c + j) as int] == 0 && u[j as int] == 0 by {};
        }
    }
}

// Writing slot `i` and its mirror byte preserves `mirrored_s`.
lemma mirrored_set(u: Seq<u8>, c: usize, i: usize, b: u8)
    requires c >= GROUP_WIDTH && i < c && mirrored_s(u, c)
    ensures mirrored_s(used_upd(u, c, i, b), c)
{}

// `used_upd` agrees with a single `update` on `0..c`.
lemma used_upd_prefix(u: Seq<u8>, c: usize, i: usize, b: u8)
    requires c >= GROUP_WIDTH && i < c && u.len() >= c as int + GROUP_WIDTH as int
    ensures used_upd(u, c, i, b).len() == u.len()
    ensures forall x in 0..c { used_upd(u, c, i, b)[x as int] == u.update(i as int, b)[x as int] }
{}

// Two consecutive `used_upd` writes agree with two `update` writes on `0..c`.
lemma used_upd2_prefix(u: Seq<u8>, c: usize, i: usize, b1: u8, j: usize, b2: u8)
    requires c >= GROUP_WIDTH && i < c && j < c && u.len() >= c as int + GROUP_WIDTH as int
    ensures forall x in 0..c {
        used_upd(used_upd(u, c, i, b1), c, j, b2)[x as int] == u.update(i as int, b1).update(j as int, b2)[x as int]
    }
{}

// Masking any index by `c - 1` for power-of-two `c` stays below `c`.
lemma pow2_mask_lt(x: usize, c: usize)
    requires c > 0 && (c & c - 1) == 0
    ensures (x & c - 1) < c
{}

// Wrapping `i + q` by `c - 1` for `i < c` and `q <= 16` equals either `i + q` or `i + q - c`.
lemma pow2_wrap(i: usize, q: usize, c: usize)
    requires c >= GROUP_WIDTH && c <= ~(0 as usize) - GROUP_WIDTH && (c & c - 1) == 0 && i < c && q <= GROUP_WIDTH
    ensures (i + q & c - 1) < c
    ensures (i + q & c - 1) == if i + q < c {
        i + q
    } else {
        i + q - c
    }
{}

// Advancing a wrapped slot by 1 matches incrementing `q`.
lemma pow2_wrap_step(i: usize, q: usize, c: usize)
    requires c >= GROUP_WIDTH && c <= ~(0 as usize) - GROUP_WIDTH && (c & c - 1) == 0 && i < c && q < GROUP_WIDTH
    ensures nx(i + q & c - 1, c) == (i + q + 1 & c - 1)
{
    pow2_wrap(i, q, c);
    pow2_wrap(i, q + 1, c);
}

// A mirrored control byte at `i + q` matches the wrapped slot `i + q & c - 1`.
lemma mirror_byte(u: Seq<u8>, c: usize, i: usize, q: usize)
    requires c >= GROUP_WIDTH && c <= ~(0 as usize) - GROUP_WIDTH && (c & c - 1) == 0 && mirrored_s(u, c) && i < c && q < GROUP_WIDTH
    ensures (i + q & c - 1) < c && u[(i + q & c - 1) as int] == u[(i + q) as int]
{
    pow2_wrap(i, q, c);
    if i + q >= c {
        let j = i + q - c;
        assert j < GROUP_WIDTH && c as int + j as int == (i + q) as int by {};
    }
}

// One bit below `off` is zero when `(m & (1 << off) - 1) == 0`.
lemma low_bit_zero(m: u64, off: usize, q: usize)
    requires off < 16 && q < off && (m & (1u64 << off as u64) - 1u64) == 0u64
    ensures (m >> q as u64 & 1u64) == 0u64
{}

// Bitvector facts for a 16-bit non-zero mask using `trailing_zeros`.
lemma ctz_u16_bound(m: u64)
    requires m != 0 && m <= 0xFFFFu64
    ensures m.trailing_zeros() < 16 && (m >> m.trailing_zeros() as u64 & 1u64) != 0u64
    ensures forall q in 0..m.trailing_zeros() { (m >> q as u64 & 1u64) == 0u64 }
{
    let off = m.trailing_zeros();
    if off >= 16 {
        assert m >> off as u64 == 0u64 by {};
    }
    for q in 0..off
        invariant forall x in 0..q { (m >> x as u64 & 1u64) == 0u64 }
    {
        low_bit_zero(m, off, q);
    }
}

// Clearing the lowest set bit preserves the 16-bit upper bound.
lemma lsb_clear_bound(m: u64)
    requires m != 0 && m <= 0xFFFFu64
    ensures (m & m - 1) <= 0xFFFFu64
{}

// One bit position of `clear_lsb_step`.
lemma clear_lsb_bit(eb0: u64, m: u64, off: usize, q: usize)
    requires m != 0 && m <= 0xFFFFu64 && (m & ~eb0) == 0u64 && off < 16 && q < 16
    requires (m >> off as u64 & 1u64) == 1u64 && (m & (1u64 << off as u64) - 1u64) == 0u64
    ensures ((eb0 & ~(m & m - 1)) >> q as u64 & 1u64) != 0u64 == (((eb0 & ~m) >> q as u64 & 1u64) != 0u64 || q == off)
{}

// Once `m == 0`, `eb0 & ~m` equals `eb0`.
lemma mask_all_cleared(eb0: u64, m: u64)
    requires m == 0u64
    ensures (eb0 & ~m) == eb0
{}

// Initially no bits are in `eb0 & ~eb0`.
lemma mask_init_empty(eb0: u64)
    ensures (eb0 & ~eb0) == 0u64
    ensures forall q in 0..16usize { ((eb0 & ~eb0) >> q as u64 & 1u64) == 0u64 }
{
    for q in 0..16usize
        invariant forall x in 0..q { ((eb0 & ~eb0) >> x as u64 & 1u64) == 0u64 }
    {
        assert ((eb0 & ~eb0) >> q as u64 & 1u64) == 0u64 by {};
    }
}

// Bitvector step for clearing the lowest set bit of a 16-bit submask `m` of `eb0`.
lemma clear_lsb_step(eb0: u64, m: u64)
    requires m != 0 && m <= 0xFFFFu64 && (m & ~eb0) == 0u64
    ensures m.trailing_zeros() < 16 && (eb0 >> m.trailing_zeros() as u64 & 1u64) != 0u64
    ensures (m & m - 1) <= 0xFFFFu64 && (m & m - 1 & ~eb0) == 0u64
    ensures forall q in 0..16usize {
        ((eb0 & ~(m & m - 1)) >> q as u64 & 1u64) != 0u64 == (((eb0 & ~m) >> q as u64 & 1u64) != 0u64 || q == m.trailing_zeros())
    }
{
    let off = m.trailing_zeros();
    ctz_u16_bound(m);
    assert (eb0 >> off as u64 & 1u64) != 0u64 by {};
    assert (m & m - 1) <= 0xFFFFu64 && (m & m - 1 & ~eb0) == 0u64 by {};
    for q in 0..16usize
        invariant forall x in 0..q {
            ((eb0 & ~(m & m - 1)) >> x as u64 & 1u64) != 0u64 == (((eb0 & ~m) >> x as u64 & 1u64) != 0u64 || x == off)
        }
    {
        clear_lsb_bit(eb0, m, off, q);
    }
}

// Bitvector bound for `leading_zeros` of a non-zero 16-bit mask.
lemma clz_u16_bound(nz: u64)
    requires nz != 0 && nz <= 0xFFFFu64
    ensures nz.leading_zeros() >= 48 && nz.leading_zeros() < 64
{
    let lz = nz.leading_zeros();
    if lz < 48 {
        assert nz >> (63 - lz) as u64 == 0u64 by {};
    }
}

// `x & 0xFFFF` is bounded by `0xFFFF` and matches `x` on bits `0..16`.
lemma mask16_bits(x: u64)
    ensures (x & 0xFFFFu64) <= 0xFFFFu64
    ensures forall q in 0..16usize { ((x & 0xFFFFu64) >> q as u64 & 1u64) == (x >> q as u64 & 1u64) }
{
    assert (x & 0xFFFFu64) <= 0xFFFFu64 by {};
    for q in 0..16usize
        invariant forall y in 0..q { ((x & 0xFFFFu64) >> y as u64 & 1u64) == (x >> y as u64 & 1u64) }
    {
        assert ((x & 0xFFFFu64) >> q as u64 & 1u64) == (x >> q as u64 & 1u64) by {};
    }
}

// A zero 16-bit mask has every bit in `0..16` clear.
lemma mask16_zero(x: u64)
    requires (x & 0xFFFFu64) == 0u64
    ensures forall q in 0..16usize { (x >> q as u64 & 1u64) == 0u64 }
{
    for q in 0..16usize
        invariant forall y in 0..q { (x >> y as u64 & 1u64) == 0u64 }
    {
        assert ((x & 0xFFFFu64) >> q as u64 & 1u64) == (x >> q as u64 & 1u64) by {};
    }
}

// Single-slot advancement of `misses_s`.
lemma misses_step<K: Hash + Eq, S: BuildHasher>(u: Seq<u8>, k: Seq<K>, c: usize, h: &S, key: &K, cur: usize)
    requires c > 0 && c as int <= u.len() && c as int <= k.len() && cur < c
    requires misses_s(u, k, c, h, key, cur) && u[cur as int] != 0 && !K::equiv(&k[cur as int], key)
    ensures misses_s(u, k, c, h, key, nx(cur, c))
{}

// Congruence step for `bits16_eq_lanes`.
lemma bit_lane_eq(bits: u64, u: Seq<u8>, i: usize, b: u8, q: usize, k: usize)
    requires q == k && i as int + k as int < u.len()
    requires (bits >> k as u64 & 1u64) != 0u64 == (u[i as int + k as int] == b)
    ensures (bits >> q as u64 & 1u64) != 0u64 == (u[i as int + q as int] == b)
{}

// Lift concrete 16-lane `Mask<16>::to_bits()` equalities of `load_unaligned(used + i).equal(splat(b))` to a `forall`.
lemma bits16_eq_lanes(bits: u64, u: Seq<u8>, i: usize, b: u8)
    requires i as int + 16 <= u.len()
    requires (bits >> 0u64 & 1u64) != 0u64 == (u[i as int] == b) && (bits >> 1u64 & 1u64) != 0u64 == (u[i as int + 1] == b)
    requires (bits >> 2u64 & 1u64) != 0u64 == (u[i as int + 2] == b) && (bits >> 3u64 & 1u64) != 0u64 == (u[i as int + 3] == b)
    requires (bits >> 4u64 & 1u64) != 0u64 == (u[i as int + 4] == b) && (bits >> 5u64 & 1u64) != 0u64 == (u[i as int + 5] == b)
    requires (bits >> 6u64 & 1u64) != 0u64 == (u[i as int + 6] == b) && (bits >> 7u64 & 1u64) != 0u64 == (u[i as int + 7] == b)
    requires (bits >> 8u64 & 1u64) != 0u64 == (u[i as int + 8] == b) && (bits >> 9u64 & 1u64) != 0u64 == (u[i as int + 9] == b)
    requires (bits >> 10u64 & 1u64) != 0u64 == (u[i as int + 10] == b) && (bits >> 11u64 & 1u64) != 0u64 == (u[i as int + 11] == b)
    requires (bits >> 12u64 & 1u64) != 0u64 == (u[i as int + 12] == b) && (bits >> 13u64 & 1u64) != 0u64 == (u[i as int + 13] == b)
    requires (bits >> 14u64 & 1u64) != 0u64 == (u[i as int + 14] == b) && (bits >> 15u64 & 1u64) != 0u64 == (u[i as int + 15] == b)
    ensures forall q in 0..16usize { (bits >> q as u64 & 1u64) != 0u64 == (u[i as int + q as int] == b) }
{
    for q in 0..16usize
        invariant forall x in 0..q { (bits >> x as u64 & 1u64) != 0u64 == (u[i as int + x as int] == b) }
    {
        if q == 0 {
            bit_lane_eq(bits, u, i, b, q, 0);
        } else if q == 1 {
            bit_lane_eq(bits, u, i, b, q, 1);
        } else if q == 2 {
            bit_lane_eq(bits, u, i, b, q, 2);
        } else if q == 3 {
            bit_lane_eq(bits, u, i, b, q, 3);
        } else if q == 4 {
            bit_lane_eq(bits, u, i, b, q, 4);
        } else if q == 5 {
            bit_lane_eq(bits, u, i, b, q, 5);
        } else if q == 6 {
            bit_lane_eq(bits, u, i, b, q, 6);
        } else if q == 7 {
            bit_lane_eq(bits, u, i, b, q, 7);
        } else if q == 8 {
            bit_lane_eq(bits, u, i, b, q, 8);
        } else if q == 9 {
            bit_lane_eq(bits, u, i, b, q, 9);
        } else if q == 10 {
            bit_lane_eq(bits, u, i, b, q, 10);
        } else if q == 11 {
            bit_lane_eq(bits, u, i, b, q, 11);
        } else if q == 12 {
            bit_lane_eq(bits, u, i, b, q, 12);
        } else if q == 13 {
            bit_lane_eq(bits, u, i, b, q, 13);
        } else if q == 14 {
            bit_lane_eq(bits, u, i, b, q, 14);
        } else {
            bit_lane_eq(bits, u, i, b, q, 15);
        }
    }
}

// Connect SIMD `eq`/`empty` group bitmasks to `probe_tag_group`'s postcondition.
lemma group_misses_facts<K: Eq>(
    u: Seq<u8>,
    k: Seq<K>,
    c: usize,
    tag: u8,
    key: &K,
    i: usize,
    len: usize,
    eb0: u64,
    zb: u64,
)
    requires c >= GROUP_WIDTH && c <= ~(0 as usize) - GROUP_WIDTH && (c & c - 1) == 0 && i < c && len <= GROUP_WIDTH
    requires c as int + GROUP_WIDTH as int <= u.len() && c as int <= k.len()
    requires forall q in 0..16usize { (eb0 >> q as u64 & 1u64) != 0u64 == (u[i as int + q as int] == tag) }
    requires forall q in 0..16usize { (zb >> q as u64 & 1u64) != 0u64 == (u[i as int + q as int] == 0u8) }
    requires forall q in 0..16usize { (eb0 >> q as u64 & 1u64) != 0u64 ==> !K::equiv(&k[(i + q & c - 1) as int], key) }
    requires forall q in 0..len { (zb >> q as u64 & 1u64) == 0u64 }
    ensures forall q in 0..len {
        u[i as int + q as int] != 0 && (u[i as int + q as int] == tag ==> !K::equiv(&k[(i + q & c - 1) as int], key))
    }
{}

// Connect SIMD `empty` group bitmask to `probe_empty_group`'s postcondition.
lemma group_nonempty_facts(u: Seq<u8>, c: usize, i: usize, len: usize, zb: u64)
    requires c >= GROUP_WIDTH && c <= ~(0 as usize) - GROUP_WIDTH && i < c && len <= GROUP_WIDTH
    requires c as int + GROUP_WIDTH as int <= u.len()
    requires forall q in 0..16usize { (zb >> q as u64 & 1u64) != 0u64 == (u[i as int + q as int] == 0u8) }
    requires forall q in 0..len { (zb >> q as u64 & 1u64) == 0u64 }
    ensures forall q in 0..len { u[i as int + q as int] != 0 }
{}

// Prefix-equality step for `slot_copy`.
lemma slot_copy_used(u0: Seq<u8>, u1: Seq<u8>, us: Seq<u8>, c: usize, i: usize, tag: u8)
    requires c as int <= u0.len() && c as int <= u1.len() && c as int <= us.len() && i < c && tag == us[i as int]
    requires forall y in 0..c {
        u0[y as int] == if y < i {
            us[y as int]
        } else {
            0u8
        }
    }
    requires forall y in 0..c { u1[y as int] == u0.update(i as int, tag)[y as int] }
    ensures forall y in 0..c {
        u1[y as int] == if y < i + 1 {
            us[y as int]
        } else {
            0u8
        }
    }
{}

// Two control arrays that agree on `0..n` produce identical `view_s`.
lemma view_ext<K: Eq, V>(u1: Seq<u8>, u2: Seq<u8>, k: Seq<K>, v: Seq<V>, n: usize)
    requires n as int <= u1.len() && n as int <= u2.len() && n as int <= k.len() && n as int <= v.len()
    requires forall x in 0..n { u1[x as int] == u2[x as int] }
    ensures view_s(u1, k, v, n) == view_s(u2, k, v, n)
    decreases n
{
    if n == 0 {
        view_zero(u1, k, v);
        view_zero(u2, k, v);
    } else {
        view_ext(u1, u2, k, v, n - 1);
        if u1[(n - 1) as int] != 0 {
            view_in(u1, k, v, n);
            view_in(u2, k, v, n);
        } else {
            view_out(u1, k, v, n);
            view_out(u2, k, v, n);
        }
    }
}

// Helper for `state_ext`: one row of `apart_row`.
lemma apart_row_ext<K: Eq>(u1: Seq<u8>, u2: Seq<u8>, k: Seq<K>, c: usize, i: usize)
    requires c as int <= u1.len() && c as int <= u2.len() && c as int <= k.len() && i < c
    requires forall x in 0..c { u1[x as int] == u2[x as int] }
    ensures apart_row(u1, k, c, i) == apart_row(u2, k, c, i)
{}

// Helper for `pending_ext`: one `run_to` predicate.
lemma run_to_ext(u1: Seq<u8>, u2: Seq<u8>, c: usize, j: usize, p: usize)
    requires c as int <= u1.len() && c as int <= u2.len() && p < c
    requires forall x in 0..c { u1[x as int] == u2[x as int] }
    ensures run_to(u1, c, j, p) == run_to(u2, c, j, p)
{}

// Prefix-extensionality for table invariants when writing only mirror bytes `c..c+16`.
lemma state_ext<K: Hash + Eq, S: BuildHasher>(u1: Seq<u8>, u2: Seq<u8>, k: Seq<K>, c: usize, h: &S)
    requires c as int <= u1.len() && c as int <= u2.len() && c as int <= k.len()
    requires forall x in 0..c { u1[x as int] == u2[x as int] }
    ensures distinct_s(u1, k, c) == distinct_s(u2, k, c)
    ensures probed_s(u1, k, c, h) == probed_s(u2, k, c, h)
    ensures tagged_s(u1, k, c, h) == tagged_s(u2, k, c, h)
{
    for i in 0..c
        invariant forall y in 0..i { apart_row(u1, k, c, y) == apart_row(u2, k, c, y) }
    {
        apart_row_ext(u1, u2, k, c, i);
    }
}

lemma pending_ext<K: Hash + Eq, S: BuildHasher>(u1: Seq<u8>, u2: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize)
    requires c as int <= u1.len() && c as int <= u2.len() && c as int <= k.len()
    requires forall x in 0..c { u1[x as int] == u2[x as int] }
    ensures pending_s(u1, k, c, h, j) == pending_s(u2, k, c, h, j)
{
    for p in 0..c
        invariant forall y in 0..p { run_to(u1, c, j, y) == run_to(u2, c, j, y) }
    {
        run_to_ext(u1, u2, c, j, p);
    }
}

lemma aside_ext<K: Hash + Eq, S: BuildHasher>(u1: Seq<u8>, u2: Seq<u8>, k: Seq<K>, c: usize, h: &S, j: usize, e: usize)
    requires c as int <= u1.len() && c as int <= u2.len() && c as int <= k.len()
    requires forall x in 0..c { u1[x as int] == u2[x as int] }
    ensures aside_s(u1, k, c, h, j, e) == aside_s(u2, k, c, h, j, e)
{}

lemma misses_ext<K: Hash + Eq, S: BuildHasher>(u1: Seq<u8>, u2: Seq<u8>, k: Seq<K>, c: usize, h: &S, key: &K, r: usize)
    requires c as int <= u1.len() && c as int <= u2.len() && c as int <= k.len()
    requires forall x in 0..c { u1[x as int] == u2[x as int] }
    ensures misses_s(u1, k, c, h, key, r) == misses_s(u2, k, c, h, key, r)
{}

// Advance `misses_s` across `len` (`<= 16`) consecutive non-empty slots starting at `i` when every
// slot in `i..i+len` matching `tag_s(h, key)` is already known not equivalent to `key`.
lemma misses_advance<K: Hash + Eq, S: BuildHasher>(
    u: Seq<u8>,
    k: Seq<K>,
    c: usize,
    h: &S,
    key: &K,
    i: usize,
    len: usize,
)
    requires c >= GROUP_WIDTH && c <= ~(0 as usize) - GROUP_WIDTH && (c & c - 1) == 0 && mirrored_s(u, c) && c as int <= k.len() && i < c && len <= GROUP_WIDTH
    requires tagged_s(u, k, c, h) && misses_s(u, k, c, h, key, i)
    requires forall q in 0..len {
        u[i as int + q as int] != 0 && (u[i as int + q as int] == tag_s(h, key) ==> !K::equiv(
            &k[(i + q & c - 1) as int],
            key,
        ))
    }
    ensures (i + len & c - 1) < c && misses_s(u, k, c, h, key, i + len & c - 1)
{
    pow2_wrap(i, 0, c);
    for q in 0..len
        invariant (i + q & c - 1) < c && misses_s(u, k, c, h, key, i + q & c - 1)
    {
        mirror_byte(u, c, i, q);
        let cur = i + q & c - 1;
        if u[cur as int] != tag_s(h, key) {
            tag_miss(u, k, c, h, key, cur);
        }
        pow2_wrap_step(i, q, c);
        pow2_wrap(i, q + 1, c);
    }
    pow2_wrap(i, len, c);
}

// Advance `misses_s` across `len` (`<= 16`) consecutive non-empty slots when `key` is absent.
lemma misses_advance_absent<K: Hash + Eq, S: BuildHasher>(
    u: Seq<u8>,
    k: Seq<K>,
    c: usize,
    h: &S,
    key: &K,
    i: usize,
    len: usize,
)
    requires c >= GROUP_WIDTH && c <= ~(0 as usize) - GROUP_WIDTH && (c & c - 1) == 0 && mirrored_s(u, c) && c as int <= k.len() && i < c && len <= GROUP_WIDTH
    requires absent_s(u, k, c, key) && misses_s(u, k, c, h, key, i)
    requires forall q in 0..len { u[i as int + q as int] != 0 }
    ensures (i + len & c - 1) < c && misses_s(u, k, c, h, key, i + len & c - 1)
{
    pow2_wrap(i, 0, c);
    for q in 0..len
        invariant (i + q & c - 1) < c && misses_s(u, k, c, h, key, i + q & c - 1)
    {
        mirror_byte(u, c, i, q);
        let cur = i + q & c - 1;
        misses_step(u, k, c, h, key, cur);
        pow2_wrap_step(i, q, c);
        pow2_wrap(i, q + 1, c);
    }
    pow2_wrap(i, len, c);
}

/// An open-addressing hash map from K to V through allocator A, hashed by S. Iteration order is slot
/// order, not insertion order.
pub struct Map<K: Hash + Eq, V, A: Allocator = Global, S: BuildHasher = DefaultHash>
    invariant owns_array::<K, A>(self.tab.keys, self.tab.cap) && owns_array::<V, A>(self.tab.vals, self.tab.cap) && owns_array::<
        u8,
        A
    >(self.tab.used, used_bytes(self.tab.cap))
    invariant self.tab.cap == 0 || self.tab.cap >= GROUP_WIDTH && (self.tab.cap & self.tab.cap - 1) == 0 && slots_fit::<
        K,
        V
    >(self.tab.cap)
    invariant self.tab.cap == 0 && self.tab.len == 0 || self.tab.len < self.tab.cap
    invariant block(self.tab.used).len() >= used_bytes(self.tab.cap) as int && block(self.tab.keys).len() >= self.tab.cap as int && block(
        self.tab.vals,
    ).len() >= self.tab.cap as int
    invariant mirrored_s(block(self.tab.used), self.tab.cap)
    invariant self.tab.len as int == used_count(block(self.tab.used), self.tab.cap)
    invariant self.tab.distinct() && self.tab.probed(&self.hasher) && self.tab.tagged(&self.hasher)
{
    tab: Table<K, V>, // the slots
    alloc: A, // the allocator the arrays were obtained through (private; zero-sized for Global)
    hasher: S, // the hash builder (private; zero-sized for DefaultHash)
}

unsafe extend<K: Hash + Eq, V, A: Allocator, S: BuildHasher> Map<K, V, A, S> as Zeroable {}

unsafe extend<K, V> Table<K, V> as Zeroable {}
// A Map owns its keys and values, so it is Send / Sync when they, its allocator and its builder are.
unsafe extend<K: Hash + Eq + Send, V: Send, A: Allocator + Send, S: BuildHasher + Send> Map<K, V, A, S> as Send {}

unsafe extend<K: Hash + Eq + Sync, V: Sync, A: Allocator + Sync, S: BuildHasher + Sync> Map<K, V, A, S> as Sync {}

// The fewest slots, a power of two from 16, that hold `want` entries under the tiered load factor
// (3/4 while cap < 64, 7/8 for cap >= 64).
const fn reserve_cap(want: usize) usize
    requires want <= usize::MAX / 32
    ensures |r| r >= GROUP_WIDTH && (r & r - 1) == 0 && fits_load_s(want as int, r as int)
{
    let mut newcap: usize = GROUP_WIDTH;
    while !fits_load(want, newcap)
        invariant newcap >= GROUP_WIDTH && (newcap & newcap - 1) == 0 && newcap as int * 3 <= want as int * 8 + 48
    {
        pow2_twice(newcap);
        newcap = newcap * 2;
    }
    return newcap;
}

// The entries of distinct slots number the used slots.
lemma view_len<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, c: usize, n: usize)
    requires distinct_s(u, k, c) && c as int <= v.len() && n <= c
    ensures view_s(u, k, v, n).len() == used_count(u, n)
    decreases n
{
    if n == 0 {
        view_zero(u, k, v);
        count_none(u);
    } else {
        view_len(u, k, v, c, n - 1);
        if u[(n - 1) as int] != 0 {
            view_in(u, k, v, n);
            count_in(u, n);
            not_before_row(u, k, v, c, n - 1);
        } else {
            view_out(u, k, v, n);
            count_out(u, n);
        }
    }
}

// The first used slot below `n` whose key is equivalent to `key`, else `n`.
@opaque
spec fn slot_of<K: Eq>(u: Seq<u8>, k: Seq<K>, n: usize, key: &K) usize
    requires n as int <= u.len() && n as int <= k.len()
    decreases n
{
    return if n == 0 {
        0
    } else if slot_of(u, k, n - 1, key) < n - 1 {
        slot_of(u, k, n - 1, key)
    } else if u[(n - 1) as int] != 0 && K::equiv(&k[(n - 1) as int], key) {
        n - 1
    } else {
        n
    };
}

// `slot_of` is a used slot of an equivalent key, or `n` where no slot below `n` is one.
lemma slot_of_is<K: Eq>(u: Seq<u8>, k: Seq<K>, n: usize, key: &K)
    requires n as int <= u.len() && n as int <= k.len()
    ensures slot_of(u, k, n, key) <= n
    ensures slot_of(u, k, n, key) < n ==> u[slot_of(u, k, n, key) as int] != 0 && K::equiv(
        &k[slot_of(u, k, n, key) as int],
        key,
    )
    ensures slot_of(u, k, n, key) == n ==> forall x in 0..n { u[x as int] != 0 ==> !K::equiv(&k[x as int], key) }
    decreases n
{
    if n > 0 {
        slot_of_is(u, k, n - 1, key);
    }
}

// A key of the entries below `n` is equivalent to a used slot's.
lemma has_slot<K: Eq, V>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, n: usize, key: K)
    requires n as int <= u.len() && n as int <= k.len() && n as int <= v.len() && view_s(u, k, v, n).has(key)
    ensures slot_of(u, k, n, &key) < n
{
    slot_of_is(u, k, n, &key);
    if slot_of(u, k, n, &key) == n {
        view_absent(u, k, v, n, key);
    }
}

// `b` without the keys of the used slots below `n`.
@opaque
spec fn minus<K: Eq, V>(b: Dict<K, V>, u: Seq<u8>, k: Seq<K>, n: usize) Dict<K, V>
    requires n as int <= u.len() && n as int <= k.len()
    decreases n
{
    return if n == 0 {
        b
    } else if u[(n - 1) as int] != 0 {
        minus(b, u, k, n - 1).remove(k[(n - 1) as int])
    } else {
        minus(b, u, k, n - 1)
    };
}

// A key of `b` that no used slot below `n` holds an equivalent of is a key of `minus`.
lemma minus_keep<K: Eq, V>(b: Dict<K, V>, u: Seq<u8>, k: Seq<K>, n: usize, key: K)
    requires n as int <= u.len() && n as int <= k.len() && b.has(key)
    requires forall x in 0..n { u[x as int] != 0 ==> !K::equiv(&k[x as int], &key) }
    ensures minus(b, u, k, n).has(key)
    decreases n
{
    if n > 0 {
        minus_keep(b, u, k, n - 1, key);
        if u[(n - 1) as int] != 0 {
            assert !K::equiv(&k[(n - 1) as int], &key) by {};
            assert minus(b, u, k, n) == minus(b, u, k, n - 1).remove(k[(n - 1) as int]) by {};
        } else {
            assert minus(b, u, k, n) == minus(b, u, k, n - 1) by {};
        }
    }
}

// No other used slot holds a key equivalent to used slot `j`'s.
lemma distinct_col<K: Eq>(u: Seq<u8>, k: Seq<K>, c: usize, j: usize)
    requires distinct_s(u, k, c) && j < c && u[j as int] != 0
    ensures forall x in 0..c { u[x as int] != 0 && x != j ==> !K::equiv(&k[x as int], &k[j as int]) }
{
    for x in 0..c
        invariant forall y in 0..x { u[y as int] != 0 && y != j ==> !K::equiv(&k[y as int], &k[j as int]) }
    {
        if u[x as int] != 0 && x != j {
            row_of(u, k, c, x);
            apart_at2(u, k, c, x, j);
        }
    }
}

// Removing the keys of distinct used slots that `b` all has takes one each.
lemma minus_len<K: Eq, V>(b: Dict<K, V>, u: Seq<u8>, k: Seq<K>, c: usize, n: usize)
    requires distinct_s(u, k, c) && n <= c && forall x in 0..c { u[x as int] != 0 ==> b.has(k[x as int]) }
    ensures minus(b, u, k, n).len() == b.len() - used_count(u, n)
    decreases n
{
    if n == 0 {
        count_none(u);
    } else {
        minus_len(b, u, k, c, n - 1);
        if u[(n - 1) as int] != 0 {
            count_in(u, n);
            distinct_col(u, k, c, n - 1);
            minus_keep(b, u, k, n - 1, k[(n - 1) as int]);
            assert minus(b, u, k, n) == minus(b, u, k, n - 1).remove(k[(n - 1) as int]) by {};
        } else {
            count_out(u, n);
            assert minus(b, u, k, n) == minus(b, u, k, n - 1) by {};
        }
    }
}

// The pigeonhole: where `b` has as many keys as the distinct used slots below `c`, and each of their keys,
// every key of `b` is one of theirs.
lemma covers<K: Eq, V, W>(u: Seq<u8>, k: Seq<K>, v: Seq<V>, c: usize, b: Dict<K, W>, key: K)
    requires distinct_s(u, k, c) && c as int <= v.len() && used_count(u, c) == b.len()
    requires forall x in 0..c { u[x as int] != 0 ==> b.has(k[x as int]) }
    requires b.has(key)
    ensures view_s(u, k, v, c).has(key)
{
    slot_of_is(u, k, c, &key);
    if slot_of(u, k, c, &key) < c {
        view_has(u, k, v, c, slot_of(u, k, c, &key), key);
    } else {
        minus_len(b, u, k, c, c);
        minus_keep(b, u, k, c, key);
    }
}

// Whether slot `x` lies in the cyclic run from slot `a` up to slot `b`, `b` excluded: empty for `a == b`.
spec fn in_run(a: usize, b: usize, x: usize) bool {
    return if a <= b {
        a <= x && x < b
    } else {
        x >= a || x < b
    };
}

// Twice a power of two is one.
lemma pow2_twice(n: usize)
    requires n > 0 && n <= usize::MAX / 2 && (n & n - 1) == 0
    ensures (n * 2 & n * 2 - 1) == 0
{}

// Whether a table of `n` slots of `K` and `V` fits: no array larger than `isize::MAX` bytes, `n + 16`
// fits for the control mirror tail, and `8 * n` fits in `usize` (the 7/8 load factor arithmetic).
const fn slots_fit<K, V>(n: usize) bool {
    let lim = isize::MAX as usize;
    return n <= ~(0 as usize) / 8 && n <= lim - GROUP_WIDTH && (sizeof(K) == 0 || n <= lim / sizeof(K)) && (sizeof(V) == 0 || n <= lim / sizeof(V));
}

// A map's slots: parallel arrays of `cap` keys, values and occupancy bytes; slot i holds an entry when
// used[i] == 1 (0: empty). `cap` is 0 or a power of two (grow doubles from 8), so `slot` can mask. A copy
// names the same arrays: the map that holds it owns them.
@derive(Copy)
struct Table<K, V> {
    @owned
    keys: *mut K,
    @owned
    vals: *mut V,
    @owned
    used: *mut u8,
    len: usize, // occupied slots
    cap: usize,
}

extend<K, V> Table<K, V> {
    // The shape every table keeps: the capacity (>= 16 when non-empty), arrays of `cap` slots, and
    // `cap + 16` control bytes whose tail mirrors slots `0..16`.
    spec fn well(self: &Table<K, V>) bool {
        return (self.cap == 0 || self.cap >= GROUP_WIDTH && (self.cap & self.cap - 1) == 0 && slots_fit::<K, V>(
            self.cap,
        ) && block(self.used).len() >= self.cap as int + GROUP_WIDTH as int) && block(self.used).len() >= used_bytes(
            self.cap,
        ) as int && mirrored_s(block(self.used), self.cap) && block(self.keys).len() >= self.cap as int && block(
            self.vals,
        ).len() >= self.cap as int;
    }

    // Write `b` into `used[i]` and mirror it into `used[cap + i]` when `i < 16`.
    @always_inline
    const fn set_used(self: &mut Table<K, V>, i: usize, b: u8)
        requires self.well() && i < self.cap
        ensures self.well() && self.cap == old(self.cap) && self.len == old(self.len) && self.keys == old(self.keys) && self.vals == old(self.vals) && self.used == old(self.used)
        ensures block(self.keys) == old(block(self.keys)) && block(self.vals) == old(block(self.vals))
        ensures block(self.used) == used_upd(old(block(self.used)), self.cap, i, b)
        ensures forall x in 0..self.cap {
            block(self.used)[x as int] == old(block(self.used)).update(i as int, b)[x as int]
        }
    {
        ghost let u0 = block(self.used);
        mirrored_set(u0, self.cap, i, b);
        used_upd_prefix(u0, self.cap, i, b);
        unsafe self.used[i] = b;
        if i < GROUP_WIDTH {
            unsafe self.used[self.cap + i] = b;
        }
    }
}

extend<K: Hash + Eq, V> Table<K, V> {
    // No two slots hold equivalent keys (`distinct_s`).
    spec fn distinct(self: &Table<K, V>) bool {
        return distinct_s(block(self.used), block(self.keys), self.cap);
    }

    // Every entry lies on a run of used slots from its key's home (`probed_s`).
    spec fn probed<S: BuildHasher>(self: &Table<K, V>, hasher: &S) bool {
        return probed_s(block(self.used), block(self.keys), self.cap, hasher);
    }

    // Every used slot's control byte holds its key's 7-bit hash tag (`tagged_s`).
    spec fn tagged<S: BuildHasher>(self: &Table<K, V>, hasher: &S) bool {
        return tagged_s(block(self.used), block(self.keys), self.cap, hasher);
    }

    // Every slot from `key`'s home up to `i` holds a key not equivalent to it (`misses_s`).
    spec fn run_misses<S: BuildHasher>(self: &Table<K, V>, hasher: &S, key: &K, i: usize) bool
        requires self.well()
    {
        return misses_s(block(self.used), block(self.keys), self.cap, hasher, key, i);
    }

    // Its entries (`view_s`).
    spec fn view(self: &Table<K, V>) Dict<K, V>
        requires self.well()
    {
        return view_s(block(self.used), block(self.keys), block(self.vals), self.cap);
    }

    // Probe one 16-slot group starting at `i` for `key` (with precomputed `tag`). Returns `(true, idx)`
    // if found, else `(false, off)` where `off < 16` is the first empty lane or `16` if the group is full.
    @always_inline
    const fn probe_tag_group(self: &Table<K, V>, key: &K, i: usize, tag: u8) (bool, usize)
        requires self.well() && self.cap >= GROUP_WIDTH && i < self.cap && tag != 0
        ensures block(self.vals) == old(block(self.vals))
        ensures |r| r.0 ==> r.1 < self.cap && block(self.used)[r.1 as int] != 0 && K::equiv(
            &block(self.keys)[r.1 as int],
            key,
        )
        ensures |r| !r.0 ==> r.1 <= GROUP_WIDTH && (r.1 < GROUP_WIDTH ==> block(self.used)[i as int + r.1 as int] == 0) && forall q in 0..r.1 {
            block(self.used)[i as int + q as int] != 0 && (block(self.used)[i as int + q as int] == tag ==> !K::equiv(
                &block(self.keys)[(i + q & self.cap - 1) as int],
                key,
            ))
        }
    {
        let mask = self.cap - 1;
        let tag_vec = Simd::<u8, 16>::splat(tag);
        assert i as int + GROUP_WIDTH as int <= block(self.used).len() by {};
        let grp = unsafe load_unaligned::<u8, 16>(self.used + i);
        let eq = grp.equal(tag_vec);
        let eb0 = eq.to_bits();
        bits16_eq_lanes(eb0, block(self.used), i, tag);
        mask_init_empty(eb0);
        let mut m = eb0;
        while m != 0
            invariant (m & ~eb0) == 0u64 && m <= 0xFFFFu64
            invariant forall q in 0..16usize {
                ((eb0 & ~m) >> q as u64 & 1u64) != 0u64 ==> !K::equiv(&block(self.keys)[(i + q & mask) as int], key)
            }
        {
            let off = m.trailing_zeros();
            clear_lsb_step(eb0, m);
            mirror_byte(block(self.used), self.cap, i, off);
            let idx = i + off & mask;
            if unsafe self.keys[idx] == *key {
                return true, idx;
            }
            m = m & m - 1;
        }
        mask_all_cleared(eb0, m);
        let zero_vec = Simd::<u8, 16>::splat(0);
        let empty = grp.equal(zero_vec);
        let zb = empty.to_bits();
        bits16_eq_lanes(zb, block(self.used), i, 0u8);
        if zb != 0 {
            let off = zb.trailing_zeros();
            ctz_u16_bound(zb);
            group_misses_facts(block(self.used), block(self.keys), self.cap, tag, key, i, off, eb0, zb);
            return false, off;
        }
        mask16_zero(zb);
        group_misses_facts(block(self.used), block(self.keys), self.cap, tag, key, i, GROUP_WIDTH, eb0, zb);
        return false, GROUP_WIDTH;
    }

    // Probe one 16-slot group starting at `i` for an empty slot; returns `0..16` or `16` if full.
    @always_inline
    const fn probe_empty_group(self: &Table<K, V>, i: usize) usize
        requires self.well() && self.cap >= GROUP_WIDTH && i < self.cap
        ensures block(self.vals) == old(block(self.vals))
        ensures |off| off <= GROUP_WIDTH && (off < GROUP_WIDTH ==> block(self.used)[i as int + off as int] == 0) && forall q in 0..off {
            block(self.used)[i as int + q as int] != 0
        }
    {
        let zero_vec = Simd::<u8, 16>::splat(0);
        assert i as int + GROUP_WIDTH as int <= block(self.used).len() by {};
        let grp = unsafe load_unaligned::<u8, 16>(self.used + i);
        let empty = grp.equal(zero_vec);
        let zb = empty.to_bits();
        bits16_eq_lanes(zb, block(self.used), i, 0u8);
        if zb != 0 {
            let off = zb.trailing_zeros();
            ctz_u16_bound(zb);
            group_nonempty_facts(block(self.used), self.cap, i, off, zb);
            return off;
        }
        mask16_zero(zb);
        group_nonempty_facts(block(self.used), self.cap, i, GROUP_WIDTH, zb);
        return GROUP_WIDTH;
    }

    // The slot a key occupies, or the first empty slot on its probe sequence, using 16-byte SIMD
    // control-byte groups and a precomputed 64-bit hash + 7-bit control tag. Requires cap >= 16.
    const fn slot_h<S: BuildHasher>(self: &Table<K, V>, hasher: &S, key: &K, hash: u64, tag: u8) usize
        requires self.well() && self.cap >= GROUP_WIDTH && self.tagged(hasher)
        requires hash == hasher.hashed(key.hash_chunks()) && tag == tag_of(hash)
        ensures block(self.vals) == old(block(self.vals))
        ensures |r| r < self.cap && (block(self.used)[r as int] != 0 && K::equiv(&block(self.keys)[r as int], key) || block(
            self.used,
        )[r as int] == 0 && self.run_misses(hasher, key, r))
    {
        let mask = self.cap - 1;
        pow2_mask_lt(hash as usize, self.cap);
        let h = hash as usize & mask;
        let mut i = h;
        loop
            invariant i < self.cap && h == home_s(hasher, key, self.cap) && self.run_misses(hasher, key, i)
        {
            let (found, res) = self.probe_tag_group(key, i, tag);
            if found {
                return res;
            }
            if res < GROUP_WIDTH {
                mirror_byte(block(self.used), self.cap, i, res);
                misses_advance(block(self.used), block(self.keys), self.cap, hasher, key, i, res);
                return i + res & mask;
            }
            misses_advance(block(self.used), block(self.keys), self.cap, hasher, key, i, GROUP_WIDTH);
            i = i + GROUP_WIDTH & mask;
        }
    }

    // Borrowed-key lookup probe (`Equivalent<K>`): same 16-byte SIMD control scan as `slot_h`.
    const fn slot_h_by<Q: Hash + Equivalent<K>, S: BuildHasher>(self: &Table<K, V>, key: &Q, hash: u64, tag: u8) usize
        requires self.well() && self.cap >= GROUP_WIDTH
        ensures |r| r < self.cap
    {
        let mask = self.cap - 1;
        pow2_mask_lt(hash as usize, self.cap);
        let mut i = hash as usize & mask;
        let up = self.used;
        let tag_vec = Simd::<u8, 16>::splat(tag);
        loop
            invariant i < self.cap
        {
            let grp = unsafe load_unaligned::<u8, 16>(up + i);
            let mut m = grp.equal(tag_vec).to_bits();
            while m != 0
                invariant m <= 0xFFFFu64
            {
                let off = m.trailing_zeros();
                ctz_u16_bound(m);
                pow2_wrap(i, off, self.cap);
                let idx = i + off & mask;
                if key.equivalent(&unsafe self.keys[idx]) {
                    return idx;
                }
                lsb_clear_bound(m);
                m = m & m - 1;
            }
            let zb = grp.equal(Simd::<u8, 16>::splat(0)).to_bits();
            if zb != 0 {
                let off = zb.trailing_zeros();
                ctz_u16_bound(zb);
                pow2_wrap(i, off, self.cap);
                return i + off & mask;
            }
            pow2_wrap(i, GROUP_WIDTH, self.cap);
            i = i + GROUP_WIDTH & mask;
        }
    }

    // The first empty slot on `key`'s probe sequence when `key` is known absent (rehash / remove).
    // Scans 16 control bytes per iteration without loading `keys`.
    const fn slot_empty<S: BuildHasher>(self: &Table<K, V>, hasher: &S, key: &K, hash: u64) usize
        requires self.well() && self.cap >= GROUP_WIDTH && hash == hasher.hashed(key.hash_chunks())
        requires absent_s(block(self.used), block(self.keys), self.cap, key)
        ensures block(self.vals) == old(block(self.vals))
        ensures |r| r < self.cap && block(self.used)[r as int] == 0 && self.run_misses(hasher, key, r)
    {
        let mask = self.cap - 1;
        pow2_mask_lt(hash as usize, self.cap);
        let h = hash as usize & mask;
        let mut i = h;
        loop
            invariant i < self.cap && h == home_s(hasher, key, self.cap) && self.run_misses(hasher, key, i)
        {
            let off = self.probe_empty_group(i);
            if off < GROUP_WIDTH {
                mirror_byte(block(self.used), self.cap, i, off);
                misses_advance_absent(block(self.used), block(self.keys), self.cap, hasher, key, i, off);
                return i + off & mask;
            }
            misses_advance_absent(block(self.used), block(self.keys), self.cap, hasher, key, i, GROUP_WIDTH);
            i = i + GROUP_WIDTH & mask;
        }
    }

    // The slot a key occupies, or the first empty slot on its probe sequence. Requires cap >= 16.
    // cap is always a power of two (grow doubles from 16), so the bucket modulo is a bit-mask.
    @always_inline
    const fn slot<S: BuildHasher>(self: &Table<K, V>, hasher: &S, key: &K) usize
        requires self.well() && self.cap >= GROUP_WIDTH && self.tagged(hasher)
        ensures block(self.vals) == old(block(self.vals))
        ensures |r| r < self.cap && (block(self.used)[r as int] != 0 && K::equiv(&block(self.keys)[r as int], key) || block(
            self.used,
        )[r as int] == 0 && self.run_misses(hasher, key, r))
    {
        let hash = hasher.hash_one(key);
        return self.slot_h(hasher, key, hash, tag_of(hash));
    }
}

// A table of `n` slots, no slot used: the keys, the values and `n + 16` occupancy bytes (with 16 mirror
// bytes at the tail), all 0. No array is larger than `isize::MAX` bytes; zero-sized values occupy none
// (the aligned sentinel, no allocator call).
// Three separate arrays by REQUIREMENT, not oversight: the compile-time evaluator's abstract heap types each
// allocation by its element: a single block carved with byte-offset interior pointers is not evaluable,
// and Map folds at compile time are a language feature.
const fn new_table<K, V, A: Allocator>(a: &mut A, n: usize) Table<K, V>
    requires n >= GROUP_WIDTH && (n & n - 1) == 0
    panics if !slots_fit::<K, V>(n)
    ensures |r| owns_array::<K, A>(r.keys, n) && owns_array::<V, A>(r.vals, n) && owns_array::<u8, A>(
        r.used,
        used_bytes(n),
    )
    ensures |r| r.well() && r.cap == n && r.len == 0 && forall x in 0..n + GROUP_WIDTH { block(r.used)[x as int] == 0 }
{
    if unlikely(!slots_fit::<K, V>(n)) {
        panic("Map: capacity overflow");
    }
    let keys = if sizeof(K) == 0 {
        dangling::<K>()
    } else {
        (unsafe a.alloc(array_bytes::<K>(n), alignof(K))) as *mut K
    };
    let vals = if sizeof(V) == 0 {
        dangling::<V>()
    } else {
        (unsafe a.alloc(array_bytes::<V>(n), alignof(V))) as *mut V
    };
    let ub = n + GROUP_WIDTH;
    let used = (unsafe a.alloc(ub, 1)) as *mut u8;
    let t = Table::<K, V> { keys: keys, vals: vals, used: used, len: 0, cap: n };
    unsafe memset(t.used, 0, ub);
    mirrored_zero(block(t.used), n);
    return t;
}

// Drop every entry of table `t` (no-ops for types that are not Free); its slots stay as they are.
fn drop_entries<K, V>(t: &Table<K, V>)
    requires t.well() && t.len as int == used_count(block(t.used), t.cap)
{
    let mut left = t.len;
    count_none(block(t.used));
    for i in 0..t.cap
        invariant left as int == used_count(block(t.used), t.cap) - used_count(block(t.used), i)
    {
        if left == 0 {
            break;
        }
        if unsafe t.used[i] != 0 {
            count_in(block(t.used), i + 1);
            count_mono(block(t.used), i + 1, t.cap);
            unsafe t.keys[i].free();
            unsafe t.vals[i].free();
            left -= 1;
        } else {
            count_out(block(t.used), i + 1);
        }
    }
}

// Table `t`'s arrays with no slot used.
const fn emptied<K, V>(t: Table<K, V>) Table<K, V>
    requires t.well()
    ensures |r| r.well() && r.cap == t.cap && r.len == 0 && r.keys == t.keys && r.vals == t.vals && r.used == t.used
    ensures |r| forall x in 0..used_bytes(r.cap) { block(r.used)[x as int] == 0 }
{
    if t.cap > 0 {
        unsafe memset(t.used, 0, t.cap + GROUP_WIDTH);
    }
    mirrored_zero(block(t.used), t.cap);
    return Table::<K, V> { keys: t.keys, vals: t.vals, used: t.used, len: 0, cap: t.cap };
}

// Free the arrays of table `t`, whose entries another table holds now.
const fn free_table<K, V, A: Allocator>(a: &mut A, t: Table<K, V>)
    requires t.cap == 0 || t.cap <= ~(0 as usize) - GROUP_WIDTH
    requires owns_array::<K, A>(t.keys, t.cap) && owns_array::<V, A>(t.vals, t.cap) && owns_array::<u8, A>(
        t.used,
        used_bytes(t.cap),
    )
{
    if t.cap > 0 {
        free_array::<K, A>(a, t.keys, t.cap);
        free_array::<V, A>(a, t.vals, t.cap);
        free_array::<u8, A>(a, t.used, t.cap + GROUP_WIDTH);
    }
}

// Free an array of `n` values of `T` from `a`, or none.
const fn free_array<T, A: Allocator>(a: &mut A, p: *mut T, n: usize)
    requires owns_array::<T, A>(p, n)
{
    if sizeof(T) != 0 {
        unsafe a.dealloc(p, array_bytes::<T>(n), alignof(T));
    }
}

extend<K: Hash + Eq, V, A: Allocator, S: BuildHasher> Map<K, V, A, S> {
    /// Empty map backed by an explicit allocator and hash builder; no allocation until the first insert.
    pub const fn with_hasher_in(alloc: A, hasher: S) Map<K, V, A, S>
        ensures |r| r.view() == Dict::<K, V>::empty() && r.tab.cap == 0 && r.tab.len == 0 && r.hasher == hasher
    {
        let t = Table::<K, V> { keys: null, vals: null, used: null, len: 0, cap: 0 };
        mirrored_zero(block(t.used), 0);
        none_used(block(t.used), block(t.keys), 0, &hasher);
        tagged_none(block(t.used), block(t.keys), 0, &hasher);
        count_none(block(t.used));
        view_zero(block(t.used), block(t.keys), block(t.vals));
        return Map::<K, V, A, S> { tab: t, alloc: alloc, hasher: hasher };
    }

    /// Its entries: a key of `K` (one of each class of equivalent keys) to its value.
    pub spec fn view(self: &Map<K, V, A, S>) Dict<K, V> {
        return self.tab.view();
    }

    // The view is that of the slots.
    lemma view_slots(m: &Map<K, V, A, S>)
        ensures m.view() == view_s(block(m.tab.used), block(m.tab.keys), block(m.tab.vals), m.tab.cap)
    {}

    // `Clone`'s law for `b`, a slot copy of `a`: each entry of either map is the other's, with the value the
    // clone keeps.
    lemma clone_parts(a: &Map<K, V, A, S>, b: &Map<K, V, A, S>)
        requires b.tab.cap == a.tab.cap
        requires forall y in 0..a.tab.cap {
            block(b.tab.used)[y as int] != 0 == (block(a.tab.used)[y as int] != 0) && (block(b.tab.used)[y as int] != 0 ==> K::equiv(
                &block(a.tab.keys)[y as int],
                &block(b.tab.keys)[y as int],
            ) && K::equiv(&block(b.tab.keys)[y as int], &block(a.tab.keys)[y as int]) && clone_keeps(
                &block(a.tab.vals)[y as int],
                &block(b.tab.vals)[y as int],
            ))
        }
        ensures forall i in 0..a.tab.cap {
            block(b.tab.used)[i as int] != 0 ==> a.view().has(block(b.tab.keys)[i as int]) && a.view().get(
                block(b.tab.keys)[i as int],
            ) == block(a.tab.vals)[i as int] && clone_keeps(&block(a.tab.vals)[i as int], &block(b.tab.vals)[i as int])
        }
        ensures forall i in 0..a.tab.cap {
            block(a.tab.used)[i as int] != 0 ==> b.view().has(block(a.tab.keys)[i as int]) && b.view().get(
                block(a.tab.keys)[i as int],
            ) == block(b.tab.vals)[i as int] && clone_keeps(&block(a.tab.vals)[i as int], &block(b.tab.vals)[i as int])
        }
    {
        let c = a.tab.cap;
        Map::<K, V, A, S>::view_slots(a);
        Map::<K, V, A, S>::view_slots(b);
        copied_view(block(a.tab.used), block(a.tab.keys), block(b.tab.keys), block(a.tab.vals), c, block(b.tab.used));
        copied_view(block(b.tab.used), block(b.tab.keys), block(a.tab.keys), block(b.tab.vals), c, block(a.tab.used));
    }

    /// Number of entries.
    pub const fn len(self: &Map<K, V, A, S>) usize
        ensures |r| r == self.tab.len && r as int == self.view().len()
    {
        view_len(block(self.tab.used), block(self.tab.keys), block(self.tab.vals), self.tab.cap, self.tab.cap);
        return self.tab.len;
    }

    /// True when no entry is stored.
    pub const fn is_empty(self: &Map<K, V, A, S>) bool
        ensures |r| r == (self.view().len() == 0)
    {
        view_len(block(self.tab.used), block(self.tab.keys), block(self.tab.vals), self.tab.cap, self.tab.cap);
        return self.tab.len == 0;
    }

    /// The number of entries the map holds before its next growth.
    pub const fn capacity(self: &Map<K, V, A, S>) usize {
        if self.tab.cap == 0 {
            return 0;
        }
        if self.tab.cap < 64 {
            return (self.tab.cap * 3 - 1) / 4;
        }
        return (self.tab.cap * 7 - 1) / 8;
    }

    /// The hash builder.
    pub const fn hasher(self: &Map<K, V, A, S>) &S {
        return &self.hasher;
    }

    // The slot a key occupies, or the first empty slot on its probe sequence (`Table::slot_h`).
    @always_inline
    const fn slot_h(self: &Map<K, V, A, S>, key: &K, hash: u64, tag: u8) usize
        requires self.tab.cap > 0 && hash == self.hasher.hashed(key.hash_chunks()) && tag == tag_of(hash)
        ensures block(self.tab.vals) == old(block(self.tab.vals))
        ensures |r| r < self.tab.cap && (block(self.tab.used)[r as int] != 0 && K::equiv(
            &block(self.tab.keys)[r as int],
            key,
        ) || block(self.tab.used)[r as int] == 0 && self.tab.run_misses(&self.hasher, key, r))
    {
        return self.tab.slot_h(&self.hasher, key, hash, tag);
    }

    // The slot a key occupies, or the first empty slot on its probe sequence (`Table::slot`).
    @always_inline
    const fn slot(self: &Map<K, V, A, S>, key: &K) usize
        requires self.tab.cap > 0
        ensures block(self.tab.vals) == old(block(self.tab.vals))
        ensures |r| r < self.tab.cap && (block(self.tab.used)[r as int] != 0 && K::equiv(
            &block(self.tab.keys)[r as int],
            key,
        ) || block(self.tab.used)[r as int] == 0 && self.tab.run_misses(&self.hasher, key, r))
    {
        return self.tab.slot(&self.hasher, key);
    }

    // Whether a new key's insert panics: the table must grow, and the larger one does not fit.
    pub(package) spec fn grow_fails(self: &Map<K, V, A, S>) bool {
        return self.needs_grow() && !slots_fit::<K, V>(self.grown());
    }

    // True when one more entry passes the tiered load factor (3/4 below 64 slots, 7/8 from 64 up).
    @always_inline
    const fn needs_grow(self: &Map<K, V, A, S>) bool
        ensures |r| r == !fits_load_s(self.tab.len as int + 1, self.tab.cap as int)
    {
        return self.tab.cap == 0 || !fits_load(self.tab.len + 1, self.tab.cap);
    }

    // Reallocate to `newcap` slots (a power of two, at least 16) and rehash every occupied entry into it.
    @noinline
    const fn rehash_to(self: &mut Map<K, V, A, S>, newcap: usize)
        requires newcap >= GROUP_WIDTH && (newcap & newcap - 1) == 0 && self.tab.len < newcap
        panics if !slots_fit::<K, V>(newcap)
        ensures self.tab.cap == newcap && self.tab.len == old(self.tab.len) && self.tab.view() == old(self.tab.view())
    {
        // The entries are copied into the new table, which replaces the old one only when all are in: a
        // hash that panics leaves the map as it was (and leaks the new table, which owns nothing yet).
        let nt = Map::<K, V, A, S>::rebuilt(&mut self.alloc, &self.tab, &self.hasher, newcap);
        self.install(nt);
    }

    // A table of `n` slots, a power of two above `t.len`, holding the entries of table `t` (`rehash_to`).
    const fn rebuilt(a: &mut A, t: &Table<K, V>, h: &S, n: usize) Table<K, V>
        requires t.well() && t.len as int == used_count(block(t.used), t.cap) && distinct_s(
            block(t.used),
            block(t.keys),
            t.cap,
        ) && tagged_s(block(t.used), block(t.keys), t.cap, h)
        requires n >= GROUP_WIDTH && (n & n - 1) == 0 && t.len < n
        panics if !slots_fit::<K, V>(n)
        ensures |r| r.well() && r.cap == n && r.len == t.len && r.len < r.cap
        ensures |r| owns_array::<K, A>(r.keys, r.cap) && owns_array::<V, A>(r.vals, r.cap) && owns_array::<u8, A>(
            r.used,
            used_bytes(r.cap),
        )
        ensures |r| r.len as int == used_count(block(r.used), r.cap)
        ensures |r| distinct_s(block(r.used), block(r.keys), r.cap) && probed_s(block(r.used), block(r.keys), r.cap, h) && tagged_s(
            block(r.used),
            block(r.keys),
            r.cap,
            h,
        )
        ensures |r| r.view() == t.view()
    {
        let mut nt = new_table::<K, V, A>(a, n);
        Map::<K, V, A, S>::fill(t, h, &mut nt);
        return nt;
    }

    // Put table `nt`, which holds the map's entries, in the map, and free the old table's arrays.
    const fn install(self: &mut Map<K, V, A, S>, nt: Table<K, V>)
        requires nt.well() && nt.cap >= GROUP_WIDTH && (nt.cap & nt.cap - 1) == 0 && nt.len < nt.cap && nt.len == self.tab.len
        requires owns_array::<K, A>(nt.keys, nt.cap) && owns_array::<V, A>(nt.vals, nt.cap) && owns_array::<u8, A>(
            nt.used,
            used_bytes(nt.cap),
        )
        requires nt.len as int == used_count(block(nt.used), nt.cap)
        requires distinct_s(block(nt.used), block(nt.keys), nt.cap) && probed_s(
            block(nt.used),
            block(nt.keys),
            nt.cap,
            &self.hasher,
        ) && tagged_s(block(nt.used), block(nt.keys), nt.cap, &self.hasher)
        requires nt.view() == self.tab.view()
        ensures self.tab.cap == nt.cap && self.tab.len == old(self.tab.len) && self.tab.view() == old(self.tab.view())
    {
        let old = self.tab;
        self.tab = nt;
        free_table::<K, V, A>(&mut self.alloc, old);
    }

    // Copy every entry into table `nt`, which has none and more slots than the map has entries.
    const fn fill(t: &Table<K, V>, h: &S, nt: &mut Table<K, V>)
        requires t.well() && t.len as int == used_count(block(t.used), t.cap) && distinct_s(
            block(t.used),
            block(t.keys),
            t.cap,
        ) && tagged_s(block(t.used), block(t.keys), t.cap, h)
        requires nt.well() && nt.cap >= GROUP_WIDTH && nt.len == 0 && t.len < nt.cap && forall x in 0..nt.cap {
            block(nt.used)[x as int] == 0
        }
        requires owns_array::<K, A>(nt.keys, nt.cap) && owns_array::<V, A>(nt.vals, nt.cap) && owns_array::<u8, A>(
            nt.used,
            used_bytes(nt.cap),
        )
        ensures nt.well() && nt.cap == old(nt.cap) && nt.keys == old(nt.keys) && nt.vals == old(nt.vals) && nt.used == old(nt.used)
        ensures owns_array::<K, A>(nt.keys, nt.cap) && owns_array::<V, A>(nt.vals, nt.cap) && owns_array::<u8, A>(
            nt.used,
            used_bytes(nt.cap),
        )
        ensures distinct_s(block(nt.used), block(nt.keys), nt.cap) && probed_s(
            block(nt.used),
            block(nt.keys),
            nt.cap,
            h,
        ) && tagged_s(block(nt.used), block(nt.keys), nt.cap, h)
        ensures nt.len == t.len && nt.len as int == used_count(block(nt.used), nt.cap)
        ensures nt.view() == t.view()
    {
        none_used(block(nt.used), block(nt.keys), nt.cap, h);
        tagged_none(block(nt.used), block(nt.keys), nt.cap, h);
        count_zero(block(nt.used), nt.cap);
        count_none(block(t.used));
        view_none(block(nt.used), block(nt.keys), block(nt.vals), nt.cap);
        view_zero(block(t.used), block(t.keys), block(t.vals));
        for i in 0..t.cap
            invariant nt.well() && nt.cap == old(nt.cap) && nt.keys == old(nt.keys) && nt.vals == old(nt.vals) && nt.used == old(nt.used)
            invariant nt.len as int == used_count(block(nt.used), nt.cap) && nt.len as int == used_count(
                block(t.used),
                i,
            )
            invariant distinct_s(block(nt.used), block(nt.keys), nt.cap) && probed_s(
                block(nt.used),
                block(nt.keys),
                nt.cap,
                h,
            ) && tagged_s(block(nt.used), block(nt.keys), nt.cap, h)
            invariant nt.view() == view_s(block(t.used), block(t.keys), block(t.vals), i)
        {
            if unsafe t.used[i] != 0 {
                Map::<K, V, A, S>::move_entry(t, h, nt, i);
            } else {
                view_out(block(t.used), block(t.keys), block(t.vals), i + 1);
                count_out(block(t.used), i + 1);
            }
        }
        // At the loop's end, `i` is the capacity.
        assert nt.view() == view_s(block(t.used), block(t.keys), block(t.vals), t.cap) by {};
        assert nt.len as int == used_count(block(t.used), t.cap) by {};
    }

    // Move the entry of used slot `i` into new table `nt`: one step of `rehash_to`, whose loop facts it keeps.
    @always_inline
    const fn move_entry(t: &Table<K, V>, h: &S, nt: &mut Table<K, V>, i: usize)
        requires t.well() && i < t.cap && block(t.used)[i as int] != 0 && nt.well() && nt.cap > 0
        requires nt.len as int == used_count(block(nt.used), nt.cap) && nt.len as int == used_count(block(t.used), i)
        requires distinct_s(block(t.used), block(t.keys), t.cap) && tagged_s(block(t.used), block(t.keys), t.cap, h)
        requires distinct_s(block(nt.used), block(nt.keys), nt.cap) && probed_s(
            block(nt.used),
            block(nt.keys),
            nt.cap,
            h,
        ) && tagged_s(block(nt.used), block(nt.keys), nt.cap, h)
        requires nt.view() == view_s(block(t.used), block(t.keys), block(t.vals), i)
        ensures nt.well() && nt.cap == old(nt.cap) && nt.keys == old(nt.keys) && nt.vals == old(nt.vals) && nt.used == old(nt.used)
        ensures nt.len as int == used_count(block(nt.used), nt.cap) && nt.len as int == used_count(block(t.used), i + 1)
        ensures distinct_s(block(nt.used), block(nt.keys), nt.cap) && probed_s(
            block(nt.used),
            block(nt.keys),
            nt.cap,
            h,
        ) && tagged_s(block(nt.used), block(nt.keys), nt.cap, h)
        ensures nt.view() == view_s(block(t.used), block(t.keys), block(t.vals), i + 1)
    {
        ghost let u = block(t.used);
        ghost let k = block(t.keys);
        ghost let v = block(t.vals);
        ghost let nu = block(nt.used);
        ghost let nk = block(nt.keys);
        ghost let nv = block(nt.vals);
        row_of(u, k, t.cap, i);
        not_before_row(u, k, v, t.cap, i);
        absent_of_view(nu, nk, nv, nt.cap, k[i as int]);
        let hash = h.hash_one(&unsafe t.keys[i]);
        let tag = tag_of(hash);
        let j = nt.slot_empty(h, &unsafe t.keys[i], hash);
        place(nu, nk, nt.cap, h, k[i as int], j, tag);
        tagged_place(nu, nk, nt.cap, h, k[i as int], j, tag);
        view_place(nu, nk, nv, nt.cap, j, tag, k[i as int], v[i as int]);
        view_in(u, k, v, i + 1);
        count_bounds(block(t.used), i);
        count_upd(block(nt.used), nt.cap, j, tag);
        count_in(u, i + 1);
        unsafe nt.keys[j] = unsafe t.keys[i];
        unsafe nt.vals[j] = unsafe t.vals[i];
        nt.set_used(j, tag);
        count_same(block(nt.used), nu.update(j as int, tag), nt.cap);
        view_ext(block(nt.used), nu.update(j as int, tag), block(nt.keys), block(nt.vals), nt.cap);
        state_ext(block(nt.used), nu.update(j as int, tag), block(nt.keys), nt.cap, h);
        nt.len = nt.len + 1;
    }

    // The capacity `grow` takes: double the table, from 16.
    const fn grown(self: &Map<K, V, A, S>) usize {
        return if self.tab.cap < GROUP_WIDTH {
            GROUP_WIDTH
        } else {
            self.tab.cap * 2
        };
    }

    // Double the table (from 16).
    @cold
    @noinline
    const fn grow(self: &mut Map<K, V, A, S>)
        panics if !slots_fit::<K, V>(self.grown())
        ensures self.tab.cap == old(self.grown()) && self.tab.len == old(self.tab.len) && self.tab.view() == old(self.tab.view())
    {
        if self.tab.cap >= GROUP_WIDTH {
            pow2_twice(self.tab.cap);
        }
        self.rehash_to(self.grown());
    }

    /// Room for `additional` more entries without a growth: one rehash at most. Panics when the slot
    /// count overflows.
    pub fn reserve(self: &mut Map<K, V, A, S>, additional: usize) {
        if unlikely(self.tab.len > ~(0 as usize) / 32 || additional > ~(0 as usize) / 32 - self.tab.len) {
            panic("Map: capacity overflow");
        }
        let want = self.tab.len + additional;
        if self.tab.cap != 0 && fits_load(want, self.tab.cap) {
            return;
        }
        let newcap = reserve_cap(want);
        if newcap > self.tab.cap {
            self.rehash_to(newcap);
        }
    }

    /// Drop every entry (deep-freeing keys and values) but KEEP the table storage for reuse: a
    /// cleared map re-fills without touching the allocator. Storage more than 8 times larger than the
    /// entries (an earlier fill grew it) is released instead, so a clear costs O(entries) amortized: a
    /// map that keeps its size never grows past 3 times its entries.
    pub fn clear(self: &mut Map<K, V, A, S>)
        ensures self.view() == Dict::<K, V>::empty()
    {
        self.clear_keeping(64);
    }

    /// `clear`, the storage kept whenever it has at most `slots` slots: for a map refilled with entry
    /// counts that vary from fill to fill, whose large fills would otherwise make the small ones after
    /// them grow it again. A clear then costs O(entries + `slots`).
    pub fn clear_keeping(self: &mut Map<K, V, A, S>, slots: usize)
        ensures self.view() == Dict::<K, V>::empty()
    {
        // An empty map has every slot unused (`remove` shifts entries back, leaving no tombstones).
        if self.tab.len == 0 {
            count_zero_all(block(self.tab.used), self.tab.cap);
            view_none(block(self.tab.used), block(self.tab.keys), block(self.tab.vals), self.tab.cap);
            return;
        }
        // Free the arrays above `slots` and eight times the entries (`cap > 8 * len`, which cannot overflow
        // in this form).
        self.drop_all(self.tab.cap <= slots || (self.tab.cap - 1) / 8 < self.tab.len);
    }

    // Drop every entry, the map empty before the first destructor runs: one that panics leaves no freed
    // entry in it, and the entries after it leak. `keep`: keep the slots, else free them.
    fn drop_all(self: &mut Map<K, V, A, S>, keep: bool)
        ensures self.view() == Dict::<K, V>::empty() && (!keep ==> self.tab.cap == 0)
    {
        let t = self.tab;
        self.tab = Table::<K, V> { keys: null, vals: null, used: null, len: 0, cap: 0 };
        mirrored_zero(block(self.tab.used), 0);
        none_used(block(self.tab.used), block(self.tab.keys), 0, &self.hasher);
        tagged_none(block(self.tab.used), block(self.tab.keys), 0, &self.hasher);
        count_none(block(self.tab.used));
        drop_entries(&t);
        if keep {
            self.tab = emptied(t);
            count_zero(block(self.tab.used), self.tab.cap);
            none_used(block(self.tab.used), block(self.tab.keys), self.tab.cap, &self.hasher);
            tagged_none(block(self.tab.used), block(self.tab.keys), self.tab.cap, &self.hasher);
        } else {
            free_table::<K, V, A>(&mut self.alloc, t);
        }
        view_none(block(self.tab.used), block(self.tab.keys), block(self.tab.vals), self.tab.cap);
    }

    /// Insert or overwrite `key` -> `value`. On overwrite the existing key is kept; the duplicate key and the
    /// replaced value are freed (no-ops for non-Free types). Takes ownership of `key` and `value`.
    @always_inline
    pub const fn insert(self: &mut Map<K, V, A, S>, key: K, value: V)
        panics if self.grow_fails()
        ensures self.view() == old(self.view()).insert(key, value)
    {
        self.make_room();
        let hash = self.hasher.hash_one(&key);
        let tag = tag_of(hash);
        let i = self.slot_h(&key, hash, tag);
        if unsafe self.tab.used[i] != 0 {
            self.put_over(i, key, value);
        } else {
            self.put_new(i, tag, key, value);
        }
    }

    // Grow past the tiered load factor: room for one more entry.
    @always_inline
    const fn make_room(self: &mut Map<K, V, A, S>)
        panics if self.grow_fails()
        ensures fits_load_s(self.tab.len as int + 1, self.tab.cap as int) && self.view() == old(self.view())
    {
        if unlikely(self.needs_grow()) {
            self.grow();
        }
    }

    // `insert` at used slot `i`, whose key is equivalent to `key`: the new value, the stored key kept.
    @always_inline
    const fn put_over(self: &mut Map<K, V, A, S>, i: usize, key: K, value: V)
        requires i < self.tab.cap && block(self.tab.used)[i as int] != 0 && K::equiv(
            &block(self.tab.keys)[i as int],
            &key,
        )
        ensures self.view() == old(self.view()).insert(key, value)
    {
        ghost let v0 = block(self.tab.vals);
        view_set(block(self.tab.used), block(self.tab.keys), v0, self.tab.cap, i, value);
        // A store through the raw pointer frees nothing, so the replaced value is freed here.
        unsafe self.tab.vals[i].free();
        unsafe self.tab.vals[i] = value;
        assert block(self.tab.vals) == v0.update(i as int, value) by {};
        assert old(self.view()).insert(block(self.tab.keys)[i as int], value) == old(self.view()).insert(key, value) by {};
    }

    // `insert` at empty slot `i`, the end of a probe that missed `key` from its home, in a table with room
    // for one more entry.
    @always_inline
    const fn put_new(self: &mut Map<K, V, A, S>, i: usize, tag: u8, key: K, value: V)
        requires i < self.tab.cap && block(self.tab.used)[i as int] == 0 && tag == tag_s(&self.hasher, &key)
        requires self.tab.run_misses(&self.hasher, &key, i)
        requires fits_load_s(self.tab.len as int + 1, self.tab.cap as int)
        ensures self.view() == old(self.view()).insert(key, value)
    {
        ghost let u0 = block(self.tab.used);
        absent_of(u0, block(self.tab.keys), self.tab.cap, &self.hasher, &key, i);
        count_upd(u0, self.tab.cap, i, tag);
        view_place(u0, block(self.tab.keys), block(self.tab.vals), self.tab.cap, i, tag, key, value);
        place(u0, block(self.tab.keys), self.tab.cap, &self.hasher, key, i, tag);
        tagged_place(u0, block(self.tab.keys), self.tab.cap, &self.hasher, key, i, tag);
        unsafe self.tab.keys[i] = key;
        unsafe self.tab.vals[i] = value;
        self.tab.set_used(i, tag);
        count_same(block(self.tab.used), u0.update(i as int, tag), self.tab.cap);
        view_ext(
            block(self.tab.used),
            u0.update(i as int, tag),
            block(self.tab.keys),
            block(self.tab.vals),
            self.tab.cap,
        );
        state_ext(block(self.tab.used), u0.update(i as int, tag), block(self.tab.keys), self.tab.cap, &self.hasher);
        self.tab.len = self.tab.len + 1;
    }

    // The slot of the entry of `key`, or the capacity when there is none.
    @always_inline
    const fn find(self: &Map<K, V, A, S>, key: &K) usize
        ensures block(self.tab.vals) == old(block(self.tab.vals))
        ensures |r| r <= self.tab.cap && r < self.tab.cap == self.view().has(*key)
        ensures |r| r < self.tab.cap ==> block(self.tab.used)[r as int] != 0 && K::equiv(
            &block(self.tab.keys)[r as int],
            key,
        )
        ensures |r| r < self.tab.cap ==> self.view().get(*key) == block(self.tab.vals)[r as int]
    {
        if unlikely(self.tab.cap == 0) {
            view_zero(block(self.tab.used), block(self.tab.keys), block(self.tab.vals));
            assert !Dict::<K, V>::empty().has(*key) by {};
            return 0;
        }
        let i = self.slot(key);
        if unsafe self.tab.used[i] == 0 {
            absent_of(block(self.tab.used), block(self.tab.keys), self.tab.cap, &self.hasher, key, i);
            view_absent(block(self.tab.used), block(self.tab.keys), block(self.tab.vals), self.tab.cap, *key);
            return self.tab.cap;
        }
        view_at(block(self.tab.used), block(self.tab.keys), block(self.tab.vals), self.tab.cap, i);
        read_equiv(self.view(), block(self.tab.keys)[i as int], *key);
        return i;
    }

    /// A borrow of the value for `key`, or `None`. Borrowing (`&V`) keeps the Map the sole owner.
    @always_inline
    pub const fn get(self: &Map<K, V, A, S>, key: &K) Option<&V>
        ensures |r| r.is_some() == self.view().has(*key)
    {
        let i = self.find(key);
        if i == self.tab.cap {
            return None;
        }
        return Some(&unsafe self.tab.vals[i]);
    }

    /// The stored key and its value for `key`, or `None`.
    pub const fn get_key_value(self: &Map<K, V, A, S>, key: &K) Option<(&K, &V)>
        ensures |r| r.is_some() == self.view().has(*key)
    {
        let i = self.find(key);
        if i == self.tab.cap {
            return None;
        }
        return Some((&unsafe self.tab.keys[i], &unsafe self.tab.vals[i]));
    }

    /// A MUTABLE borrow of the value for `key`, or `None`. Holds the Map borrowed for as long as the
    /// result lives, so the entry cannot be rehashed out from under it.
    @always_inline
    pub const fn get_mut(self: &mut Map<K, V, A, S>, key: &K) Option<&mut V>
        ensures |r| r.is_some() == old(self.view()).has(*key)
    {
        let i = self.find(key);
        if i == self.tab.cap {
            return None;
        }
        return Some(&mut unsafe self.tab.vals[i]);
    }

    /// True when `key` has an entry.
    @always_inline
    pub const fn contains_key(self: &Map<K, V, A, S>, key: &K) bool
        ensures |r| r == self.view().has(*key)
    {
        return self.find(key) < self.tab.cap;
    }

    // The slot of an entry matching borrowed key `key` (`Equivalent<K>`), or `self.tab.cap` if absent.
    @always_inline
    const fn find_by<Q: Hash + Equivalent<K>>(self: &Map<K, V, A, S>, key: &Q) usize
        ensures |r| r <= self.tab.cap
        ensures |r| r < self.tab.cap ==> block(self.tab.used)[r as int] != 0
    {
        if unlikely(self.tab.cap == 0) {
            return 0;
        }
        let hash = self.hasher.hash_one(key);
        let tag = tag_of(hash);
        let i = self.tab.slot_h_by::<Q, S>(key, hash, tag);
        if unsafe self.tab.used[i] == 0 {
            return self.tab.cap;
        }
        return i;
    }

    /// Borrow the value for a borrowed key `key` (`Q: Equivalent<K>`), or `None`.
    @always_inline
    pub const fn get_by<Q: Hash + Equivalent<K>>(self: &Map<K, V, A, S>, key: &Q) Option<&V> {
        let i = self.find_by(key);
        if i == self.tab.cap {
            return None;
        }
        return Some(&unsafe self.tab.vals[i]);
    }

    /// Borrow the stored key and value for a borrowed key `key` (`Q: Equivalent<K>`), or `None`.
    pub const fn get_key_value_by<Q: Hash + Equivalent<K>>(self: &Map<K, V, A, S>, key: &Q) Option<(&K, &V)> {
        let i = self.find_by(key);
        if i == self.tab.cap {
            return None;
        }
        return Some((&unsafe self.tab.keys[i], &unsafe self.tab.vals[i]));
    }

    /// Mutably borrow the value for a borrowed key `key` (`Q: Equivalent<K>`), or `None`.
    @always_inline
    pub const fn get_mut_by<Q: Hash + Equivalent<K>>(self: &mut Map<K, V, A, S>, key: &Q) Option<&mut V> {
        let i = self.find_by(key);
        if i == self.tab.cap {
            return None;
        }
        return Some(&mut unsafe self.tab.vals[i]);
    }

    /// True when an entry matches borrowed key `key` (`Q: Equivalent<K>`).
    @always_inline
    pub const fn contains_key_by<Q: Hash + Equivalent<K>>(self: &Map<K, V, A, S>, key: &Q) bool {
        return self.find_by(key) < self.tab.cap;
    }

    /// Remove the entry matching borrowed key `key` (`Q: Equivalent<K>`), returning its value.
    pub const fn remove_by<Q: Hash + Equivalent<K>>(self: &mut Map<K, V, A, S>, key: &Q) Option<V> {
        return switch self.remove_entry_by(key) {
            Some((_, v)) => Some(v),
            None => None,
        };
    }

    /// Remove the entry matching borrowed key `key` (`Q: Equivalent<K>`), returning its key and value.
    pub const fn remove_entry_by<Q: Hash + Equivalent<K>>(self: &mut Map<K, V, A, S>, key: &Q) Option<(K, V)> {
        let i = self.find_by(key);
        if i == self.tab.cap {
            return None;
        }
        let k = unsafe self.tab.keys[i];
        let v = unsafe self.tab.vals[i];
        self.vacate(i);
        return Some((k, v));
    }

    // Empty slot `i` (its key and value already moved out or freed) and re-place the rest of its probe
    // cluster, so no lookup is cut short (backward-shift deletion: no tombstones). Each re-placed entry
    // lands at or after `i` within the cluster.
    const fn vacate(self: &mut Map<K, V, A, S>, i: usize)
        requires i < self.tab.cap && block(self.tab.used)[i as int] != 0
        ensures self.tab.cap == old(self.tab.cap) && self.tab.len == old(self.tab.len) - 1
        ensures self.view() == old(self.view()).remove(old(block(self.tab.keys))[i as int])
    {
        Map::<K, V, A, S>::shift_out(&mut self.tab, &self.hasher, i);
    }

    // `vacate` on table `t`: empty slot `i`, then place again each entry of the run of used slots after it,
    // which a probe from its home may reach only through `i`.
    const fn shift_out(t: &mut Table<K, V>, h: &S, i: usize)
        requires t.well() && i < t.cap && block(t.used)[i as int] != 0 && t.len < t.cap && t.len as int == used_count(
            block(t.used),
            t.cap,
        )
        requires distinct_s(block(t.used), block(t.keys), t.cap) && probed_s(block(t.used), block(t.keys), t.cap, h) && tagged_s(
            block(t.used),
            block(t.keys),
            t.cap,
            h,
        )
        ensures t.well() && t.cap == old(t.cap) && t.keys == old(t.keys) && t.vals == old(t.vals) && t.used == old(t.used)
        ensures t.len == old(t.len) - 1 && t.len as int == used_count(block(t.used), t.cap)
        ensures distinct_s(block(t.used), block(t.keys), t.cap) && probed_s(block(t.used), block(t.keys), t.cap, h) && tagged_s(
            block(t.used),
            block(t.keys),
            t.cap,
            h,
        )
        ensures t.view() == old(t.view()).remove(old(block(t.keys))[i as int])
    {
        let c = t.cap;
        let mask = c - 1;
        ghost let d = t.view().remove(block(t.keys)[i as int]);
        // An empty slot, which no chain of the entries the gap passes reaches (`aside_s`): the walk ends
        // there at the latest.
        ghost let e = gap_below(block(t.used), c);
        Map::<K, V, A, S>::shift_start(t, h, i);
        ghost let de = dist(nx(i, c), e, c);
        dist_bound(nx(i, c), e, c);
        pow2_next(i, c);
        let mut j = i + 1 & mask;
        for s in 0..c
            invariant t.well() && t.cap == c && t.keys == old(t.keys) && t.vals == old(t.vals) && t.used == old(t.used)
            invariant t.len == old(t.len) - 1 && t.len as int == used_count(block(t.used), c)
            invariant distinct_s(block(t.used), block(t.keys), c) && tagged_s(block(t.used), block(t.keys), c, h) && t.view() == d
            invariant j < c && e < c && block(t.used)[e as int] == 0 && s as int + dist(j, e, c) == de && de < c as int
            invariant pending_s(block(t.used), block(t.keys), c, h, j) && aside_s(
                block(t.used),
                block(t.keys),
                c,
                h,
                j,
                e,
            )
        {
            if unsafe t.used[j] == 0 {
                break;
            }
            dist_next(j, e, c);
            ghost let u0 = block(t.used);
            ghost let k0 = block(t.keys);
            let r = Map::<K, V, A, S>::shift_one(t, h, j);
            aside_step(u0, k0, c, h, j, e, r, tag_s(h, &k0[j as int]));
            used_upd2_prefix(u0, c, j, 0, r, tag_s(h, &k0[j as int]));
            aside_ext(
                u0.update(j as int, 0).update(r as int, tag_s(h, &k0[j as int])),
                block(t.used),
                block(t.keys),
                c,
                h,
                nx(j, c),
                e,
            );
            pow2_next(j, c);
            j = j + 1 & mask;
        }
        // The walk stops at an empty slot: `e` at the latest.
        dist_bound(j, e, c);
        pending_none(block(t.used), block(t.keys), c, h, j);
    }

    // The start of `shift_out`: slot `i` emptied. No chain from the slot after it reaches the last slot that
    // was empty (`gap_below`).
    const fn shift_start(t: &mut Table<K, V>, h: &S, i: usize)
        requires t.well() && i < t.cap && block(t.used)[i as int] != 0 && t.len < t.cap && t.len as int == used_count(
            block(t.used),
            t.cap,
        )
        requires distinct_s(block(t.used), block(t.keys), t.cap) && probed_s(block(t.used), block(t.keys), t.cap, h) && tagged_s(
            block(t.used),
            block(t.keys),
            t.cap,
            h,
        )
        ensures t.well() && t.cap == old(t.cap) && t.keys == old(t.keys) && t.vals == old(t.vals) && t.used == old(t.used)
        ensures t.len == old(t.len) - 1 && t.len as int == used_count(block(t.used), t.cap) && distinct_s(
            block(t.used),
            block(t.keys),
            t.cap,
        ) && tagged_s(block(t.used), block(t.keys), t.cap, h)
        ensures pending_s(block(t.used), block(t.keys), t.cap, h, nx(i, t.cap)) && t.view() == old(t.view()).remove(
            old(block(t.keys))[i as int],
        )
        ensures gap_below(old(block(t.used)), t.cap) < t.cap && block(t.used)[gap_below(old(block(t.used)), t.cap) as int] == 0
        ensures aside_s(block(t.used), block(t.keys), t.cap, h, nx(i, t.cap), gap_below(old(block(t.used)), t.cap))
    {
        let c = t.cap;
        ghost let u0 = block(t.used);
        ghost let k0 = block(t.keys);
        gap_of(u0, c);
        ghost let e = gap_below(u0, c);
        aside_all(u0, k0, c, h, nx(i, c), e);
        aside_keep(u0, k0, c, h, nx(i, c), e, i);
        pending_all(u0, k0, c, h, i);
        pending_clear(u0, k0, c, h, i);
        absent_once(u0, k0, c, i);
        tagged_clear(u0, k0, c, h, i);
        view_clear(u0, k0, block(t.vals), c, i);
        count_upd(u0, c, i, 0);
        count_bounds(u0.update(i as int, 0), c);
        t.set_used(i, 0);
        count_same(block(t.used), u0.update(i as int, 0), c);
        view_ext(block(t.used), u0.update(i as int, 0), block(t.keys), block(t.vals), c);
        state_ext(block(t.used), u0.update(i as int, 0), block(t.keys), c, h);
        pending_ext(block(t.used), u0.update(i as int, 0), block(t.keys), c, h, nx(i, c));
        aside_ext(block(t.used), u0.update(i as int, 0), block(t.keys), c, h, nx(i, c), e);
        t.len = t.len - 1;
    }

    // One step of `shift_out`: the entry of used slot `j` placed again at the first empty slot from its
    // home, which it returns.
    @always_inline
    const fn shift_one(t: &mut Table<K, V>, h: &S, j: usize) usize
        requires t.well() && j < t.cap && block(t.used)[j as int] != 0
        requires t.len as int == used_count(block(t.used), t.cap) && distinct_s(block(t.used), block(t.keys), t.cap) && tagged_s(
            block(t.used),
            block(t.keys),
            t.cap,
            h,
        )
        requires pending_s(block(t.used), block(t.keys), t.cap, h, j)
        ensures t.well() && t.cap == old(t.cap) && t.keys == old(t.keys) && t.vals == old(t.vals) && t.used == old(t.used)
        ensures t.len == old(t.len) && t.len as int == used_count(block(t.used), t.cap) && distinct_s(
            block(t.used),
            block(t.keys),
            t.cap,
        ) && tagged_s(block(t.used), block(t.keys), t.cap, h)
        ensures pending_s(block(t.used), block(t.keys), t.cap, h, nx(j, t.cap)) && t.view() == old(t.view())
        ensures |r| r < t.cap && misses_s(
            old(block(t.used)).update(j as int, 0),
            old(block(t.keys)),
            t.cap,
            h,
            &old(block(t.keys))[j as int],
            r,
        )
        ensures |r| block(t.used) == used_upd(
            used_upd(old(block(t.used)), t.cap, j, 0),
            t.cap,
            r,
            tag_s(h, &old(block(t.keys))[j as int]),
        ) && block(t.keys) == old(block(t.keys)).update(r as int, old(block(t.keys))[j as int])
    {
        let c = t.cap;
        ghost let u0 = block(t.used);
        ghost let k0 = block(t.keys);
        ghost let v0 = block(t.vals);
        ghost let d = view_s(u0, k0, v0, c);
        view_at(u0, k0, v0, c, j);
        absent_once(u0, k0, c, j);
        tagged_clear(u0, k0, c, h, j);
        view_clear(u0, k0, v0, c, j);
        pending_clear(u0, k0, c, h, j);
        count_upd(u0, c, j, 0);
        let k = unsafe t.keys[j];
        let v = unsafe t.vals[j];
        t.set_used(j, 0);
        ghost let u1 = block(t.used);
        let hash = h.hash_one(&k);
        let tag = tag_of(hash);
        let r = t.slot_empty(h, &k, hash);
        misses_ext(u1, u0.update(j as int, 0), k0, c, h, &k, r);
        assert u1[r as int] == 0 && misses_s(u1, k0, c, h, &k, r) by {};
        pending_ext(u1, u0.update(j as int, 0), k0, c, h, nx(j, c));
        state_ext(u1, u0.update(j as int, 0), k0, c, h);
        view_ext(u1, u0.update(j as int, 0), k0, v0, c);
        count_same(u1, u0.update(j as int, 0), c);
        pending_place(u1, k0, c, h, nx(j, c), k, r, tag);
        place_distinct(u1, k0, c, k, r, tag);
        tagged_place(u1, k0, c, h, k, r, tag);
        view_place(u1, k0, v0, c, r, tag, k, v);
        count_upd(u1, c, r, tag);
        dict_back(d, k, v);
        unsafe t.keys[r] = k;
        unsafe t.vals[r] = v;
        t.set_used(r, tag);
        count_same(block(t.used), u1.update(r as int, tag), c);
        view_ext(block(t.used), u1.update(r as int, tag), block(t.keys), block(t.vals), c);
        state_ext(block(t.used), u1.update(r as int, tag), block(t.keys), c, h);
        pending_ext(block(t.used), u1.update(r as int, tag), block(t.keys), c, h, nx(j, c));
        return r;
    }

    /// Remove `key`, returning its value (`None` if absent); the stored key is freed.
    pub const fn remove(self: &mut Map<K, V, A, S>, key: &K) Option<V>
        ensures self.view() == old(self.view()).remove(*key)
        ensures |r| r.is_some() == old(self.view()).has(*key)
        ensures |r| old(self.view()).has(*key) ==> r == Some(old(self.view()).get(*key))
    {
        return switch self.remove_entry(key) {
            Some((_, v)) => Some(v),
            None => None,
        };
    }

    /// Remove `key`, returning the stored key and its value (`None` if absent).
    pub const fn remove_entry(self: &mut Map<K, V, A, S>, key: &K) Option<(K, V)>
        ensures self.view() == old(self.view()).remove(*key)
        ensures |r| r.is_some() == old(self.view()).has(*key)
        ensures |r| switch &r {
            Some(kv) => K::equiv(&kv.0, key) && kv.1 == old(self.view()).get(*key),
            None => true,
        }
    {
        let i = self.find(key);
        if i == self.tab.cap {
            assert old(self.view()).remove(*key) == old(self.view()) by {};
            return None;
        }
        remove_equiv(self.view(), block(self.tab.keys)[i as int], *key);
        let k = unsafe self.tab.keys[i];
        let v = unsafe self.tab.vals[i];
        self.vacate(i);
        return Some((k, v));
    }

    /// Keep only the entries for which `keep(key, value)` holds; the others are freed. `keep` runs once
    /// per entry and may change the value. O(capacity).
    pub fn retain<F: fn(&K, &mut V) bool>(self: &mut Map<K, V, A, S>, keep: F)
        ensures self.tab.len <= old(self.tab.len)
    {
        self.retain_with(FnKeep::<F> { f: keep });
    }

    /// `retain` through a keep rule object; `Set::retain` passes one that reads the key only.
    pub(package) fn retain_with<R: MapKeep<K, V>>(self: &mut Map<K, V, A, S>, rule: R)
        ensures self.tab.len <= old(self.tab.len)
    {
        if self.tab.len == 0 {
            return;
        }
        // Start after an empty slot, so every cluster is walked from its first slot: a removal re-places
        // only entries later in the same cluster, which the walk has not reached yet. The map has fewer
        // entries than slots, so the search finds one (`gap_of`).
        gap_of(block(self.tab.used), self.tab.cap);
        ghost let g = gap_below(block(self.tab.used), self.tab.cap);
        let mut e: usize = 0;
        for x in 0..self.tab.cap
            invariant x <= g
        {
            if unsafe self.tab.used[x] == 0 {
                e = x;
                break;
            }
        }
        let c = self.tab.cap;
        let mask = c - 1;
        for k in 0..c
            invariant self.tab.cap == c && e < c && self.tab.len <= old(self.tab.len)
        {
            let i = e.wrapping_add(1).wrapping_add(k) & mask;
            // Each removal moves the next entry of the run, if any, to slot `i`: at most one per entry.
            for _r in 0..c
                invariant self.tab.cap == c && i < c && self.tab.len <= old(self.tab.len)
            {
                if unsafe self.tab.used[i] == 0 || rule.keep(&unsafe self.tab.keys[i], &mut unsafe self.tab.vals[i]) {
                    break;
                }
                // The entry leaves the map before its destructors run, the key's first.
                let _v = unsafe self.tab.vals[i];
                let _k = unsafe self.tab.keys[i];
                self.vacate(i);
            }
        }
    }

    /// The entry for `key`: occupied, or vacant and ready to take a value without a second lookup. An
    /// absent key may grow the table first, so the vacant slot stays valid. The given key is freed when
    /// the entry is occupied (the stored key is kept).
    @always_inline
    pub fn entry(self: &mut Map<K, V, A, S>, key: K) Entry<K, V, A, S>
        panics if self.grow_fails()
    {
        if likely(self.tab.cap != 0) {
            let hash = self.hasher.hash_one(&key);
            let tag = tag_of(hash);
            let i = self.slot_h(&key, hash, tag);
            if unsafe self.tab.used[i] != 0 {
                return Occupied(OccupiedEntry::<K, V, A, S> { map: self, slot: i });
            }
            if likely(!self.needs_grow()) {
                return Vacant(VacantEntry::<K, V, A, S> { map: self, key: key, slot: i, tag: tag });
            }
            absent_of(block(self.tab.used), block(self.tab.keys), self.tab.cap, &self.hasher, &key, i);
            view_absent(block(self.tab.used), block(self.tab.keys), block(self.tab.vals), self.tab.cap, key);
        } else {
            view_zero(block(self.tab.used), block(self.tab.keys), block(self.tab.vals));
            assert !Dict::<K, V>::empty().has(key) by {};
        }
        return self.grown_entry(key);
    }

    // `entry` of absent `key` in a map with no room for it: grow, then its probe ends at an empty slot.
    @noinline
    fn grown_entry(self: &mut Map<K, V, A, S>, key: K) Entry<K, V, A, S>
        requires !self.view().has(key)
        panics if self.grow_fails()
    {
        self.make_room();
        let hash = self.hasher.hash_one(&key);
        let tag = tag_of(hash);
        let i = self.slot_h(&key, hash, tag);
        empty_at(block(self.tab.used), block(self.tab.keys), block(self.tab.vals), self.tab.cap, i, key);
        return Vacant(VacantEntry::<K, V, A, S> { map: self, key: key, slot: i, tag: tag });
    }

    /// Return a mutable reference to `key`'s value, inserting `value` on a single probe when absent.
    @always_inline
    pub fn get_or_insert(self: &mut Map<K, V, A, S>, key: K, value: V) &mut V
        panics if self.grow_fails()
    {
        return self.entry(key).or_insert(value);
    }

    /// Return a mutable reference to `key`'s value, inserting `make()` on a single probe when absent.
    @always_inline
    pub fn get_or_insert_with<F: fn move() V>(self: &mut Map<K, V, A, S>, key: K, make: F) &mut V
        panics if self.grow_fails()
    {
        return self.entry(key).or_insert_with(make);
    }

    /// Move every entry out, leaving the map empty with its storage kept. The entries the iterator does
    /// not yield are freed when it is dropped.
    pub const fn drain(self: &mut Map<K, V, A, S>) MapDrain<K, V, A, S>
        ensures |r| self.view() == Dict::<K, V>::empty() && r.tab.len == old(self.tab.len) && r.idx == 0
    {
        // The map is empty while the drain lives, and gets its slots back, all empty, when it ends: a drain
        // that never ends leaves an empty map.
        let t = self.tab;
        self.tab = Table::<K, V> { keys: null, vals: null, used: null, len: 0, cap: 0 };
        mirrored_zero(block(self.tab.used), 0);
        none_used(block(self.tab.used), block(self.tab.keys), 0, &self.hasher);
        tagged_none(block(self.tab.used), block(self.tab.keys), 0, &self.hasher);
        count_none(block(self.tab.used));
        view_zero(block(self.tab.used), block(self.tab.keys), block(self.tab.vals));
        return MapDrain::<K, V, A, S> { map: self, tab: t, idx: 0 };
    }
}

// Constructors that default-construct the allocator or the hash builder.
extend<K: Hash + Eq, V, A: Allocator, S: BuildHasher + Default> Map<K, V, A, S> {
    /// Empty map backed by an explicit allocator value (a stateful arena/pool handle, or a zero-sized tag).
    pub const fn new_in(alloc: A) Map<K, V, A, S>
        ensures |r| r.view() == Dict::<K, V>::empty()
    {
        return Map::<K, V, A, S>::with_hasher_in(alloc, S::default());
    }
}

extend<K: Hash + Eq, V, A: Allocator + Default, S: BuildHasher> Map<K, V, A, S> {
    /// Empty map using the default allocator and the given hash builder.
    pub const fn with_hasher(hasher: S) Map<K, V, A, S>
        ensures |r| r.view() == Dict::<K, V>::empty()
    {
        return Map::<K, V, A, S>::with_hasher_in(A::default(), hasher);
    }
}

extend<K: Hash + Eq, V, A: Allocator + Default, S: BuildHasher + Default> Map<K, V, A, S> {
    /// An empty map using the default allocator; storage is allocated on the first insert.
    pub const fn new() Map<K, V, A, S>
        ensures |r| r.view() == Dict::<K, V>::empty()
    {
        return Map::<K, V, A, S>::with_hasher_in(A::default(), S::default());
    }
}

// Free the three arrays AND deep-free every stored key/value. Auto-`Free`: the Map is released at scope
// exit. Sound because `get` borrows the value (`&V`) and `remove` moves it out, so each live key/value is
// owned only by its slot. Each occupied key/value `.free()` is a no-op when K / V isn't a Free type.
extend<K: Hash + Eq, V, A: Allocator, S: BuildHasher> Map<K, V, A, S> as Free {
    pub fn free(self: &mut Map<K, V, A, S>) {
        self.drop_all(false);
    }
}

// Build from a list of pairs: `let m: Map<i32, i32> = [(1, 10), (2, 20)].into();` A later pair with the
// same key wins, as it would through `insert`. The slice borrows, so both halves are cloned in.
extend<K: Hash + Eq + Clone, V: Clone, A: Allocator + Default, S: BuildHasher + Default> Map<K, V, A, S> as From<
    [](K, V)
> {
    pub fn from(value: [](K, V)) Map<K, V, A, S> {
        let mut out = Map::<K, V, A, S>::new();
        out.reserve(value.len());
        for i in 0..value.len() {
            let pair = value.at(i);
            out.insert(pair._0.clone(), pair._1.clone());
        }
        return out;
    }
}

extend<K: Hash + Eq, V, A: Allocator + Default, S: BuildHasher + Default> Map<K, V, A, S> as Default {
    pub const fn default() Map<K, V, A, S> {
        return Map::<K, V, A, S>::new();
    }
}

// A deep copy keeps every entry in its slot: no rehash, and the clone iterates in the same order. Built into
// a local `Table` in slot order and wrapped in `Map` once every slot is filled.
extend<K: Hash + Eq + Clone, V: Clone, A: Allocator, S: BuildHasher> Map<K, V, A, S> as Clone {
    pub fn clone(self: &Map<K, V, A, S>) Map<K, V, A, S> {
        let out = self.slot_copy();
        Map::<K, V, A, S>::clone_parts(self, &out);
        return out;
    }
}

extend<K: Hash + Eq + Clone, V: Clone, A: Allocator, S: BuildHasher> Map<K, V, A, S> {
    // A copy of this map with a clone of each entry in its slot: the same slots used, and each key and value
    // kept by its clone.
    fn slot_copy(self: &Map<K, V, A, S>) Map<K, V, A, S>
        ensures |r| r.tab.cap == self.tab.cap && r.tab.len == self.tab.len && r.hasher == self.hasher
        ensures |r| forall y in 0..self.tab.cap {
            block(r.tab.used)[y as int] != 0 == (block(self.tab.used)[y as int] != 0) && (block(r.tab.used)[y as int] != 0 ==> clone_keeps(
                &block(self.tab.keys)[y as int],
                &block(r.tab.keys)[y as int],
            ) && clone_keeps(&block(self.tab.vals)[y as int], &block(r.tab.vals)[y as int]))
        }
    {
        if self.tab.cap == 0 {
            return Map::<K, V, A, S>::with_hasher_in(self.alloc, self.hasher);
        }
        let mut alloc = self.alloc;
        let c = self.tab.cap;
        let mut nt = new_table::<K, V, A>(&mut alloc, c);
        ghost let tk = nt.keys;
        ghost let tv = nt.vals;
        ghost let tu = nt.used;
        for i in 0..c
            invariant nt.well() && nt.cap == c && nt.keys == tk && nt.vals == tv && nt.used == tu
            invariant forall y in 0..c {
                block(nt.used)[y as int] == if y < i {
                    block(self.tab.used)[y as int]
                } else {
                    0u8
                }
            }
            invariant forall y in 0..c {
                block(nt.used)[y as int] != 0 ==> clone_keeps(
                    &block(self.tab.keys)[y as int],
                    &block(nt.keys)[y as int],
                ) && clone_keeps(&block(self.tab.vals)[y as int], &block(nt.vals)[y as int])
            }
        {
            let tag = unsafe self.tab.used[i];
            if tag != 0 {
                let key = (unsafe self.tab.keys[i]).clone();
                let val = (unsafe self.tab.vals[i]).clone();
                keep_take(
                    block(self.tab.keys),
                    block(self.tab.vals),
                    block(nt.used),
                    block(nt.keys),
                    block(nt.vals),
                    c,
                    i,
                    tag,
                    key,
                    val,
                );
                ghost let u_prev = block(nt.used);
                unsafe nt.keys[i] = key;
                unsafe nt.vals[i] = val;
                nt.set_used(i, tag);
                slot_copy_used(u_prev, block(nt.used), block(self.tab.used), c, i, tag);
            }
        }
        nt.len = self.tab.len;
        count_same(block(nt.used), block(self.tab.used), c);
        copy_distinct(block(self.tab.used), block(self.tab.keys), block(nt.used), block(nt.keys), c);
        copy_probed(block(self.tab.used), block(self.tab.keys), block(nt.used), block(nt.keys), c, &self.hasher);
        tagged_copy(block(self.tab.used), block(self.tab.keys), block(nt.used), block(nt.keys), c, &self.hasher);
        return Map::<K, V, A, S> { tab: nt, alloc: alloc, hasher: self.hasher };
    }
}

// Two maps are equal when they hold equivalent keys with equivalent values, whatever their slot order: as
// many entries, each one's key in the other with an equivalent value. Then each entry of the other is one of
// this map's too (`covers`).
extend<K: Hash + Eq, V: Eq, A: Allocator, S: BuildHasher> Map<K, V, A, S> as Eq {
    spec fn equiv(self: &Map<K, V, A, S>, other: &Map<K, V, A, S>) bool {
        return self.tab.len == other.tab.len && forall i in 0..self.tab.cap {
            block(self.tab.used)[i as int] != 0 ==> other.view().has(block(self.tab.keys)[i as int]) && other.view().get(
                block(self.tab.keys)[i as int],
            ).equiv(&block(self.tab.vals)[i as int])
        };
    }

    pub fn eq(self: &Map<K, V, A, S>, other: &Map<K, V, A, S>) bool {
        if self.tab.len != other.tab.len {
            return false;
        }
        for i in 0..self.tab.cap
            invariant forall x in 0..i {
                block(self.tab.used)[x as int] != 0 ==> other.view().has(block(self.tab.keys)[x as int]) && other.view().get(
                    block(self.tab.keys)[x as int],
                ).equiv(&block(self.tab.vals)[x as int])
            }
        {
            if unsafe self.tab.used[i] != 0 {
                let j = other.find(&unsafe self.tab.keys[i]);
                if j == other.tab.cap || unsafe other.tab.vals[j] != unsafe self.tab.vals[i] {
                    return false;
                }
            }
        }
        return true;
    }

    lemma equiv_refl(a: &Map<K, V, A, S>) {
        let (u, k, v, c) = (block(a.tab.used), block(a.tab.keys), block(a.tab.vals), a.tab.cap);
        for i in 0..c
            invariant forall x in 0..i {
                u[x as int] != 0 ==> a.view().has(k[x as int]) && a.view().get(k[x as int]).equiv(&v[x as int])
            }
        {
            if u[i as int] != 0 {
                view_at(u, k, v, c, i);
                V::equiv_refl(&v[i as int]);
            }
        }
    }

    lemma equiv_sym(a: &Map<K, V, A, S>, b: &Map<K, V, A, S>) {
        let (ua, ka, va, ca) = (block(a.tab.used), block(a.tab.keys), block(a.tab.vals), a.tab.cap);
        let (ub, kb, vb, cb) = (block(b.tab.used), block(b.tab.keys), block(b.tab.vals), b.tab.cap);
        view_len(ub, kb, vb, cb, cb);
        for j in 0..cb
            invariant forall y in 0..j {
                ub[y as int] != 0 ==> a.view().has(kb[y as int]) && a.view().get(kb[y as int]).equiv(&vb[y as int])
            }
        {
            if ub[j as int] != 0 {
                view_at(ub, kb, vb, cb, j);
                covers(ua, ka, va, ca, b.view(), kb[j as int]);
                has_slot(ua, ka, va, ca, kb[j as int]);
                slot_of_is(ua, ka, ca, &kb[j as int]);
                let s = slot_of(ua, ka, ca, &kb[j as int]);
                view_at(ua, ka, va, ca, s);
                read_equiv(a.view(), ka[s as int], kb[j as int]);
                read_equiv(b.view(), ka[s as int], kb[j as int]);
                let bv = b.view().get(ka[s as int]);
                V::equiv_sym(&bv, &va[s as int]);
            }
        }
    }

    lemma equiv_trans(a: &Map<K, V, A, S>, b: &Map<K, V, A, S>, c: &Map<K, V, A, S>) {
        let (ua, ka, va, ca) = (block(a.tab.used), block(a.tab.keys), block(a.tab.vals), a.tab.cap);
        let (ub, kb, vb, cb) = (block(b.tab.used), block(b.tab.keys), block(b.tab.vals), b.tab.cap);
        for i in 0..ca
            invariant forall x in 0..i {
                ua[x as int] != 0 ==> c.view().has(ka[x as int]) && c.view().get(ka[x as int]).equiv(&va[x as int])
            }
        {
            if ua[i as int] != 0 {
                has_slot(ub, kb, vb, cb, ka[i as int]);
                slot_of_is(ub, kb, cb, &ka[i as int]);
                let t = slot_of(ub, kb, cb, &ka[i as int]);
                view_at(ub, kb, vb, cb, t);
                read_equiv(b.view(), kb[t as int], ka[i as int]);
                read_equiv(c.view(), kb[t as int], ka[i as int]);
                let cv = c.view().get(kb[t as int]);
                V::equiv_trans(&cv, &vb[t as int], &va[i as int]);
            }
        }
    }
}

extend<K: Hash + Eq + Format, V: Format, A: Allocator, S: BuildHasher> Map<K, V, A, S> as Format {
    /// `{k: v, ...}` in slot order.
    pub fn fmt(self: &Map<K, V, A, S>) String {
        let mut s = String::from_str("{");
        let mut first = true;
        for i in 0..self.tab.cap {
            if unsafe self.tab.used[i] != 0 {
                if !first {
                    s.push_str(", ");
                }
                first = false;
                let ks = (unsafe self.tab.keys[i]).fmt();
                s.push_string(&ks);
                s.push_str(": ");
                let vs = (unsafe self.tab.vals[i]).fmt();
                s.push_string(&vs);
            }
        }
        s.push_str("}");
        return s;
    }
}

/// The slot of a map an `entry` call found: the key is present, or absent with its slot reserved.
pub enum Entry<'a, K: Hash + Eq, V, A: Allocator, S: BuildHasher> {
    Occupied(OccupiedEntry<'a, K, V, A, S>),
    Vacant(VacantEntry<'a, K, V, A, S>),
}

/// A present key's entry; it borrows the map.
pub struct OccupiedEntry<'a, K: Hash + Eq, V, A: Allocator, S: BuildHasher>
    invariant self.slot < self.map.tab.cap && self.map.tab.well() && block(self.map.tab.used)[self.slot as int] != 0
{
    map: &'a mut Map<K, V, A, S>,
    slot: usize,
}

/// An absent key's entry: the key and the empty slot it takes; it borrows the map.
pub struct VacantEntry<'a, K: Hash + Eq, V, A: Allocator, S: BuildHasher>
    invariant self.slot < self.map.tab.cap && self.map.tab.well() && block(self.map.tab.used)[self.slot as int] == 0
    invariant self.tag == tag_s(&self.map.hasher, &self.key)
    invariant self.map.tab.run_misses(&self.map.hasher, &self.key, self.slot)
    invariant fits_load_s(self.map.tab.len as int + 1, self.map.tab.cap as int)
{
    map: &'a mut Map<K, V, A, S>,
    key: K,
    slot: usize,
    tag: u8,
}

extend<'a, K: Hash + Eq, V, A: Allocator, S: BuildHasher> Entry<'a, K, V, A, S> {
    /// The value, inserting `value` first when the key is absent (an unused `value` is freed).
    @always_inline
    pub fn or_insert(self: Entry<'a, K, V, A, S>, value: V) &'a mut V {
        return switch self {
            Occupied(o) => o.into_mut(),
            Vacant(v) => v.insert(value),
        };
    }

    /// The value, inserting `make()` first when the key is absent (`make` runs only then).
    @always_inline
    pub fn or_insert_with<F: fn move() V>(self: Entry<'a, K, V, A, S>, make: F) &'a mut V {
        return switch self {
            Occupied(o) => o.into_mut(),
            Vacant(v) => v.insert(make()),
        };
    }

    /// Run `f` on the value when the key is present, then hand the entry back.
    @always_inline
    pub fn and_modify<F: fn(&mut V)>(self: Entry<'a, K, V, A, S>, f: F) Entry<'a, K, V, A, S> {
        return switch self {
            Occupied(o) => {
                f(&mut unsafe o.map.tab.vals[o.slot]);
                Occupied(o)
            },
            Vacant(v) => Vacant(v),
        };
    }

    /// The key: the stored one when present, the given one when absent.
    @always_inline
    pub const fn key(self: &Entry<'a, K, V, A, S>) &K {
        return switch self {
            Occupied(o) => &unsafe o.map.tab.keys[o.slot],
            Vacant(v) => &v.key,
        };
    }
}

extend<'a, K: Hash + Eq, V: Default, A: Allocator, S: BuildHasher> Entry<'a, K, V, A, S> {
    /// The value, inserting `V::default()` first when the key is absent.
    @always_inline
    pub fn or_default(self: Entry<'a, K, V, A, S>) &'a mut V {
        return switch self {
            Occupied(o) => o.into_mut(),
            Vacant(v) => v.insert(V::default()),
        };
    }
}

extend<'a, K: Hash + Eq, V, A: Allocator, S: BuildHasher> OccupiedEntry<'a, K, V, A, S> {
    /// The stored key.
    @always_inline
    pub const fn key(self: &OccupiedEntry<'a, K, V, A, S>) &K {
        return &unsafe self.map.tab.keys[self.slot];
    }

    /// The value.
    @always_inline
    pub const fn get(self: &OccupiedEntry<'a, K, V, A, S>) &V {
        return &unsafe self.map.tab.vals[self.slot];
    }

    /// The value, writable.
    @always_inline
    pub const fn get_mut(self: &mut OccupiedEntry<'a, K, V, A, S>) &mut V {
        return &mut unsafe self.map.tab.vals[self.slot];
    }

    /// The value, writable, for as long as the map borrow lasts.
    @always_inline
    pub fn into_mut(self: OccupiedEntry<'a, K, V, A, S>) &'a mut V {
        return switch self {
            OccupiedEntry { map: map, slot: slot } => &mut unsafe map.tab.vals[slot],
        };
    }

    /// Replace the value, returning the old one.
    pub const fn insert(self: &mut OccupiedEntry<'a, K, V, A, S>, value: V) V {
        let old = unsafe self.map.tab.vals[self.slot];
        unsafe self.map.tab.vals[self.slot] = value;
        return old;
    }

    /// Remove the entry, returning its value; the stored key is freed.
    pub fn remove(self: OccupiedEntry<'a, K, V, A, S>) V {
        return switch self {
            OccupiedEntry { map: map, slot: slot } => {
                let v = unsafe map.tab.vals[slot];
                // The stored key drops at the end, after the entry left the map.
                let _stored = unsafe map.tab.keys[slot];
                map.vacate(slot);
                v
            },
        };
    }

    /// Remove the entry, returning its key and value.
    pub fn remove_entry(self: OccupiedEntry<'a, K, V, A, S>) (K, V) {
        switch self {
            OccupiedEntry { map: map, slot: slot } => {
                let k = unsafe map.tab.keys[slot];
                let v = unsafe map.tab.vals[slot];
                map.vacate(slot);
                return (k, v);
            },
        }
    }
}

extend<'a, K: Hash + Eq, V, A: Allocator, S: BuildHasher> VacantEntry<'a, K, V, A, S> {
    /// The key the entry would insert.
    pub const fn key(self: &VacantEntry<'a, K, V, A, S>) &K {
        return &self.key;
    }

    /// Give the key back without inserting.
    @always_inline
    pub fn into_key(self: VacantEntry<'a, K, V, A, S>) K {
        return switch self {
            VacantEntry { map: map, key: key, slot: slot, tag: tag } => key,
        };
    }

    /// Store the key with `value` in the reserved slot; the value, writable, for as long as the map
    /// borrow lasts.
    @always_inline
    pub fn insert(self: VacantEntry<'a, K, V, A, S>, value: V) &'a mut V {
        return switch self {
            VacantEntry { map: map, key: key, slot: slot, tag: tag } => {
                map.put_new(slot, tag, key, value);
                &mut unsafe map.tab.vals[slot]
            },
        };
    }
}

/// Borrowing cursors over a Map. `for k in m.keys()` / `for v in m.values()` visit each occupied entry
/// (in slot order; `next_back` from the far end). Each borrows the Map, which must outlive the iteration.
pub struct MapKeys<'a, K> {
    pub keys: *const K,
    pub used: *const u8,
    pub idx: usize, // the next slot from the front
    pub cap: usize, // one past the next slot from the back
    left: usize, // entries not yet yielded
}

/// Iterator over a map's values in slot order; borrows the map.
pub struct MapValues<'a, V> {
    pub vals: *const V,
    pub used: *const u8,
    pub idx: usize,
    pub cap: usize,
    left: usize,
}

/// Iterator over a map's values, writable, in slot order; borrows the map mutably.
pub struct MapValuesMut<'a, V>
    invariant self.idx <= self.cap
{
    vals: *mut V,
    used: *const u8,
    idx: usize,
    cap: usize,
    left: usize,
}

/// Iterator over a map's `(key, value)` pairs in slot order; borrows the map.
pub struct MapIter<'a, K, V>
    invariant self.idx <= self.cap
{
    keys: *const K,
    vals: *const V,
    used: *const u8,
    idx: usize,
    cap: usize,
    left: usize,
}

/// Iterator over a map's `(key, writable value)` pairs in slot order; borrows the map mutably.
pub struct MapIterMut<'a, K, V>
    invariant self.idx <= self.cap
{
    keys: *const K,
    vals: *mut V,
    used: *const u8,
    idx: usize,
    cap: usize,
    left: usize,
}

/// The entries of a map moved out one by one (`Map::drain`); dropping it frees the rest and leaves the
/// map empty.
pub struct MapDrain<'a, K: Hash + Eq, V, A: Allocator, S: BuildHasher>
    invariant self.tab.well() && self.tab.len as int == used_count(block(self.tab.used), self.tab.cap)
    invariant self.idx <= self.tab.cap
    invariant owns_array::<K, A>(self.tab.keys, self.tab.cap) && owns_array::<V, A>(self.tab.vals, self.tab.cap) && owns_array::<
        u8,
        A
    >(self.tab.used, used_bytes(self.tab.cap))
{
    map: &'a mut Map<K, V, A, S>, // empty while the drain lives
    tab: Table<K, V>, // the map's slots: the entries not taken yet
    idx: usize,
}

extend<K: Hash + Eq, V, A: Allocator, S: BuildHasher> Map<K, V, A, S> {
    /// A cursor over the keys (`&K`).
    pub const fn keys(self: &Map<K, V, A, S>) MapKeys<K>
        ensures |r| r.idx == 0 && r.cap == self.tab.cap && r.left == self.tab.len
    {
        return MapKeys::<K> { keys: self.tab.keys, used: self.tab.used, idx: 0, cap: self.tab.cap, left: self.tab.len };
    }

    /// A cursor over the values (`&V`).
    pub const fn values(self: &Map<K, V, A, S>) MapValues<V>
        ensures |r| r.idx == 0 && r.cap == self.tab.cap && r.left == self.tab.len
    {
        return MapValues::<V> {
            vals: self.tab.vals,
            used: self.tab.used,
            idx: 0,
            cap: self.tab.cap,
            left: self.tab.len,
        };
    }

    /// A cursor over the values, writable (`&mut V`).
    pub const fn values_mut(self: &mut Map<K, V, A, S>) MapValuesMut<V>
        ensures |r| r.idx == 0 && r.cap == self.tab.cap && r.left == self.tab.len
    {
        return MapValuesMut::<V> {
            vals: self.tab.vals,
            used: self.tab.used,
            idx: 0,
            cap: self.tab.cap,
            left: self.tab.len,
        };
    }

    /// A cursor over the `(&K, &V)` pairs.
    pub const fn iter(self: &Map<K, V, A, S>) MapIter<K, V>
        ensures |r| r.idx == 0 && r.cap == self.tab.cap && r.left == self.tab.len
    {
        return MapIter::<K, V> {
            keys: self.tab.keys,
            vals: self.tab.vals,
            used: self.tab.used,
            idx: 0,
            cap: self.tab.cap,
            left: self.tab.len,
        };
    }

    /// A cursor over the `(&K, &mut V)` pairs.
    pub const fn iter_mut(self: &mut Map<K, V, A, S>) MapIterMut<K, V>
        ensures |r| r.idx == 0 && r.cap == self.tab.cap && r.left == self.tab.len
    {
        return MapIterMut::<K, V> {
            keys: self.tab.keys,
            vals: self.tab.vals,
            used: self.tab.used,
            idx: 0,
            cap: self.tab.cap,
            left: self.tab.len,
        };
    }
}

// The cursor steps shared by the iterators: the next occupied slot from the front or the back,
// skipping empty 16-slot groups in one SIMD compare.
const fn map_step_front(used: *const u8, idx: &mut usize, cap: usize) Option<usize>
    ensures |r| old(*idx) >= cap ==> r.is_none() && *idx == old(*idx)
    ensures |r| old(*idx) < cap ==> *idx > old(*idx) && *idx <= cap && (r.is_none() ==> *idx == cap)
    ensures |r| switch r {
        Some(i) => old(*idx) <= i && i < cap && *idx == i + 1,
        None => true,
    }
{
    let zero = Simd::<u8, 16>::splat(0);
    while *idx < cap && cap - *idx >= GROUP_WIDTH
        invariant *idx >= old(*idx) && (*idx <= cap || *idx == old(*idx))
    {
        let grp = unsafe load_unaligned::<u8, 16>(used + *idx);
        let nz = grp.not_equal(zero).to_bits();
        if nz != 0 {
            let off = nz.trailing_zeros();
            ctz_u16_bound(nz);
            let i = *idx + off;
            *idx = i + 1;
            return Some(i);
        }
        *idx = *idx + GROUP_WIDTH;
    }
    while *idx < cap
        invariant *idx >= old(*idx) && (*idx <= cap || *idx == old(*idx))
    {
        let i = *idx;
        *idx = i + 1;
        if unsafe used[i] != 0 {
            return Some(i);
        }
    }
    return None;
}

const fn map_step_back(used: *const u8, idx: usize, cap: &mut usize) Option<usize>
    ensures |r| old(*cap) <= idx ==> r.is_none() && *cap == old(*cap)
    ensures |r| old(*cap) > idx ==> *cap < old(*cap) && *cap >= idx && (r.is_none() ==> *cap == idx)
    ensures |r| switch r {
        Some(i) => idx <= i && i < old(*cap) && *cap == i,
        None => true,
    }
{
    let zero = Simd::<u8, 16>::splat(0);
    while *cap > idx && *cap - idx >= GROUP_WIDTH
        invariant *cap <= old(*cap) && (*cap >= idx || *cap == old(*cap))
    {
        let base = *cap - GROUP_WIDTH;
        let grp = unsafe load_unaligned::<u8, 16>(used + base);
        let nz = grp.not_equal(zero).to_bits();
        if nz != 0 {
            let lz = nz.leading_zeros();
            clz_u16_bound(nz);
            let i = base + (63 - lz);
            *cap = i;
            return Some(i);
        }
        *cap = base;
    }
    while *cap > idx
        invariant *cap <= old(*cap) && (*cap >= idx || *cap == old(*cap))
    {
        *cap = *cap - 1;
        if unsafe used[*cap] != 0 {
            return Some(*cap);
        }
    }
    return None;
}

extend<'a, K> MapKeys<'a, K> as Iterator<&'a K> {
    pub const fn next(self: &mut MapKeys<'a, K>) Option<&'a K>
        ensures |r| old(self.idx) >= self.cap ==> r.is_none() && self.idx == old(self.idx)
        ensures |r| old(self.idx) < self.cap ==> self.idx > old(self.idx) && self.idx <= self.cap && self.left <= old(self.left)
    {
        return switch map_step_front(self.used, &mut self.idx, self.cap) {
            Some(i) => {
                if self.left > 0 {
                    self.left = self.left - 1;
                }
                Some(unsafe &*(self.keys + i))
            },
            None => Option::<&'a K>::None,
        };
    }

    pub const fn size_hint(self: &MapKeys<'a, K>) (usize, Option<usize>)
        ensures |r| r.0 == self.left && r.1 == Option::<usize>::Some(self.left)
    {
        return (self.left, Option::<usize>::Some(self.left));
    }
}

extend<'a, K> MapKeys<'a, K> as DoubleEndedIterator<&'a K> {
    pub const fn next_back(self: &mut MapKeys<'a, K>) Option<&'a K>
        ensures |r| old(self.cap) <= self.idx ==> r.is_none() && self.cap == old(self.cap)
        ensures |r| old(self.cap) > self.idx ==> self.cap < old(self.cap) && self.cap >= self.idx && self.left <= old(self.left)
    {
        return switch map_step_back(self.used, self.idx, &mut self.cap) {
            Some(i) => {
                if self.left > 0 {
                    self.left = self.left - 1;
                }
                Some(unsafe &*(self.keys + i))
            },
            None => Option::<&'a K>::None,
        };
    }
}

extend<'a, V> MapValues<'a, V> as Iterator<&'a V> {
    pub const fn next(self: &mut MapValues<'a, V>) Option<&'a V>
        ensures |r| old(self.idx) >= self.cap ==> r.is_none() && self.idx == old(self.idx)
        ensures |r| old(self.idx) < self.cap ==> self.idx > old(self.idx) && self.idx <= self.cap && self.left <= old(self.left)
    {
        return switch map_step_front(self.used, &mut self.idx, self.cap) {
            Some(i) => {
                if self.left > 0 {
                    self.left = self.left - 1;
                }
                Some(unsafe &*(self.vals + i))
            },
            None => Option::<&'a V>::None,
        };
    }

    pub const fn size_hint(self: &MapValues<'a, V>) (usize, Option<usize>)
        ensures |r| r.0 == self.left && r.1 == Option::<usize>::Some(self.left)
    {
        return (self.left, Option::<usize>::Some(self.left));
    }
}

extend<'a, V> MapValues<'a, V> as DoubleEndedIterator<&'a V> {
    pub const fn next_back(self: &mut MapValues<'a, V>) Option<&'a V>
        ensures |r| old(self.cap) <= self.idx ==> r.is_none() && self.cap == old(self.cap)
        ensures |r| old(self.cap) > self.idx ==> self.cap < old(self.cap) && self.cap >= self.idx && self.left <= old(self.left)
    {
        return switch map_step_back(self.used, self.idx, &mut self.cap) {
            Some(i) => {
                if self.left > 0 {
                    self.left = self.left - 1;
                }
                Some(unsafe &*(self.vals + i))
            },
            None => Option::<&'a V>::None,
        };
    }
}

extend<'a, V> MapValuesMut<'a, V> as Iterator<&'a mut V> {
    pub fn next(self: &mut MapValuesMut<'a, V>) Option<&'a mut V>
        ensures |r| old(self.idx) >= self.cap ==> r.is_none() && self.idx == old(self.idx)
        ensures |r| old(self.idx) < self.cap ==> self.idx > old(self.idx) && self.idx <= self.cap && self.left <= old(self.left)
    {
        return switch map_step_front(self.used, &mut self.idx, self.cap) {
            Some(i) => {
                if self.left > 0 {
                    self.left = self.left - 1;
                }
                Some(unsafe &mut *(self.vals + i))
            },
            None => Option::<&'a mut V>::None,
        };
    }

    pub fn size_hint(self: &MapValuesMut<'a, V>) (usize, Option<usize>)
        ensures |r| r.0 == self.left && r.1 == Option::<usize>::Some(self.left)
    {
        return (self.left, Option::<usize>::Some(self.left));
    }
}

extend<'a, V> MapValuesMut<'a, V> as DoubleEndedIterator<&'a mut V> {
    pub fn next_back(self: &mut MapValuesMut<'a, V>) Option<&'a mut V>
        ensures |r| old(self.cap) <= self.idx ==> r.is_none() && self.cap == old(self.cap)
        ensures |r| old(self.cap) > self.idx ==> self.cap < old(self.cap) && self.cap >= self.idx && self.left <= old(self.left)
    {
        return switch map_step_back(self.used, self.idx, &mut self.cap) {
            Some(i) => {
                if self.left > 0 {
                    self.left = self.left - 1;
                }
                Some(unsafe &mut *(self.vals + i))
            },
            None => Option::<&'a mut V>::None,
        };
    }
}

extend<'a, K, V> MapIter<'a, K, V> as Iterator<(&'a K, &'a V)> {
    pub const fn next(self: &mut MapIter<'a, K, V>) Option<(&'a K, &'a V)>
        ensures |r| old(self.idx) >= self.cap ==> r.is_none() && self.idx == old(self.idx)
        ensures |r| old(self.idx) < self.cap ==> self.idx > old(self.idx) && self.idx <= self.cap && self.left <= old(self.left)
    {
        return switch map_step_front(self.used, &mut self.idx, self.cap) {
            Some(i) => {
                if self.left > 0 {
                    self.left = self.left - 1;
                }
                Some((unsafe &*(self.keys + i), unsafe &*(self.vals + i)))
            },
            None => Option::<(&'a K, &'a V)>::None,
        };
    }

    pub const fn size_hint(self: &MapIter<'a, K, V>) (usize, Option<usize>)
        ensures |r| r.0 == self.left && r.1 == Option::<usize>::Some(self.left)
    {
        return (self.left, Option::<usize>::Some(self.left));
    }
}

extend<'a, K, V> MapIter<'a, K, V> as DoubleEndedIterator<(&'a K, &'a V)> {
    pub const fn next_back(self: &mut MapIter<'a, K, V>) Option<(&'a K, &'a V)>
        ensures |r| old(self.cap) <= self.idx ==> r.is_none() && self.cap == old(self.cap)
        ensures |r| old(self.cap) > self.idx ==> self.cap < old(self.cap) && self.cap >= self.idx && self.left <= old(self.left)
    {
        return switch map_step_back(self.used, self.idx, &mut self.cap) {
            Some(i) => {
                if self.left > 0 {
                    self.left = self.left - 1;
                }
                Some((unsafe &*(self.keys + i), unsafe &*(self.vals + i)))
            },
            None => Option::<(&'a K, &'a V)>::None,
        };
    }
}

extend<'a, K, V> MapIterMut<'a, K, V> as Iterator<(&'a K, &'a mut V)> {
    pub fn next(self: &mut MapIterMut<'a, K, V>) Option<(&'a K, &'a mut V)>
        ensures |r| old(self.idx) >= self.cap ==> r.is_none() && self.idx == old(self.idx)
        ensures |r| old(self.idx) < self.cap ==> self.idx > old(self.idx) && self.idx <= self.cap && self.left <= old(self.left)
    {
        return switch map_step_front(self.used, &mut self.idx, self.cap) {
            Some(i) => {
                if self.left > 0 {
                    self.left = self.left - 1;
                }
                Some((unsafe &*(self.keys + i), unsafe &mut *(self.vals + i)))
            },
            None => Option::<(&'a K, &'a mut V)>::None,
        };
    }

    pub fn size_hint(self: &MapIterMut<'a, K, V>) (usize, Option<usize>)
        ensures |r| r.0 == self.left && r.1 == Option::<usize>::Some(self.left)
    {
        return (self.left, Option::<usize>::Some(self.left));
    }
}

extend<'a, K, V> MapIterMut<'a, K, V> as DoubleEndedIterator<(&'a K, &'a mut V)> {
    pub fn next_back(self: &mut MapIterMut<'a, K, V>) Option<(&'a K, &'a mut V)>
        ensures |r| old(self.cap) <= self.idx ==> r.is_none() && self.cap == old(self.cap)
        ensures |r| old(self.cap) > self.idx ==> self.cap < old(self.cap) && self.cap >= self.idx && self.left <= old(self.left)
    {
        return switch map_step_back(self.used, self.idx, &mut self.cap) {
            Some(i) => {
                if self.left > 0 {
                    self.left = self.left - 1;
                }
                Some((unsafe &*(self.keys + i), unsafe &mut *(self.vals + i)))
            },
            None => Option::<(&'a K, &'a mut V)>::None,
        };
    }
}

extend<K: Hash + Eq, V, A: Allocator, S: BuildHasher> MapDrain<K, V, A, S> as Iterator<(K, V)> {
    pub fn next(self: &mut MapDrain<K, V, A, S>) Option<(K, V)>
        ensures |r| r.is_none() ==> self.idx == self.tab.cap && self.tab.len == old(self.tab.len)
        ensures |r| r.is_some() ==> self.idx > old(self.idx) && self.idx <= self.tab.cap && self.tab.len == old(self.tab.len) - 1
    {
        for i in self.idx..self.tab.cap {
            if unsafe self.tab.used[i] != 0 {
                self.idx = i + 1;
                ghost let u0 = block(self.tab.used);
                count_upd(u0, self.tab.cap, i, 0);
                count_bounds(u0.update(i as int, 0), self.tab.cap);
                self.tab.set_used(i, 0);
                count_same(block(self.tab.used), u0.update(i as int, 0), self.tab.cap);
                self.tab.len = self.tab.len - 1;
                return Some((unsafe self.tab.keys[i], unsafe self.tab.vals[i]));
            }
        }
        self.idx = self.tab.cap;
        return None;
    }

    pub fn size_hint(self: &MapDrain<K, V, A, S>) (usize, Option<usize>)
        ensures |r| r.0 == self.tab.len && r.1 == Option::<usize>::Some(self.tab.len)
    {
        return (self.tab.len, Option::<usize>::Some(self.tab.len));
    }
}

extend<K: Hash + Eq, V, A: Allocator, S: BuildHasher> MapDrain<K, V, A, S> as Free {
    pub fn free(self: &mut MapDrain<K, V, A, S>)
        ensures self.tab.cap > 0 ==> self.map.view() == Dict::<K, V>::empty()
    {
        // The entries not taken, then the slots back to the map, empty.
        let t = self.tab;
        drop_entries(&t);
        if t.cap > 0 {
            self.map.tab = emptied(t);
            count_zero(block(self.map.tab.used), self.map.tab.cap);
            none_used(block(self.map.tab.used), block(self.map.tab.keys), self.map.tab.cap, &self.map.hasher);
            tagged_none(block(self.map.tab.used), block(self.map.tab.keys), self.map.tab.cap, &self.map.hasher);
            view_none(block(self.map.tab.used), block(self.map.tab.keys), block(self.map.tab.vals), self.map.tab.cap);
        }
    }
}
