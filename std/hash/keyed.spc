// Keyed hashing for hash tables whose keys come from untrusted input. Import with
// `import std::hash::keyed;` and build a map with `Map::<K, V, Global, keyed::KeyedHash>::with_hasher(
// keyed::KeyedHash::random())`.
//
// The prelude's `DefaultHash` is deterministic and unkeyed: anyone who knows it can choose keys that
// share a slot, and every operation on such a map probes linearly in its size. `KeyedHash` hashes with
// SipHash-1-3 under a 128-bit secret key, so colliding keys cannot be chosen without the key; the map's
// operations stay O(1) on average. The key comes from an explicit argument (`with_key`) or from the
// operating system's entropy (`random`). The output is NOT stable across processes or releases: never
// store it or send it.
//
// SipHash is Aumasson and Bernstein's pseudorandom function ("SipHash: a fast short-input PRF",
// INDOCRYPT 2012); `SipHasher<C, D>` runs C compression rounds per 8-byte block and D finalization
// rounds. SipHash-2-4 is the paper's conservative choice; SipHash-1-3 (what `KeyedHash` uses, as Rust's
// HashMap does) halves the per-block cost and keeps the flooding resistance a hash table needs.
//
// Cost: one compression per 8 bytes of key plus D rounds at `finish`; no allocation. Thread safety: the
// hashers and the builder are plain values. `random` reads the process key with an acquire load, and
// publishes it once with a compare-and-swap; it never blocks.

import atomic;
import std::platform::entropy as entropy;
import std::spec::seq as *;

/// SipHash with C compression rounds and D finalization rounds over a 128-bit key, as a `Hasher`:
/// `write` of any split of a byte stream gives the same digest as one `write` of the whole stream.
pub struct SipHasher<const C: u32, const D: u32>
    invariant self.ntail < 8 && self.tail >> (8 * self.ntail) as u64 == 0
{
    v0: u64,
    v1: u64,
    v2: u64,
    v3: u64,
    tail: u64, // the pending bytes of a partial block, little-endian
    ntail: u32, // how many: 0 to 7
    len: u64, // bytes written, modulo 2^64 (the finalization uses the low byte)
}

// Taking bytes from `i`: byte `i`, then the rest.
lemma took_step<const C: u32, const D: u32>(s: SipHasher<C, D>, b: Seq<u8>, i: int)
    requires s.ntail < 8 && 0 <= i && i < b.len()
    ensures s.took_all(b, i) == s.took(b[i]).took_all(b, i + 1)
{}

// Eight bytes taken from an empty block: one compression of their word, the block empty again.
lemma took8<const C: u32, const D: u32>(s: SipHasher<C, D>, b: Seq<u8>, i: int)
    requires s.ntail == 0 && s.tail == 0 && 0 <= i && i + 8 <= b.len()
    ensures s.took_all(b, i) == s.compressed(le_word(b, i, 8)).took_all(b, i + 8)
{
    let mut k: int = 0;
    assert s == s.with_block(0, 0) by {};
    while k < 7
        invariant 0 <= k && k <= 7
        invariant s.took_all(b, i) == s.with_block(le_word(b, i, k), k as u32).took_all(b, i + k)
        decreases 7 - k
    {
        k += 1;
    }
    took_step(s.with_block(le_word(b, i, 7), 7), b, i + 7);
}

// The word of 8 bytes `b[i..i + 8]` equals `u64::from_le_bytes` of those bytes.
lemma le_word_from_bytes(b: Seq<u8>, i: int, a: [u8; 8])
    requires 0 <= i && i + 8 <= b.len()
    requires a[0] == b[i] && a[1] == b[i + 1] && a[2] == b[i + 2] && a[3] == b[i + 3] && a[4] == b[i + 4] && a[5] == b[i + 5] && a[6] == b[i + 6] && a[7] == b[i + 7]
    ensures u64::from_le_bytes(a) == le_word(b, i, 8)
{
    assert le_word(b, i, 0) == 0 by {};
    assert le_word(b, i, 1) == a[0] as u64 by {};
    assert le_word(b, i, 2) == (le_word(b, i, 1) | a[1] as u64 << 8) by {};
    assert le_word(b, i, 3) == (le_word(b, i, 2) | a[2] as u64 << 16) by {};
    assert le_word(b, i, 4) == (le_word(b, i, 3) | a[3] as u64 << 24) by {};
    assert le_word(b, i, 5) == (le_word(b, i, 4) | a[4] as u64 << 32) by {};
    assert le_word(b, i, 6) == (le_word(b, i, 5) | a[5] as u64 << 40) by {};
    assert le_word(b, i, 7) == (le_word(b, i, 6) | a[6] as u64 << 48) by {};
    assert le_word(b, i, 8) == (le_word(b, i, 7) | a[7] as u64 << 56) by {};
}

/// The variant `KeyedHash` uses.
pub type SipHasher13 = SipHasher<1, 3>;

/// The paper's conservative variant.
pub type SipHasher24 = SipHasher<2, 4>;

extend<const C: u32, const D: u32> SipHasher<C, D> {
    /// A hasher under the key `(k0, k1)`, the key's two little-endian halves.
    pub const fn new(k0: u64, k1: u64) SipHasher<C, D> {
        return SipHasher::<C, D> {
            v0: k0 ^ 0x736f6d6570736575,
            v1: k1 ^ 0x646f72616e646f6d,
            v2: k0 ^ 0x6c7967656e657261,
            v3: k1 ^ 0x7465646279746573,
            tail: 0,
            ntail: 0,
            len: 0,
        };
    }

    // The state after one SipRound (`round`).
    spec fn rounded(self: &SipHasher<C, D>) SipHasher<C, D> {
        let a0 = self.v0.wrapping_add(self.v1);
        let a1 = self.v1.rotate_left(13) ^ a0;
        let b0 = a0.rotate_left(32);
        let a2 = self.v2.wrapping_add(self.v3);
        let a3 = self.v3.rotate_left(16) ^ a2;
        let c0 = b0.wrapping_add(a3);
        let b3 = a3.rotate_left(21) ^ c0;
        let b2 = a2.wrapping_add(a1);
        let b1 = a1.rotate_left(17) ^ b2;
        return SipHasher::<C, D> {
            v0: c0,
            v1: b1,
            v2: b2.rotate_left(32),
            v3: b3,
            tail: self.tail,
            ntail: self.ntail,
            len: self.len,
        };
    }

    // This state with pending block `tail` of `ntail` bytes.
    spec fn with_block(self: &SipHasher<C, D>, tail: u64, ntail: u32) SipHasher<C, D> {
        return SipHasher::<C, D> {
            v0: self.v0,
            v1: self.v1,
            v2: self.v2,
            v3: self.v3,
            tail: tail,
            ntail: ntail,
            len: self.len,
        };
    }

    // The state after `c` rounds.
    spec fn rounds(self: &SipHasher<C, D>, c: u32) SipHasher<C, D>
        decreases c
    {
        return if c == 0 {
            *self
        } else {
            self.rounds(c - 1).rounded()
        };
    }

    // The state after `compress(m)`: the rounds read only the four words.
    spec fn compressed(self: &SipHasher<C, D>, m: u64) SipHasher<C, D> {
        let r = SipHasher::<C, D> { v0: self.v0, v1: self.v1, v2: self.v2, v3: self.v3 ^ m, tail: 0, ntail: 0, len: 0 }.rounds(
            C,
        );
        return SipHasher::<C, D> {
            v0: r.v0 ^ m,
            v1: r.v1,
            v2: r.v2,
            v3: r.v3,
            tail: self.tail,
            ntail: self.ntail,
            len: self.len,
        };
    }

    // The state after taking byte `b` into the pending block: a full block compresses.
    spec fn took(self: &SipHasher<C, D>, b: u8) SipHasher<C, D>
        requires self.ntail < 8
    {
        let t = self.tail | b as u64 << (8 * self.ntail) as u64;
        if self.ntail == 7 {
            let c = SipHasher::<C, D> {
                v0: self.v0,
                v1: self.v1,
                v2: self.v2,
                v3: self.v3,
                tail: 0,
                ntail: 0,
                len: self.len,
            }.compressed(t);
            return c;
        }
        return SipHasher::<C, D> {
            v0: self.v0,
            v1: self.v1,
            v2: self.v2,
            v3: self.v3,
            tail: t,
            ntail: self.ntail + 1,
            len: self.len,
        };
    }

    // The state after taking bytes `b[i..]`.
    spec fn took_all(self: &SipHasher<C, D>, b: Seq<u8>, i: int) SipHasher<C, D>
        requires 0 <= i && i <= b.len() && self.ntail < 8
        decreases b.len() - i
    {
        return if i == b.len() {
            *self
        } else {
            self.took(b[i]).took_all(b, i + 1)
        };
    }

    @always_inline
    const fn round(self: &mut SipHasher<C, D>)
        ensures *self == old(*self).rounded()
    {
        self.v0 = self.v0.wrapping_add(self.v1);
        self.v1 = self.v1.rotate_left(13);
        self.v1 = self.v1 ^ self.v0;
        self.v0 = self.v0.rotate_left(32);
        self.v2 = self.v2.wrapping_add(self.v3);
        self.v3 = self.v3.rotate_left(16);
        self.v3 = self.v3 ^ self.v2;
        self.v0 = self.v0.wrapping_add(self.v3);
        self.v3 = self.v3.rotate_left(21);
        self.v3 = self.v3 ^ self.v0;
        self.v2 = self.v2.wrapping_add(self.v1);
        self.v1 = self.v1.rotate_left(17);
        self.v1 = self.v1 ^ self.v2;
        self.v2 = self.v2.rotate_left(32);
    }

    // Absorb one 8-byte block.
    @always_inline
    const fn compress(self: &mut SipHasher<C, D>, m: u64)
        ensures *self == old(*self).compressed(m)
    {
        self.v3 = self.v3 ^ m;
        ghost let t = SipHasher::<C, D> {
            v0: self.v0,
            v1: self.v1,
            v2: self.v2,
            v3: self.v3,
            tail: 0,
            ntail: 0,
            len: 0,
        };
        let mut k: u32 = 0;
        while k < C
            invariant k <= C && self.tail == old(self.tail) && self.ntail == old(self.ntail) && self.len == old(self.len)
            invariant self.v0 == t.rounds(k).v0 && self.v1 == t.rounds(k).v1 && self.v2 == t.rounds(k).v2 && self.v3 == t.rounds(
                k,
            ).v3
        {
            self.round();
            k += 1;
        }
        self.v0 = self.v0 ^ m;
    }
}

extend<const C: u32, const D: u32> SipHasher<C, D> {
    // Take byte `b` into the pending block; a full block compresses.
    @always_inline
    const fn take(self: &mut SipHasher<C, D>, b: u8)
        ensures *self == old(*self).took(b)
    {
        let t = self.tail | b as u64 << (8 * self.ntail) as u64;
        if self.ntail == 7 {
            self.tail = 0;
            self.ntail = 0;
            self.compress(t);
        } else {
            self.tail = t;
            self.ntail += 1;
        }
    }

    // Complete a pending partial block from the first bytes of `bytes`: how many it took.
    @always_inline
    const fn fill(self: &mut SipHasher<C, D>, bytes: []u8) usize
        ensures |r| r <= bytes.len() && (r < bytes.len() ==> self.ntail == 0 && self.tail == 0)
        ensures |r| self.took_all(bytes.view(), r as int) == old(*self).took_all(bytes.view(), 0)
    {
        let n = bytes.len;
        let mut i: usize = 0;
        while self.ntail != 0 && i < n
            invariant i <= n && n == bytes.len()
            invariant self.took_all(bytes.view(), i as int) == old(*self).took_all(bytes.view(), 0)
        {
            took_step(*self, bytes.view(), i as int);
            self.take(unsafe bytes.ptr[i]);
            i += 1;
        }
        return i;
    }

    // Keep the last bytes `bytes[i..]` as the pending block: they fill no block.
    @always_inline
    const fn keep(self: &mut SipHasher<C, D>, bytes: []u8, i0: usize)
        requires i0 <= bytes.len() && self.ntail as int + (bytes.len() - i0) as int < 8
        ensures *self == old(*self).took_all(bytes.view(), i0 as int)
    {
        let n = bytes.len;
        let mut i = i0;
        while i < n
            invariant i0 <= i && i <= n && n == bytes.len() && self.ntail as int + (n - i) as int < 8
            invariant self.tail >> (8 * self.ntail) as u64 == 0
            invariant self.took_all(bytes.view(), i as int) == old(*self).took_all(bytes.view(), i0 as int)
        {
            took_step(*self, bytes.view(), i as int);
            self.tail = self.tail | (unsafe bytes.ptr[i]) as u64 << (8 * self.ntail) as u64;
            self.ntail += 1;
            i += 1;
        }
    }

    // Compress the 8 bytes `bytes[i..i + 8]` with no block pending.
    @always_inline
    const fn take_block(self: &mut SipHasher<C, D>, bytes: []u8, i: usize)
        requires self.ntail == 0 && self.tail == 0 && i as int + 8 <= bytes.len() as int
        ensures self.ntail == 0 && self.tail == 0
        ensures self.took_all(bytes.view(), i as int + 8) == old(*self).took_all(bytes.view(), i as int)
    {
        let b: [u8; 8] = [
            unsafe bytes.ptr[i],
            unsafe bytes.ptr[i + 1],
            unsafe bytes.ptr[i + 2],
            unsafe bytes.ptr[i + 3],
            unsafe bytes.ptr[i + 4],
            unsafe bytes.ptr[i + 5],
            unsafe bytes.ptr[i + 6],
            unsafe bytes.ptr[i + 7],
        ];
        le_word_from_bytes(bytes.view(), i as int, b);
        took8(*self, bytes.view(), i as int);
        self.compress(u64::from_le_bytes(b));
    }
}

extend<const C: u32, const D: u32> SipHasher<C, D> as Hasher {
    spec fn after(self: &SipHasher<C, D>, bytes: Seq<u8>) SipHasher<C, D> {
        let s = SipHasher::<C, D> {
            v0: self.v0,
            v1: self.v1,
            v2: self.v2,
            v3: self.v3,
            tail: self.tail,
            ntail: self.ntail,
            len: self.len.wrapping_add(bytes.len() as u64),
        };
        return s.took_all(bytes, 0);
    }

    pub fn write(self: &mut SipHasher<C, D>, bytes: []u8) {
        let n = bytes.len;
        self.len = self.len.wrapping_add(n as u64);
        ghost let s0 = *self;
        let mut i = self.fill(bytes);
        while i + 8 <= n
            invariant i <= n && n == bytes.len() && (i < n ==> self.ntail == 0 && self.tail == 0)
            invariant self.took_all(bytes.view(), i as int) == s0.took_all(bytes.view(), 0)
        {
            self.take_block(bytes, i);
            i += 8;
        }
        self.keep(bytes, i);
    }

    /// The bytes of `v`, little-endian: one compression when no partial block is pending.
    pub fn write_u64(self: &mut SipHasher<C, D>, v: u64) {
        le_word_u64(v);
        if self.ntail == 0 {
            self.len = self.len.wrapping_add(8);
            took8(*self, le_u64(v), 0);
            self.compress(v);
            return;
        }
        let b = v.to_le_bytes();
        let s: []u8 = b;
        assert s.view() == le_u64(v) by {};
        self.write(s);
    }

    pub const fn finish(self: &SipHasher<C, D>) u64 {
        let mut s = SipHasher::<C, D> { v0: self.v0, v1: self.v1, v2: self.v2, v3: self.v3, tail: 0, ntail: 0, len: 0 };
        let b = (self.len & 0xff) << 56 | self.tail;
        s.v3 = s.v3 ^ b;
        for _ in 0..C {
            s.round();
        }
        s.v0 = s.v0 ^ b;
        s.v2 = s.v2 ^ 0xff;
        for _ in 0..D {
            s.round();
        }
        return s.v0 ^ s.v1 ^ s.v2 ^ s.v3;
    }
}

/// A keyed hash builder: SipHash-1-3 under a 128-bit key, over the stream a key's `Hash::hash_into`
/// feeds. Two builders with one key hash alike.
@derive(Copy)
pub struct KeyedHash {
    k0: u64,
    k1: u64,
}

// The process key: KEY_STATE is 0 (none), 1 (being published) or 2 (KEY0 and KEY1 hold it). Only the
// compare-and-swap winner writes the key, before its release store of 2; a reader reads it after an
// acquire load of 2.
static mut KEY_STATE: i32 = 0;
static mut KEY0: u64 = 0;
static mut KEY1: u64 = 0;

// The memory-order codes of the `atomic` intrinsics.
const ACQUIRE: i32 = 1;
const RELEASE: i32 = 2;
const ACQ_REL: i32 = 3;

extend KeyedHash {
    /// A builder under an explicit key: for reproducible tests, or a key the program manages.
    pub const fn with_key(k0: u64, k1: u64) KeyedHash {
        return KeyedHash { k0: k0, k1: k1 };
    }

    /// A builder under this process's random key: the first call draws 16 bytes from the operating
    /// system's entropy (`std::platform::entropy::fill`) and publishes them; later calls return the same
    /// key without a system call. Two first calls that race may each draw a key; one is published, and
    /// a builder that holds the other is still correct. A process whose entropy source fails panics:
    /// there is no deterministic fallback, because a predictable key removes the protection.
    pub fn random() KeyedHash {
        if unsafe atomic::load_i32(&KEY_STATE, ACQUIRE) == 2 {
            return KeyedHash { k0: unsafe KEY0, k1: unsafe KEY1 };
        }
        let mut buf: [u8; 16] = [0; 16];
        if entropy::fill(buf).is_err() {
            panic("KeyedHash::random: the operating system's entropy source failed");
        }
        let mut lo: [u8; 8] = [0; 8];
        let mut hi: [u8; 8] = [0; 8];
        for i in 0..8usize {
            unsafe lo[i] = unsafe buf[i];
            unsafe hi[i] = unsafe buf[i + 8];
        }
        let k = KeyedHash { k0: u64::from_le_bytes(lo), k1: u64::from_le_bytes(hi) };
        if unsafe atomic::cas_i32(&mut KEY_STATE, 0, 1, false, ACQ_REL, ACQUIRE) {
            unsafe {
                KEY0 = k.k0;
                KEY1 = k.k1;
                atomic::store_i32(&mut KEY_STATE, 2, RELEASE);
            }
        }
        return k;
    }

    /// The key's two halves.
    pub const fn key(self: &KeyedHash) (u64, u64) {
        return (self.k0, self.k1);
    }
}

extend KeyedHash as BuildHasher {
    spec fn hashed(self: &KeyedHash, chunks: Seq<Seq<u8>>) u64 {
        let s = SipHasher13::new(self.k0, self.k1);
        return after_all(&s, chunks).finish();
    }

    @always_inline
    pub fn hash_one<K: Hash>(self: &KeyedHash, key: &K) u64 {
        let mut h = SipHasher13::new(self.k0, self.k1);
        key.hash_into(&mut h);
        return h.finish();
    }
}
