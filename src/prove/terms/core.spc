// Prover numeric pool, BigInt/Num arithmetic, hash maps, and linear rows.
import ast::ast as *;
import std::mem::cache as mem_cache;
import atomic;
import sc_runtime;
import std::mem::ptr;
import stdlib;
import std::simd;

/// Exact 576-bit prover numbers supporting integer types up to `INT_LIMIT = 512` bits.
/// Values in `[-2^62, 2^62 - 1]` live inline (`raw = (v as u64) << 1`); larger values intern in
/// `G_BIG_SHARDS` (`bit 0 = 1`, `bit 63 = sign`, `bits 1..33 = pool index`) so equality is `raw == raw`.
pub(package) const NUM_NARROW: usize = 256;
pub(package) const NUM_WIDE: usize = 576;
pub(package) const NUM_BITS: usize = 576;
pub(package) const NUM_LIMBS: usize = 9;
pub(package) const INT_LIMIT: i64 = 512;
pub(package) type BigInt = Int<576>;

pub(package) const fn int_limit(b: usize) i64 {
    return b as i64 - 64;
}

const INLINE_MIN: i64 = -(1i64 << 62);
const INLINE_MAX: i64 = (1i64 << 62) - 1;
const SIGN_BIT: u64 = 1u64 << 63;

// 64-shard wait-free-read chunked interning pool for 576-bit values outside `[INLINE_MIN, INLINE_MAX]`.
// Fixed 1024-element chunks never move once allocated so `big_ptr` is safe across threads and migrations;
// epoch-tagged lock-free caches absorb repeat lookups without static TLS.

const BIG_SHARDS: usize = 64;
const BIG_SHARD_MASK: usize = BIG_SHARDS - 1;
const BIG_CHUNK_SHIFT: usize = 10;
const BIG_CHUNK_LEN: usize = 1 << BIG_CHUNK_SHIFT;
const BIG_CHUNK_MASK: usize = BIG_CHUNK_LEN - 1;
const BIG_MAX_CHUNKS_PER_SHARD: usize = 16;

// One cache-line-aligned shard of the global interned `BigInt` table (`G_BIG_SHARDS[64]`),
// protected by spinlock `lock` and storing chunks of `BIG_CHUNK_LEN` big integers plus an open-addressed hash table.
@align(mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE as u32)
struct BigShard {
    lock: i32,
    len: usize,
    nchunks: usize,
    tab: usize, // raw address of shard hash bucket array (`*mut u32`)
    cap: usize,
}

const fn big_shard_zero() BigShard {
    return BigShard { lock: 0, len: 0, nchunks: 0, tab: 0, cap: 0 };
}

// Cache-line-padded atomic `u64` preventing false sharing on `G_BIG_EPOCH` and `G_BIG_DIRTY`.
@align(mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE as u32)
struct AlignedU64 {
    val: u64,
}

const BIG_CACHE_LEN: usize = 16384;
const BIG_CACHE_MASK: usize = BIG_CACHE_LEN - 1;
const BIG_MO_RELAXED: i32 = 0;
const BIG_MO_ACQUIRE: i32 = 1;
const BIG_MO_RELEASE: i32 = 2;

static mut G_BIG_REF_LOCK: i32 = 0;
static mut G_BIG_REFS: usize = 0;
static mut G_BIG_EPOCH: AlignedU64 = AlignedU64 { val: 1 };
static mut G_BIG_DIRTY: AlignedU64 = AlignedU64 { val: 0 };
static mut G_BIG_SHARDS: [BigShard; 64] = [big_shard_zero(); 64];
static mut G_BIG_CHUNKS: [usize; 1024] = [0usize; 1024];
static mut G_BIG_CACHE: [u64; 16384] = [0u64; 16384];
static mut G_RANGE_IDS: [u64; 6] = [0u64; 6];
static mut G_POW2_IDS: [u64; 67] = [0u64; 67];
static mut G_SQK_IDS: [u64; 32] = [0u64; 32];

@inline
const fn big_hash(x: &BigInt) u64 {
    static_assert(sizeof(BigInt) == NUM_LIMBS * sizeof(u64), "BigInt layout");
    let mut h = x.limb(0).wrapping_mul(0x9E3779B97F4A7C15u64) ^ x.limb(1).wrapping_mul(0xBF58476D1CE4E5B9u64);
    let hi = x.limb(2) | x.limb(3) | x.limb(4) | x.limb(5) | x.limb(6) | x.limb(7) | x.limb(8);
    if unlikely(hi != 0) {
        h ^= x.limb(2).wrapping_mul(0x94D049BB133111EBu64) ^ x.limb(3).wrapping_mul(0xD6E8FEB86659FD93u64);
        h ^= x.limb(4).wrapping_mul(0x517CC1B727220A95u64) ^ x.limb(5).wrapping_mul(0x2545F4914F6CDD1Du64);
        h ^= x.limb(6).wrapping_mul(0x9E3779B97F4A7C15u64) ^ x.limb(7).wrapping_mul(0xBF58476D1CE4E5B9u64) ^ x.limb(8);
    }
    h = (h ^ h >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
    return h ^ h >> 27;
}

@always_inline
const fn big_eq_ref(a: &BigInt, b: &BigInt) bool {
    let d0 = Simd::<u64, 2>::from_array([a.limb(0), a.limb(1)]) ^ Simd::<u64, 2>::from_array([b.limb(0), b.limb(1)]);
    let d1 = Simd::<u64, 2>::from_array([a.limb(2), a.limb(3)]) ^ Simd::<u64, 2>::from_array([b.limb(2), b.limb(3)]);
    let d2 = Simd::<u64, 2>::from_array([a.limb(4), a.limb(5)]) ^ Simd::<u64, 2>::from_array([b.limb(4), b.limb(5)]);
    let d3 = Simd::<u64, 2>::from_array([a.limb(6), a.limb(7)]) ^ Simd::<u64, 2>::from_array([b.limb(6), b.limb(7)]);
    let d = d0 | d1 | (d2 | d3);
    let tail = a.limb(8) ^ b.limb(8);
    return (simd::reduce_or(d) | tail) == 0;
}

@always_inline
fn big_ptr(idx: usize) *const BigInt {
    let s = idx >> 24;
    let local = idx & 0xFFFFFFusize;
    let cp = ptr::from_addr_mut::<BigInt>(
        unsafe G_BIG_CHUNKS[s * BIG_MAX_CHUNKS_PER_SHARD + (local >> BIG_CHUNK_SHIFT)],
    );
    return unsafe (cp + (local & BIG_CHUNK_MASK));
}

@cold
@noinline
const fn big_cmp_ptrs(a: *const BigInt, b: *const BigInt) i32 {
    let ra = unsafe &*a;
    let rb = unsafe &*b;
    let sa = ra.limb(8) as i64;
    let sb = rb.limb(8) as i64;
    if sa != sb {
        return pick(sa < sb, -1, 1);
    }
    let mut i: usize = 8;
    while i > 0 {
        i -= 1;
        let la = ra.limb(i);
        let lb = rb.limb(i);
        if la != lb {
            return pick(la < lb, -1, 1);
        }
    }
    return 0;
}

@cold
@noinline
fn big_add_num_checked(a: Num, b: Num) Option<Num> {
    let mut tmp_a = BigInt::zero();
    let mut tmp_b = BigInt::zero();
    let ra: &BigInt = if (a.raw & 1) == 0 {
        tmp_a = BigInt::from_i64(a.raw as i64 >> 1);
        &tmp_a
    } else {
        unsafe &*big_ptr(a.pool_idx())
    };
    let rb: &BigInt = if (b.raw & 1) == 0 {
        tmp_b = BigInt::from_i64(b.raw as i64 >> 1);
        &tmp_b
    } else {
        unsafe &*big_ptr(b.pool_idx())
    };
    let mut out = BigInt::zero();
    let a0 = ra.limb(0);
    let b0 = rb.limb(0);
    let r0 = a0.wrapping_add(b0);
    let c0 = (r0 < a0) as u64;
    out.set_limb(0, r0);
    let a1 = ra.limb(1);
    let b1 = rb.limb(1);
    let t1 = a1.wrapping_add(b1);
    let r1 = t1.wrapping_add(c0);
    let c1 = (t1 < a1) as u64 | (r1 < t1) as u64;
    out.set_limb(1, r1);
    let a2 = ra.limb(2);
    let b2 = rb.limb(2);
    let t2 = a2.wrapping_add(b2);
    let r2 = t2.wrapping_add(c1);
    let c2 = (t2 < a2) as u64 | (r2 < t2) as u64;
    out.set_limb(2, r2);
    let a3 = ra.limb(3);
    let b3 = rb.limb(3);
    let t3 = a3.wrapping_add(b3);
    let r3 = t3.wrapping_add(c2);
    let c3 = (t3 < a3) as u64 | (r3 < t3) as u64;
    out.set_limb(3, r3);
    let a4 = ra.limb(4);
    let b4 = rb.limb(4);
    let t4 = a4.wrapping_add(b4);
    let r4 = t4.wrapping_add(c3);
    let c4 = (t4 < a4) as u64 | (r4 < t4) as u64;
    out.set_limb(4, r4);
    let a5 = ra.limb(5);
    let b5 = rb.limb(5);
    let t5 = a5.wrapping_add(b5);
    let r5 = t5.wrapping_add(c4);
    let c5 = (t5 < a5) as u64 | (r5 < t5) as u64;
    out.set_limb(5, r5);
    let a6 = ra.limb(6);
    let b6 = rb.limb(6);
    let t6 = a6.wrapping_add(b6);
    let r6 = t6.wrapping_add(c5);
    let c6 = (t6 < a6) as u64 | (r6 < t6) as u64;
    out.set_limb(6, r6);
    let a7 = ra.limb(7);
    let b7 = rb.limb(7);
    let t7 = a7.wrapping_add(b7);
    let r7 = t7.wrapping_add(c6);
    let c7 = (t7 < a7) as u64 | (r7 < t7) as u64;
    out.set_limb(7, r7);
    let a8 = ra.limb(8);
    let b8 = rb.limb(8);
    let r8 = a8.wrapping_add(b8).wrapping_add(c7);
    out.set_limb(8, r8);
    if ((a8 ^ r8) & (b8 ^ r8)) as i64 < 0 {
        return None;
    }
    return Some(Num::from_big(out));
}

@cold
@noinline
fn big_sub_num_checked(a: Num, b: Num) Option<Num> {
    let mut tmp_a = BigInt::zero();
    let mut tmp_b = BigInt::zero();
    let ra: &BigInt = if (a.raw & 1) == 0 {
        tmp_a = BigInt::from_i64(a.raw as i64 >> 1);
        &tmp_a
    } else {
        unsafe &*big_ptr(a.pool_idx())
    };
    let rb: &BigInt = if (b.raw & 1) == 0 {
        tmp_b = BigInt::from_i64(b.raw as i64 >> 1);
        &tmp_b
    } else {
        unsafe &*big_ptr(b.pool_idx())
    };
    let mut out = BigInt::zero();
    let a0 = ra.limb(0);
    let b0 = rb.limb(0);
    let r0 = a0.wrapping_sub(b0);
    let k0 = (a0 < b0) as u64;
    out.set_limb(0, r0);
    let a1 = ra.limb(1);
    let b1 = rb.limb(1);
    let t1 = a1.wrapping_sub(b1);
    let r1 = t1.wrapping_sub(k0);
    let k1 = (a1 < b1) as u64 | (t1 < k0) as u64;
    out.set_limb(1, r1);
    let a2 = ra.limb(2);
    let b2 = rb.limb(2);
    let t2 = a2.wrapping_sub(b2);
    let r2 = t2.wrapping_sub(k1);
    let k2 = (a2 < b2) as u64 | (t2 < k1) as u64;
    out.set_limb(2, r2);
    let a3 = ra.limb(3);
    let b3 = rb.limb(3);
    let t3 = a3.wrapping_sub(b3);
    let r3 = t3.wrapping_sub(k2);
    let k3 = (a3 < b3) as u64 | (t3 < k2) as u64;
    out.set_limb(3, r3);
    let a4 = ra.limb(4);
    let b4 = rb.limb(4);
    let t4 = a4.wrapping_sub(b4);
    let r4 = t4.wrapping_sub(k3);
    let k4 = (a4 < b4) as u64 | (t4 < k3) as u64;
    out.set_limb(4, r4);
    let a5 = ra.limb(5);
    let b5 = rb.limb(5);
    let t5 = a5.wrapping_sub(b5);
    let r5 = t5.wrapping_sub(k4);
    let k5 = (a5 < b5) as u64 | (t5 < k4) as u64;
    out.set_limb(5, r5);
    let a6 = ra.limb(6);
    let b6 = rb.limb(6);
    let t6 = a6.wrapping_sub(b6);
    let r6 = t6.wrapping_sub(k5);
    let k6 = (a6 < b6) as u64 | (t6 < k5) as u64;
    out.set_limb(6, r6);
    let a7 = ra.limb(7);
    let b7 = rb.limb(7);
    let t7 = a7.wrapping_sub(b7);
    let r7 = t7.wrapping_sub(k6);
    let k7 = (a7 < b7) as u64 | (t7 < k6) as u64;
    out.set_limb(7, r7);
    let a8 = ra.limb(8);
    let b8 = rb.limb(8);
    let r8 = a8.wrapping_sub(b8).wrapping_sub(k7);
    out.set_limb(8, r8);
    if ((a8 ^ b8) & (a8 ^ r8)) as i64 < 0 {
        return None;
    }
    return Some(Num::from_big(out));
}

@always_inline
fn big_get(idx: usize) BigInt {
    return unsafe *big_ptr(idx);
}

fn big_rehash_shard(s: usize, nc: usize) {
    let nt = (unsafe stdlib::calloc(nc, sizeof(u32))) as *mut u32;
    assert(nt != null, "BigPool out of memory");
    let mask = nc - 1;
    let n = unsafe G_BIG_SHARDS[s].len;
    let cbase = s * BIG_MAX_CHUNKS_PER_SHARD;
    for i in 0..n {
        let cp = ptr::from_addr_mut::<BigInt>(unsafe G_BIG_CHUNKS[cbase + (i >> BIG_CHUNK_SHIFT)]);
        let v = unsafe cp[i & BIG_CHUNK_MASK];
        let mut slot = (big_hash(&v) >> 6) as usize & mask;
        for _step in 0..nc {
            if unsafe nt[slot] == 0 {
                unsafe nt[slot] = (i + 1) as u32;
                break;
            }
            slot = slot + 1 & mask;
        }
    }
    let old = unsafe G_BIG_SHARDS[s].tab;
    unsafe G_BIG_SHARDS[s].tab = nt as usize;
    unsafe G_BIG_SHARDS[s].cap = nc;
    if old != 0 {
        unsafe stdlib::free(ptr::from_addr_mut::<void>(old));
    }
}

fn big_push_shard(s: usize, x: &BigInt) u32 {
    let local = unsafe G_BIG_SHARDS[s].len;
    let c = local >> BIG_CHUNK_SHIFT;
    assert(c < BIG_MAX_CHUNKS_PER_SHARD, "BigPool shard overflow");
    let cslot = s * BIG_MAX_CHUNKS_PER_SHARD + c;
    if c >= unsafe G_BIG_SHARDS[s].nchunks {
        let mem = unsafe stdlib::malloc(BIG_CHUNK_LEN * sizeof(BigInt));
        assert(mem != null, "BigPool chunk out of memory");
        unsafe G_BIG_CHUNKS[cslot] = mem as usize;
        unsafe G_BIG_SHARDS[s].nchunks = c + 1;
    }
    let cp = ptr::from_addr_mut::<BigInt>(unsafe G_BIG_CHUNKS[cslot]);
    unsafe cp[local & BIG_CHUNK_MASK] = *x;
    unsafe G_BIG_SHARDS[s].len = local + 1;
    if unsafe atomic::load_u64(&G_BIG_DIRTY.val, BIG_MO_RELAXED) < 1024 {
        let _ = unsafe atomic::add_u64(&mut G_BIG_DIRTY.val, 1, BIG_MO_RELEASE);
    }
    return local as u32;
}

fn big_intern(x: &BigInt) u32 {
    let h = big_hash(x);
    let ep = unsafe atomic::load_u64(&G_BIG_EPOCH.val, BIG_MO_RELAXED) & 0xFFFFFFFFu64;
    let cslot = (h >> 6) as usize & BIG_CACHE_MASK;
    if ep != 0 {
        let packed = unsafe atomic::load_u64(&G_BIG_CACHE[cslot], BIG_MO_ACQUIRE);
        if packed >> 32 == ep {
            let cid = packed as u32;
            if big_eq_ref(unsafe &*big_ptr(cid as usize), x) {
                return cid;
            }
        }
    }
    let s = h as usize & BIG_SHARD_MASK;
    unsafe sc_runtime::sc_rt_spin_lock(&mut G_BIG_SHARDS[s].lock);
    let n = unsafe G_BIG_SHARDS[s].len;
    let cap0 = unsafe G_BIG_SHARDS[s].cap;
    if cap0 == 0 || (n + 1) * 4 >= cap0 * 3 {
        let nc = if cap0 == 0 {
            64usize
        } else {
            cap0 * 2
        };
        big_rehash_shard(s, nc);
    }
    let cap = unsafe G_BIG_SHARDS[s].cap;
    let mask = cap - 1;
    let tp = ptr::from_addr_mut::<u32>(unsafe G_BIG_SHARDS[s].tab);
    let cbase = s * BIG_MAX_CHUNKS_PER_SHARD;
    let mut slot = (h >> 6) as usize & mask;
    let mut local: u32 = 0;
    let mut found = false;
    for _step in 0..cap {
        let e = unsafe tp[slot];
        if e == 0 {
            local = big_push_shard(s, x);
            unsafe tp[slot] = local + 1;
            found = true;
            break;
        }
        let li = (e - 1) as usize;
        let cp = ptr::from_addr_mut::<BigInt>(unsafe G_BIG_CHUNKS[cbase + (li >> BIG_CHUNK_SHIFT)]);
        if big_eq_ref(unsafe &*(cp + (li & BIG_CHUNK_MASK)), x) {
            local = e - 1;
            found = true;
            break;
        }
        slot = slot + 1 & mask;
    }
    if !found {
        local = big_push_shard(s, x);
    }
    unsafe sc_runtime::sc_rt_spin_unlock(&mut G_BIG_SHARDS[s].lock);
    let out = s as u32 << 24 | local;
    if ep != 0 {
        unsafe atomic::store_u64(&mut G_BIG_CACHE[cslot], ep << 32 | out as u64, BIG_MO_RELEASE);
    }
    return out;
}

@inline
pub(module) fn cached_range_num(slot: usize, neg: bool, make: fn() BigInt) Num {
    let ep = unsafe atomic::load_u64(&G_BIG_EPOCH.val, BIG_MO_RELAXED) & 0xFFFFFFFFu64;
    if ep != 0 {
        let packed = unsafe atomic::load_u64(&G_RANGE_IDS[slot], BIG_MO_ACQUIRE);
        if likely(packed >> 32 == ep) {
            let idx = packed as u32;
            return Num { raw: pick(neg, SIGN_BIT, 0u64) | idx as u64 << 1 | 1u64 };
        }
    }
    let bv = make();
    let idx = big_intern(&bv);
    if ep != 0 {
        unsafe atomic::store_u64(&mut G_RANGE_IDS[slot], ep << 32 | idx as u64, BIG_MO_RELEASE);
    }
    return Num { raw: pick(neg, SIGN_BIT, 0u64) | idx as u64 << 1 | 1u64 };
}

@inline
fn cached_pow2_num(amount: usize) Num {
    let slot = amount - 62;
    let ep = unsafe atomic::load_u64(&G_BIG_EPOCH.val, BIG_MO_RELAXED) & 0xFFFFFFFFu64;
    if ep != 0 {
        let packed = unsafe atomic::load_u64(&G_POW2_IDS[slot], BIG_MO_ACQUIRE);
        if likely(packed >> 32 == ep) {
            let idx = packed as u32;
            return Num { raw: idx as u64 << 1 | 1u64 };
        }
    }
    let bv = BigInt::one().shl(amount);
    let idx = big_intern(&bv);
    if ep != 0 {
        unsafe atomic::store_u64(&mut G_POW2_IDS[slot], ep << 32 | idx as u64, BIG_MO_RELEASE);
    }
    return Num { raw: idx as u64 << 1 | 1u64 };
}

@inline
pub(package) fn cached_seq_tag(op: u64) Num {
    if likely(op < 32) {
        let slot = op as usize;
        let ep = unsafe atomic::load_u64(&G_BIG_EPOCH.val, BIG_MO_RELAXED) & 0xFFFFFFFFu64;
        if ep != 0 {
            let packed = unsafe atomic::load_u64(&G_SQK_IDS[slot], BIG_MO_ACQUIRE);
            if likely(packed >> 32 == ep) {
                let idx = packed as u32;
                return Num { raw: idx as u64 << 1 | 1u64 };
            }
        }
        let mut bv = BigInt::zero();
        bv.set_limb(0, op);
        bv.set_limb(1, 256);
        let idx = big_intern(&bv);
        if ep != 0 {
            unsafe atomic::store_u64(&mut G_SQK_IDS[slot], ep << 32 | idx as u64, BIG_MO_RELEASE);
        }
        return Num { raw: idx as u64 << 1 | 1u64 };
    }
    return cached_pow2_num(72) + u64_val(op);
}

pub(module) fn make_i64_min() BigInt {
    return BigInt::from_i64(i64::MIN);
}

pub(module) fn make_i64_max() BigInt {
    return BigInt::from_i64(i64::MAX);
}

pub(module) fn make_u64_max() BigInt {
    let mut x = BigInt::zero();
    x.set_limb(0, u64::MAX);
    return x;
}

pub(module) fn make_i128_min() BigInt {
    return BigInt::zero() - BigInt::one().shl(127);
}

pub(module) fn make_i128_max() BigInt {
    return BigInt::one().shl(127) - BigInt::one();
}

pub(module) fn make_u128_max() BigInt {
    return BigInt::one().shl(128) - BigInt::one();
}

fn big_clear_all() {
    let _ = unsafe atomic::add_u64(&mut G_BIG_EPOCH.val, 1, BIG_MO_RELEASE);
    for s in 0..BIG_SHARDS {
        unsafe sc_runtime::sc_rt_spin_lock(&mut G_BIG_SHARDS[s].lock);
        let nc = unsafe G_BIG_SHARDS[s].nchunks;
        let cbase = s * BIG_MAX_CHUNKS_PER_SHARD;
        if nc > 1 {
            for c in 1..nc {
                let cp = ptr::from_addr_mut::<void>(unsafe G_BIG_CHUNKS[cbase + c]);
                unsafe G_BIG_CHUNKS[cbase + c] = 0;
                unsafe stdlib::free(cp);
            }
            unsafe G_BIG_SHARDS[s].nchunks = 1;
        }
        unsafe G_BIG_SHARDS[s].len = 0;
        let cap = unsafe G_BIG_SHARDS[s].cap;
        let ta = unsafe G_BIG_SHARDS[s].tab;
        if cap > 1024 && ta != 0 {
            unsafe stdlib::free(ptr::from_addr_mut::<void>(ta));
            unsafe G_BIG_SHARDS[s].tab = 0;
            unsafe G_BIG_SHARDS[s].cap = 0;
        } else if ta != 0 {
            let tp = ptr::from_addr_mut::<u32>(ta);
            unsafe ptr::write_bytes(tp, 0, cap);
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut G_BIG_SHARDS[s].lock);
    }
}

// RAII reference-count guard for the global `BigInt` intern pool (`G_BIG_REFS`); frees all shard
// chunks and hash tables when the last active prover/kernel guard drops.
pub(module) struct BigPoolGuard {
    active: bool,
}

extend BigPoolGuard {
    pub(module) fn acquire() BigPoolGuard {
        unsafe sc_runtime::sc_rt_spin_lock(&mut G_BIG_REF_LOCK);
        unsafe {
            G_BIG_REFS += 1;
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut G_BIG_REF_LOCK);
        return BigPoolGuard { active: true };
    }

    pub(module) fn clear_if_sole(self: &mut Self) {
        if unsafe atomic::load_u64(&G_BIG_DIRTY.val, BIG_MO_ACQUIRE) < 1024 {
            return;
        }
        unsafe sc_runtime::sc_rt_spin_lock(&mut G_BIG_REF_LOCK);
        if unsafe G_BIG_REFS == 1 && unsafe atomic::load_u64(&G_BIG_DIRTY.val, BIG_MO_ACQUIRE) >= 1024 {
            big_clear_all();
            unsafe atomic::store_u64(&mut G_BIG_DIRTY.val, 0, BIG_MO_RELEASE);
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut G_BIG_REF_LOCK);
    }
}

extend BigPoolGuard as Free {
    fn free(self: &mut Self) {
        if self.active {
            self.active = false;
            unsafe sc_runtime::sc_rt_spin_lock(&mut G_BIG_REF_LOCK);
            unsafe {
                if G_BIG_REFS > 0 {
                    G_BIG_REFS -= 1;
                }
                if G_BIG_REFS == 0 {
                    let _ = atomic::add_u64(&mut G_BIG_EPOCH.val, 1, BIG_MO_RELEASE);
                    atomic::store_u64(&mut G_BIG_DIRTY.val, 0, BIG_MO_RELEASE);
                    for s in 0..BIG_SHARDS {
                        sc_runtime::sc_rt_spin_lock(&mut G_BIG_SHARDS[s].lock);
                        let nc = G_BIG_SHARDS[s].nchunks;
                        let cbase = s * BIG_MAX_CHUNKS_PER_SHARD;
                        for c in 0..nc {
                            let cp = ptr::from_addr_mut::<void>(G_BIG_CHUNKS[cbase + c]);
                            G_BIG_CHUNKS[cbase + c] = 0;
                            stdlib::free(cp);
                        }
                        G_BIG_SHARDS[s].nchunks = 0;
                        G_BIG_SHARDS[s].len = 0;
                        let ta = G_BIG_SHARDS[s].tab;
                        if ta != 0 {
                            stdlib::free(ptr::from_addr_mut::<void>(ta));
                            G_BIG_SHARDS[s].tab = 0;
                        }
                        G_BIG_SHARDS[s].cap = 0;
                        sc_runtime::sc_rt_spin_unlock(&mut G_BIG_SHARDS[s].lock);
                    }
                }
            }
            unsafe sc_runtime::sc_rt_spin_unlock(&mut G_BIG_REF_LOCK);
        }
    }
}

/// Tagged exact integer used across TCB (`kernel.spc`) and untrusted solvers (`solver.spc`):
/// bit 0 == 0 stores an inline signed 63-bit integer (`raw as i64 >> 1`); bit 0 == 1 stores a
/// signed interned `BigInt` handle in `G_BIG_SHARDS` (sign in bit 63).
@derive(Copy)
pub(package) struct Num {
    pub(package) raw: u64,
}

extend Num {
    @always_inline
    pub(package) const fn zero() Num {
        return Num { raw: 0 };
    }

    @always_inline
    pub(package) const fn one() Num {
        return Num { raw: 2 };
    }

    @always_inline
    pub(package) const fn is_inline(self: &Self) bool {
        return (self.raw & 1) == 0;
    }

    @always_inline
    pub(package) const fn is_zero(self: &Self) bool {
        return self.raw == 0;
    }

    @always_inline
    pub(package) const fn is_negative(self: &Self) bool {
        return self.raw as i64 < 0;
    }

    @always_inline
    pub(package) const fn to_i64_inline(self: &Self) i64 {
        return self.raw as i64 >> 1;
    }

    @always_inline
    const fn pool_idx(self: &Self) usize {
        return (self.raw >> 1 & 0xFFFFFFFFu64) as usize;
    }

    @inline
    pub(package) fn from_i64(v: i64) Num {
        if v >= INLINE_MIN && v <= INLINE_MAX {
            return Num { raw: v as u64 << 1 };
        }
        return Num::from_big(BigInt::from_i64(v));
    }

    @inline
    pub(package) fn from_u64(v: u64) Num {
        if v <= INLINE_MAX as u64 {
            return Num { raw: v << 1 };
        }
        let mut x = BigInt::zero();
        x.set_limb(0, v);
        return Num::from_big(x);
    }

    pub(package) fn from_big(x: BigInt) Num {
        let l0 = x.limb(0);
        let neg = x.is_negative();
        let top2 = l0 >> 62;
        if top2 == pick(neg, 3u64, 0u64) {
            let ext: u64 = pick(neg, u64::MAX, 0u64);
            let mut fits = true;
            for i in 1..NUM_LIMBS {
                if x.limb(i) != ext {
                    fits = false;
                    break;
                }
            }
            if fits {
                return Num { raw: l0 << 1 };
            }
        }
        let idx = big_intern(&x);
        return Num { raw: pick(neg, SIGN_BIT, 0u64) | idx as u64 << 1 | 1u64 };
    }

    @inline
    pub(package) fn to_big(self: &Self) BigInt {
        if (self.raw & 1) == 0 {
            return BigInt::from_i64(self.raw as i64 >> 1);
        }
        return big_get(self.pool_idx());
    }

    @inline
    pub(package) fn in_i64(self: &Self) bool {
        if (self.raw & 1) == 0 {
            return true;
        }
        return (unsafe &*big_ptr(self.pool_idx())).in_i64();
    }

    @inline
    pub(package) fn to_i64(self: &Self) i64 {
        if (self.raw & 1) == 0 {
            return self.raw as i64 >> 1;
        }
        return (unsafe &*big_ptr(self.pool_idx())).to_i64();
    }

    @noinline
    @cold
    fn to_i128_big(self: &Self) Option<i128> {
        let b = unsafe &*big_ptr(self.pool_idx());
        let l0 = b.limb(0);
        let l1 = b.limb(1);
        let ext: u64 = pick(l1 >> 63 != 0, u64::MAX, 0u64);
        if (b.limb(2) ^ ext | b.limb(3) ^ ext | b.limb(4) ^ ext | b.limb(5) ^ ext | b.limb(6) ^ ext | b.limb(7) ^ ext | b.limb(
            8,
        ) ^ ext) != 0 {
            return None;
        }
        return Some((l0 as u128 | l1 as u128 << 64) as i128);
    }

    @always_inline
    pub(package) fn to_i128_opt(self: &Self) Option<i128> {
        if (self.raw & 1) == 0 {
            return Some(self.raw as i64 >> 1);
        }
        return self.to_i128_big();
    }

    @inline
    pub(package) fn bit(self: &Self, i: usize) bool {
        if (self.raw & 1) == 0 {
            let v = self.raw as i64 >> 1;
            if i >= 64 {
                return v < 0;
            }
            return (v as u64 >> i as u64 & 1) != 0;
        }
        return self.to_big().bit(i);
    }

    @inline
    pub(package) fn from_u128_limbs(l0: u64, l1: u64) Num {
        let mut b = BigInt::zero();
        b.set_limb(0, l0);
        b.set_limb(1, l1);
        return Num::from_big(b);
    }

    @inline
    pub(package) fn limb(self: &Self, i: usize) u64 {
        if (self.raw & 1) == 0 {
            let v = self.raw as i64 >> 1;
            if i == 0 {
                return v as u64;
            }
            return pick(v < 0, u64::MAX, 0u64);
        }
        return self.to_big().limb(i);
    }

    @inline
    pub(package) fn hash_mix(self: &Self, h0: u64) u64 {
        if likely((self.raw & 1) == 0) {
            let v = self.raw as i64 >> 1;
            let mut h = hmix(h0, v as u64);
            let ext: u64 = pick(v < 0, u64::MAX, 0u64);
            for _i in 1..NUM_LIMBS {
                h = hmix(h, ext);
            }
            return h;
        }
        let b = self.to_big();
        let mut h = h0;
        for i in 0..NUM_LIMBS {
            h = hmix(h, b.limb(i));
        }
        return h;
    }

    @inline
    pub(package) fn cmp(self: Self, other: Self) i32 {
        if self.raw == other.raw {
            return 0;
        }
        if ((self.raw | other.raw) & 1) == 0 {
            return pick(self.raw as i64 < other.raw as i64, -1, 1);
        }
        if (self.raw ^ other.raw) as i64 < 0 {
            return pick(self.raw as i64 < 0, -1, 1);
        }
        if (self.raw & 1) == 0 {
            return pick(other.raw as i64 < 0, 1, -1);
        }
        if (other.raw & 1) == 0 {
            return pick(self.raw as i64 < 0, -1, 1);
        }
        return big_cmp_ptrs(big_ptr(self.pool_idx()), big_ptr(other.pool_idx()));
    }

    @always_inline
    pub(package) fn lt(self: Self, other: Self) bool {
        return self.cmp(other) < 0;
    }

    @always_inline
    pub(package) fn le(self: Self, other: Self) bool {
        return self.cmp(other) <= 0;
    }

    @inline
    pub(package) fn abs(self: Self) Num {
        if (self.raw & 1) == 0 {
            let v = self.raw as i64 >> 1;
            return Num::from_i64(pick(v < 0, 0 - v, v));
        }
        return Num::from_big(self.to_big().abs());
    }

    @always_inline
    pub(package) fn is_opposite(self: &Self, other: &Self) bool {
        if likely(((self.raw | other.raw) & 1) == 0) {
            return (self.raw as i64 >> 1) + (other.raw as i64 >> 1) == 0;
        }
        return self.is_opposite_slow(other);
    }

    @noinline
    fn is_opposite_slow(self: &Self, other: &Self) bool {
        if self.raw == 0 || other.raw == 0 || self.is_negative() == other.is_negative() {
            return false;
        }
        if (self.raw & 1) != 0 && (other.raw & 1) != 0 {
            let pa = big_ptr(self.pool_idx()) as *const u64;
            let pb = big_ptr(other.pool_idx()) as *const u64;
            let mut carry: u64 = 0;
            for i in 0..NUM_LIMBS {
                let a = unsafe pa[i];
                let b = unsafe pb[i];
                let s0 = a.wrapping_add(b);
                let c0 = (s0 < a) as u64;
                let s1 = s0.wrapping_add(carry);
                let c1 = (s1 < s0) as u64;
                if s1 != 0 {
                    return false;
                }
                carry = c0 + c1;
            }
            return true;
        }
        return switch self.checked_add(other) {
            Some(s) => s.raw == 0,
            None => false,
        };
    }

    @inline
    pub(package) fn checked_add(self: &Self, other: &Self) Option<Num> {
        if ((self.raw | other.raw) & 1) == 0 {
            let s = (self.raw as i64 >> 1) + (other.raw as i64 >> 1);
            if s >= INLINE_MIN && s <= INLINE_MAX {
                return Some(Num { raw: s as u64 << 1 });
            }
            return Some(Num::from_big(BigInt::from_i64(s)));
        }
        if other.raw == 0 {
            return Some(*self);
        }
        if self.raw == 0 {
            return Some(*other);
        }
        return big_add_num_checked(*self, *other);
    }

    @inline
    pub(package) fn checked_sub(self: &Self, other: &Self) Option<Num> {
        if ((self.raw | other.raw) & 1) == 0 {
            let d = (self.raw as i64 >> 1) - (other.raw as i64 >> 1);
            if d >= INLINE_MIN && d <= INLINE_MAX {
                return Some(Num { raw: d as u64 << 1 });
            }
            return Some(Num::from_big(BigInt::from_i64(d)));
        }
        if other.raw == 0 {
            return Some(*self);
        }
        if self.raw == other.raw {
            return Some(Num::zero());
        }
        return big_sub_num_checked(*self, *other);
    }

    @inline
    pub(package) fn checked_mul(self: &Self, other: &Self) Option<Num> {
        if ((self.raw | other.raw) & 1) == 0 {
            let va = self.raw as i64 >> 1;
            let vb = other.raw as i64 >> 1;
            if (va as u64).wrapping_add(0x7FFFFFFFu64) <= 0xFFFFFFFEu64 && (vb as u64).wrapping_add(0x7FFFFFFFu64) <= 0xFFFFFFFEu64 {
                return Some(Num { raw: (va * vb) as u64 << 1 });
            }
            if va == 0 || vb == 0 {
                return Some(Num::zero());
            }
        }
        let a = self.to_big();
        let b = other.to_big();
        return switch a.checked_mul(&b) {
            Some(v) => Some(Num::from_big(v)),
            None => None,
        };
    }

    @inline
    pub(package) fn div_euclid(self: &Self, other: &Self) Num {
        if ((self.raw | other.raw) & 1) == 0 {
            let va = self.raw as i64 >> 1;
            let vb = other.raw as i64 >> 1;
            let mut q = va / vb;
            let r = va % vb;
            if r < 0 {
                q += pick(vb > 0, -1i64, 1i64);
            }
            return Num::from_i64(q);
        }
        let a = self.to_big();
        let b = other.to_big();
        return Num::from_big(big_div_euclid(&a, &b));
    }

    @inline
    pub(package) fn rem_euclid(self: &Self, other: &Self) Num {
        if ((self.raw | other.raw) & 1) == 0 {
            let va = self.raw as i64 >> 1;
            let vb = other.raw as i64 >> 1;
            let mut r = va % vb;
            if r < 0 {
                r += pick(vb > 0, vb, 0 - vb);
            }
            return Num::from_i64(r);
        }
        let a = self.to_big();
        let b = other.to_big();
        return Num::from_big(big_rem_euclid(&a, &b));
    }

    @inline
    pub(package) fn shl(self: &Self, amount: usize) Num {
        return self.shl_val(amount);
    }

    @inline
    fn shl_val(self: &Self, amount: usize) Num {
        if (self.raw & 1) == 0 {
            if amount < 62 {
                let v = self.raw as i64 >> 1;
                if v >= 0 && v as u64 <= INLINE_MAX as u64 >> amount as u64 {
                    return Num { raw: v as u64 << amount as u64 << 1 };
                }
            } else if self.raw == 2 && amount <= 128 {
                return cached_pow2_num(amount);
            }
        }
        return Num::from_big(self.to_big().shl(amount));
    }

    @inline
    pub(package) fn shr(self: &Self, amount: usize) Num {
        return self.shr_val(amount);
    }

    @inline
    fn shr_val(self: &Self, amount: usize) Num {
        if (self.raw & 1) == 0 {
            let v = self.raw as i64 >> 1;
            if amount >= 63 {
                return pick(v < 0, Num { raw: (-1i64) as u64 << 1 }, Num::zero());
            }
            return Num { raw: (v >> amount as i64) as u64 << 1 };
        }
        return Num::from_big(self.to_big().shr(amount));
    }

    @inline
    pub(package) fn shr72_is_zero(self: &Self) bool {
        if (self.raw & 1) == 0 {
            return self.raw as i64 >= 0;
        }
        if (self.raw & SIGN_BIT) != 0 {
            return false;
        }
        let b = unsafe &*big_ptr(self.pool_idx());
        if b.limb(1) >> 8 != 0 {
            return false;
        }
        return (b.limb(2) | b.limb(3) | b.limb(4) | b.limb(5) | b.limb(6) | b.limb(7) | b.limb(8)) == 0;
    }

    @inline
    pub(package) fn shr72_is_one(self: &Self) bool {
        if (self.raw & 1) == 0 || (self.raw & SIGN_BIT) != 0 {
            return false;
        }
        let b = unsafe &*big_ptr(self.pool_idx());
        if b.limb(1) >> 8 != 1 {
            return false;
        }
        return (b.limb(2) | b.limb(3) | b.limb(4) | b.limb(5) | b.limb(6) | b.limb(7) | b.limb(8)) == 0;
    }

    @inline
    pub(package) fn is_seq_tag(self: &Self) bool {
        if (self.raw & 1) == 0 || (self.raw & SIGN_BIT) != 0 {
            return false;
        }
        let b = unsafe &*big_ptr(self.pool_idx());
        if b.limb(1) != 256 {
            return false;
        }
        return (b.limb(2) | b.limb(3) | b.limb(4) | b.limb(5) | b.limb(6) | b.limb(7) | b.limb(8)) == 0;
    }

    pub(package) fn to_string(self: &Self) String {
        return self.to_big().to_string();
    }
}

extend Num as Eq {
    @always_inline
    pub fn eq(self: &Self, other: &Self) bool {
        return self.raw == other.raw;
    }

    @always_inline
    pub fn ne(self: &Self, other: &Self) bool {
        return self.raw != other.raw;
    }
}

extend Num as Default {
    @always_inline
    pub fn default() Num {
        return Num { raw: 0 };
    }
}

extend Num as Clone {
    @always_inline
    pub fn clone(self: &Self) Num {
        return *self;
    }
}

extend Num as From<i64> {
    pub fn from(v: i64) Num {
        return Num::from_i64(v);
    }
}

extend Num as Add {
    type Output = Num;
    pub fn add(self: &Num, other: &Num) Num {
        if ((self.raw | other.raw) & 1) == 0 {
            let s = (self.raw as i64 >> 1) + (other.raw as i64 >> 1);
            if s >= INLINE_MIN && s <= INLINE_MAX {
                return Num { raw: s as u64 << 1 };
            }
            return Num::from_big(BigInt::from_i64(s));
        }
        return Num::from_big(self.to_big() + other.to_big());
    }
}

extend Num as Sub {
    type Output = Num;
    pub fn sub(self: &Num, other: &Num) Num {
        if ((self.raw | other.raw) & 1) == 0 {
            let d = (self.raw as i64 >> 1) - (other.raw as i64 >> 1);
            if d >= INLINE_MIN && d <= INLINE_MAX {
                return Num { raw: d as u64 << 1 };
            }
            return Num::from_big(BigInt::from_i64(d));
        }
        return Num::from_big(self.to_big() - other.to_big());
    }
}

extend Num as Mul {
    type Output = Num;
    pub fn mul(self: &Num, other: &Num) Num {
        if ((self.raw | other.raw) & 1) == 0 {
            let va = self.raw as i64 >> 1;
            let vb = other.raw as i64 >> 1;
            if (va as u64).wrapping_add(0x7FFFFFFFu64) <= 0xFFFFFFFEu64 && (vb as u64).wrapping_add(0x7FFFFFFFu64) <= 0xFFFFFFFEu64 {
                return Num { raw: (va * vb) as u64 << 1 };
            }
            if va == 0 || vb == 0 {
                return Num::zero();
            }
        }
        return Num::from_big(self.to_big() * other.to_big());
    }
}

extend Num as Div {
    type Output = Num;
    pub fn div(self: &Num, other: &Num) Num {
        if ((self.raw | other.raw) & 1) == 0 {
            let va = self.raw as i64 >> 1;
            let vb = other.raw as i64 >> 1;
            return Num::from_i64(va / vb);
        }
        return Num::from_big(self.to_big() / other.to_big());
    }
}

extend Num as Rem {
    type Output = Num;
    pub fn rem(self: &Num, other: &Num) Num {
        if ((self.raw | other.raw) & 1) == 0 {
            let va = self.raw as i64 >> 1;
            let vb = other.raw as i64 >> 1;
            return Num::from_i64(va % vb);
        }
        return Num::from_big(self.to_big() % other.to_big());
    }
}

extend Num as BitAnd {
    type Output = Num;
    pub fn bit_and(self: &Num, other: &Num) Num {
        if ((self.raw | other.raw) & 1) == 0 {
            return Num { raw: self.raw & other.raw };
        }
        return Num::from_big(self.to_big() & other.to_big());
    }
}

extend Num as BitOr {
    type Output = Num;
    pub fn bit_or(self: &Num, other: &Num) Num {
        if ((self.raw | other.raw) & 1) == 0 {
            return Num { raw: self.raw | other.raw };
        }
        return Num::from_big(self.to_big() | other.to_big());
    }
}

extend Num as BitXor {
    type Output = Num;
    pub fn bit_xor(self: &Num, other: &Num) Num {
        if ((self.raw | other.raw) & 1) == 0 {
            return Num { raw: self.raw ^ other.raw };
        }
        return Num::from_big(self.to_big() ^ other.to_big());
    }
}

extend Num as BitNot {
    type Output = Num;
    pub fn bit_not(self: &Num) Num {
        if (self.raw & 1) == 0 {
            return Num { raw: ~self.raw & ~1u64 };
        }
        return Num::from_big(~self.to_big());
    }
}

extend Num as Shl {
    type Output = Num;
    pub fn shl(self: &Num, amount: usize) Num {
        return self.shl_val(amount);
    }
}

extend Num as Shr {
    type Output = Num;
    pub fn shr(self: &Num, amount: usize) Num {
        return self.shr_val(amount);
    }
}

extend Num as Format {
    pub fn fmt(self: &Num) String {
        return self.to_string();
    }
}

pub(package) const NONE: u32 = 0xFFFFFFFF;

/// Clears `v` and decommits physical tail pages past `keep_bytes` while retaining VA up to `va_cap_bytes`.
pub(package) fn vec_decommit_keep<T: Copy>(v: &mut Vector<T>, keep_bytes: usize, va_cap_bytes: usize) {
    let used_bytes = v.len() * sizeof(T);
    vec_decommit_used(v, used_bytes, keep_bytes, va_cap_bytes);
}

pub(package) fn vec_decommit_used<T: Copy>(v: &mut Vector<T>, used_bytes: usize, keep_bytes: usize, va_cap_bytes: usize) {
    v.clear_copy();
    let cap_bytes = v.capacity() * sizeof(T);
    if cap_bytes > va_cap_bytes {
        *v = Vector::<T>::new();
        return;
    }
    if used_bytes > keep_bytes && cap_bytes > keep_bytes {
        let dirty_end = (used_bytes + 65535 & ~65535usize).min(cap_bytes);
        Global::decommit_tail(v.as_mut_ptr(), keep_bytes, dirty_end);
    }
}

pub(package) fn vec_decommit_trunc<T: Copy>(v: &mut Vector<T>, keep_len: usize, keep_bytes: usize, va_cap_bytes: usize) {
    let used_bytes = v.len() * sizeof(T);
    let cap_bytes = v.capacity() * sizeof(T);
    if cap_bytes > va_cap_bytes {
        let keep = keep_len.min(v.len());
        let mut fresh = if keep == 0 {
            Vector::<T>::new()
        } else {
            Vector::<T>::with_capacity(keep)
        };
        for i in 0..keep {
            fresh.push(*v.at(i));
        }
        *v = fresh;
        return;
    }
    v.truncate_copy(keep_len);
    let min_keep = (keep_len * sizeof(T)).max(keep_bytes);
    if used_bytes > min_keep && cap_bytes > min_keep {
        let dirty_end = (used_bytes + 65535 & ~65535usize).min(cap_bytes);
        Global::decommit_tail(v.as_mut_ptr(), min_keep, dirty_end);
    }
}
pub(package) const LIN_MAX: u32 = 4096;
pub(module) const FORM_MAX: usize = 64;
pub(module) const MUL_TERMS_MAX: usize = 32;
const GCD_MAX: u32 = 900;

pub(package) const fn hmix(h: u64, v: u64) u64 {
    return (h ^ v).wrapping_mul(0x100000001B3u64) ^ h >> 29;
}

@inline
pub(package) fn u64_val(v: u64) Num {
    return Num::from_u64(v);
}

@inline
pub(module) fn is_big_120(k: &Num) bool {
    if k.is_inline() {
        return false;
    }
    let b = k.to_big();
    let neg = b.is_negative();
    let l1 = b.limb(1);
    if !neg {
        return l1 >> 56 != 0 || b.limb(2) != 0 || b.limb(3) != 0 || b.limb(4) != 0 || b.limb(5) != 0 || b.limb(6) != 0 || b.limb(
            7,
        ) != 0 || b.limb(8) != 0;
    }
    let ext = u64::MAX;
    if l1 >> 56 != 0xFFu64 || b.limb(2) != ext || b.limb(3) != ext || b.limb(4) != ext || b.limb(5) != ext || b.limb(6) != ext || b.limb(
        7,
    ) != ext || b.limb(8) != ext {
        return true;
    }
    return l1 == 0xFF00000000000000u64 && b.limb(0) == 0;
}

@inline
pub(package) fn wide(v: i64) Num {
    return Num::from_i64(v);
}

@always_inline
pub(package) const fn simd_fill_u32(p: []mut u32, val: u32) {
    let n = p.len();
    let v = Simd::<u32, 4>::splat(val);
    let mut i: usize = 0;
    while n - i >= 16 {
        simd::store::<u32, 4>(p, i, v);
        simd::store::<u32, 4>(p, i + 4, v);
        simd::store::<u32, 4>(p, i + 8, v);
        simd::store::<u32, 4>(p, i + 12, v);
        i += 16;
    }
    while n - i >= 4 {
        simd::store::<u32, 4>(p, i, v);
        i += 4;
    }
    while i < n {
        p[i] = val;
        i += 1;
    }
}

@always_inline
pub(package) const fn simd_fill_u64(p: []mut u64, val: u64) {
    let n = p.len();
    let v = Simd::<u64, 2>::splat(val);
    let mut i: usize = 0;
    while n - i >= 8 {
        simd::store::<u64, 2>(p, i, v);
        simd::store::<u64, 2>(p, i + 2, v);
        simd::store::<u64, 2>(p, i + 4, v);
        simd::store::<u64, 2>(p, i + 6, v);
        i += 8;
    }
    while n - i >= 2 {
        simd::store::<u64, 2>(p, i, v);
        i += 2;
    }
    if i < n {
        p[i] = val;
    }
}

@always_inline
pub(package) const fn simd_copy_u32(dst: []mut u32, src: []u32) {
    let n = dst.len().min(src.len());
    let mut i: usize = 0;
    while n - i >= 8 {
        let v0 = simd::load::<u32, 4>(src, i);
        let v1 = simd::load::<u32, 4>(src, i + 4);
        simd::store::<u32, 4>(dst, i, v0);
        simd::store::<u32, 4>(dst, i + 4, v1);
        i += 8;
    }
    while n - i >= 4 {
        let v = simd::load::<u32, 4>(src, i);
        simd::store::<u32, 4>(dst, i, v);
        i += 4;
    }
    while i < n {
        dst[i] = src[i];
        i += 1;
    }
}

@inline
pub(package) const fn simd_copy_u64(dst: []mut u64, src: []u64) {
    let n = dst.len().min(src.len());
    let mut i: usize = 0;
    while n - i >= 4 {
        let v0 = simd::load::<u64, 2>(src, i);
        let v1 = simd::load::<u64, 2>(src, i + 2);
        simd::store::<u64, 2>(dst, i, v0);
        simd::store::<u64, 2>(dst, i + 2, v1);
        i += 4;
    }
    while n - i >= 2 {
        let v = simd::load::<u64, 2>(src, i);
        simd::store::<u64, 2>(dst, i, v);
        i += 2;
    }
    if i < n {
        dst[i] = src[i];
    }
}

@cold
@noinline
pub(package) fn vec_grow_zero_u16(v: &mut Vector<u16>, n: usize) {
    if v.len() < n {
        v.resize_default(n);
    }
}

@cold
@noinline
pub(package) fn vec_grow_zero_u32(v: &mut Vector<u32>, n: usize) {
    if v.len() < n {
        v.resize_default(n);
    }
}

@inline
pub(package) fn vec_prep_u32(v: &mut Vector<u32>, n: usize) {
    if v.len() < n {
        if v.len() == 0 || v.capacity() < n {
            v.assign_fill(n, 0);
        } else {
            vec_grow_zero_u32(v, n);
        }
    } else {
        v.truncate_copy(n);
    }
}

@inline
pub(package) fn vec_simd_fill_u32(v: &mut Vector<u32>, n: usize, val: u32) {
    if val == 0 || val == 0xFFFFFFFFu32 {
        v.assign_fill(n, val);
        return;
    }
    let old = v.len();
    if old < n {
        v.assign_fill(n, 0);
    } else {
        v.truncate_copy(n);
    }
    simd_fill_u32(v.as_mut_slice(), val);
}

@inline
pub(package) fn vec_simd_fill_u64(v: &mut Vector<u64>, n: usize, val: u64) {
    if val == 0 || val == u64::MAX {
        v.assign_fill(n, val);
        return;
    }
    let old = v.len();
    if old < n {
        v.assign_fill(n, 0);
    } else {
        v.truncate_copy(n);
    }
    simd_fill_u64(v.as_mut_slice(), val);
}

@inline
pub(package) fn vec_simd_fill_bool(v: &mut Vector<bool>, n: usize, val: bool) {
    static_assert(sizeof(bool) == 1, "bool size");
    v.assign_fill(n, val);
}

@inline
pub(package) fn vec_simd_fill_num_zero(v: &mut Vector<Num>, n: usize) {
    static_assert(sizeof(Num) == 8, "Num size");
    v.assign_fill(n, Num { raw: 0 });
}

@inline
pub(package) fn vec_simd_iota_u32(v: &mut Vector<u32>, n: usize) {
    vec_prep_u32(v, n);
    let p = v.as_mut_slice();
    let m = p.len();
    let mut iv = Simd::<u32, 4>::from_array([0u32, 1u32, 2u32, 3u32]);
    let step4 = Simd::<u32, 4>::splat(4u32);
    let mut i: usize = 0;
    while m - i >= 4 {
        simd::store::<u32, 4>(p, i, iv);
        iv = iv.wrapping_add(step4);
        i += 4;
    }
    while i < m {
        p[i] = i as u32;
        i += 1;
    }
}

// Open-addressed hash slot for `HashU32U32`; live iff `stamp == table.now` for O(1) generation-stamped clear.
pub(module) struct HashU32Slot {
    key: u32,
    val: u32,
    stamp: u32,
}

extend HashU32Slot as Default {
    pub fn default() HashU32Slot {
        return HashU32Slot { key: 0, val: 0, stamp: 0 };
    }
}

/// Generation-stamped open-addressed `u32 -> u32` hash map with O(1) `clear` and tail-page decommit on shrink.
pub(package) struct HashU32U32 {
    slots: Vector<HashU32Slot>,
    pub(module) len: usize,
    now: u32,
}

extend HashU32U32 {
    pub(package) const fn new() HashU32U32 {
        return HashU32U32 { slots: Vector::<HashU32Slot>::new(), len: 0, now: 1 };
    }

    pub(package) const fn len(self: &Self) usize {
        return self.len;
    }

    pub(package) const fn clear(self: &mut Self) {
        self.len = 0;
        if self.slots.len() == 0 {
            return;
        }
        self.now = self.now.wrapping_add(1);
        if unlikely(self.now == 0) {
            for i in 0..self.slots.len() {
                self.slots.index_mut(i).stamp = 0;
            }
            self.now = 1;
        }
    }

    pub(package) fn clear_keeping(self: &mut Self, max_cap: usize) {
        let old_len = self.len;
        self.len = 0;
        if self.slots.len() > max_cap {
            let cap_bytes = self.slots.capacity() * sizeof(HashU32Slot);
            if self.slots.len() > 1048576 || cap_bytes > 16 * 1024 * 1024 {
                self.slots = Vector::<HashU32Slot>::new();
                self.now = 1;
                return;
            }
            self.clear();
            if old_len > 2048 {
                let used_bytes = self.slots.len() * sizeof(HashU32Slot);
                if used_bytes > 65536 {
                    let dirty_end = (used_bytes + 65535 & ~65535usize).min(cap_bytes);
                    Global::decommit_tail(self.slots.as_mut_ptr(), 65536, dirty_end);
                }
            }
            return;
        }
        self.clear();
    }

    @always_inline
    const fn slot_of(k: u32, mask: usize) usize {
        let h = k.wrapping_mul(0x9E3779B1u32);
        return (h ^ h >> 16) as usize & mask;
    }

    @always_inline
    pub(package) const fn get(self: &Self, k: &u32) Option<&u32> {
        let cap = self.slots.len();
        if self.len == 0 || unlikely(cap == 0) {
            return None;
        }
        let mask = cap - 1;
        let key = *k;
        let now = self.now;
        let mut i = HashU32U32::slot_of(key, mask);
        for _ in 0..cap {
            let p = self.slots.at(i);
            if p.stamp != now {
                return None;
            }
            if p.key == key {
                return Some(&p.val);
            }
            i = i + 1 & mask;
        }
        return None;
    }

    @always_inline
    pub(package) const fn contains_key(self: &Self, k: &u32) bool {
        return self.get(k).is_some();
    }

    @noinline
    fn grow(self: &mut Self) {
        let old_cap = self.slots.len();
        let new_cap = if old_cap == 0 {
            32usize
        } else {
            old_cap * 2
        };
        let mask = new_cap - 1;
        let mut nslots = Vector::<HashU32Slot>::with_capacity(new_cap);
        nslots.resize_default(new_cap);
        let now = self.now;
        for j in 0..old_cap {
            let oe = self.slots.at(j);
            if oe.stamp != now {
                continue;
            }
            let key = oe.key;
            let val = oe.val;
            let mut i = HashU32U32::slot_of(key, mask);
            for _ in 0..new_cap {
                let ne = nslots.index_mut(i);
                if ne.stamp == 0 {
                    ne.stamp = 1;
                    ne.key = key;
                    ne.val = val;
                    break;
                }
                i = i + 1 & mask;
            }
        }
        self.slots = nslots;
        self.now = 1;
    }

    @always_inline
    pub(package) fn insert(self: &mut Self, k: u32, v: u32) {
        if unlikely(3 * (self.len + 1) > 2 * self.slots.len()) {
            self.grow();
        }
        let cap = self.slots.len();
        let mask = cap - 1;
        let now = self.now;
        let mut i = HashU32U32::slot_of(k, mask);
        for _ in 0..cap {
            let p = self.slots.index_mut(i);
            if p.stamp != now {
                p.stamp = now;
                p.key = k;
                p.val = v;
                self.len += 1;
                return;
            }
            if p.key == k {
                p.val = v;
                return;
            }
            i = i + 1 & mask;
        }
    }

    @always_inline
    pub(package) fn get_or_insert(self: &mut Self, k: u32, v: u32) (u32, bool) {
        if unlikely(3 * (self.len + 1) > 2 * self.slots.len()) {
            self.grow();
        }
        let cap = self.slots.len();
        let mask = cap - 1;
        let now = self.now;
        let mut i = HashU32U32::slot_of(k, mask);
        for _ in 0..cap {
            let p = self.slots.index_mut(i);
            if p.stamp != now {
                p.stamp = now;
                p.key = k;
                p.val = v;
                self.len += 1;
                return v, true;
            }
            if p.key == k {
                return p.val, false;
            }
            i = i + 1 & mask;
        }
        return v, false;
    }
}

extend HashU32U32 as Default {
    pub fn default() HashU32U32 {
        return HashU32U32::new();
    }
}

/// Direct-indexed value slot for `HybridU32Map.fast`, valid iff `stamp == map.now`.
pub(package) struct FastU32Slot {
    pub(package) val: u32,
    pub(package) stamp: u32,
}

extend FastU32Slot as Default {
    pub fn default() FastU32Slot {
        return FastU32Slot { val: 0, stamp: 0 };
    }
}

const HYBRID_FAST_CAP: usize = 32768;

/// Two-tier `u32 -> u32` map: O(1) direct array lookup for keys `< HYBRID_FAST_CAP`, spilling larger keys to `ovf`.
pub(package) struct HybridU32Map {
    fast: Vector<FastU32Slot>,
    ovf: HashU32U32,
    len: usize,
    now: u32,
}

extend HybridU32Map {
    pub(package) const fn new() HybridU32Map {
        return HybridU32Map { fast: Vector::<FastU32Slot>::new(), ovf: HashU32U32::new(), len: 0, now: 1 };
    }

    pub(package) const fn len(self: &Self) usize {
        return self.len;
    }

    pub(package) const fn ovf_empty(self: &Self) bool {
        return self.ovf.len == 0;
    }

    @always_inline
    pub(package) const fn remove_fast(self: &mut Self, k: u32) bool {
        if unlikely(self.ovf.len != 0) {
            return false;
        }
        let ku = k as usize;
        if likely(ku < self.fast.len()) {
            let p = unsafe (self.fast.as_mut_ptr() + ku);
            if unsafe (*p).stamp == self.now {
                unsafe (*p).stamp = 0;
                self.len -= 1;
            }
        }
        return true;
    }

    pub(package) const fn clear(self: &mut Self) {
        self.len = 0;
        if self.fast.len() != 0 {
            self.now = self.now.wrapping_add(1);
            if unlikely(self.now == 0) {
                for i in 0..self.fast.len() {
                    self.fast.index_mut(i).stamp = 0;
                }
                self.now = 1;
            }
        }
        if unlikely(self.ovf.len != 0) {
            self.ovf.clear();
        }
    }

    pub(package) fn clear_keeping(self: &mut Self, max_cap: usize) {
        self.clear();
        if self.fast.len() > 4096 {
            vec_decommit_trunc(&mut self.fast, 0, 16384, 262144);
            self.now = 1;
        }
        if self.ovf.slots.len() != 0 {
            self.ovf.clear_keeping(max_cap);
        }
    }

    @cold
    @noinline
    fn grow_fast(self: &mut Self, ku: usize) {
        let mut cap = if self.fast.len() == 0 {
            128usize
        } else {
            self.fast.len() * 2
        };
        while cap <= ku && cap < HYBRID_FAST_CAP {
            cap *= 2;
        }
        if cap > HYBRID_FAST_CAP {
            cap = HYBRID_FAST_CAP;
        }
        self.fast.resize_default(cap);
    }

    @cold
    @noinline
    const fn get_ovf(self: &Self, k: &u32) Option<&u32> {
        return self.ovf.get(k);
    }

    @cold
    @noinline
    fn insert_ovf(self: &mut Self, k: u32, v: u32) {
        let old = self.ovf.len;
        self.ovf.insert(k, v);
        if self.ovf.len != old {
            self.len += 1;
        }
    }

    pub(package) fn ensure_fast(self: &mut Self, n: usize) {
        let want = n.min(HYBRID_FAST_CAP);
        if want > self.fast.len() {
            self.grow_fast(want - 1);
        }
    }

    @always_inline
    pub(package) const fn fast_len(self: &Self) usize {
        return self.fast.len();
    }

    @always_inline
    pub(package) const fn fast_mut_ptr(self: &mut Self) *mut FastU32Slot {
        return self.fast.as_mut_ptr();
    }

    @always_inline
    pub(package) const fn stamp_now(self: &Self) u32 {
        return self.now;
    }

    @always_inline
    pub(package) const fn set_len(self: &mut Self, n: usize) {
        self.len = n;
    }

    @cold
    @noinline
    pub(package) fn get_or_insert_ovf(self: &mut Self, k: u32, v: u32) (u32, bool) {
        let (res, ins) = self.ovf.get_or_insert(k, v);
        if ins {
            self.len += 1;
        }
        return res, ins;
    }

    @always_inline
    pub(package) const fn get(self: &Self, k: &u32) Option<&u32> {
        let key = (*k) as usize;
        if likely(key < self.fast.len()) {
            let p = self.fast.at(key);
            if p.stamp == self.now {
                return Some(&p.val);
            }
            return None;
        }
        if likely(key < HYBRID_FAST_CAP) {
            return None;
        }
        return self.get_ovf(k);
    }

    @always_inline
    pub(package) const fn contains_key(self: &Self, k: &u32) bool {
        return self.get(k).is_some();
    }

    @always_inline
    pub(package) fn insert(self: &mut Self, k: u32, v: u32) {
        let ku = k as usize;
        if likely(ku < HYBRID_FAST_CAP) {
            if unlikely(ku >= self.fast.len()) {
                self.grow_fast(ku);
            }
            let p = self.fast.index_mut(ku);
            if p.stamp != self.now {
                p.stamp = self.now;
                self.len += 1;
            }
            p.val = v;
            return;
        }
        self.insert_ovf(k, v);
    }

    @always_inline
    pub(package) fn get_or_insert(self: &mut Self, k: u32, v: u32) (u32, bool) {
        let ku = k as usize;
        if likely(ku < HYBRID_FAST_CAP) {
            if unlikely(ku >= self.fast.len()) {
                self.grow_fast(ku);
            }
            let p = self.fast.index_mut(ku);
            if p.stamp == self.now {
                return p.val, false;
            }
            p.stamp = self.now;
            p.val = v;
            self.len += 1;
            return v, true;
        }
        return self.get_or_insert_ovf(k, v);
    }
}

extend HybridU32Map as Default {
    pub fn default() HybridU32Map {
        return HybridU32Map::new();
    }
}

// Open-addressed hash slot for `HashU32Set`; occupied iff `stamp == set.now`.
pub(module) struct HashU32SetSlot {
    key: u32,
    stamp: u32,
}

extend HashU32SetSlot as Default {
    pub fn default() HashU32SetSlot {
        return HashU32SetSlot { key: 0, stamp: 0 };
    }
}

/// Generation-stamped open-addressed `u32` hash set with O(1) `clear` and tail-page decommit.
pub(package) struct HashU32Set {
    slots: Vector<HashU32SetSlot>,
    len: usize,
    now: u32,
}

extend HashU32Set {
    pub(package) const fn new() HashU32Set {
        return HashU32Set { slots: Vector::<HashU32SetSlot>::new(), len: 0, now: 1 };
    }

    pub(package) const fn clear(self: &mut Self) {
        self.len = 0;
        if self.slots.len() == 0 {
            return;
        }
        self.now = self.now.wrapping_add(1);
        if unlikely(self.now == 0) {
            for i in 0..self.slots.len() {
                self.slots.index_mut(i).stamp = 0;
            }
            self.now = 1;
        }
    }

    pub(package) fn clear_keeping(self: &mut Self, max_cap: usize) {
        let old_len = self.len;
        self.len = 0;
        if self.slots.len() > max_cap {
            let cap_bytes = self.slots.capacity() * sizeof(HashU32SetSlot);
            if self.slots.len() > 1048576 || cap_bytes > 16 * 1024 * 1024 {
                self.slots = Vector::<HashU32SetSlot>::new();
                self.now = 1;
                return;
            }
            self.clear();
            if old_len > 4096 {
                let used_bytes = self.slots.len() * sizeof(HashU32SetSlot);
                if used_bytes > 262144 {
                    let dirty_end = (used_bytes + 65535 & ~65535usize).min(cap_bytes);
                    Global::decommit_tail(self.slots.as_mut_ptr(), 262144, dirty_end);
                }
            }
            return;
        }
        self.clear();
    }

    @always_inline
    pub(package) const fn contains_key(self: &Self, k: &u32) bool {
        let cap = self.slots.len();
        if self.len == 0 || unlikely(cap == 0) {
            return false;
        }
        let mask = cap - 1;
        let key = *k;
        let now = self.now;
        let mut i = HashU32U32::slot_of(key, mask);
        for _ in 0..cap {
            let p = self.slots.at(i);
            if p.stamp != now {
                return false;
            }
            if p.key == key {
                return true;
            }
            i = i + 1 & mask;
        }
        return false;
    }

    @noinline
    fn grow(self: &mut Self) {
        let old_cap = self.slots.len();
        let new_cap = if old_cap == 0 {
            32usize
        } else {
            old_cap * 2
        };
        let mask = new_cap - 1;
        let mut nslots = Vector::<HashU32SetSlot>::with_capacity(new_cap);
        nslots.resize_default(new_cap);
        let now = self.now;
        for j in 0..old_cap {
            let oe = self.slots.at(j);
            if oe.stamp != now {
                continue;
            }
            let key = oe.key;
            let mut i = HashU32U32::slot_of(key, mask);
            for _ in 0..new_cap {
                let ne = nslots.index_mut(i);
                if ne.stamp == 0 {
                    ne.stamp = 1;
                    ne.key = key;
                    break;
                }
                i = i + 1 & mask;
            }
        }
        self.slots = nslots;
        self.now = 1;
    }

    @always_inline
    pub(package) fn insert(self: &mut Self, k: u32, _v: bool) {
        if unlikely(3 * (self.len + 1) > 2 * self.slots.len()) {
            self.grow();
        }
        let cap = self.slots.len();
        let mask = cap - 1;
        let now = self.now;
        let mut i = HashU32U32::slot_of(k, mask);
        for _ in 0..cap {
            let p = self.slots.index_mut(i);
            if p.stamp != now {
                p.stamp = now;
                p.key = k;
                self.len += 1;
                return;
            }
            if p.key == k {
                return;
            }
            i = i + 1 & mask;
        }
    }
}

extend HashU32Set as Default {
    pub fn default() HashU32Set {
        return HashU32Set::new();
    }
}

/// Open-addressed hash slot for `HashU64U32`; live iff `stamp == table.now`.
pub(package) struct HashU64Slot {
    pub(package) key: u64,
    pub(package) val: u32,
    pub(package) stamp: u32,
}

extend HashU64Slot as Default {
    pub fn default() HashU64Slot {
        return HashU64Slot { key: 0, val: 0, stamp: 0 };
    }
}

/// Generation-stamped open-addressed `u64 -> u32` hash map used for term hash-consing and congruence signatures.
pub(package) struct HashU64U32 {
    pub(package) slots: Vector<HashU64Slot>,
    pub(package) len: usize,
    pub(package) now: u32,
}

extend HashU64U32 {
    pub(package) fn new() HashU64U32 {
        return HashU64U32 { slots: Vector::<HashU64Slot>::new(), len: 0, now: 1 };
    }

    pub(package) const fn len(self: &Self) usize {
        return self.len;
    }

    pub(package) const fn clear(self: &mut Self) {
        self.len = 0;
        if self.slots.len() == 0 {
            return;
        }
        self.now = self.now.wrapping_add(1);
        if unlikely(self.now == 0) {
            for i in 0..self.slots.len() {
                self.slots.index_mut(i).stamp = 0;
            }
            self.now = 1;
        }
    }

    pub(package) fn clear_keeping(self: &mut Self, max_cap: usize) {
        let old_len = self.len;
        self.len = 0;
        if self.slots.len() > max_cap {
            let cap_bytes = self.slots.capacity() * sizeof(HashU64Slot);
            if self.slots.len() > 1048576 || cap_bytes > 16 * 1024 * 1024 {
                self.slots.clear_copy();
                self.slots = Vector::<HashU64Slot>::new();
                self.now = 1;
                return;
            }
            self.clear();
            if old_len > 2048 {
                let used_bytes = self.slots.len() * sizeof(HashU64Slot);
                if used_bytes > 65536 {
                    let dirty_end = (used_bytes + 65535 & ~65535usize).min(cap_bytes);
                    Global::decommit_tail(self.slots.as_mut_ptr(), 65536, dirty_end);
                }
            }
            return;
        }
        self.clear();
    }

    pub(package) fn reserve(self: &mut Self, n: usize) {
        if 2 * n <= self.slots.len() {
            return;
        }
        let mut new_cap: usize = if self.slots.len() == 0 {
            32
        } else {
            self.slots.len() * 2
        };
        for _s in 0..32 {
            if 2 * n <= new_cap {
                break;
            }
            new_cap *= 2;
        }
        self.grow_to(new_cap);
    }

    @always_inline
    pub(package) const fn slot_of(k: u64, mask: usize) usize {
        return (k.wrapping_mul(0x9E3779B97F4A7C15u64) >> 32) as usize & mask;
    }

    @always_inline
    pub(package) const fn get(self: &Self, k: &u64) Option<&u32> {
        let cap = self.slots.len();
        if self.len == 0 || unlikely(cap == 0) {
            return None;
        }
        let mask = cap - 1;
        let key = *k;
        let now = self.now;
        let mut i = HashU64U32::slot_of(key, mask);
        for _ in 0..cap {
            let p = self.slots.at(i);
            if p.stamp != now {
                return None;
            }
            if p.key == key {
                return Some(&p.val);
            }
            i = i + 1 & mask;
        }
        return None;
    }

    @always_inline
    pub(package) const fn contains_key(self: &Self, k: &u64) bool {
        return self.get(k).is_some();
    }

    @noinline
    fn grow_to(self: &mut Self, new_cap: usize) {
        let old_cap = self.slots.len();
        let mask = new_cap - 1;
        let mut nslots = Vector::<HashU64Slot>::with_capacity(new_cap);
        nslots.resize_default(new_cap);
        let now = self.now;
        for j in 0..old_cap {
            let oe = self.slots.at(j);
            if oe.stamp != now {
                continue;
            }
            let key = oe.key;
            let val = oe.val;
            let mut i = HashU64U32::slot_of(key, mask);
            for _ in 0..new_cap {
                let ne = nslots.index_mut(i);
                if ne.stamp == 0 {
                    ne.stamp = 1;
                    ne.key = key;
                    ne.val = val;
                    break;
                }
                i = i + 1 & mask;
            }
        }
        self.slots = nslots;
        self.now = 1;
    }

    @noinline
    pub(package) fn grow(self: &mut Self) {
        let old_cap = self.slots.len();
        let new_cap = if old_cap == 0 {
            32usize
        } else {
            old_cap * 2
        };
        self.grow_to(new_cap);
    }

    @always_inline
    pub(package) fn insert(self: &mut Self, k: u64, v: u32) {
        if unlikely(3 * (self.len + 1) > 2 * self.slots.len()) {
            self.grow();
        }
        let cap = self.slots.len();
        let mask = cap - 1;
        let now = self.now;
        let mut i = HashU64U32::slot_of(k, mask);
        for _ in 0..cap {
            let p = self.slots.index_mut(i);
            if p.stamp != now {
                p.stamp = now;
                p.key = k;
                p.val = v;
                self.len += 1;
                return;
            }
            if p.key == k {
                p.val = v;
                return;
            }
            i = i + 1 & mask;
        }
    }

    @always_inline
    pub(package) fn insert_if_new(self: &mut Self, k: u64, v: u32) bool {
        if unlikely(3 * (self.len + 1) > 2 * self.slots.len()) {
            self.grow();
        }
        let cap = self.slots.len();
        let mask = cap - 1;
        let now = self.now;
        let mut i = HashU64U32::slot_of(k, mask);
        for _ in 0..cap {
            let p = self.slots.index_mut(i);
            if p.stamp != now {
                p.stamp = now;
                p.key = k;
                p.val = v;
                self.len += 1;
                return true;
            }
            if p.key == k {
                return false;
            }
            i = i + 1 & mask;
        }
        return false;
    }

    @always_inline
    pub(package) fn get_or_insert(self: &mut Self, k: u64, v: u32) (u32, bool) {
        if unlikely(3 * (self.len + 1) > 2 * self.slots.len()) {
            self.grow();
        }
        let cap = self.slots.len();
        let mask = cap - 1;
        let now = self.now;
        let mut i = HashU64U32::slot_of(k, mask);
        for _ in 0..cap {
            let p = self.slots.index_mut(i);
            if p.stamp != now {
                p.stamp = now;
                p.key = k;
                p.val = v;
                self.len += 1;
                return v, true;
            }
            if p.key == k {
                return p.val, false;
            }
            i = i + 1 & mask;
        }
        return v, false;
    }
}

@inline
pub(package) const fn gcd_u64(a0: u64, b0: u64) u64 {
    if a0 == 0 {
        return b0;
    }
    if b0 == 0 {
        return a0;
    }
    let za = a0.trailing_zeros() as u64;
    let zb = b0.trailing_zeros() as u64;
    let shift = pick(za < zb, za, zb);
    let mut a = a0 >> za;
    let mut b = b0 >> zb;
    if a == 1 || b == 1 {
        return 1u64 << shift;
    }
    for _t in 0..128 {
        if a == b {
            break;
        }
        if a > b {
            a -= b;
            a >>= a.trailing_zeros() as u64;
        } else {
            b -= a;
            b >>= b.trailing_zeros() as u64;
        }
    }
    return a << shift;
}

@inline
pub(package) fn fill_u8(v: &mut Vector<u8>, byte: u8) {
    let n = v.len();
    if n != 0 {
        v.assign_fill(n, byte);
    }
}

@inline
pub(package) fn zero_vec<T: Copy + Default>(v: &mut Vector<T>) {
    let n = v.len();
    if n != 0 {
        v.assign_fill(n, T::default());
    }
}

@inline
pub(package) const fn big_pow2_exp(b: &BigInt) i32 {
    if b.is_negative() || b.is_zero() {
        return -1;
    }
    let l0 = b.limb(0);
    if l0 != 0 && (l0 & l0 - 1) != 0 {
        return -1;
    }
    let tz = b.trailing_zeros();
    let lim = tz / 64;
    let bit = 1u64 << (tz % 64) as u64;
    if b.limb(lim) != bit {
        return -1;
    }
    for j in lim + 1..NUM_LIMBS {
        if b.limb(j) != 0 {
            return -1;
        }
    }
    return tz as i32;
}

@inline
pub(package) const fn big_mod_pow2(a: &BigInt, k: usize) BigInt {
    let mut r = BigInt::zero();
    let full = k / 64;
    for j in 0..full {
        r.set_limb(j, a.limb(j));
    }
    let rem = k % 64;
    if rem != 0 {
        r.set_limb(full, a.limb(full) & (1u64 << rem as u64) - 1);
    }
    return r;
}

@inline
pub(package) const fn fits_u128_w(x: &BigInt) bool {
    return (x.limb(2) | x.limb(3) | x.limb(4) | x.limb(5) | x.limb(6) | x.limb(7) | x.limb(8)) == 0;
}

@inline
pub(package) const fn u128_to_big(lo: u64, hi: u64) BigInt {
    let mut r = BigInt::zero();
    r.set_limb(0, lo);
    r.set_limb(1, hi);
    return r;
}

pub(package) fn gcd_u128(mut a0: u64, mut a1: u64, mut b0: u64, mut b1: u64) (u64, u64) {
    for _ in 0..256u32 {
        if a1 == 0 && b1 == 0 {
            return (gcd_u64(a0, b0), 0);
        }
        if a1 == b1 && a0 == b0 {
            return (a0, a1);
        }
        if a1 < b1 || a1 == b1 && a0 < b0 {
            let t0 = a0;
            let t1 = a1;
            a0 = b0;
            a1 = b1;
            b0 = t0;
            b1 = t1;
        }
        if b1 == 0 {
            let mut ua = u128::zero();
            ua.set_limb(0, a0);
            ua.set_limb(1, a1);
            let ub = u128::from_u64(b0);
            let mut ur = u128::zero();
            let _ = ua.divmod(&ub, &mut ur);
            return (gcd_u64(b0, ur.limb(0)), 0);
        }
        if a1 > b1 << 3 && b1 >> 61 == 0 {
            let mut ua = u128::zero();
            ua.set_limb(0, a0);
            ua.set_limb(1, a1);
            let mut ub = u128::zero();
            ub.set_limb(0, b0);
            ub.set_limb(1, b1);
            let mut ur = u128::zero();
            let _ = ua.divmod(&ub, &mut ur);
            a0 = ur.limb(0);
            a1 = ur.limb(1);
            if (a0 | a1) == 0 {
                return (b0, b1);
            }
            if a0 == 0 {
                let tz = a1.trailing_zeros();
                a0 = a1 >> tz as u64;
                a1 = 0;
            } else {
                let tz = a0.trailing_zeros();
                if tz != 0 {
                    a0 = a0 >> tz as u64 | a1 << (64 - tz) as u64;
                    a1 = a1 >> tz as u64;
                }
            }
            continue;
        }
        let borrow = (a0 < b0) as u64;
        a0 = a0.wrapping_sub(b0);
        a1 = a1.wrapping_sub(b1).wrapping_sub(borrow);
        if (a0 | a1) == 0 {
            return (b0, b1);
        }
        if a0 == 0 {
            let tz = a1.trailing_zeros();
            a0 = a1 >> tz as u64;
            a1 = 0;
        } else {
            let tz = a0.trailing_zeros();
            if tz != 0 {
                a0 = a0 >> tz as u64 | a1 << (64 - tz) as u64;
                a1 = a1 >> tz as u64;
            }
        }
    }
    return (1, 0);
}

pub(package) fn big_div_euclid(a: &BigInt, b: &BigInt) BigInt {
    let pk = big_pow2_exp(b);
    if pk >= 0 {
        return a.shr(pk as usize);
    }
    if !b.is_negative() && fits_u128_w(b) {
        if !a.is_negative() && fits_u128_w(a) {
            let mut ua = u128::zero();
            ua.set_limb(0, a.limb(0));
            ua.set_limb(1, a.limb(1));
            let mut ub = u128::zero();
            ub.set_limb(0, b.limb(0));
            ub.set_limb(1, b.limb(1));
            let mut ur = u128::zero();
            let uq = ua.divmod(&ub, &mut ur);
            return u128_to_big(uq.limb(0), uq.limb(1));
        }
        if a.is_negative() {
            let an = BigInt::zero() - *a;
            if fits_u128_w(&an) {
                let mut ua = u128::zero();
                ua.set_limb(0, an.limb(0));
                ua.set_limb(1, an.limb(1));
                let mut ub = u128::zero();
                ub.set_limb(0, b.limb(0));
                ub.set_limb(1, b.limb(1));
                let mut ur = u128::zero();
                let uq = ua.divmod(&ub, &mut ur);
                let mut q = u128_to_big(uq.limb(0), uq.limb(1));
                if !ur.is_zero() {
                    q = q + BigInt::one();
                }
                return BigInt::zero() - q;
            }
        }
    }
    return a.div_euclid(b);
}

pub(package) fn big_rem_euclid(a: &BigInt, b: &BigInt) BigInt {
    let pk = big_pow2_exp(b);
    if pk >= 0 {
        return big_mod_pow2(a, pk as usize);
    }
    if !b.is_negative() && fits_u128_w(b) {
        if !a.is_negative() && fits_u128_w(a) {
            let mut ua = u128::zero();
            ua.set_limb(0, a.limb(0));
            ua.set_limb(1, a.limb(1));
            let mut ub = u128::zero();
            ub.set_limb(0, b.limb(0));
            ub.set_limb(1, b.limb(1));
            let mut ur = u128::zero();
            let _ = ua.divmod(&ub, &mut ur);
            return u128_to_big(ur.limb(0), ur.limb(1));
        }
        if a.is_negative() {
            let an = BigInt::zero() - *a;
            if fits_u128_w(&an) {
                let mut ua = u128::zero();
                ua.set_limb(0, an.limb(0));
                ua.set_limb(1, an.limb(1));
                let mut ub = u128::zero();
                ub.set_limb(0, b.limb(0));
                ub.set_limb(1, b.limb(1));
                let mut ur = u128::zero();
                let _ = ua.divmod(&ub, &mut ur);
                if ur.is_zero() {
                    return BigInt::zero();
                }
                let r_big = u128_to_big(ur.limb(0), ur.limb(1));
                return *b - r_big;
            }
        }
    }
    return a.rem_euclid(b);
}

pub(package) fn gcd(a0: Num, b0: Num) Num {
    if b0.is_zero() {
        return a0;
    }
    if a0.is_zero() {
        return b0;
    }
    if a0 == b0 {
        return a0;
    }
    if fits_u64(&a0) && fits_u64(&b0) {
        return u64_val(gcd_u64(a0.limb(0), b0.limb(0)));
    }
    let mut a = a0.to_big();
    let mut b = b0.to_big();
    let za = if (a.limb(0) & 1) != 0 {
        0usize
    } else {
        a.trailing_zeros()
    };
    let zb = if (b.limb(0) & 1) != 0 {
        0usize
    } else {
        b.trailing_zeros()
    };
    let shift = pick(za < zb, za, zb);
    if za != 0 {
        a = a.shr(za);
    }
    if zb != 0 {
        b = b.shr(zb);
    }
    if a < b {
        let t = a;
        a = b;
        b = t;
    }
    let one = BigInt::one();
    for _s in 0..GCD_MAX {
        if b.is_zero() {
            return Num::from_big(
                if shift != 0 {
                    a.shl(shift)
                } else {
                    a
                },
            );
        }
        if a == one || b == one {
            return Num::from_big(
                if shift != 0 {
                    one.shl(shift)
                } else {
                    one
                },
            );
        }
        if fits_u64_w(&a) && fits_u64_w(&b) {
            let g64 = gcd_u64(a.limb(0), b.limb(0));
            if shift == 0 {
                return u64_val(g64);
            }
            return Num::from_big(u64_val_w::<NUM_BITS>(g64).shl(shift));
        }
        if fits_u128_w(&a) && fits_u128_w(&b) {
            let (g0, g1) = gcd_u128(a.limb(0), a.limb(1), b.limb(0), b.limb(1));
            let g = u128_to_big(g0, g1);
            return Num::from_big(
                if shift != 0 {
                    g.shl(shift)
                } else {
                    g
                },
            );
        }
        let mut r = a.rem_euclid(&b);
        if !r.is_zero() && (r.limb(0) & 1) == 0 {
            r = r.shr(r.trailing_zeros());
        }
        a = b;
        b = r;
    }
    return Num::one();
}

@inline
fn fits_u64(x: &Num) bool {
    if x.is_inline() {
        return !x.is_negative();
    }
    if x.is_negative() {
        return false;
    }
    let b = x.to_big();
    return fits_u64_w(&b);
}

@inline
pub(package) fn fits_i64(x: &Num) bool {
    return x.in_i64();
}

pub(package) fn mag(x: Num) Option<Num> {
    if x.is_negative() {
        return ck(Num::zero().checked_sub(&x));
    }
    return Some(x);
}

pub(package) fn coef_gcd(v: &Vector<LinTerm>, s: usize, e: usize) Option<Num> {
    let mut g = Num::zero();
    let one = Num::one();
    let mut is_one = false;
    for j in s..e {
        let a = switch mag(v[j].c) {
            Some(x) => x,
            None => {
                return None;
            },
        };
        if !is_one {
            g = if g.is_zero() {
                a
            } else {
                gcd(g, a)
            };
            is_one = g == one;
        }
    }
    return Some(g);
}

pub(module) const fn scale(c: Num, v: Num) Option<Num> {
    if c == Num::one() {
        return Some(v);
    }
    if c == wide(-1) {
        return ck(Num::zero().checked_sub(&v));
    }
    return ck(c.checked_mul(&v));
}

pub(package) fn add_product(k: &mut Num, c: Num, v: Num) bool {
    if v.raw == 0 || c.raw == 0 {
        return true;
    }
    let kr = k.raw;
    if likely((kr & 1) == 0 && (v.raw & 1) == 0) {
        if c.raw == 2u64 {
            if let Some(s) = (kr as i64).checked_add(v.raw as i64) {
                *k = Num { raw: s as u64 };
                return true;
            }
        } else if c.raw == 0xFFFFFFFFFFFFFFFEu64 {
            if let Some(s) = (kr as i64).checked_sub(v.raw as i64) {
                *k = Num { raw: s as u64 };
                return true;
            }
        }
    }
    if let Some(p) = scale(c, v) {
        if let Some(r) = ck(k.checked_add(&p)) {
            *k = r;
            return true;
        }
    }
    return false;
}

/// One `(coefficient, atom_term_id)` term inside a normalized linear inequality (`sum(c * atom) + k <= 0`).
pub(package) struct LinTerm {
    pub(package) c: Num,
    pub(package) atom: u32,
}

/// Rejects `-2^(NUM_BITS - 1)` from all checked arithmetic so every surviving `Num` has an exact negation.
@inline
pub(package) fn ck(r: Option<Num>) Option<Num> {
    if let Some(v) = r {
        if !v.is_inline() && v.is_negative() {
            let b = v.to_big();
            if b.limb(NUM_LIMBS - 1) == 1u64 << 63 {
                for j in 0..NUM_LIMBS - 1 {
                    if b.limb(j) != 0 {
                        return r;
                    }
                }
                return None;
            }
        }
    }
    return r;
}

pub(package) fn merge_terms(v: &mut Vector<LinTerm>, s: usize, e: usize) Option<usize> {
    let n = e - s;
    if n == 0 {
        return Some(s);
    }
    let vp = v.index_range_mut(s..e);
    if n == 1 {
        if vp[0].c.is_zero() {
            return Some(s);
        }
        return Some(e);
    }
    if n == 2 {
        let mut a = vp[0];
        let b = vp[1];
        if a.atom == b.atom {
            if ((a.c.raw | b.c.raw) & 1) == 0 {
                let sum = (a.c.raw as i64 >> 1) + (b.c.raw as i64 >> 1);
                if sum >= INLINE_MIN && sum <= INLINE_MAX {
                    if sum == 0 {
                        return Some(s);
                    }
                    a.c = Num { raw: sum as u64 << 1 };
                    vp[0] = a;
                    return Some(s + 1);
                }
            }
            a.c = (switch ck(a.c.checked_add(&b.c)) {
                Some(c) => c,
                None => {
                    return None;
                },
            });
            if a.c.is_zero() {
                return Some(s);
            }
            vp[0] = a;
            return Some(s + 1);
        }
        if a.atom > b.atom {
            vp[0] = b;
            vp[1] = a;
        }
        let mut o: usize = 0;
        if !vp[0].c.is_zero() {
            o += 1;
        }
        if !vp[1].c.is_zero() {
            if o != 1 {
                vp[o] = vp[1];
            }
            o += 1;
        }
        return Some(s + o);
    }
    return merge_terms_many(vp, s);
}

@noinline
fn merge_terms_many(vp: []mut LinTerm, s: usize) Option<usize> {
    let n = vp.len();
    if n <= 32 {
        for j in 1..n {
            let x = vp[j];
            let mut q = j;
            while q > 0 && vp[q - 1].atom > x.atom {
                vp[q] = vp[q - 1];
                q -= 1;
            }
            vp[q] = x;
        }
    } else {
        let mut sorted = true;
        for j in 1..n {
            if vp[j - 1].atom > vp[j].atom {
                sorted = false;
                break;
            }
        }
        if !sorted {
            let mut start = n / 2;
            while start > 0 {
                start -= 1;
                let mut root = start;
                while root * 2 + 1 < n {
                    let mut child = root * 2 + 1;
                    if child + 1 < n && vp[child].atom < vp[child + 1].atom {
                        child += 1;
                    }
                    if vp[root].atom < vp[child].atom {
                        let tmp = vp[root];
                        vp[root] = vp[child];
                        vp[child] = tmp;
                        root = child;
                    } else {
                        break;
                    }
                }
            }
            let mut end = n;
            while end > 1 {
                end -= 1;
                let tmp = vp[end];
                vp[end] = vp[0];
                vp[0] = tmp;
                let mut root = 0usize;
                while root * 2 + 1 < end {
                    let mut child = root * 2 + 1;
                    if child + 1 < end && vp[child].atom < vp[child + 1].atom {
                        child += 1;
                    }
                    if vp[root].atom < vp[child].atom {
                        let t2 = vp[root];
                        vp[root] = vp[child];
                        vp[child] = t2;
                        root = child;
                    } else {
                        break;
                    }
                }
            }
        }
    }
    let mut o: usize = 0;
    let mut j: usize = 0;
    while j < n {
        let mut x = vp[j];
        j += 1;
        while j < n && vp[j].atom == x.atom {
            let c2 = vp[j].c;
            if ((x.c.raw | c2.raw) & 1) == 0 {
                let sum = (x.c.raw as i64 >> 1) + (c2.raw as i64 >> 1);
                if sum >= INLINE_MIN && sum <= INLINE_MAX {
                    x.c = Num { raw: sum as u64 << 1 };
                    j += 1;
                    continue;
                }
            }
            x.c = (switch ck(x.c.checked_add(&c2)) {
                Some(c) => c,
                None => {
                    return None;
                },
            });
            j += 1;
        }
        if !x.c.is_zero() {
            vp[o] = x;
            o += 1;
        }
    }
    return Some(s + o);
}

/// Normalized linear inequality `sum_{j in start..start+len} pool[j].c * pool[j].atom + k <= 0`,
/// with `pool[start..start+len]` sorted strictly by ascending `atom` ID and zero coefficients stripped.
pub(package) struct Row {
    pub(package) k: Num,
    pub(package) start: u32,
    pub(package) len: u32,
}

@always_inline
const fn cswap_u64_slice(p: []mut u64, i: usize, j: usize) {
    let a = p[i];
    let b = p[j];
    let lt = b < a;
    p[i] = pick(lt, b, a);
    p[j] = pick(lt, a, b);
}

@always_inline
const fn sort4_u64(p: []mut u64) {
    let mut a = p[0];
    let mut b = p[1];
    let mut c = p[2];
    let mut d = p[3];
    let l0 = b < a;
    let a1 = pick(l0, b, a);
    let b1 = pick(l0, a, b);
    let l1 = d < c;
    let c1 = pick(l1, d, c);
    let d1 = pick(l1, c, d);
    let l2 = c1 < a1;
    a = pick(l2, c1, a1);
    let c2 = pick(l2, a1, c1);
    let l3 = d1 < b1;
    let b2 = pick(l3, d1, b1);
    d = pick(l3, b1, d1);
    let l4 = c2 < b2;
    b = pick(l4, c2, b2);
    c = pick(l4, b2, c2);
    p[0] = a;
    p[1] = b;
    p[2] = c;
    p[3] = d;
}

const fn sort_u64_small(p: []mut u64) {
    let n = p.len();
    if n <= 1 {
        return;
    }
    if n == 2 {
        cswap_u64_slice(p, 0, 1);
        return;
    }
    if n == 3 {
        let a0 = p[0];
        let b0 = p[1];
        let c0 = p[2];
        let l0 = b0 < a0;
        let a1 = pick(l0, b0, a0);
        let b1 = pick(l0, a0, b0);
        let l1 = c0 < b1;
        let b2 = pick(l1, c0, b1);
        let c1 = pick(l1, b1, c0);
        let l2 = b2 < a1;
        p[0] = pick(l2, b2, a1);
        p[1] = pick(l2, a1, b2);
        p[2] = c1;
        return;
    }
    sort4_u64(p);
    if n == 4 {
        return;
    }
    if n <= 8 {
        for i in 4..n {
            let mut j = i;
            while j > 0 {
                let a = p[j - 1];
                let b = p[j];
                let lt = b < a;
                p[j - 1] = pick(lt, b, a);
                p[j] = pick(lt, a, b);
                j -= 1;
            }
        }
        return;
    }
    for i in 4..n {
        let key = p[i];
        if key < p[i - 1] {
            let mut j = i;
            while j > 0 && p[j - 1] > key {
                p[j] = p[j - 1];
                j -= 1;
            }
            p[j] = key;
        }
    }
}

@inline
const fn prefix_sum_256_u32(p: &mut [u32; 256]) {
    let mut sum: u32 = 0;
    let mut k: usize = 0;
    while k < 256 {
        let c0 = p[k];
        let c1 = p[k + 1];
        let c2 = p[k + 2];
        let c3 = p[k + 3];
        p[k] = sum;
        sum += c0;
        p[k + 1] = sum;
        sum += c1;
        p[k + 2] = sum;
        sum += c2;
        p[k + 3] = sum;
        sum += c3;
        k += 4;
    }
}

@inline
const fn radix_pass_u64(src: []u64, dst: []mut u64, sh: u64, c: &mut [u32; 256]) {
    let n = src.len();
    let mut i: usize = 0;
    while n - i >= 4 {
        let s = src[i..i + 4];
        c[(s[0] >> sh & 0xFF) as usize] += 1;
        c[(s[1] >> sh & 0xFF) as usize] += 1;
        c[(s[2] >> sh & 0xFF) as usize] += 1;
        c[(s[3] >> sh & 0xFF) as usize] += 1;
        i += 4;
    }
    while i < n {
        c[(src[i] >> sh & 0xFF) as usize] += 1;
        i += 1;
    }
    prefix_sum_256_u32(c);
    i = 0;
    while n - i >= 2 {
        let s = src[i..i + 2];
        let v0 = s[0];
        let v1 = s[1];
        let p0 = &mut c[(v0 >> sh & 0xFF) as usize];
        let pos0 = (*p0) as usize;
        *p0 = p0.wrapping_add(1);
        dst[pos0] = v0;
        let p1 = &mut c[(v1 >> sh & 0xFF) as usize];
        let pos1 = (*p1) as usize;
        *p1 = p1.wrapping_add(1);
        dst[pos1] = v1;
        i += 2;
    }
    if i < n {
        let v = src[i];
        let p = &mut c[(v >> sh & 0xFF) as usize];
        let pos = (*p) as usize;
        *p = p.wrapping_add(1);
        dst[pos] = v;
    }
}

@noinline
const fn radix_sort_u64_into(p: []mut u64, diff: u64, buf: []mut u64) {
    let n = p.len();
    let mut cnt: [u32; 256] = [0; 256];
    let mut flipped = false;
    let mut first_pass = true;
    for b in 0..8usize {
        let sh = (b * 8) as u64;
        if (diff >> sh & 0xFF) == 0 {
            continue;
        }
        if !first_pass {
            simd_fill_u32(&mut cnt[0..256], 0);
        }
        first_pass = false;
        if !flipped {
            radix_pass_u64(p.as_slice(), buf[0..n], sh, &mut cnt);
        } else {
            radix_pass_u64(buf[0..n].as_slice(), p, sh, &mut cnt);
        }
        flipped = !flipped;
    }
    if flipped {
        simd_copy_u64(p, buf[0..n].as_slice());
    }
}

@noinline
const fn radix_sort_u64_buf<const CAP: usize>(p: []mut u64, diff: u64) {
    let mut buf: [u64; CAP] = [0; CAP];
    radix_sort_u64_into(p, diff, &mut buf[0..CAP]);
}

@inline
const fn scan_diff_ooo_u64(p: []u64) (u64, bool) {
    let n = p.len();
    let first = p[0];
    let mut prev = first;
    let mut diff: u64 = 0;
    let mut ooo: u64 = 0;
    let mut i: usize = 1;
    while i + 4 <= n {
        let c0 = p[i];
        let c1 = p[i + 1];
        let c2 = p[i + 2];
        let c3 = p[i + 3];
        diff |= c0 ^ first | c1 ^ first | c2 ^ first | c3 ^ first;
        ooo |= (prev > c0) as u64 | (c0 > c1) as u64 | (c1 > c2) as u64 | (c2 > c3) as u64;
        prev = c3;
        i += 4;
    }
    while i < n {
        let cur = p[i];
        diff |= cur ^ first;
        ooo |= (prev > cur) as u64;
        prev = cur;
        i += 1;
    }
    return diff, ooo != 0;
}

@noinline
const fn sort_u64_mid(p: []mut u64) {
    let n = p.len();
    let mut lo_s: [usize; 32] = [0; 32];
    let mut hi_s: [usize; 32] = [0; 32];
    let mut dep_s: [u32; 32] = [0; 32];
    let mut sp: usize = 1;
    lo_s[0] = 0;
    hi_s[0] = n;
    dep_s[0] = 16;
    for _iter in 0..n {
        if sp == 0 {
            break;
        }
        sp -= 1;
        let lo = lo_s[sp];
        let hi = hi_s[sp];
        let dep = dep_s[sp];
        let len = hi - lo;
        if len <= 32 {
            sort_u64_small(p[lo..hi]);
            continue;
        }
        if dep == 0 {
            heapsort_u64(p[lo..hi]);
            continue;
        }
        let mid = lo + (len >> 1);
        let last = hi - 1;
        let a0 = p[lo];
        let b0 = p[mid];
        let c0 = p[last];
        let l0 = b0 < a0;
        let a1 = pick(l0, b0, a0);
        let b1 = pick(l0, a0, b0);
        let l1 = c0 < b1;
        let b2 = pick(l1, c0, b1);
        let c1 = pick(l1, b1, c0);
        let l2 = b2 < a1;
        let pivot = pick(l2, a1, b2);
        p[lo] = pick(l2, b2, a1);
        p[mid] = pivot;
        p[last] = c1;
        let mut i = lo;
        let mut j = last;
        for _p in 0..len {
            while i < last && p[i] < pivot {
                i += 1;
            }
            while j > lo && p[j] > pivot {
                j -= 1;
            }
            if i >= j {
                break;
            }
            let tmp = p[i];
            p[i] = p[j];
            p[j] = tmp;
            i += 1;
            j -= 1;
        }
        let split = j + 1;
        let l_len = split - lo;
        let r_len = hi - split;
        if l_len > r_len {
            if l_len > 1 && sp < 32 {
                lo_s[sp] = lo;
                hi_s[sp] = split;
                dep_s[sp] = dep - 1;
                sp += 1;
            }
            if r_len > 1 && sp < 32 {
                lo_s[sp] = split;
                hi_s[sp] = hi;
                dep_s[sp] = dep - 1;
                sp += 1;
            }
        } else {
            if r_len > 1 && sp < 32 {
                lo_s[sp] = split;
                hi_s[sp] = hi;
                dep_s[sp] = dep - 1;
                sp += 1;
            }
            if l_len > 1 && sp < 32 {
                lo_s[sp] = lo;
                hi_s[sp] = split;
                dep_s[sp] = dep - 1;
                sp += 1;
            }
        }
    }
}

pub(package) fn sort_u64_scratch(p: []mut u64, buf: &mut Vector<u64>) {
    let n = p.len();
    if n <= 48 {
        sort_u64_small(p);
        return;
    }
    let (diff, ooo) = scan_diff_ooo_u64(p.as_slice());
    if diff == 0 || !ooo {
        return;
    }
    if n <= 192 {
        sort_u64_mid(p);
        return;
    }
    if unlikely(buf.len() < n) {
        if buf.capacity() < n {
            let nc = n.max(buf.capacity() * 2);
            buf.clear_copy();
            buf.reserve_exact(nc);
        }
        buf.assign_fill(n, 0);
    }
    radix_sort_u64_into(p, diff, buf.as_mut_slice());
}

pub(package) fn sort_u64_hi32_scratch(p: []mut u64, buf: &mut Vector<u64>) {
    let n = p.len();
    if n <= 48 {
        sort_u64_small(p);
        return;
    }
    let (diff, ooo) = scan_diff_ooo_u64(p.as_slice());
    let hi_diff = diff & 0xFFFFFFFF00000000u64;
    if hi_diff == 0 || !ooo {
        return;
    }
    if n <= 192 {
        sort_u64_mid(p);
        return;
    }
    if unlikely(buf.len() < n) {
        if buf.capacity() < n {
            let nc = n.max(buf.capacity() * 2);
            buf.clear_copy();
            buf.reserve_exact(nc);
        }
        buf.assign_fill(n, 0);
    }
    radix_sort_u64_into(p, hi_diff, buf.as_mut_slice());
}

@noinline
const fn heapsort_u64(p: []mut u64) {
    let n = p.len();
    if n <= 1 {
        return;
    }
    let mut start = n >> 1;
    for _h in 0..n {
        if start == 0 {
            break;
        }
        start -= 1;
        let mut root = start;
        for _s in 0..64 {
            let left = (root << 1) + 1;
            if left >= n {
                break;
            }
            let right = left + 1;
            let mut best = root;
            if p[left] > p[best] {
                best = left;
            }
            if right < n && p[right] > p[best] {
                best = right;
            }
            if best == root {
                break;
            }
            let t = p[root];
            p[root] = p[best];
            p[best] = t;
            root = best;
        }
    }
    let mut end = n;
    for _e in 0..n {
        if end <= 1 {
            break;
        }
        end -= 1;
        let t = p[end];
        p[end] = p[0];
        p[0] = t;
        let mut root: usize = 0;
        for _s in 0..64 {
            let left = (root << 1) + 1;
            if left >= end {
                break;
            }
            let right = left + 1;
            let mut best = root;
            if p[left] > p[best] {
                best = left;
            }
            if right < end && p[right] > p[best] {
                best = right;
            }
            if best == root {
                break;
            }
            let tmp = p[root];
            p[root] = p[best];
            p[best] = tmp;
            root = best;
        }
    }
}

const fn sort_u64_upto_4096(p: []mut u64) {
    let n = p.len();
    if n <= 48 {
        sort_u64_small(p);
        return;
    }
    let (diff, ooo) = scan_diff_ooo_u64(p.as_slice());
    if diff == 0 || !ooo {
        return;
    }
    if n <= 192 {
        sort_u64_mid(p);
    } else if n <= 1024 {
        radix_sort_u64_buf::<1024>(p, diff);
    } else {
        radix_sort_u64_buf::<4096>(p, diff);
    }
}

const fn block_partition_u64(p: []mut u64, lo: usize, hi: usize) usize {
    let len = hi - lo;
    let mid = lo + (len >> 1);
    let last = hi - 1;
    let a0 = p[lo];
    let b0 = p[mid];
    let c0 = p[last];
    let l0 = b0 < a0;
    let a1 = pick(l0, b0, a0);
    let b1 = pick(l0, a0, b0);
    let l1 = c0 < b1;
    let b2 = pick(l1, c0, b1);
    let c1 = pick(l1, b1, c0);
    let l2 = b2 < a1;
    let a2 = pick(l2, b2, a1);
    let pivot = pick(l2, a1, b2);
    p[lo] = a2;
    p[mid] = pivot;
    p[last] = c1;

    let mut off_l: [u8; 64] = [0; 64];
    let mut off_r: [u8; 64] = [0; 64];
    let mut start_l: usize = 0;
    let mut num_l: usize = 0;
    let mut start_r: usize = 0;
    let mut num_r: usize = 0;
    let pivot2 = Simd::<u64, 2>::splat(pivot);
    let mut l = lo;
    let mut r = hi;
    for _blk in 0..len {
        if r - l < 128 {
            break;
        }
        if num_l == 0 {
            start_l = 0;
            let ps = p.as_slice();
            let mut k: usize = 0;
            while k < 64 {
                let v = simd::load::<u64, 2>(ps, l + k);
                let m = v.greater_equal(pivot2).to_bits() as usize;
                off_l[num_l] = k as u8;
                num_l += m & 1;
                off_l[num_l] = (k + 1) as u8;
                num_l += m >> 1 & 1;
                k += 2;
            }
        }
        if num_r == 0 {
            start_r = 0;
            let ps = p.as_slice();
            let mut k: usize = 0;
            while k < 64 {
                let v = simd::load::<u64, 2>(ps, r - 2 - k);
                let m = v.less_equal(pivot2).to_bits() as usize;
                off_r[num_r] = k as u8;
                num_r += m >> 1 & 1;
                off_r[num_r] = (k + 1) as u8;
                num_r += m & 1;
                k += 2;
            }
        }
        let num = num_l.min(num_r);
        for k in 0..num {
            let il = l + off_l[start_l + k] as usize;
            let ir = r - 1 - off_r[start_r + k] as usize;
            let t = p[il];
            p[il] = p[ir];
            p[ir] = t;
        }
        num_l -= num;
        num_r -= num;
        start_l += num;
        start_r += num;
        if num_l == 0 {
            l += 64;
        }
        if num_r == 0 {
            r -= 64;
        }
    }
    let mut i = l;
    let mut j = r;
    for _rem in 0..256 {
        for _a in 0..256 {
            if i >= j || p[i] >= pivot {
                break;
            }
            i += 1;
        }
        for _b in 0..256 {
            if j <= i || p[j - 1] <= pivot {
                break;
            }
            j -= 1;
        }
        if i >= j {
            break;
        }
        j -= 1;
        let t = p[i];
        p[i] = p[j];
        p[j] = t;
        i += 1;
    }
    return pick(i >= hi, hi - 1, pick(i <= lo, lo + 1, i));
}

@noinline
const fn sort_u64_large(p: []mut u64) {
    let n = p.len();
    let mut lo_stk: [usize; 64] = [0; 64];
    let mut hi_stk: [usize; 64] = [0; 64];
    let mut dep_stk: [u8; 64] = [0; 64];
    let mut sp: usize = 1;
    lo_stk[0] = 0;
    hi_stk[0] = n;
    dep_stk[0] = 48;
    let max_iter = 4 * n;
    for _iter in 0..max_iter {
        if sp == 0 {
            return;
        }
        sp -= 1;
        let mut lo = lo_stk[sp];
        let mut hi = hi_stk[sp];
        let mut dep = dep_stk[sp];
        for _step in 0..n {
            let len = hi - lo;
            if len <= 4096 {
                sort_u64_upto_4096(p[lo..hi]);
                break;
            }
            if unlikely(dep == 0) {
                heapsort_u64(p[lo..hi]);
                break;
            }
            dep -= 1;
            let split = block_partition_u64(p, lo, hi);
            let l_len = split - lo;
            let r_len = hi - split;
            if l_len > r_len {
                if sp < 64 && l_len > 1 {
                    lo_stk[sp] = lo;
                    hi_stk[sp] = split;
                    dep_stk[sp] = dep;
                    sp += 1;
                }
                lo = split;
            } else {
                if sp < 64 && r_len > 1 {
                    lo_stk[sp] = split;
                    hi_stk[sp] = hi;
                    dep_stk[sp] = dep;
                    sp += 1;
                }
                hi = split;
            }
        }
    }
}

pub(package) const fn sort_u64_slice(p: []mut u64) {
    let n = p.len();
    if n <= 48 {
        sort_u64_small(p);
        return;
    }
    if likely(n <= 4096) {
        sort_u64_upto_4096(p);
        return;
    }
    sort_u64_large(p);
}

pub(package) const fn sort_u64(v: &mut Vector<u64>) {
    sort_u64_slice(v.as_mut_slice());
}

pub(package) const fn u64_val_w<const B: usize>(v: u64) Int<B> {
    let mut x = Int::<B>::zero();
    x.set_limb(0, v);
    return x;
}

pub(package) const fn wide_w<const B: usize>(v: i64) Int<B> {
    return Int::<B>::from_i64(v);
}

pub(package) const fn bits_of_w<const B: usize>(x: Int<B>, w: u16) u64 {
    let b = x.limb(0);
    return if w >= 64 {
        b
    } else {
        b & (1u64 << w as u64) - 1
    };
}

pub(module) const fn val_of_w<const B: usize>(b: u64, w: u16, sg: bool) Int<B>
    ensures |r| !sg ==> r == u64_val_w::<B>(b)
{
    let v = u64_val_w::<B>(b);
    if sg && w > 0 && w <= 64 && (b >> (w - 1) as u64 & 1) != 0 {
        return v - Int::<B>::one().shl(w as usize);
    }
    return v;
}

pub(module) const fn range_w<const B: usize>(w: u16, sg: bool) (Int<B>, Int<B>) {
    if sg {
        let h = Int::<B>::one().shl((w - 1) as usize);
        return Int::<B>::zero() - h, h - Int::<B>::one();
    }
    return Int::<B>::zero(), Int::<B>::one().shl(w as usize) - Int::<B>::one();
}

pub(package) const fn wrap_w<const B: usize>(v: Int<B>, w: u16, sg: bool) Int<B>
    ensures |r| w >= 1 && w <= 64 ==> r == val_of_w::<B>(bits_of_w(v, w), w, sg)
{
    if w == 0 {
        return Int::<B>::zero();
    }
    if w <= 64 {
        return val_of_w::<B>(bits_of_w(v, w), w, sg);
    }
    let mut r = Int::<B>::zero();
    let full = (w / 64) as usize;
    let rem = (w & 63) as u64;
    for i in 0..full {
        r.set_limb(i, v.limb(i));
    }
    if rem != 0 {
        r.set_limb(full, v.limb(full) & (1u64 << rem) - 1);
    }
    if sg && (r.limb(((w - 1) / 64) as usize) >> (w - 1 & 63) as u64 & 1) != 0 {
        return r - Int::<B>::one().shl(w as usize);
    }
    return r;
}

pub(package) const fn fits_u64_w<const B: usize>(x: &Int<B>) bool {
    for i in 1..(B + 63) / 64 {
        if x.limb(i) != 0 {
            return false;
        }
    }
    return true;
}

pub(package) const fn ck_w<const B: usize>(r: Option<Int<B>>) Option<Int<B>> {
    if let Some(v) = r {
        if v.limb(B / 64 - 1) == 1u64 << 63 && v.is_negative() {
            for j in 0..B / 64 - 1 {
                if v.limb(j) != 0 {
                    return r;
                }
            }
            return None;
        }
    }
    return r;
}

pub(module) const fn key_of_w<const B: usize>(v: Int<B>, w: u16) Int<B> {
    let sb = Int::<B>::one() << (w - 1) as usize;
    let mg = sb - Int::<B>::one();
    return if (v & sb).is_zero() {
        v | sb
    } else {
        (v ^ mg) & mg
    };
}
