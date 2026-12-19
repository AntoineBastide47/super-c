// The terms of the contract prover: a hash-consed table of exact integer values, formulas and
// values of memory and aggregates (`Terms`), their bounds, and the linear form of an integer term.
// The walk (`prove.spc`) builds them, the solvers (`solver.spc`) decide formulas over them, and the
// certificate checker (`kernel.spc`) reads them: their meaning here is trusted by all three.
import ast::ast as *;
import atomic;
import sc_runtime;
import std::mem::ptr;
import stdlib;
import std::simd;

// The prover's numbers: exact 576-bit integers (`BigInt = Int<576>`), reading integer types of up to
// `INT_LIMIT = 512` bits. Values in `[-2^62, 2^62 - 1]` are stored inline in 8 bytes (`raw = (v as u64) << 1`);
// values outside that range are interned in a per-thread `BigPool` (`bit 0 = 1`, `bit 63 = sign`,
// `bits 1..33 = pool index`), so `a == b` is `a.raw == b.raw` and 99.9%+ of numbers take 8 bytes and zero pool lookups.
pub(package) const NUM_NARROW: usize = 256;
pub(package) const NUM_WIDE: usize = 576;
pub(package) const NUM_BITS: usize = 576;
pub(package) const NUM_LIMBS: usize = 9;
pub(package) const INT_LIMIT: i64 = 512;
pub(package) type BigInt = Int<576>;

// The widest `UInt<N>` and `Int<N>` a prover of `B`-bit numbers reads as integers.
pub(package) const fn int_limit(b: usize) i64 {
    return b as i64 - 64;
}

const INLINE_MIN: i64 = -(1i64 << 62);
const INLINE_MAX: i64 = (1i64 << 62) - 1;
const SIGN_BIT: u64 = 1u64 << 63;

// Shared 64-shard lock-free-read chunked interning pool for 576-bit values outside `[INLINE_MIN, INLINE_MAX]`.
// Each shard is 128-byte aligned/padded to avoid cache-line false sharing on Apple Silicon / x86_64.
// Fixed-size 1024-element chunks never move once allocated, so `big_get(idx)` is wait-free and safe
// across threads and coroutine migrations. A 1024-entry epoch-tagged lock-free direct-mapped cache
// (`(epoch << 32) | id`, acquire/release) absorbs repeat lookups without locks or static TLS; misses
// lock only their hash shard (`h & 63`).
import std::mem::cache as mem_cache;

const BIG_SHARDS: usize = 64;
const BIG_SHARD_MASK: usize = BIG_SHARDS - 1;
const BIG_CHUNK_SHIFT: usize = 10;
const BIG_CHUNK_LEN: usize = 1 << BIG_CHUNK_SHIFT;
const BIG_CHUNK_MASK: usize = BIG_CHUNK_LEN - 1;
const BIG_MAX_CHUNKS_PER_SHARD: usize = 16;

@align(mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE as u32)
struct BigShard {
    lock: i32,
    len: usize,
    nchunks: usize,
    tab: usize,
    cap: usize,
}

const fn big_shard_zero() BigShard {
    return BigShard { lock: 0, len: 0, nchunks: 0, tab: 0, cap: 0 };
}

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
// Epoch-tagged lock-free cache for standard 64/128-bit range endpoints (`(epoch << 32) | pool_idx`):
// 0: i64::MIN, 1: i64::MAX, 2: u64::MAX, 3: i128::MIN, 4: i128::MAX, 5: u128::MAX.
static mut G_RANGE_IDS: [u64; 6] = [0u64; 6];
// Epoch-tagged lock-free caches for powers of two (`1 << k`, `k in 62..=128`) and sequence tags (`(1 << 72) + op`, `op < 32`).
static mut G_POW2_IDS: [u64; 67] = [0u64; 67];
static mut G_SQK_IDS: [u64; 32] = [0u64; 32];

@inline
const fn big_hash(x: &BigInt) u64 {
    static_assert(sizeof(BigInt) == NUM_LIMBS * sizeof(u64), "BigInt layout");
    let p = (x as *const BigInt) as *const u64;
    let mut h = (unsafe p[0]).wrapping_mul(0x9E3779B97F4A7C15u64) ^ (unsafe p[1]).wrapping_mul(0xBF58476D1CE4E5B9u64);
    let hi = unsafe p[2] | unsafe p[3] | unsafe p[4] | unsafe p[5] | unsafe p[6] | unsafe p[7] | unsafe p[8];
    if unlikely(hi != 0) {
        h ^= (unsafe p[2]).wrapping_mul(0x94D049BB133111EBu64) ^ (unsafe p[3]).wrapping_mul(0xD6E8FEB86659FD93u64);
        h ^= (unsafe p[4]).wrapping_mul(0x517CC1B727220A95u64) ^ (unsafe p[5]).wrapping_mul(0x2545F4914F6CDD1Du64);
        h ^= (unsafe p[6]).wrapping_mul(0x9E3779B97F4A7C15u64) ^ (unsafe p[7]).wrapping_mul(0xBF58476D1CE4E5B9u64) ^ unsafe p[8];
    }
    h = (h ^ h >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
    return h ^ h >> 27;
}

@always_inline
const fn big_eq_ref(a: &BigInt, b: &BigInt) bool {
    static_assert(sizeof(BigInt) == NUM_LIMBS * sizeof(u64), "BigInt layout");
    let pa = (a as *const BigInt) as *const u64;
    let pb = (b as *const BigInt) as *const u64;
    let d0 = unsafe simd::load_unaligned::<u64, 2>(pa) ^ unsafe simd::load_unaligned::<u64, 2>(pb);
    let d1 = unsafe simd::load_unaligned::<u64, 2>(pa + 2) ^ unsafe simd::load_unaligned::<u64, 2>(pb + 2);
    let d2 = unsafe simd::load_unaligned::<u64, 2>(pa + 4) ^ unsafe simd::load_unaligned::<u64, 2>(pb + 4);
    let d3 = unsafe simd::load_unaligned::<u64, 2>(pa + 6) ^ unsafe simd::load_unaligned::<u64, 2>(pb + 6);
    let d = d0 | d1 | (d2 | d3);
    let tail = unsafe pa[8] ^ unsafe pb[8];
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
    static_assert(sizeof(BigInt) == NUM_LIMBS * sizeof(u64), "BigInt layout");
    let pa = a as *const u64;
    let pb = b as *const u64;
    let sa = (unsafe pa[8]) as i64;
    let sb = (unsafe pb[8]) as i64;
    if sa != sb {
        return pick(sa < sb, -1, 1);
    }
    let mut i: usize = 8;
    while i > 0 {
        i -= 1;
        let la = unsafe pa[i];
        let lb = unsafe pb[i];
        if la != lb {
            return pick(la < lb, -1, 1);
        }
    }
    return 0;
}

@cold
@noinline
fn big_add_num_checked(a: Num, b: Num) Option<Num> {
    static_assert(sizeof(BigInt) == NUM_LIMBS * sizeof(u64), "BigInt layout");
    let mut tmp_a = BigInt::zero();
    let mut tmp_b = BigInt::zero();
    let pa: *const u64 = if (a.raw & 1) == 0 {
        let va = a.raw as i64 >> 1;
        let ext: u64 = pick(va < 0, u64::MAX, 0u64);
        let p = ((&mut tmp_a) as *mut BigInt) as *mut u64;
        unsafe p[0] = va as u64;
        unsafe p[1] = ext;
        unsafe p[2] = ext;
        unsafe p[3] = ext;
        unsafe p[4] = ext;
        unsafe p[5] = ext;
        unsafe p[6] = ext;
        unsafe p[7] = ext;
        unsafe p[8] = ext;
        p
    } else {
        big_ptr(a.pool_idx()) as *const u64
    };
    let pb: *const u64 = if (b.raw & 1) == 0 {
        let vb = b.raw as i64 >> 1;
        let ext: u64 = pick(vb < 0, u64::MAX, 0u64);
        let p = ((&mut tmp_b) as *mut BigInt) as *mut u64;
        unsafe p[0] = vb as u64;
        unsafe p[1] = ext;
        unsafe p[2] = ext;
        unsafe p[3] = ext;
        unsafe p[4] = ext;
        unsafe p[5] = ext;
        unsafe p[6] = ext;
        unsafe p[7] = ext;
        unsafe p[8] = ext;
        p
    } else {
        big_ptr(b.pool_idx()) as *const u64
    };
    let mut out = BigInt::zero();
    let pr = ((&mut out) as *mut BigInt) as *mut u64;
    let a0 = unsafe pa[0];
    let b0 = unsafe pb[0];
    let r0 = a0.wrapping_add(b0);
    let c0 = (r0 < a0) as u64;
    unsafe pr[0] = r0;
    let a1 = unsafe pa[1];
    let b1 = unsafe pb[1];
    let t1 = a1.wrapping_add(b1);
    let r1 = t1.wrapping_add(c0);
    let c1 = (t1 < a1) as u64 | (r1 < t1) as u64;
    unsafe pr[1] = r1;
    let a2 = unsafe pa[2];
    let b2 = unsafe pb[2];
    let t2 = a2.wrapping_add(b2);
    let r2 = t2.wrapping_add(c1);
    let c2 = (t2 < a2) as u64 | (r2 < t2) as u64;
    unsafe pr[2] = r2;
    let a3 = unsafe pa[3];
    let b3 = unsafe pb[3];
    let t3 = a3.wrapping_add(b3);
    let r3 = t3.wrapping_add(c2);
    let c3 = (t3 < a3) as u64 | (r3 < t3) as u64;
    unsafe pr[3] = r3;
    let a4 = unsafe pa[4];
    let b4 = unsafe pb[4];
    let t4 = a4.wrapping_add(b4);
    let r4 = t4.wrapping_add(c3);
    let c4 = (t4 < a4) as u64 | (r4 < t4) as u64;
    unsafe pr[4] = r4;
    let a5 = unsafe pa[5];
    let b5 = unsafe pb[5];
    let t5 = a5.wrapping_add(b5);
    let r5 = t5.wrapping_add(c4);
    let c5 = (t5 < a5) as u64 | (r5 < t5) as u64;
    unsafe pr[5] = r5;
    let a6 = unsafe pa[6];
    let b6 = unsafe pb[6];
    let t6 = a6.wrapping_add(b6);
    let r6 = t6.wrapping_add(c5);
    let c6 = (t6 < a6) as u64 | (r6 < t6) as u64;
    unsafe pr[6] = r6;
    let a7 = unsafe pa[7];
    let b7 = unsafe pb[7];
    let t7 = a7.wrapping_add(b7);
    let r7 = t7.wrapping_add(c6);
    let c7 = (t7 < a7) as u64 | (r7 < t7) as u64;
    unsafe pr[7] = r7;
    let a8 = unsafe pa[8];
    let b8 = unsafe pb[8];
    let r8 = a8.wrapping_add(b8).wrapping_add(c7);
    unsafe pr[8] = r8;
    if ((a8 ^ r8) & (b8 ^ r8)) as i64 < 0 {
        return None;
    }
    return Some(Num::from_big(out));
}

@cold
@noinline
fn big_sub_num_checked(a: Num, b: Num) Option<Num> {
    static_assert(sizeof(BigInt) == NUM_LIMBS * sizeof(u64), "BigInt layout");
    let mut tmp_a = BigInt::zero();
    let mut tmp_b = BigInt::zero();
    let pa: *const u64 = if (a.raw & 1) == 0 {
        let va = a.raw as i64 >> 1;
        let ext: u64 = pick(va < 0, u64::MAX, 0u64);
        let p = ((&mut tmp_a) as *mut BigInt) as *mut u64;
        unsafe p[0] = va as u64;
        unsafe p[1] = ext;
        unsafe p[2] = ext;
        unsafe p[3] = ext;
        unsafe p[4] = ext;
        unsafe p[5] = ext;
        unsafe p[6] = ext;
        unsafe p[7] = ext;
        unsafe p[8] = ext;
        p
    } else {
        big_ptr(a.pool_idx()) as *const u64
    };
    let pb: *const u64 = if (b.raw & 1) == 0 {
        let vb = b.raw as i64 >> 1;
        let ext: u64 = pick(vb < 0, u64::MAX, 0u64);
        let p = ((&mut tmp_b) as *mut BigInt) as *mut u64;
        unsafe p[0] = vb as u64;
        unsafe p[1] = ext;
        unsafe p[2] = ext;
        unsafe p[3] = ext;
        unsafe p[4] = ext;
        unsafe p[5] = ext;
        unsafe p[6] = ext;
        unsafe p[7] = ext;
        unsafe p[8] = ext;
        p
    } else {
        big_ptr(b.pool_idx()) as *const u64
    };
    let mut out = BigInt::zero();
    let pr = ((&mut out) as *mut BigInt) as *mut u64;
    let a0 = unsafe pa[0];
    let b0 = unsafe pb[0];
    let r0 = a0.wrapping_sub(b0);
    let k0 = (a0 < b0) as u64;
    unsafe pr[0] = r0;
    let a1 = unsafe pa[1];
    let b1 = unsafe pb[1];
    let t1 = a1.wrapping_sub(b1);
    let r1 = t1.wrapping_sub(k0);
    let k1 = (a1 < b1) as u64 | (t1 < k0) as u64;
    unsafe pr[1] = r1;
    let a2 = unsafe pa[2];
    let b2 = unsafe pb[2];
    let t2 = a2.wrapping_sub(b2);
    let r2 = t2.wrapping_sub(k1);
    let k2 = (a2 < b2) as u64 | (t2 < k1) as u64;
    unsafe pr[2] = r2;
    let a3 = unsafe pa[3];
    let b3 = unsafe pb[3];
    let t3 = a3.wrapping_sub(b3);
    let r3 = t3.wrapping_sub(k2);
    let k3 = (a3 < b3) as u64 | (t3 < k2) as u64;
    unsafe pr[3] = r3;
    let a4 = unsafe pa[4];
    let b4 = unsafe pb[4];
    let t4 = a4.wrapping_sub(b4);
    let r4 = t4.wrapping_sub(k3);
    let k4 = (a4 < b4) as u64 | (t4 < k3) as u64;
    unsafe pr[4] = r4;
    let a5 = unsafe pa[5];
    let b5 = unsafe pb[5];
    let t5 = a5.wrapping_sub(b5);
    let r5 = t5.wrapping_sub(k4);
    let k5 = (a5 < b5) as u64 | (t5 < k4) as u64;
    unsafe pr[5] = r5;
    let a6 = unsafe pa[6];
    let b6 = unsafe pb[6];
    let t6 = a6.wrapping_sub(b6);
    let r6 = t6.wrapping_sub(k5);
    let k6 = (a6 < b6) as u64 | (t6 < k5) as u64;
    unsafe pr[6] = r6;
    let a7 = unsafe pa[7];
    let b7 = unsafe pb[7];
    let t7 = a7.wrapping_sub(b7);
    let r7 = t7.wrapping_sub(k6);
    let k7 = (a7 < b7) as u64 | (t7 < k6) as u64;
    unsafe pr[7] = r7;
    let a8 = unsafe pa[8];
    let b8 = unsafe pb[8];
    let r8 = a8.wrapping_sub(b8).wrapping_sub(k7);
    unsafe pr[8] = r8;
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
fn cached_range_num(slot: usize, neg: bool, make: fn() BigInt) Num {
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

fn make_i64_min() BigInt {
    return BigInt::from_i64(i64::MIN);
}

fn make_i64_max() BigInt {
    return BigInt::from_i64(i64::MAX);
}

fn make_u64_max() BigInt {
    let mut x = BigInt::zero();
    x.set_limb(0, u64::MAX);
    return x;
}

fn make_i128_min() BigInt {
    return BigInt::zero() - BigInt::one().shl(127);
}

fn make_i128_max() BigInt {
    return BigInt::one().shl(127) - BigInt::one();
}

fn make_u128_max() BigInt {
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
            simd_fill_u32(tp, cap, 0);
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut G_BIG_SHARDS[s].lock);
    }
}

struct BigPoolGuard {
    active: bool,
}

extend BigPoolGuard {
    fn acquire() BigPoolGuard {
        unsafe sc_runtime::sc_rt_spin_lock(&mut G_BIG_REF_LOCK);
        unsafe {
            G_BIG_REFS += 1;
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut G_BIG_REF_LOCK);
        return BigPoolGuard { active: true };
    }

    fn clear_if_sole(self: &mut Self) {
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
        if (self.raw & 1) == 0 {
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

    // Whether `self + other == 0` without allocating or interning a `BigInt`.
    @inline
    pub(package) fn is_opposite(self: &Self, other: &Self) bool {
        if ((self.raw | other.raw) & 1) == 0 {
            return (self.raw as i64 >> 1) + (other.raw as i64 >> 1) == 0;
        }
        if self.raw == 0 || other.raw == 0 || self.is_negative() == other.is_negative() {
            return false;
        }
        // Check exact two's-complement sum == 0 across all 9 limbs without interning.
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

    // Whether `self == (1 << 72) + op` for some `0 <= op < 2^64` (sequence function tag).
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

// Clear `v` and release physical tail pages past `keep_bytes` back to the OS without freeing its VA
// buffer (dropping it only above `va_cap_bytes`), eliminating free+regrow heap churn while keeping RSS small.
pub(package) fn vec_decommit_keep<T: Copy>(v: &mut Vector<T>, keep_bytes: usize, va_cap_bytes: usize) {
    let used_bytes = v.len() * sizeof(T);
    vec_decommit_used(v, used_bytes, keep_bytes, va_cap_bytes);
}

// Like `vec_decommit_keep`, using an explicit dirty byte bound `used_bytes` for raw-capacity buffers (`len == 0`).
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

// Like `vec_decommit_keep`, retaining the first `keep_len` initialized elements.
pub(package) fn vec_decommit_trunc<T: Copy>(v: &mut Vector<T>, keep_len: usize, keep_bytes: usize, va_cap_bytes: usize) {
    let used_bytes = v.len() * sizeof(T);
    let cap_bytes = v.capacity() * sizeof(T);
    if cap_bytes > va_cap_bytes {
        v.truncate_copy(keep_len);
        return;
    }
    v.truncate_copy(keep_len);
    let min_keep = (keep_len * sizeof(T)).max(keep_bytes);
    if used_bytes > min_keep && cap_bytes > min_keep {
        let dirty_end = (used_bytes + 65535 & ~65535usize).min(cap_bytes);
        Global::decommit_tail(v.as_mut_ptr(), min_keep, dirty_end);
    }
}
// The steps of one term walk (linear forms) and the gcd loop (a Euclid over NUM_WIDE bits ends in under
// 830).
pub(package) const LIN_MAX: u32 = 4096;
// The most atoms of a linear form a term keeps (`Terms.lf_at`): a longer one's is walked (`lin_form`).
const FORM_MAX: usize = 64;
// The most products of atoms a product of sums expands into (`Terms::product`).
const MUL_TERMS_MAX: usize = 32;
const GCD_MAX: u32 = 900;

// Term operations. Integers are exact (mathematical) values of their type; booleans are formulas.
pub(package) const T_INT: u8 = 0; // k = the value
pub(package) const T_BOOL: u8 = 1; // k = 0 or 1
pub(package) const T_VAR: u8 = 2; // a = the variable's number: an unknown value of its type
pub(package) const T_ADD: u8 = 3;
pub(package) const T_SUB: u8 = 4;
pub(package) const T_MUL: u8 = 5;
pub(package) const T_NEG: u8 = 6;
// Atoms to the solver: their value is exact, the solver knows only their type's range (`bounds`).
pub(package) const T_DIV: u8 = 7;
pub(package) const T_REM: u8 = 8;
pub(package) const T_BAND: u8 = 9;
pub(package) const T_BOR: u8 = 10;
pub(package) const T_BXOR: u8 = 11;
pub(package) const T_SHL: u8 = 12;
pub(package) const T_SHR: u8 = 13;
pub(package) const T_BNOT: u8 = 14;
pub(package) const T_CAST: u8 = 15; // a narrowing or sign-changing cast of `a`
pub(package) const T_CALL: u8 = 16; // a `const fn` call: k = the callee's key, arguments [a, a + b) in `Terms.args`
pub(package) const T_REF: u8 = 17; // a shared reference to the value `a`
// Formulas.
pub(package) const T_LT: u8 = 18;
pub(package) const T_LE: u8 = 19;
pub(package) const T_EQ: u8 = 20;
pub(package) const T_NE: u8 = 21;
pub(package) const T_NOT: u8 = 22;
pub(package) const T_AND: u8 = 23;
pub(package) const T_OR: u8 = 24;
// Values of memory and aggregates.
pub(package) const T_AGG: u8 = 25; // a struct, tuple or array: its members [a, a + b) in `Terms.args`
pub(package) const T_UPD: u8 = 26; // `args[a]` with member `args[a + 1]` (a key) replaced by `args[a + 2]`
pub(package) const T_SEL: u8 = 27; // member `b` (a key) of `a`
pub(package) const T_LOAD: u8 = 28; // the value pointer `a` points to in memory epoch `b`, k = its type's layout key
pub(package) const T_MREF: u8 = 29; // a mutable reference to local `a` of the body (or the caller of a frame)
pub(package) const T_VIEW: u8 = 30; // a view of array `a` of length k
pub(package) const T_DOWN: u8 = 31; // `a` as its variant k
pub(package) const T_ORD: u8 = 32; // the order of integers `a` and `b`: -1, 0 or 1 (a wide integer's `cmp`)
pub(package) const T_TAG: u8 = 33; // the discriminant of enum value `a`, an integer
// A reference to a member of a local or a slot of the body under proof: entry `a` of the prover's
// table (`Prover::pref_tg`), which holds the local and the members' keys. No operand.
pub(package) const T_PREF: u8 = 34;
// Floats. A float value is the integer of its encoding, unsigned, of its width w: one sign bit, E exponent
// bits and F fraction bits (w = 1 + E + F). Its format is a code `fd` in the term's `k`: F, and FD_FINITE
// for the family without infinities (an all-ones exponent holds ordinary values but for the one NaN, an
// all-ones fraction; overflow saturates at the largest finite value; x / 0 is NaN). The arithmetic reads a
// float as that integer, and only these operations read it as a float. Each rounds to nearest, ties to
// even; a NaN result is any NaN (its sign and payload are not specified). The bits define them
// (`Blaster::float_value`); to the arithmetic they are atoms. `k` holds `fd`, and above bit 32 the
// operation's other code (a mode, a source format).
pub(package) const T_FADD: u8 = 35; // `a + b` (`a - b` is `a + -b`)
pub(package) const T_FMUL: u8 = 36;
pub(package) const T_FDIV: u8 = 37;
pub(package) const T_FSQRT: u8 = 38; // the square root of `a`
pub(package) const T_FFMA: u8 = 39; // `x * y + z` rounded once: x, y, z in [a, a + 3) of `Terms.args`
pub(package) const T_ITOF: u8 = 40; // the integer `a` rounded to a float
// `a` (a float of format `k`) as integer type (w, sg): `as`, which truncates and saturates, NaN 0.
pub(package) const T_FTOI: u8 = 41;
pub(package) const T_FCVT: u8 = 42; // `a` (a float of format `k >> 32`) rounded to format `k`
// Float comparisons, formulas over two floats of format `k`: IEEE, so no NaN is ordered or equal, and -0
// equals +0.
pub(package) const T_FLT: u8 = 43;
pub(package) const T_FLE: u8 = 44;
pub(package) const T_FEQ: u8 = 45;
// `a` rounded to an integral value, by mode `k >> 32`: FR_ROUND (halves away from zero), FR_FLOOR,
// FR_CEIL, FR_TRUNC, FR_EVEN (halves to even).
pub(package) const T_FRINT: u8 = 46;
// C's `fmod`: `a - n * b` for `n` the quotient truncated, exact; it has the sign of `a`.
pub(package) const T_FREM: u8 = 47;
// The total order key of float `a`, an unsigned integer of its width: a positive encoding with its sign
// bit set, a negative one complemented; the keys' order is std's `Float` order (`Ord`), NaNs at the ends.
pub(package) const T_FKEY: u8 = 48;
// `b` plus the greatest (`k >> 32` is 1) or least real that rounds to float `a`, rounded once; where that
// bound does not round to `a` (an odd `a`'s), a tie rounds toward `a` (`Terms::fmid`).
pub(package) const T_FMID: u8 = 49;
// Bit-position count of unsigned integer `a` of width `aw`: `k == 0` leading zeros, `k == 1` bit length,
// `k == 2` trailing zeros. Value in `0..=aw`.
pub(package) const T_CLZ: u8 = 50;
pub(package) const FR_ROUND: u16 = 0;
pub(package) const FR_FLOOR: u16 = 1;
pub(package) const FR_CEIL: u16 = 2;
pub(package) const FR_TRUNC: u16 = 3;
pub(package) const FR_EVEN: u16 = 4;
pub(package) const FD_FINITE: u64 = 0x10000;
// The format codes of `f32` and `f64`.
pub(package) const FD32: u64 = 23;
pub(package) const FD64: u64 = 52;

// Whether operation `op` is a float operation or comparison.
pub(package) const fn float_op(op: u8) bool {
    return op >= T_FADD && op <= T_FMID;
}

const UNARY_MASK: u64 = 1u64 << T_NEG as u64 | 1u64 << T_BNOT as u64 | 1u64 << T_CAST as u64 | 1u64 << T_REF as u64 | 1u64 << T_NOT as u64 | 1u64 << T_VIEW as u64 | 1u64 << T_DOWN as u64 | 1u64 << T_TAG as u64 | 1u64 << T_FSQRT as u64 | 1u64 << T_ITOF as u64 | 1u64 << T_FTOI as u64 | 1u64 << T_FCVT as u64 | 1u64 << T_FRINT as u64 | 1u64 << T_FKEY as u64 | 1u64 << T_CLZ as u64;

// Whether operation `op` takes one operand.
pub(package) const fn unary_op(op: u8) bool {
    return (UNARY_MASK >> op as u64 & 1u64) != 0;
}

// The sign bit of a float of width `w`.
pub(package) const fn fsign(w: u16) u64 {
    return 1u64 << (w - 1) as u64;
}

// The host's type of format `fd` of width `w`: 32 for `f32`, 64 for `f64`, else 0.
pub(package) const fn host_fw(w: u16, fd: u64) u16 {
    return if w == 32 && fd == FD32 {
        32
    } else if w == 64 && fd == FD64 {
        64
    } else {
        0
    };
}

// Float operation `op` of format `k` (T_FTOI: into the integer type (`w`, `sg`)) over encodings `a` and `b`,
// the source of a conversion of width `sw`, by the host's IEEE 754 arithmetic: its encoding, or its value
// for T_FTOI; None for a format the host has not, for a NaN result (any NaN, which no constant stands for)
// and for the operations a library computes (square root, fused multiply-add, rounding).
pub(package) fn fold_float(op: u8, w: u16, sg: bool, k: u64, sw: u16, a: Num, b: Num) Option<Num> {
    let fd = k & 0xFFFFFFFF;
    let xa = a.limb(0);
    let xb = b.limb(0);
    let hw = host_fw(w, fd);
    if op == T_ITOF {
        if hw == 0 || a.is_negative() && !wide(i64::MIN).le(a) || !a.is_negative() && !a.le(u64_val(u64::MAX)) {
            return None;
        }
        let neg = a.is_negative();
        return Some(
            if hw == 32 {
                u64_val(pick(neg, (xa as i64) as f32, xa as f32).to_bits())
            } else {
                u64_val(pick(neg, (xa as i64) as f64, xa as f64).to_bits())
            },
        );
    }
    let sf = pick(op == T_FTOI, fd, pick(op == T_FCVT, k >> 32, fd));
    let shw = host_fw(pick(op == T_FTOI || op == T_FCVT, sw, w), sf);
    if shw == 0 {
        return None;
    }
    let fa = pick(shw == 32, f32::from_bits(xa as u32), f64::from_bits(xa));
    if op == T_FTOI {
        let (lo, hi) = Terms::range(w, sg);
        let v = if sg {
            wide(fa as i64)
        } else {
            u64_val(fa as u64)
        };
        return Some(pick(v.lt(lo), lo, pick(hi.lt(v), hi, v)));
    }
    if op == T_FCVT {
        if fa.is_nan() || hw == 0 {
            return None;
        }
        return Some(u64_val(pick(hw == 32, (fa as f32).to_bits(), fa.to_bits())));
    }
    if op != T_FADD && op != T_FMUL && op != T_FDIV && op != T_FREM {
        return None;
    }
    if hw == 32 {
        let x = f32::from_bits(xa as u32);
        let y = f32::from_bits(xb as u32);
        let r = if op == T_FADD {
            x + y
        } else if op == T_FMUL {
            x * y
        } else if op == T_FDIV {
            x / y
        } else {
            x % y
        };
        return pick(r.is_nan(), Option::<Num>::None, Some(u64_val(r.to_bits())));
    }
    let x = f64::from_bits(xa);
    let y = f64::from_bits(xb);
    let r = if op == T_FADD {
        x + y
    } else if op == T_FMUL {
        x * y
    } else if op == T_FDIV {
        x / y
    } else {
        x % y
    };
    return pick(r.is_nan(), Option::<Num>::None, Some(u64_val(r.to_bits())));
}

// The IEEE comparison `op` (T_FLT, T_FLE, T_FEQ) of encodings `a` and `b` of width `w` and format `fd`;
// None for a format the host has not.
pub(package) const fn fold_fcmp(op: u8, w: u16, fd: u64, a: u64, b: u64) Option<bool> {
    let hw = host_fw(w, fd);
    if hw == 0 {
        return None;
    }
    let (x, y) = if hw == 32 {
        (f32::from_bits(a as u32) as f64, f32::from_bits(b as u32) as f64)
    } else {
        (f64::from_bits(a), f64::from_bits(b))
    };
    return Some(
        if op == T_FLT {
            x < y
        } else if op == T_FLE {
            x <= y
        } else {
            x == y
        },
    );
}

// Whether an operand of operation `op` takes a product apart (`Terms::product`): a sum, a difference,
// a negation or a product.
const fn compound(op: u8) bool {
    return op >= T_ADD && op <= T_NEG;
}

// Whether terms `x` and `y` are one operation (their operands aside): the same operation of the same
// type, or the same constant, sum, difference, product, negation, quotient or remainder, whose exact
// value no type changes (a quotient truncates toward zero and a remainder takes the dividend's sign at
// every type).
pub(package) const fn same_op(tm: &Terms, x: &Term, y: &Term) bool {
    return x.op == y.op && (x.k_ix == y.k_ix || *tm.num_ref(x) == *tm.num_ref(y)) && (exact_op(x.op) || x.op == T_INT || x.w == y.w && x.sg == y.sg);
}

// Whether operation `op` has one exact value at every type: a sum, difference, product, negation,
// quotient or remainder.
pub(package) const fn exact_op(op: u8) bool {
    return op >= T_ADD && op <= T_REM;
}

// Whether term `t` is a sum, a difference, a negation or a product by a constant: a linear form of its
// operands (`lin_form`).
pub(package) const fn is_sum(tm: &Terms, t: u32) bool {
    let x = tm.ref_at(t);
    return x.op == T_ADD || x.op == T_SUB || x.op == T_NEG || x.op == T_MUL && (tm.ref_at(x.a).op == T_INT || tm.ref_at(
        x.b,
    ).op == T_INT);
}

const COMMUTES_MASK: u64 = 1u64 << T_ADD as u64 | 1u64 << T_MUL as u64 | 1u64 << T_BAND as u64 | 1u64 << T_BOR as u64 | 1u64 << T_BXOR as u64 | 1u64 << T_EQ as u64 | 1u64 << T_NE as u64 | 1u64 << T_AND as u64 | 1u64 << T_OR as u64;
const POOLED_MASK: u64 = 1u64 << T_CALL as u64 | 1u64 << T_AGG as u64 | 1u64 << T_UPD as u64 | 1u64 << T_FFMA as u64;

// Whether binary operation `op` gives the same value with its operands swapped: congruence then
// pairs them either way (the index order of the operands of `x * y` and `y * x` is the order of
// their own terms, which an equality between operands does not keep).
pub(package) const fn commutes(op: u8) bool {
    return (COMMUTES_MASK >> (op & 63) as u64 & 1u64) != 0;
}

// Whether operation `op` keeps its operands in `Terms.args`.
@always_inline
pub(package) const fn pooled(op: u8) bool {
    return (POOLED_MASK >> (op & 63) as u64 & 1u64) != 0;
}

// `Term.w`: an integer's bit width; W_BOOL for a boolean; W_OTHER for any other value.
pub(package) const W_OTHER: u16 = 0;
pub(package) const W_BOOL: u16 = 1;
// The widths of the exact integers of specifications: `nat` (at least 0) and `int`, without bounds.
// No bits hold them (`Blaster::run`).
pub(package) const W_NAT: u16 = 0xFFFE;
pub(package) const W_INT: u16 = 0xFFFF;

// Whether width `w` is `nat`'s or `int`'s.
// The mask of the low `w` bits (`w` 1 to 64).
pub(package) const fn width_mask(w: u16) u64 {
    return if w >= 64 {
        0xFFFFFFFFFFFFFFFFu64
    } else {
        (1u64 << w as u64) - 1
    };
}

// `x`'s low `w` bits as an unsigned pattern.
pub(package) fn bits_of(x: Num, w: u16) u64 {
    let b = x.limb(0);
    return if w >= 64 {
        b
    } else {
        b & (1u64 << w as u64) - 1
    };
}

// The value of the `w`-bit pattern `b` in a type of signedness `sg`.
pub(package) fn val_of(b: u64, w: u16, sg: bool) Num {
    if sg && w > 0 && w <= 64 && (b >> (w - 1) as u64 & 1) != 0 {
        if w < 64 {
            let v = b as i64 - (1i64 << w as i64);
            return Num::from_i64(v);
        }
        return Num::from_i64(b as i64);
    }
    return u64_val(b);
}

// The key of the count of an integer's leading zeros (`kind` 1), trailing zeros (2) or one bits (3), a
// function of its operand's bits: past every callee's key, below the sequences' functions.
pub(package) fn count_key(kind: i64) Num {
    return Num::one().shl(71) + wide(kind);
}

// Whether `x` is a bit count (`count_key`).
pub(package) fn is_count(tm: &Terms, x: &Term) bool {
    let k = tm.num(x);
    return x.op == T_CALL && x.b == 1 && count_key(0).lt(k) && k.le(count_key(3));
}

pub(package) const fn exact_w(w: u16) bool {
    return w >= W_NAT;
}

// Whether an integer term is guaranteed to lie in `Terms::range(x.w, x.sg)` without overflow.
pub(package) const fn bounded_atom(x: &Term) bool {
    if x.w <= W_BOOL || exact_w(x.w) {
        return false;
    }
    return x.op == T_VAR || x.op == T_LOAD || x.op == T_SEL || x.op == T_CALL || x.op == T_BAND || x.op == T_BOR || x.op == T_BXOR || x.op == T_BNOT || x.op == T_CAST || x.op == T_DIV || x.op == T_SHL || x.op == T_SHR && !x.sg;
}

// Whether every value of fixed-width integer type `(aw, asg)` fits in fixed-width type `(w, sg)`.
const fn fits_in_type(aw: u16, asg: bool, w: u16, sg: bool) bool {
    if aw <= W_BOOL || exact_w(aw) || w <= W_BOOL || exact_w(w) {
        return false;
    }
    if asg == sg {
        return aw <= w;
    }
    return !asg && sg && aw < w;
}

// The most terms a wrapping sum's equality compares (`Terms::sum_terms`).
const SUM_TERMS: usize = 64;

// 16-byte compact term node (8 terms per 128 B cache line). Numeric payloads live out-of-line in
// `Terms.nums`, with `k_ix == 0` always `0` and `k_ix == 1` always `1`.
pub(package) struct Term {
    pub(package) a: u32,
    pub(package) b: u32,
    pub(package) k_ix: u32,
    pub(package) w: u16,
    pub(package) op: u8,
    pub(package) sg: bool,
}

const HAS_K_MASK: u64 = 1u64 << T_INT as u64 | 1u64 << T_BOOL as u64 | 1u64 << T_SHL as u64 | 1u64 << T_SHR as u64 | 1u64 << T_CALL as u64 | 1u64 << T_AGG as u64 | 1u64 << T_LOAD as u64 | 1u64 << T_VIEW as u64 | 1u64 << T_DOWN as u64 | ~0u64 << T_FADD as u64;
const HAS_K_OR_POOLED_MASK: u64 = HAS_K_MASK | POOLED_MASK;

// Whether operation `op` can carry a non-zero `k` payload in `Term`.
@always_inline
pub(package) const fn has_k(op: u8) bool {
    return (HAS_K_MASK >> (op & 63) as u64 & 1u64) != 0;
}

const CTRL_EMPTY: u8 = 0x80;
const WIDE_K_MASK: u64 = 1u64 << T_INT as u64 | 1u64 << T_CALL as u64 | 1u64 << T_AGG as u64;
const OWN_BITTY_MASK: u64 = 1u64 << T_DIV as u64 | 1u64 << T_REM as u64 | 1u64 << T_BAND as u64 | 1u64 << T_BOR as u64 | 1u64 << T_BXOR as u64 | 1u64 << T_SHL as u64 | 1u64 << T_SHR as u64 | 1u64 << T_BNOT as u64 | 1u64 << T_CAST as u64 | 1u64 << T_ORD as u64 | 1u64 << T_CLZ as u64 | (1u64 << (T_FMID - T_FADD + 1) as u64) - 1 << T_FADD as u64;
const OWN_FLOAT_MASK: u64 = (1u64 << (T_FMID - T_FADD + 1) as u64) - 1 << T_FADD as u64;
const OWN_OPFACTS_MASK: u64 = 1u64 << T_DIV as u64 | 1u64 << T_REM as u64 | 1u64 << T_BAND as u64 | 1u64 << T_BOR as u64 | 1u64 << T_BXOR as u64 | 1u64 << T_SHL as u64 | 1u64 << T_SHR as u64 | 1u64 << T_CAST as u64;
const OWN_BITOP_MASK: u64 = 1u64 << T_BAND as u64 | 1u64 << T_BOR as u64 | 1u64 << T_BXOR as u64 | 1u64 << T_BNOT as u64 | 1u64 << T_SHL as u64 | 1u64 << T_SHR as u64 | 1u64 << T_CLZ as u64;
const LEAF_BITTY_MASK: u64 = 1u64 << T_INT as u64 | 1u64 << T_BOOL as u64 | 1u64 << T_VAR as u64 | 1u64 << T_MREF as u64 | 1u64 << T_PREF as u64;
const UNDER_BITTY_MASK: u64 = 1u64 << T_ADD as u64 | 1u64 << T_SUB as u64 | 1u64 << T_MUL as u64 | 1u64 << T_NEG as u64 | 1u64 << T_LT as u64 | 1u64 << T_LE as u64 | 1u64 << T_EQ as u64 | 1u64 << T_NE as u64 | 1u64 << T_NOT as u64 | 1u64 << T_AND as u64 | 1u64 << T_OR as u64;
const HEAVY_PROP_UN_MASK: u64 = 1u64 << T_NEG as u64 | 1u64 << T_NOT as u64 | 1u64 << T_BNOT as u64 | 1u64 << T_CAST as u64 | 1u64 << T_CLZ as u64;
const HEAVY_PROP_BIN_MASK: u64 = 1u64 << T_ADD as u64 | 1u64 << T_SUB as u64 | 1u64 << T_MUL as u64 | 1u64 << T_BAND as u64 | 1u64 << T_BOR as u64 | 1u64 << T_BXOR as u64 | 1u64 << T_SHL as u64 | 1u64 << T_SHR as u64 | 1u64 << T_ORD as u64 | 1u64 << T_LT as u64 | 1u64 << T_LE as u64 | 1u64 << T_EQ as u64 | 1u64 << T_NE as u64 | 1u64 << T_AND as u64 | 1u64 << T_OR as u64;

// The hash-consed term table: a term built twice is one term, so equal values compare by index.
pub(package) struct Terms {
    big_guard: BigPoolGuard,
    pub(package) ts: Vector<Term>,
    // Out-of-line numeric payloads indexed by `Term.k_ix`: `[0] = 0`, `[1] = 1`.
    pub(package) nums: Vector<Num>,
    // SwissTable-style 1-byte SIMD control tags (CTRL_EMPTY = 0x80, occupied = 7-bit h2) and term ids.
    ix_ctrl: Vector<u8>,
    ix_vals: Vector<u32>,
    ix_len: usize,
    ix_limit: usize,
    ix_dirty: Vector<u32>,
    ix_dirty_full: bool,
    pub(package) true_id: u32,
    pub(package) false_id: u32,
    pub(package) seq_len_kix: u32,
    pub(package) seq_at_kix: u32,
    pub(package) seq_viewa_kix: u32,
    pub(package) args: Vector<u32>,
    pub(package) nvars: u32,
    // Per term bitflags: bit 0 = bitty (bit/shift/cast/div/rem/ord/float/nonlinear mul),
    // bit 1 = float (eagerly blasted without CEGAR abstraction; routed to the heavy BitsPool tier up front).
    pub(package) bitty: Vector<u8>,
    // Whether a constant of at least 2^120 in magnitude or a >=128-bit variable was created since `clear`:
    // selects 576-bit simplex rationals immediately instead of capping at 256 bits.
    pub(package) big_seen: bool,
    // Each integer `choose` made, by its term: its condition and its two values.
    choices: Map<u32, (u32, u32, u32)>,
    // Each value a float rewrite's model made of an IEEE operation, by its term: that operation's term.
    shapes: HashU32U32,
    // Per term, its linear form when it is a sum, a difference, a negation or a product by a constant
    // (`lin_form`'s rules), made with the term (`store_form`): packed `at as u64 | (n as u64) << 32`
    // indexing [at, at + n) of `forms`, its constant first (atom NONE), then its atoms by index, each
    // once with a coefficient other than 0. Low 32 bits NONE for any other term, and for one whose form
    // has more than FORM_MAX atoms or a number past NUM_BITS bits: `lin_form` walks its operands.
    lf: Vector<u64>,
    forms: Vector<LinTerm>,
    fa: Vector<LinTerm>,
    fb: Vector<LinTerm>,
    pa: Vector<LinTerm>,
    pb: Vector<LinTerm>,
    pc: Vector<LinTerm>,
    pd: Vector<LinTerm>,
    mfs: Vector<u32>,
    mst: Vector<u32>,
}

pub(package) const fn hmix(h: u64, v: u64) u64 {
    return (h ^ v).wrapping_mul(0x100000001B3u64) ^ h >> 29;
}

// The value of an unsigned 64-bit pattern.
@inline
pub(package) fn u64_val(v: u64) Num {
    return Num::from_u64(v);
}

@inline
fn is_big_120(k: &Num) bool {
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

extend Terms {
    pub(package) fn new() Terms {
        let big_guard = BigPoolGuard::acquire();
        let mut nums = Vector::<Num>::new();
        nums.push(Num::zero());
        nums.push(Num::one());
        return Terms {
            big_guard: big_guard,
            ts: Vector::<Term>::new(),
            nums: nums,
            ix_ctrl: Vector::<u8>::new(),
            ix_vals: Vector::<u32>::new(),
            ix_len: 0,
            ix_limit: 0,
            ix_dirty: Vector::<u32>::new(),
            ix_dirty_full: false,
            true_id: NONE,
            false_id: NONE,
            seq_len_kix: NONE,
            seq_at_kix: NONE,
            seq_viewa_kix: NONE,
            args: Vector::<u32>::new(),
            nvars: 0,
            bitty: Vector::<u8>::new(),
            big_seen: false,
            choices: Map::<u32, (u32, u32, u32)>::new(),
            shapes: HashU32U32::new(),
            lf: Vector::<u64>::new(),
            forms: Vector::<LinTerm>::new(),
            fa: Vector::<LinTerm>::new(),
            fb: Vector::<LinTerm>::new(),
            pa: Vector::<LinTerm>::new(),
            pb: Vector::<LinTerm>::new(),
            pc: Vector::<LinTerm>::new(),
            pd: Vector::<LinTerm>::new(),
            mfs: Vector::<u32>::new(),
            mst: Vector::<u32>::new(),
        };
    }

    pub(package) fn clear(self: &mut Self) {
        const KEEP_BYTES: usize = 65536;
        const VA_CAP: usize = 32 * 1024 * 1024;
        vec_decommit_keep(&mut self.ts, KEEP_BYTES, VA_CAP);
        if self.nums.capacity() * sizeof(Num) > VA_CAP {
            self.nums = Vector::<Num>::new();
            self.nums.push(Num::zero());
            self.nums.push(Num::one());
        } else {
            vec_decommit_trunc(&mut self.nums, 2, KEEP_BYTES, VA_CAP);
        }
        if self.ix_ctrl.len() > 16384 || self.ix_ctrl.capacity() > 65536 {
            vec_decommit_trunc(&mut self.ix_ctrl, 4096, 16384, 16 * 1024 * 1024);
            vec_decommit_trunc(&mut self.ix_vals, 0, 16384, VA_CAP);
            if self.ix_vals.capacity() < self.ix_ctrl.len() {
                self.ix_vals.reserve_exact(self.ix_ctrl.len() - self.ix_vals.len());
            }
            if self.ix_ctrl.len() != 0 {
                fill_u8(&mut self.ix_ctrl, CTRL_EMPTY);
            }
        } else if self.ix_ctrl.len() > 4096 {
            // Reset logical active table back to L1D-hot 4096 slots (4 KiB ctrl) while retaining backing
            // capacity so medium bodies avoid repeated rehashes without overflowing L1D.
            self.ix_ctrl.truncate_copy(4096);
            fill_u8(&mut self.ix_ctrl, CTRL_EMPTY);
        } else if self.ix_ctrl.len() != 0 {
            if !self.ix_dirty_full && self.ix_dirty.len() * 8 < self.ix_ctrl.len() {
                let cp = self.ix_ctrl.as_mut_ptr();
                let dp = self.ix_dirty.as_ptr();
                for i in 0..self.ix_dirty.len() {
                    unsafe cp[dp[i] as usize] = CTRL_EMPTY;
                }
            } else {
                fill_u8(&mut self.ix_ctrl, CTRL_EMPTY);
            }
        }
        self.ix_dirty.clear_copy();
        self.ix_dirty_full = false;
        self.ix_len = 0;
        self.ix_limit = self.ix_ctrl.len() * 4 / 5;
        self.true_id = NONE;
        self.false_id = NONE;
        self.seq_len_kix = NONE;
        self.seq_at_kix = NONE;
        self.seq_viewa_kix = NONE;
        vec_decommit_keep(&mut self.args, KEEP_BYTES, VA_CAP);
        self.nvars = 0;
        vec_decommit_keep(&mut self.bitty, 65536, 4 * 1024 * 1024);
        self.big_seen = false;
        if self.choices.len() != 0 {
            if self.choices.len() > 4096 {
                self.choices = Map::<u32, (u32, u32, u32)>::new();
            } else {
                self.choices.clear();
            }
        }
        if self.shapes.len() != 0 {
            self.shapes.clear_keeping(4096);
        }
        vec_decommit_keep(&mut self.lf, KEEP_BYTES, VA_CAP);
        vec_decommit_keep(&mut self.forms, KEEP_BYTES, VA_CAP);
        vec_decommit_keep(&mut self.fa, 65536, 4 * 1024 * 1024);
        vec_decommit_keep(&mut self.fb, 65536, 4 * 1024 * 1024);
        vec_decommit_keep(&mut self.pa, 65536, 4 * 1024 * 1024);
        vec_decommit_keep(&mut self.pb, 65536, 4 * 1024 * 1024);
        vec_decommit_keep(&mut self.pc, 65536, 4 * 1024 * 1024);
        vec_decommit_keep(&mut self.pd, 65536, 4 * 1024 * 1024);
        vec_decommit_keep(&mut self.mfs, 65536, 4 * 1024 * 1024);
        vec_decommit_keep(&mut self.mst, 65536, 4 * 1024 * 1024);
        self.big_guard.clear_if_sole();
    }

    // O(touched) reset for small pure mathematical bodies: clears only occupied SwissTable slots
    // and resets compact vectors without decommit or full-table memset.
    pub(package) fn reset_fast(self: &mut Self) {
        if self.ix_dirty_full || self.big_seen || self.choices.len() != 0 || self.shapes.len() != 0 || self.ts.len() > 512 || self.ix_ctrl.len() > 65536 {
            self.clear();
            return;
        }
        let cp = self.ix_ctrl.as_mut_ptr();
        let dp = self.ix_dirty.as_ptr();
        for i in 0..self.ix_dirty.len() {
            unsafe cp[dp[i] as usize] = CTRL_EMPTY;
        }
        self.ix_dirty.clear_copy();
        self.ix_len = 0;
        self.ts.clear_copy();
        if self.nums.len() > 2 {
            self.nums.truncate_copy(2);
        }
        self.true_id = NONE;
        self.false_id = NONE;
        self.seq_len_kix = NONE;
        self.seq_at_kix = NONE;
        self.seq_viewa_kix = NONE;
        self.args.clear_copy();
        self.nvars = 0;
        self.bitty.clear_copy();
        self.lf.clear_copy();
        self.forms.clear_copy();
    }

    @always_inline
    pub(package) const fn at(self: &Self, t: u32) Term {
        return unsafe self.ts.as_ptr()[t as usize];
    }

    @always_inline
    pub(package) const fn ref_at(self: &Self, t: u32) &Term {
        return unsafe &*(self.ts.as_ptr() + t as usize);
    }

    @always_inline
    pub(package) const fn num(self: &Self, x: &Term) Num {
        return unsafe self.nums.as_ptr()[x.k_ix as usize];
    }

    @always_inline
    pub(package) const fn num_ref(self: &Self, x: &Term) &Num {
        return unsafe &*(self.nums.as_ptr() + x.k_ix as usize);
    }

    @always_inline
    pub(package) const fn num_at(self: &Self, t: u32) Num {
        return unsafe self.nums.as_ptr()[(unsafe self.ts.as_ptr()[t as usize]).k_ix as usize];
    }

    @always_inline
    pub(package) const fn k0(self: &Self, x: &Term) u64 {
        return (unsafe self.nums.as_ptr()[x.k_ix as usize]).limb(0);
    }

    @always_inline
    pub(package) const fn k0_at(self: &Self, t: u32) u64 {
        return (unsafe self.nums.as_ptr()[(unsafe self.ts.as_ptr()[t as usize]).k_ix as usize]).limb(0);
    }

    @cold
    @noinline
    const fn key_parts_slow(self: &Self, mut h: u64, op: u8, a: u32, b: u32, k: &Num) u64 {
        let is_pool = pooled(op);
        let pos: u64 = pick(is_pool, 0u64, a);
        h = hmix(h, pos << 32 | b as u64);
        if has_k(op) {
            h = hmix(h, k.raw);
        }
        if is_pool {
            let ap = self.args.as_ptr();
            for j in a..a + b {
                h = hmix(h, unsafe ap[j as usize]);
            }
        }
        h = (h ^ h >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
        return h ^ h >> 27;
    }

    @always_inline
    const fn key_parts(self: &Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k: &Num) u64 {
        let head = (op as u64 << 24 | w as u64 << 1 | sg as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
        if unlikely((HAS_K_OR_POOLED_MASK >> (op & 63) as u64 & 1u64) != 0) {
            return self.key_parts_slow(head, op, a, b, k);
        }
        let mut h = head ^ (a as u64 << 32 | b as u64);
        h = (h ^ h >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
        return h ^ h >> 27;
    }

    @inline
    pub(package) const fn key(self: &Self, t: &Term) u64 {
        return self.key_parts(t.op, t.a, t.b, t.w, t.sg, self.num_ref(t));
    }

    @inline
    const fn same_parts(self: &Self, x: &Term, op: u8, a: u32, b: u32, w: u16, sg: bool, k: &Num) bool {
        if x.op != op || x.b != b || x.w != w || x.sg != sg {
            return false;
        }
        if !pooled(op) {
            if x.a != a {
                return false;
            }
            return !has_k(op) || *self.num_ref(x) == *k;
        }
        if has_k(op) && *self.num_ref(x) != *k {
            return false;
        }
        let ap = self.args.as_ptr();
        let xa = x.a as usize;
        let ya = a as usize;
        for j in 0..b as usize {
            if unsafe ap[xa + j] != unsafe ap[ya + j] {
                return false;
            }
        }
        return true;
    }

    @inline
    const fn same_kix(self: &Self, x: &Term, op: u8, a: u32, b: u32, w: u16, sg: bool, k_ix: u32) bool {
        if x.op != op || x.b != b || x.w != w || x.sg != sg {
            return false;
        }
        if !pooled(op) {
            if x.a != a {
                return false;
            }
            if !has_k(op) || x.k_ix == k_ix {
                return true;
            }
            return k_ix > 1 && x.k_ix > 1 && *self.num_ref(x) == unsafe self.nums.as_ptr()[k_ix as usize];
        }
        if has_k(op) && x.k_ix != k_ix && (k_ix <= 1 || x.k_ix <= 1 || *self.num_ref(x) != unsafe self.nums.as_ptr()[k_ix as usize]) {
            return false;
        }
        let ap = self.args.as_ptr();
        let xa = x.a as usize;
        let ya = a as usize;
        for j in 0..b as usize {
            if unsafe ap[xa + j] != unsafe ap[ya + j] {
                return false;
            }
        }
        return true;
    }

    @noinline
    fn grow_ix(self: &mut Self) {
        let old_cap = self.ix_ctrl.len();
        let new_cap = if old_cap == 0 {
            64usize
        } else {
            old_cap * 2
        };
        if new_cap <= self.ix_ctrl.capacity() {
            vec_simd_fill_u8(&mut self.ix_ctrl, new_cap, CTRL_EMPTY);
        } else {
            let mut nc = Vector::<u8>::new();
            vec_simd_fill_u8(&mut nc, new_cap, CTRL_EMPTY);
            self.ix_ctrl = nc;
        }
        if new_cap > self.ix_vals.capacity() {
            self.ix_vals.clear_copy();
            self.ix_vals.reserve_exact(new_cap);
        }
        self.ix_dirty_full = true;
        self.ix_limit = new_cap * 4 / 5;
        let ng = new_cap >> 4;
        let gmask = ng.wrapping_sub(1);
        let empty_v = Simd::<u8, 16>::splat(CTRL_EMPTY);
        let ncp = self.ix_ctrl.as_mut_ptr();
        let nvp = self.ix_vals.as_mut_ptr();
        let nt = self.ts.len();
        for id in 0..nt {
            let h = self.key(self.ref_at(id as u32));
            let tag = (h >> 57) as u8;
            let mut g = (h >> 4) as usize & gmask;
            let mut step: usize = 0;
            for _p in 0..ng {
                let base = g << 4;
                let grp = unsafe simd::load_unaligned::<u8, 16>(ncp + base);
                let emp = grp.equal(empty_v).to_bits();
                if emp != 0 {
                    let slot = base + emp.trailing_zeros();
                    unsafe ncp[slot] = tag;
                    unsafe nvp[slot] = id as u32;
                    break;
                }
                step += 1;
                g = g + step & gmask;
            }
        }
    }

    @inline
    const fn probe_ix_k(self: &Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k: &Num, h: u64) (u32, usize) {
        let cap = self.ix_ctrl.len();
        if unlikely(cap == 0) {
            return NONE, 0;
        }
        let ng = cap >> 4;
        let gmask = ng.wrapping_sub(1);
        let mut g = (h >> 4) as usize & gmask;
        let tag = (h >> 57) as u8;
        let tag_v = Simd::<u8, 16>::splat(tag);
        let empty_v = Simd::<u8, 16>::splat(CTRL_EMPTY);
        let cp = self.ix_ctrl.as_ptr();
        let vp = self.ix_vals.as_ptr();
        let tp = self.ts.as_ptr();
        let mut step: usize = 0;
        for _p in 0..ng {
            let base = g << 4;
            let grp = unsafe simd::load_unaligned::<u8, 16>(cp + base);
            let mut m = grp.equal(tag_v).to_bits();
            for _k in 0..16 {
                if m == 0 {
                    break;
                }
                let slot = base + m.trailing_zeros();
                let id = unsafe vp[slot];
                if self.same_parts(unsafe &*(tp + id as usize), op, a, b, w, sg, k) {
                    return id, slot;
                }
                m &= m - 1;
            }
            let emp = grp.equal(empty_v).to_bits();
            if emp != 0 {
                return NONE, base + emp.trailing_zeros();
            }
            step += 1;
            g = g + step & gmask;
        }
        return NONE, 0;
    }

    @always_inline
    const fn probe_ix_kix(self: &Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k_ix: u32, h: u64) (u32, usize) {
        let cap = self.ix_ctrl.len();
        if unlikely(cap == 0) {
            return NONE, 0;
        }
        let ng = cap >> 4;
        let gmask = ng.wrapping_sub(1);
        let mut g = (h >> 4) as usize & gmask;
        let tag = (h >> 57) as u8;
        let tag_v = Simd::<u8, 16>::splat(tag);
        let empty_v = Simd::<u8, 16>::splat(CTRL_EMPTY);
        let cp = self.ix_ctrl.as_ptr();
        let vp = self.ix_vals.as_ptr();
        let tp = self.ts.as_ptr();
        let mut step: usize = 0;
        for _p in 0..ng {
            let base = g << 4;
            let grp = unsafe simd::load_unaligned::<u8, 16>(cp + base);
            let mut m = grp.equal(tag_v).to_bits();
            for _k in 0..16 {
                if m == 0 {
                    break;
                }
                let slot = base + m.trailing_zeros();
                let id = unsafe vp[slot];
                if self.same_kix(unsafe &*(tp + id as usize), op, a, b, w, sg, k_ix) {
                    return id, slot;
                }
                m &= m - 1;
            }
            let emp = grp.equal(empty_v).to_bits();
            if emp != 0 {
                return NONE, base + emp.trailing_zeros();
            }
            step += 1;
            g = g + step & gmask;
        }
        return NONE, 0;
    }

    @noinline
    const fn find_empty_slot(self: &Self, h: u64) usize {
        let ng = self.ix_ctrl.len() >> 4;
        let gmask = ng.wrapping_sub(1);
        let empty_v = Simd::<u8, 16>::splat(CTRL_EMPTY);
        let cp = self.ix_ctrl.as_ptr();
        let mut g = (h >> 4) as usize & gmask;
        let mut step: usize = 0;
        for _p in 0..ng {
            let base = g << 4;
            let grp = unsafe simd::load_unaligned::<u8, 16>(cp + base);
            let emp = grp.equal(empty_v).to_bits();
            if emp != 0 {
                return base + emp.trailing_zeros();
            }
            step += 1;
            g = g + step & gmask;
        }
        return 0;
    }

    @cold
    @noinline
    fn insert_new(self: &mut Self, t: Term, h: u64, slot0: usize) u32 {
        let mut slot = slot0;
        if unlikely(self.ix_len >= self.ix_limit) {
            self.grow_ix();
            slot = self.find_empty_slot(h);
        }
        let n = self.ts.len() as u32;
        let op = t.op;
        let a = t.a;
        let b = t.b;
        let mul_const = op == T_MUL && (self.ref_at(a).op == T_INT || self.ref_at(b).op == T_INT);
        let opb = 1u64 << (op & 63) as u64;
        let own = (OWN_BITTY_MASK & opb) != 0 || op == T_MUL && !mul_const;
        let own_f = (OWN_FLOAT_MASK & opb) != 0;
        let is_int_t = t.w != 0 && t.w != W_BOOL;
        let own_op = is_int_t && (op == T_MUL && !mul_const || (OWN_OPFACTS_MASK & opb) != 0 && (op == T_DIV || op == T_REM || !exact_w(
            t.w,
        ) && t.w <= 64));
        let own_bit = (OWN_BITOP_MASK & opb) != 0;
        let bp = self.bitty.as_ptr();
        let child_m: u8 = if (HEAVY_PROP_BIN_MASK & opb) != 0 {
            unsafe bp[a as usize] | unsafe bp[b as usize]
        } else if (HEAVY_PROP_UN_MASK & opb) != 0 {
            unsafe bp[a as usize]
        } else if (LEAF_BITTY_MASK & opb) != 0 {
            0u8
        } else if pooled(op) {
            let mut m: u8 = 0;
            let ap = self.args.as_ptr();
            let s = a as usize;
            let e = s + b as usize;
            for j in s..e {
                m |= unsafe bp[(unsafe ap[j]) as usize] & 0x0Cu8;
            }
            m
        } else if unary_op(op) {
            unsafe bp[a as usize] & 0x0Cu8
        } else {
            (unsafe bp[a as usize] | unsafe bp[b as usize]) & 0x0Cu8
        };
        let mut fl: u8 = child_m & 0x0Cu8;
        if own || (UNDER_BITTY_MASK & opb) != 0 && (child_m & 1) != 0 {
            fl |= 1;
        }
        if own_f || (child_m & 2) != 0 {
            fl |= 2;
        }
        if own_op {
            fl |= 4;
        }
        if own_bit {
            fl |= 8;
        }
        self.bitty.push(fl);
        self.ts.push(t);
        unsafe self.ix_ctrl.as_mut_ptr()[slot] = (h >> 57) as u8;
        unsafe self.ix_vals.as_mut_ptr()[slot] = n;
        if !self.ix_dirty_full {
            if self.ix_dirty.len() < 512 {
                self.ix_dirty.push(slot as u32);
            } else {
                self.ix_dirty_full = true;
            }
        }
        self.ix_len += 1;
        self.lf.push(NONE);
        if op == T_ADD || op == T_SUB || op == T_NEG || mul_const {
            self.store_form(n);
        }
        return n;
    }

    // Non-pooled probe for `make_k`: compares `Term` fields without touching `self.args`.
    @always_inline
    const fn probe_ix_k_flat(self: &Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k: &Num, h: u64) (u32, usize) {
        let cap = self.ix_ctrl.len();
        if unlikely(cap == 0) {
            return NONE, 0;
        }
        let ng = cap >> 4;
        let gmask = ng.wrapping_sub(1);
        let mut g = (h >> 4) as usize & gmask;
        let tag = (h >> 57) as u8;
        let tag_v = Simd::<u8, 16>::splat(tag);
        let empty_v = Simd::<u8, 16>::splat(CTRL_EMPTY);
        let cp = self.ix_ctrl.as_ptr();
        let vp = self.ix_vals.as_ptr();
        let tp = self.ts.as_ptr();
        let np = self.nums.as_ptr();
        let kw = k.raw;
        let mut step: usize = 0;
        for _p in 0..ng {
            let base = g << 4;
            let grp = unsafe simd::load_unaligned::<u8, 16>(cp + base);
            let mut m = grp.equal(tag_v).to_bits();
            for _k in 0..16 {
                if m == 0 {
                    break;
                }
                let slot = base.wrapping_add(m.trailing_zeros());
                let id = unsafe vp[slot];
                let xr = unsafe &*(tp + id as usize);
                if xr.a == a && xr.b == b && xr.op == op && xr.w == w && xr.sg == sg && (!has_k(op) || unsafe np[xr.k_ix as usize].raw == kw) {
                    return id, slot;
                }
                m &= m.wrapping_sub(1);
            }
            let emp = grp.equal(empty_v).to_bits();
            if emp != 0 {
                return NONE, base.wrapping_add(emp.trailing_zeros());
            }
            step = step.wrapping_add(1);
            g = g.wrapping_add(step) & gmask;
        }
        return NONE, 0;
    }

    // Non-pooled probe for `make_kix`: 16-byte word compare on exact match, cold fallback for distinct `k_ix`.
    @always_inline
    const fn probe_ix_kix_flat(self: &Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k_ix: u32, h: u64) (u32, usize) {
        let cap = self.ix_ctrl.len();
        if unlikely(cap == 0) {
            return NONE, 0;
        }
        let ng = cap >> 4;
        let gmask = ng.wrapping_sub(1);
        let mut g = (h >> 4) as usize & gmask;
        let tag = (h >> 57) as u8;
        let tag_v = Simd::<u8, 16>::splat(tag);
        let empty_v = Simd::<u8, 16>::splat(CTRL_EMPTY);
        let cp = self.ix_ctrl.as_ptr();
        let vp = self.ix_vals.as_ptr();
        let tp = self.ts.as_ptr();
        let want = Term { a: a, b: b, k_ix: k_ix, w: w, op: op, sg: sg };
        let wp = ((&want) as *const Term) as *const u64;
        let w0 = unsafe wp[0];
        let w1 = unsafe wp[1];
        let mut step: usize = 0;
        for _p in 0..ng {
            let base = g << 4;
            let grp = unsafe simd::load_unaligned::<u8, 16>(cp + base);
            let mut m = grp.equal(tag_v).to_bits();
            for _k in 0..16 {
                if m == 0 {
                    break;
                }
                let slot = base.wrapping_add(m.trailing_zeros());
                let id = unsafe vp[slot];
                let xp = (unsafe (tp + id as usize)) as *const u64;
                let d0 = unsafe xp[0] ^ w0;
                let d1 = unsafe xp[1] ^ w1;
                if (d0 | d1) == 0 {
                    return id, slot;
                }
                if unlikely(k_ix > 1 && d0 == 0) {
                    let xr = unsafe &*(tp + id as usize);
                    if xr.w == w && xr.op == op && xr.sg == sg && xr.k_ix > 1 && has_k(op) && unsafe self.nums.as_ptr()[xr.k_ix as usize].raw == unsafe self.nums.as_ptr()[k_ix as usize].raw {
                        return id, slot;
                    }
                }
                m &= m.wrapping_sub(1);
            }
            let emp = grp.equal(empty_v).to_bits();
            if emp != 0 {
                return NONE, base.wrapping_add(emp.trailing_zeros());
            }
            step = step.wrapping_add(1);
            g = g.wrapping_add(step) & gmask;
        }
        return NONE, 0;
    }

    @noinline
    fn make_kix_pooled(self: &mut Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k_ix: u32) u32 {
        let h = self.key_parts(op, a, b, w, sg, unsafe &*(self.nums.as_ptr() + k_ix as usize));
        let (hit, slot) = self.probe_ix_kix(op, a, b, w, sg, k_ix, h);
        if hit != NONE {
            self.args.truncate_copy(a as usize);
            return hit;
        }
        return self.insert_new(Term { a: a, b: b, k_ix: k_ix, w: w, op: op, sg: sg }, h, slot);
    }

    @noinline
    fn make_k_pooled(self: &mut Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k: Num) u32 {
        let h = self.key_parts(op, a, b, w, sg, &k);
        let (hit, slot) = self.probe_ix_k(op, a, b, w, sg, &k, h);
        if hit != NONE {
            self.args.truncate_copy(a as usize);
            return hit;
        }
        let k_ix = if op == T_CALL && unlikely(k.is_seq_tag()) {
            let l0 = k.limb(0);
            if l0 == 2 {
                if self.seq_len_kix == NONE {
                    self.seq_len_kix = self.nums.len() as u32;
                    self.nums.push(k);
                }
                self.seq_len_kix
            } else if l0 == 3 {
                if self.seq_at_kix == NONE {
                    self.seq_at_kix = self.nums.len() as u32;
                    self.nums.push(k);
                }
                self.seq_at_kix
            } else if l0 == 10 {
                if self.seq_viewa_kix == NONE {
                    self.seq_viewa_kix = self.nums.len() as u32;
                    self.nums.push(k);
                }
                self.seq_viewa_kix
            } else {
                let ix = self.nums.len() as u32;
                self.nums.push(k);
                ix
            }
        } else {
            let ix = self.nums.len() as u32;
            self.nums.push(k);
            ix
        };
        return self.insert_new(Term { a: a, b: b, k_ix: k_ix, w: w, op: op, sg: sg }, h, slot);
    }

    @cold
    @noinline
    fn make_kix_slow(self: &mut Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k_ix: u32) u32 {
        if pooled(op) {
            return self.make_kix_pooled(op, a, b, w, sg, k_ix);
        }
        let h = self.key_parts(op, a, b, w, sg, unsafe &*(self.nums.as_ptr() + k_ix as usize));
        let (hit, slot) = self.probe_ix_kix_flat(op, a, b, w, sg, k_ix, h);
        if hit != NONE {
            return hit;
        }
        return self.insert_new(Term { a: a, b: b, k_ix: k_ix, w: w, op: op, sg: sg }, h, slot);
    }

    // The index of term with existing payload index `k_ix` (0 for zero, 1 for one).
    pub(package) fn make_kix(self: &mut Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k_ix: u32) u32 {
        if unlikely((HAS_K_OR_POOLED_MASK >> (op & 63) as u64 & 1u64) != 0) {
            return self.make_kix_slow(op, a, b, w, sg, k_ix);
        }
        let head = (op as u64 << 24 | w as u64 << 1 | sg as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
        let mut h = head ^ (a as u64 << 32 | b as u64);
        h = (h ^ h >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
        h = h ^ h >> 27;
        let cap = self.ix_ctrl.len();
        if unlikely(cap == 0) {
            return self.insert_new(Term { a: a, b: b, k_ix: k_ix, w: w, op: op, sg: sg }, h, 0);
        }
        let ng = cap >> 4;
        let gmask = ng.wrapping_sub(1);
        let mut g = (h >> 4) as usize & gmask;
        let tag_v = Simd::<u8, 16>::splat((h >> 57) as u8);
        let empty_v = Simd::<u8, 16>::splat(CTRL_EMPTY);
        let cp = self.ix_ctrl.as_ptr();
        let vp = self.ix_vals.as_ptr();
        let tp = self.ts.as_ptr();
        let w0 = a as u64 | b as u64 << 32;
        let w1 = k_ix as u64 | w as u64 << 32 | op as u64 << 48 | sg as u64 << 56;
        let mut step: usize = 0;
        for _p in 0..ng {
            let base = g << 4;
            let grp = unsafe simd::load_unaligned::<u8, 16>(cp + base);
            let mut m = grp.equal(tag_v).to_bits();
            for _k in 0..16 {
                if m == 0 {
                    break;
                }
                let slot = base.wrapping_add(m.trailing_zeros());
                let id = unsafe vp[slot];
                let xp = (unsafe (tp + id as usize)) as *const u64;
                if (unsafe xp[0] ^ w0 | unsafe xp[1] ^ w1) == 0 {
                    return id;
                }
                m &= m.wrapping_sub(1);
            }
            let emp = grp.equal(empty_v).to_bits();
            if emp != 0 {
                return self.insert_new(
                    Term { a: a, b: b, k_ix: k_ix, w: w, op: op, sg: sg },
                    h,
                    base.wrapping_add(emp.trailing_zeros()),
                );
            }
            step = step.wrapping_add(1);
            g = g.wrapping_add(step) & gmask;
        }
        return self.insert_new(Term { a: a, b: b, k_ix: k_ix, w: w, op: op, sg: sg }, h, 0);
    }

    // Fast path for terms without a numeric payload (`k_ix = 0`).
    @always_inline
    pub(package) fn make0(self: &mut Self, op: u8, a: u32, b: u32, w: u16, sg: bool) u32 {
        return self.make_kix(op, a, b, w, sg, 0);
    }

    // Read-only `make0` probe: returns an existing term id or `NONE` without inserting.
    pub(package) const fn find0(self: &Self, op: u8, a: u32, b: u32, w: u16, sg: bool) u32 {
        let cap = self.ix_ctrl.len();
        if cap == 0 {
            return NONE;
        }
        let head = (op as u64 << 24 | w as u64 << 1 | sg as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
        let mut h = head ^ (a as u64 << 32 | b as u64);
        h = (h ^ h >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
        h = h ^ h >> 27;
        let ng = cap >> 4;
        let gmask = ng.wrapping_sub(1);
        let mut g = (h >> 4) as usize & gmask;
        let tag_v = Simd::<u8, 16>::splat((h >> 57) as u8);
        let empty_v = Simd::<u8, 16>::splat(CTRL_EMPTY);
        let cp = self.ix_ctrl.as_ptr();
        let vp = self.ix_vals.as_ptr();
        let tp = self.ts.as_ptr();
        let w0 = a as u64 | b as u64 << 32;
        let w1 = w as u64 << 32 | op as u64 << 48 | sg as u64 << 56;
        let mut step: usize = 0;
        for _p in 0..ng {
            let base = g << 4;
            let grp = unsafe simd::load_unaligned::<u8, 16>(cp + base);
            let mut m = grp.equal(tag_v).to_bits();
            for _k in 0..16 {
                if m == 0 {
                    break;
                }
                let slot = base.wrapping_add(m.trailing_zeros());
                let id = unsafe vp[slot];
                let xp = (unsafe (tp + id as usize)) as *const u64;
                if (unsafe xp[0] ^ w0 | unsafe xp[1] ^ w1) == 0 {
                    return id;
                }
                m &= m.wrapping_sub(1);
            }
            if grp.equal(empty_v).to_bits() != 0 {
                return NONE;
            }
            step = step.wrapping_add(1);
            g = g.wrapping_add(step) & gmask;
        }
        return NONE;
    }

    // The index of term with numeric payload `k`: allocates a `nums` slot only on hash-cons miss.
    pub(package) fn make_k(self: &mut Self, op: u8, a: u32, b: u32, w: u16, sg: bool, k: Num) u32 {
        if k.is_zero() {
            return self.make_kix(op, a, b, w, sg, 0);
        }
        if k == Num::one() {
            return self.make_kix(op, a, b, w, sg, 1);
        }
        if unlikely(pooled(op)) {
            return self.make_k_pooled(op, a, b, w, sg, k);
        }
        let h = self.key_parts(op, a, b, w, sg, &k);
        let (hit, slot) = self.probe_ix_k_flat(op, a, b, w, sg, &k, h);
        if hit != NONE {
            return hit;
        }
        let k_ix = if op == T_CALL && unlikely(k.is_seq_tag()) {
            let l0 = k.limb(0);
            if l0 == 2 {
                if self.seq_len_kix == NONE {
                    self.seq_len_kix = self.nums.len() as u32;
                    self.nums.push(k);
                }
                self.seq_len_kix
            } else if l0 == 3 {
                if self.seq_at_kix == NONE {
                    self.seq_at_kix = self.nums.len() as u32;
                    self.nums.push(k);
                }
                self.seq_at_kix
            } else if l0 == 10 {
                if self.seq_viewa_kix == NONE {
                    self.seq_viewa_kix = self.nums.len() as u32;
                    self.nums.push(k);
                }
                self.seq_viewa_kix
            } else {
                let ix = self.nums.len() as u32;
                self.nums.push(k);
                ix
            }
        } else {
            let ix = self.nums.len() as u32;
            self.nums.push(k);
            ix
        };
        return self.insert_new(Term { a: a, b: b, k_ix: k_ix, w: w, op: op, sg: sg }, h, slot);
    }

    // The index of term `t`: the earlier one when it was built before.
    @always_inline
    pub(package) fn make(self: &mut Self, t: Term) u32 {
        return self.make_kix(t.op, t.a, t.b, t.w, t.sg, t.k_ix);
    }

    // The linear form of new term `n` from its operands' (`lf`): two sorted lists merged.
    fn store_form(self: &mut Self, n: u32) {
        let xr = self.ref_at(n);
        let (op, a, b) = (xr.op, xr.a, xr.b);
        let mut k = Num::zero();
        let mut fa = replace(&mut self.fa, Vector::<LinTerm>::new());
        let mut fb = replace(&mut self.fb, Vector::<LinTerm>::new());
        fa.clear_copy();
        fb.clear_copy();
        let ok = if op == T_MUL {
            let (kc, other) = if self.ref_at(a).op == T_INT {
                (self.num_at(a), b)
            } else {
                (self.num_at(b), a)
            };
            self.scaled(other, kc, &mut k, &mut fa)
        } else if op == T_NEG {
            self.scaled(a, wide(-1), &mut k, &mut fa)
        } else {
            self.scaled(a, Num::one(), &mut k, &mut fa) && self.scaled(
                b,
                pick(op == T_ADD, Num::one(), wide(-1)),
                &mut k,
                &mut fb,
            )
        };
        if ok {
            let start = self.forms.len();
            self.forms.push(LinTerm { c: k, atom: NONE });
            let (mut i, mut j) = (0usize, 0usize);
            let mut fits = true;
            while i < fa.len() || j < fb.len() {
                let mut e = LinTerm { c: Num::zero(), atom: NONE };
                if j == fb.len() || i < fa.len() && fa[i].atom < fb[j].atom {
                    e = fa[i];
                    i += 1;
                } else if i == fa.len() || fb[j].atom < fa[i].atom {
                    e = fb[j];
                    j += 1;
                } else {
                    e = fa[i];
                    switch ck(e.c.checked_add(&fb[j].c)) {
                        Some(c) => e.c = c,
                        None => {
                            fits = false;
                            break;
                        },
                    }
                    i += 1;
                    j += 1;
                }
                if !e.c.is_zero() {
                    self.forms.push(e);
                    if self.forms.len() - start > FORM_MAX + 1 {
                        fits = false;
                        break;
                    }
                }
            }
            if fits {
                let cnt = (self.forms.len() - start) as u64;
                self.lf.set(n as usize, start as u64 | cnt << 32);
            } else {
                self.forms.truncate_copy(start);
            }
        }
        self.fa = fa;
        self.fb = fb;
    }

    // Add `c * t` to the form in `k` and `out` (sorted by atom when `out` is empty): `t`'s constant, its
    // stored form (`lf`) or `t` as an atom. False for a sum, difference, negation or product by a
    // constant without a stored form, and for a number past B bits.
    fn scaled(self: &Self, t: u32, c: Num, k: &mut Num, out: &mut Vector<LinTerm>) bool {
        let y = self.ref_at(t);
        if y.op == T_INT {
            return add_product(k, c, self.num(y));
        }
        let span = self.lf[t as usize];
        let at = span as u32;
        if at != NONE {
            if !add_product(k, c, self.forms[at as usize].c) {
                return false;
            }
            let end = at + (span >> 32) as u32;
            let cnt = (end - at - 1) as usize;
            out.reserve(cnt);
            let fp = self.forms.as_ptr();
            if c.raw == 2u64 {
                for j in at + 1..end {
                    out.push(unsafe fp[j as usize]);
                }
                return true;
            }
            if c.raw == 0xFFFFFFFFFFFFFFFEu64 {
                for j in at + 1..end {
                    let e = unsafe fp[j as usize];
                    if likely((e.c.raw & 1) == 0 && e.c.raw != 1u64 << 63) {
                        out.push(LinTerm { c: Num { raw: 0u64.wrapping_sub(e.c.raw) }, atom: e.atom });
                    } else {
                        switch ck(Num::zero().checked_sub(&e.c)) {
                            Some(v) => out.push(LinTerm { c: v, atom: e.atom }),
                            None => {
                                return false;
                            },
                        }
                    }
                }
                return true;
            }
            for j in at + 1..end {
                let e = unsafe fp[j as usize];
                switch ck(c.checked_mul(&e.c)) {
                    Some(v) => out.push(LinTerm { c: v, atom: e.atom }),
                    None => {
                        return false;
                    },
                }
            }
            return true;
        }
        if y.op == T_ADD || y.op == T_SUB || y.op == T_NEG || y.op == T_MUL && (self.ref_at(y.a).op == T_INT || self.ref_at(
            y.b,
        ).op == T_INT) {
            return false;
        }
        out.push(LinTerm { c: c, atom: t });
        return true;
    }

    /// Whether integer terms `a` and `b` have one linear form (`(x + y) - 1` and `x + (y - 1)`), from their
    /// stored forms; None when one has none (`lf`). `sa` and `sb` are scratch.
    pub(package) fn same_lin(self: &Self, a: u32, b: u32, sa: &mut Vector<LinTerm>, sb: &mut Vector<LinTerm>) Option<
        bool
    > {
        let sa_span = self.lf[a as usize];
        let sb_span = self.lf[b as usize];
        let aa = sa_span as u32;
        let ba = sb_span as u32;
        if aa != NONE && ba != NONE {
            let an = (sa_span >> 32) as u32;
            if an != (sb_span >> 32) as u32 {
                return Some(false);
            }
            for j in 0..an {
                let ea = self.forms[(aa + j) as usize];
                let eb = self.forms[(ba + j) as usize];
                if ea.atom != eb.atom || ea.c != eb.c {
                    return Some(false);
                }
            }
            return Some(true);
        }
        sa.clear();
        sb.clear();
        let mut ka = Num::zero();
        let mut kb = Num::zero();
        if !self.scaled(a, Num::one(), &mut ka, sa) || !self.scaled(b, Num::one(), &mut kb, sb) {
            return None;
        }
        if ka != kb || sa.len() != sb.len() {
            return Some(false);
        }
        for j in 0..sa.len() {
            if sa[j].atom != sb[j].atom || sa[j].c != sb[j].c {
                return Some(false);
            }
        }
        return Some(true);
    }

    pub(package) fn int(self: &mut Self, k: Num, w: u16, sg: bool) u32 {
        if !self.big_seen && is_big_120(&k) {
            self.big_seen = true;
        }
        // The least number has no negation: no term holds it (`ck`), an unknown value stands for it.
        if ck(Some(k)).is_none() {
            return self.var(w, sg);
        }
        return self.make_k(T_INT, 0, 0, w, sg, k);
    }

    pub(package) fn boolean(self: &mut Self, v: bool) u32 {
        if v {
            if self.true_id != NONE {
                return self.true_id;
            }
            let id = self.make_kix(T_BOOL, 0, 0, W_BOOL, false, 1);
            self.true_id = id;
            return id;
        }
        if self.false_id != NONE {
            return self.false_id;
        }
        let id = self.make0(T_BOOL, 0, 0, W_BOOL, false);
        self.false_id = id;
        return id;
    }

    pub(package) fn var(self: &mut Self, w: u16, sg: bool) u32 {
        if !self.big_seen && !exact_w(w) && w >= 128 {
            self.big_seen = true;
        }
        let n = self.nvars;
        self.nvars += 1;
        return self.make0(T_VAR, n, 0, w, sg);
    }

    @always_inline
    pub(package) const fn is_true(self: &Self, t: u32) bool {
        return t == self.true_id;
    }

    @always_inline
    pub(package) const fn is_false(self: &Self, t: u32) bool {
        return t == self.false_id;
    }

    @always_inline
    pub(package) const fn is_int(self: &Self, t: u32) bool {
        return self.ref_at(t).w > W_BOOL;
    }

    @always_inline
    pub(package) const fn is_bool(self: &Self, t: u32) bool {
        return self.ref_at(t).w == W_BOOL;
    }

    // An arithmetic or bit operation of type (`w`, `sg`); two constants fold when the exact result fits
    // B bits (an arithmetic one only: the atoms keep their node).
    pub(package) fn arith(self: &mut Self, op: u8, a: u32, b0: u32, w: u16, sg: bool) u32 {
        let x = self.ts[a as usize];
        // A shift's count has one term whatever its type: `x << 24u32` is `x << 24usize`, `x >> (n as i32)`
        // of an `u32` is `x >> n`. Every path that shifts has a count from 0 to below the width (the check
        // before the shift), which a cast of the count's own width or wider keeps: a negative or wrapped
        // count fails that check. A narrowing cast changes the count (`257 as u8` is 1) and stays.
        let mut b = b0;
        if op == T_SHL || op == T_SHR {
            for _k in 0..4 {
                let c = self.ts[b as usize];
                if c.op != T_CAST || !self.is_int(c.a) {
                    break;
                }
                let src = self.ts[c.a as usize];
                if exact_w(src.w) || exact_w(c.w) || c.w < src.w {
                    break;
                }
                b = c.a;
            }
            let c = self.ts[b as usize];
            if c.op == T_INT && !self.num_ref(&c).is_negative() && c.w != 64 {
                b = self.int(self.num(&c), 64, false);
            }
        }
        let y = self.ts[b as usize];
        // An `int`'s quotient by a negation (truncated toward zero) is the negated quotient, its remainder the
        // remainder: `x / -y == -(x / y)`, `x % -y == x % y`. Not at a fixed width, where `-y` of the least
        // value is that value, nor at `nat`, whose inner quotient may be below 0.
        if (op == T_DIV || op == T_REM) && w == W_INT && y.op == T_NEG && exact_w(y.w) {
            let q = self.arith(op, a, y.a, w, sg);
            return pick(op == T_DIV, self.neg(q, w, sg), q);
        }
        // So is a negation's: `-x / y == -(x / y)`, `-x % y == -(x % y)`.
        if (op == T_DIV || op == T_REM) && w == W_INT && x.op == T_NEG && exact_w(x.w) {
            let q = self.arith(op, x.a, b, w, sg);
            return self.neg(q, w, sg);
        }
        if x.op == T_INT && y.op == T_INT {
            let xk = self.num(&x);
            let yk = self.num(&y);
            let r = if op == T_ADD {
                ck(xk.checked_add(&yk))
            } else if op == T_SUB {
                ck(xk.checked_sub(&yk))
            } else if op == T_MUL {
                ck(xk.checked_mul(&yk))
            } else if (op == T_DIV || op == T_REM) && y.k_ix != 0 {
                // Truncated toward zero; the remainder takes the dividend's sign.
                let z = Num::zero();
                let ya = yk.abs();
                let q0 = xk.abs().div_euclid(&ya);
                let q = pick(xk.is_negative() != yk.is_negative(), z - q0, q0);
                let (lo, hi) = Terms::range(w, sg);
                if !exact_w(w) && (q < lo || hi < q) {
                    Option::<Num>::None
                } else if op == T_DIV {
                    Some(q)
                } else {
                    Some(xk - yk * q)
                }
            } else if (op == T_BAND || op == T_BOR || op == T_BXOR) && w > W_BOOL && w <= 64 {
                // The bits of a fixed width, as `Eval::apply` reads them.
                let p = bits_of(xk, w);
                let q = bits_of(yk, w);
                let r = if op == T_BAND {
                    p & q
                } else if op == T_BOR {
                    p | q
                } else {
                    p ^ q
                };
                Some(val_of(r, w, sg))
            } else if (op == T_SHL || op == T_SHR) && w > W_BOOL && w <= 64 && !yk.is_negative() && yk < wide(w) {
                // A count below the width; a signed `>>` of a negative value is the floor of its quotient.
                let c = yk.to_i64() as u64;
                if op == T_SHL {
                    Some(val_of(bits_of(u64_val(bits_of(xk, w) << c), w), w, sg))
                } else if sg && xk.is_negative() {
                    let d = Num::one().shl(c as usize);
                    Some(xk.div_euclid(&d))
                } else {
                    Some(val_of(bits_of(xk, w) >> c, w, sg))
                }
            } else {
                Option::<Num>::None
            };
            if let Some(v) = r {
                return self.int(v, w, sg);
            }
        }
        if (op == T_ADD || op == T_SUB || op == T_SHL || op == T_SHR) && y.op == T_INT && y.k_ix == 0 {
            return a;
        }
        // A sum or difference with constant parts is its base plus one constant, as `u + c` or `u - c` (`c`
        // above 0): one term for one value (`t + 16 - 2` and `14 + (t + 2)` are `t + 16`).
        if (op == T_ADD || op == T_SUB) && (x.op == T_INT || y.op == T_INT) && !(x.op == T_INT && y.op == T_INT) {
            let (bx, cx) = self.off_split(a, w, sg);
            let (by, cy) = self.off_split(b, w, sg);
            let folds = bx != a || by != b;
            if folds && (op == T_ADD && bx == NONE != (by == NONE) || op == T_SUB && by == NONE && bx != NONE) {
                let base = pick(bx == NONE, by, bx);
                let sum = if op == T_ADD {
                    ck(cx.checked_add(&cy))
                } else {
                    ck(cx.checked_sub(&cy))
                };
                if let Some(c) = sum {
                    if c.is_zero() {
                        return base;
                    }
                    let neg = c.is_negative();
                    let kv = self.int(pick(neg, Num::zero() - c, c), w, sg);
                    if neg {
                        return self.make0(T_SUB, base, kv, w, sg);
                    }
                    return self.make0(T_ADD, pick(base < kv, base, kv), pick(base < kv, kv, base), w, sg);
                }
            }
        }
        if (op == T_ADD || op == T_BOR || op == T_BXOR) && x.op == T_INT && x.k_ix == 0 {
            return b;
        }
        if (op == T_BOR || op == T_BXOR) && y.op == T_INT && y.k_ix == 0 {
            return a;
        }
        // An `and` with every bit of the width is its other operand, with no bit 0; an `or` with every bit
        // is every bit: `v & 0xFFFFFFFFFFFFFFFF` and `v` are one term.
        if (op == T_BAND || op == T_BOR) && w > W_BOOL && w <= 64 && (x.op == T_INT || y.op == T_INT) {
            let (c, o) = pick(y.op == T_INT, (y, a), (x, b));
            let bits = bits_of(self.num(&c), w);
            if op == T_BAND && bits == width_mask(w) {
                return o;
            }
            if op == T_BAND && bits == 0 || op == T_BOR && bits == width_mask(w) {
                return self.int(val_of(bits, w, sg), w, sg);
            }
        }
        if op == T_MUL && x.op != T_INT && y.op != T_INT && (compound(x.op) || compound(y.op)) {
            let r = self.product(a, b, w, sg);
            if r != NONE {
                return r;
            }
        }
        // A commutative operation keeps its operands in index order, so `x + y` and `y + x` are one term.
        if a > b && (op == T_ADD || op == T_MUL || op == T_BAND || op == T_BOR || op == T_BXOR) {
            return self.make0(op, b, a, w, sg);
        }
        return self.make0(op, a, b, w, sg);
    }

    // Term `t` of type (`w`, `sg`) as a base and a constant offset: `u + c` and `c + u` are (`u`, `c`), `u - c`
    // is (`u`, `-c`), a constant `c` is (NONE, `c`), another term is (`t`, 0).
    pub(package) const fn off_split(self: &Self, t: u32, w: u16, sg: bool) (u32, Num) {
        let x = self.ts[t as usize];
        if x.op == T_INT {
            return NONE, self.num(&x);
        }
        if (x.op == T_ADD || x.op == T_SUB) && x.w == w && x.sg == sg {
            let xa = self.ts[x.a as usize];
            let xb = self.ts[x.b as usize];
            if xb.op == T_INT && xa.op != T_INT {
                let xbk = self.num(&xb);
                return x.a, pick(x.op == T_ADD, xbk, Num::zero() - xbk);
            }
            if x.op == T_ADD && xa.op == T_INT && xb.op != T_INT {
                return x.b, self.num(&xa);
            }
        }
        return t, Num::zero();
    }

    // `a * b` as a sum of products of atoms with constant coefficients, each product's factors in
    // index order: `(x - 1) * y` is `x * y - y`, `x * (y * z)` is `(x * y) * z`. NONE past
    // MUL_TERMS_MAX products or B-bit coefficients: the caller keeps the plain product.
    fn product(self: &mut Self, a: u32, b: u32, w: u16, sg: bool) u32 {
        let mut la = replace(&mut self.pa, Vector::<LinTerm>::new());
        let mut lb = replace(&mut self.pb, Vector::<LinTerm>::new());
        let mut st = replace(&mut self.pc, Vector::<LinTerm>::new());
        let mut out = replace(&mut self.pd, Vector::<LinTerm>::new());
        la.clear_copy();
        lb.clear_copy();
        st.clear_copy();
        out.clear_copy();
        let mut ka = Num::zero();
        let mut kb = Num::zero();
        let mut res = NONE;
        if lin_form(self, a, Num::one(), &mut ka, &mut la, &mut st) && lin_form(
            self,
            b,
            Num::one(),
            &mut kb,
            &mut lb,
            &mut st,
        ) {
            if let (Some(na), Some(nb)) = (merge_terms(&mut la, 0, la.len()), merge_terms(&mut lb, 0, lb.len())) {
                la.truncate_copy(na);
                lb.truncate_copy(nb);
                let ca = na + (!ka.is_zero()) as usize;
                let cb = nb + (!kb.is_zero()) as usize;
                if ca * cb <= MUL_TERMS_MAX {
                    out.reserve(ca * cb);
                    let mut ok = true;
                    for i in 0..na {
                        for j in 0..nb {
                            let m = self.monomial(la[i].atom, lb[j].atom, w, sg);
                            switch ck(la[i].c.checked_mul(&lb[j].c)) {
                                Some(c) => out.push(LinTerm { c: c, atom: m }),
                                None => {
                                    ok = false;
                                    break;
                                },
                            }
                        }
                        if !ok {
                            break;
                        }
                        if !kb.is_zero() {
                            switch ck(la[i].c.checked_mul(&kb)) {
                                Some(c) => out.push(LinTerm { c: c, atom: la[i].atom }),
                                None => {
                                    ok = false;
                                    break;
                                },
                            }
                        }
                    }
                    if ok && !ka.is_zero() {
                        for j in 0..nb {
                            switch ck(lb[j].c.checked_mul(&ka)) {
                                Some(c) => out.push(LinTerm { c: c, atom: lb[j].atom }),
                                None => {
                                    ok = false;
                                    break;
                                },
                            }
                        }
                    }
                    if ok {
                        if let Some(k) = ck(ka.checked_mul(&kb)) {
                            if let Some(n) = merge_terms(&mut out, 0, out.len()) {
                                let mut r = self.int(k, w, sg);
                                let mut built = true;
                                for j in 0..n {
                                    let e = out[j];
                                    let neg = e.c.is_negative();
                                    let m = switch mag(e.c) {
                                        Some(v) => v,
                                        None => {
                                            built = false;
                                            break;
                                        },
                                    };
                                    let t = if m == Num::one() {
                                        e.atom
                                    } else {
                                        let c = self.int(m, w, sg);
                                        self.arith(T_MUL, c, e.atom, w, sg)
                                    };
                                    r = self.arith(pick(neg, T_SUB, T_ADD), r, t, w, sg);
                                }
                                if built {
                                    res = r;
                                }
                            }
                        }
                    }
                }
            }
        }
        self.pa = la;
        self.pb = lb;
        self.pc = st;
        self.pd = out;
        return res;
    }

    // The product of atoms `x` and `y` (each an atom or such a product): their factors in index order,
    // nested from the left.
    fn monomial(self: &mut Self, x: u32, y: u32, w: u16, sg: bool) u32 {
        let mut fs = replace(&mut self.mfs, Vector::<u32>::new());
        let mut st = replace(&mut self.mst, Vector::<u32>::new());
        fs.clear_copy();
        st.clear_copy();
        st.push(x);
        st.push(y);
        for _s in 0..LIN_MAX {
            if st.len() == 0 {
                break;
            }
            let t = st.pop().unwrap();
            let v = self.ts[t as usize];
            if v.op == T_MUL && self.ts[v.a as usize].op != T_INT && self.ts[v.b as usize].op != T_INT {
                st.push(v.a);
                st.push(v.b);
            } else {
                fs.push(t);
            }
        }
        fs.sort_stable_in_place();
        let mut p = fs[0];
        for j in 1..fs.len() {
            let (l, r) = if p < fs[j] {
                (p, fs[j])
            } else {
                (fs[j], p)
            };
            p = self.make0(T_MUL, l, r, w, sg);
        }
        self.mfs = fs;
        self.mst = st;
        return p;
    }

    pub(package) fn neg(self: &mut Self, a: u32, w: u16, sg: bool) u32 {
        let x = self.ts[a as usize];
        if x.op == T_INT {
            if let Some(v) = ck(Num::zero().checked_sub(self.num_ref(&x))) {
                return self.int(v, w, sg);
            }
        }
        return self.make0(T_NEG, a, 0, w, sg);
    }

    pub(package) fn unary(self: &mut Self, op: u8, a: u32, w: u16, sg: bool) u32 {
        let x = self.ts[a as usize];
        // An integer constant converted: its value in the new type (the low bits for a fixed width; an
        // exact integer keeps it, a `nat` one at least 0).
        if op == T_CAST && x.op == T_INT && w > W_BOOL && (!exact_w(w) || w == W_INT || !self.num_ref(&x).is_negative()) {
            let xk = self.num(&x);
            let v = if exact_w(w) {
                xk
            } else {
                Terms::wrap(xk, w, sg)
            };
            return self.int(v, w, sg);
        }
        // A boolean constant converted: 0 or 1.
        if op == T_CAST && x.op == T_BOOL && w > W_BOOL {
            return self.int(self.num(&x), w, sg);
        }
        // `~k` of a constant of a fixed width: `-k - 1` signed, `max - k` unsigned.
        if op == T_BNOT && x.op == T_INT && w > W_BOOL && w <= 64 {
            let xk = self.num(&x);
            let r = if sg {
                Num::zero() - xk - Num::one()
            } else {
                let (_lo, hi) = Terms::range(w, false);
                hi - xk
            };
            return self.int(r, w, sg);
        }
        return self.make0(op, a, 0, w, sg);
    }

    // Float operation `op` (T_FADD, T_FMUL, T_FDIV, T_FREM) of width `w` and format `fd` over floats `a` and
    // `b`; constants fold.
    pub(package) fn farith(self: &mut Self, op: u8, a: u32, b: u32, w: u16, fd: u64) u32 {
        let x = self.ts[a as usize];
        let y = self.ts[b as usize];
        if x.op == T_INT && y.op == T_INT {
            if let Some(v) = fold_float(op, w, false, fd, w, self.num(&x), self.num(&y)) {
                return self.int(v, w, false);
            }
        }
        // A division by a power of two whose reciprocal is normal is the product by the reciprocal: both
        // round the same exact value once (IEEE 754), in every rounding mode.
        if op == T_FDIV && y.op == T_INT && (fd == FD32 && w == 32 || fd == FD64 && w == 64) {
            let c = self.k0(&y);
            let (frac, ex, one) = pick(
                w == 32,
                (0x7FFFFFu64, 0x7F800000u64, 0x3F800000u64),
                (0xFFFFFFFFFFFFFu64, 0x7FF0000000000000u64, 0x3FF0000000000000u64),
            );
            let normal = (c & ex) != 0 && (c & ex) != ex;
            if (c & frac) == 0 && normal {
                if let Some(r) = fold_float(T_FDIV, w, false, fd, w, u64_val(one), self.num(&y)) {
                    let rb = r.limb(0);
                    if (rb & ex) != 0 && (rb & ex) != ex {
                        let rt = self.int(r, w, false);
                        return self.farith(T_FMUL, a, rt, w, fd);
                    }
                }
            }
        }
        if (op == T_FADD || op == T_FMUL) && a > b {
            return self.make_k(op, b, a, w, false, u64_val(fd));
        }
        return self.make_k(op, a, b, w, false, u64_val(fd));
    }

    // The sign bit of a float of width `w`, and the mask of the bits below it.
    pub(package) const fn fsign_num(w: u16) (Num, Num) {
        let s = Num::one() << (w - 1) as usize;
        return s, s - Num::one();
    }

    // `-a` of float `a` of width `w`: its sign bit flipped (a NaN's too).
    pub(package) fn fneg(self: &mut Self, a: u32, w: u16) u32 {
        let x = self.ts[a as usize];
        let (sb, _mg) = Terms::fsign_num(w);
        if x.op == T_INT {
            return self.int(self.num(&x) ^ sb, w, false);
        }
        let m = self.int(sb, w, false);
        return self.arith(T_BXOR, a, m, w, false);
    }

    // `|a|` of float `a` of width `w`: its sign bit cleared.
    pub(package) fn fabs(self: &mut Self, a: u32, w: u16) u32 {
        let x = self.ts[a as usize];
        let (_sb, mg) = Terms::fsign_num(w);
        if x.op == T_INT {
            return self.int(self.num(&x) & mg, w, false);
        }
        let m = self.int(mg, w, false);
        return self.arith(T_BAND, a, m, w, false);
    }

    // `a` with the sign of `b`, floats of width `w`.
    pub(package) fn fcopysign(self: &mut Self, a: u32, b: u32, w: u16) u32 {
        let x = self.ts[a as usize];
        let y = self.ts[b as usize];
        let (sb, mg) = Terms::fsign_num(w);
        if x.op == T_INT && y.op == T_INT {
            return self.int(self.num(&x) & mg | self.num(&y) & sb, w, false);
        }
        let ma = self.fabs(a, w);
        let sm = self.int(sb, w, false);
        let bs = self.arith(T_BAND, b, sm, w, false);
        return self.arith(T_BOR, ma, bs, w, false);
    }

    // A float conversion `op` (T_ITOF, T_FTOI, T_FCVT, T_FSQRT) of `a` into type (`w`, `sg`), its `k` the
    // formats (T_FSQRT, T_ITOF: the result's; T_FTOI: the source's; T_FCVT: the result's, the source's above
    // bit 32); a constant folds (not a square root).
    pub(package) fn fconv(self: &mut Self, op: u8, a: u32, w: u16, sg: bool, k: u64) u32 {
        let x = self.ts[a as usize];
        if x.op == T_INT && (op != T_ITOF || x.w <= 64) {
            if let Some(v) = fold_float(op, w, sg, k, x.w, self.num(&x), Num::zero()) {
                return self.int(v, w, sg);
            }
        }
        if op == T_FCVT && x.w == w && k >> 32 == (k & 0xFFFFFFFF) {
            return a;
        }
        return self.make_k(op, a, 0, w, sg, u64_val(k));
    }

    // Float `a` of width `w` and format `fd` rounded to an integral value by mode `md` (FR_ROUND ..).
    pub(package) fn frint(self: &mut Self, a: u32, md: u16, w: u16, fd: u64) u32 {
        return self.make_k(T_FRINT, a, 0, w, false, u64_val(fd | md as u64 << 32));
    }

    // `b` plus the greatest (`up`) or least real that rounds to float `a` of width `w` and format `fd`,
    // rounded once (T_FMID): the bounds of `p + b` for every real `p` that rounds to `a`.
    pub(package) fn fmid(self: &mut Self, a: u32, b: u32, up: bool, w: u16, fd: u64) u32 {
        return self.make_k(T_FMID, a, b, w, false, u64_val(fd | up as u64 << 32));
    }

    // The total order key (T_FKEY) of float `a` of width `w` and format `fd`.
    pub(package) fn fkey(self: &mut Self, a: u32, w: u16, fd: u64) u32 {
        let x = self.ts[a as usize];
        if x.op == T_INT {
            return self.int(Terms::key_of(self.num(&x), w), w, false);
        }
        return self.make_k(T_FKEY, a, 0, w, false, u64_val(fd));
    }

    // The total order key of encoding `v` of width `w`.
    pub(package) const fn key_of(v: Num, w: u16) Num {
        let (sb, mg) = Terms::fsign_num(w);
        return if (v & sb).is_zero() {
            v | sb
        } else {
            (v ^ mg) & mg
        };
    }

    // `x * y + z` of floats of width `w` and format `fd`, rounded once.
    pub(package) fn ffma(self: &mut Self, xs: &Vector<u32>, w: u16, fd: u64) u32 {
        let a = self.args.len() as u32;
        self.args.extend_copy(xs);
        return self.make_k(T_FFMA, a, xs.len() as u32, w, false, u64_val(fd));
    }

    // The IEEE comparison `op` (T_FLT, T_FLE, T_FEQ) of floats `a` and `b` of format `fd`.
    pub(package) fn fcmp(self: &mut Self, op: u8, a: u32, b: u32, fd: u64) u32 {
        // A comparison of a choice is the choice of the comparisons of its values: the facts of each
        // operation (`Blaster::box_lemmas`) meet the constants it is compared with.
        for side in 0..2 {
            let t = pick(side == 0, a, b);
            if let Some(ch) = self.choices.get(&t) {
                let (c, p, q) = *ch;
                let (l, r) = if side == 0 {
                    (self.fcmp(op, p, b, fd), self.fcmp(op, q, b, fd))
                } else {
                    (self.fcmp(op, a, p, fd), self.fcmp(op, a, q, fd))
                };
                let cl = self.and(c, l);
                let nc = self.not(c);
                let cr = self.and(nc, r);
                return self.or(cl, cr);
            }
        }
        let x = self.ts[a as usize];
        let y = self.ts[b as usize];
        if x.op == T_INT && y.op == T_INT && x.w <= 64 {
            if let Some(v) = fold_fcmp(op, x.w, fd, self.k0(&x), self.k0(&y)) {
                return self.boolean(v);
            }
        }
        if op == T_FEQ && a > b {
            return self.make_k(op, b, a, W_BOOL, false, u64_val(fd));
        }
        return self.make_k(op, a, b, W_BOOL, false, u64_val(fd));
    }

    // `a` where boolean `c` holds, else `b`, for integers of width `w`: `c` widened to a mask of ones.
    pub(package) fn choose(self: &mut Self, c: u32, a: u32, b: u32, w: u16) u32 {
        if self.is_true(c) || a == b {
            return a;
        }
        if self.is_false(c) {
            return b;
        }
        let c1 = self.unary(T_CAST, c, w, false);
        let m = self.unary(T_NEG, c1, w, false);
        let nm = self.unary(T_BNOT, m, w, false);
        let x = self.arith(T_BAND, a, m, w, false);
        let y = self.arith(T_BAND, b, nm, w, false);
        let r = self.arith(T_BOR, x, y, w, false);
        self.choices.insert(r, (c, a, b));
        return r;
    }

    // Record `r` as the value of IEEE operation `e` that a float rewrite's model made (`shape`).
    pub(package) fn set_shape(self: &mut Self, r: u32, e: u32) {
        if r != e {
            self.shapes.insert(r, e);
        }
    }

    // The IEEE operation whose model made `t` (`set_shape`), else `t`.
    pub(package) const fn shape(self: &Self, t: u32) u32 {
        return switch self.shapes.get(&t) {
            Some(e) => *e,
            None => t,
        };
    }

    // Whether `t` is a `choose` result.
    pub(package) fn is_choice(self: &Self, t: u32) bool {
        return self.choices.contains_key(&t);
    }

    // The condition and the two values of `choose` result `t`, if it is one.
    pub(package) fn choice_of(self: &Self, t: u32) Option<(u32, u32, u32)> {
        return switch self.choices.get(&t) {
            Some(c) => Some(*c),
            None => None,
        };
    }

    // A comparison of two integers, or (`T_EQ`, `T_NE`) of two booleans or two other values.
    // The terms of wrapping sum `a` (a sum converted to width `w` and signedness `sg`) into `out`, an inner
    // sum's conversion to the same type dropped (it keeps the residue the outer one takes), and the sum of
    // its constants in that type; None for another term, or past SUM_TERMS terms.
    fn sum_terms(self: &Self, a: u32, w: u16, sg: bool, out: &mut Vector<u32>) Option<Num> {
        let x = self.ts[a as usize];
        if x.op != T_CAST || self.ts[x.a as usize].op != T_ADD {
            return None;
        }
        let mut work = Vector::<u32>::new();
        let mut c = Num::zero();
        work.push(x.a);
        while let Some(t) = work.pop() {
            let y = self.ts[t as usize];
            if y.op == T_ADD && y.w == w && y.sg == sg {
                work.push(y.b);
                work.push(y.a);
            } else if y.op == T_CAST && y.w == w && y.sg == sg && self.ts[y.a as usize].op == T_ADD {
                work.push(y.a);
            } else if y.op == T_INT {
                c = c + self.num(&y);
            } else {
                out.push(t);
            }
            if out.len() + work.len() > SUM_TERMS {
                return None;
            }
        }
        return Some(Terms::wrap(c, w, sg));
    }

    /// Whether goal `g` holds by the terms of wrapping sums alone: an equality of two sums of one type with
    /// the same terms, each as often, and the same constant, in any order and grouping
    /// (`a.wrapping_add(b).wrapping_add(c) == a.wrapping_add(b.wrapping_add(c))`), or a conjunction of such
    /// goals. The solver decides an equality's bits; two adders that group the terms differently are past
    /// its budget at 64 bits. As a fact, the equality stays an atom that links the two sums.
    pub(package) fn sums_equal(self: &Self, g: u32) bool {
        let t = self.ts[g as usize];
        if t.op == T_AND {
            return self.sums_equal(t.a) && self.sums_equal(t.b);
        }
        if t.op != T_EQ {
            return false;
        }
        let x = self.ts[t.a as usize];
        let y = self.ts[t.b as usize];
        if x.op != T_CAST || y.op != T_CAST || x.w != y.w || x.sg != y.sg || x.w <= W_BOOL || exact_w(x.w) {
            return false;
        }
        let mut lx = Vector::<u32>::new();
        let mut ly = Vector::<u32>::new();
        let cx = self.sum_terms(t.a, x.w, x.sg, &mut lx);
        let cy = self.sum_terms(t.b, x.w, x.sg, &mut ly);
        if cx.is_none() || cy.is_none() || cx.unwrap() != cy.unwrap() || lx.len() != ly.len() {
            return false;
        }
        lx.sort();
        ly.sort();
        return lx.as_slice() == ly.as_slice();
    }

    pub(package) fn cmp(self: &mut Self, op: u8, a: u32, b: u32) u32 {
        let tsp = self.ts.as_ptr();
        let x = unsafe tsp[a as usize];
        let y = unsafe tsp[b as usize];
        if x.op == T_INT && y.op == T_INT || x.op == T_BOOL && y.op == T_BOOL {
            let xk = self.num(&x);
            let yk = self.num(&y);
            let r = if op == T_LT {
                xk < yk
            } else if op == T_LE {
                xk <= yk
            } else if op == T_EQ {
                xk == yk
            } else {
                xk != yk
            };
            return self.boolean(r);
        }
        if a == b {
            return self.boolean(op == T_LE || op == T_EQ);
        }
        // A constant against a value of another integer type is the constant of the value's type where it
        // fits, so that `n as int == 4` and `n == 4` are one atom.
        if x.op == T_INT != (y.op == T_INT) {
            let (c, v) = pick(x.op == T_INT, (x, y), (y, x));
            if v.w > W_BOOL && (c.w != v.w || c.sg != v.sg) {
                let ck_v = self.num(&c);
                let fits = if exact_w(v.w) {
                    v.w != W_NAT || !ck_v.is_negative()
                } else if likely((ck_v.raw & 1) == 0) {
                    let iv = ck_v.to_i64_inline();
                    if v.sg {
                        if v.w >= 63 {
                            true
                        } else {
                            let h = 1i64 << (v.w - 1) as i64;
                            iv >= -h && iv < h
                        }
                    } else if iv < 0 {
                        false
                    } else if v.w >= 62 {
                        true
                    } else {
                        iv < 1i64 << v.w as i64
                    }
                } else {
                    let (lo, hi) = Terms::range(v.w, v.sg);
                    lo <= ck_v && ck_v <= hi
                };
                if fits {
                    let k = self.int(ck_v, v.w, v.sg);
                    if x.op == T_INT {
                        return self.cmp(op, k, b);
                    }
                    return self.cmp(op, a, k);
                }
            }
        }
        // Two aggregates of one shape are equal where each two members at one place are; an aggregate and
        // another value of its type, where each member is that value's member at its place.
        // Two variant literals (`T_AGG` marked with the variant, `Prover::rvalue`) of different variants differ;
        // a variant literal and another value are an atom (their variants may differ).
        if (op == T_EQ || op == T_NE) && x.op == T_AGG && y.op == T_AGG && x.k_ix != y.k_ix && *self.num_ref(&x) != *self.num_ref(
            &y,
        ) && x.w == W_OTHER && y.w == W_OTHER {
            return self.boolean(op == T_NE);
        }
        if (op == T_EQ || op == T_NE) && (x.op == T_AGG && x.k_ix != 0 || y.op == T_AGG && y.k_ix != 0) && !(x.op == T_AGG && y.op == T_AGG) {
            return self.make0(op, pick(a < b, a, b), pick(a < b, b, a), W_BOOL, false);
        }
        if (op == T_EQ || op == T_NE) && (x.op == T_AGG || y.op == T_AGG) && (x.op != T_AGG || y.op != T_AGG || x.b == y.b) && x.w == W_OTHER && y.w == W_OTHER {
            let (ag, other) = pick(x.op == T_AGG, (x, b), (y, a));
            let both = x.op == T_AGG && y.op == T_AGG;
            let mut r = self.boolean(true);
            for j in 0..ag.b {
                let m = self.args[(ag.a + j) as usize];
                let o = if both {
                    self.args[(pick(x.op == T_AGG && ag.a == x.a, y.a, x.a) + j) as usize]
                } else {
                    let key = self.int(wide(j), 64, false);
                    let mt = self.ts[m as usize];
                    self.sel(other, key, mt.w, mt.sg)
                };
                let e = self.cmp(T_EQ, m, o);
                r = self.and(r, e);
            }
            return if op == T_EQ {
                r
            } else {
                self.not(r)
            };
        }
        // An order against a constant is a comparison of its operands.
        if x.op == T_ORD && y.op == T_INT {
            return self.ord_vs(op, x, self.num(&y), false);
        }
        if y.op == T_ORD && x.op == T_INT {
            return self.ord_vs(op, y, self.num(&x), true);
        }
        if a > b && (op == T_EQ || op == T_NE) {
            return self.make0(op, b, a, W_BOOL, false);
        }
        return self.make0(op, a, b, W_BOOL, false);
    }

    // `s op c` for the order `s` of `o.a` and `o.b` (-1, 0 or 1) and constant `c`; `flip`: `c op s`.
    fn ord_vs(self: &mut Self, op: u8, o: Term, c: Num, flip: bool) u32 {
        let m1 = wide(-1);
        let one = Num::one();
        // s < c and s <= c by c; c < s is not s <= c, c <= s is not s < c.
        if flip && (op == T_LT || op == T_LE) {
            let r = self.ord_vs(pick(op == T_LT, T_LE, T_LT), o, c, false);
            return self.not(r);
        }
        if op == T_NE {
            let r = self.ord_vs(T_EQ, o, c, false);
            return self.not(r);
        }
        let lt = op == T_LT;
        if op == T_EQ {
            if c == m1 {
                return self.cmp(T_LT, o.a, o.b);
            }
            if c.is_zero() {
                return self.cmp(T_EQ, o.a, o.b);
            }
            if c == one {
                return self.cmp(T_LT, o.b, o.a);
            }
            return self.boolean(false);
        }
        // s < c is s <= c - 1.
        let d = if lt {
            c - one
        } else {
            c
        };
        if d < m1 {
            return self.boolean(false);
        }
        if d == m1 {
            return self.cmp(T_LT, o.a, o.b);
        }
        if d.is_zero() {
            return self.cmp(T_LE, o.a, o.b);
        }
        return self.boolean(true);
    }

    // The order of integers `a` and `b` (-1, 0 or 1), of type (`w`, `sg`).
    pub(package) fn ord(self: &mut Self, a: u32, b: u32, w: u16, sg: bool) u32 {
        return self.make0(T_ORD, a, b, w, sg);
    }

    pub(package) fn not(self: &mut Self, a: u32) u32 {
        let x = self.ts[a as usize];
        if x.op == T_BOOL {
            return self.boolean(x.k_ix == 0);
        }
        if x.op == T_NOT {
            return x.a;
        }
        if x.op == T_LT {
            return self.cmp(T_LE, x.b, x.a);
        }
        if x.op == T_LE {
            return self.cmp(T_LT, x.b, x.a);
        }
        if x.op == T_EQ {
            return self.cmp(T_NE, x.a, x.b);
        }
        if x.op == T_NE {
            return self.cmp(T_EQ, x.a, x.b);
        }
        return self.make0(T_NOT, a, 0, W_BOOL, false);
    }

    // Read-only `not`: returns the negated term's id if it already exists, else `NONE`.
    pub(package) const fn find_not(self: &Self, a: u32) u32 {
        let x = unsafe self.ts.as_ptr()[a as usize];
        if x.op == T_BOOL {
            return pick(x.k_ix == 0, self.true_id, self.false_id);
        }
        if x.op == T_NOT {
            return x.a;
        }
        if x.op == T_LT {
            return self.find0(T_LE, x.b, x.a, W_BOOL, false);
        }
        if x.op == T_LE {
            return self.find0(T_LT, x.b, x.a, W_BOOL, false);
        }
        if x.op == T_EQ {
            return self.find0(T_NE, pick(x.a < x.b, x.a, x.b), pick(x.a < x.b, x.b, x.a), W_BOOL, false);
        }
        if x.op == T_NE {
            return self.find0(T_EQ, pick(x.a < x.b, x.a, x.b), pick(x.a < x.b, x.b, x.a), W_BOOL, false);
        }
        return self.find0(T_NOT, a, 0, W_BOOL, false);
    }

    pub(package) fn and(self: &mut Self, a: u32, b: u32) u32 {
        if self.is_true(a) || a == b {
            return b;
        }
        if self.is_true(b) {
            return a;
        }
        if self.is_false(a) || self.is_false(b) {
            return self.boolean(false);
        }
        return self.make0(T_AND, pick(a < b, a, b), pick(a < b, b, a), W_BOOL, false);
    }

    pub(package) fn or(self: &mut Self, a: u32, b: u32) u32 {
        if self.is_false(a) || a == b {
            return b;
        }
        if self.is_false(b) {
            return a;
        }
        if self.is_true(a) || self.is_true(b) {
            return self.boolean(true);
        }
        return self.make0(T_OR, pick(a < b, a, b), pick(a < b, b, a), W_BOOL, false);
    }

    // A `const fn` call of the callee keyed `key` over the arguments `xs`, of type (`w`, `sg`).
    pub(package) fn call(self: &mut Self, key: u64, xs: &Vector<u32>, w: u16, sg: bool) u32 {
        return self.call_s(key, xs.as_slice(), w, sg);
    }

    pub(package) fn call_s(self: &mut Self, key: u64, xs: []u32, w: u16, sg: bool) u32 {
        let a = self.args.len() as u32;
        for j in 0..xs.len {
            self.args.push(xs[j]);
        }
        return self.make_k(T_CALL, a, xs.len as u32, w, sg, u64_val(key));
    }

    // A function term of key `k` (a key no callee's `u64` key reaches: the prover's own functions).
    pub(package) fn call_k(self: &mut Self, k: Num, xs: &Vector<u32>, w: u16, sg: bool) u32 {
        return self.call_ks(k, xs.as_slice(), w, sg);
    }

    pub(package) fn call_ks(self: &mut Self, k: Num, xs: []u32, w: u16, sg: bool) u32 {
        let a = self.args.len() as u32;
        for j in 0..xs.len {
            self.args.push(xs[j]);
        }
        return self.make_k(T_CALL, a, xs.len as u32, w, sg, k);
    }

    pub(package) fn pool(self: &mut Self, op: u8, xs: &Vector<u32>, k: Num) u32 {
        return self.pool_s(op, xs.as_slice(), k);
    }

    pub(package) fn pool_s(self: &mut Self, op: u8, xs: []u32, k: Num) u32 {
        let a = self.args.len() as u32;
        for j in 0..xs.len {
            self.args.push(xs[j]);
        }
        return self.make_k(op, a, xs.len as u32, W_OTHER, false, k);
    }

    // `v` with member `key` replaced by `x`.
    pub(package) fn upd(self: &mut Self, v0: u32, key: u32, x: u32) u32 {
        let xt = self.ref_at(x);
        if xt.op == T_SEL && xt.a == v0 && xt.b == key {
            return v0;
        }
        let mut v = v0;
        let vt = self.ref_at(v);
        if vt.op == T_UPD && self.args[vt.a as usize + 1] == key {
            v = self.args[vt.a as usize];
        }
        let a = self.args.len() as u32;
        self.args.push(v);
        self.args.push(key);
        self.args.push(x);
        return self.make0(T_UPD, a, 3, W_OTHER, false);
    }

    // Member read `sel(v, key)` of width `w` and sign `sg` where the table indexes it, else NONE.
    pub(package) const fn find_sel(self: &Self, v: u32, key: u32, w: u16, sg: bool) u32 {
        if unlikely(self.ix_ctrl.len() == 0) {
            return NONE;
        }
        let h = self.key_parts(T_SEL, v, key, w, sg, unsafe &*self.nums.as_ptr());
        let (hit, _) = self.probe_ix_kix(T_SEL, v, key, w, sg, 0, h);
        return hit;
    }

    // Member `key` of `v`, of type (`w`, `sg`): an aggregate's member, through its updates where the
    // keys are the same term or two constants (one key where their values are equal, of any widths).
    pub(package) fn sel(self: &mut Self, v0: u32, key: u32, w: u16, sg: bool) u32 {
        let mut v = v0;
        let tp = self.ts.as_ptr();
        let ap = self.args.as_ptr();
        let kop = unsafe tp[key as usize].op;
        let has_kv = kop == T_INT;
        let kv = if has_kv {
            self.num_at(key)
        } else {
            Num::zero()
        };
        for _s in 0..LIN_MAX {
            let x = unsafe tp[v as usize];
            if x.op == T_AGG && has_kv {
                if !kv.is_negative() && kv < wide(x.b) {
                    return unsafe ap[(x.a + kv.to_i64() as u32) as usize];
                }
            }
            if x.op != T_UPD {
                break;
            }
            let xa = x.a as usize;
            let k2 = unsafe ap[xa + 1];
            if k2 == key {
                return unsafe ap[xa + 2];
            }
            if !has_kv || unsafe tp[k2 as usize].op != T_INT {
                break;
            }
            if kv == self.num_at(k2) {
                return unsafe ap[xa + 2];
            }
            v = unsafe ap[xa];
        }
        return self.make0(T_SEL, v, key, w, sg);
    }

    // The range of type (`w`, `sg`) as (lo, hi).
    pub(package) fn range(w: u16, sg: bool) (Num, Num) {
        if sg {
            if w <= 63 {
                let h = 1i64 << (w - 1) as i64;
                return Num::from_i64(0 - h), Num::from_i64(h - 1);
            }
            if w == 64 {
                return cached_range_num(0, true, make_i64_min), cached_range_num(1, false, make_i64_max);
            }
            if w == 128 {
                return cached_range_num(3, true, make_i128_min), cached_range_num(4, false, make_i128_max);
            }
            let h = BigInt::one().shl((w - 1) as usize);
            return Num::from_big(BigInt::zero() - h), Num::from_big(h - BigInt::one());
        }
        if w <= 62 {
            return Num::zero(), Num::from_i64((1i64 << w as i64) - 1);
        }
        if w == 64 {
            return Num::zero(), cached_range_num(2, false, make_u64_max);
        }
        if w < 64 {
            return Num::zero(), u64_val(width_mask(w));
        }
        if w == 128 {
            return Num::zero(), cached_range_num(5, false, make_u128_max);
        }
        return Num::zero(), Num::from_big(BigInt::one().shl(w as usize) - BigInt::one());
    }

    // The value of the low `w` bits of non-negative `v` in a type of signedness `sg`.
    pub(package) fn wrap(v: Num, w: u16, sg: bool) Num {
        if w == 0 {
            return Num::zero();
        }
        if w <= 64 {
            return val_of(bits_of(v, w), w, sg);
        }
        return Num::from_big(wrap_w::<NUM_BITS>(v.to_big(), w, sg));
    }

    // Whether integer `t` is in its type's range, as a formula.
    // Whether the value of integer `t` is one of type (`w`, `sg`).
    pub(package) fn in_type(self: &mut Self, t: u32, w: u16, sg: bool) u32 {
        if w == W_INT {
            return self.boolean(true);
        }
        let z = self.int(Num::zero(), w, sg);
        if w == W_NAT {
            return self.cmp(T_LE, z, t);
        }
        let (lo, hi) = Terms::range(w, sg);
        let l = self.int(lo, w, sg);
        let h = self.int(hi, w, sg);
        let c1 = self.cmp(T_LE, l, t);
        let c2 = self.cmp(T_LE, t, h);
        return self.and(c1, c2);
    }

    pub(package) fn in_range(self: &mut Self, t: u32) u32 {
        let x = self.ts[t as usize];
        if exact_w(x.w) {
            if x.w == W_INT {
                return self.boolean(true);
            }
            let z = self.int(Num::zero(), x.w, x.sg);
            return self.cmp(T_LE, z, t);
        }
        let (lo, hi) = Terms::range(x.w, x.sg);
        let l = self.int(lo, x.w, x.sg);
        let h = self.int(hi, x.w, x.sg);
        let c1 = self.cmp(T_LE, l, t);
        let c2 = self.cmp(T_LE, t, h);
        return self.and(c1, c2);
    }

    // The bounds of atom `t`, None where it has none: its type's range, narrowed for a remainder by a
    // positive constant and a mask of an unsigned value. A product of two unknowns is an exact value,
    // which may lie outside its type (an overflow obligation asks whether it does), an `int` or `nat`
    // one too: its bounds are the products of its operands' ranges, None when one leaves B bits or an
    // operand is such a product or an `int` or `nat`.
    // Bit-position count of integer `a` (`mode`: 0 leading_zeros, 1 bit_length, 2 trailing_zeros) in
    // type (`w`, `sg`), constant-folded when `a` is a constant.
    pub(package) fn clz(self: &mut Self, a: u32, mode: i64, w: u16, sg: bool) u32 {
        let x = self.ts[a as usize];
        let aw = x.w as usize;
        if x.op == T_INT && aw > W_BOOL as usize && !exact_w(x.w) {
            let xk = self.num(&x);
            let mut top: i64 = -1;
            let mut low: i64 = -1;
            for i in 0..aw {
                if xk.bit(i) {
                    top = i as i64;
                    if low < 0 {
                        low = i as i64;
                    }
                }
            }
            let res: i64 = if mode == 1 {
                top + 1
            } else if mode == 2 {
                pick(low < 0, aw as i64, low)
            } else {
                pick(top < 0, aw as i64, aw as i64 - 1 - top)
            };
            return self.int(wide(res), w, sg);
        }
        return self.make_k(T_CLZ, a, 0, w, sg, wide(mode));
    }

    pub(package) fn bounds(self: &Self, t: u32) Option<(Num, Num)> {
        let x = self.ref_at(t);
        if x.w <= W_BOOL {
            return None;
        }
        if x.op == T_CLZ {
            let aw = self.ref_at(x.a).w;
            if aw > W_BOOL && !exact_w(aw) {
                return Some((Num::zero(), wide(aw)));
            }
            return None;
        }
        if x.op == T_ORD {
            return Some((wide(-1), Num::one()));
        }
        if x.op == T_MUL {
            let p = self.ref_at(x.a);
            let q = self.ref_at(x.b);
            if p.w <= W_BOOL || q.w <= W_BOOL || exact_w(p.w) || exact_w(q.w) || p.op == T_MUL || q.op == T_MUL {
                return None;
            }
            let (pl, ph) = Terms::range(p.w, p.sg);
            let (ql, qh) = Terms::range(q.w, q.sg);
            let ends: [Num; 4] = [pl, ph, ql, qh];
            let mut lo = Num::zero();
            let mut hi = Num::zero();
            for j in 0..4 {
                switch ck(ends[j / 2].checked_mul(&ends[2 + j % 2])) {
                    Some(v) => {
                        if j == 0 || v < lo {
                            lo = v;
                        }
                        if j == 0 || hi < v {
                            hi = v;
                        }
                    },
                    None => {
                        return None;
                    },
                }
            }
            return Some((lo, hi));
        }
        if exact_w(x.w) {
            return None;
        }
        let (lo, hi) = Terms::range(x.w, x.sg);
        if !x.sg && (x.op == T_REM || x.op == T_BAND) {
            let y = self.ref_at(x.b);
            if y.op == T_INT && y.k_ix != 0 && !self.num_ref(y).is_negative() {
                let yk = self.num(y);
                let top = if x.op == T_REM {
                    yk - Num::one()
                } else {
                    yk
                };
                return Some((lo, top));
            }
        }
        return Some((lo, hi));
    }

    // The least value of atom `t`: its bounds' (`bounds`), 0 for a `nat` whose value is one (`nat_valued`),
    // None where it has none.
    pub(package) fn low(self: &Self, t: u32) Option<Num> {
        if self.ref_at(t).w == W_NAT && self.nat_valued(t, 0) {
            return Some(Num::zero());
        }
        return switch self.bounds(t) {
            Some((l, _h)) => Some(l),
            None => None,
        };
    }

    // Whether `nat` term `t` is at least 0 by what it is: a variable, a call, a member or a load (each checked
    // at least 0 where it is made), a constant at least 0, or a product, quotient or remainder of such
    // values. An operation typed `nat` over an `int` is not: `x as nat` keeps the term `x`, its fact `x >= 0`
    // only on the path, so `(i as nat) / 3` of a spec function's other branch may be below 0.
    pub(package) fn nat_valued(self: &Self, t: u32, depth: u32) bool {
        let x = self.ref_at(t);
        if x.op == T_INT {
            return !self.num_ref(x).is_negative();
        }
        if x.w == W_NAT && (x.op == T_VAR || x.op == T_CALL || x.op == T_SEL || x.op == T_LOAD) {
            return true;
        }
        if depth >= 4 || x.op != T_MUL && x.op != T_DIV && x.op != T_REM {
            return false;
        }
        for side in 0..2u32 {
            let u = pick(side == 0, x.a, x.b);
            let ut = self.ref_at(u);
            let fixed = !exact_w(ut.w) && ut.w > W_BOOL && !ut.sg;
            if !fixed && !(ut.w == W_NAT && self.nat_valued(u, depth + 1)) && !(ut.op == T_INT && !self.num_ref(ut).is_negative()) {
                return false;
            }
        }
        return true;
    }

    // Both bounds of atom `t` in one `bounds` call (plus `W_NAT` `nat_valued` low bound).
    pub(package) fn atom_bounds(self: &Self, t: u32) (Option<Num>, Option<Num>) {
        let lo_nat = self.ref_at(t).w == W_NAT && self.nat_valued(t, 0);
        if let Some((l, h)) = self.bounds(t) {
            return Some(
                if lo_nat {
                    Num::zero()
                } else {
                    l
                },
            ), Some(h);
        }
        let lo: Option<Num> = if lo_nat {
            Some(Num::zero())
        } else {
            None
        };
        return lo, None;
    }

    // The greatest value of atom `t` (`bounds`), None where it has none.
    pub(package) fn high(self: &Self, t: u32) Option<Num> {
        return switch self.bounds(t) {
            Some((_l, h)) => Some(h),
            None => None,
        };
    }

    // The operands of term `t` that are terms, in order, into `out` (cleared first).
    pub(package) fn operands(self: &Self, t: u32, out: &mut Vector<u32>) {
        out.clear();
        self.push_ops(t, out);
    }

    @always_inline
    pub(package) fn push_ops(self: &Self, t: u32, out: &mut Vector<u32>) {
        const LEAF_OP_MASK: u64 = 1u64 << T_INT as u64 | 1u64 << T_BOOL as u64 | 1u64 << T_VAR as u64 | 1u64 << T_MREF as u64 | 1u64 << T_PREF as u64;
        let x = self.ref_at(t);
        let op = x.op;
        if pooled(op) {
            let nb = x.b as usize;
            if nb != 0 {
                out.reserve(nb);
                let ap = self.args.as_ptr();
                let s = x.a as usize;
                for j in s..s + nb {
                    out.push(unsafe ap[j]);
                }
            }
            return;
        }
        if (LEAF_OP_MASK >> (op & 63) as u64 & 1u64) != 0 {
            return;
        }
        out.push(x.a);
        if !unary_op(op) {
            out.push(x.b);
        }
    }
}

// Portable 128-bit SIMD bulk memory fill and copy helpers used across the prover modules.
@inline
pub(package) const fn simd_fill_u32(p: *mut u32, n: usize, val: u32) {
    let v = Simd::<u32, 4>::splat(val);
    let mut i: usize = 0;
    while n - i >= 16 {
        unsafe simd::store_unaligned::<u32, 4>(p + i, v);
        unsafe simd::store_unaligned::<u32, 4>(p + i + 4, v);
        unsafe simd::store_unaligned::<u32, 4>(p + i + 8, v);
        unsafe simd::store_unaligned::<u32, 4>(p + i + 12, v);
        i += 16;
    }
    while n - i >= 4 {
        unsafe simd::store_unaligned::<u32, 4>(p + i, v);
        i += 4;
    }
    while i < n {
        unsafe p[i] = val;
        i += 1;
    }
}

@inline
pub(package) const fn simd_fill_u64(p: *mut u64, n: usize, val: u64) {
    let v = Simd::<u64, 2>::splat(val);
    let mut i: usize = 0;
    while n - i >= 8 {
        unsafe simd::store_unaligned::<u64, 2>(p + i, v);
        unsafe simd::store_unaligned::<u64, 2>(p + i + 2, v);
        unsafe simd::store_unaligned::<u64, 2>(p + i + 4, v);
        unsafe simd::store_unaligned::<u64, 2>(p + i + 6, v);
        i += 8;
    }
    while n - i >= 2 {
        unsafe simd::store_unaligned::<u64, 2>(p + i, v);
        i += 2;
    }
    if i < n {
        unsafe p[i] = val;
    }
}

@inline
pub(package) const fn simd_copy_u32(dst: *mut u32, src: *const u32, n: usize) {
    let mut i: usize = 0;
    while i + 8 <= n {
        let v0 = unsafe simd::load_unaligned::<u32, 4>(src + i);
        let v1 = unsafe simd::load_unaligned::<u32, 4>(src + i + 4);
        unsafe simd::store_unaligned::<u32, 4>(dst + i, v0);
        unsafe simd::store_unaligned::<u32, 4>(dst + i + 4, v1);
        i += 8;
    }
    while i + 4 <= n {
        let v = unsafe simd::load_unaligned::<u32, 4>(src + i);
        unsafe simd::store_unaligned::<u32, 4>(dst + i, v);
        i += 4;
    }
    while i < n {
        unsafe dst[i] = unsafe src[i];
        i += 1;
    }
}

@inline
pub(package) const fn simd_copy_u64(dst: *mut u64, src: *const u64, n: usize) {
    let mut i: usize = 0;
    while i + 4 <= n {
        let v0 = unsafe simd::load_unaligned::<u64, 2>(src + i);
        let v1 = unsafe simd::load_unaligned::<u64, 2>(src + i + 2);
        unsafe simd::store_unaligned::<u64, 2>(dst + i, v0);
        unsafe simd::store_unaligned::<u64, 2>(dst + i + 2, v1);
        i += 4;
    }
    while i + 2 <= n {
        let v = unsafe simd::load_unaligned::<u64, 2>(src + i);
        unsafe simd::store_unaligned::<u64, 2>(dst + i, v);
        i += 2;
    }
    if i < n {
        unsafe dst[i] = unsafe src[i];
    }
}

// Grow `v` to length `n`, zeroing only the newly added tail `old..n` via `resize_default` (`memset`).
@cold
@noinline
pub(package) fn vec_grow_zero_u16(v: &mut Vector<u16>, n: usize) {
    if v.len() < n {
        v.resize_default(n);
    }
}

// Grow `v` to length `n`, zeroing only the newly added tail `old..n` via `resize_default` (`memset`).
@cold
@noinline
pub(package) fn vec_grow_zero_u32(v: &mut Vector<u32>, n: usize) {
    if v.len() < n {
        v.resize_default(n);
    }
}

// Ensure `v` has length `n` without copying dead elements on growth or zeroing already-live slots.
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
pub(package) fn vec_simd_fill_u8(v: &mut Vector<u8>, n: usize, val: u8) {
    v.assign_fill(n, val);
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
    simd_fill_u32(v.as_mut_ptr(), n, val);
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
    simd_fill_u64(v.as_mut_ptr(), n, val);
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
    let p = v.as_mut_ptr();
    let mut iv = Simd::<u32, 4>::from_array([0u32, 1u32, 2u32, 3u32]);
    let step4 = Simd::<u32, 4>::splat(4u32);
    let mut i: usize = 0;
    while i + 4 <= n {
        unsafe simd::store_unaligned::<u32, 4>(p + i, iv);
        iv = iv.wrapping_add(step4);
        i += 4;
    }
    while i < n {
        unsafe p[i] = i as u32;
        i += 1;
    }
}

struct HashU32Slot {
    key: u32,
    val: u32,
    stamp: u32,
}

extend HashU32Slot as Default {
    pub fn default() HashU32Slot {
        return HashU32Slot { key: 0, val: 0, stamp: 0 };
    }
}

// O(1) generation-stamped open-addressing u32 -> u32 hash table: avoids O(max_term_id) allocations
// on sparse per-query/per-lemma tables while keeping O(1) stamp clear and cache-local probing.
pub(package) struct HashU32U32 {
    slots: Vector<HashU32Slot>,
    len: usize,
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
            let p = self.slots.as_mut_ptr();
            for i in 0..self.slots.len() {
                unsafe p[i].stamp = 0;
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
        let sp = self.slots.as_ptr();
        for _ in 0..cap {
            let p = unsafe (sp + i);
            if unsafe (*p).stamp != now {
                return None;
            }
            if unsafe (*p).key == key {
                return Some(unsafe &(*p).val);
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
        let osp = self.slots.as_ptr();
        let nsp = nslots.as_mut_ptr();
        for j in 0..old_cap {
            let oe = unsafe (osp + j);
            if unsafe (*oe).stamp != now {
                continue;
            }
            let key = unsafe (*oe).key;
            let val = unsafe (*oe).val;
            let mut i = HashU32U32::slot_of(key, mask);
            for _ in 0..new_cap {
                let ne = unsafe (nsp + i);
                if unsafe (*ne).stamp == 0 {
                    unsafe (*ne).stamp = 1;
                    unsafe (*ne).key = key;
                    unsafe (*ne).val = val;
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
        let sp = self.slots.as_mut_ptr();
        for _ in 0..cap {
            let p = unsafe (sp + i);
            if unsafe (*p).stamp != now {
                unsafe (*p).stamp = now;
                unsafe (*p).key = k;
                unsafe (*p).val = v;
                self.len += 1;
                return;
            }
            if unsafe (*p).key == k {
                unsafe (*p).val = v;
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
        let sp = self.slots.as_mut_ptr();
        for _ in 0..cap {
            let p = unsafe (sp + i);
            if unsafe (*p).stamp != now {
                unsafe (*p).stamp = now;
                unsafe (*p).key = k;
                unsafe (*p).val = v;
                self.len += 1;
                return v, true;
            }
            if unsafe (*p).key == k {
                return unsafe (*p).val, false;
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

/// Generation-stamped `u32 -> u32` map with a bounded O(1) direct-indexed fast array
/// (`k < HYBRID_FAST_CAP`, <= 256 KiB) and a sparse `HashU32U32` overflow for large keys.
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
                let p = self.fast.as_mut_ptr();
                for i in 0..self.fast.len() {
                    unsafe p[i].stamp = 0;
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
            let p = unsafe (self.fast.as_ptr() + key);
            if unsafe (*p).stamp == self.now {
                return Some(unsafe &(*p).val);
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
            let p = unsafe (self.fast.as_mut_ptr() + ku);
            if unsafe (*p).stamp != self.now {
                unsafe (*p).stamp = self.now;
                self.len += 1;
            }
            unsafe (*p).val = v;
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
            let p = unsafe (self.fast.as_mut_ptr() + ku);
            if unsafe (*p).stamp == self.now {
                return unsafe (*p).val, false;
            }
            unsafe (*p).stamp = self.now;
            unsafe (*p).val = v;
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

struct HashU32SetSlot {
    key: u32,
    stamp: u32,
}

extend HashU32SetSlot as Default {
    pub fn default() HashU32SetSlot {
        return HashU32SetSlot { key: 0, stamp: 0 };
    }
}

// O(1) generation-stamped open-addressing u32 set for sparse term-id working sets.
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
            let p = self.slots.as_mut_ptr();
            for i in 0..self.slots.len() {
                unsafe p[i].stamp = 0;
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
        let sp = self.slots.as_ptr();
        for _ in 0..cap {
            let p = unsafe (sp + i);
            if unsafe (*p).stamp != now {
                return false;
            }
            if unsafe (*p).key == key {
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
        let osp = self.slots.as_ptr();
        let nsp = nslots.as_mut_ptr();
        for j in 0..old_cap {
            let oe = unsafe (osp + j);
            if unsafe (*oe).stamp != now {
                continue;
            }
            let key = unsafe (*oe).key;
            let mut i = HashU32U32::slot_of(key, mask);
            for _ in 0..new_cap {
                let ne = unsafe (nsp + i);
                if unsafe (*ne).stamp == 0 {
                    unsafe (*ne).stamp = 1;
                    unsafe (*ne).key = key;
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
        let sp = self.slots.as_mut_ptr();
        for _ in 0..cap {
            let p = unsafe (sp + i);
            if unsafe (*p).stamp != now {
                unsafe (*p).stamp = now;
                unsafe (*p).key = k;
                self.len += 1;
                return;
            }
            if unsafe (*p).key == k {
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

// O(1) generation-stamped open-addressing u64 -> u32 hash table: 16-byte packed slots (single cache line
// per probe), single-mul hash, O(1) clear, zero SipHash or drop_entries scans on reset.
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
            let p = self.slots.as_mut_ptr();
            for i in 0..self.slots.len() {
                unsafe p[i].stamp = 0;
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
        let sp = self.slots.as_ptr();
        for _ in 0..cap {
            let p = unsafe (sp + i);
            if unsafe (*p).stamp != now {
                return None;
            }
            if unsafe (*p).key == key {
                return Some(unsafe &(*p).val);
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
        let osp = self.slots.as_ptr();
        let nsp = nslots.as_mut_ptr();
        for j in 0..old_cap {
            let oe = unsafe (osp + j);
            if unsafe (*oe).stamp != now {
                continue;
            }
            let key = unsafe (*oe).key;
            let val = unsafe (*oe).val;
            let mut i = HashU64U32::slot_of(key, mask);
            for _ in 0..new_cap {
                let ne = unsafe (nsp + i);
                if unsafe (*ne).stamp == 0 {
                    unsafe (*ne).stamp = 1;
                    unsafe (*ne).key = key;
                    unsafe (*ne).val = val;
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
        let sp = self.slots.as_mut_ptr();
        for _ in 0..cap {
            let p = unsafe (sp + i);
            if unsafe (*p).stamp != now {
                unsafe (*p).stamp = now;
                unsafe (*p).key = k;
                unsafe (*p).val = v;
                self.len += 1;
                return;
            }
            if unsafe (*p).key == k {
                unsafe (*p).val = v;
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
        let sp = self.slots.as_mut_ptr();
        for _ in 0..cap {
            let p = unsafe (sp + i);
            if unsafe (*p).stamp != now {
                unsafe (*p).stamp = now;
                unsafe (*p).key = k;
                unsafe (*p).val = v;
                self.len += 1;
                return true;
            }
            if unsafe (*p).key == k {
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
        let sp = self.slots.as_mut_ptr();
        for _ in 0..cap {
            let p = unsafe (sp + i);
            if unsafe (*p).stamp != now {
                unsafe (*p).stamp = now;
                unsafe (*p).key = k;
                unsafe (*p).val = v;
                self.len += 1;
                return v, true;
            }
            if unsafe (*p).key == k {
                return unsafe (*p).val, false;
            }
            i = i + 1 & mask;
        }
        return v, false;
    }
}

// 64-bit binary Stein GCD (ctz-based, zero division).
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
pub(package) const fn fill_u8(v: &mut Vector<u8>, byte: u8) {
    let n = v.len();
    if n != 0 {
        unsafe ptr::write_bytes(v.as_mut_ptr(), byte, n);
    }
}

@inline
pub(package) const fn zero_vec<T: Copy>(v: &mut Vector<T>) {
    let n = v.len();
    if n != 0 {
        unsafe ptr::write_bytes(v.as_mut_ptr(), 0, n);
    }
}

// If `b > 0` is a power of two (`2^k`), returns `k as i32`; else `-1`.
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

// Exact Euclidean remainder `a.rem_euclid(2^k)` (`k < NUM_BITS`) via bit masking of two's-complement limbs.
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

// Whether non-negative `x` fits in 128 bits (`limbs[2..9] == 0`).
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

// Fast 128-bit GCD with 1-step Euclidean reduction when widths differ sharply.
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

// Fast Euclidean division of `BigInt` with power-of-two and 128-bit (`u128`) fast paths.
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

// Fast Euclidean remainder of `BigInt` with power-of-two and 128-bit (`u128`) fast paths.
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

// The greatest common divisor of two non-negative values: Euclid in BigInt on the stack,
// stripping powers of two first and falling to binary Stein once both fit 64 or 128 bits.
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

// Whether non-negative `x` fits 64 bits: every limb past the first is 0.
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

// Whether signed `x` fits in an `i64`: bit 63 matches its sign and every upper limb is sign-extended.
@inline
pub(package) fn fits_i64(x: &Num) bool {
    return x.in_i64();
}

// |x|, None for the one value whose magnitude leaves B bits.
pub(package) fn mag(x: Num) Option<Num> {
    if x.is_negative() {
        return ck(Num::zero().checked_sub(&x));
    }
    return Some(x);
}

// The gcd of the coefficients [s, e) of `v` (0 for none), None when one has no B-bit magnitude.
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

// `c * v`, None past B bits; without a product for the factors 1 and -1, the scales of most forms.
const fn scale(c: Num, v: Num) Option<Num> {
    if c == Num::one() {
        return Some(v);
    }
    if c == wide(-1) {
        return ck(Num::zero().checked_sub(&v));
    }
    return ck(c.checked_mul(&v));
}

// `k + c * v`, into `k`; false past B bits.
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

pub(package) struct LinTerm {
    pub(package) c: Num,
    pub(package) atom: u32,
}

// `r` unless it is the least number of NUM_BITS bits, which has no negation: no number of the prover is,
// so each negation fits. A checked operation's result goes through it.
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

// Sort the terms [s, e) of `v` by atom and merge equal atoms, dropping zero coefficients; the new end,
// none when a merged coefficient leaves B bits.
pub(package) fn merge_terms(v: &mut Vector<LinTerm>, s: usize, e: usize) Option<usize> {
    let n = e - s;
    if n == 0 {
        return Some(s);
    }
    let vp = v.as_mut_ptr();
    if n == 1 {
        if (unsafe vp[s]).c.is_zero() {
            return Some(s);
        }
        return Some(e);
    }
    if n == 2 {
        let mut a = unsafe vp[s];
        let b = unsafe vp[s + 1];
        if a.atom == b.atom {
            if ((a.c.raw | b.c.raw) & 1) == 0 {
                let sum = (a.c.raw as i64 >> 1) + (b.c.raw as i64 >> 1);
                if sum >= INLINE_MIN && sum <= INLINE_MAX {
                    if sum == 0 {
                        return Some(s);
                    }
                    a.c = Num { raw: sum as u64 << 1 };
                    unsafe vp[s] = a;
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
            unsafe vp[s] = a;
            return Some(s + 1);
        }
        if a.atom > b.atom {
            unsafe vp[s] = b;
            unsafe vp[s + 1] = a;
        }
        let mut o = s;
        if !(unsafe vp[s]).c.is_zero() {
            o += 1;
        }
        if !(unsafe vp[s + 1]).c.is_zero() {
            if o != s + 1 {
                unsafe vp[o] = unsafe vp[s + 1];
            }
            o += 1;
        }
        return Some(o);
    }
    if n <= 32 {
        for j in s + 1..e {
            let x = unsafe vp[j];
            let mut q = j;
            while q > s && (unsafe vp[q - 1]).atom > x.atom {
                unsafe vp[q] = unsafe vp[q - 1];
                q -= 1;
            }
            unsafe vp[q] = x;
        }
    } else {
        let mut sorted = true;
        for j in s + 1..e {
            if (unsafe vp[j - 1]).atom > (unsafe vp[j]).atom {
                sorted = false;
                break;
            }
        }
        if !sorted {
            // In-place heapsort by `atom` (zero heap allocations).
            let bp = unsafe (vp + s);
            let mut start = n / 2;
            while start > 0 {
                start -= 1;
                let mut root = start;
                while root * 2 + 1 < n {
                    let mut child = root * 2 + 1;
                    if child + 1 < n && (unsafe bp[child]).atom < (unsafe bp[child + 1]).atom {
                        child += 1;
                    }
                    if (unsafe bp[root]).atom < (unsafe bp[child]).atom {
                        let tmp = unsafe bp[root];
                        unsafe bp[root] = unsafe bp[child];
                        unsafe bp[child] = tmp;
                        root = child;
                    } else {
                        break;
                    }
                }
            }
            let mut end = n;
            while end > 1 {
                end -= 1;
                let tmp = unsafe bp[end];
                unsafe bp[end] = unsafe bp[0];
                unsafe bp[0] = tmp;
                let mut root = 0usize;
                while root * 2 + 1 < end {
                    let mut child = root * 2 + 1;
                    if child + 1 < end && (unsafe bp[child]).atom < (unsafe bp[child + 1]).atom {
                        child += 1;
                    }
                    if (unsafe bp[root]).atom < (unsafe bp[child]).atom {
                        let t2 = unsafe bp[root];
                        unsafe bp[root] = unsafe bp[child];
                        unsafe bp[child] = t2;
                        root = child;
                    } else {
                        break;
                    }
                }
            }
        }
    }
    let mut o = s;
    let mut j = s;
    while j < e {
        let mut x = unsafe vp[j];
        j += 1;
        while j < e && (unsafe vp[j]).atom == x.atom {
            let c2 = (unsafe vp[j]).c;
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
            unsafe vp[o] = x;
            o += 1;
        }
    }
    return Some(o);
}

// `sum(c * atom) + k <= 0`, its terms [start, start + len) of a pool, sorted by atom.
pub(package) struct Row {
    pub(package) k: Num,
    pub(package) start: u32,
    pub(package) len: u32,
}

// Add `c * t` to the linear form in `out` (its constant in `k`): sums, differences, negations and
// products by a constant are taken apart, every other term is an atom. False when a coefficient
// leaves B bits or the walk passes LIN_MAX steps. `stack` is scratch.
pub(package) fn lin_form(
    tm: &Terms,
    t: u32,
    c: Num,
    k: &mut Num,
    out: &mut Vector<LinTerm>,
    stack: &mut Vector<LinTerm>,
) bool {
    let x0 = tm.ref_at(t);
    let op0 = x0.op;
    if op0 == T_INT {
        return add_product(k, c, tm.num(x0));
    }
    if op0 != T_ADD && op0 != T_SUB && op0 != T_NEG && !(op0 == T_MUL && (tm.ref_at(x0.a).op == T_INT || tm.ref_at(x0.b).op == T_INT)) {
        out.push(LinTerm { c: c, atom: t });
        return true;
    }
    if tm.lf[t as usize] as u32 != NONE {
        return tm.scaled(t, c, k, out);
    }
    stack.clear_copy();
    stack.push(LinTerm { c: c, atom: t });
    for _s in 0..LIN_MAX {
        if stack.len() == 0 {
            return true;
        }
        let e = stack.pop().unwrap();
        let x = tm.ref_at(e.atom);
        let xop = x.op;
        if xop == T_INT {
            if !add_product(k, e.c, tm.num(x)) {
                return false;
            }
        } else if xop != T_ADD && xop != T_SUB && xop != T_NEG && xop != T_MUL {
            out.push(e);
        } else if tm.lf[e.atom as usize] as u32 != NONE {
            if !tm.scaled(e.atom, e.c, k, out) {
                return false;
            }
        } else if xop == T_ADD || xop == T_SUB {
            stack.push(LinTerm { c: e.c, atom: x.a });
            let cb = if xop == T_ADD {
                Some(e.c)
            } else {
                ck(Num::zero().checked_sub(&e.c))
            };
            switch cb {
                Some(v) => stack.push(LinTerm { c: v, atom: x.b }),
                None => {
                    return false;
                },
            }
        } else if x.op == T_NEG {
            switch ck(Num::zero().checked_sub(&e.c)) {
                Some(v) => stack.push(LinTerm { c: v, atom: x.a }),
                None => {
                    return false;
                },
            }
        } else if x.op == T_MUL && (tm.ref_at(x.a).op == T_INT || tm.ref_at(x.b).op == T_INT) {
            let (kc, other) = if tm.ref_at(x.a).op == T_INT {
                (tm.num_at(x.a), x.b)
            } else {
                (tm.num_at(x.b), x.a)
            };
            switch scale(e.c, kc) {
                Some(v) => stack.push(LinTerm { c: v, atom: other }),
                None => {
                    return false;
                },
            }
        } else {
            out.push(e);
        }
    }
    return false;
}

@always_inline
const fn cswap_u64_ptr(p: *mut u64, i: usize, j: usize) {
    let a = unsafe p[i];
    let b = unsafe p[j];
    let lt = b < a;
    unsafe p[i] = pick(lt, b, a);
    unsafe p[j] = pick(lt, a, b);
}

// Branchless 4-element sorting network on `p[0..4]`.
@always_inline
const fn sort4_u64(p: *mut u64) {
    let mut a = unsafe p[0];
    let mut b = unsafe p[1];
    let mut c = unsafe p[2];
    let mut d = unsafe p[3];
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
    unsafe p[0] = a;
    unsafe p[1] = b;
    unsafe p[2] = c;
    unsafe p[3] = d;
}

// Branchless small sort for `n <= 48`: sorting networks up to 4, branchless bubble-down up to 8,
// insertion sort for 9..=48.
const fn sort_u64_small(p: *mut u64, n: usize) {
    if n <= 1 {
        return;
    }
    if n == 2 {
        cswap_u64_ptr(p, 0, 1);
        return;
    }
    if n == 3 {
        let a0 = unsafe p[0];
        let b0 = unsafe p[1];
        let c0 = unsafe p[2];
        let l0 = b0 < a0;
        let a1 = pick(l0, b0, a0);
        let b1 = pick(l0, a0, b0);
        let l1 = c0 < b1;
        let b2 = pick(l1, c0, b1);
        let c1 = pick(l1, b1, c0);
        let l2 = b2 < a1;
        unsafe p[0] = pick(l2, b2, a1);
        unsafe p[1] = pick(l2, a1, b2);
        unsafe p[2] = c1;
        return;
    }
    sort4_u64(p);
    if n == 4 {
        return;
    }
    if n <= 8 {
        for i in 4..n {
            let mut j = i;
            for _k in 0..8 {
                if j == 0 {
                    break;
                }
                cswap_u64_ptr(p, j - 1, j);
                j -= 1;
            }
        }
        return;
    }
    for i in 4..n {
        let key = unsafe p[i];
        if key < unsafe p[i - 1] {
            let mut j = i;
            for _k in 0..48 {
                if j == 0 || unsafe p[j - 1] <= key {
                    break;
                }
                unsafe p[j] = unsafe p[j - 1];
                j -= 1;
            }
            unsafe p[j] = key;
        }
    }
}

// 4-unrolled scalar exclusive prefix sum over a 256-entry radix histogram.
@inline
const fn prefix_sum_256_u32(p: *mut u32) {
    let mut sum: u32 = 0;
    let mut k: usize = 0;
    while k < 256 {
        let c0 = unsafe p[k];
        let c1 = unsafe p[k + 1];
        let c2 = unsafe p[k + 2];
        let c3 = unsafe p[k + 3];
        unsafe p[k] = sum;
        sum += c0;
        unsafe p[k + 1] = sum;
        sum += c1;
        unsafe p[k + 2] = sum;
        sum += c2;
        unsafe p[k + 3] = sum;
        sum += c3;
        k += 4;
    }
}

// 8-bit LSD radix sort using caller-owned persistent `buf` (zero stack `memset` for `buf`),
// L1-resident `cnt[256]`, and scalar exclusive prefix sums.
@noinline
const fn radix_sort_u64_into(p: *mut u64, n: usize, diff: u64, buf: *mut u64) {
    let mut cnt: [u32; 256] = [0; 256];
    let c: *mut u32 = &mut cnt[0];
    let mut src: *mut u64 = p;
    let mut dst: *mut u64 = buf;
    let mut first_pass = true;
    for b in 0..8usize {
        let sh = (b * 8) as u64;
        if (diff >> sh & 0xFF) == 0 {
            continue;
        }
        if !first_pass {
            simd_fill_u32(c, 256, 0);
        }
        first_pass = false;
        let mut i: usize = 0;
        while i + 4 <= n {
            let v0 = unsafe src[i];
            let v1 = unsafe src[i + 1];
            let v2 = unsafe src[i + 2];
            let v3 = unsafe src[i + 3];
            unsafe c[(v0 >> sh & 0xFF) as usize] += 1;
            unsafe c[(v1 >> sh & 0xFF) as usize] += 1;
            unsafe c[(v2 >> sh & 0xFF) as usize] += 1;
            unsafe c[(v3 >> sh & 0xFF) as usize] += 1;
            i += 4;
        }
        while i < n {
            unsafe c[(unsafe src[i] >> sh & 0xFF) as usize] += 1;
            i += 1;
        }
        prefix_sum_256_u32(c);
        i = 0;
        while i + 2 <= n {
            let v0 = unsafe src[i];
            let v1 = unsafe src[i + 1];
            let d0 = (v0 >> sh & 0xFF) as usize;
            let pos0 = (unsafe c[d0]) as usize;
            unsafe c[d0] = (pos0 + 1) as u32;
            unsafe dst[pos0] = v0;
            let d1 = (v1 >> sh & 0xFF) as usize;
            let pos1 = (unsafe c[d1]) as usize;
            unsafe c[d1] = (pos1 + 1) as u32;
            unsafe dst[pos1] = v1;
            i += 2;
        }
        if i < n {
            let v = unsafe src[i];
            let d = (v >> sh & 0xFF) as usize;
            let pos = (unsafe c[d]) as usize;
            unsafe c[d] = (pos + 1) as u32;
            unsafe dst[pos] = v;
        }
        let tmp = src;
        src = dst;
        dst = tmp;
    }
    if src != p {
        simd_copy_u64(p, src, n);
    }
}

// 8-bit LSD radix sort using a stack scratch buffer of `CAP` elements (`n <= CAP`), skipping every
// byte position where `diff` has no varying bits.
@noinline
const fn radix_sort_u64_buf<const CAP: usize>(p: *mut u64, n: usize, diff: u64) {
    let mut buf: [u64; CAP] = [0; CAP];
    radix_sort_u64_into(p, n, diff, &mut buf[0]);
}

// Fast 4-wide unrolled scan returning `(diff, out_of_order)` over `p[0..n]` (`n >= 2`).
@inline
const fn scan_diff_ooo_u64(p: *const u64, n: usize) (u64, bool) {
    let first = unsafe p[0];
    let mut prev = first;
    let mut diff: u64 = 0;
    let mut ooo: u64 = 0;
    let mut i: usize = 1;
    while i + 4 <= n {
        let c0 = unsafe p[i];
        let c1 = unsafe p[i + 1];
        let c2 = unsafe p[i + 2];
        let c3 = unsafe p[i + 3];
        diff |= c0 ^ first | c1 ^ first | c2 ^ first | c3 ^ first;
        ooo |= (prev > c0) as u64 | (c0 > c1) as u64 | (c1 > c2) as u64 | (c2 > c3) as u64;
        prev = c3;
        i += 4;
    }
    while i < n {
        let cur = unsafe p[i];
        diff |= cur ^ first;
        ooo |= (prev > cur) as u64;
        prev = cur;
        i += 1;
    }
    return diff, ooo != 0;
}

// In-place iterative introsort for medium arrays (`48 < n <= 192`): avoids 256-bucket radix
// overhead and stack buffer zeroing.
@noinline
const fn sort_u64_mid(p: *mut u64, n: usize) {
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
            sort_u64_small(unsafe (p + lo), len);
            continue;
        }
        if dep == 0 {
            heapsort_u64(unsafe (p + lo), len);
            continue;
        }
        let mid = lo + (len >> 1);
        let last = hi - 1;
        let a0 = unsafe p[lo];
        let b0 = unsafe p[mid];
        let c0 = unsafe p[last];
        let l0 = b0 < a0;
        let a1 = pick(l0, b0, a0);
        let b1 = pick(l0, a0, b0);
        let l1 = c0 < b1;
        let b2 = pick(l1, c0, b1);
        let c1 = pick(l1, b1, c0);
        let l2 = b2 < a1;
        let pivot = pick(l2, a1, b2);
        unsafe p[lo] = pick(l2, b2, a1);
        unsafe p[mid] = pivot;
        unsafe p[last] = c1;
        let mut i = lo;
        let mut j = last;
        for _p in 0..len {
            while i < last && unsafe p[i] < pivot {
                i += 1;
            }
            while j > lo && unsafe p[j] > pivot {
                j -= 1;
            }
            if i >= j {
                break;
            }
            let tmp = unsafe p[i];
            unsafe p[i] = unsafe p[j];
            unsafe p[j] = tmp;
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

// Fast sort: insertion for `<= 48`, in-place introsort for `<= 192`, persistent-scratch radix above.
pub(package) fn sort_u64_scratch(p: *mut u64, n: usize, buf: &mut Vector<u64>) {
    if n <= 48 {
        sort_u64_small(p, n);
        return;
    }
    let (diff, ooo) = scan_diff_ooo_u64(p, n);
    if diff == 0 || !ooo {
        return;
    }
    if n <= 192 {
        sort_u64_mid(p, n);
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
    radix_sort_u64_into(p, n, diff, buf.as_mut_ptr());
}

// Like `sort_u64_scratch`, but for arrays whose low 32 bits are either already in ascending order
// (so stable radix sort on bits 32..63 preserves them) or uniquely determined by bits 32..63.
pub(package) fn sort_u64_hi32_scratch(p: *mut u64, n: usize, buf: &mut Vector<u64>) {
    if n <= 48 {
        sort_u64_small(p, n);
        return;
    }
    let (diff, ooo) = scan_diff_ooo_u64(p, n);
    let hi_diff = diff & 0xFFFFFFFF00000000u64;
    if hi_diff == 0 || !ooo {
        return;
    }
    if n <= 192 {
        sort_u64_mid(p, n);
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
    radix_sort_u64_into(p, n, hi_diff, buf.as_mut_ptr());
}

// Heapsort fallback for worst-case depth on huge (`n > 4096`) arrays.
@noinline
const fn heapsort_u64(p: *mut u64, n: usize) {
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
            if unsafe p[left] > unsafe p[best] {
                best = left;
            }
            if right < n && unsafe p[right] > unsafe p[best] {
                best = right;
            }
            if best == root {
                break;
            }
            let t = unsafe p[root];
            unsafe p[root] = unsafe p[best];
            unsafe p[best] = t;
            root = best;
        }
    }
    let mut end = n;
    for _e in 0..n {
        if end <= 1 {
            break;
        }
        end -= 1;
        let t = unsafe p[end];
        unsafe p[end] = unsafe p[0];
        unsafe p[0] = t;
        let mut root: usize = 0;
        for _s in 0..64 {
            let left = (root << 1) + 1;
            if left >= end {
                break;
            }
            let right = left + 1;
            let mut best = root;
            if unsafe p[left] > unsafe p[best] {
                best = left;
            }
            if right < end && unsafe p[right] > unsafe p[best] {
                best = right;
            }
            if best == root {
                break;
            }
            let tmp = unsafe p[root];
            unsafe p[root] = unsafe p[best];
            unsafe p[best] = tmp;
            root = best;
        }
    }
}

// Dispatch `p[0..n]` (`n <= 4096`) to small sort, in-place introsort, or stack-buffered radix sort.
const fn sort_u64_upto_4096(p: *mut u64, n: usize) {
    if n <= 48 {
        sort_u64_small(p, n);
        return;
    }
    let (diff, ooo) = scan_diff_ooo_u64(p, n);
    if diff == 0 || !ooo {
        return;
    }
    if n <= 192 {
        sort_u64_mid(p, n);
    } else if n <= 1024 {
        radix_sort_u64_buf::<1024>(p, n, diff);
    } else {
        radix_sort_u64_buf::<4096>(p, n, diff);
    }
}

// Branchless BlockQuicksort partition for `p[lo..hi]` (`hi - lo > 4096`), returning `split` in
// `(lo, hi)` with `p[lo..split] <= pivot <= p[split..hi]`.
const fn block_partition_u64(p: *mut u64, lo: usize, hi: usize) usize {
    let len = hi - lo;
    let mid = lo + (len >> 1);
    let last = hi - 1;
    let a0 = unsafe p[lo];
    let b0 = unsafe p[mid];
    let c0 = unsafe p[last];
    let l0 = b0 < a0;
    let a1 = pick(l0, b0, a0);
    let b1 = pick(l0, a0, b0);
    let l1 = c0 < b1;
    let b2 = pick(l1, c0, b1);
    let c1 = pick(l1, b1, c0);
    let l2 = b2 < a1;
    let a2 = pick(l2, b2, a1);
    let pivot = pick(l2, a1, b2);
    unsafe p[lo] = a2;
    unsafe p[mid] = pivot;
    unsafe p[last] = c1;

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
            let mut k: usize = 0;
            while k < 64 {
                let v = unsafe simd::load_unaligned::<u64, 2>(p + l + k);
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
            let mut k: usize = 0;
            while k < 64 {
                let v = unsafe simd::load_unaligned::<u64, 2>(p + r - 2 - k);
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
            let t = unsafe p[il];
            unsafe p[il] = unsafe p[ir];
            unsafe p[ir] = t;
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
            if i >= j || unsafe p[i] >= pivot {
                break;
            }
            i += 1;
        }
        for _b in 0..256 {
            if j <= i || unsafe p[j - 1] <= pivot {
                break;
            }
            j -= 1;
        }
        if i >= j {
            break;
        }
        j -= 1;
        let t = unsafe p[i];
        unsafe p[i] = unsafe p[j];
        unsafe p[j] = t;
        i += 1;
    }
    return pick(i >= hi, hi - 1, pick(i <= lo, lo + 1, i));
}

// Iterative branchless BlockQuicksort for `n > 4096`, delegating every subrange `<= 4096` to
// 8-bit LSD radix sort and falling back to heapsort on pathological depth.
@noinline
const fn sort_u64_large(p: *mut u64, n: usize) {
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
                sort_u64_upto_4096(unsafe (p + lo), len);
                break;
            }
            if unlikely(dep == 0) {
                heapsort_u64(unsafe (p + lo), len);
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

// Direct ascending sort of `u64` slices without generic `Ord`/`OrdLess` dispatch: branchless small
// sort (`n <= 48`), stack-buffered 8-bit LSD radix sort skipping uniform bytes (`n <= 4096`), and
// iterative branchless BlockQuicksort with heapsort fallback (`n > 4096`).
pub(package) const fn sort_u64_ptr(p: *mut u64, n: usize) {
    if n <= 48 {
        sort_u64_small(p, n);
        return;
    }
    if likely(n <= 4096) {
        sort_u64_upto_4096(p, n);
        return;
    }
    sort_u64_large(p, n);
}

pub(package) const fn sort_u64(v: &mut Vector<u64>) {
    sort_u64_ptr(v.as_mut_ptr(), v.len());
}

// ---- TCB soundness proofs ----------------------------------------------------------------------

// Pure `const fn` counterparts over `Int<B>` for the TCB soundness lemmas below and `Terms::wrap` / `gcd`.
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

const fn val_of_w<const B: usize>(b: u64, w: u16, sg: bool) Int<B>
    ensures |r| !sg ==> r == u64_val_w::<B>(b)
{
    let v = u64_val_w::<B>(b);
    if sg && w > 0 && w <= 64 && (b >> (w - 1) as u64 & 1) != 0 {
        return v - Int::<B>::one().shl(w as usize);
    }
    return v;
}

const fn range_w<const B: usize>(w: u16, sg: bool) (Int<B>, Int<B>) {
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

const fn fold_float_w<const B: usize>(op: u8, w: u16, sg: bool, k: u64, sw: u16, a: Int<B>, b: Int<B>) Option<Int<B>> {
    let fd = k & 0xFFFFFFFF;
    let xa = a.limb(0);
    let xb = b.limb(0);
    let hw = host_fw(w, fd);
    if op == T_ITOF {
        if hw == 0 || a.is_negative() && !(wide_w::<B>(i64::MIN) <= a) || !a.is_negative() && !(a <= u64_val_w::<B>(
            u64::MAX,
        )) {
            return None;
        }
        let neg = a.is_negative();
        return Some(
            if hw == 32 {
                u64_val_w::<B>(pick(neg, (xa as i64) as f32, xa as f32).to_bits())
            } else {
                u64_val_w::<B>(pick(neg, (xa as i64) as f64, xa as f64).to_bits())
            },
        );
    }
    let sf = pick(op == T_FTOI, fd, pick(op == T_FCVT, k >> 32, fd));
    let shw = host_fw(pick(op == T_FTOI || op == T_FCVT, sw, w), sf);
    if shw == 0 {
        return None;
    }
    let fa = pick(shw == 32, f32::from_bits(xa as u32), f64::from_bits(xa));
    if op == T_FTOI {
        let (lo, hi) = range_w::<B>(w, sg);
        let v = if sg {
            wide_w::<B>(fa as i64)
        } else {
            u64_val_w::<B>(fa as u64)
        };
        return Some(pick(v < lo, lo, pick(hi < v, hi, v)));
    }
    if op == T_FCVT {
        if fa.is_nan() || hw == 0 {
            return None;
        }
        return Some(u64_val_w::<B>(pick(hw == 32, (fa as f32).to_bits(), fa.to_bits())));
    }
    if op != T_FADD && op != T_FMUL && op != T_FDIV && op != T_FREM {
        return None;
    }
    if hw == 32 {
        let x = f32::from_bits(xa as u32);
        let y = f32::from_bits(xb as u32);
        let r = if op == T_FADD {
            x + y
        } else if op == T_FMUL {
            x * y
        } else if op == T_FDIV {
            x / y
        } else {
            x % y
        };
        return pick(r.is_nan(), Option::<Int<B>>::None, Some(u64_val_w::<B>(r.to_bits())));
    }
    let x = f64::from_bits(xa);
    let y = f64::from_bits(xb);
    let r = if op == T_FADD {
        x + y
    } else if op == T_FMUL {
        x * y
    } else if op == T_FDIV {
        x / y
    } else {
        x % y
    };
    return pick(r.is_nan(), Option::<Int<B>>::None, Some(u64_val_w::<B>(r.to_bits())));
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

const fn key_of_w<const B: usize>(v: Int<B>, w: u16) Int<B> {
    let sb = Int::<B>::one() << (w - 1) as usize;
    let mg = sb - Int::<B>::one();
    return if (v & sb).is_zero() {
        v | sb
    } else {
        (v ^ mg) & mg
    };
}

lemma int_limit_constants()
    ensures int_limit(NUM_NARROW) == 192
    ensures int_limit(NUM_WIDE) == 512
{}

lemma width_mask_properties(w: u16)
    requires w >= 1 && w <= 64
    ensures width_mask(w) >= 1
    ensures w < 64 ==> width_mask(w) == (1u64 << w as u64) - 1
    ensures w == 64 ==> width_mask(w) == u64::MAX
{
    if w < 64 {
        let p: u64 = 1u64 << w as u64;
        assert p >= 2 by {};
    }
}

lemma width_mask_monotone(w1: u16, w2: u16)
    requires w1 >= 1 && w1 <= w2 && w2 <= 64
    ensures width_mask(w1) <= width_mask(w2)
    decreases w2 - w1
{
    if w1 < w2 {
        width_mask_monotone(w1, w2 - 1);
        if w2 < 64 {
            let p1: u64 = 1u64 << (w2 - 1) as u64;
            let p2: u64 = 1u64 << w2 as u64;
            assert p2 == p1 << 1u64 by {};
            assert p1 <= p2 by {};
        }
    }
}

lemma fsign_bit_pos(w: u16)
    requires w >= 2 && w <= 64
    ensures fsign(w) == 1u64 << (w - 1) as u64
    ensures fsign(w) >= 2
    ensures (fsign(w) & fsign(w) - 1) == 0
{}

lemma host_fw_valid(w: u16, fd: u64)
    ensures host_fw(w, fd) == 0 || host_fw(w, fd) == 32 || host_fw(w, fd) == 64
    ensures host_fw(w, fd) != 0 ==> host_fw(w, fd) == w && (fd & FD_FINITE) == 0
{}

lemma op_classification_disjoint(op: u8)
    requires op <= T_CLZ
    ensures !(unary_op(op) && pooled(op))
    ensures !(commutes(op) && unary_op(op))
    ensures !(commutes(op) && pooled(op))
    ensures exact_op(op) ==> !float_op(op)
    ensures compound(op) ==> exact_op(op)
{}

lemma bits_of_bounded(x: i64, w: u16)
    requires w >= 1 && w <= 64
    ensures bits_of_w::<NUM_NARROW>(wide_w::<NUM_NARROW>(x), w) <= width_mask(w)
{}

lemma range_spec_ordered(w: u16, sg: bool)
    requires w >= 1 && w <= 63
    ensures sg ==> -(1i64 << (w - 1) as i64) < 0 && (1i64 << (w - 1) as i64) - 1 >= 0
    ensures sg ==> -(1i64 << (w - 1) as i64) <= (1i64 << (w - 1) as i64) - 1
    ensures !sg ==> 0u64 <= (1u64 << w as u64) - 1
{
    if sg {
        let h: i64 = 1i64 << (w - 1) as i64;
        assert h >= 1 by {};
    } else {
        let p: u64 = 1u64 << w as u64;
        assert p >= 2 by {};
    }
}

lemma val_of_in_range_widths(b: u64, w: u16, sg: bool)
    requires w == 8 || w == 16 || w == 32
    requires b <= width_mask(w)
    ensures !sg ==> val_of_w::<128>(b, w, false) >= Int::<128>::zero()
    ensures !sg ==> val_of_w::<128>(b, w, false) <= u64_val_w::<128>(width_mask(w))
    ensures sg && w == 8 ==> val_of_w::<128>(b, 8, true) >= Int::<128>::zero() - u64_val_w::<128>(128) && val_of_w::<
        128
    >(b, 8, true) <= u64_val_w::<128>(127)
    ensures sg && w == 16 ==> val_of_w::<128>(b, 16, true) >= Int::<128>::zero() - u64_val_w::<128>(32768) && val_of_w::<
        128
    >(b, 16, true) <= u64_val_w::<128>(32767)
    ensures sg && w == 32 ==> val_of_w::<128>(b, 32, true) >= Int::<128>::zero() - u64_val_w::<128>(2147483648) && val_of_w::<
        128
    >(b, 32, true) <= u64_val_w::<128>(2147483647)
{}

lemma val_of_in_range_64(b: u64, sg: bool)
    ensures !sg ==> val_of_w::<128>(b, 64, false) >= Int::<128>::zero()
    ensures !sg ==> val_of_w::<128>(b, 64, false) <= u64_val_w::<128>(u64::MAX)
    ensures sg ==> (b >> 63 & 1) == 0 ==> val_of_w::<128>(b, 64, true) >= Int::<128>::zero() && val_of_w::<128>(
        b,
        64,
        true,
    ) <= u64_val_w::<128>((1u64 << 63) - 1)
{}

lemma sign_ext_range_general(b: u64, w: u16)
    requires w >= 1 && w <= 63
    requires b <= width_mask(w)
    ensures if (b >> (w - 1) as u64 & 1) != 0 {
        b as int - (1u64 << w as u64) as int
    } else {
        b as int
    } >= (-(1i64 << (w - 1) as i64)) as int
    ensures if (b >> (w - 1) as u64 & 1) != 0 {
        b as int - (1u64 << w as u64) as int
    } else {
        b as int
    } <= (1i64 << (w - 1) as i64) as int - 1
{
    width_mask_properties(w);
    let h: u64 = 1u64 << (w - 1) as u64;
    let p: u64 = 1u64 << w as u64;
    assert p == h * 2 by {};
    if (b >> (w - 1) as u64 & 1) != 0 {
        assert b >= h by {};
    } else {
        assert b < h by {};
    }
}

lemma bits_of_val_of_roundtrip(b: u64, w: u16, sg: bool)
    requires w >= 1 && w <= 64
    requires b <= width_mask(w)
    ensures bits_of_w::<NUM_NARROW>(val_of_w::<NUM_NARROW>(b, w, sg), w) == b
{}

lemma wrap_matches_val_of(v: u64, w: u16, sg: bool)
    requires w >= 1 && w <= 64
    ensures wrap_w::<128>(u64_val_w::<128>(v), w, sg) == val_of_w::<128>(
        bits_of_w::<128>(u64_val_w::<128>(v), w),
        w,
        sg,
    )
{}

lemma wrap_in_range(v: u64, w: u16, sg: bool)
    requires w == 8 || w == 16 || w == 32
    ensures !sg ==> wrap_w::<128>(u64_val_w::<128>(v), w, false) >= Int::<128>::zero()
    ensures !sg ==> wrap_w::<128>(u64_val_w::<128>(v), w, false) <= u64_val_w::<128>(width_mask(w))
    ensures sg && w == 8 ==> wrap_w::<128>(u64_val_w::<128>(v), 8, true) >= Int::<128>::zero() - u64_val_w::<128>(128) && wrap_w::<
        128
    >(u64_val_w::<128>(v), 8, true) <= u64_val_w::<128>(127)
    ensures sg && w == 16 ==> wrap_w::<128>(u64_val_w::<128>(v), 16, true) >= Int::<128>::zero() - u64_val_w::<128>(
        32768,
    ) && wrap_w::<128>(u64_val_w::<128>(v), 16, true) <= u64_val_w::<128>(32767)
    ensures sg && w == 32 ==> wrap_w::<128>(u64_val_w::<128>(v), 32, true) >= Int::<128>::zero() - u64_val_w::<128>(
        2147483648,
    ) && wrap_w::<128>(u64_val_w::<128>(v), 32, true) <= u64_val_w::<128>(2147483647)
{
    let b = bits_of_w::<128>(u64_val_w::<128>(v), w);
    assert b <= width_mask(w) by {};
    val_of_in_range_widths(b, w, sg);
}

lemma wrap_idempotent(v: u64, w: u16, sg: bool)
    requires w >= 1 && w <= 64
    ensures wrap_w::<128>(wrap_w::<128>(u64_val_w::<128>(v), w, sg), w, sg) == wrap_w::<128>(u64_val_w::<128>(v), w, sg)
{
    let b = bits_of_w::<128>(u64_val_w::<128>(v), w);
    assert b <= width_mask(w) by {};
    assert bits_of_w::<128>(val_of_w::<128>(b, w, sg), w) == b by {};
}

lemma fits_in_type_sound(aw: u16, asg: bool, w: u16, sg: bool)
    requires aw >= 2 && aw <= 63 && w >= 2 && w <= 63
    requires fits_in_type(aw, asg, w, sg)
    ensures asg && sg ==> -(1i64 << (w - 1) as i64) <= -(1i64 << (aw - 1) as i64)
    ensures asg && sg ==> (1i64 << (aw - 1) as i64) - 1 <= (1i64 << (w - 1) as i64) - 1
    ensures !asg && !sg ==> (1u64 << aw as u64) - 1 <= (1u64 << w as u64) - 1
    ensures !asg && sg ==> ((1u64 << aw as u64) - 1) as i64 <= (1i64 << (w - 1) as i64) - 1
{
    if asg && sg {
        width_mask_monotone(aw - 1, w - 1);
    } else if !asg && !sg {
        width_mask_monotone(aw, w);
    } else {
        width_mask_monotone(aw, w - 1);
    }
}

lemma fold_float_rejects_soft_fmt(op: u8, w: u16, fd: u64, a: u64, b: u64)
    requires op == T_FADD || op == T_FMUL || op == T_FDIV || op == T_FREM
    requires host_fw(w, fd & 0xFFFFFFFF) == 0
    ensures fold_float_w::<NUM_NARROW>(op, w, false, fd, w, u64_val_w::<NUM_NARROW>(a), u64_val_w::<NUM_NARROW>(b)).is_none()
{}

lemma fold_float_fadd_commutes(a: u64, b: u64, is64: bool)
    ensures fold_float_w::<NUM_NARROW>(
        T_FADD,
        if is64 {
            64
        } else {
            32
        },
        false,
        if is64 {
            FD64
        } else {
            FD32
        },
        if is64 {
            64
        } else {
            32
        },
        u64_val_w::<NUM_NARROW>(a),
        u64_val_w::<NUM_NARROW>(b),
    ) == fold_float_w::<NUM_NARROW>(
        T_FADD,
        if is64 {
            64
        } else {
            32
        },
        false,
        if is64 {
            FD64
        } else {
            FD32
        },
        if is64 {
            64
        } else {
            32
        },
        u64_val_w::<NUM_NARROW>(b),
        u64_val_w::<NUM_NARROW>(a),
    )
{}

lemma fold_float_fmul_commutes(a: u64, b: u64, is64: bool)
    ensures fold_float_w::<NUM_NARROW>(
        T_FMUL,
        if is64 {
            64
        } else {
            32
        },
        false,
        if is64 {
            FD64
        } else {
            FD32
        },
        if is64 {
            64
        } else {
            32
        },
        u64_val_w::<NUM_NARROW>(a),
        u64_val_w::<NUM_NARROW>(b),
    ) == fold_float_w::<NUM_NARROW>(
        T_FMUL,
        if is64 {
            64
        } else {
            32
        },
        false,
        if is64 {
            FD64
        } else {
            FD32
        },
        if is64 {
            64
        } else {
            32
        },
        u64_val_w::<NUM_NARROW>(b),
        u64_val_w::<NUM_NARROW>(a),
    )
{}

lemma fold_fcmp_feq_sym(a: u64, b: u64, w: u16, fd: u64)
    ensures fold_fcmp(T_FEQ, w, fd, a, b) == fold_fcmp(T_FEQ, w, fd, b, a)
{}

lemma fold_fcmp_lt_properties(a: u64, b: u64, w: u16, fd: u64)
    ensures fold_fcmp(T_FLT, w, fd, a, a) != Some(true)
    ensures fold_fcmp(T_FLT, w, fd, a, b) == Some(true) ==> fold_fcmp(T_FLE, w, fd, a, b) == Some(true)
    ensures fold_fcmp(T_FLT, w, fd, a, b) == Some(true) ==> fold_fcmp(T_FLT, w, fd, b, a) != Some(true)
{}

lemma ck_preserves_none()
    ensures ck_w::<NUM_NARROW>(None).is_none()
{}

lemma ck_accepts_u64(v: u64)
    ensures ck_w::<NUM_NARROW>(Some(u64_val_w::<NUM_NARROW>(v))) == Some(u64_val_w::<NUM_NARROW>(v))
{}

lemma ck_rejects_min_narrow(m: Int<NUM_NARROW>)
    requires m.limb(3) == 1u64 << 63
    requires m.limb(0) == 0 && m.limb(1) == 0 && m.limb(2) == 0
    requires m.is_negative()
    ensures ck_w::<NUM_NARROW>(Some(m)).is_none()
{}

lemma fits_u64_of_u64_val(v: u64, x: Int<NUM_NARROW>)
    requires x == u64_val_w::<NUM_NARROW>(v)
    ensures fits_u64_w::<NUM_NARROW>(&x)
{}

lemma key_of_sign_partition_f32(p: u64, n: u64)
    requires p < 1u64 << 31
    requires n >= 1u64 << 31 && n < 1u64 << 32
    ensures key_of_w::<NUM_NARROW>(u64_val_w::<NUM_NARROW>(n), 32) < key_of_w::<NUM_NARROW>(
        u64_val_w::<NUM_NARROW>(p),
        32,
    )
{}

lemma int_mul_nonneg(a: int, b: int)
    requires a >= 0 && b >= 0
    ensures a * b >= 0
    decreases a
{
    if a > 0 {
        int_mul_nonneg(a - 1, b);
    }
}

lemma lin_norm_gcd_sound(c1: int, c2: int, x1: int, x2: int, k: int, g: int)
    requires g > 0
    requires c1 % g == 0 && c2 % g == 0
    requires c1 * x1 + c2 * x2 + k <= 0
    ensures c1 / g * x1 + c2 / g * x2 + if k >= 0 {
        (k + g - 1) / g
    } else {
        k / g
    } <= 0
{
    let q1 = c1 / g;
    let q2 = c2 / g;
    assert c1 == q1 * g by {};
    assert c2 == q2 * g by {};
    assert c1 * x1 == q1 * x1 * g by {};
    assert c2 * x2 == q2 * x2 * g by {};
    let s = q1 * x1 + q2 * x2;
    assert s * g + k <= 0 by {};
    let r = if k >= 0 {
        (k + g - 1) / g
    } else {
        k / g
    };
    assert r * g <= k + g - 1 by {};
    if s + r >= 1 {
        int_mul_nonneg(s + r - 1, g);
        assert (s + r) * g >= g by {};
    }
}

lemma gcd_u64_base_identities(a: u64, b: u64)
    ensures gcd_u64(0, b) == b
    ensures gcd_u64(a, 0) == a
    ensures gcd_u64(a, a) == a
{}

lemma band_nonneg_mask_sound(a: i64, c: i64)
    requires c >= 0
    ensures (a & c) >= 0 && (a & c) <= c
{}

lemma band_u64_mask_sound(a: u64, c: u64)
    ensures (a & c) <= c && (a & c) <= a
{}

lemma bor_u64_mask_sound(a: u64, c: u64)
    ensures (a | c) >= c && (a | c) >= a
{}

lemma shr_u64_const_bound_sound(a: u64, c: u64)
    requires c >= 1 && c < 64
    ensures a >> c <= (1u64 << 64u64 - c) - 1
{}

lemma shr_i64_const_bound_sound(a: i64, c: i64)
    requires c >= 1 && c < 64
    ensures a >> c >= -(1i64 << 63i64 - c)
    ensures a >> c <= (1i64 << 63i64 - c) - 1
{}

lemma div_u64_const_bound_sound(a: u64, c: u64)
    requires c >= 1
    ensures a / c <= u64::MAX / c
{}

lemma neg_div_i64(x: i64, d: i64)
    requires d >= 2
    ensures x / -d == -(x / d)
{
    let xi: int = x as int;
    let di: int = d as int;
    assert xi / -di == -(xi / di) by {};
}

lemma div_i64_const_bound_sound(a: i64, c: i64)
    requires c >= 1 || c <= -2
    ensures c >= 1 ==> i64::MIN / c <= a / c && a / c <= i64::MAX / c
    ensures c <= -2 ==> i64::MAX / c <= a / c && a / c <= i64::MIN / c
{
    if c == i64::MIN {
        assert i64::MAX / c == 0 by {};
        assert i64::MIN / c == 1 by {};
        assert a / c >= 0 && a / c <= 1 by {};
    } else if c <= -2 {
        let d: i64 = -c;
        neg_div_i64(a, d);
        neg_div_i64(i64::MAX, d);
        neg_div_i64(i64::MIN, d);
    }
}

lemma rem_i64_const_bound_sound(a: i64, c: i64)
    requires c >= 1 || c <= -2
    ensures c >= 1 ==> -(c - 1) <= a % c && a % c <= c - 1
    ensures c <= -2 ==> c + 1 <= a % c && a % c <= -(c + 1)
    ensures a >= 0 ==> a % c >= 0
{}

lemma clz_bor_const_sound(a: u64, c: u64)
    requires c != 0
    ensures (a | c).leading_zeros() <= c.leading_zeros()
    ensures (a | c).trailing_zeros() <= c.trailing_zeros()
{}

lemma fold_int_identities(a: int, b: u64)
    ensures a + 0 == a && 0 + a == a && a - 0 == a && a - a == 0
    ensures a * 0 == 0 && 0 * a == 0 && a * 1 == a && 1 * a == a && a * -1 == -a
    ensures --a == a && a / 1 == a && a % 1 == 0
    ensures (b ^ b) == 0 && (b & b) == b && (b | b) == b && ~~b == b
    ensures (b & u64::MAX) == b && (b & 0) == 0 && (b | 0) == b && (b | u64::MAX) == u64::MAX
{}
