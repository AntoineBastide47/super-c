// SmallMap<K, V, const N: usize = 8, A = Global, S = DefaultHash>: a small-size-optimized hash map.
//
// Up to `N` entries live inline inside the struct on the stack with zero heap allocations, scanned linearly
// with a 7-bit hash tag filter. Once `len` would exceed `N`, the entries spill into a single combined heap
// slab `[used (cap + 16) | pad | keys | pad | vals]` probed in 16-byte SIMD control groups with a mirrored
// 16-byte tail, tiered load factor (`3/4` below 64 slots, `7/8` from 64 slots up), and tombstone-free
// backward-shift deletion.
//
// Import with `import std::collections::small_map as *;`.
//
// Thread safety: no internal synchronization; `Send` / `Sync` when `K`, `V`, `A`, and `S` are.

extern "C" {
    fn memset(dst: *mut void, value: i32, n: usize) *mut void;
}

const SMALL_GROUP: usize = 16;

@always_inline
const fn small_tag(h: u64) u8 {
    return (h >> 57) as u8 | 0x80u8;
}

@always_inline
const fn small_fits_load(want: usize, cap: usize) bool {
    if cap < SMALL_GROUP {
        return false;
    }
    if cap < 64 {
        return want * 4 < cap * 3;
    }
    return want * 8 < cap * 7;
}

const fn small_reserve_cap(want: usize) usize {
    if want > usize::MAX / 32 {
        panic("SmallMap: capacity overflow");
    }
    let mut c: usize = SMALL_GROUP;
    while !small_fits_load(want, c) {
        c = c * 2;
    }
    return c;
}

@always_inline
const fn align_up(n: usize, align: usize) usize {
    return n + (align - 1) & ~(align - 1);
}

@always_inline
const fn slab_align<K, V>() usize
    ensures |r| r != 0 && (r & r - 1) == 0 && r >= SMALL_GROUP
{
    let mut a: usize = SMALL_GROUP;
    if alignof(K) > a {
        a = alignof(K);
    }
    if alignof(V) > a {
        a = alignof(V);
    }
    return a;
}

// Compute `(ok, keys_off, vals_off, total_bytes)` for a single combined heap slab of `cap` slots.
const fn slab_layout<K, V>(cap: usize) (bool, usize, usize, usize)
    ensures |r| r.0 ==> cap >= SMALL_GROUP && (cap & cap - 1) == 0 && cap <= ~(0 as usize) / 8 && cap <= isize::MAX as usize - SMALL_GROUP && r.3 <= isize::MAX as usize && cap + SMALL_GROUP <= r.3
{
    let lim = isize::MAX as usize;
    if cap < SMALL_GROUP || (cap & cap - 1) != 0 || cap > ~(0 as usize) / 8 || cap > lim - SMALL_GROUP {
        return false, 0, 0, 0;
    }
    let ctrl_bytes = cap + SMALL_GROUP;
    let ka = if sizeof(K) == 0 {
        1
    } else {
        alignof(K)
    };
    let va = if sizeof(V) == 0 {
        1
    } else {
        alignof(V)
    };
    if sizeof(K) != 0 && cap > lim / sizeof(K) {
        return false, 0, 0, 0;
    }
    let kbytes = cap * sizeof(K);
    if sizeof(V) != 0 && cap > lim / sizeof(V) {
        return false, 0, 0, 0;
    }
    let vbytes = cap * sizeof(V);
    if ctrl_bytes > lim - (ka - 1) {
        return false, 0, 0, 0;
    }
    let keys_off = align_up(ctrl_bytes, ka);
    if keys_off < ctrl_bytes || keys_off > lim - kbytes {
        return false, 0, 0, 0;
    }
    let after_k = keys_off + kbytes;
    if after_k > lim - (va - 1) {
        return false, 0, 0, 0;
    }
    let vals_off = align_up(after_k, va);
    if vals_off < after_k || vals_off > lim - vbytes {
        return false, 0, 0, 0;
    }
    return true, keys_off, vals_off, vals_off + vbytes;
}

// A single combined heap slab holding `[used (cap + 16) | keys | vals]`.
@derive(Copy)
struct SlabPtrs<K, V> {
    used: *mut u8,
    keys: *mut K,
    vals: *mut V,
    total: usize,
}

@always_inline
const fn uninit_ptr<T, const N: usize>(arr: &Uninit<[T; N]>, i: usize) *const T {
    return unsafe ((arr as *const Uninit<[T; N]>) as *const T + i);
}

@always_inline
const fn uninit_mut<T, const N: usize>(arr: &mut Uninit<[T; N]>, i: usize) *mut T {
    return unsafe ((arr as *mut Uninit<[T; N]>) as *mut T + i);
}

@always_inline
fn slab_ptrs<K, V>(base: *mut u8, cap: usize) SlabPtrs<K, V>
    ensures |r| r.used == base && r.total == slab_layout::<K, V>(cap).3
{
    let (_, keys_off, vals_off, total) = slab_layout::<K, V>(cap);
    let keys = if sizeof(K) == 0 {
        dangling::<K>()
    } else {
        (unsafe (base + keys_off)) as *mut K
    };
    let vals = if sizeof(V) == 0 {
        dangling::<V>()
    } else {
        (unsafe (base + vals_off)) as *mut V
    };
    return SlabPtrs::<K, V> { used: base, keys: keys, vals: vals, total: total };
}

fn alloc_slab<K, V, A: Allocator>(a: &mut A, cap: usize) SlabPtrs<K, V>
    panics if !slab_layout::<K, V>(cap).0
    ensures |r| cap >= SMALL_GROUP && (cap & cap - 1) == 0 && slab_layout::<K, V>(cap).0 && r.total == slab_layout::<
        K,
        V
    >(cap).3 && A::owns(r.used, r.total, slab_align::<K, V>())
{
    let (ok, keys_off, vals_off, total) = slab_layout::<K, V>(cap);
    if unlikely(!ok) {
        panic("SmallMap: capacity overflow");
    }
    let base = (unsafe a.alloc(total, slab_align::<K, V>())) as *mut u8;
    let keys = if sizeof(K) == 0 {
        dangling::<K>()
    } else {
        (unsafe (base + keys_off)) as *mut K
    };
    let vals = if sizeof(V) == 0 {
        dangling::<V>()
    } else {
        (unsafe (base + vals_off)) as *mut V
    };
    let p = SlabPtrs::<K, V> { used: base, keys: keys, vals: vals, total: total };
    unsafe memset(p.used, 0, cap + SMALL_GROUP);
    return p;
}

@always_inline
const fn slab_set_used(used: *mut u8, cap: usize, i: usize, b: u8) {
    unsafe used[i] = b;
    if i < SMALL_GROUP {
        unsafe used[cap + i] = b;
    }
}

/// Small-size-optimized hash map from `K` to `V`: stores up to `N` entries inline with zero heap
/// allocations, spilling to a single combined heap slab with 16-byte SIMD probing past `N`.
pub struct SmallMap<K: Hash + Eq, V, const N: usize = 8, A: Allocator = Global, S: BuildHasher = DefaultHash>
    invariant self.cap == 0 && self.slab == null || self.cap >= SMALL_GROUP && (self.cap & self.cap - 1) == 0 && slab_layout::<
        K,
        V
    >(self.cap).0 && A::owns(self.slab, slab_layout::<K, V>(self.cap).3, slab_align::<K, V>())
{
    slab: *mut u8, // null when inline (`cap == 0`), else single combined heap slab
    len: usize,
    cap: usize, // 0 when inline, else power-of-two >= 16
    alloc: A,
    hasher: S,
    inline_tags: [u8; N],
    inline_keys: Uninit<[K; N]>,
    inline_vals: Uninit<[V; N]>,
}

unsafe extend<K: Hash + Eq + Send, V: Send, const N: usize, A: Allocator + Send, S: BuildHasher + Send> SmallMap<
    K,
    V,
    N,
    A,
    S
> as Send {}

unsafe extend<K: Hash + Eq + Sync, V: Sync, const N: usize, A: Allocator + Sync, S: BuildHasher + Sync> SmallMap<
    K,
    V,
    N,
    A,
    S
> as Sync {}

extend<K: Hash + Eq, V, const N: usize, A: Allocator, S: BuildHasher> SmallMap<K, V, N, A, S> {
    /// Empty map backed by an explicit allocator and hash builder; zero heap allocations until `len > N`.
    pub const fn with_hasher_in(alloc: A, hasher: S) SmallMap<K, V, N, A, S> {
        static_assert(N > 0, "SmallMap: inline capacity N must be at least 1");
        return SmallMap::<K, V, N, A, S> {
            slab: null,
            len: 0,
            cap: 0,
            alloc: alloc,
            hasher: hasher,
            inline_tags: [0u8; N],
            inline_keys: Uninit::<[K; N]> { none: 0 },
            inline_vals: Uninit::<[V; N]> { none: 0 },
        };
    }

    /// Number of stored entries.
    @always_inline
    pub const fn len(self: &SmallMap<K, V, N, A, S>) usize {
        return self.len;
    }

    /// True when the map holds no entries.
    @always_inline
    pub const fn is_empty(self: &SmallMap<K, V, N, A, S>) bool {
        return self.len == 0;
    }

    /// True while entries are stored inline on the stack (no heap slab allocated).
    @always_inline
    pub const fn is_inline(self: &SmallMap<K, V, N, A, S>) bool {
        return self.cap == 0;
    }

    /// Entries the current storage can hold without spilling or growing.
    @always_inline
    pub const fn capacity(self: &SmallMap<K, V, N, A, S>) usize {
        if self.cap == 0 {
            return N;
        }
        if self.cap < 64 {
            return (self.cap * 3 - 1) / 4;
        }
        return (self.cap * 7 - 1) / 8;
    }

    @always_inline
    const fn inline_key_ptr(self: &SmallMap<K, V, N, A, S>, i: usize) *const K {
        return unsafe (((&self.inline_keys) as *const Uninit<[K; N]>) as *const K + i);
    }

    @always_inline
    const fn inline_val_ptr(self: &SmallMap<K, V, N, A, S>, i: usize) *const V {
        return unsafe (((&self.inline_vals) as *const Uninit<[V; N]>) as *const V + i);
    }

    @always_inline
    const fn probe_slab(p: SlabPtrs<K, V>, cap: usize, key: &K, hash: u64, tag: u8) usize {
        let mask = cap - 1;
        let mut i = hash as usize & mask;
        let tag_vec = Simd::<u8, 16>::splat(tag);
        let zero_vec = Simd::<u8, 16>::splat(0);
        loop {
            let grp = unsafe load_unaligned::<u8, 16>(p.used + i);
            let mut m = grp.equal(tag_vec).to_bits();
            let empty = grp.equal(zero_vec);
            while m != 0 {
                let off = m.trailing_zeros();
                let idx = i + off & mask;
                if unsafe p.keys[idx] == *key {
                    return idx;
                }
                m = m & m - 1;
            }
            let zb = empty.to_bits();
            if zb != 0 {
                return i + zb.trailing_zeros() & mask;
            }
            i = i + SMALL_GROUP & mask;
        }
    }

    @always_inline
    fn probe_slab_by<Q: Hash + Equivalent<K>>(p: SlabPtrs<K, V>, cap: usize, key: &Q, hash: u64, tag: u8) usize {
        let mask = cap - 1;
        let mut i = hash as usize & mask;
        let tag_vec = Simd::<u8, 16>::splat(tag);
        let zero_vec = Simd::<u8, 16>::splat(0);
        loop {
            let grp = unsafe load_unaligned::<u8, 16>(p.used + i);
            let mut m = grp.equal(tag_vec).to_bits();
            let empty = grp.equal(zero_vec);
            while m != 0 {
                let off = m.trailing_zeros();
                let idx = i + off & mask;
                if key.equivalent(&unsafe p.keys[idx]) {
                    return idx;
                }
                m = m & m - 1;
            }
            let zb = empty.to_bits();
            if zb != 0 {
                return i + zb.trailing_zeros() & mask;
            }
            i = i + SMALL_GROUP & mask;
        }
    }

    @always_inline
    const fn probe_slab_empty(used: *const u8, cap: usize, hash: u64) usize {
        let mask = cap - 1;
        let mut i = hash as usize & mask;
        let zero_vec = Simd::<u8, 16>::splat(0);
        loop {
            let grp = unsafe load_unaligned::<u8, 16>(used + i);
            let zb = grp.equal(zero_vec).to_bits();
            if zb != 0 {
                return i + zb.trailing_zeros() & mask;
            }
            i = i + SMALL_GROUP & mask;
        }
    }

    // Spill inline entries into a single heap slab of `new_cap` slots.
    fn spill(self: &mut SmallMap<K, V, N, A, S>, new_cap: usize) {
        let np = alloc_slab::<K, V, A>(&mut self.alloc, new_cap);
        let n = self.len;
        for i in 0..n {
            let k = unsafe *uninit_ptr(&self.inline_keys, i);
            let v = unsafe *uninit_ptr(&self.inline_vals, i);
            let hash = self.hasher.hash_one(&k);
            let tag = small_tag(hash);
            let j = SmallMap::<K, V, N, A, S>::probe_slab_empty(np.used, new_cap, hash);
            unsafe np.keys[j] = k;
            unsafe np.vals[j] = v;
            slab_set_used(np.used, new_cap, j, tag);
        }
        self.slab = np.used;
        self.cap = new_cap;
    }

    // Rehash the heap slab into a fresh single slab of `new_cap` slots.
    fn grow_slab(self: &mut SmallMap<K, V, N, A, S>, new_cap: usize) {
        let old_cap = self.cap;
        let op = slab_ptrs::<K, V>(self.slab, old_cap);
        let np = alloc_slab::<K, V, A>(&mut self.alloc, new_cap);
        for i in 0..old_cap {
            if unsafe op.used[i] != 0 {
                let k = unsafe op.keys[i];
                let v = unsafe op.vals[i];
                let hash = self.hasher.hash_one(&k);
                let tag = small_tag(hash);
                let j = SmallMap::<K, V, N, A, S>::probe_slab_empty(np.used, new_cap, hash);
                unsafe np.keys[j] = k;
                unsafe np.vals[j] = v;
                slab_set_used(np.used, new_cap, j, tag);
            }
        }
        self.slab = np.used;
        self.cap = new_cap;
        unsafe self.alloc.dealloc(op.used, op.total, slab_align::<K, V>());
    }

    /// Reserve capacity for at least `additional` more entries without further growth.
    pub fn reserve(self: &mut SmallMap<K, V, N, A, S>, additional: usize) {
        if additional > usize::MAX - self.len {
            panic("SmallMap: capacity overflow");
        }
        let want = self.len + additional;
        if self.cap == 0 {
            if want <= N {
                return;
            }
            self.spill(small_reserve_cap(want));
            return;
        }
        if small_fits_load(want, self.cap) {
            return;
        }
        self.grow_slab(small_reserve_cap(want));
    }

    /// Insert or overwrite `key -> value`. On overwrite, the existing key is kept and the duplicate
    /// key and replaced value are freed.
    @always_inline
    pub fn insert(self: &mut SmallMap<K, V, N, A, S>, key: K, value: V) {
        let hash = self.hasher.hash_one(&key);
        let tag = small_tag(hash);
        if self.cap == 0 {
            let n = self.len;
            for i in 0..n {
                if self.inline_tags[i] == tag && unsafe *uninit_ptr(&self.inline_keys, i) == key {
                    let vp = uninit_mut(&mut self.inline_vals, i);
                    unsafe (*vp).free();
                    unsafe *vp = value;
                    return;
                }
            }
            if n < N {
                self.inline_tags[n] = tag;
                unsafe *uninit_mut(&mut self.inline_keys, n) = key;
                unsafe *uninit_mut(&mut self.inline_vals, n) = value;
                self.len = n + 1;
                return;
            }
            self.spill(small_reserve_cap(n + 1));
        } else if unlikely(!small_fits_load(self.len + 1, self.cap)) {
            self.grow_slab(self.cap * 2);
        }
        let p = slab_ptrs::<K, V>(self.slab, self.cap);
        let idx = SmallMap::<K, V, N, A, S>::probe_slab(p, self.cap, &key, hash, tag);
        if unsafe p.used[idx] != 0 {
            unsafe p.vals[idx].free();
            unsafe p.vals[idx] = value;
            return;
        }
        unsafe p.keys[idx] = key;
        unsafe p.vals[idx] = value;
        slab_set_used(p.used, self.cap, idx, tag);
        self.len = self.len + 1;
    }

    /// Borrow the value associated with `key`, or `None`.
    @always_inline
    pub fn get(self: &SmallMap<K, V, N, A, S>, key: &K) Option<&V> {
        let hash = self.hasher.hash_one(key);
        let tag = small_tag(hash);
        if self.cap == 0 {
            for i in 0..self.len {
                if self.inline_tags[i] == tag && unsafe *self.inline_key_ptr(i) == *key {
                    return Some(unsafe &*self.inline_val_ptr(i));
                }
            }
            return None;
        }
        let p = slab_ptrs::<K, V>(self.slab, self.cap);
        let idx = SmallMap::<K, V, N, A, S>::probe_slab(p, self.cap, key, hash, tag);
        if unsafe p.used[idx] != 0 {
            return Some(unsafe &*(p.vals + idx));
        }
        return None;
    }

    /// Borrow the stored key and value associated with `key`, or `None`.
    @always_inline
    pub fn get_key_value(self: &SmallMap<K, V, N, A, S>, key: &K) Option<(&K, &V)> {
        let hash = self.hasher.hash_one(key);
        let tag = small_tag(hash);
        if self.cap == 0 {
            for i in 0..self.len {
                if self.inline_tags[i] == tag && unsafe *self.inline_key_ptr(i) == *key {
                    return Some((unsafe &*self.inline_key_ptr(i), unsafe &*self.inline_val_ptr(i)));
                }
            }
            return None;
        }
        let p = slab_ptrs::<K, V>(self.slab, self.cap);
        let idx = SmallMap::<K, V, N, A, S>::probe_slab(p, self.cap, key, hash, tag);
        if unsafe p.used[idx] != 0 {
            return Some((unsafe &*(p.keys + idx), unsafe &*(p.vals + idx)));
        }
        return None;
    }

    /// Mutably borrow the value associated with `key`, or `None`.
    @always_inline
    pub fn get_mut(self: &mut SmallMap<K, V, N, A, S>, key: &K) Option<&mut V> {
        let hash = self.hasher.hash_one(key);
        let tag = small_tag(hash);
        if self.cap == 0 {
            for i in 0..self.len {
                if self.inline_tags[i] == tag && unsafe *uninit_ptr(&self.inline_keys, i) == *key {
                    return Some(unsafe &mut *uninit_mut(&mut self.inline_vals, i));
                }
            }
            return None;
        }
        let p = slab_ptrs::<K, V>(self.slab, self.cap);
        let idx = SmallMap::<K, V, N, A, S>::probe_slab(p, self.cap, key, hash, tag);
        if unsafe p.used[idx] != 0 {
            return Some(unsafe &mut *(p.vals + idx));
        }
        return None;
    }

    /// True when `key` is present.
    @always_inline
    pub fn contains_key(self: &SmallMap<K, V, N, A, S>, key: &K) bool {
        return self.get(key).is_some();
    }

    /// Borrow the value associated with borrowed key `key` (`Q: Hash + Equivalent<K>`), or `None`.
    @always_inline
    pub fn get_by<Q: Hash + Equivalent<K>>(self: &SmallMap<K, V, N, A, S>, key: &Q) Option<&V> {
        let hash = self.hasher.hash_one(key);
        let tag = small_tag(hash);
        if self.cap == 0 {
            for i in 0..self.len {
                if self.inline_tags[i] == tag && key.equivalent(unsafe &*self.inline_key_ptr(i)) {
                    return Some(unsafe &*self.inline_val_ptr(i));
                }
            }
            return None;
        }
        let p = slab_ptrs::<K, V>(self.slab, self.cap);
        let idx = SmallMap::<K, V, N, A, S>::probe_slab_by(p, self.cap, key, hash, tag);
        if unsafe p.used[idx] != 0 {
            return Some(unsafe &*(p.vals + idx));
        }
        return None;
    }

    /// Borrow the stored key and value matching borrowed key `key` (`Q: Hash + Equivalent<K>`).
    @always_inline
    pub fn get_key_value_by<Q: Hash + Equivalent<K>>(self: &SmallMap<K, V, N, A, S>, key: &Q) Option<(&K, &V)> {
        let hash = self.hasher.hash_one(key);
        let tag = small_tag(hash);
        if self.cap == 0 {
            for i in 0..self.len {
                if self.inline_tags[i] == tag && key.equivalent(unsafe &*self.inline_key_ptr(i)) {
                    return Some((unsafe &*self.inline_key_ptr(i), unsafe &*self.inline_val_ptr(i)));
                }
            }
            return None;
        }
        let p = slab_ptrs::<K, V>(self.slab, self.cap);
        let idx = SmallMap::<K, V, N, A, S>::probe_slab_by(p, self.cap, key, hash, tag);
        if unsafe p.used[idx] != 0 {
            return Some((unsafe &*(p.keys + idx), unsafe &*(p.vals + idx)));
        }
        return None;
    }

    /// Mutably borrow the value matching borrowed key `key` (`Q: Hash + Equivalent<K>`), or `None`.
    @always_inline
    pub fn get_mut_by<Q: Hash + Equivalent<K>>(self: &mut SmallMap<K, V, N, A, S>, key: &Q) Option<&mut V> {
        let hash = self.hasher.hash_one(key);
        let tag = small_tag(hash);
        if self.cap == 0 {
            for i in 0..self.len {
                if self.inline_tags[i] == tag && key.equivalent(unsafe &*uninit_ptr(&self.inline_keys, i)) {
                    return Some(unsafe &mut *uninit_mut(&mut self.inline_vals, i));
                }
            }
            return None;
        }
        let p = slab_ptrs::<K, V>(self.slab, self.cap);
        let idx = SmallMap::<K, V, N, A, S>::probe_slab_by(p, self.cap, key, hash, tag);
        if unsafe p.used[idx] != 0 {
            return Some(unsafe &mut *(p.vals + idx));
        }
        return None;
    }

    /// True when a key matching borrowed key `key` (`Q: Hash + Equivalent<K>`) is present.
    @always_inline
    pub fn contains_key_by<Q: Hash + Equivalent<K>>(self: &SmallMap<K, V, N, A, S>, key: &Q) bool {
        return self.get_by(key).is_some();
    }

    // Remove inline entry at `i` by swapping the last entry into slot `i`.
    const fn remove_inline_at(self: &mut SmallMap<K, V, N, A, S>, i: usize) (K, V) {
        let k = unsafe *uninit_ptr(&self.inline_keys, i);
        let v = unsafe *uninit_ptr(&self.inline_vals, i);
        let last = self.len - 1;
        if i != last {
            self.inline_tags[i] = self.inline_tags[last];
            unsafe *uninit_mut(&mut self.inline_keys, i) = unsafe *uninit_ptr(&self.inline_keys, last);
            unsafe *uninit_mut(&mut self.inline_vals, i) = unsafe *uninit_ptr(&self.inline_vals, last);
        }
        self.len = last;
        return k, v;
    }

    // Tombstone-free backward-shift removal of occupied heap slot `i`.
    fn remove_slab_at(self: &mut SmallMap<K, V, N, A, S>, p: SlabPtrs<K, V>, i: usize) (K, V) {
        let c = self.cap;
        let mask = c - 1;
        let k = unsafe p.keys[i];
        let v = unsafe p.vals[i];
        slab_set_used(p.used, c, i, 0);
        self.len = self.len - 1;
        let mut j = i + 1 & mask;
        for _ in 0..c {
            if unsafe p.used[j] == 0 {
                break;
            }
            let mk = unsafe p.keys[j];
            let mv = unsafe p.vals[j];
            slab_set_used(p.used, c, j, 0);
            let hash = self.hasher.hash_one(&mk);
            let tag = small_tag(hash);
            let r = SmallMap::<K, V, N, A, S>::probe_slab_empty(p.used, c, hash);
            unsafe p.keys[r] = mk;
            unsafe p.vals[r] = mv;
            slab_set_used(p.used, c, r, tag);
            j = j + 1 & mask;
        }
        return k, v;
    }

    /// Remove `key`, returning its stored `(K, V)` pair, or `None`.
    pub fn remove_entry(self: &mut SmallMap<K, V, N, A, S>, key: &K) Option<(K, V)> {
        let hash = self.hasher.hash_one(key);
        let tag = small_tag(hash);
        if self.cap == 0 {
            for i in 0..self.len {
                if self.inline_tags[i] == tag && unsafe *self.inline_key_ptr(i) == *key {
                    return Some(self.remove_inline_at(i));
                }
            }
            return None;
        }
        let p = slab_ptrs::<K, V>(self.slab, self.cap);
        let idx = SmallMap::<K, V, N, A, S>::probe_slab(p, self.cap, key, hash, tag);
        if unsafe p.used[idx] == 0 {
            return None;
        }
        return Some(self.remove_slab_at(p, idx));
    }

    /// Remove `key`, returning its value (`None` if absent); the stored key is freed.
    pub fn remove(self: &mut SmallMap<K, V, N, A, S>, key: &K) Option<V> {
        return switch self.remove_entry(key) {
            Some((_, v)) => Some(v),
            None => None,
        };
    }

    /// Remove the entry matching borrowed key `key` (`Q: Hash + Equivalent<K>`), returning `(K, V)`.
    pub fn remove_entry_by<Q: Hash + Equivalent<K>>(self: &mut SmallMap<K, V, N, A, S>, key: &Q) Option<(K, V)> {
        let hash = self.hasher.hash_one(key);
        let tag = small_tag(hash);
        if self.cap == 0 {
            for i in 0..self.len {
                if self.inline_tags[i] == tag && key.equivalent(unsafe &*self.inline_key_ptr(i)) {
                    return Some(self.remove_inline_at(i));
                }
            }
            return None;
        }
        let p = slab_ptrs::<K, V>(self.slab, self.cap);
        let idx = SmallMap::<K, V, N, A, S>::probe_slab_by(p, self.cap, key, hash, tag);
        if unsafe p.used[idx] == 0 {
            return None;
        }
        return Some(self.remove_slab_at(p, idx));
    }

    /// Remove the entry matching borrowed key `key` (`Q: Hash + Equivalent<K>`), returning its value.
    pub fn remove_by<Q: Hash + Equivalent<K>>(self: &mut SmallMap<K, V, N, A, S>, key: &Q) Option<V> {
        return switch self.remove_entry_by(key) {
            Some((_, v)) => Some(v),
            None => None,
        };
    }

    // Drop every live entry without deallocating any heap slab.
    fn drop_entries(self: &mut SmallMap<K, V, N, A, S>) {
        if self.cap == 0 {
            let n = self.len;
            self.len = 0;
            for i in 0..n {
                unsafe (*uninit_mut(&mut self.inline_keys, i)).free();
                unsafe (*uninit_mut(&mut self.inline_vals, i)).free();
            }
            return;
        }
        let p = slab_ptrs::<K, V>(self.slab, self.cap);
        let mut left = self.len;
        self.len = 0;
        for i in 0..self.cap {
            if left == 0 {
                break;
            }
            if unsafe p.used[i] != 0 {
                unsafe p.keys[i].free();
                unsafe p.vals[i].free();
                left -= 1;
            }
        }
    }

    /// Remove every entry while keeping the current storage (inline or heap slab).
    pub fn clear(self: &mut SmallMap<K, V, N, A, S>) {
        self.drop_entries();
        if self.cap > 0 {
            unsafe memset(self.slab, 0, self.cap + SMALL_GROUP);
        }
    }

    /// Iterator over `(&K, &V)` pairs.
    pub const fn iter<'a>(self: &'a SmallMap<K, V, N, A, S>) SmallMapIter<'a, K, V, N, A, S> {
        return SmallMapIter::<'a, K, V, N, A, S> { map: self, idx: 0, left: self.len };
    }
}

extend<K: Hash + Eq, V, const N: usize, A: Allocator, S: BuildHasher + Default> SmallMap<K, V, N, A, S> {
    /// Empty map backed by an explicit allocator and default hash builder.
    pub fn new_in(alloc: A) SmallMap<K, V, N, A, S> {
        return SmallMap::<K, V, N, A, S>::with_hasher_in(alloc, S::default());
    }
}

extend<K: Hash + Eq, V, const N: usize, A: Allocator + Default, S: BuildHasher> SmallMap<K, V, N, A, S> {
    /// Empty map using the default allocator and an explicit hash builder.
    pub fn with_hasher(hasher: S) SmallMap<K, V, N, A, S> {
        return SmallMap::<K, V, N, A, S>::with_hasher_in(A::default(), hasher);
    }
}

extend<K: Hash + Eq, V, const N: usize, A: Allocator + Default, S: BuildHasher + Default> SmallMap<K, V, N, A, S> {
    /// Empty map: zero heap allocations until `len > N`.
    pub fn new() SmallMap<K, V, N, A, S> {
        return SmallMap::<K, V, N, A, S>::with_hasher_in(A::default(), S::default());
    }
}

extend<K: Hash + Eq, V, const N: usize, A: Allocator, S: BuildHasher> SmallMap<K, V, N, A, S> as Free {
    pub fn free(self: &mut SmallMap<K, V, N, A, S>) {
        self.drop_entries();
        if self.cap > 0 {
            let p = slab_ptrs::<K, V>(self.slab, self.cap);
            self.slab = null;
            self.cap = 0;
            unsafe self.alloc.dealloc(p.used, p.total, slab_align::<K, V>());
        }
    }
}

extend<K: Hash + Eq, V, const N: usize, A: Allocator + Default, S: BuildHasher + Default> SmallMap<K, V, N, A, S> as Default {
    pub fn default() SmallMap<K, V, N, A, S> {
        return SmallMap::<K, V, N, A, S>::new();
    }
}

/// Shared iterator over `(&'a K, &'a V)` pairs of a `SmallMap`.
pub struct SmallMapIter<'a, K: Hash + Eq, V, const N: usize = 8, A: Allocator = Global, S: BuildHasher = DefaultHash> {
    map: &'a SmallMap<K, V, N, A, S>,
    idx: usize,
    left: usize,
}

extend<'a, K: Hash + Eq, V, const N: usize, A: Allocator, S: BuildHasher> SmallMapIter<'a, K, V, N, A, S> as Iterator<
    (&'a K, &'a V)
> {
    pub fn next(self: &mut SmallMapIter<'a, K, V, N, A, S>) Option<(&'a K, &'a V)> {
        if self.map.cap == 0 {
            if self.idx >= self.map.len {
                return None;
            }
            let i = self.idx;
            self.idx = i + 1;
            if self.left > 0 {
                self.left = self.left - 1;
            }
            return Some((unsafe &*self.map.inline_key_ptr(i), unsafe &*self.map.inline_val_ptr(i)));
        }
        let p = slab_ptrs::<K, V>(self.map.slab, self.map.cap);
        let cap = self.map.cap;
        let zero = Simd::<u8, 16>::splat(0);
        while self.idx < cap && cap - self.idx >= SMALL_GROUP {
            let grp = unsafe load_unaligned::<u8, 16>(p.used + self.idx);
            let nz = grp.not_equal(zero).to_bits();
            if nz != 0 {
                let i = self.idx + nz.trailing_zeros();
                self.idx = i + 1;
                if self.left > 0 {
                    self.left = self.left - 1;
                }
                return Some((unsafe &*(p.keys + i), unsafe &*(p.vals + i)));
            }
            self.idx = self.idx + SMALL_GROUP;
        }
        while self.idx < cap {
            let i = self.idx;
            self.idx = i + 1;
            if unsafe p.used[i] != 0 {
                if self.left > 0 {
                    self.left = self.left - 1;
                }
                return Some((unsafe &*(p.keys + i), unsafe &*(p.vals + i)));
            }
        }
        return None;
    }

    pub fn size_hint(self: &SmallMapIter<'a, K, V, N, A, S>) (usize, Option<usize>) {
        return self.left, Some(self.left);
    }
}
