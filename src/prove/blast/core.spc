// Bit-blaster gate table, CNF, Blaster state, and core BV circuit primitives.
import prove::terms as *;
import std::simd;

pub(package) const L_TRUE: u32 = 0;
pub(package) const L_FALSE: u32 = 1;
pub(package) const BLIT_FIXED: u64 = u64::MAX;

/// Theory literal selector bits packed into `tlit(t, sel, pos) = t << 3 | sel << 1 | pos`.
/// For integer `a == b`/`a != b`, `SEL_LT` denotes `a < b` and `SEL_GT` denotes `b < a`.
pub(package) const SEL_ATOM: u64 = 0;
pub(package) const SEL_LT: u64 = 1;
pub(package) const SEL_GT: u64 = 2;

pub(package) const fn tlit(t: u32, sel: u64, pos: bool) u64 {
    return t as u64 << 3 | sel << 1 | pos as u64;
}

pub(module) const KB: u32 = 0xFFFF;
pub(module) const NAT_MAX: u32 = 1024;
pub(module) const CNF_MAX: usize = 1 << 21;
pub(module) const WORK_MAX: u32 = 1 << 20;

pub(module) const GATE_AND: u8 = 0;
pub(module) const GATE_XOR: u8 = 1;
pub(module) const GATE_MUX: u8 = 2;
const GATE_MAJ: u8 = 3;

pub(module) const SIM_MAX_VARS: u32 = 65536;
pub(module) const SIM_MAX_LITS: usize = 262144;
const SIM_F32_A: [u64; 4] = [0x3F800000, 0x40000000, 0x3F000000, 0xBF800000];
const SIM_F32_B: [u64; 4] = [0x00000000, 0x3F000000, 0x40400000, 0xC0000000];
const SIM_F64_A: [u64; 4] = [0x3FF0000000000000, 0x4000000000000000, 0x3FE0000000000000, 0xBFF0000000000000];
const SIM_F64_B: [u64; 4] = [0x0000000000000000, 0x3FE0000000000000, 0x4008000000000000, 0xC000000000000000];
const SIM_LANE_MAX: usize = 2;
const SIM_LANE_SMAX: usize = 7;
const SIM_LANE_SMAX_SUB: usize = 9;
const SIM_LANE_ALT_BOUND: usize = 15;

// 16-byte gate record (`out_op` packs 2-bit `op` in bits 30..31 and output var `v >> 1` in bits 0..29).
pub(module) struct Gate {
    pub(module) out_op: u32,
    pub(module) a: u32,
    pub(module) b: u32,
    pub(module) c: u32,
}

@always_inline
const fn make_gate(v: u32, a: u32, b: u32, c: u32, op: u8) Gate {
    return Gate { out_op: v >> 1 | op as u32 << 30, a: a, b: b, c: c };
}

// Entry in `GateTable`: caches a structural-hashing gate key (`op | inputs`) to its
// Tseitin output literal `val` when `stamp == GateTable.now` (untrusted bit-blaster).
@derive(Copy, Default)
pub(module) struct GateSlot {
    key: u64,
    val: u32, // Tseitin literal (`var << 1 | neg`)
    stamp: u32, // generation epoch for O(1) table clear
}

// Open-addressed hash table memoizing structural Tseitin gates (AND/XOR/MUX/atoms)
// across a single bit-blasting pass; generation `now` enables O(1) clears without zeroing `buf`.
pub(module) struct GateTable {
    pub(module) cap: usize,
    pub(module) len: usize,
    pub(module) now: u32, // active generation; wrap-around zeroes all stamps
    pub(module) shift: u32, // Fibonacci-hash right shift (`64 - log2(cap)`)
    pub(module) buf: Vector<GateSlot>,
}

extend GateTable {
    pub(module) fn new() GateTable {
        return GateTable { cap: 0, len: 0, now: 1, shift: 64, buf: Vector::<GateSlot>::new() };
    }

    const fn clear(self: &mut Self) {
        self.len = 0;
        if self.cap == 0 {
            return;
        }
        self.now = self.now.wrapping_add(1);
        if unlikely(self.now == 0) {
            let sp = self.buf.as_mut_slice();
            for i in 0..self.cap {
                sp[i].stamp = 0;
            }
            self.now = 1;
        }
    }

    pub(module) fn shrink(self: &mut Self, max_cap: usize, va_cap: usize) {
        let old_len = self.len;
        self.len = 0;
        if self.cap > max_cap {
            let cap_bytes = self.buf.capacity() * sizeof(GateSlot);
            if cap_bytes > va_cap {
                self.buf = Vector::<GateSlot>::new();
                self.cap = 0;
                self.now = 1;
                self.shift = 64;
                return;
            }
            // Physical tail decommit keeps `cap` intact: `MADV_FREE_REUSABLE` leaves either stale
            // `stamp < self.now` or zeroed `stamp == 0 != self.now`, preserving logical emptiness.
            self.clear();
            let used_bytes = self.cap * sizeof(GateSlot);
            let keep: usize = pick(max_cap <= 8192, 65536, 262144);
            let min_dirty: usize = pick(max_cap <= 8192, 1024, 4096);
            if old_len > min_dirty && used_bytes > keep {
                let dirty_end = (used_bytes + 65535 & ~65535usize).min(cap_bytes);
                Global::decommit_tail(self.buf.as_mut_ptr(), keep, dirty_end);
            }
            return;
        }
        self.clear();
    }

    @always_inline
    const fn slot_of(k: u64, shift: u32) usize {
        return ((k ^ k >> 32).wrapping_mul(0x9E3779B97F4A7C15u64) >> shift as u64) as usize;
    }

    @always_inline
    pub(module) const fn get(self: &Self, k: &u64) Option<&u32> {
        let sp = self.buf.as_slice();
        let cap = sp.len();
        if unlikely(cap == 0) {
            return None;
        }
        if unlikely(self.len == 0) {
            return None;
        }
        let mask = cap.wrapping_sub(1);
        let key = *k;
        let now = self.now;
        let mut i = GateTable::slot_of(key, self.shift);
        for _ in 0..cap {
            let idx = i & mask;
            let s = sp[idx];
            if s.stamp != now {
                return None;
            }
            if s.key == key {
                return Some(&self.buf.at(idx).val);
            }
            i = i.wrapping_add(1);
        }
        return None;
    }

    @always_inline
    pub(module) const fn contains_key(self: &Self, k: &u64) bool {
        return self.get(k).is_some();
    }

    @noinline
    pub(module) fn grow(self: &mut Self) {
        let old_cap = self.cap;
        let new_cap = if old_cap == 0 {
            256usize
        } else {
            old_cap * 2
        };
        let new_shift = if old_cap == 0 {
            56u32
        } else {
            self.shift - 1
        };
        let mut nbuf = Vector::<GateSlot>::with_capacity(new_cap);
        nbuf.resize_default(new_cap);
        let nsp = nbuf.as_mut_slice();
        let ncap = nsp.len();
        if unlikely(ncap == 0) {
            return;
        }
        let mask = ncap.wrapping_sub(1);
        let osp = self.buf.as_slice();
        let ocap = old_cap.min(osp.len());
        let now = self.now;
        for j in 0..ocap {
            let s = osp[j];
            if s.stamp != now {
                continue;
            }
            let mut i = GateTable::slot_of(s.key, new_shift);
            for _ in 0..ncap {
                let idx = i & mask;
                if nsp[idx].stamp == 0 {
                    nsp[idx] = GateSlot { key: s.key, val: s.val, stamp: 1 };
                    break;
                }
                i = i.wrapping_add(1);
            }
        }
        self.buf = nbuf;
        self.cap = new_cap;
        self.shift = new_shift;
        self.now = 1;
    }

    @always_inline
    pub(module) fn probe_or_slot(self: &mut Self, key: u64) (bool, u32) {
        if unlikely(self.len >= self.cap >> 1) {
            self.grow();
        }
        let now = self.now;
        let sp = self.buf.as_slice();
        let cap = sp.len();
        if unlikely(cap == 0) {
            return (false, 0);
        }
        let mask = cap.wrapping_sub(1);
        let mut i = GateTable::slot_of(key, self.shift);
        for _ in 0..cap {
            let idx = i & mask;
            let s = sp[idx];
            if s.stamp != now {
                return (false, idx as u32);
            }
            if s.key == key {
                return (true, s.val);
            }
            i = i.wrapping_add(1);
        }
        return (false, 0);
    }

    @always_inline
    pub(module) const fn put_at(self: &mut Self, slot: u32, key: u64, val: u32) {
        let sp = self.buf.as_mut_slice();
        let si = slot as usize;
        if likely(si < sp.len()) {
            sp[si] = GateSlot { key: key, val: val, stamp: self.now };
        }
        self.len = self.len.wrapping_add(1);
    }

    @always_inline
    pub(module) fn insert(self: &mut Self, k: u64, v: u32) {
        if unlikely(self.len >= self.cap >> 1) {
            self.grow();
        }
        let now = self.now;
        let sp = self.buf.as_mut_slice();
        let cap = sp.len();
        if unlikely(cap == 0) {
            return;
        }
        let mask = cap.wrapping_sub(1);
        let mut i = GateTable::slot_of(k, self.shift);
        for _ in 0..cap {
            let idx = i & mask;
            let s = sp[idx];
            if s.stamp != now {
                sp[idx] = GateSlot { key: k, val: v, stamp: now };
                self.len = self.len.wrapping_add(1);
                return;
            }
            if s.key == k {
                sp[idx].val = v;
                return;
            }
            i = i.wrapping_add(1);
        }
    }
}

/// Flat clause-arena CNF emitted by the untrusted `Blaster` for `Sat` (non-TCB).
/// Clauses are packed contiguously in `lits` with cumulative exclusive end offsets in `ends`;
/// `units` holds packed `(lit, reason_tag)` unit assertions accumulated during Tseitin encoding.
pub(package) struct Cnf {
    pub(package) nv: u32, // 1-based variable count (`var 0` is reserved constant `L_TRUE`/`L_FALSE`)
    pub(module) lits: Vector<u32>,
    ends: Vector<u32>,
    pub(package) lits_len: usize,
    pub(package) ends_len: usize,
    pub(package) pool_words: usize, // estimated `Sat` clause-pool footprint in u32 words
    lits_cap: usize,
    ends_cap: usize,
    pub(package) units: Vector<u64>,
}

extend Cnf {
    @always_inline
    pub(package) const fn lits_slice(self: &Self) []u32 {
        return self.lits.as_slice();
    }

    @always_inline
    pub(package) const fn ends_slice(self: &Self) []u32 {
        return self.ends.as_slice();
    }

    pub(package) const fn empty() Cnf {
        return Cnf {
            nv: 0,
            lits: Vector::<u32>::new(),
            ends: Vector::<u32>::new(),
            lits_len: 0,
            ends_len: 0,
            pool_words: 0,
            lits_cap: 0,
            ends_cap: 0,
            units: Vector::<u64>::new(),
        };
    }

    pub(package) fn new() Cnf {
        let mut c = Cnf::empty();
        c.clear();
        return c;
    }

    @noinline
    fn grow_lits(self: &mut Self, extra: usize) {
        let need = self.lits_len + extra;
        let cap = self.lits.capacity();
        let mut nc = self.lits_cap * 2;
        if nc < 2048 {
            nc = 2048;
        }
        if nc < need {
            nc = need;
        }
        let soft_max = CNF_MAX + 65536;
        if need <= soft_max && nc > soft_max {
            nc = soft_max;
        }
        if need > cap {
            let mut alloc = cap * 2;
            if alloc < nc {
                alloc = nc;
            }
            if need <= soft_max && alloc > soft_max {
                alloc = soft_max;
            }
            self.lits.reserve_exact(alloc - self.lits.len());
        } else if nc > cap {
            nc = cap;
        }
        vec_grow_zero_u32(&mut self.lits, nc);
        self.lits_cap = nc;
    }

    @noinline
    fn grow_ends(self: &mut Self, extra: usize) {
        let need = self.ends_len + extra;
        let cap = self.ends.capacity();
        let mut nc = self.ends_cap * 2;
        if nc < 512 {
            nc = 512;
        }
        if nc < need {
            nc = need;
        }
        let soft_max = (CNF_MAX >> 1) + 16384;
        if need <= soft_max && nc > soft_max {
            nc = soft_max;
        }
        if need > cap {
            let mut alloc = cap * 2;
            if alloc < nc {
                alloc = nc;
            }
            if need <= soft_max && alloc > soft_max {
                alloc = soft_max;
            }
            self.ends.reserve_exact(alloc - self.ends.len());
        } else if nc > cap {
            nc = cap;
        }
        vec_grow_zero_u32(&mut self.ends, nc);
        self.ends_cap = nc;
    }

    pub(package) fn clear(self: &mut Self) {
        self.nv = 1;
        self.lits_len = 0;
        self.ends_len = 0;
        self.pool_words = 0;
        self.units.clear_copy();
        if self.lits_cap == 0 {
            self.grow_lits(1);
        }
        if self.ends_cap == 0 {
            self.grow_ends(1);
        }
        self.lits[0] = L_TRUE;
        self.lits_len = 1;
        self.ends[0] = 1;
        self.ends_len = 1;
    }

    pub(package) fn shrink(self: &mut Self, tight: bool) {
        self.shrink_with(tight, 1572864, 786432, 65536);
    }

    /// Releases oversized `Cnf` buffers down to `64 KiB` for per-worker `Kernel` instances.
    pub(package) fn shrink_small(self: &mut Self) {
        self.shrink_with(true, 65536, 65536, 65536);
    }

    fn shrink_with(self: &mut Self, tight: bool, va_lits: usize, va_ends: usize, va_units: usize) {
        let keep_bytes: usize = pick(tight, 32768, 65536);
        let keep_u32 = keep_bytes / sizeof(u32);
        if self.lits.capacity() * sizeof(u32) > va_lits {
            vec_decommit_keep(&mut self.lits, keep_bytes, va_lits);
        } else {
            vec_decommit_trunc(&mut self.lits, self.lits.len().min(keep_u32), keep_bytes, va_lits);
        }
        self.lits_cap = self.lits.len();
        self.lits_len = 0;
        if self.ends.capacity() * sizeof(u32) > va_ends {
            vec_decommit_keep(&mut self.ends, keep_bytes, va_ends);
        } else {
            vec_decommit_trunc(&mut self.ends, self.ends.len().min(keep_u32), keep_bytes, va_ends);
        }
        self.ends_cap = self.ends.len();
        self.ends_len = 0;
        vec_decommit_keep(&mut self.units, keep_bytes, va_units);
    }

    @always_inline
    pub(package) fn push_lit(self: &mut Self, l: u32) {
        let n = self.lits_len;
        if unlikely(n == self.lits_cap) {
            self.grow_lits(1);
        }
        self.lits[n] = l;
        self.lits_len = n + 1;
    }

    @always_inline
    pub(package) fn end(self: &mut Self) {
        let en = self.ends_len;
        if unlikely(en == self.ends_cap) {
            self.grow_ends(1);
        }
        let prev = if en == 0 {
            0u32
        } else {
            self.ends[en - 1]
        };
        let clen = self.lits_len - prev as usize;
        if clen == 1 {
            self.units.push(en as u64 << 32 | self.lits[prev as usize] as u64);
        } else if clen >= 3 {
            self.pool_words += clen + 3;
        }
        self.ends[en] = self.lits_len as u32;
        self.ends_len = en + 1;
    }

    @always_inline
    pub(package) fn push_unit(self: &mut Self, l: u32) {
        let n = self.lits_len;
        if unlikely(n == self.lits_cap) {
            self.grow_lits(1);
        }
        self.lits[n] = l;
        let n1 = n + 1;
        self.lits_len = n1;
        let en = self.ends_len;
        if unlikely(en == self.ends_cap) {
            self.grow_ends(1);
        }
        self.units.push(en as u64 << 32 | l as u64);
        self.ends[en] = n1 as u32;
        self.ends_len = en + 1;
    }

    @always_inline
    pub(package) fn push_binary(self: &mut Self, a: u32, b: u32) {
        let n = self.lits_len;
        if unlikely(n + 2 > self.lits_cap) {
            self.grow_lits(2);
        }
        let lp = self.lits.index_range_mut(n..n + 2);
        lp[0] = a;
        lp[1] = b;
        let n2 = n + 2;
        self.lits_len = n2;
        let en = self.ends_len;
        if unlikely(en == self.ends_cap) {
            self.grow_ends(1);
        }
        self.ends[en] = n2 as u32;
        self.ends_len = en + 1;
    }

    @always_inline
    pub(package) fn push_clause(self: &mut Self, a: u32, b: u32, c: u32) {
        let mut n = self.lits_len;
        if unlikely(n + 3 > self.lits_cap) {
            self.grow_lits(3);
        }
        let lp = self.lits.index_range_mut(n..n + 3);
        lp[0] = a;
        lp[1] = b;
        n += 2;
        if c != NONE {
            lp[2] = c;
            n += 1;
            self.pool_words += 6;
        }
        self.lits_len = n;
        let en = self.ends_len;
        if unlikely(en == self.ends_cap) {
            self.grow_ends(1);
        }
        self.ends[en] = n as u32;
        self.ends_len = en + 1;
    }

    pub(package) fn extend_clause(self: &mut Self, src: &Vector<u32>) {
        let k = src.len();
        let n = self.lits_len;
        if unlikely(n + k > self.lits_cap) {
            self.grow_lits(k);
        }
        let sp = src.as_slice();
        let lp = self.lits.index_range_mut(n..n + k);
        for j in 0..k {
            lp[j] = sp[j];
        }
        self.lits_len = n + k;
        self.end();
    }

    @always_inline
    fn push_and2(self: &mut Self, v: u32, a: u32, b: u32) {
        let n = self.lits_len;
        if unlikely(n + 7 > self.lits_cap) {
            self.grow_lits(7);
        }
        let en = self.ends_len;
        if unlikely(en + 3 > self.ends_cap) {
            self.grow_ends(3);
        }
        if likely(
            n <= self.lits.len() && self.lits.len() - n >= 7 && en <= self.ends.len() && self.ends.len() - en >= 3,
        ) {
            let lp = self.lits.index_range_mut(n..n + 7);
            let ep = self.ends.index_range_mut(en..en + 3);
            let vn = v ^ 1;
            lp[0] = vn;
            lp[1] = a;
            lp[2] = vn;
            lp[3] = b;
            lp[4] = v;
            lp[5] = a ^ 1;
            lp[6] = b ^ 1;
            ep[0] = (n + 2) as u32;
            ep[1] = (n + 4) as u32;
            ep[2] = (n + 7) as u32;
        }
        self.lits_len = n + 7;
        self.ends_len = en + 3;
        self.pool_words += 6;
    }

    @always_inline
    fn push_xor2(self: &mut Self, v: u32, a: u32, b: u32) {
        let n = self.lits_len;
        if unlikely(n + 12 > self.lits_cap) {
            self.grow_lits(12);
        }
        let en = self.ends_len;
        if unlikely(en + 4 > self.ends_cap) {
            self.grow_ends(4);
        }
        if likely(
            n <= self.lits.len() && self.lits.len() - n >= 12 && en <= self.ends.len() && self.ends.len() - en >= 4,
        ) {
            let lp = self.lits.index_range_mut(n..n + 12);
            let ep = self.ends.index_range_mut(en..en + 4);
            let vn = v ^ 1;
            let an = a ^ 1;
            let bn = b ^ 1;
            lp[0] = vn;
            lp[1] = a;
            lp[2] = b;
            lp[3] = vn;
            lp[4] = an;
            lp[5] = bn;
            lp[6] = v;
            lp[7] = an;
            lp[8] = b;
            lp[9] = v;
            lp[10] = a;
            lp[11] = bn;
            ep[0] = (n + 3) as u32;
            ep[1] = (n + 6) as u32;
            ep[2] = (n + 9) as u32;
            ep[3] = (n + 12) as u32;
        }
        self.lits_len = n + 12;
        self.ends_len = en + 4;
        self.pool_words += 24;
    }

    @always_inline
    fn push_mux(self: &mut Self, s: u32, t: u32, e: u32, v: u32) {
        let n = self.lits_len;
        if unlikely(n + 18 > self.lits_cap) {
            self.grow_lits(18);
        }
        let en = self.ends_len;
        if unlikely(en + 6 > self.ends_cap) {
            self.grow_ends(6);
        }
        if likely(
            n <= self.lits.len() && self.lits.len() - n >= 18 && en <= self.ends.len() && self.ends.len() - en >= 6,
        ) {
            let lp = self.lits.index_range_mut(n..n + 18);
            let ep = self.ends.index_range_mut(en..en + 6);
            let sn = s ^ 1;
            let tn = t ^ 1;
            let en1 = e ^ 1;
            let vn = v ^ 1;
            lp[0] = sn;
            lp[1] = tn;
            lp[2] = v;
            lp[3] = sn;
            lp[4] = t;
            lp[5] = vn;
            lp[6] = s;
            lp[7] = en1;
            lp[8] = v;
            lp[9] = s;
            lp[10] = e;
            lp[11] = vn;
            lp[12] = tn;
            lp[13] = en1;
            lp[14] = v;
            lp[15] = t;
            lp[16] = e;
            lp[17] = vn;
            ep[0] = (n + 3) as u32;
            ep[1] = (n + 6) as u32;
            ep[2] = (n + 9) as u32;
            ep[3] = (n + 12) as u32;
            ep[4] = (n + 15) as u32;
            ep[5] = (n + 18) as u32;
        }
        self.lits_len = n + 18;
        self.ends_len = en + 6;
        self.pool_words += 36;
    }

    @always_inline
    fn push_maj(self: &mut Self, a: u32, b: u32, c: u32, v: u32) {
        let n = self.lits_len;
        if unlikely(n + 18 > self.lits_cap) {
            self.grow_lits(18);
        }
        let en = self.ends_len;
        if unlikely(en + 6 > self.ends_cap) {
            self.grow_ends(6);
        }
        if likely(
            n <= self.lits.len() && self.lits.len() - n >= 18 && en <= self.ends.len() && self.ends.len() - en >= 6,
        ) {
            let lp = self.lits.index_range_mut(n..n + 18);
            let ep = self.ends.index_range_mut(en..en + 6);
            let an = a ^ 1;
            let bn = b ^ 1;
            let cn = c ^ 1;
            let vn = v ^ 1;
            lp[0] = an;
            lp[1] = bn;
            lp[2] = v;
            lp[3] = an;
            lp[4] = cn;
            lp[5] = v;
            lp[6] = bn;
            lp[7] = cn;
            lp[8] = v;
            lp[9] = a;
            lp[10] = b;
            lp[11] = vn;
            lp[12] = a;
            lp[13] = c;
            lp[14] = vn;
            lp[15] = b;
            lp[16] = c;
            lp[17] = vn;
            ep[0] = (n + 3) as u32;
            ep[1] = (n + 6) as u32;
            ep[2] = (n + 9) as u32;
            ep[3] = (n + 12) as u32;
            ep[4] = (n + 15) as u32;
            ep[5] = (n + 18) as u32;
        }
        self.lits_len = n + 18;
        self.ends_len = en + 6;
        self.pool_words += 36;
    }

    pub(package) const fn pop_unit(self: &mut Self) {
        if self.lits_len > 0 {
            self.lits_len -= 1;
        }
        if self.ends_len > 0 {
            self.ends_len -= 1;
        }
        while self.units.len() > 0 && (self.units[self.units.len() - 1] >> 32) as usize >= self.ends_len {
            self.units.truncate(self.units.len() - 1);
        }
    }
}

/// CEGAR abstraction record for a nonlinear bit-vector op (`T_MUL`/`T_DIV`/`T_REM`) replaced
/// by fresh unconstrained bits starting at `vecs[start..start+kk]` until refined on a spurious model.
@derive(Copy)
pub(package) struct AbstEntry {
    pub(package) t: u32, // term ID in `Terms`
    pub(package) kk: u32, // blasted bit width
    pub(package) start: u32, // offset in `Blaster.vecs` holding the abstracted bit-vector
    pub(package) refined: bool, // true once exact circuit constraints were asserted
}

/// Circuit and CNF builder for skeleton and bit-blasting modes.
/// `dag` records gates in topological order for `simulate`; `abst` tracks CEGAR-abstracted nonlinear ops;
/// `blit_span` maps each asserted theory literal to its 1-based CNF clause range or `BLIT_FIXED` for UNSAT cores.
pub(package) struct Blaster {
    pub(package) cnf: Cnf,
    pub(package) ok: bool,
    pub(module) bits: bool,
    pub(package) abst_on: bool,
    pub(package) has_nonlin: bool,
    pub(module) dag: Vector<Gate>,
    pub(module) var_and: Vector<u64>,
    pub(package) abst: Vector<AbstEntry>,
    pub(module) gates: GateTable,
    pub(module) muxes: GateTable,
    pub(module) atoms: GateTable,
    pub(module) sk_atom_stamp: Vector<u16>,
    pub(module) sk_atom_var: Vector<u32>,
    pub(module) sk_now: u16,
    pub(module) vk: GateTable,
    pub(package) vecs: Vector<u32>,
    pub(module) fm: HybridU32Map,
    pub(module) nat: HashU32U32,
    pub(package) leaves: Vector<u32>,
    pub(module) work: Vector<u64>,
    pub(module) dep: Vector<u64>,
    pub(module) nstack: Vector<u32>,
    pub(module) fx: u32,
    pub(module) tie_on: u32,
    pub(module) tie_up: u32,
    pub(module) nan_c: u32,
    pub(module) cands_made: bool,
    pub(module) fterms: Vector<u32>,
    pub(module) nan_of: HashU32U32,
    pub(module) cands: Map<u32, Vector<u64>>,
    pub(module) boxes: Map<u32, Vector<u64>>,
    pub(module) s_r: Vector<u32>,
    pub(module) s_p: Vector<u32>,
    pub(module) s_q: Vector<u32>,
    pub(module) s_c: Vector<u32>,
    pub(module) s_pp: Vector<u32>,
    pub(module) s_acc: Vector<u32>,
    pub(module) s_sum: Vector<u32>,
    pub(module) s_bd_lo: Vector<u64>,
    pub(module) s_bd_hi: Vector<u64>,
    pub(module) s_bd_m0: Vector<u64>,
    pub(module) s_bd_m1: Vector<u64>,
    pub(module) vpool: Vector<Vector<u32>>,
    pub(package) blit_span: Vector<u64>,
    pub(module) last_c0: u32,
    pub(module) last_c1: u32,
}

extend Blaster {
    pub(package) const fn empty() Blaster {
        return Blaster {
            cnf: Cnf::empty(),
            ok: true,
            bits: false,
            abst_on: false,
            has_nonlin: false,
            dag: Vector::<Gate>::new(),
            var_and: Vector::<u64>::new(),
            abst: Vector::<AbstEntry>::new(),
            gates: GateTable::new(),
            muxes: GateTable::new(),
            atoms: GateTable::new(),
            sk_atom_stamp: Vector::<u16>::new(),
            sk_atom_var: Vector::<u32>::new(),
            sk_now: 0,
            vk: GateTable::new(),
            vecs: Vector::<u32>::new(),
            fm: HybridU32Map::new(),
            nat: HashU32U32::new(),
            leaves: Vector::<u32>::new(),
            work: Vector::<u64>::new(),
            dep: Vector::<u64>::new(),
            nstack: Vector::<u32>::new(),
            fx: 16,
            tie_on: L_FALSE,
            tie_up: L_FALSE,
            nan_c: L_FALSE,
            cands_made: false,
            fterms: Vector::<u32>::new(),
            nan_of: HashU32U32::new(),
            cands: Map::<u32, Vector<u64>>::new(),
            boxes: Map::<u32, Vector<u64>>::new(),
            s_r: Vector::<u32>::new(),
            s_p: Vector::<u32>::new(),
            s_q: Vector::<u32>::new(),
            s_c: Vector::<u32>::new(),
            s_pp: Vector::<u32>::new(),
            s_acc: Vector::<u32>::new(),
            s_sum: Vector::<u32>::new(),
            s_bd_lo: Vector::<u64>::new(),
            s_bd_hi: Vector::<u64>::new(),
            s_bd_m0: Vector::<u64>::new(),
            s_bd_m1: Vector::<u64>::new(),
            vpool: Vector::<Vector<u32>>::new(),
            blit_span: Vector::<u64>::new(),
            last_c0: 0,
            last_c1: 0,
        };
    }

    pub(package) fn new() Blaster {
        let mut bl = Blaster::empty();
        bl.cnf.clear();
        return bl;
    }

    pub(module) fn take_v(self: &mut Self) Vector<u32> {
        if let Some(mut v) = self.vpool.pop() {
            v.clear_copy();
            return v;
        }
        return Vector::<u32>::new();
    }

    pub(module) fn put_v(self: &mut Self, mut v: Vector<u32>) {
        if self.vpool.len() < 32 && v.capacity() <= 4096 {
            v.clear_copy();
            self.vpool.push(v);
        }
    }

    pub(package) const fn atom_var(self: &Self, t: u32, sel: u64) u32 {
        if !self.bits && sel == SEL_ATOM {
            let ti = t as usize;
            if ti < self.sk_atom_stamp.len() && self.sk_atom_stamp[ti] == self.sk_now {
                return self.sk_atom_var[ti];
            }
            return NONE;
        }
        return switch self.atoms.get(&(t as u64 << 2 | sel)) {
            Some(v) => *v,
            None => NONE,
        };
    }

    pub(package) fn reset(self: &mut Self, bits: bool) {
        self.cnf.clear();
        self.ok = true;
        self.bits = bits;
        self.abst_on = false;
        self.has_nonlin = false;
        self.gates.clear();
        self.muxes.clear();
        self.fm.clear();
        self.atoms.clear();
        if !bits {
            self.sk_now = self.sk_now.wrapping_add(1);
            if self.sk_now == 0 {
                zero_vec(&mut self.sk_atom_stamp);
                self.sk_now = 1;
            }
        }
        self.vk.clear();
        self.vecs.clear_copy();
        self.nat.clear();
        self.leaves.clear_copy();
        self.fterms.clear_copy();
        self.nan_of.clear();
        self.cands.clear();
        self.cands_made = false;
        self.boxes.clear();
        self.dag.clear_copy();
        self.var_and.clear_copy();
        self.abst.clear_copy();
        self.blit_span.clear_copy();
        self.last_c0 = 0;
        self.last_c1 = 0;
    }

    pub(package) const fn footprint(self: &Self) usize {
        return self.cnf.lits.capacity() + self.dag.capacity();
    }

    pub(package) const fn needs_shrink(self: &Self) bool {
        return self.cnf.lits.len() > 524288 || self.cnf.ends.len() > 524288 || self.dag.len() > 131072 || self.gates.len > 16384;
    }

    pub(package) const fn needs_shrink_light(self: &Self) bool {
        return self.cnf.lits.len() > 131072 || self.cnf.ends.len() > 131072 || self.dag.len() > 65536 || self.gates.len > 16384;
    }

    pub(package) fn shrink(self: &mut Self, tight: bool) {
        self.shrink_with(tight, 786432, 65536, 262144);
    }

    /// Releases oversized `Blaster` buffers down to `64 KiB` for per-worker `Kernel` instances.
    pub(package) fn shrink_small(self: &mut Self) {
        self.shrink_with(true, 65536, 65536, 65536);
    }

    fn shrink_with(self: &mut Self, tight: bool, va_cap: usize, va_small: usize, gate_va: usize) {
        let keep_bytes: usize = pick(tight, 16384, 65536);
        let cap_g: usize = pick(tight, 4096, 65536);
        let cap_m: usize = pick(tight, 4096, 32768);
        let cap_d: usize = pick(tight, 4096, 131072);
        if va_cap <= 65536 {
            self.cnf.shrink_small();
        } else {
            self.cnf.shrink(tight);
        }
        self.gates.shrink(cap_g, gate_va);
        self.muxes.shrink(cap_m, 65536);
        self.atoms.shrink(cap_m, 65536);
        if self.sk_atom_stamp.len() > 8192 {
            vec_decommit_keep(&mut self.sk_atom_stamp, keep_bytes, va_small);
            vec_decommit_keep(&mut self.sk_atom_var, keep_bytes, va_small);
            self.sk_now = 0;
        }
        self.vk.shrink(cap_m, 65536);
        self.fm.clear_keeping(cap_d);
        self.nat.clear_keeping(cap_d);
        self.nan_of.clear_keeping(cap_d);
        vec_decommit_keep(&mut self.dag, keep_bytes, va_cap);
        vec_decommit_keep(&mut self.var_and, keep_bytes, va_cap);
        vec_decommit_keep(&mut self.abst, keep_bytes, va_small);
        vec_decommit_keep(&mut self.vecs, keep_bytes, va_cap);
        vec_decommit_keep(&mut self.leaves, keep_bytes, va_small);
        vec_decommit_keep(&mut self.work, keep_bytes, va_small);
        vec_decommit_keep(&mut self.dep, keep_bytes, va_small);
        vec_decommit_keep(&mut self.nstack, keep_bytes, va_small);
        vec_decommit_keep(&mut self.fterms, keep_bytes, va_small);
        self.cands.clear();
        self.cands_made = false;
        self.boxes.clear();
        vec_decommit_keep(&mut self.s_r, keep_bytes, va_small);
        vec_decommit_keep(&mut self.s_p, keep_bytes, va_small);
        vec_decommit_keep(&mut self.s_q, keep_bytes, va_small);
        vec_decommit_keep(&mut self.s_c, keep_bytes, va_small);
        vec_decommit_keep(&mut self.s_pp, keep_bytes, va_small);
        vec_decommit_keep(&mut self.s_acc, keep_bytes, va_small);
        vec_decommit_keep(&mut self.s_sum, keep_bytes, va_small);
        vec_decommit_keep(&mut self.s_bd_lo, keep_bytes, va_small);
        vec_decommit_keep(&mut self.s_bd_hi, keep_bytes, va_small);
        vec_decommit_keep(&mut self.s_bd_m0, keep_bytes, va_small);
        vec_decommit_keep(&mut self.s_bd_m1, keep_bytes, va_small);
        vec_decommit_keep(&mut self.blit_span, keep_bytes, va_small);
        if self.vpool.len() > 16 {
            self.vpool.truncate(16);
        }
        for i in 0..self.vpool.len() {
            if self.vpool.at(i).capacity() > 256 {
                *self.vpool.index_mut(i) = Vector::<u32>::new();
            }
        }
    }

    @always_inline
    pub(module) const fn fresh(self: &mut Self) u32 {
        let v = self.cnf.nv;
        self.cnf.nv += 1;
        if unlikely(self.cnf.lits_len > CNF_MAX) {
            self.ok = false;
        }
        return v << 1;
    }

    pub(module) fn fresh_of(self: &mut Self, w: u32, sg: bool, out: &mut Vector<u32>) {
        out.clear_copy();
        for _i in 0..w {
            out.push(self.fresh());
        }
        sign_of(out, sg);
    }

    @always_inline
    const fn and_of(self: &Self, lit: u32) u64 {
        let vi = (lit >> 1) as usize;
        if likely(vi < self.var_and.len()) {
            return self.var_and[vi];
        }
        return 0;
    }

    @cold
    @noinline
    fn grow_var_and(self: &mut Self, vi: usize) {
        let nl = (vi + 1).max(self.var_and.len() * 2).max(64);
        self.var_and.resize_default(nl);
    }

    @always_inline
    fn set_and(self: &mut Self, v: u32, a: u32, b: u32) {
        let vi = (v >> 1) as usize;
        if unlikely(self.var_and.len() <= vi) {
            self.grow_var_and(vi);
        }
        self.var_and[vi] = a as u64 << 32 | b as u64;
    }

    pub(module) fn and2(self: &mut Self, a: u32, b: u32) u32 {
        if a == L_FALSE || b == L_FALSE || a == (b ^ 1) {
            return L_FALSE;
        }
        if a == L_TRUE || a == b {
            return b;
        }
        if b == L_TRUE {
            return a;
        }
        return self.and2_slow(a, b);
    }

    @noinline
    fn and2_slow(self: &mut Self, a: u32, b: u32) u32 {
        let pa = self.and_of(a);
        if pa != 0 {
            let ax = (pa >> 32) as u32;
            let ay = (pa & 0xFFFFFFFFu64) as u32;
            if (a & 1) == 0 {
                if b == ax || b == ay {
                    return a;
                }
                if b == (ax ^ 1) || b == (ay ^ 1) {
                    return L_FALSE;
                }
            } else if b == (ax ^ 1) || b == (ay ^ 1) {
                return b;
            }
        }
        let pb = self.and_of(b);
        if pb != 0 {
            let bx = (pb >> 32) as u32;
            let by = (pb & 0xFFFFFFFFu64) as u32;
            if (b & 1) == 0 {
                if a == bx || a == by {
                    return b;
                }
                if a == (bx ^ 1) || a == (by ^ 1) {
                    return L_FALSE;
                }
            } else if a == (bx ^ 1) || a == (by ^ 1) {
                return a;
            }
            if pa != 0 {
                let ax = (pa >> 32) as u32;
                let ay = (pa & 0xFFFFFFFFu64) as u32;
                if (a & 1) == 0 && (b & 1) == 0 {
                    if ax == (bx ^ 1) || ax == (by ^ 1) || ay == (bx ^ 1) || ay == (by ^ 1) {
                        return L_FALSE;
                    }
                } else if (a & 1) != 0 && (b & 1) != 0 {
                    if ax == bx && ay == (by ^ 1) || ax == by && ay == (bx ^ 1) {
                        return ax ^ 1;
                    }
                    if ay == bx && ax == (by ^ 1) || ay == by && ax == (bx ^ 1) {
                        return ay ^ 1;
                    }
                }
            }
        }
        let key = 1u64 << 62 | a.min(b) as u64 << 31 | a.max(b) as u64;
        let (hit, sv) = self.gates.probe_or_slot(key);
        if hit {
            return sv;
        }
        let v = self.fresh();
        self.gates.put_at(sv, key, v);
        self.cnf.push_and2(v, a, b);
        self.set_and(v, a, b);
        if self.bits {
            self.dag.push(make_gate(v, a, b, 0, GATE_AND));
        }
        return v;
    }

    pub(module) fn xor2(self: &mut Self, a0: u32, b0: u32) u32 {
        if a0 == L_FALSE {
            return b0;
        }
        if b0 == L_FALSE {
            return a0;
        }
        if a0 == L_TRUE {
            return b0 ^ 1;
        }
        if b0 == L_TRUE {
            return a0 ^ 1;
        }
        if a0 == b0 {
            return L_FALSE;
        }
        if a0 == (b0 ^ 1) {
            return L_TRUE;
        }
        return self.xor2_slow(a0, b0);
    }

    @noinline
    fn xor2_slow(self: &mut Self, a0: u32, b0: u32) u32 {
        let neg = (a0 ^ b0) & 1;
        let a = a0 & ~1u32;
        let b = b0 & ~1u32;
        let key = 2u64 << 62 | a.min(b) as u64 << 31 | a.max(b) as u64;
        let (hit, sv) = self.gates.probe_or_slot(key);
        if hit {
            return sv ^ neg;
        }
        let v = self.fresh();
        self.gates.put_at(sv, key, v);
        self.cnf.push_xor2(v, a, b);
        if self.bits {
            self.dag.push(make_gate(v, a, b, 0, GATE_XOR));
        }
        return v ^ neg;
    }

    pub(module) fn mux(self: &mut Self, s: u32, t: u32, e: u32) u32 {
        if s == L_TRUE || t == e {
            return t;
        }
        if s == L_FALSE {
            return e;
        }
        if t == (e ^ 1) {
            return self.xor2(s, e);
        }
        if t == L_FALSE || t == (s ^ 1) {
            return self.and2(s ^ 1, e);
        }
        if e == L_FALSE || e == s {
            return self.and2(s, t);
        }
        return self.mux_slow(s, t, e);
    }

    @noinline
    fn mux_slow(self: &mut Self, s: u32, t: u32, e: u32) u32 {
        if t == L_TRUE || t == s {
            return self.and2(s ^ 1, e ^ 1) ^ 1;
        }
        if e == L_TRUE || e == (s ^ 1) {
            return self.and2(s, t ^ 1) ^ 1;
        }
        let (s1, t1, e1) = pick((s & 1) != 0, (s ^ 1, e, t), (s, t, e));
        let key = s1 as u64 << 42 | t1 as u64 << 21 | e1 as u64;
        let small = (s1 | t1 | e1) < 1 << 21;
        let mut slot: u32 = 0;
        if small {
            let (hit, sv) = self.muxes.probe_or_slot(key);
            if hit {
                return sv;
            }
            slot = sv;
        }
        let v = self.fresh();
        if small {
            self.muxes.put_at(slot, key, v);
        }
        self.cnf.push_mux(s, t, e, v);
        if self.bits {
            self.dag.push(make_gate(v, s, t, e, GATE_MUX));
        }
        return v;
    }

    fn maj(self: &mut Self, a: u32, b: u32, c: u32) u32 {
        if a == b || a == c {
            return a;
        }
        if b == c {
            return b;
        }
        if a == (b ^ 1) {
            return c;
        }
        if a == (c ^ 1) {
            return b;
        }
        if b == (c ^ 1) {
            return a;
        }
        let (k, x, y) = if a <= L_FALSE {
            (a, b, c)
        } else if b <= L_FALSE {
            (b, a, c)
        } else {
            (c, a, b)
        };
        if k <= L_FALSE {
            let ne = (k == L_TRUE) as u32;
            return self.and2(x ^ ne, y ^ ne) ^ ne;
        }
        let mut mx = a;
        let mut my = b;
        let mut mz = c;
        if mx > my {
            let t = mx;
            mx = my;
            my = t;
        }
        if my > mz {
            let t = my;
            my = mz;
            mz = t;
            if mx > my {
                let t2 = mx;
                mx = my;
                my = t2;
            }
        }
        let small = (mx | my | mz) < 1u32 << 21;
        let key = 1u64 << 63 | mx as u64 << 42 | my as u64 << 21 | mz as u64;
        let mut slot: u32 = 0;
        if small {
            let (hit, sv) = self.muxes.probe_or_slot(key);
            if hit {
                return sv;
            }
            slot = sv;
        }
        let v = self.fresh();
        if small {
            self.muxes.put_at(slot, key, v);
        }
        self.cnf.push_maj(a, b, c, v);
        if self.bits {
            self.dag.push(make_gate(v, a, b, c, GATE_MAJ));
        }
        return v;
    }

    pub(module) fn add(self: &mut Self, x: &Vector<u32>, y: &Vector<u32>, cin: u32, out: &mut Vector<u32>) {
        out.clear_copy();
        let n = x.len();
        let mut c = cin;
        for i in 0..n {
            let s = self.xor2(x[i], y[i]);
            out.push(self.xor2(s, c));
            if i + 1 < n {
                c = self.maj(x[i], y[i], c);
            }
        }
    }

    fn shl_const(x: &Vector<u32>, sh: usize, n: usize, out: &mut Vector<u32>) {
        out.clear_copy();
        out.reserve(n);
        for i in 0..sh.min(n) {
            out.push(L_FALSE);
        }
        for i in sh..n {
            out.push(x[i - sh]);
        }
    }

    pub(module) fn mul(self: &mut Self, x0: &Vector<u32>, y0: &Vector<u32>, out: &mut Vector<u32>) {
        let n = x0.len();
        let mut free_x: usize = 0;
        let mut free_y: usize = 0;
        let mut const_x = true;
        let mut const_y = true;
        let x0p = x0.as_slice();
        let y0p = y0.as_slice();
        for fi in 0..n {
            let bx = x0p[fi];
            let by = y0p[fi];
            free_x += (bx != L_FALSE) as usize;
            free_y += (by != L_FALSE) as usize;
            if bx != L_FALSE && bx != L_TRUE {
                const_x = false;
            }
            if by != L_FALSE && by != L_TRUE {
                const_y = false;
            }
        }
        if n == 0 || free_x == 0 || free_y == 0 {
            vec_simd_fill_u32(out, n, L_FALSE);
            return;
        }
        if n <= 256 && (const_x || const_y) {
            let (var_v, cst_v, cst_ones) = if const_y && (!const_x || free_y <= free_x) {
                (x0, y0, free_y)
            } else {
                (y0, x0, free_x)
            };
            if cst_ones == 1 {
                for i in 0..n {
                    if cst_v[i] == L_TRUE {
                        Blaster::shl_const(var_v, i, n, out);
                        return;
                    }
                }
            }
            if cst_ones >= 3 {
                let mut p_idx: [u16; 256] = [0; 256];
                let mut m_idx: [u16; 256] = [0; 256];
                let mut np: usize = 0;
                let mut nm: usize = 0;
                let mut carry: u8 = 0;
                for i in 0..n {
                    let bit = (cst_v[i] == L_TRUE) as u8 + carry;
                    if bit == 0 {
                        carry = 0;
                    } else if bit == 2 {
                        carry = 1;
                    } else {
                        let nxt: u8 = if i + 1 < n && cst_v[i + 1] == L_TRUE {
                            1u8
                        } else {
                            0u8
                        };
                        if nxt != 0 {
                            m_idx[nm] = i as u16;
                            nm += 1;
                            carry = 1;
                        } else {
                            p_idx[np] = i as u16;
                            np += 1;
                            carry = 0;
                        }
                    }
                }
                if nm != 0 && np + nm + 1 < cst_ones {
                    let mut psum = self.take_v();
                    let mut msum = self.take_v();
                    if np == 0 {
                        vec_simd_fill_u32(&mut psum, n, L_FALSE);
                    } else if np == 1 {
                        Blaster::shl_const(var_v, p_idx[0] as usize, n, &mut psum);
                    } else {
                        let mut pc = self.take_v();
                        vec_simd_fill_u32(&mut pc, n, L_FALSE);
                        for k in 0..np {
                            pc.set(p_idx[k] as usize, L_TRUE);
                        }
                        self.mul_wallace(var_v, &pc, &mut psum);
                        self.put_v(pc);
                    }
                    if nm == 1 {
                        Blaster::shl_const(var_v, m_idx[0] as usize, n, &mut msum);
                    } else {
                        let mut mc = self.take_v();
                        vec_simd_fill_u32(&mut mc, n, L_FALSE);
                        for k in 0..nm {
                            mc.set(m_idx[k] as usize, L_TRUE);
                        }
                        self.mul_wallace(var_v, &mc, &mut msum);
                        self.put_v(mc);
                    }
                    self.sub(&psum, &msum, out);
                    self.put_v(msum);
                    self.put_v(psum);
                    return;
                }
            }
        }
        let (x, y) = pick(free_y <= free_x, (x0, y0), (y0, x0));
        self.mul_wallace(x, y, out);
    }

    fn mul_wallace(self: &mut Self, x: &Vector<u32>, y: &Vector<u32>, out: &mut Vector<u32>) {
        let n = x.len();
        out.clear_copy();
        if n <= 256 {
            let mut head: [u32; 257] = [NONE; 257];
            let mut cnt: [u32; 257] = [0; 257];
            let mut lits = replace(&mut self.s_pp, Vector::<u32>::new());
            let mut next = replace(&mut self.s_acc, Vector::<u32>::new());
            lits.clear_copy();
            next.clear_copy();
            for i in 0..n {
                if y[i] == L_FALSE || !self.ok {
                    continue;
                }
                for j in i..n {
                    let p = self.and2(x[j - i], y[i]);
                    if p != L_FALSE {
                        let id = lits.len() as u32;
                        lits.push(p);
                        next.push(head[j]);
                        head[j] = id;
                        cnt[j] += 1;
                    }
                }
            }
            let mut nhead: [u32; 257] = [NONE; 257];
            let mut ncnt: [u32; 257] = [0; 257];
            for _round in 0..32 {
                if !self.ok {
                    break;
                }
                let mut need_more = false;
                let mut cj: usize = 0;
                let cnts = &cnt[0..n];
                while cj + 4 <= n {
                    if simd::reduce_max(simd::load::<u32, 4>(cnts, cj)) >= 3 {
                        need_more = true;
                        break;
                    }
                    cj += 4;
                }
                while !need_more && cj < n {
                    if cnt[cj] >= 3 {
                        need_more = true;
                        break;
                    }
                    cj += 1;
                }
                if !need_more {
                    break;
                }
                simd_fill_u32(&mut nhead[0..n], NONE);
                simd_fill_u32(&mut ncnt[0..n], 0);
                for j in 0..n {
                    let mut h = head[j];
                    let mut c = cnt[j];
                    while c >= 3 && self.ok {
                        let a = lits[h as usize];
                        h = next[h as usize];
                        let b = lits[h as usize];
                        h = next[h as usize];
                        let d = lits[h as usize];
                        h = next[h as usize];
                        c -= 3;
                        let s1 = self.xor2(a, b);
                        let s = self.xor2(s1, d);
                        if s != L_FALSE {
                            let id = lits.len() as u32;
                            lits.push(s);
                            next.push(nhead[j]);
                            nhead[j] = id;
                            ncnt[j] += 1;
                        }
                        if j + 1 < n {
                            let cy = self.maj(a, b, d);
                            if cy != L_FALSE {
                                let id = lits.len() as u32;
                                lits.push(cy);
                                next.push(nhead[j + 1]);
                                nhead[j + 1] = id;
                                ncnt[j + 1] += 1;
                            }
                        }
                    }
                    while h != NONE {
                        let nh = next[h as usize];
                        next.set(h as usize, nhead[j]);
                        nhead[j] = h;
                        ncnt[j] += 1;
                        h = nh;
                    }
                }
                simd_copy_u32(&mut head[0..n], &nhead[0..n]);
                simd_copy_u32(&mut cnt[0..n], &ncnt[0..n]);
            }
            let mut r0 = self.take_v();
            let mut r1 = self.take_v();
            r0.reserve(n);
            r1.reserve(n);
            for j in 0..n {
                let h = head[j];
                if h == NONE {
                    r0.push(L_FALSE);
                    r1.push(L_FALSE);
                } else {
                    r0.push(lits[h as usize]);
                    let h2 = next[h as usize];
                    r1.push(
                        if h2 == NONE {
                            L_FALSE
                        } else {
                            lits[h2 as usize]
                        },
                    );
                }
            }
            self.s_pp = lits;
            self.s_acc = next;
            self.add(&r0, &r1, L_FALSE, out);
            self.put_v(r1);
            self.put_v(r0);
            return;
        }
        for _i in 0..n {
            out.push(L_FALSE);
        }
        let mut pp = replace(&mut self.s_pp, Vector::<u32>::new());
        let mut acc = replace(&mut self.s_acc, Vector::<u32>::new());
        let mut sum = replace(&mut self.s_sum, Vector::<u32>::new());
        for i in 0..n {
            if y[i] == L_FALSE || !self.ok {
                continue;
            }
            pp.clear_copy();
            acc.clear_copy();
            for j in i..n {
                pp.push(self.and2(x[j - i], y[i]));
                acc.push(out[j]);
            }
            self.add(&acc, &pp, L_FALSE, &mut sum);
            for j in i..n {
                out.set(j, sum[j - i]);
            }
        }
        self.s_pp = pp;
        self.s_acc = acc;
        self.s_sum = sum;
    }

    pub(module) fn ult(self: &mut Self, x: &Vector<u32>, y: &Vector<u32>) u32 {
        let mut lt = L_FALSE;
        let n = x.len();
        let xp = x.as_slice();
        let yp = y.as_slice();
        let zero4 = Simd::<u32, 4>::splat(0);
        let mut i: usize = 0;
        while i + 4 <= n {
            let vx = simd::load::<u32, 4>(xp, i);
            let vy = simd::load::<u32, 4>(yp, i);
            let diff = vx ^ vy;
            if simd::reduce_or(diff.bitcast::<u64, 2>()) != 0 {
                let mut ne = diff.not_equal(zero4).to_bits();
                while ne != 0 {
                    let lane = ne.trailing_zeros();
                    ne &= ne - 1;
                    let d = self.xor2(vx[lane], vy[lane]);
                    lt = self.mux(d, vy[lane], lt);
                }
            }
            i += 4;
        }
        while i < n {
            let d = self.xor2(x[i], y[i]);
            lt = self.mux(d, y[i], lt);
            i += 1;
        }
        return lt;
    }

    pub(module) fn slt(self: &mut Self, x: &Vector<u32>, y: &Vector<u32>) u32 {
        let n = x.len();
        let m = n - 1;
        let mut lt = L_FALSE;
        let xp = x.as_slice();
        let yp = y.as_slice();
        let zero4 = Simd::<u32, 4>::splat(0);
        let mut i: usize = 0;
        while i + 4 <= m {
            let vx = simd::load::<u32, 4>(xp, i);
            let vy = simd::load::<u32, 4>(yp, i);
            let diff = vx ^ vy;
            if simd::reduce_or(diff.bitcast::<u64, 2>()) != 0 {
                let mut ne = diff.not_equal(zero4).to_bits();
                while ne != 0 {
                    let lane = ne.trailing_zeros();
                    ne &= ne - 1;
                    let d = self.xor2(vx[lane], vy[lane]);
                    lt = self.mux(d, vy[lane], lt);
                }
            }
            i += 4;
        }
        while i < m {
            let d = self.xor2(x[i], y[i]);
            lt = self.mux(d, y[i], lt);
            i += 1;
        }
        let d = self.xor2(x[m] ^ 1, y[m] ^ 1);
        return self.mux(d, y[m] ^ 1, lt);
    }

    pub(module) fn eqv(self: &mut Self, x: &Vector<u32>, y: &Vector<u32>) u32 {
        let mut e = L_TRUE;
        let n = x.len();
        let xp = x.as_slice();
        let yp = y.as_slice();
        let zero4 = Simd::<u32, 4>::splat(0);
        let mut i: usize = 0;
        while i + 4 <= n {
            let vx = simd::load::<u32, 4>(xp, i);
            let vy = simd::load::<u32, 4>(yp, i);
            let diff = vx ^ vy;
            if simd::reduce_or(diff.bitcast::<u64, 2>()) != 0 {
                let mut ne = diff.not_equal(zero4).to_bits();
                while ne != 0 {
                    let lane = ne.trailing_zeros();
                    ne &= ne - 1;
                    let d = self.xor2(vx[lane], vy[lane]);
                    e = self.and2(e, d ^ 1);
                }
            }
            i += 4;
        }
        while i < n {
            let d = self.xor2(x[i], y[i]);
            e = self.and2(e, d ^ 1);
            i += 1;
        }
        return e;
    }

    pub(module) fn neg_if(self: &mut Self, s: u32, x: &Vector<u32>, out: &mut Vector<u32>) {
        let n = x.len();
        if s == L_FALSE {
            vec_prep_u32(out, n);
            simd_copy_u32(out.as_mut_slice(), x.as_slice());
            return;
        }
        let mut y = replace(&mut self.s_pp, Vector::<u32>::new());
        let mut z = replace(&mut self.s_acc, Vector::<u32>::new());
        vec_prep_u32(&mut y, n);
        vec_simd_fill_u32(&mut z, n, L_FALSE);
        if s == L_TRUE {
            let yp = y.as_mut_slice();
            let xp = x.as_slice();
            let ones4 = Simd::<u32, 4>::splat(1);
            let mut i: usize = 0;
            while i + 4 <= n {
                simd::store::<u32, 4>(yp, i, simd::load::<u32, 4>(xp, i) ^ ones4);
                i += 4;
            }
            while i < n {
                yp[i] = xp[i] ^ 1;
                i += 1;
            }
        } else {
            for i in 0..n {
                y[i] = self.xor2(x[i], s);
            }
        }
        self.add(&y, &z, s, out);
        self.s_pp = y;
        self.s_acc = z;
    }

    pub(module) fn mux_vec(self: &mut Self, s: u32, t: &Vector<u32>, e: &Vector<u32>, out: &mut Vector<u32>) {
        let n = t.len();
        vec_prep_u32(out, n);
        if s == L_TRUE {
            simd_copy_u32(out.as_mut_slice(), t.as_slice());
            return;
        }
        if s == L_FALSE {
            simd_copy_u32(out.as_mut_slice(), e.as_slice());
            return;
        }
        let tp = t.as_slice();
        let ep = e.as_slice();
        let mut i: usize = 0;
        while i + 4 <= n {
            let vt = simd::load::<u32, 4>(tp, i);
            let ve = simd::load::<u32, 4>(ep, i);
            if simd::reduce_or((vt ^ ve).bitcast::<u64, 2>()) == 0 {
                simd::store::<u32, 4>(out.as_mut_slice(), i, vt);
            } else {
                out[i] = self.mux(s, vt[0], ve[0]);
                out[i + 1] = self.mux(s, vt[1], ve[1]);
                out[i + 2] = self.mux(s, vt[2], ve[2]);
                out[i + 3] = self.mux(s, vt[3], ve[3]);
            }
            i += 4;
        }
        while i < n {
            out[i] = self.mux(s, t[i], e[i]);
            i += 1;
        }
    }

    pub(module) fn kbits(v: i64, n: u32, out: &mut Vector<u32>) {
        let nu = n as usize;
        vec_prep_u32(out, nu);
        let op = out.as_mut_slice();
        let sh4 = Simd::<u32, 4>::from_array([0, 1, 2, 3]);
        let one4 = Simd::<u32, 4>::splat(1);
        let lim = nu.min(60);
        let mut i: usize = 0;
        while i + 4 <= lim {
            let chunk = (v as u64 >> i as u64) as u32;
            let bits = Simd::<u32, 4>::splat(chunk).wrapping_shr(sh4) & one4 ^ one4;
            simd::store::<u32, 4>(op, i, bits);
            i += 4;
        }
        let lim63 = nu.min(63);
        while i < lim63 {
            op[i] = (v as u64 >> i as u64) as u32 & 1 ^ 1;
            i += 1;
        }
        if i < nu {
            simd_fill_u32(op[i..nu], pick(v < 0, L_TRUE, L_FALSE));
        }
    }

    pub(module) fn any(self: &mut Self, v: &Vector<u32>, from: usize, to: usize) u32 {
        let mut r = L_FALSE;
        let vp = v.as_slice();
        let lf4 = Simd::<u32, 4>::splat(L_FALSE);
        let mut i = from;
        while i + 4 <= to {
            let v4 = simd::load::<u32, 4>(vp, i);
            if simd::reduce_or((v4 ^ lf4).bitcast::<u64, 2>()) != 0 {
                let mut ne = v4.not_equal(lf4).to_bits();
                while ne != 0 {
                    let lane = ne.trailing_zeros();
                    ne &= ne - 1;
                    r = self.and2(r ^ 1, v4[lane] ^ 1) ^ 1;
                }
            }
            i += 4;
        }
        while i < to {
            r = self.and2(r ^ 1, v[i] ^ 1) ^ 1;
            i += 1;
        }
        return r;
    }

    pub(module) fn all(self: &mut Self, v: &Vector<u32>, from: usize, to: usize) u32 {
        let mut r = L_TRUE;
        let vp = v.as_slice();
        let lt4 = Simd::<u32, 4>::splat(L_TRUE);
        let mut i = from;
        while i + 4 <= to {
            let v4 = simd::load::<u32, 4>(vp, i);
            if simd::reduce_or(v4.bitcast::<u64, 2>()) != 0 {
                let mut ne = v4.not_equal(lt4).to_bits();
                while ne != 0 {
                    let lane = ne.trailing_zeros();
                    ne &= ne - 1;
                    r = self.and2(r, v4[lane]);
                }
            }
            i += 4;
        }
        while i < to {
            r = self.and2(r, v[i]);
            i += 1;
        }
        return r;
    }

    pub(module) fn or2(self: &mut Self, a: u32, b: u32) u32 {
        return self.and2(a ^ 1, b ^ 1) ^ 1;
    }

    pub(module) fn sub(self: &mut Self, x: &Vector<u32>, y: &Vector<u32>, out: &mut Vector<u32>) {
        let mut ny = Vector::<u32>::with_capacity(y.len());
        for i in 0..y.len() {
            ny.push(y[i] ^ 1);
        }
        self.add(x, &ny, L_TRUE, out);
    }

    pub(module) fn sub_k(self: &mut Self, x: &Vector<u32>, k: i64, out: &mut Vector<u32>) {
        let mut kv = Vector::<u32>::new();
        Blaster::kbits(k, x.len() as u32, &mut kv);
        self.sub(x, &kv, out);
    }
}

// Unpacked IEEE-754 floating-point circuit representation inside the untrusted bit-blaster:
// separates class flags from normalized significand `sig` (explicit leading bit) and signed exponent `ee`.
pub(module) struct Fp {
    pub(module) s: u32, // sign bit literal (`L_TRUE` = negative)
    pub(module) zero: u32, // literal asserting +/-0.0
    pub(module) inf: u32, // literal asserting +/-Inf
    pub(module) nan: u32, // literal asserting NaN
    pub(module) sig: Vector<u32>, // significand bit-vector (LSB-first, normalized with implicit 1 restored)
    pub(module) ee: Vector<u32>, // two's-complement unbiased exponent bit-vector
}

pub(module) const FG: u32 = 4;
pub(module) const FREM_CELLS: u64 = 16384;
pub(module) const FPAIR_MAX: u32 = 16;

pub(module) const fn smix64(x0: u64) u64 {
    let mut z = x0.wrapping_add(0x9E3779B97F4A7C15u64);
    z = (z ^ z >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
    z = (z ^ z >> 27).wrapping_mul(0x94D049BB133111EBu64);
    return z ^ z >> 31;
}

pub(module) fn sign_of(v: &mut Vector<u32>, sg: bool) {
    if !sg {
        v.push(L_FALSE);
    }
}

@inline
pub(module) fn num_bit(k: Num, i: u32) bool {
    if k.is_inline() {
        let v = k.to_i64_inline();
        if i >= 64 {
            return v < 0;
        }
        return (v as u64 >> i as u64 & 1) != 0;
    }
    if i as usize >= NUM_BITS {
        return k.is_negative();
    }
    return (k.limb((i / 64) as usize) >> (i % 64) as u64 & 1) != 0;
}

@inline
pub(module) fn min_bits(k: Num) u32 {
    if k.is_inline() {
        let v = k.to_i64_inline();
        let m: u64 = pick(v < 0, (~v) as u64, v as u64);
        if m == 0 {
            return 1;
        }
        return 65 - m.leading_zeros() as u32;
    }
    return min_bits_w::<NUM_BITS>(k.to_big());
}

pub(module) const BOX_CANDS: usize = 4;
pub(module) const BOX_MAX: usize = 4;
pub(module) const NONE64: u64 = u64::MAX;

pub(module) const fn host_lt(a: u64, b: u64, w: u16) bool {
    return if w == 32 {
        f32::from_bits(a as u32) < f32::from_bits(b as u32)
    } else {
        f64::from_bits(a) < f64::from_bits(b)
    };
}

pub(module) const fn host_nan(v: u64, w: u16) bool {
    return if w == 32 {
        f32::from_bits(v as u32).is_nan()
    } else {
        f64::from_bits(v).is_nan()
    };
}

pub(module) const fn host_inf(v: u64, w: u16) bool {
    let mg = fsign(w) - 1;
    return (v & mg) == pick(w == 32, 0x7F800000u64, 0x7FF0000000000000u64);
}

const fn host_unary(x: &Term, k0: u64, v: u64) u64 {
    let w = x.w;
    let f = pick(w == 32, f32::from_bits(v as u32), f64::from_bits(v));
    let md = (k0 >> 32) as u16;
    let r = if x.op == T_FSQRT {
        pick(w == 32, (f as f32).sqrt(), f.sqrt())
    } else if md == FR_ROUND {
        f.round()
    } else if md == FR_FLOOR {
        f.floor()
    } else if md == FR_CEIL {
        f.ceil()
    } else if md == FR_TRUNC {
        f.trunc()
    } else if (f - f.trunc()).abs() == 0.5 {
        2.0 * (f / 2.0).round()
    } else {
        f.round()
    };
    if r.is_nan() {
        return NONE64;
    }
    return pick(w == 32, (r as f32).to_bits(), r.to_bits());
}

pub(module) const fn host_next(v: u64, up: bool, w: u16) u64 {
    let sb = fsign(w);
    let mag = v & sb - 1;
    if mag >= pick(w == 32, 0x7F800000u64, 0x7FF0000000000000u64) {
        return v;
    }
    if mag == 0 {
        return pick(up, 1u64, sb | 1);
    }
    return pick((v & sb) == 0 == up, v + 1, v - 1);
}

const fn host_fma(a: u64, b: u64, c: u64, w: u16) u64 {
    let r = if w == 32 {
        f32::from_bits(a as u32).mul_add(f32::from_bits(b as u32), f32::from_bits(c as u32)).to_bits() as u64
    } else {
        f64::from_bits(a).mul_add(f64::from_bits(b), f64::from_bits(c)).to_bits()
    };
    let mag = r & fsign(w) - 1;
    return pick(mag > pick(w == 32, 0x7F800000u64, 0x7FF0000000000000u64), NONE64, r);
}

pub(module) fn match_hull(tm: &Terms, x: &Term, la: u64, ha: u64, lb: u64, hb: u64, lc: u64, hc: u64, sw: u16) (
    u64,
    u64
) {
    let w = x.w;
    let none = (NONE64, NONE64);
    let mut cs = Vector::<u64>::with_capacity(4);
    if x.op == T_FSQRT || x.op == T_FRINT {
        if x.op == T_FSQRT && host_lt(la, 0, w) {
            return none;
        }
        cs.push(host_unary(x, tm.k0(x), la));
        cs.push(host_unary(x, tm.k0(x), ha));
    } else if x.op == T_FCVT {
        for v in [la, ha] {
            cs.push(
                switch fold_float(T_FCVT, w, false, tm.k0(x), sw, u64_val(v), Num::zero()) {
                    Some(r) => r.limb(0),
                    None => NONE64,
                },
            );
        }
    } else {
        let a_inf = host_inf(la, w) || host_inf(ha, w);
        let b_inf = host_inf(lb, w) || host_inf(hb, w);
        let a_zero = !host_lt(0, la, w) && !host_lt(ha, 0, w);
        let b_zero = !host_lt(0, lb, w) && !host_lt(hb, 0, w);
        if (x.op == T_FMUL || x.op == T_FFMA) && (a_zero && b_inf || b_zero && a_inf) || x.op == T_FDIV && (b_zero || a_inf && b_inf) {
            return none;
        }
        if x.op == T_FFMA {
            for (p, q) in [(la, lb), (la, hb), (ha, lb), (ha, hb)] {
                for v in [lc, hc] {
                    cs.push(host_fma(p, q, v, w));
                }
            }
        }
        if x.op == T_FMID {
            let up = tm.k0(x) >> 32 != 0;
            let fd = tm.k0(x) & 0xFFFFFFFF;
            for (p, q) in [(la, lb), (la, hb), (ha, lb), (ha, hb)] {
                for v in [p, host_next(p, up, w)] {
                    cs.push(
                        switch fold_float(T_FADD, w, false, fd, w, u64_val(v), u64_val(q)) {
                            Some(r) => r.limb(0),
                            None => NONE64,
                        },
                    );
                }
            }
        }
        for (p, q) in [(la, lb), (la, hb), (ha, lb), (ha, hb)] {
            if x.op == T_FFMA || x.op == T_FMID {
                break;
            }
            cs.push(
                switch fold_float(x.op, w, false, tm.k0(x), w, u64_val(p), u64_val(q)) {
                    Some(r) => r.limb(0),
                    None => NONE64,
                },
            );
        }
    }
    let mut lo = cs[0];
    let mut hi = cs[0];
    for j in 0..cs.len() {
        if cs[j] == NONE64 {
            return none;
        }
        if host_lt(cs[j], lo, w) {
            lo = cs[j];
        }
        if host_lt(hi, cs[j], w) {
            hi = cs[j];
        }
    }
    return lo, hi;
}

pub(module) const fn num_bit_w<const B: usize>(k: Int<B>, i: u32) bool {
    if i as usize >= B {
        return k.is_negative();
    }
    return (k.limb((i / 64) as usize) >> (i % 64) as u64 & 1) != 0;
}

pub(module) const fn min_bits_w<const B: usize>(k: Int<B>) u32 {
    let m = if k.is_negative() {
        Int::<B>::zero() - k - Int::<B>::one()
    } else {
        k
    };
    let mut n: u32 = 0;
    for i in 0..(B / 64) as u32 {
        let l = m.limb(i as usize);
        if l != 0 {
            n = i * 64 + 64 - l.leading_zeros() as u32;
        }
    }
    return n + 1;
}

@always_inline
pub(module) const fn sim_leaf_edges(j: usize, w: u32, sg: bool) [u64; 16] {
    let w64 = w.min(64);
    let umax = if w64 >= 64 {
        u64::MAX
    } else {
        (1u64 << w64 as u64) - 1
    };
    let smax = pick(sg, umax >> 1, umax);
    let smin = pick(sg, 1u64 << (w64 - 1) as u64, 0u64);
    let jj = j as u64;
    let e12 = if w == 32 && !sg {
        SIM_F32_A[j & 3]
    } else if w == 64 && !sg {
        SIM_F64_A[j & 3]
    } else {
        jj.wrapping_mul(3).wrapping_add(2)
    };
    let e13 = if w == 32 && !sg {
        SIM_F32_B[j & 3]
    } else if w == 64 && !sg {
        SIM_F64_B[j & 3]
    } else {
        jj.wrapping_mul(7).wrapping_add(5)
    };
    return [
        0,
        1,
        u64::MAX,
        jj,
        jj.wrapping_add(1),
        0u64.wrapping_sub(jj.wrapping_add(1)),
        1u64 << jj % w64 as u64,
        smax,
        smin,
        smax.wrapping_sub(jj),
        smin.wrapping_add(jj),
        pick((j & 1) == 0, 0x5555555555555555u64, 0xAAAAAAAAAAAAAAAAu64),
        e12,
        e13,
        jj.wrapping_mul(10).wrapping_add(3),
        pick((j & 1) == 0, smin, smax),
    ];
}

@always_inline
pub(module) const fn sim_leaf_lane0(
    edges: &[u64; 16],
    j: usize,
    b: u32,
    w: u32,
    sg: bool,
    r0: u64,
    sign4: &mut u64,
    sign8: &mut u64,
    sign12: &mut u64,
) u64 {
    let mut m16: u64 = 0;
    if b < 64 {
        for k in 0..16usize {
            m16 |= (edges[k] >> b as u64 & 1) << k as u64;
        }
    } else {
        for k in 0..16usize {
            let hi_bit = if sg {
                edges[k] >> 63 & 1
            } else if k == SIM_LANE_MAX || k == SIM_LANE_SMAX || k == SIM_LANE_SMAX_SUB || k == SIM_LANE_ALT_BOUND && (j & 1) != 0 {
                1u64
            } else {
                0u64
            };
            m16 |= hi_bit << k as u64;
        }
    }
    let m4 = if b < 4 {
        let bits = r0 & 0x00000000FFFF0000u64;
        if b == 3 {
            *sign4 = bits;
        }
        bits
    } else if sg {
        *sign4
    } else {
        0u64
    };
    let m8 = if b < 8 {
        let bits = r0 & 0x0000FFFF00000000u64;
        if b == 7 {
            *sign8 = bits;
        }
        bits
    } else if sg {
        *sign8
    } else {
        0u64
    };
    let mhi = if w == 32 && !sg {
        if b == 30 {
            0u64
        } else if b >= 26 && b <= 29 {
            0xFFFF000000000000u64
        } else {
            r0 & 0xFFFF000000000000u64
        }
    } else if w == 64 && !sg {
        if b == 62 {
            0u64
        } else if b >= 55 && b <= 61 {
            0xFFFF000000000000u64
        } else {
            r0 & 0xFFFF000000000000u64
        }
    } else if b < 12 {
        let bits = r0 & 0xFFFF000000000000u64;
        if b == 11 {
            *sign12 = bits;
        }
        bits
    } else if sg {
        *sign12
    } else {
        0u64
    };
    return m16 | m4 | m8 | mhi;
}
