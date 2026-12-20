// The meaning of terms as clauses, for the SAT refutations. Trusted, like `terms.spc`: the kernel
// checks LRAT proofs against the clauses written here (`Kernel::lrat`), so a wrong clause here can make
// a false proof pass.
//
// Two encodings:
//
// - the skeleton: the boolean structure of formulas (`!`, `&&`, `||`, `==` of booleans), each other
//   formula a variable (an atom). An integer equality `a == b` has two more variables, `a < b`
//   (SEL_LT) and `b < a` (SEL_GT), and the clause that one of the three holds. A branch the theory
//   solvers refute adds the negation of its literals as a clause; the hypotheses imply the goal when
//   these clauses and the skeleton have no model;
// - bits: every integer term as the bits of its exact value in two's complement, wide enough to
//   hold every value it can take (`nat_of`), each operation as its circuit, each comparison of
//   integers as a comparator. An operation whose value is not defined (a zero divisor, a count past
//   the width) is any value of its type. The meaning is the evaluator's (`Eval::apply`).
//
// A literal is `var << 1 | negated`; variable 0 is true (a unit clause).
import prove::terms as *;
import std::simd;

pub(package) const L_TRUE: u32 = 0;
pub(package) const L_FALSE: u32 = 1;
pub(package) const BLIT_FIXED: u64 = u64::MAX;

// A theory literal: `term << 3 | sel << 1 | positive`.
pub(package) const SEL_ATOM: u64 = 0; // the term itself
pub(package) const SEL_LT: u64 = 1; // of an integer `a == b` or `a != b`: `a < b`
pub(package) const SEL_GT: u64 = 2; // `b < a`

pub(package) const fn tlit(t: u32, sel: u64, pos: bool) u64 {
    return t as u64 << 3 | sel << 1 | pos as u64;
}

// A formula's demand in the work list (an integer's is its width).
const KB: u32 = 0xFFFF;
// The widest bit vector, the literals of one CNF, the demands of one encoding.
const NAT_MAX: u32 = 1024;
const CNF_MAX: usize = 1 << 21;
const WORK_MAX: u32 = 1 << 20;

const GATE_AND: u8 = 0;
const GATE_XOR: u8 = 1;
const GATE_MUX: u8 = 2;
const GATE_MAJ: u8 = 3;

const SIM_MAX_VARS: u32 = 65536;
const SIM_MAX_LITS: usize = 262144;
const SIM_F32_A: [u64; 4] = [0x3F800000, 0x40000000, 0x3F000000, 0xBF800000];
const SIM_F32_B: [u64; 4] = [0x00000000, 0x3F000000, 0x40400000, 0xC0000000];
const SIM_F64_A: [u64; 4] = [0x3FF0000000000000, 0x4000000000000000, 0x3FE0000000000000, 0xBFF0000000000000];
const SIM_F64_B: [u64; 4] = [0x0000000000000000, 0x3FE0000000000000, 0x4008000000000000, 0xC000000000000000];
// Edge-lane indices in `simulate` whose unsigned high bits (> 63) are 1.
const SIM_LANE_MAX: usize = 2;
const SIM_LANE_SMAX: usize = 7;
const SIM_LANE_SMAX_SUB: usize = 9;
const SIM_LANE_ALT_BOUND: usize = 15;

// Packed 16-byte gate record (8 per 128 B cache line): `out_op` packs `op` (2 bits) in bits 30..31
// and the output variable (`v >> 1`, < 2^30) in bits 0..30.
struct Gate {
    out_op: u32,
    a: u32,
    b: u32,
    c: u32,
}

@always_inline
const fn make_gate(v: u32, a: u32, b: u32, c: u32, op: u8) Gate {
    return Gate { out_op: v >> 1 | op as u32 << 30, a: a, b: b, c: c };
}

// Single-array 16-byte slot (8 slots per 128 B cache line) for O(1)-clear generation-stamped
// u64 -> u32 hash tables (`gates`, `muxes`, `atoms`, `vk`).
@derive(Copy, Default)
struct GateSlot {
    key: u64,
    val: u32,
    stamp: u32,
}

struct GateTable {
    cap: usize,
    len: usize,
    now: u32,
    shift: u32,
    buf: Vector<GateSlot>,
}

extend GateTable {
    fn new() GateTable {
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

    fn shrink(self: &mut Self, max_cap: usize) {
        let old_len = self.len;
        self.len = 0;
        if self.cap > max_cap {
            const VA_CAP: usize = 64 * 1024 * 1024;
            let cap_bytes = self.buf.capacity() * sizeof(GateSlot);
            if cap_bytes > VA_CAP {
                self.buf = Vector::<GateSlot>::new();
                self.cap = 0;
                self.now = 1;
                self.shift = 64;
                return;
            }
            // Decommit physical tail pages while keeping `self.cap` intact: `MADV_FREE_REUSABLE`
            // either keeps stale `stamp < self.now` or zeroes `stamp == 0 != self.now`, so every slot stays empty.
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

    // Mix all 64 bits (including high tag/selector bits of `gates` and `muxes`) into the top
    // `log2(cap)` bits via Fibonacci hashing so `and2(a,b)` and `xor2(a,b)` never collide on home.
    @always_inline
    const fn slot_of(k: u64, shift: u32) usize {
        return ((k ^ k >> 32).wrapping_mul(0x9E3779B97F4A7C15u64) >> shift as u64) as usize;
    }

    @always_inline
    const fn get(self: &Self, k: &u64) Option<&u32> {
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
    const fn contains_key(self: &Self, k: &u64) bool {
        return self.get(k).is_some();
    }

    @noinline
    fn grow(self: &mut Self) {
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

    // Single-probe lookup or vacant-slot reservation (grows first if load would exceed 50%).
    // Returns `(true, stored_val)` on hit, or `(false, slot_idx)` ready for `put_at`.
    @always_inline
    fn probe_or_slot(self: &mut Self, key: u64) (bool, u32) {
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
    const fn put_at(self: &mut Self, slot: u32, key: u64, val: u32) {
        let sp = self.buf.as_mut_slice();
        let si = slot as usize;
        if likely(si < sp.len()) {
            sp[si] = GateSlot { key: key, val: val, stamp: self.now };
        }
        self.len = self.len.wrapping_add(1);
    }

    @always_inline
    fn insert(self: &mut Self, k: u64, v: u32) {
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

// Clauses: clause j is [ends[j - 1], ends[j]) of `lits` (from 0 for the first).
pub(package) struct Cnf {
    pub(package) nv: u32,
    lits: Vector<u32>,
    ends: Vector<u32>,
    pub(package) lits_len: usize,
    pub(package) ends_len: usize,
    pub(package) pool_words: usize,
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

    // No clause but the unit of the true variable.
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
        let keep_bytes: usize = pick(tight, 32768, 65536);
        let keep_u32 = keep_bytes / sizeof(u32);
        let va_lits: usize = pick(tight, 64 * 1024 * 1024, 64 * 1024 * 1024);
        let va_ends: usize = pick(tight, 32 * 1024 * 1024, 32 * 1024 * 1024);
        let va_units: usize = 8 * 1024 * 1024;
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

@derive(Copy)
pub(package) struct AbstEntry {
    pub(package) t: u32,
    pub(package) kk: u32,
    pub(package) start: u32,
    pub(package) refined: bool,
}

pub(package) struct Blaster {
    // Hot circuit-building fields packed contiguously at the start of `Blaster`.
    pub(package) cnf: Cnf,
    pub(package) ok: bool,
    bits: bool,
    pub(package) abst_on: bool,
    pub(package) has_nonlin: bool,
    dag: Vector<Gate>, // gates built in topological order (`simulate`)
    var_and: Vector<u64>, // `(a << 32 | b)` for each AND gate output variable, 0 otherwise
    pub(package) abst: Vector<AbstEntry>, // abstracted nonlinear ops awaiting CEGAR refinement
    gates: GateTable, // and2 and xor2 by their inputs
    muxes: GateTable, // mux (bit 63 = 0) and maj (bit 63 = 1) by their inputs, each below 2^21
    atoms: GateTable, // `term << 2 | sel`: an atom's variable
    sk_atom_stamp: Vector<u16>, // O(1) direct table for skeleton `SEL_ATOM` (`!self.bits`)
    sk_atom_var: Vector<u32>,
    sk_now: u16,
    vk: GateTable, // `term << 16 | width`: the start of its bits in `vecs`
    pub(package) vecs: Vector<u32>,
    fm: HybridU32Map, // a formula's literal
    nat: HashU32U32,
    pub(package) leaves: Vector<u32>, // the integer terms the bits leave free, in order
    work: Vector<u64>,
    dep: Vector<u64>,
    nstack: Vector<u32>,
    // Cold float-blasting state.
    fx: u32, // the width of a float operation's signed exponents (`fx_of`)
    // Where `round_pack` breaks a tie by `tie_up` (round the magnitude up) rather than to even (`fmid`).
    tie_on: u32,
    tie_up: u32,
    nan_c: u32, // where the float operation being built is NaN (`nan_if`)
    cands_made: bool,
    fterms: Vector<u32>, // the float operations built, in order (`float_lemmas`)
    nan_of: HashU32U32, // per float operation built, `nan_c`
    cands: Map<u32, Vector<u64>>, // the constants a float term is compared with (`cands_of`)
    boxes: Map<u32, Vector<u64>>, // the bounds of a float operation built (`box_lemmas`)
    // Reusable scratch bit-vectors for `build`, `assert_*`, `formula`, `mul`, `barrel`, `neg_if`.
    s_r: Vector<u32>,
    s_p: Vector<u32>,
    s_q: Vector<u32>,
    s_c: Vector<u32>,
    s_pp: Vector<u32>,
    s_acc: Vector<u32>,
    s_sum: Vector<u32>,
    s_bd_lo: Vector<u64>,
    s_bd_hi: Vector<u64>,
    s_bd_m0: Vector<u64>,
    s_bd_m1: Vector<u64>,
    vpool: Vector<Vector<u32>>,
    // Per-tlit assertion clause span `(c0 << 32) | c1` (1-based CNF ids) or `BLIT_FIXED` for UNSAT core extraction.
    pub(package) blit_span: Vector<u64>,
    last_c0: u32,
    last_c1: u32,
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

    fn take_v(self: &mut Self) Vector<u32> {
        if let Some(mut v) = self.vpool.pop() {
            v.clear_copy();
            return v;
        }
        return Vector::<u32>::new();
    }

    fn put_v(self: &mut Self, mut v: Vector<u32>) {
        if self.vpool.len() < 32 && v.capacity() <= 4096 {
            v.clear_copy();
            self.vpool.push(v);
        }
    }

    // The variable of atom `t` (selector `sel`), NONE when the encoding has none.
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

    // A new CNF: `bits` encodes integers as bits, else each integer comparison is an atom.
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

    // Estimated retained VA footprint of this blaster, used by `BitsPool::take` to prefer warm slots.
    pub(package) const fn footprint(self: &Self) usize {
        return self.cnf.lits.capacity() + self.dag.capacity();
    }

    // Whether any buffer dirtied enough physical pages to warrant tail decommit on pool return.
    pub(package) const fn needs_shrink(self: &Self) bool {
        return self.cnf.lits.len() > 524288 || self.cnf.ends.len() > 524288 || self.dag.len() > 131072 || self.gates.len > 16384;
    }

    // Tighter threshold for light-tier pool slots so wide light pools stay low-RSS between blasts,
    // without thrashing decommit/re-zero on ordinary 64-bit blasts.
    pub(package) const fn needs_shrink_light(self: &Self) bool {
        return self.cnf.lits.len() > 131072 || self.cnf.ends.len() > 131072 || self.dag.len() > 65536 || self.gates.len > 16384;
    }

    // Release oversized working buffers between bodies (decommit physical tails, retain VA for reuse).
    pub(package) fn shrink(self: &mut Self, tight: bool) {
        let keep_bytes: usize = pick(tight, 16384, 65536);
        const VA_CAP: usize = 32 * 1024 * 1024;
        const VA_SMALL: usize = 8 * 1024 * 1024;
        let cap_g: usize = pick(tight, 4096, 65536);
        let cap_m: usize = pick(tight, 4096, 32768);
        let cap_d: usize = pick(tight, 4096, 131072);
        self.cnf.shrink(tight);
        self.gates.shrink(cap_g);
        self.muxes.shrink(cap_m);
        self.atoms.shrink(cap_m);
        if self.sk_atom_stamp.len() > 8192 {
            vec_decommit_keep(&mut self.sk_atom_stamp, keep_bytes, VA_SMALL);
            vec_decommit_keep(&mut self.sk_atom_var, keep_bytes, VA_SMALL);
            self.sk_now = 0;
        }
        self.vk.shrink(cap_m);
        self.fm.clear_keeping(cap_d);
        self.nat.clear_keeping(cap_d);
        self.nan_of.clear_keeping(cap_d);
        vec_decommit_keep(&mut self.dag, keep_bytes, VA_CAP);
        vec_decommit_keep(&mut self.var_and, keep_bytes, VA_CAP);
        vec_decommit_keep(&mut self.abst, keep_bytes, VA_SMALL);
        vec_decommit_keep(&mut self.vecs, keep_bytes, VA_CAP);
        vec_decommit_keep(&mut self.leaves, keep_bytes, VA_SMALL);
        vec_decommit_keep(&mut self.work, keep_bytes, VA_SMALL);
        vec_decommit_keep(&mut self.dep, keep_bytes, VA_SMALL);
        vec_decommit_keep(&mut self.nstack, keep_bytes, VA_SMALL);
        vec_decommit_keep(&mut self.fterms, keep_bytes, VA_SMALL);
        self.cands.clear();
        self.cands_made = false;
        self.boxes.clear();
        vec_decommit_keep(&mut self.s_r, keep_bytes, VA_SMALL);
        vec_decommit_keep(&mut self.s_p, keep_bytes, VA_SMALL);
        vec_decommit_keep(&mut self.s_q, keep_bytes, VA_SMALL);
        vec_decommit_keep(&mut self.s_c, keep_bytes, VA_SMALL);
        vec_decommit_keep(&mut self.s_pp, keep_bytes, VA_SMALL);
        vec_decommit_keep(&mut self.s_acc, keep_bytes, VA_SMALL);
        vec_decommit_keep(&mut self.s_sum, keep_bytes, VA_SMALL);
        vec_decommit_keep(&mut self.s_bd_lo, keep_bytes, VA_SMALL);
        vec_decommit_keep(&mut self.s_bd_hi, keep_bytes, VA_SMALL);
        vec_decommit_keep(&mut self.s_bd_m0, keep_bytes, VA_SMALL);
        vec_decommit_keep(&mut self.s_bd_m1, keep_bytes, VA_SMALL);
        vec_decommit_keep(&mut self.blit_span, keep_bytes, VA_SMALL);
        if self.vpool.len() > 16 {
            self.vpool.truncate(16);
        }
    }

    // Assert formula `t` (`pos`) or its negation.
    pub(package) fn assert(self: &mut Self, tm: &Terms, t: u32, pos: bool) bool {
        if self.bits {
            let (t1, p1) = Blaster::peel_not(tm, t, pos);
            let x = tm.at(t1);
            if Blaster::is_cmp(tm, &x) && (x.op == T_EQ || x.op == T_NE) {
                let is_eq = x.op == T_EQ && p1 || x.op == T_NE && !p1;
                return if is_eq {
                    self.assert_eq_int(tm, x.a, x.b)
                } else {
                    self.assert_ne_int(tm, x.a, x.b)
                };
            }
        }
        let l = self.form(tm, t);
        if l == NONE {
            return false;
        }
        self.unit(l ^ (!pos) as u32);
        return self.ok;
    }

    // Assert formula `t` (`pos`) guarded by a fresh assumption literal `act` (`act ==> (pos ? t : !t)`).
    // Returns `act` (positive literal), or `NONE` on encoding limit.
    pub(package) fn assert_guarded(self: &mut Self, tm: &Terms, t: u32, pos: bool) u32 {
        let l = self.form(tm, t);
        if l == NONE {
            return NONE;
        }
        let act = self.fresh();
        self.cnf.push_binary(act ^ 1, l ^ (!pos) as u32);
        if !self.ok {
            return NONE;
        }
        return act;
    }

    // Assert all theory literals `lits` in bit-blasting mode: first fix top-level integer leaves
    // equated to constants so downstream gates fold away, then encode top-level integer equalities
    // and disequalities directly without an `eqv` gate chain.
    pub(package) fn assert_tlits(self: &mut Self, tm: &Terms, lits: &Vector<u64>) bool {
        self.blit_span.clear_copy();
        self.blit_span.resize_default(lits.len());
        if self.bits {
            let mut kv = self.take_v();
            let max_passes = lits.len().min(16);
            let mut unsat = false;
            for _pass in 0..max_passes {
                let mut changed = false;
                for j in 0..lits.len() {
                    let (a, b, is_eq) = Blaster::decode_int_eq(tm, lits[j]);
                    if a == NONE || !is_eq {
                        continue;
                    }
                    let la = Blaster::is_leaf(tm.at(a).op);
                    let lb = Blaster::is_leaf(tm.at(b).op);
                    let mut st: u8 = 0;
                    if la && self.const_bits(tm, b, &mut kv) {
                        st = self.fix_leaf(tm, a, &kv);
                    } else if lb && self.const_bits(tm, a, &mut kv) {
                        st = self.fix_leaf(tm, b, &kv);
                    } else if tm.at(a).op == T_INT && tm.at(b).op == T_INT {
                        if tm.at(a).k_ix != tm.at(b).k_ix && tm.num_at(a) != tm.num_at(b) {
                            self.unit(L_FALSE);
                            st = 2;
                        }
                    }
                    if !self.ok || st == 3 {
                        self.put_v(kv);
                        return false;
                    }
                    if st == 2 {
                        self.blit_span.set(j, BLIT_FIXED);
                        unsat = true;
                        break;
                    }
                    if st == 1 {
                        self.blit_span.set(j, BLIT_FIXED);
                        changed = true;
                    }
                }
                if unsat || !changed {
                    break;
                }
            }
            self.put_v(kv);
            if unsat {
                return self.ok;
            }
            // Bit-domain tightening for unfixed fixed-width leaves (`w <= 64`, signed and unsigned):
            // collects top-level range bounds (`v >= lo`, `v <= hi`) and bitmask equalities
            // (`(v & K) == C`, `(v | K) == C`), fixes provably constant bits to `L_FALSE`/`L_TRUE`
            // before leaf aliasing and circuit construction, and marks every contributing literal
            // `BLIT_FIXED` so UNSAT core extraction always retains it.
            let mut bd_v = self.take_v();
            let mut bd_has_lo = self.take_v();
            let mut bd_has_hi = self.take_v();
            let mut bd_lo_j = self.take_v();
            let mut bd_hi_j = self.take_v();
            let mut bd_lo = replace(&mut self.s_bd_lo, Vector::<u64>::new());
            let mut bd_hi = replace(&mut self.s_bd_hi, Vector::<u64>::new());
            let mut bd_m0 = replace(&mut self.s_bd_m0, Vector::<u64>::new());
            let mut bd_m1 = replace(&mut self.s_bd_m1, Vector::<u64>::new());
            bd_lo.clear_copy();
            bd_hi.clear_copy();
            bd_m0.clear_copy();
            bd_m1.clear_copy();
            let mut bd_mj_v = self.take_v();
            let mut bd_mj_j = self.take_v();
            for j in 0..lits.len() {
                let l = lits[j];
                // 1. Bitmask equality: `(v & K) == C` or `(v | K) == C`.
                let (ea, eb, is_eq) = Blaster::decode_int_eq(tm, l);
                if ea != NONE && is_eq {
                    let (op_t, c_t) = if tm.ref_at(eb).op == T_INT {
                        (ea, eb)
                    } else if tm.ref_at(ea).op == T_INT {
                        (eb, ea)
                    } else {
                        (NONE, NONE)
                    };
                    if op_t != NONE {
                        let ox = tm.at(op_t);
                        if (ox.op == T_BAND || ox.op == T_BOR) && !exact_w(ox.w) && ox.w <= 64 {
                            let (v, k_t) = if tm.ref_at(ox.b).op == T_INT {
                                (ox.a, ox.b)
                            } else if tm.ref_at(ox.a).op == T_INT {
                                (ox.b, ox.a)
                            } else {
                                (NONE, NONE)
                            };
                            if v != NONE {
                                let xv = tm.at(v);
                                if Blaster::is_leaf(xv.op) && !exact_w(xv.w) && xv.w == ox.w && xv.sg == ox.sg {
                                    let wm = width_mask(xv.w);
                                    let km = bits_of(tm.num_at(k_t), xv.w) & wm;
                                    let cm = bits_of(tm.num_at(c_t), xv.w) & wm;
                                    let mut m0: u64 = 0;
                                    let mut m1: u64 = 0;
                                    let mut bad_mask = false;
                                    if ox.op == T_BAND {
                                        if (cm & ~km & wm) != 0 {
                                            bad_mask = true;
                                        } else {
                                            m1 = km & cm;
                                            m0 = km & ~cm & wm;
                                        }
                                    } else if (cm & km) != km {
                                        bad_mask = true;
                                    } else {
                                        let free_k = ~km & wm;
                                        m1 = free_k & cm;
                                        m0 = free_k & ~cm & wm;
                                    }
                                    if bad_mask {
                                        self.unit(L_FALSE);
                                        self.blit_span.set(j, BLIT_FIXED);
                                        self.s_bd_lo = bd_lo;
                                        self.s_bd_hi = bd_hi;
                                        self.s_bd_m0 = bd_m0;
                                        self.s_bd_m1 = bd_m1;
                                        self.put_v(bd_mj_j);
                                        self.put_v(bd_mj_v);
                                        self.put_v(bd_hi_j);
                                        self.put_v(bd_lo_j);
                                        self.put_v(bd_has_hi);
                                        self.put_v(bd_has_lo);
                                        self.put_v(bd_v);
                                        return self.ok;
                                    }
                                    if (m0 | m1) != 0 {
                                        let n = self.nat_of(tm, v);
                                        if !self.ok {
                                            self.s_bd_lo = bd_lo;
                                            self.s_bd_hi = bd_hi;
                                            self.s_bd_m0 = bd_m0;
                                            self.s_bd_m1 = bd_m1;
                                            self.put_v(bd_mj_j);
                                            self.put_v(bd_mj_v);
                                            self.put_v(bd_hi_j);
                                            self.put_v(bd_lo_j);
                                            self.put_v(bd_has_hi);
                                            self.put_v(bd_has_lo);
                                            self.put_v(bd_v);
                                            return false;
                                        }
                                        if !self.vk.contains_key(&(v as u64 << 16 | n as u64)) {
                                            let mut fi = NONE;
                                            for ui in 0..bd_v.len() {
                                                if bd_v[ui] == v {
                                                    fi = ui as u32;
                                                    break;
                                                }
                                            }
                                            if fi == NONE {
                                                fi = bd_v.len() as u32;
                                                bd_v.push(v);
                                                bd_has_lo.push(0);
                                                bd_has_hi.push(0);
                                                bd_lo_j.push(NONE);
                                                bd_hi_j.push(NONE);
                                                bd_lo.push(0);
                                                bd_hi.push(0);
                                                bd_m0.push(m0);
                                                bd_m1.push(m1);
                                            } else {
                                                let u = fi as usize;
                                                bd_m0.set(u, bd_m0[u] | m0);
                                                bd_m1.set(u, bd_m1[u] | m1);
                                            }
                                            bd_mj_v.push(fi);
                                            bd_mj_j.push(j as u32);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    continue;
                }
                // 2. Order bound: `v < K`, `v <= K`, `K < v`, `K <= v`.
                let t0 = (l >> 3) as u32;
                let sel = l >> 1 & 3;
                let pos0 = (l & 1) != 0;
                let mut v = NONE;
                let mut kt = NONE;
                let mut is_hi = false;
                let mut strict = false;
                if sel == SEL_ATOM {
                    let (t, pos) = Blaster::peel_not(tm, t0, pos0);
                    let x = tm.at(t);
                    if x.op == T_LT || x.op == T_LE {
                        if pos {
                            if tm.ref_at(x.b).op == T_INT {
                                v = x.a;
                                kt = x.b;
                                is_hi = true;
                                strict = x.op == T_LT;
                            } else if tm.ref_at(x.a).op == T_INT {
                                v = x.b;
                                kt = x.a;
                                is_hi = false;
                                strict = x.op == T_LT;
                            }
                        } else if tm.ref_at(x.a).op == T_INT {
                            v = x.b;
                            kt = x.a;
                            is_hi = true;
                            strict = x.op == T_LE;
                        } else if tm.ref_at(x.b).op == T_INT {
                            v = x.a;
                            kt = x.b;
                            is_hi = false;
                            strict = x.op == T_LE;
                        }
                    }
                } else if sel == SEL_LT && pos0 {
                    let x = tm.at(t0);
                    if tm.ref_at(x.b).op == T_INT {
                        v = x.a;
                        kt = x.b;
                        is_hi = true;
                        strict = true;
                    } else if tm.ref_at(x.a).op == T_INT {
                        v = x.b;
                        kt = x.a;
                        is_hi = false;
                        strict = true;
                    }
                } else if sel == SEL_GT && pos0 {
                    let x = tm.at(t0);
                    if tm.ref_at(x.a).op == T_INT {
                        v = x.b;
                        kt = x.a;
                        is_hi = true;
                        strict = true;
                    } else if tm.ref_at(x.b).op == T_INT {
                        v = x.a;
                        kt = x.b;
                        is_hi = false;
                        strict = true;
                    }
                }
                if v == NONE {
                    continue;
                }
                let xv = tm.at(v);
                if !Blaster::is_leaf(xv.op) || exact_w(xv.w) || xv.w > 64 {
                    continue;
                }
                let kn = tm.num_at(kt);
                let mut bound_bits: u64 = 0;
                let mut ok_b = false;
                if !xv.sg {
                    let b_n = if is_hi {
                        if strict {
                            if kn.is_negative() || kn.is_zero() {
                                continue;
                            }
                            kn - Num::one()
                        } else {
                            kn
                        }
                    } else if strict {
                        kn + Num::one()
                    } else {
                        kn
                    };
                    if !b_n.is_negative() && !(u64_val(width_mask(xv.w)) < b_n) {
                        bound_bits = bits_of(b_n, 64);
                        ok_b = true;
                    }
                } else {
                    let (tlo, thi) = Terms::range(xv.w, true);
                    let b_n = if is_hi {
                        if strict {
                            kn - Num::one()
                        } else {
                            kn
                        }
                    } else if strict {
                        kn + Num::one()
                    } else {
                        kn
                    };
                    if !(b_n < tlo) && !(thi < b_n) && fits_i64(&b_n) {
                        bound_bits = b_n.to_i64() as u64;
                        ok_b = true;
                    }
                }
                if !ok_b {
                    continue;
                }
                let n = self.nat_of(tm, v);
                if !self.ok {
                    self.s_bd_lo = bd_lo;
                    self.s_bd_hi = bd_hi;
                    self.s_bd_m0 = bd_m0;
                    self.s_bd_m1 = bd_m1;
                    self.put_v(bd_mj_j);
                    self.put_v(bd_mj_v);
                    self.put_v(bd_hi_j);
                    self.put_v(bd_lo_j);
                    self.put_v(bd_has_hi);
                    self.put_v(bd_has_lo);
                    self.put_v(bd_v);
                    return false;
                }
                if self.vk.contains_key(&(v as u64 << 16 | n as u64)) {
                    continue;
                }
                let mut fi = NONE;
                for ui in 0..bd_v.len() {
                    if bd_v[ui] == v {
                        fi = ui as u32;
                        break;
                    }
                }
                if fi == NONE {
                    fi = bd_v.len() as u32;
                    bd_v.push(v);
                    bd_has_lo.push(0);
                    bd_has_hi.push(0);
                    bd_lo_j.push(NONE);
                    bd_hi_j.push(NONE);
                    bd_lo.push(0);
                    bd_hi.push(0);
                    bd_m0.push(0);
                    bd_m1.push(0);
                }
                let u = fi as usize;
                if is_hi {
                    let better = if bd_has_hi[u] == 0 {
                        true
                    } else if xv.sg {
                        bound_bits as i64 < bd_hi[u] as i64
                    } else {
                        bound_bits < bd_hi[u]
                    };
                    if better {
                        bd_has_hi.set(u, 1);
                        bd_hi.set(u, bound_bits);
                        bd_hi_j.set(u, j as u32);
                    }
                } else {
                    let better = if bd_has_lo[u] == 0 {
                        true
                    } else if xv.sg {
                        bound_bits as i64 > bd_lo[u] as i64
                    } else {
                        bound_bits > bd_lo[u]
                    };
                    if better {
                        bd_has_lo.set(u, 1);
                        bd_lo.set(u, bound_bits);
                        bd_lo_j.set(u, j as u32);
                    }
                }
            }
            for u in 0..bd_v.len() {
                let v = bd_v[u];
                let xv = tm.at(v);
                let w = xv.w as u32;
                let wm = width_mask(xv.w);
                let hlo = bd_has_lo[u] != 0;
                let hhi = bd_has_hi[u] != 0;
                let mut m0 = bd_m0[u];
                let mut m1 = bd_m1[u];
                let mut use_lo = false;
                let mut use_hi = false;
                if !xv.sg {
                    let lo_u = pick(hlo, bd_lo[u], 0u64);
                    let hi_u = pick(hhi, bd_hi[u], wm);
                    if hlo && hhi && lo_u > hi_u {
                        self.unit(L_FALSE);
                        self.blit_span.set(bd_lo_j[u] as usize, BLIT_FIXED);
                        self.blit_span.set(bd_hi_j[u] as usize, BLIT_FIXED);
                        self.s_bd_lo = bd_lo;
                        self.s_bd_hi = bd_hi;
                        self.s_bd_m0 = bd_m0;
                        self.s_bd_m1 = bd_m1;
                        self.put_v(bd_mj_j);
                        self.put_v(bd_mj_v);
                        self.put_v(bd_hi_j);
                        self.put_v(bd_lo_j);
                        self.put_v(bd_has_hi);
                        self.put_v(bd_has_lo);
                        self.put_v(bd_v);
                        return self.ok;
                    }
                    let diff = lo_u ^ hi_u;
                    let ab: u32 = if diff == 0 {
                        0u32
                    } else {
                        64u32 - diff.leading_zeros() as u32
                    };
                    if ab < w {
                        let hi_mask = wm & ~if ab == 0 {
                            0u64
                        } else {
                            (1u64 << ab as u64) - 1
                        };
                        m1 |= hi_mask & lo_u;
                        m0 |= hi_mask & ~lo_u;
                        if hlo && lo_u != 0 {
                            use_lo = true;
                        }
                        if hhi && hi_u != wm {
                            use_hi = true;
                        }
                    }
                } else {
                    let lo_s = bd_lo[u] as i64;
                    let hi_s = bd_hi[u] as i64;
                    if hlo && hhi && lo_s > hi_s {
                        self.unit(L_FALSE);
                        self.blit_span.set(bd_lo_j[u] as usize, BLIT_FIXED);
                        self.blit_span.set(bd_hi_j[u] as usize, BLIT_FIXED);
                        self.s_bd_lo = bd_lo;
                        self.s_bd_hi = bd_hi;
                        self.s_bd_m0 = bd_m0;
                        self.s_bd_m1 = bd_m1;
                        self.put_v(bd_mj_j);
                        self.put_v(bd_mj_v);
                        self.put_v(bd_hi_j);
                        self.put_v(bd_lo_j);
                        self.put_v(bd_has_hi);
                        self.put_v(bd_has_lo);
                        self.put_v(bd_v);
                        return self.ok;
                    }
                    let sbit = 1u64 << (w - 1) as u64;
                    if hlo && lo_s >= 0 {
                        m0 |= sbit;
                        use_lo = true;
                    }
                    if hhi && hi_s < 0 {
                        m1 |= sbit;
                        use_hi = true;
                    }
                    if hlo && hhi && lo_s >= 0 == hi_s >= 0 {
                        let diff = (bd_lo[u] ^ bd_hi[u]) & wm;
                        let ab: u32 = if diff == 0 {
                            0u32
                        } else {
                            64u32 - diff.leading_zeros() as u32
                        };
                        if ab < w {
                            let hi_mask = wm & ~if ab == 0 {
                                0u64
                            } else {
                                (1u64 << ab as u64) - 1
                            };
                            m1 |= hi_mask & bd_lo[u];
                            m0 |= hi_mask & ~bd_lo[u];
                            use_lo = true;
                            use_hi = true;
                        }
                    }
                }
                if (m0 & m1) != 0 {
                    self.unit(L_FALSE);
                    if use_lo {
                        self.blit_span.set(bd_lo_j[u] as usize, BLIT_FIXED);
                    }
                    if use_hi {
                        self.blit_span.set(bd_hi_j[u] as usize, BLIT_FIXED);
                    }
                    for mi in 0..bd_mj_v.len() {
                        if bd_mj_v[mi] as usize == u {
                            self.blit_span.set(bd_mj_j[mi] as usize, BLIT_FIXED);
                        }
                    }
                    self.s_bd_lo = bd_lo;
                    self.s_bd_hi = bd_hi;
                    self.s_bd_m0 = bd_m0;
                    self.s_bd_m1 = bd_m1;
                    self.put_v(bd_mj_j);
                    self.put_v(bd_mj_v);
                    self.put_v(bd_hi_j);
                    self.put_v(bd_lo_j);
                    self.put_v(bd_has_hi);
                    self.put_v(bd_has_lo);
                    self.put_v(bd_v);
                    return self.ok;
                }
                if (m0 | m1) == 0 {
                    continue;
                }
                let n = self.nat_of(tm, v);
                if !self.ok {
                    self.s_bd_lo = bd_lo;
                    self.s_bd_hi = bd_hi;
                    self.s_bd_m0 = bd_m0;
                    self.s_bd_m1 = bd_m1;
                    self.put_v(bd_mj_j);
                    self.put_v(bd_mj_v);
                    self.put_v(bd_hi_j);
                    self.put_v(bd_lo_j);
                    self.put_v(bd_has_hi);
                    self.put_v(bd_has_lo);
                    self.put_v(bd_v);
                    return false;
                }
                let mut rv = self.take_v();
                rv.reserve(n as usize);
                for bi in 0..w {
                    let mask_b = 1u64 << bi as u64;
                    if (m0 & mask_b) != 0 {
                        rv.push(L_FALSE);
                    } else if (m1 & mask_b) != 0 {
                        rv.push(L_TRUE);
                    } else {
                        rv.push(self.fresh());
                    }
                }
                for _bi in w..n {
                    rv.push(L_FALSE);
                }
                self.keep(v, &rv);
                self.put_v(rv);
                self.leaves.push(v);
                if use_lo {
                    self.blit_span.set(bd_lo_j[u] as usize, BLIT_FIXED);
                }
                if use_hi {
                    self.blit_span.set(bd_hi_j[u] as usize, BLIT_FIXED);
                }
                for mi in 0..bd_mj_v.len() {
                    if bd_mj_v[mi] as usize == u {
                        self.blit_span.set(bd_mj_j[mi] as usize, BLIT_FIXED);
                    }
                }
            }
            self.s_bd_lo = bd_lo;
            self.s_bd_hi = bd_hi;
            self.s_bd_m0 = bd_m0;
            self.s_bd_m1 = bd_m1;
            self.put_v(bd_mj_j);
            self.put_v(bd_mj_v);
            self.put_v(bd_hi_j);
            self.put_v(bd_lo_j);
            self.put_v(bd_has_hi);
            self.put_v(bd_has_lo);
            self.put_v(bd_v);
            // Alias unfixed fixed-width leaves equated at top level (same type, or a narrower leaf
            // whose range fits losslessly in the wider leaf, e.g. `u32` widened to `u64`) so both share
            // one set of bit variables with zero equality clauses.
            for j in 0..lits.len() {
                let (a, b, is_eq) = Blaster::decode_int_eq(tm, lits[j]);
                if a == NONE || !is_eq || a == b {
                    continue;
                }
                let xa = tm.at(a);
                let xb = tm.at(b);
                if !Blaster::is_leaf(xa.op) || !Blaster::is_leaf(xb.op) {
                    continue;
                }
                if exact_w(xa.w) || exact_w(xb.w) {
                    continue;
                }
                if xa.w == xb.w && xa.sg == xb.sg {
                    let n = self.nat_of(tm, a);
                    let _ = self.nat_of(tm, b);
                    if !self.ok {
                        return false;
                    }
                    let ka = a as u64 << 16 | n as u64;
                    let kb = b as u64 << 16 | n as u64;
                    let sa = switch self.vk.get(&ka) {
                        Some(v) => *v,
                        None => NONE,
                    };
                    let sb = switch self.vk.get(&kb) {
                        Some(v) => *v,
                        None => NONE,
                    };
                    if sa == NONE && sb == NONE {
                        let mut r = self.take_v();
                        self.fresh_of(xa.w, xa.sg, &mut r);
                        self.keep(a, &r);
                        self.keep(b, &r);
                        self.put_v(r);
                        self.leaves.push(a);
                        self.blit_span.set(j, BLIT_FIXED);
                    } else if sa != NONE && sb == NONE {
                        self.alias_leaf(b, sa, n);
                        self.blit_span.set(j, BLIT_FIXED);
                    } else if sa == NONE && sb != NONE {
                        self.alias_leaf(a, sb, n);
                        self.blit_span.set(j, BLIT_FIXED);
                    }
                    continue;
                }
                // Widening equality `wide == narrow` where every value of `narrow` fits in `wide`.
                let (wide_t, nar_t) = if xb.w < xa.w && (!xb.sg || xa.sg) {
                    (a, b)
                } else if xa.w < xb.w && (!xa.sg || xb.sg) {
                    (b, a)
                } else {
                    continue;
                };
                let xn = tm.at(nar_t);
                let nw = self.nat_of(tm, wide_t);
                let nn = self.nat_of(tm, nar_t);
                if !self.ok {
                    return false;
                }
                let kw = wide_t as u64 << 16 | nw as u64;
                if self.vk.contains_key(&kw) {
                    continue;
                }
                let kn = nar_t as u64 << 16 | nn as u64;
                let s0 = switch self.vk.get(&kn) {
                    Some(v) => *v,
                    None => {
                        let start = self.vecs.len() as u32;
                        let mut rn = self.take_v();
                        self.fresh_of(xn.w, xn.sg, &mut rn);
                        self.keep(nar_t, &rn);
                        self.put_v(rn);
                        self.leaves.push(nar_t);
                        start
                    },
                };
                let mut rw = self.take_v();
                for i in 0..nw {
                    rw.push(self.vecs[(s0 + i.min(nn - 1)) as usize]);
                }
                self.keep(wide_t, &rw);
                self.put_v(rw);
                self.blit_span.set(j, BLIT_FIXED);
            }
            // Alias unfixed fixed-width leaves equated to non-leaf expressions (`ne == nl`, `ne < nl`,
            // or `ne > nl`): eliminates fresh leaf variables and equality clauses for all value bits
            // while letting `assert_eq_int` emit only any high/overflow bit constraints. Two passes
            // prioritize expressions whose operands are not pending candidate leaves so chains like
            // `b == a + 1; a == x & m` alias both `a` and `b`. Blasting `expr` first and re-checking
            // `!vk.contains_key(leaf)` afterwards guarantees acyclicity.
            let mut cand_leaves = self.take_v();
            for j in 0..lits.len() {
                if self.blit_span[j] == BLIT_FIXED {
                    continue;
                }
                let (a, b, is_eq) = Blaster::decode_int_eq(tm, lits[j]);
                if a == NONE || !is_eq || a == b {
                    continue;
                }
                let xa = tm.at(a);
                let xb = tm.at(b);
                if exact_w(xa.w) || exact_w(xb.w) || xa.w > 64 || xa.w != xb.w || xa.sg != xb.sg {
                    continue;
                }
                let la = Blaster::is_leaf(xa.op);
                let lb = Blaster::is_leaf(xb.op);
                if la != lb {
                    let leaf = pick(la, a, b);
                    let xe = if la {
                        xb
                    } else {
                        xa
                    };
                    if xe.op != T_INT {
                        cand_leaves.push(leaf);
                    }
                }
            }
            let ncand = cand_leaves.len();
            for ap in 0..2u32 {
                if ncand == 0 {
                    break;
                }
                for j in 0..lits.len() {
                    if self.blit_span[j] == BLIT_FIXED {
                        continue;
                    }
                    let (a, b, is_eq) = Blaster::decode_int_eq(tm, lits[j]);
                    if a == NONE || !is_eq || a == b {
                        continue;
                    }
                    let xa = tm.at(a);
                    let xb = tm.at(b);
                    if exact_w(xa.w) || exact_w(xb.w) || xa.w > 64 || xa.w != xb.w || xa.sg != xb.sg {
                        continue;
                    }
                    let la = Blaster::is_leaf(xa.op);
                    let lb = Blaster::is_leaf(xb.op);
                    if la == lb {
                        continue;
                    }
                    let (leaf, expr, xl, xe) = if la {
                        (a, b, xa, xb)
                    } else {
                        (b, a, xb, xa)
                    };
                    if xe.op == T_INT {
                        continue;
                    }
                    let nl = self.nat_of(tm, leaf);
                    let ne = self.nat_of(tm, expr);
                    if !self.ok {
                        self.put_v(cand_leaves);
                        return false;
                    }
                    let kl = leaf as u64 << 16 | nl as u64;
                    if self.vk.contains_key(&kl) {
                        continue;
                    }
                    if ap == 0 && !pooled(xe.op) {
                        let dep_a = xe.a != NONE && cand_leaves.contains(&xe.a);
                        let dep_b = !unary_op(xe.op) && xe.b != NONE && cand_leaves.contains(&xe.b);
                        if dep_a || dep_b {
                            continue;
                        }
                    }
                    if !self.run(tm, expr as u64 << 16 | ne as u64) {
                        self.put_v(cand_leaves);
                        return false;
                    }
                    if self.vk.contains_key(&kl) {
                        continue;
                    }
                    if let Some(se_p) = self.vk.get(&(expr as u64 << 16 | ne as u64)) {
                        let se = *se_p;
                        if ne == nl && (xl.sg || self.vecs[(se + ne - 1) as usize] == L_FALSE) {
                            self.alias_leaf(leaf, se, nl);
                            self.blit_span.set(j, BLIT_FIXED);
                        } else {
                            let mut rw = self.take_v();
                            if xl.sg {
                                for i in 0..nl {
                                    rw.push(self.vecs[(se + i.min(ne - 1)) as usize]);
                                }
                            } else {
                                let top = (nl - 1).min(ne);
                                for i in 0..top {
                                    rw.push(self.vecs[(se + i) as usize]);
                                }
                                let sign_e = self.vecs[(se + ne - 1) as usize];
                                if ne < nl - 1 && sign_e == L_FALSE {
                                    for _i in top..nl {
                                        rw.push(L_FALSE);
                                    }
                                } else {
                                    // For unsigned `leaf` when `expr` is narrower with non-constant
                                    // sign bit or wider (`ne >= nl`): force bit `nl - 1` to `L_FALSE`
                                    // and sign-fill any gap below `nl - 1` with `L_FALSE`; `assert_eq_int`
                                    // emits the exact unit constraints on `expr`'s sign/overflow bits.
                                    if ne < nl && sign_e != L_FALSE {
                                        // Drop the sign bit copied at `ne - 1` so it becomes `L_FALSE`.
                                        rw.truncate_copy((ne - 1) as usize);
                                    }
                                    while rw.len() < nl as usize {
                                        rw.push(L_FALSE);
                                    }
                                }
                            }
                            self.keep(leaf, &rw);
                            self.put_v(rw);
                            self.blit_span.set(j, BLIT_FIXED);
                        }
                    }
                }
            }
            self.put_v(cand_leaves);
        }
        for j in 0..lits.len() {
            let l = lits[j];
            if self.bits {
                let (a, b, is_eq) = Blaster::decode_int_eq(tm, l);
                if a != NONE {
                    let ok = if is_eq {
                        self.assert_eq_int(tm, a, b)
                    } else {
                        self.assert_ne_int(tm, a, b)
                    };
                    if !ok {
                        return false;
                    }
                    if self.blit_span[j] != BLIT_FIXED {
                        self.blit_span.set(j, self.last_c0 as u64 << 32 | self.last_c1 as u64);
                    }
                    continue;
                }
            }
            let x = self.lit_for(tm, l);
            if x == NONE {
                return false;
            }
            let c0 = self.cnf.ends_len as u32 + 1;
            self.unit(x);
            let c1 = self.cnf.ends_len as u32 + 1;
            if self.blit_span[j] != BLIT_FIXED {
                self.blit_span.set(j, c0 as u64 << 32 | c1 as u64);
            }
        }
        return self.ok;
    }

    // Decode a top-level integer equality or disequality literal into `(a, b, is_eq)`, or `(NONE, NONE, false)`.
    const fn decode_int_eq(tm: &Terms, l: u64) (u32, u32, bool) {
        if (l >> 1 & 3) != SEL_ATOM {
            return NONE, NONE, false;
        }
        let (t, pos) = Blaster::peel_not(tm, (l >> 3) as u32, (l & 1) != 0);
        let x = tm.at(t);
        if !Blaster::is_cmp(tm, &x) || x.op != T_EQ && x.op != T_NE {
            return NONE, NONE, false;
        }
        return x.a, x.b, x.op == T_EQ && pos || x.op == T_NE && !pos;
    }

    fn alias_leaf(self: &mut Self, dst: u32, src_start: u32, n: u32) {
        let mut r = self.take_v();
        for i in 0..n {
            r.push(self.vecs[(src_start + i) as usize]);
        }
        self.keep(dst, &r);
        self.put_v(r);
    }

    const fn peel_not(tm: &Terms, t0: u32, pos0: bool) (u32, bool) {
        let mut t = t0;
        let mut pos = pos0;
        for _ in 0..WORK_MAX {
            let x = tm.at(t);
            if x.op != T_NOT {
                break;
            }
            t = x.a;
            pos = !pos;
        }
        return (t, pos);
    }

    // Whether integer op `op` is built as an opaque unknown leaf in `build`.
    const fn is_leaf(op: u8) bool {
        if op == T_INT || op == T_ADD || op == T_SUB || op == T_MUL || op == T_NEG {
            return false;
        }
        if op == T_DIV || op == T_REM || op == T_BAND || op == T_BOR || op == T_BXOR {
            return false;
        }
        if op == T_SHL || op == T_SHR || op == T_BNOT || op == T_CAST || op == T_ORD || op == T_CLZ || float_op(op) {
            return false;
        }
        return true;
    }

    // If `t` is an integer constant or a leaf already fixed to constant bits, copy its bits into `out`.
    fn const_bits(self: &mut Self, tm: &Terms, t: u32, out: &mut Vector<u32>) bool {
        let x = tm.at(t);
        if x.op == T_INT {
            let n = self.nat_of(tm, t);
            if !self.ok {
                return false;
            }
            out.clear_copy();
            for i in 0..n {
                out.push(pick(num_bit(tm.num(&x), i), L_TRUE, L_FALSE));
            }
            return true;
        }
        if exact_w(x.w) {
            return false;
        }
        if !Blaster::is_leaf(x.op) {
            return false;
        }
        if let Some(n0) = self.nat.get(&t) {
            let n = *n0;
            if let Some(s0) = self.vk.get(&(t as u64 << 16 | n as u64)) {
                let s = (*s0) as usize;
                let n_u = n as usize;
                let vp = self.vecs.as_slice();
                let mut i: usize = 0;
                while i + 4 <= n_u {
                    if simd::reduce_max(simd::load::<u32, 4>(vp, s + i)) > L_FALSE {
                        return false;
                    }
                    i += 4;
                }
                while i < n_u {
                    if vp[s + i] > L_FALSE {
                        return false;
                    }
                    i += 1;
                }
                vec_prep_u32(out, n_u);
                simd_copy_u32(out.as_mut_slice(), vp[s..s + n_u]);
                return true;
            }
        }
        return false;
    }

    // Fix integer leaf `leaf` to the two's-complement constant bits `kv`.
    // Returns 0 (unchanged), 1 (newly fixed), 2 (contradiction; emitted L_FALSE), 3 (not ok).
    fn fix_leaf(self: &mut Self, tm: &Terms, leaf: u32, kv: &Vector<u32>) u8 {
        let x = tm.at(leaf);
        if exact_w(x.w) {
            self.ok = false;
            return 3;
        }
        let nl = self.nat_of(tm, leaf);
        if !self.ok {
            return 3;
        }
        let nr = kv.len() as u32;
        let sbit = kv[(nr - 1) as usize];
        let mut fits = x.sg || sbit == L_FALSE;
        if fits && nr > nl {
            for i in nl - 1..nr {
                if kv[i as usize] != sbit {
                    fits = false;
                    break;
                }
            }
        }
        if !fits {
            self.unit(L_FALSE);
            return 2;
        }
        let key = leaf as u64 << 16 | nl as u64;
        if let Some(s0) = self.vk.get(&key) {
            let s = *s0;
            for i in 0..nl {
                if self.vecs[(s + i) as usize] != kv[i.min(nr - 1) as usize] {
                    self.unit(L_FALSE);
                    return 2;
                }
            }
            return 0;
        }
        let mut r = self.take_v();
        for i in 0..nl {
            r.push(kv[i.min(nr - 1) as usize]);
        }
        self.keep(leaf, &r);
        self.put_v(r);
        self.leaves.push(leaf);
        return 1;
    }

    // Assert integer `a == b` directly as unit / binary bitwise clauses.
    fn assert_eq_int(self: &mut Self, tm: &Terms, a: u32, b: u32) bool {
        let n = self.nat_of(tm, a).max(self.nat_of(tm, b));
        if !self.ok || !self.run(tm, a as u64 << 16 | n as u64) || !self.run(tm, b as u64 << 16 | n as u64) {
            return false;
        }
        let mut p = replace(&mut self.s_p, Vector::<u32>::new());
        let mut q = replace(&mut self.s_q, Vector::<u32>::new());
        self.get(tm, a, n, &mut p);
        self.get(tm, b, n, &mut q);
        self.last_c0 = self.cnf.ends_len as u32 + 1;
        let mut clash = false;
        let nu = n as usize;
        let pp = p.as_slice();
        let qp = q.as_slice();
        let zero4 = Simd::<u32, 4>::splat(0);
        let mut i: usize = 0;
        while i < nu {
            if i + 4 <= nu {
                let vp = simd::load::<u32, 4>(pp, i);
                let vq = simd::load::<u32, 4>(qp, i);
                let diff = vp ^ vq;
                if simd::reduce_or(diff.bitcast::<u64, 2>()) == 0 {
                    i += 4;
                    continue;
                }
                let mut ne = diff.not_equal(zero4).to_bits();
                while ne != 0 {
                    let lane = ne.trailing_zeros();
                    ne &= ne - 1;
                    let pi = vp[lane];
                    let qi = vq[lane];
                    if pi == (qi ^ 1) {
                        self.unit(L_FALSE);
                        clash = true;
                        break;
                    }
                    if qi == L_TRUE {
                        self.unit(pi);
                    } else if qi == L_FALSE {
                        self.unit(pi ^ 1);
                    } else if pi == L_TRUE {
                        self.unit(qi);
                    } else if pi == L_FALSE {
                        self.unit(qi ^ 1);
                    } else {
                        self.cnf.push_binary(pi ^ 1, qi);
                        self.cnf.push_binary(pi, qi ^ 1);
                    }
                }
                if clash {
                    break;
                }
                i += 4;
                continue;
            }
            let pi = p[i];
            let qi = q[i];
            i += 1;
            if pi == qi {
                continue;
            }
            if pi == (qi ^ 1) {
                self.unit(L_FALSE);
                clash = true;
                break;
            }
            if qi == L_TRUE {
                self.unit(pi);
            } else if qi == L_FALSE {
                self.unit(pi ^ 1);
            } else if pi == L_TRUE {
                self.unit(qi);
            } else if pi == L_FALSE {
                self.unit(qi ^ 1);
            } else {
                self.cnf.push_binary(pi ^ 1, qi);
                self.cnf.push_binary(pi, qi ^ 1);
            }
        }
        self.last_c1 = self.cnf.ends_len as u32 + 1;
        self.s_p = p;
        self.s_q = q;
        if !clash && self.cnf.lits_len > CNF_MAX {
            self.ok = false;
        }
        return self.ok;
    }

    // Assert integer `a != b` directly as one clause `[d_0, ..., d_{n-1}]` where `d_i = p[i] ^ q[i]`.
    fn assert_ne_int(self: &mut Self, tm: &Terms, a: u32, b: u32) bool {
        let n = self.nat_of(tm, a).max(self.nat_of(tm, b));
        if !self.ok || !self.run(tm, a as u64 << 16 | n as u64) || !self.run(tm, b as u64 << 16 | n as u64) {
            return false;
        }
        let mut p = replace(&mut self.s_p, Vector::<u32>::new());
        let mut q = replace(&mut self.s_q, Vector::<u32>::new());
        let mut c = replace(&mut self.s_c, Vector::<u32>::new());
        self.get(tm, a, n, &mut p);
        self.get(tm, b, n, &mut q);
        c.clear_copy();
        let mut done = false;
        let mut res = false;
        let nu = n as usize;
        let pp = p.as_slice();
        let qp = q.as_slice();
        let zero4 = Simd::<u32, 4>::splat(0);
        let mut i: usize = 0;
        while i < nu {
            if i + 4 <= nu {
                let vp = simd::load::<u32, 4>(pp, i);
                let vq = simd::load::<u32, 4>(qp, i);
                let diff = vp ^ vq;
                if simd::reduce_or(diff.bitcast::<u64, 2>()) == 0 {
                    i += 4;
                    continue;
                }
                let mut ne = diff.not_equal(zero4).to_bits();
                while ne != 0 {
                    let lane = ne.trailing_zeros();
                    ne &= ne - 1;
                    let d = self.xor2(vp[lane], vq[lane]);
                    if !self.ok {
                        done = true;
                        res = false;
                        break;
                    }
                    if d == L_TRUE {
                        done = true;
                        res = true;
                        break;
                    }
                    if d != L_FALSE {
                        c.push(d);
                    }
                }
                if done {
                    break;
                }
                i += 4;
                continue;
            }
            let d = self.xor2(p[i], q[i]);
            i += 1;
            if !self.ok {
                done = true;
                res = false;
                break;
            }
            if d == L_TRUE {
                done = true;
                res = true;
                break;
            }
            if d != L_FALSE {
                c.push(d);
            }
        }
        self.last_c0 = 0;
        self.last_c1 = 0;
        if !done {
            self.last_c0 = self.cnf.ends_len as u32 + 1;
            if c.len() == 0 {
                self.unit(L_FALSE);
            } else {
                self.cnf.extend_clause(&c);
                if self.cnf.lits_len > CNF_MAX {
                    self.ok = false;
                }
            }
            self.last_c1 = self.cnf.ends_len as u32 + 1;
            res = self.ok;
        }
        self.s_p = p;
        self.s_q = q;
        self.s_c = c;
        return res;
    }

    pub(package) fn unit(self: &mut Self, l: u32) {
        self.cnf.push_unit(l);
    }

    // The clause of the negations of theory literals `lits`; false when one has no variable.
    pub(package) fn negation(self: &mut Self, tm: &Terms, lits: &Vector<u64>) bool {
        let mut c = replace(&mut self.s_c, Vector::<u32>::new());
        c.clear_copy();
        let mut ok = true;
        for j in 0..lits.len() {
            let x = self.lit_for(tm, lits[j]);
            if x == NONE {
                ok = false;
                break;
            }
            c.push(x ^ 1);
        }
        if ok {
            self.cnf.extend_clause(&c);
        }
        self.s_c = c;
        return ok;
    }

    // The SAT literal of theory literal `l`, NONE when it has none. In the skeleton an atom's
    // variables exist once the formula that holds it is encoded.
    pub(package) fn lit_for(self: &mut Self, tm: &Terms, l: u64) u32 {
        let t = (l >> 3) as u32;
        let sel = l >> 1 & 3;
        let neg = (l & 1) == 0;
        let x = if sel == SEL_ATOM {
            self.form(tm, t)
        } else if !self.bits {
            switch self.atoms.get(&(t as u64 << 2 | sel)) {
                Some(v) => *v << 1,
                None => NONE,
            }
        } else {
            let y = tm.at(t);
            if !(y.op == T_EQ || y.op == T_NE) || !tm.is_int(y.a) || !tm.is_int(y.b) {
                return NONE;
            }
            let (p, q) = pick(sel == SEL_LT, (y.a, y.b), (y.b, y.a));
            self.less(tm, p, q)
        };
        if x == NONE || !self.ok {
            return NONE;
        }
        return x ^ neg as u32;
    }

    // The literal of formula `t`, NONE past a bound.
    fn form(self: &mut Self, tm: &Terms, t: u32) u32 {
        if !self.run(tm, t as u64 << 16 | KB as u64) {
            return NONE;
        }
        return *self.fm.get(&t).unwrap();
    }

    // `p < q` for integers, as a comparator of their bits.
    fn less(self: &mut Self, tm: &Terms, p: u32, q: u32) u32 {
        let n = self.nat_of(tm, p).max(self.nat_of(tm, q));
        if !self.run(tm, p as u64 << 16 | n as u64) || !self.run(tm, q as u64 << 16 | n as u64) {
            return NONE;
        }
        let mut x = replace(&mut self.s_p, Vector::<u32>::new());
        let mut y = replace(&mut self.s_q, Vector::<u32>::new());
        self.get(tm, p, n, &mut x);
        self.get(tm, q, n, &mut y);
        let res = self.slt(&x, &y);
        self.s_p = x;
        self.s_q = y;
        return res;
    }

    // The bits of leaf `t` (its type's width and a sign) into `out`.
    pub(package) fn leaf_bits(self: &Self, t: u32, out: &mut Vector<u32>) {
        let n = (*self.nat.get(&t).unwrap()) as usize;
        let s = (*self.vk.get(&(t as u64 << 16 | n as u64)).unwrap()) as usize;
        vec_prep_u32(out, n);
        simd_copy_u32(out.as_mut_slice(), self.vecs.as_slice()[s..s + n]);
    }

    // Verify that `model` satisfies every clause of `cnf` and keeps variable 0 true.
    const fn verify_model(cnf: &Cnf, model: &Vector<bool>) bool {
        if model.len() < cnf.nv as usize || !model[0] {
            return false;
        }
        let ep = cnf.ends_slice();
        let lp = cnf.lits_slice();
        let mp = model.as_slice();
        let mut s: u32 = 0;
        for ci in 0..cnf.ends_len {
            let e = ep[ci];
            let mut ok = false;
            for j in s as usize..e as usize {
                let l = lp[j];
                if mp[(l >> 1) as usize] == ((l & 1) == 0) {
                    ok = true;
                    break;
                }
            }
            if !ok {
                return false;
            }
            s = e;
        }
        return true;
    }

    // Deterministic 128-lane (`u64x2`) bit-parallel circuit simulation. Tries up to 256 structured
    // and SplitMix64 leaf assignments, evaluates recorded gates in topological order, checks all
    // CNF clauses in bit-parallel, and scalar-verifies any winning assignment before returning true.
    pub(package) fn simulate(self: &Self, val: &mut Vector<u64x2>, model: &mut Vector<bool>) bool {
        let nv = self.cnf.nv as usize;
        if !self.bits || nv == 0 || self.cnf.nv > SIM_MAX_VARS || self.cnf.lits_len > SIM_MAX_LITS {
            return false;
        }
        let ones = u64x2::splat(u64::MAX);
        let zeros = u64x2::splat(0u64);
        let two_batches = self.cnf.nv <= 8192;
        let dag_len = self.dag.len();
        let dp = self.dag.as_slice();
        let ep_all = self.cnf.ends_slice();
        let lp_all = self.cnf.lits_slice();
        let ends_len = self.cnf.ends_len.min(ep_all.len());
        let lits_len = self.cnf.lits_len.min(lp_all.len());
        let ep = ep_all[0..ends_len];
        let lp = lp_all[0..lits_len];
        let units_len = self.cnf.units.len();
        let up = self.cnf.units.as_slice();
        let bseed0 = (nv as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
        let pol: [u64x2; 2] = [zeros, ones];
        if two_batches {
            let need = nv * 2;
            val.assign_fill(need, zeros);
            let vp = val.index_range_mut(0..need);
            vp[0] = ones;
            vp[1] = ones;
            for gi in 0..dag_len {
                let oi = (dp[gi].out_op & 0x3FFFFFFFu32) as usize * 2;
                if likely(oi < need) {
                    vp[oi] = ones;
                }
            }
            let bseed1 = 0xD1B54A32D192ED03u64 ^ bseed0;
            for v in 1..nv {
                let vi = v * 2;
                if vp[vi][0] != 0 {
                    continue;
                }
                let vh = (v as u64).wrapping_mul(0xBF58476D1CE4E5B9u64);
                let s0 = smix64(bseed0 ^ vh);
                let s1 = smix64(s0);
                vp[vi] = u64x2::from_array([s0 & ~1u64 | (v & 1) as u64, s1]);
                let t0 = smix64(bseed1 ^ vh);
                let t1 = smix64(t0);
                vp[vi + 1] = u64x2::from_array([t0, t1]);
            }
            for j in 0..self.leaves.len() {
                let t = self.leaves[j];
                let n = *self.nat.get(&t).unwrap();
                let start = *self.vk.get(&(t as u64 << 16 | n as u64)).unwrap();
                if self.vecs[start as usize] <= L_FALSE {
                    continue;
                }
                let sg = self.vecs[(start + n - 1) as usize] > L_FALSE;
                let w = pick(sg, n, n - 1);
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
                let edges: [u64; 16] = [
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
                let lh = (jj + 1).wrapping_mul(0x94D049BB133111EBu64);
                let lseed0 = bseed0 ^ lh;
                let lseed1 = bseed1 ^ lh;
                let mut sign4_0: u64 = 0;
                let mut sign8_0: u64 = 0;
                let mut sign12_0: u64 = 0;
                let mut sign4_1: u64 = 0;
                let mut sign12_1: u64 = 0;
                for b in 0..w {
                    let lit = self.vecs[(start + b) as usize];
                    let v = (lit >> 1) as usize;
                    if v == 0 {
                        continue;
                    }
                    let bh = (b as u64).wrapping_mul(0x517CC1B727220A95u64);
                    let r0 = smix64(lseed0 ^ bh);
                    let r1 = smix64(r0 ^ 0xA0761D6478BD642Fu64);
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
                            sign4_0 = bits;
                        }
                        bits
                    } else if sg {
                        sign4_0
                    } else {
                        0u64
                    };
                    let m8 = if b < 8 {
                        let bits = r0 & 0x0000FFFF00000000u64;
                        if b == 7 {
                            sign8_0 = bits;
                        }
                        bits
                    } else if sg {
                        sign8_0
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
                            sign12_0 = bits;
                        }
                        bits
                    } else if sg {
                        sign12_0
                    } else {
                        0u64
                    };
                    let vi = v * 2;
                    vp[vi] = u64x2::from_array([m16 | m4 | m8 | mhi, r1]);
                    let q0 = smix64(lseed1 ^ bh);
                    let q1 = smix64(q0 ^ 0xA0761D6478BD642Fu64);
                    let ml = if w == 32 && !sg {
                        if b == 31 {
                            0u64
                        } else if b == 30 {
                            0x00000000FFFF0000u64
                        } else if b >= 26 && b <= 29 {
                            0x000000000000FFFFu64
                        } else {
                            q0 & 0x00000000FFFFFFFFu64
                        }
                    } else if w == 64 && !sg {
                        if b == 63 {
                            0u64
                        } else if b == 62 {
                            0x00000000FFFF0000u64
                        } else if b >= 55 && b <= 61 {
                            0x000000000000FFFFu64
                        } else {
                            q0 & 0x00000000FFFFFFFFu64
                        }
                    } else if b < 6 {
                        let bits = q0 & 0x00000000FFFFFFFFu64;
                        if b == 5 {
                            sign4_1 = bits;
                        }
                        bits
                    } else if sg {
                        sign4_1
                    } else {
                        0u64
                    };
                    let mh = if b < 12 {
                        let bits = q0 & 0xFFFFFFFF00000000u64;
                        if b == 11 {
                            sign12_1 = bits;
                        }
                        bits
                    } else if sg {
                        sign12_1
                    } else {
                        0u64
                    };
                    vp[vi + 1] = u64x2::from_array([ml | mh, q1]);
                }
            }
            for ui in 0..units_len {
                let l = up[ui] as u32;
                let vi = (l & ~1u32) as usize;
                if vi != 0 {
                    let uv = pick((l & 1) == 0, ones, zeros);
                    vp[vi] = uv;
                    vp[vi + 1] = uv;
                }
            }
            for gi in 0..dag_len {
                let g = dp[gi];
                let ai = (g.a & ~1u32) as usize;
                let bi = (g.b & ~1u32) as usize;
                let oi = ((g.out_op & 0x3FFFFFFFu32) << 1) as usize;
                if unlikely(ai.max(bi).max(oi) + 1 >= need) {
                    continue;
                }
                let ma = pol[(g.a & 1) as usize];
                let mb = pol[(g.b & 1) as usize];
                let va0 = vp[ai] ^ ma;
                let va1 = vp[ai + 1] ^ ma;
                let vb0 = vp[bi] ^ mb;
                let vb1 = vp[bi + 1] ^ mb;
                let op = (g.out_op >> 30) as u8;
                if op == GATE_AND {
                    vp[oi] = va0 & vb0;
                    vp[oi + 1] = va1 & vb1;
                } else if op == GATE_XOR {
                    vp[oi] = va0 ^ vb0;
                    vp[oi + 1] = va1 ^ vb1;
                } else {
                    let ci_ix = (g.c & ~1u32) as usize;
                    if unlikely(ci_ix + 1 >= need) {
                        continue;
                    }
                    let mc = pol[(g.c & 1) as usize];
                    let vc0 = vp[ci_ix] ^ mc;
                    let vc1 = vp[ci_ix + 1] ^ mc;
                    if op == GATE_MUX {
                        vp[oi] = vc0 ^ va0 & (vb0 ^ vc0);
                        vp[oi + 1] = vc1 ^ va1 & (vb1 ^ vc1);
                    } else {
                        vp[oi] = va0 & vb0 | vc0 & (va0 | vb0);
                        vp[oi + 1] = va1 & vb1 | vc1 & (va1 | vb1);
                    }
                }
            }
            let mut alive0 = ones;
            let mut alive1 = ones;
            let mut ci = ends_len;
            while ci > 0 {
                ci -= 1;
                let s = if ci == 0 {
                    0usize
                } else {
                    ep[ci - 1] as usize
                };
                let e = ep[ci] as usize;
                if unlikely(s > e || e > lits_len) {
                    continue;
                }
                let cl = lp[s..e];
                let clen = cl.len();
                if clen == 3 {
                    let l0 = cl[0];
                    let l1 = cl[1];
                    let l2 = cl[2];
                    let i0 = (l0 & ~1u32) as usize;
                    let i1 = (l1 & ~1u32) as usize;
                    let i2 = (l2 & ~1u32) as usize;
                    if likely(i0.max(i1).max(i2) + 1 < need) {
                        let m0 = pol[(l0 & 1) as usize];
                        let m1 = pol[(l1 & 1) as usize];
                        let m2 = pol[(l2 & 1) as usize];
                        alive0 = alive0 & (vp[i0] ^ m0 | vp[i1] ^ m1 | vp[i2] ^ m2);
                        alive1 = alive1 & (vp[i0 + 1] ^ m0 | vp[i1 + 1] ^ m1 | vp[i2 + 1] ^ m2);
                    }
                } else if clen == 2 {
                    let l0 = cl[0];
                    let l1 = cl[1];
                    let i0 = (l0 & ~1u32) as usize;
                    let i1 = (l1 & ~1u32) as usize;
                    if likely(i0.max(i1) + 1 < need) {
                        let m0 = pol[(l0 & 1) as usize];
                        let m1 = pol[(l1 & 1) as usize];
                        alive0 = alive0 & (vp[i0] ^ m0 | vp[i1] ^ m1);
                        alive1 = alive1 & (vp[i0 + 1] ^ m0 | vp[i1 + 1] ^ m1);
                    }
                } else {
                    let mut sat0 = zeros;
                    let mut sat1 = zeros;
                    for j in 0..clen {
                        let l = cl[j];
                        let li = (l & ~1u32) as usize;
                        if likely(li + 1 < need) {
                            let ml = pol[(l & 1) as usize];
                            sat0 = sat0 | vp[li] ^ ml;
                            sat1 = sat1 | vp[li + 1] ^ ml;
                        }
                    }
                    alive0 = alive0 & sat0;
                    alive1 = alive1 & sat1;
                }
                if simd::reduce_or(alive0 | alive1) == 0 {
                    break;
                }
            }
            if alive0[0] != 0 || alive0[1] != 0 {
                let word: usize = pick(alive0[0] != 0, 0, 1);
                let bit = alive0[word].trailing_zeros() as u64;
                model.clear_copy();
                model.reserve(nv);
                for v in 0..nv {
                    model.push((vp[v * 2][word] >> bit & 1) != 0);
                }
                if Blaster::verify_model(&self.cnf, model) {
                    return true;
                }
            }
            if alive1[0] != 0 || alive1[1] != 0 {
                let word: usize = pick(alive1[0] != 0, 0, 1);
                let bit = alive1[word].trailing_zeros() as u64;
                model.clear_copy();
                model.reserve(nv);
                for v in 0..nv {
                    model.push((vp[v * 2 + 1][word] >> bit & 1) != 0);
                }
                if Blaster::verify_model(&self.cnf, model) {
                    return true;
                }
            }
            return false;
        }
        val.assign_fill(nv, zeros);
        let vp = val.index_range_mut(0..nv);
        vp[0] = ones;
        for gi in 0..dag_len {
            let oi = (dp[gi].out_op & 0x3FFFFFFFu32) as usize;
            if likely(oi < nv) {
                vp[oi] = ones;
            }
        }
        for v in 1..nv {
            if vp[v][0] != 0 {
                continue;
            }
            let s0 = smix64(bseed0 ^ (v as u64).wrapping_mul(0xBF58476D1CE4E5B9u64));
            let s1 = smix64(s0);
            vp[v] = u64x2::from_array([s0 & ~1u64 | (v & 1) as u64, s1]);
        }
        for j in 0..self.leaves.len() {
            let t = self.leaves[j];
            let n = *self.nat.get(&t).unwrap();
            let start = *self.vk.get(&(t as u64 << 16 | n as u64)).unwrap();
            if self.vecs[start as usize] <= L_FALSE {
                continue;
            }
            let sg = self.vecs[(start + n - 1) as usize] > L_FALSE;
            let w = pick(sg, n, n - 1);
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
            let edges: [u64; 16] = [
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
            let lseed = bseed0 ^ (jj + 1).wrapping_mul(0x94D049BB133111EBu64);
            let mut sign4: u64 = 0;
            let mut sign8: u64 = 0;
            let mut sign12: u64 = 0;
            for b in 0..w {
                let lit = self.vecs[(start + b) as usize];
                let v = (lit >> 1) as usize;
                if v == 0 {
                    continue;
                }
                let r0 = smix64(lseed ^ (b as u64).wrapping_mul(0x517CC1B727220A95u64));
                let r1 = smix64(r0 ^ 0xA0761D6478BD642Fu64);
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
                        sign4 = bits;
                    }
                    bits
                } else if sg {
                    sign4
                } else {
                    0u64
                };
                let m8 = if b < 8 {
                    let bits = r0 & 0x0000FFFF00000000u64;
                    if b == 7 {
                        sign8 = bits;
                    }
                    bits
                } else if sg {
                    sign8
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
                        sign12 = bits;
                    }
                    bits
                } else if sg {
                    sign12
                } else {
                    0u64
                };
                vp[v] = u64x2::from_array([m16 | m4 | m8 | mhi, r1]);
            }
        }
        for ui in 0..units_len {
            let l = up[ui] as u32;
            let v = (l >> 1) as usize;
            if v != 0 {
                vp[v] = pick((l & 1) == 0, ones, zeros);
            }
        }
        for gi in 0..dag_len {
            let g = dp[gi];
            let ai = (g.a >> 1) as usize;
            let bi = (g.b >> 1) as usize;
            let oi = (g.out_op & 0x3FFFFFFFu32) as usize;
            if unlikely(ai.max(bi).max(oi) >= nv) {
                continue;
            }
            let va = vp[ai] ^ pol[(g.a & 1) as usize];
            let vb = vp[bi] ^ pol[(g.b & 1) as usize];
            let op = (g.out_op >> 30) as u8;
            let out = if op == GATE_AND {
                va & vb
            } else if op == GATE_XOR {
                va ^ vb
            } else {
                let ci_ix = (g.c >> 1) as usize;
                if unlikely(ci_ix >= nv) {
                    continue;
                }
                let vc = vp[ci_ix] ^ pol[(g.c & 1) as usize];
                if op == GATE_MUX {
                    vc ^ va & (vb ^ vc)
                } else {
                    va & vb | vc & (va | vb)
                }
            };
            vp[oi] = out;
        }
        let mut alive = ones;
        let mut ci = ends_len;
        while ci > 0 {
            ci -= 1;
            let s = if ci == 0 {
                0usize
            } else {
                ep[ci - 1] as usize
            };
            let e = ep[ci] as usize;
            if unlikely(s > e || e > lits_len) {
                continue;
            }
            let cl = lp[s..e];
            let clen = cl.len();
            if clen == 3 {
                let l0 = cl[0];
                let l1 = cl[1];
                let l2 = cl[2];
                let i0 = (l0 >> 1) as usize;
                let i1 = (l1 >> 1) as usize;
                let i2 = (l2 >> 1) as usize;
                if likely(i0.max(i1).max(i2) < nv) {
                    alive = alive & (vp[i0] ^ pol[(l0 & 1) as usize] | vp[i1] ^ pol[(l1 & 1) as usize] | vp[i2] ^ pol[(l2 & 1) as usize]);
                }
            } else if clen == 2 {
                let l0 = cl[0];
                let l1 = cl[1];
                let i0 = (l0 >> 1) as usize;
                let i1 = (l1 >> 1) as usize;
                if likely(i0.max(i1) < nv) {
                    alive = alive & (vp[i0] ^ pol[(l0 & 1) as usize] | vp[i1] ^ pol[(l1 & 1) as usize]);
                }
            } else {
                let mut sat = zeros;
                for j in 0..clen {
                    let l = cl[j];
                    let vi = (l >> 1) as usize;
                    if likely(vi < nv) {
                        let v = vp[vi] ^ pol[(l & 1) as usize];
                        sat = sat | v;
                    }
                }
                alive = alive & sat;
            }
            if simd::reduce_or(alive) == 0 {
                break;
            }
        }
        if alive[0] != 0 || alive[1] != 0 {
            let word: usize = pick(alive[0] != 0, 0, 1);
            let bit = alive[word].trailing_zeros() as u64;
            model.clear_copy();
            model.reserve(nv);
            for v in 0..nv {
                model.push((vp[v][word] >> bit & 1) != 0);
            }
            if Blaster::verify_model(&self.cnf, model) {
                return true;
            }
        }
        return false;
    }

    // ---- the work list: each demand after the ones it reads -----------------------------------

    fn run(self: &mut Self, tm: &Terms, d0: u64) bool {
        self.work.clear_copy();
        self.work.push(d0);
        for _s in 0..WORK_MAX {
            if !self.ok {
                return false;
            }
            if self.work.len() == 0 {
                return true;
            }
            let d = self.work[self.work.len() - 1];
            // An exact integer of a specification has bits where its value is bounded (`nat_of`): a
            // number of fixed-width values, constants and their sums, differences, products, quotients
            // and remainders.
            if (d & 0xFFFF) as u32 != KB && exact_w(tm.at((d >> 16) as u32).w) {
                let _ = self.nat_of(tm, (d >> 16) as u32);
                if !self.ok {
                    return false;
                }
            }
            if self.done(tm, d) {
                let _ = self.work.pop();
                continue;
            }
            self.dep.clear_copy();
            self.deps(tm, d);
            let mut pushed = false;
            for j in 0..self.dep.len() {
                let e = self.dep[j];
                if !self.done(tm, e) {
                    self.work.push(e);
                    pushed = true;
                }
            }
            if pushed {
                continue;
            }
            let _ = self.work.pop();
            self.build(tm, d);
        }
        return false;
    }

    // Whether integer `t`'s bits are cut to the width asked: a sum, difference, negation or product
    // whose high bits are not read is built only to that width.
    const fn cut(op: u8) bool {
        return op == T_ADD || op == T_SUB || op == T_NEG || op == T_MUL;
    }

    // The width the bits of `t` are kept at when `k` are asked.
    fn width(self: &mut Self, tm: &Terms, t: u32, k: u32) u32 {
        let n = self.nat_of(tm, t);
        return if Blaster::cut(tm.at(t).op) {
            n.min(k)
        } else {
            n
        };
    }

    fn done(self: &mut Self, tm: &Terms, d: u64) bool {
        let t = (d >> 16) as u32;
        let k = (d & 0xFFFF) as u32;
        if k == KB {
            return self.fm.contains_key(&t);
        }
        let kk = self.width(tm, t, k);
        return self.vk.contains_key(&(t as u64 << 16 | kk as u64));
    }

    fn need(self: &mut Self, t: u32, k: u32) {
        self.dep.push(t as u64 << 16 | k as u64);
    }

    const fn is_cmp(tm: &Terms, x: &Term) bool {
        return (x.op == T_LT || x.op == T_LE || x.op == T_EQ || x.op == T_NE) && tm.is_int(x.a) && tm.is_int(x.b);
    }

    fn is_pow2_const(tm: &Terms, t: u32) bool {
        let x = tm.ref_at(t);
        if x.op != T_INT {
            return false;
        }
        let k = tm.num(x);
        if k.is_zero() {
            return true;
        }
        if !fits_i64(&k) {
            return false;
        }
        let v = k.to_i64();
        let av = if v < 0 {
            v.wrapping_neg() as u64
        } else {
            v as u64
        };
        return (av & av - 1) == 0;
    }

    const fn is_refined(self: &Self, t: u32, kk: u32) bool {
        for i in 0..self.abst.len() {
            let e = self.abst[i];
            if e.t == t && e.kk == kk {
                return e.refined;
            }
        }
        return false;
    }

    const fn is_sym_pow2_term(tm: &Terms, t0: u32) bool {
        let mut t = t0;
        for _ in 0..4 {
            let x = tm.ref_at(t);
            if x.op == T_CAST && !tm.is_bool(x.a) {
                let xa = tm.ref_at(x.a);
                if !xa.sg && !exact_w(xa.w) && (exact_w(x.w) || x.w > xa.w || !x.sg && x.w == xa.w) {
                    t = x.a;
                    continue;
                }
            }
            break;
        }
        let x = tm.ref_at(t);
        if x.op != T_SHL || x.sg || exact_w(x.w) {
            return false;
        }
        let base = tm.ref_at(x.a);
        return base.op == T_INT && tm.num(base) == Num::one();
    }

    fn should_abstract(self: &Self, tm: &Terms, t: u32, x: &Term, kk: u32) bool {
        if !self.bits || !self.abst_on {
            return false;
        }
        if x.op == T_DIV || x.op == T_REM {
            return (x.w >= 12 || exact_w(x.w)) && !Blaster::is_pow2_const(tm, x.b) && !self.is_refined(t, kk);
        }
        if x.op == T_MUL {
            return kk >= 64 && tm.ref_at(x.a).op != T_INT && tm.ref_at(x.b).op != T_INT && !Blaster::is_sym_pow2_term(
                tm,
                x.a,
            ) && !Blaster::is_sym_pow2_term(tm, x.b) && !self.is_refined(t, kk);
        }
        return false;
    }

    pub(package) const fn has_unrefined(self: &Self) bool {
        for i in 0..self.abst.len() {
            if !self.abst[i].refined {
                return true;
            }
        }
        return false;
    }

    // Lookup the stored bit-vector slice start and width for term `t`, or `(0, 0)` if not yet blasted.
    pub(package) fn term_bits(self: &mut Self, tm: &Terms, t: u32, k: u32, out: &mut Vector<u32>) bool {
        out.clear_copy();
        let kk = self.width(tm, t, k);
        if let Some(s) = self.vk.get(&(t as u64 << 16 | kk as u64)) {
            let start = (*s) as usize;
            for i in 0..k {
                out.push(self.vecs[start + i.min(kk - 1) as usize]);
            }
            return true;
        }
        return false;
    }

    // Refine abstracted entry `idx` in-place: blast its real circuit and bind its bits to the fresh output.
    pub(package) fn refine_one(self: &mut Self, tm: &Terms, idx: usize) bool {
        if idx >= self.abst.len() || self.abst[idx].refined {
            return self.ok;
        }
        self.abst.index_mut(idx).refined = true;
        self.has_nonlin = true;
        let e = self.abst[idx];
        let x = tm.at(e.t);
        if x.op == T_MUL {
            if !self.run(tm, x.a as u64 << 16 | e.kk as u64) || !self.run(tm, x.b as u64 << 16 | e.kk as u64) {
                return false;
            }
        } else {
            let n = self.nat_of(tm, x.a).max(self.nat_of(tm, x.b));
            if !self.run(tm, x.a as u64 << 16 | n as u64) || !self.run(tm, x.b as u64 << 16 | n as u64) {
                return false;
            }
        }
        let mut exact_r = self.take_v();
        if x.op == T_MUL {
            let mut p = self.take_v();
            let mut q = self.take_v();
            self.get(tm, x.a, e.kk, &mut p);
            self.get(tm, x.b, e.kk, &mut q);
            self.mul(&p, &q, &mut exact_r);
            self.put_v(q);
            self.put_v(p);
        } else {
            self.divide(tm, &x, &mut exact_r);
        }
        if !self.ok || exact_r.len() < e.kk as usize {
            self.put_v(exact_r);
            return false;
        }
        let start = e.start as usize;
        for bi in 0..e.kk as usize {
            let a_lit = self.vecs[start + bi];
            let b_lit = exact_r[bi];
            if a_lit != b_lit {
                self.cnf.push_binary(a_lit ^ 1, b_lit);
                self.cnf.push_binary(a_lit, b_lit ^ 1);
            }
        }
        self.put_v(exact_r);
        if self.cnf.lits_len > CNF_MAX {
            self.ok = false;
        }
        return self.ok;
    }

    // Refine every unrefined abstracted nonlinear op (disabling further abstraction so nested ops blast directly).
    pub(package) fn refine_all_abst(self: &mut Self, tm: &Terms) bool {
        let prev = self.abst_on;
        self.abst_on = false;
        self.has_nonlin = false;
        let mut i: usize = 0;
        while i < self.abst.len() {
            if !self.abst[i].refined && !self.refine_one(tm, i) {
                self.abst_on = prev;
                return false;
            }
            i += 1;
        }
        self.abst_on = prev;
        return self.ok;
    }

    fn deps(self: &mut Self, tm: &Terms, d: u64) {
        let t = (d >> 16) as u32;
        let k = (d & 0xFFFF) as u32;
        let x = tm.at(t);
        if k == KB {
            if x.op == T_NOT {
                self.need(x.a, KB);
            } else if x.op == T_AND || x.op == T_OR || (x.op == T_EQ || x.op == T_NE) && tm.is_bool(x.a) && tm.is_bool(
                x.b,
            ) {
                self.need(x.a, KB);
                self.need(x.b, KB);
            } else if self.bits && Blaster::is_cmp(tm, &x) {
                let n = self.nat_of(tm, x.a).max(self.nat_of(tm, x.b));
                self.need(x.a, n);
                self.need(x.b, n);
            } else if self.bits && float_op(x.op) {
                let wa = tm.at(x.a).w as u32;
                self.need(x.a, wa);
                self.need(x.b, wa);
            }
            return;
        }
        let w = x.w as u32;
        if x.op == T_ADD || x.op == T_SUB || x.op == T_MUL {
            let kk = self.width(tm, t, k);
            if x.op == T_MUL && self.should_abstract(tm, t, &x, kk) {
                return;
            }
            self.need(x.a, kk);
            self.need(x.b, kk);
        } else if x.op == T_NEG {
            let kk = self.width(tm, t, k);
            self.need(x.a, kk);
        } else if x.op == T_BAND || x.op == T_BOR || x.op == T_BXOR {
            self.need(x.a, w);
            self.need(x.b, w);
        } else if x.op == T_CAST && tm.is_bool(x.a) {
            self.need(x.a, KB);
        } else if x.op == T_CAST && exact_w(x.w) {
            let kk = self.width(tm, t, k);
            self.need(x.a, kk);
        } else if x.op == T_BNOT || x.op == T_CAST {
            self.need(x.a, w);
        } else if x.op == T_SHL || x.op == T_SHR {
            self.need(x.a, w);
            let nb = self.nat_of(tm, x.b);
            self.need(x.b, nb);
            if x.op == T_SHR && x.sg {
                let na = self.nat_of(tm, x.a);
                self.need(x.a, na.max(w));
            }
        } else if x.op == T_DIV || x.op == T_REM || x.op == T_ORD {
            if (x.op == T_DIV || x.op == T_REM) && self.should_abstract(tm, t, &x, self.width(tm, t, k)) {
                return;
            }
            let n = self.nat_of(tm, x.a).max(self.nat_of(tm, x.b));
            self.need(x.a, n);
            self.need(x.b, n);
        } else if x.op == T_FFMA {
            for j in x.a..x.a + 3 {
                self.need(tm.args[j as usize], w);
            }
        } else if x.op == T_ITOF {
            let n = self.nat_of(tm, x.a);
            self.need(x.a, n);
        } else if x.op == T_CLZ {
            let wa = tm.at(x.a).w as u32;
            self.need(x.a, wa);
        } else if float_op(x.op) {
            let wa = tm.at(x.a).w as u32;
            self.need(x.a, wa);
            if !unary_op(x.op) {
                self.need(x.b, wa);
            }
        }
    }

    // ---- widths ---------------------------------------------------------------------------------

    // The bits of `t`'s exact value as a signed number: every value it can take fits. Past NAT_MAX
    // the encoding stops (`ok`).
    fn nat_of(self: &mut Self, tm: &Terms, t0: u32) u32 {
        if let Some(n) = self.nat.get(&t0) {
            return *n;
        }
        self.nstack.clear_copy();
        self.nstack.push(t0);
        for _s in 0..WORK_MAX {
            if self.nstack.len() == 0 {
                break;
            }
            let t = self.nstack[self.nstack.len() - 1];
            if self.nat.contains_key(&t) {
                let _ = self.nstack.pop();
                continue;
            }
            let x = tm.at(t);
            // An exact quotient (`T_DIV` of `int`) and a cast to `int` keep their operands' bounds.
            let xdiv = x.op == T_DIV && exact_w(x.w);
            let xcast = x.op == T_CAST && exact_w(x.w) && !tm.is_bool(x.a);
            let two = x.op == T_ADD || x.op == T_SUB || x.op == T_MUL || x.op == T_REM || xdiv;
            let one = two || x.op == T_NEG || x.op == T_SHR && x.sg || xcast;
            let na = if one {
                self.nat.get(&x.a)
            } else {
                Option::<&u32>::None
            };
            let nb = if two {
                self.nat.get(&x.b)
            } else {
                Option::<&u32>::None
            };
            if one && na.is_none() || two && nb.is_none() {
                if one && na.is_none() {
                    self.nstack.push(x.a);
                }
                if two && nb.is_none() {
                    self.nstack.push(x.b);
                }
                continue;
            }
            let a = switch na {
                Some(v) => *v,
                None => 0,
            };
            let b = switch nb {
                Some(v) => *v,
                None => 0,
            };
            let w = x.w as u32;
            let mut n = if x.op == T_INT {
                min_bits(tm.num(&x))
            } else if x.op == T_ADD || x.op == T_SUB {
                a.max(b) + 1
            } else if x.op == T_NEG {
                a + 1
            } else if x.op == T_MUL {
                a + b
            } else if x.op == T_REM {
                a.min(b)
            } else if xdiv {
                // |a / b| <= |a|: one bit more for -2^(a-1) / -1.
                a + 1
            } else if xcast {
                a
            } else if x.op == T_CAST && exact_w(x.w) {
                // A boolean as an `int`: 0 or 1.
                2
            } else if x.op == T_SHR && x.sg {
                a.max(w)
            } else if x.op == T_CLZ {
                let aw = tm.at(x.a).w as u32;
                let mut bw: u32 = 1;
                while bw < 16 && 1u32 << bw <= aw {
                    bw += 1;
                }
                bw + 1
            } else if x.op == T_ORD {
                2
            } else {
                w + (!x.sg) as u32
            };
            if n > NAT_MAX {
                self.ok = false;
                n = NAT_MAX;
            }
            self.nat.insert(t, n);
            let _ = self.nstack.pop();
        }
        return switch self.nat.get(&t0) {
            Some(n) => *n,
            None => {
                self.ok = false;
                1
            },
        };
    }

    // The low `k` bits of `t` into `out`, sign-extended past the width they are kept at.
    fn get(self: &mut Self, tm: &Terms, t: u32, k: u32, out: &mut Vector<u32>) {
        let kk = self.width(tm, t, k);
        let s = (*self.vk.get(&(t as u64 << 16 | kk as u64)).unwrap()) as usize;
        let ku = k as usize;
        let kku = kk as usize;
        vec_prep_u32(out, ku);
        let op = out.as_mut_slice();
        let vp = self.vecs.as_slice();
        let copy_n = ku.min(kku);
        simd_copy_u32(op[0..copy_n], vp[s..s + copy_n]);
        if ku > copy_n {
            let sign = vp[s + kku - 1];
            simd_fill_u32(op[copy_n..ku], sign);
        }
    }

    fn keep(self: &mut Self, t: u32, v: &Vector<u32>) {
        self.vk.insert(t as u64 << 16 | v.len() as u64, self.vecs.len() as u32);
        self.vecs.extend_copy(v);
    }

    // ---- building one demand ----------------------------------------------------------------------

    // If `t0` is an unsigned `1 << k` (possibly widened via `T_CAST`) whose shift amount `k` is
    // already blasted and statically bounded in `[0, w_shl)` and `[0, lim)` by fixed constant high
    // bits, return `(k_term, nb)` so `a * t0 == a << k`, `ua / t0 == ua >> k`, `ua % t0 == ua & (t0 - 1)`.
    fn sym_pow2(self: &mut Self, tm: &Terms, t0: u32, lim: u32) (u32, u32) {
        let mut t = t0;
        for _ in 0..4 {
            let x = tm.at(t);
            if x.op == T_CAST && !tm.is_bool(x.a) {
                let xa = tm.at(x.a);
                if !xa.sg && !exact_w(xa.w) && (exact_w(x.w) || x.w > xa.w || !x.sg && x.w == xa.w) {
                    t = x.a;
                    continue;
                }
            }
            break;
        }
        let x = tm.at(t);
        if x.op != T_SHL || x.sg || exact_w(x.w) {
            return NONE, 0;
        }
        let base = tm.ref_at(x.a);
        if base.op != T_INT || tm.num(base) != Num::one() {
            return NONE, 0;
        }
        let w_shl = x.w as u32;
        let nb = self.nat_of(tm, x.b);
        if !self.ok {
            return NONE, 0;
        }
        let s = switch self.vk.get(&(x.b as u64 << 16 | nb as u64)) {
            Some(v) => (*v) as usize,
            None => {
                return NONE, 0;
            },
        };
        if nb == 0 || self.vecs[s + (nb - 1) as usize] != L_FALSE {
            return NONE, 0;
        }
        let mut ab_k: u32 = 0;
        for i in 0..nb - 1 {
            if self.vecs[s + i as usize] != L_FALSE {
                ab_k = i + 1;
            }
        }
        if ab_k > 15 || 1u32 << ab_k > w_shl || 1u32 << ab_k > lim {
            return NONE, 0;
        }
        return x.b, nb;
    }

    // Whether `t` already has its bit-vector materialized in `self.vk` for at least `kk` bits.
    const fn has_vk_bits(self: &mut Self, tm: &Terms, t: u32, kk: u32) bool {
        let x = tm.ref_at(t);
        if x.op == T_INT {
            return true;
        }
        let n = switch self.nat.get(&t) {
            Some(v) => *v,
            None => {
                return false;
            },
        };
        let need = if Blaster::cut(x.op) {
            n.min(kk)
        } else {
            n
        };
        return self.vk.contains_key(&(t as u64 << 16 | need as u64));
    }

    // If `t` is a constant `T_INT` or already materialized in `self.vk` with all constant bits over
    // the low `w` bits (`1 <= w <= 64`), return its `w`-bit unsigned value.
    const fn const_u64(self: &Self, tm: &Terms, t: u32, w: u32) Option<u64> {
        let full_w: u64 = if w == 64 {
            ~0u64
        } else {
            (1u64 << w as u64) - 1
        };
        let x = tm.ref_at(t);
        if x.op == T_INT {
            return Some(bits_of(tm.num(x), 64) & full_w);
        }
        let n = switch self.nat.get(&t) {
            Some(v) => *v,
            None => {
                return None;
            },
        };
        let kk = if Blaster::cut(x.op) {
            n.min(w)
        } else {
            n
        };
        if kk == 0 {
            return None;
        }
        let s = switch self.vk.get(&(t as u64 << 16 | kk as u64)) {
            Some(v) => (*v) as usize,
            None => {
                return None;
            },
        };
        let vs = self.vecs.as_slice();
        let mut val: u64 = 0;
        let last = (kk - 1) as usize;
        for i in 0..w {
            let idx = (i as usize).min(last);
            let lit = vs[s + idx];
            if lit > L_FALSE {
                return None;
            }
            if lit == L_TRUE {
                val |= 1u64 << i as u64;
            }
        }
        return Some(val);
    }

    // Flatten nested modular linear ops (`+`, `-`, unary `-`, widening/exact casts, full masks,
    // sign-bit XOR) modulo `2^kk` (`kk <= 64`) into a canonical sorted sum so cancellations like
    // `(x + y) - x == y`, `x + (-y) == x - y`, and `(a + b) + c == a + (b + c)` hash-cons identically.
    fn try_mod_lin(self: &mut Self, tm: &Terms, root: u32, kk: u32, out: &mut Vector<u32>, force: bool) bool {
        if kk == 0 || kk > 64 {
            return false;
        }
        let mask_kk: u64 = if kk == 64 {
            ~0u64
        } else {
            (1u64 << kk as u64) - 1
        };
        let sign_bit: u64 = 1u64 << (kk - 1) as u64;
        let mut stk_t: [u32; 24] = [0; 24];
        let mut stk_s: [i8; 24] = [0; 24];
        let mut sp: usize = 1;
        stk_t[0] = root;
        stk_s[0] = 1;
        let mut terms: [u32; 16] = [0; 16];
        let mut coefs: [i64; 16] = [0; 16];
        let mut nterms: usize = 0;
        let mut cst: u64 = 0;
        let mut raw_ops: usize = 0;
        let mut steps: usize = 0;
        while sp > 0 {
            steps += 1;
            if steps > 48 {
                return false;
            }
            sp -= 1;
            let mut cur = stk_t[sp];
            let sgn = stk_s[sp];
            // Peel wrappers that preserve exact congruence modulo `2^kk`.
            for _p in 0..8 {
                let cx = tm.ref_at(cur);
                if cx.op == T_CAST && !tm.is_bool(cx.a) {
                    let xa = tm.ref_at(cx.a);
                    if (exact_w(cx.w) || cx.w as u32 >= kk) && (exact_w(xa.w) || xa.w as u32 >= kk) {
                        cur = cx.a;
                        continue;
                    }
                } else if cx.op == T_BAND && !exact_w(cx.w) && cx.w as u32 >= kk {
                    if let Some(kb) = self.const_u64(tm, cx.b, kk) {
                        if (kb & mask_kk) == mask_kk {
                            cur = cx.a;
                            continue;
                        }
                    }
                    if let Some(ka) = self.const_u64(tm, cx.a, kk) {
                        if (ka & mask_kk) == mask_kk {
                            cur = cx.b;
                            continue;
                        }
                    }
                }
                break;
            }
            let cx = tm.ref_at(cur);
            if let Some(kv) = self.const_u64(tm, cur, kk) {
                cst = if sgn > 0 {
                    cst.wrapping_add(kv)
                } else {
                    cst.wrapping_sub(kv)
                };
                continue;
            }
            if cx.op == T_ADD {
                if sp + 2 > 24 {
                    return false;
                }
                stk_t[sp] = cx.b;
                stk_s[sp] = sgn;
                stk_t[sp + 1] = cx.a;
                stk_s[sp + 1] = sgn;
                sp += 2;
                raw_ops += 1;
                continue;
            }
            if cx.op == T_SUB {
                if sp + 2 > 24 {
                    return false;
                }
                stk_t[sp] = cx.b;
                stk_s[sp] = -sgn;
                stk_t[sp + 1] = cx.a;
                stk_s[sp + 1] = sgn;
                sp += 2;
                raw_ops += 1;
                continue;
            }
            if cx.op == T_NEG {
                if sp + 1 > 24 {
                    return false;
                }
                stk_t[sp] = cx.a;
                stk_s[sp] = -sgn;
                sp += 1;
                raw_ops += 1;
                continue;
            }
            if cx.op == T_BXOR && !exact_w(cx.w) && cx.w as u32 >= kk {
                let mut other = NONE;
                if let Some(kb) = self.const_u64(tm, cx.b, kk) {
                    if (kb & mask_kk) == sign_bit {
                        other = cx.a;
                    }
                }
                if other == NONE {
                    if let Some(ka) = self.const_u64(tm, cx.a, kk) {
                        if (ka & mask_kk) == sign_bit {
                            other = cx.b;
                        }
                    }
                }
                if other != NONE {
                    if sp + 1 > 24 {
                        return false;
                    }
                    cst = cst.wrapping_add(sign_bit);
                    stk_t[sp] = other;
                    stk_s[sp] = sgn;
                    sp += 1;
                    raw_ops += 1;
                    continue;
                }
            }
            if !self.has_vk_bits(tm, cur, kk) {
                return false;
            }
            let mut fi = NONE;
            for i in 0..nterms {
                if terms[i] == cur {
                    fi = i as u32;
                    break;
                }
            }
            if fi != NONE {
                coefs[fi as usize] += sgn;
            } else {
                if nterms == 16 {
                    return false;
                }
                terms[nterms] = cur;
                coefs[nterms] = sgn;
                nterms += 1;
            }
        }
        // Compact out cancelled terms (`coef == 0`); require unit coefficients (`±1`).
        let mut live: usize = 0;
        for i in 0..nterms {
            let c = coefs[i];
            if c == 0 {
                continue;
            }
            if c != 1 && c != -1 {
                return false;
            }
            terms[live] = terms[i];
            coefs[live] = c;
            live += 1;
        }
        cst &= mask_kk;
        if !force && raw_ops < 2 && live >= 2 && cst == 0 {
            return false;
        }
        // Canonical sort by term id (insertion sort on `live <= 16`).
        for i in 1..live {
            let kt = terms[i];
            let kc = coefs[i];
            let mut j = i;
            while j > 0 && terms[j - 1] > kt {
                terms[j] = terms[j - 1];
                coefs[j] = coefs[j - 1];
                j -= 1;
            }
            terms[j] = kt;
            coefs[j] = kc;
        }
        if live == 0 {
            Blaster::kbits(cst as i64, kk, out);
            return true;
        }
        if live == 1 && cst == 0 && coefs[0] == 1 {
            self.get(tm, terms[0], kk, out);
            return true;
        }
        let mut acc = self.take_v();
        let mut tv = self.take_v();
        let mut nxt = self.take_v();
        let mut has_acc = false;
        // Positive terms first in ascending term-id order, then negative terms, then constant.
        for i in 0..live {
            if coefs[i] == 1 {
                self.get(tm, terms[i], kk, &mut tv);
                if !has_acc {
                    acc.clear_copy();
                    acc.extend_copy(&tv);
                    has_acc = true;
                } else {
                    self.add(&acc, &tv, L_FALSE, &mut nxt);
                    let tmp = acc;
                    acc = nxt;
                    nxt = tmp;
                }
            }
        }
        if !has_acc {
            vec_simd_fill_u32(&mut acc, kk as usize, L_FALSE);
        }
        for i in 0..live {
            if coefs[i] == -1 {
                self.get(tm, terms[i], kk, &mut tv);
                self.sub(&acc, &tv, &mut nxt);
                let tmp = acc;
                acc = nxt;
                nxt = tmp;
            }
        }
        if cst != 0 {
            Blaster::kbits(cst as i64, kk, &mut tv);
            self.add(&acc, &tv, L_FALSE, &mut nxt);
            let tmp = acc;
            acc = nxt;
            nxt = tmp;
        }
        out.clear_copy();
        out.extend_copy(&acc);
        self.put_v(nxt);
        self.put_v(tv);
        self.put_v(acc);
        return true;
    }

    fn build(self: &mut Self, tm: &Terms, d: u64) {
        let t = (d >> 16) as u32;
        let k = (d & 0xFFFF) as u32;
        let x = tm.at(t);
        if k == KB {
            let l = self.formula(tm, t, &x);
            self.fm.insert(t, l);
            return;
        }
        let kk = self.width(tm, t, k);
        let w = x.w as u32;
        let mut r = replace(&mut self.s_r, Vector::<u32>::new());
        let mut p = replace(&mut self.s_p, Vector::<u32>::new());
        let mut q = replace(&mut self.s_q, Vector::<u32>::new());
        r.clear_copy();
        p.clear_copy();
        q.clear_copy();
        if x.op == T_INT {
            let xv = tm.num(&x);
            if xv.is_inline() {
                Blaster::kbits(xv.to_i64_inline(), kk, &mut r);
            } else {
                for i in 0..kk {
                    r.push(pick(num_bit(xv, i), L_TRUE, L_FALSE));
                }
            }
        } else if x.op == T_ADD || x.op == T_SUB {
            let mut pow2_m1 = false;
            if x.op == T_SUB && !exact_w(x.w) && !x.sg && kk == w && w <= 64 && tm.ref_at(x.b).op == T_INT && tm.num_at(
                x.b,
            ) == Num::one() {
                let (ka, nba) = self.sym_pow2(tm, x.a, w);
                if ka != NONE {
                    let mut ones = self.take_v();
                    vec_simd_fill_u32(&mut ones, w as usize, L_TRUE);
                    self.get(tm, ka, nba, &mut q);
                    self.barrel(&ones, &q, true, false, &mut r);
                    self.put_v(ones);
                    let rs = r.as_mut_slice();
                    let wu = w as usize;
                    for i in 0..wu {
                        rs[i] = rs[i] ^ 1;
                    }
                    pow2_m1 = true;
                }
            }
            if !pow2_m1 && !self.try_mod_lin(tm, t, kk, &mut r, false) {
                self.get(tm, x.a, kk, &mut p);
                self.get(tm, x.b, kk, &mut q);
                if x.op == T_SUB {
                    let qp = q.as_mut_slice();
                    let kku = kk as usize;
                    let ones4 = Simd::<u32, 4>::splat(1);
                    let mut i: usize = 0;
                    while i + 4 <= kku {
                        let v = simd::load::<u32, 4>(qp.as_slice(), i);
                        simd::store::<u32, 4>(qp, i, v ^ ones4);
                        i += 4;
                    }
                    while i < kku {
                        qp[i] = qp[i] ^ 1;
                        i += 1;
                    }
                }
                self.add(&p, &q, pick(x.op == T_SUB, L_TRUE, L_FALSE), &mut r);
            }
        } else if x.op == T_NEG {
            if !self.try_mod_lin(tm, t, kk, &mut r, false) {
                self.get(tm, x.a, kk, &mut q);
                let kku = kk as usize;
                vec_simd_fill_u32(&mut p, kku, L_FALSE);
                let qp = q.as_mut_slice();
                let ones4 = Simd::<u32, 4>::splat(1);
                let mut i: usize = 0;
                while i + 4 <= kku {
                    let v = simd::load::<u32, 4>(qp.as_slice(), i);
                    simd::store::<u32, 4>(qp, i, v ^ ones4);
                    i += 4;
                }
                while i < kku {
                    qp[i] = qp[i] ^ 1;
                    i += 1;
                }
                self.add(&p, &q, L_TRUE, &mut r);
            }
        } else if x.op == T_MUL {
            if self.should_abstract(tm, t, &x, kk) {
                for _i in 0..kk {
                    r.push(self.fresh());
                }
                self.abst.push(AbstEntry { t: t, kk: kk, start: self.vecs.len() as u32, refined: false });
            } else {
                let (ka, nba) = self.sym_pow2(tm, x.a, kk);
                if ka != NONE {
                    self.get(tm, x.b, kk, &mut p);
                    self.get(tm, ka, nba, &mut q);
                    self.barrel(&p, &q, true, false, &mut r);
                } else {
                    let (kb, nbb) = self.sym_pow2(tm, x.b, kk);
                    if kb != NONE {
                        self.get(tm, x.a, kk, &mut p);
                        self.get(tm, kb, nbb, &mut q);
                        self.barrel(&p, &q, true, false, &mut r);
                    } else {
                        if kk >= 32 && tm.ref_at(x.a).op != T_INT && tm.ref_at(x.b).op != T_INT {
                            self.has_nonlin = true;
                        }
                        self.get(tm, x.a, kk, &mut p);
                        self.get(tm, x.b, kk, &mut q);
                        self.mul(&p, &q, &mut r);
                    }
                }
            }
        } else if x.op == T_BAND || x.op == T_BOR || x.op == T_BXOR {
            let mut mod_done = false;
            if x.op == T_BAND && w <= 64 && !exact_w(x.w) {
                let full_w: u64 = if w == 64 {
                    ~0u64
                } else {
                    (1u64 << w as u64) - 1
                };
                let (other, mv) = if let Some(kb) = self.const_u64(tm, x.b, w) {
                    (x.a, kb)
                } else if let Some(ka) = self.const_u64(tm, x.a, w) {
                    (x.b, ka)
                } else {
                    (NONE, 0u64)
                };
                if other != NONE && mv != 0 && (mv & mv.wrapping_add(1)) == 0 {
                    let oop = tm.ref_at(other).op;
                    if oop == T_ADD || oop == T_SUB || oop == T_NEG || oop == T_CAST || oop == T_BAND || oop == T_BXOR {
                        let m = pick(mv == full_w, w, mv.trailing_ones() as u32);
                        if m != 0 && m <= w && self.try_mod_lin(tm, other, m, &mut r, true) {
                            let wu = w as usize;
                            let mu = m as usize;
                            if wu > mu {
                                r.reserve(wu - mu);
                                for _z in mu..wu {
                                    r.push(L_FALSE);
                                }
                            }
                            sign_of(&mut r, x.sg);
                            mod_done = true;
                        }
                    }
                }
            }
            if !mod_done {
                self.get(tm, x.a, w, &mut p);
                self.get(tm, x.b, w, &mut q);
                let wu = w as usize;
                vec_prep_u32(&mut r, wu);
                let pp = p.as_slice();
                let qp = q.as_slice();
                let ones4 = Simd::<u32, 4>::splat(1);
                let mut i: usize = 0;
                while i + 4 <= wu {
                    let vp = simd::load::<u32, 4>(pp, i);
                    let vq = simd::load::<u32, 4>(qp, i);
                    // Fast-path 4 constant bits at once (L_TRUE = 0, L_FALSE = 1): AND=|, OR=&, XOR=(^)^1.
                    if simd::reduce_max(vp | vq) <= L_FALSE {
                        let res = if x.op == T_BAND {
                            vp | vq
                        } else if x.op == T_BOR {
                            vp & vq
                        } else {
                            vp ^ vq ^ ones4
                        };
                        simd::store::<u32, 4>(&mut r, i, res);
                    } else {
                        for lane in 0usize..4 {
                            let a = vp[lane];
                            let b = vq[lane];
                            r[i + lane] = if x.op == T_BAND {
                                self.and2(a, b)
                            } else if x.op == T_BOR {
                                self.and2(a ^ 1, b ^ 1) ^ 1
                            } else {
                                self.xor2(a, b)
                            };
                        }
                    }
                    i += 4;
                }
                while i < wu {
                    let a = p[i];
                    let b = q[i];
                    r[i] = if x.op == T_BAND {
                        self.and2(a, b)
                    } else if x.op == T_BOR {
                        self.and2(a ^ 1, b ^ 1) ^ 1
                    } else {
                        self.xor2(a, b)
                    };
                    i += 1;
                }
                sign_of(&mut r, x.sg);
            }
        } else if x.op == T_CAST && tm.is_bool(x.a) {
            // A boolean as an integer: 1 where it holds, else 0.
            let n = if exact_w(x.w) {
                kk
            } else {
                w
            } as usize;
            vec_prep_u32(&mut r, n);
            r[0] = *self.fm.get(&x.a).unwrap();
            if n > 1 {
                simd_fill_u32(r.as_mut_slice()[1..n], L_FALSE);
            }
            if !exact_w(x.w) {
                sign_of(&mut r, x.sg);
            }
        } else if x.op == T_CAST && exact_w(x.w) {
            // A value as an `int`: its exact bits.
            self.get(tm, x.a, kk, &mut r);
        } else if x.op == T_BNOT || x.op == T_CAST {
            let mut cast_done = false;
            if x.op == T_CAST && w <= 64 {
                let xa = tm.ref_at(x.a);
                let aop = xa.op;
                if (exact_w(xa.w) || xa.w as u32 >= w) && (aop == T_ADD || aop == T_SUB || aop == T_NEG || aop == T_CAST || aop == T_BAND || aop == T_BXOR) {
                    if self.try_mod_lin(tm, x.a, w, &mut r, true) {
                        sign_of(&mut r, x.sg);
                        cast_done = true;
                    }
                }
            }
            if !cast_done {
                self.get(tm, x.a, w, &mut p);
                let wu = w as usize;
                vec_prep_u32(&mut r, wu);
                let rp = r.as_mut_slice();
                let pp = p.as_slice();
                if x.op == T_BNOT {
                    let ones4 = Simd::<u32, 4>::splat(1);
                    let mut i: usize = 0;
                    while i + 4 <= wu {
                        let v = simd::load::<u32, 4>(pp, i);
                        simd::store::<u32, 4>(rp, i, v ^ ones4);
                        i += 4;
                    }
                    while i < wu {
                        rp[i] = pp[i] ^ 1;
                        i += 1;
                    }
                } else {
                    simd_copy_u32(rp, pp[0..wu]);
                }
                sign_of(&mut r, x.sg);
            }
        } else if x.op == T_SHL || x.op == T_SHR {
            self.shift(tm, &x, &mut r);
        } else if x.op == T_DIV || x.op == T_REM {
            if self.should_abstract(tm, t, &x, kk) {
                if x.op == T_DIV && !exact_w(x.w) {
                    self.fresh_of(w, x.sg, &mut r);
                } else {
                    for _i in 0..kk {
                        r.push(self.fresh());
                    }
                }
                self.abst.push(AbstEntry { t: t, kk: kk, start: self.vecs.len() as u32, refined: false });
            } else {
                if !Blaster::is_pow2_const(tm, x.b) {
                    self.has_nonlin = true;
                }
                self.divide(tm, &x, &mut r);
            }
        } else if x.op == T_CLZ {
            let aw = tm.at(x.a).w as usize;
            let mode = tm.num_ref(&x).to_i64();
            self.get(tm, x.a, aw as u32, &mut p);
            let mut bw: usize = 1;
            while bw < 16 && 1usize << bw <= aw {
                bw += 1;
            }
            let mut acc = self.take_v();
            Blaster::kbits(pick(mode == 1, 0i64, aw as i64), bw as u32, &mut acc);
            let mut kv = self.take_v();
            let mut nxt = self.take_v();
            if mode == 2 {
                let mut i = aw;
                while i > 0 {
                    i -= 1;
                    Blaster::kbits(i as i64, bw as u32, &mut kv);
                    self.mux_vec(p[i], &kv, &acc, &mut nxt);
                    acc.clear_copy();
                    acc.extend_copy(&nxt);
                }
            } else {
                for i in 0..aw {
                    let v = pick(mode == 1, i as i64 + 1, aw as i64 - 1 - i as i64);
                    Blaster::kbits(v, bw as u32, &mut kv);
                    self.mux_vec(p[i], &kv, &acc, &mut nxt);
                    acc.clear_copy();
                    acc.extend_copy(&nxt);
                }
            }
            for i in 0..bw {
                r.push(acc[i]);
            }
            self.put_v(acc);
            self.put_v(kv);
            self.put_v(nxt);
            r.push(L_FALSE);
        } else if float_op(x.op) {
            self.float_value(tm, &x, &mut r);
            self.keep(t, &r);
            self.s_r = r;
            self.s_p = p;
            self.s_q = q;
            self.float_lemmas(tm, t, &x);
            return;
        } else if x.op == T_ORD {
            let n = self.nat_of(tm, x.a).max(self.nat_of(tm, x.b));
            self.get(tm, x.a, n, &mut p);
            self.get(tm, x.b, n, &mut q);
            let lt = self.slt(&p, &q);
            let eq = self.eqv(&p, &q);
            r.push(eq ^ 1);
            r.push(lt);
        } else {
            // An unknown of its type.
            self.fresh_of(w, x.sg, &mut r);
            self.leaves.push(t);
        }
        self.keep(t, &r);
        self.s_r = r;
        self.s_p = p;
        self.s_q = q;
    }

    fn formula(self: &mut Self, tm: &Terms, t: u32, x: &Term) u32 {
        if x.op == T_BOOL {
            return pick(x.k_ix == 0, L_FALSE, L_TRUE);
        }
        if x.op == T_NOT {
            return *self.fm.get(&x.a).unwrap() ^ 1;
        }
        if x.op == T_AND || x.op == T_OR || x.op == T_EQ || x.op == T_NE {
            if let Some(a0) = self.fm.get(&x.a) {
                let a = *a0;
                if let Some(b0) = self.fm.get(&x.b) {
                    let b = *b0;
                    if x.op == T_AND || x.op == T_OR {
                        let ne = (x.op == T_OR) as u32;
                        return self.and2(a ^ ne, b ^ ne) ^ ne;
                    }
                    if tm.is_bool(x.a) && tm.is_bool(x.b) {
                        return self.xor2(a, b) ^ (x.op == T_EQ) as u32;
                    }
                }
            }
        }
        if self.bits && Blaster::is_cmp(tm, x) {
            let n = self.nat_of(tm, x.a).max(self.nat_of(tm, x.b));
            let mut p = replace(&mut self.s_p, Vector::<u32>::new());
            let mut q = replace(&mut self.s_q, Vector::<u32>::new());
            self.get(tm, x.a, n, &mut p);
            self.get(tm, x.b, n, &mut q);
            let res = if x.op == T_LT {
                self.slt(&p, &q)
            } else if x.op == T_LE {
                self.slt(&q, &p) ^ 1
            } else {
                self.eqv(&p, &q) ^ (x.op == T_NE) as u32
            };
            self.s_p = p;
            self.s_q = q;
            return res;
        }
        if self.bits && float_op(x.op) {
            return self.float_cmp(tm, x);
        }
        // An atom; an integer equality also has its two orders, one of which holds when it does not.
        let v = self.atom(t, SEL_ATOM);
        if !self.bits && Blaster::is_cmp(tm, x) && (x.op == T_EQ || x.op == T_NE) {
            let lt = self.atom(t, SEL_LT);
            let gt = self.atom(t, SEL_GT);
            self.cnf.push_clause(v ^ (x.op == T_NE) as u32, lt, gt);
        }
        return v;
    }

    fn atom(self: &mut Self, t: u32, sel: u64) u32 {
        if !self.bits && sel == SEL_ATOM {
            let ti = t as usize;
            if ti < self.sk_atom_stamp.len() {
                if self.sk_atom_stamp[ti] == self.sk_now {
                    return self.sk_atom_var[ti] << 1;
                }
            } else {
                vec_grow_zero_u16(&mut self.sk_atom_stamp, ti + 1);
                self.sk_atom_var.resize_default(ti + 1);
            }
            let l = self.fresh();
            self.sk_atom_stamp.set(ti, self.sk_now);
            self.sk_atom_var.set(ti, l >> 1);
            return l;
        }
        let key = t as u64 << 2 | sel;
        let (hit, sv) = self.atoms.probe_or_slot(key);
        if hit {
            return sv << 1;
        }
        let l = self.fresh();
        self.atoms.put_at(sv, key, l >> 1);
        return l;
    }

    // ---- gates ----------------------------------------------------------------------------------

    @always_inline
    const fn fresh(self: &mut Self) u32 {
        let v = self.cnf.nv;
        self.cnf.nv += 1;
        if unlikely(self.cnf.lits_len > CNF_MAX) {
            self.ok = false;
        }
        return v << 1;
    }

    // An unknown of type (`w`, `sg`): `w` fresh bits, and a zero sign when unsigned.
    fn fresh_of(self: &mut Self, w: u32, sg: bool, out: &mut Vector<u32>) {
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

    fn and2(self: &mut Self, a: u32, b: u32) u32 {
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
        // 2-level AIG local rewriting (idempotence, contradiction, absorption, De Morgan dual).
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

    fn xor2(self: &mut Self, a0: u32, b0: u32) u32 {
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

    // `s ? t : e`.
    fn mux(self: &mut Self, s: u32, t: u32, e: u32) u32 {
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
        // One gate per inputs: `s ? t : e` is `!s ? e : t`.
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

    // At least two of `a`, `b`, `c`.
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
        // A constant: true makes it `or` of the other two, false `and`.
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
        // Structural hashing of `maj(a, b, c)` by its sorted inputs.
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

    // ---- circuits over vectors of equal length -------------------------------------------------

    // `x + y + cin` modulo 2^n.
    fn add(self: &mut Self, x: &Vector<u32>, y: &Vector<u32>, cin: u32, out: &mut Vector<u32>) {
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

    // Helper: shift bit-vector `x` left by constant `sh` modulo `2^n` into `out`.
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

    // `x * y` modulo 2^n: NAF constant-multiplier reduction for constant operands, then 3:2 Wallace
    // carry-save adder tree (O(log n) depth) for `n <= 256`, falling back to ripple-carry wider.
    fn mul(self: &mut Self, x0: &Vector<u32>, y0: &Vector<u32>, out: &mut Vector<u32>) {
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
        // Fast path when either operand is a bit-constant: single shift for powers of 2, or
        // Non-Adjacent Form `c ≡ P - M (mod 2^n)` when `|P| + |M| + 1 < popcount(c)` (e.g. `~0`, `2^k - 1`).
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

    // `x < y` as unsigned numbers.
    fn ult(self: &mut Self, x: &Vector<u32>, y: &Vector<u32>) u32 {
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

    // `x < y` as two's-complement numbers: the unsigned order with the sign bits flipped (zero clone).
    fn slt(self: &mut Self, x: &Vector<u32>, y: &Vector<u32>) u32 {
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

    fn eqv(self: &mut Self, x: &Vector<u32>, y: &Vector<u32>) u32 {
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

    // `x` negated when `s` holds, modulo 2^n.
    fn neg_if(self: &mut Self, s: u32, x: &Vector<u32>, out: &mut Vector<u32>) {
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

    fn mux_vec(self: &mut Self, s: u32, t: &Vector<u32>, e: &Vector<u32>, out: &mut Vector<u32>) {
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

    // ---- shifts and division ----------------------------------------------------------------------

    // `a << b` or `a >> b` of type (w, sg) (`Eval::apply`): the low `w` bits of `a` shifted; a signed
    // `>>` of a negative `a` is the floor of `a / 2^b` over `a`'s exact value. A count below 0 or of the
    // width or more is not defined (any value of the type), but a wide shift (`k` 1) of a count past
    // the width gives 0, or -1 for a negative `a` shifted right.
    fn shift(self: &mut Self, tm: &Terms, x: &Term, r: &mut Vector<u32>) {
        let w = x.w as u32;
        let left = x.op == T_SHL;
        let arith = !left && x.sg;
        let mut xa = self.take_v();
        let mut cb = self.take_v();
        self.get(tm, x.a, w, &mut xa);
        let nb = self.nat_of(tm, x.b);
        self.get(tm, x.b, nb, &mut cb);
        // 0 <= b < w, and b >= w.
        let nw = nb.max(min_bits(wide(w)));
        let mut bw = self.take_v();
        let mut wv = self.take_v();
        for i in 0..nw {
            bw.push(cb[i.min(nb - 1) as usize]);
            wv.push(pick(i < 32 && (w >> i & 1) != 0, L_TRUE, L_FALSE));
        }
        let nonneg = cb[(nb - 1) as usize] ^ 1;
        let below = self.slt(&bw, &wv);
        self.put_v(wv);
        self.put_v(bw);
        let inr = self.and2(nonneg, below);
        let n = if arith {
            self.nat_of(tm, x.a).max(w)
        } else {
            w
        };
        let mut sh = self.take_v();
        let mut neg = L_FALSE;
        if arith && n == w {
            neg = xa[(w - 1) as usize];
            self.barrel(&xa, &cb, false, true, &mut sh);
            self.put_v(xa);
        } else if arith {
            // The pattern's shift read as signed, against the floor of the exact value.
            // Skip building the dead barrel shifter when the sign bit of `x.a` is statically known.
            let mut aa = self.take_v();
            self.get(tm, x.a, n, &mut aa);
            neg = aa[(n - 1) as usize];
            if neg == L_TRUE {
                self.put_v(xa);
                self.barrel(&aa, &cb, false, true, &mut sh);
                self.put_v(aa);
            } else {
                self.barrel(&xa, &cb, false, false, &mut sh);
                self.put_v(xa);
                sign_of(&mut sh, x.sg);
                for _i in w..n {
                    sh.push(sh[(w - 1) as usize]);
                }
                if neg == L_FALSE {
                    self.put_v(aa);
                } else {
                    let mut fl = self.take_v();
                    self.barrel(&aa, &cb, false, true, &mut fl);
                    self.put_v(aa);
                    let mut m = self.take_v();
                    self.mux_vec(neg, &fl, &sh, &mut m);
                    self.put_v(fl);
                    self.put_v(sh);
                    sh = m;
                }
            }
        } else {
            // Algebraic shift-pair canonicalization (in-range `0 <= b < w`):
            // `(y >> b) << b == y & (~0 << b)` (logical or arithmetic right shift) and
            // `(y << b) >>l b == y & (~0 >>l b)`, avoiding two cascaded barrel shifters.
            let mut pair_done = false;
            if w >= 8 && w <= 64 && (w & w - 1) == 0 {
                let mut inner_t = x.a;
                for _p in 0..4 {
                    let ix = tm.ref_at(inner_t);
                    if ix.op == T_CAST && !tm.is_bool(ix.a) && ix.w as u32 == w && tm.ref_at(ix.a).w as u32 == w {
                        inner_t = ix.a;
                    } else {
                        break;
                    }
                }
                let ix = tm.ref_at(inner_t);
                let match_op = if left {
                    ix.op == T_SHR && ix.w as u32 == w && (!ix.sg || self.nat_of(tm, ix.a) <= w)
                } else {
                    ix.op == T_SHL && ix.w as u32 == w
                };
                if match_op && self.has_vk_bits(tm, ix.a, w) {
                    let kb = ix.b;
                    let xb = x.b;
                    let kbx = tm.ref_at(kb);
                    let xbx = tm.ref_at(xb);
                    let same_k = kb == xb || kbx.op == T_CAST && kbx.a == xb && !tm.is_bool(xb) && (exact_w(kbx.w) || kbx.w as u32 >= w) || xbx.op == T_CAST && xbx.a == kb && !tm.is_bool(
                        kb,
                    ) && (exact_w(xbx.w) || xbx.w as u32 >= kbx.w as u32) && (exact_w(kbx.w) || kbx.w as u32 >= w);
                    if same_k {
                        let mut yv = self.take_v();
                        self.get(tm, ix.a, w, &mut yv);
                        let mut ones = self.take_v();
                        vec_simd_fill_u32(&mut ones, w as usize, L_TRUE);
                        let mut mask = self.take_v();
                        self.barrel(&ones, &cb, left, false, &mut mask);
                        self.put_v(ones);
                        let wu = w as usize;
                        vec_prep_u32(&mut sh, wu);
                        let shs = sh.as_mut_slice();
                        let yvs = yv.as_slice();
                        let ms = mask.as_slice();
                        for i in 0..wu {
                            shs[i] = self.and2(yvs[i], ms[i]);
                        }
                        self.put_v(mask);
                        self.put_v(yv);
                        sign_of(&mut sh, x.sg);
                        pair_done = true;
                    }
                }
            }
            if !pair_done {
                self.barrel(&xa, &cb, left, false, &mut sh);
                sign_of(&mut sh, x.sg);
            }
            self.put_v(xa);
        }
        self.put_v(cb);
        if inr == L_TRUE {
            r.extend_copy(&sh);
            self.put_v(sh);
            return;
        }
        let mut other = self.take_v();
        self.fresh_of(w, x.sg, &mut other);
        for _i in other.len() as u32..sh.len() as u32 {
            other.push(other[other.len() - 1]);
        }
        if x.k_ix != 0 {
            let big = self.and2(nonneg, below ^ 1);
            let mut past = self.take_v();
            for _i in 0..sh.len() {
                past.push(pick(arith, neg, L_FALSE));
            }
            let mut m = self.take_v();
            self.mux_vec(big, &past, &other, &mut m);
            self.put_v(past);
            self.put_v(other);
            other = m;
        }
        self.mux_vec(inr, &sh, &other, r);
        self.put_v(other);
        self.put_v(sh);
    }

    // `v` shifted by the low bits of count `c` (a barrel: one stage per bit below the width): left with
    // zeros, right with zeros or (`fill`) the top bit.
    fn barrel(self: &mut Self, v: &Vector<u32>, c: &Vector<u32>, left: bool, fill: bool, out: &mut Vector<u32>) {
        let n = v.len();
        if !left && fill && n >= 2 {
            let sign = v[n - 1];
            if sign == L_FALSE {
                self.barrel(v, c, false, false, out);
                return;
            }
            if sign != L_TRUE {
                let mut has_sym_c = false;
                let mut si: usize = 0;
                for _s in 0..16 {
                    if 1usize << si >= n {
                        break;
                    }
                    let sb = c[si.min(c.len() - 1)];
                    if sb != L_FALSE && sb != L_TRUE {
                        has_sym_c = true;
                        break;
                    }
                    si += 1;
                }
                if has_sym_c {
                    // `ashr(v, c) == lshr(v, c) | (sign & ~lshr(ones, c))`: shares all `lshr` gates
                    // and collapses `ashr == lshr` in O(1) unit propagation whenever `sign == 0`.
                    let mut lshr_v = self.take_v();
                    self.barrel(v, c, false, false, &mut lshr_v);
                    let mut ones = self.take_v();
                    vec_simd_fill_u32(&mut ones, n, L_TRUE);
                    let mut mask = self.take_v();
                    self.barrel(&ones, c, false, false, &mut mask);
                    self.put_v(ones);
                    vec_prep_u32(out, n);
                    let os = out.as_mut_slice();
                    let ls = lshr_v.as_slice();
                    let ms = mask.as_slice();
                    for j in 0..n - 1 {
                        let fbit = self.and2(sign, ms[j] ^ 1);
                        os[j] = self.or2(ls[j], fbit);
                    }
                    os[n - 1] = sign;
                    self.put_v(mask);
                    self.put_v(lshr_v);
                    return;
                }
            }
        }
        if n == 128 && !fill {
            let clen = c.len();
            let mut sym_lo = false;
            for i in 0..6usize {
                let sb = c[i.min(clen - 1)];
                if sb != L_FALSE && sb != L_TRUE {
                    sym_lo = true;
                    break;
                }
            }
            if sym_lo {
                // Split 128-bit logical shift into 64-bit word shifts so `as128(l, h) >>/<< n`
                // shares exact gate structure with `(l >> n) | ((h << 1) << (n ^ 63))` and `(h << n) | ((l >> 1) >> (n ^ 63))`.
                let mut lo = self.take_v();
                let mut hi = self.take_v();
                vec_prep_u32(&mut lo, 64);
                vec_prep_u32(&mut hi, 64);
                simd_copy_u32(&mut lo, &v[0..64]);
                simd_copy_u32(&mut hi, &v[64..128]);
                let mut c6 = self.take_v();
                let mut inv_c6 = self.take_v();
                vec_prep_u32(&mut c6, 6);
                vec_prep_u32(&mut inv_c6, 6);
                for i in 0..6usize {
                    let sb = c[i.min(clen - 1)];
                    c6.set(i, sb);
                    inv_c6.set(i, sb ^ 1);
                }
                let s6 = c[6usize.min(clen - 1)];
                let mut lo_out = self.take_v();
                let mut hi_out = self.take_v();
                if !left {
                    let mut lo_lo = self.take_v();
                    self.barrel(&lo, &c6, false, false, &mut lo_lo);
                    self.barrel(&hi, &c6, false, false, &mut hi_out);
                    let mut hi_shl1 = self.take_v();
                    vec_prep_u32(&mut hi_shl1, 64);
                    hi_shl1.set(0, L_FALSE);
                    simd_copy_u32(hi_shl1.index_range_mut(1..64), &hi[0..63]);
                    let mut lo_hi = self.take_v();
                    self.barrel(&hi_shl1, &inv_c6, true, false, &mut lo_hi);
                    self.put_v(hi_shl1);
                    vec_prep_u32(&mut lo_out, 64);
                    for j in 0..64usize {
                        lo_out.set(j, self.or2(lo_lo[j], lo_hi[j]));
                    }
                    self.put_v(lo_hi);
                    self.put_v(lo_lo);
                    vec_prep_u32(out, 128);
                    if s6 == L_FALSE {
                        simd_copy_u32(out.index_range_mut(0..64), &lo_out[0..64]);
                        simd_copy_u32(out.index_range_mut(64..128), &hi_out[0..64]);
                    } else if s6 == L_TRUE {
                        simd_copy_u32(out.index_range_mut(0..64), &hi_out[0..64]);
                        simd_fill_u32(out.index_range_mut(64..128), L_FALSE);
                    } else {
                        let ns6 = s6 ^ 1;
                        for j in 0..64usize {
                            out.set(j, self.mux(s6, hi_out[j], lo_out[j]));
                            out.set(64 + j, self.and2(ns6, hi_out[j]));
                        }
                    }
                } else {
                    self.barrel(&lo, &c6, true, false, &mut lo_out);
                    let mut hi_hi = self.take_v();
                    self.barrel(&hi, &c6, true, false, &mut hi_hi);
                    let mut lo_shr1 = self.take_v();
                    vec_prep_u32(&mut lo_shr1, 64);
                    simd_copy_u32(lo_shr1.index_range_mut(0..63), &lo[1..64]);
                    lo_shr1.set(63, L_FALSE);
                    let mut hi_lo = self.take_v();
                    self.barrel(&lo_shr1, &inv_c6, false, false, &mut hi_lo);
                    self.put_v(lo_shr1);
                    vec_prep_u32(&mut hi_out, 64);
                    for j in 0..64usize {
                        hi_out.set(j, self.or2(hi_hi[j], hi_lo[j]));
                    }
                    self.put_v(hi_lo);
                    self.put_v(hi_hi);
                    vec_prep_u32(out, 128);
                    if s6 == L_FALSE {
                        simd_copy_u32(out.index_range_mut(0..64), &lo_out[0..64]);
                        simd_copy_u32(out.index_range_mut(64..128), &hi_out[0..64]);
                    } else if s6 == L_TRUE {
                        simd_fill_u32(out.index_range_mut(0..64), L_FALSE);
                        simd_copy_u32(out.index_range_mut(64..128), &lo_out[0..64]);
                    } else {
                        let ns6 = s6 ^ 1;
                        for j in 0..64usize {
                            out.set(j, self.and2(ns6, lo_out[j]));
                            out.set(64 + j, self.mux(s6, lo_out[j], hi_out[j]));
                        }
                    }
                }
                self.put_v(hi_out);
                self.put_v(lo_out);
                self.put_v(inv_c6);
                self.put_v(c6);
                self.put_v(hi);
                self.put_v(lo);
                return;
            }
        }
        let mut cur = replace(&mut self.s_pp, Vector::<u32>::new());
        let mut nxt = replace(&mut self.s_acc, Vector::<u32>::new());
        cur.clear_copy();
        cur.extend_copy(v);
        let mut i: usize = 0;
        for _s in 0..16 {
            if 1usize << i >= n {
                break;
            }
            let s = c[i.min(c.len() - 1)];
            if s == L_FALSE {
                i += 1;
                continue;
            }
            let d = 1usize << i;
            if s == L_TRUE {
                vec_prep_u32(&mut nxt, n);
                let np = nxt.as_mut_slice();
                let cp = cur.as_slice();
                if left {
                    let z = d.min(n);
                    simd_fill_u32(np[0..z], L_FALSE);
                    if n > z {
                        simd_copy_u32(np[z..n], cp[0..n - z]);
                    }
                } else {
                    let keep = if n > d {
                        n - d
                    } else {
                        0
                    };
                    if keep > 0 {
                        simd_copy_u32(np[0..keep], cp[d..d + keep]);
                    }
                    let fv = pick(fill, cp[n - 1], L_FALSE);
                    if n > keep {
                        simd_fill_u32(np[keep..n], fv);
                    }
                }
                let tmp = cur;
                cur = nxt;
                nxt = tmp;
                i += 1;
                continue;
            }
            nxt.clear_copy();
            for j in 0..n {
                let moved = if left && j >= d {
                    cur[j - d]
                } else if left {
                    L_FALSE
                } else if j + d < n {
                    cur[j + d]
                } else {
                    pick(fill, cur[n - 1], L_FALSE)
                };
                nxt.push(self.mux(s, moved, cur[j]));
            }
            let tmp = cur;
            cur = nxt;
            nxt = tmp;
            i += 1;
        }
        out.clear_copy();
        out.extend_copy(&cur);
        self.s_pp = cur;
        self.s_acc = nxt;
    }

    // `a / b` or `a % b` of type (w, sg), truncated toward zero, the remainder with `a`'s sign: the
    // magnitudes by restoring division, the signs after. A zero divisor or a quotient outside the type
    // is not defined (any value).
    fn divide(self: &mut Self, tm: &Terms, x: &Term, r: &mut Vector<u32>) {
        let w = x.w as u32;
        let n = self.nat_of(tm, x.a).max(self.nat_of(tm, x.b));
        let mut av = self.take_v();
        let mut bv = self.take_v();
        self.get(tm, x.a, n, &mut av);
        self.get(tm, x.b, n, &mut bv);
        let sa = av[(n - 1) as usize];
        let sb = bv[(n - 1) as usize];
        let mut ua = self.take_v();
        let mut ub = self.take_v();
        self.neg_if(sa, &av, &mut ua);
        self.neg_if(sb, &bv, &mut ub);
        self.put_v(av);
        // Width-minimized restoring division of n-bit magnitudes: fast paths for zero/power-of-2
        // divisors and trimmed active operand widths (`a_bits`, `b_bits`, known high `1` bit `b_hi_true`).
        let mut q0 = self.take_v();
        let mut rem = self.take_v();
        q0.reserve(n as usize);
        rem.reserve(n as usize);
        for _i in 0..n {
            q0.push(L_FALSE);
            rem.push(L_FALSE);
        }
        let mut a_bits: usize = 0;
        let mut b_bits: usize = 0;
        let mut b_const = true;
        let mut b_ones: usize = 0;
        let mut b_first_one: usize = 0;
        let mut b_hi_true: usize = n as usize;
        for j in 0..n as usize {
            if ua[j] != L_FALSE {
                a_bits = j + 1;
            }
            let bj = ub[j];
            if bj != L_FALSE {
                b_bits = j + 1;
                if bj == L_TRUE {
                    if b_ones == 0 {
                        b_first_one = j;
                    }
                    b_ones += 1;
                    b_hi_true = j;
                } else {
                    b_const = false;
                }
            }
        }
        if b_bits == 0 || a_bits == 0 {
            self.put_v(ub);
            self.put_v(ua);
        } else if b_const && b_ones == 1 {
            let k = b_first_one;
            for j in 0..n as usize {
                if j + k < n as usize {
                    q0.set(j, ua[j + k]);
                }
            }
            for j in 0..k {
                rem.set(j, ua[j]);
            }
            self.put_v(ub);
            self.put_v(ua);
        } else {
            let (kb, nbb) = self.sym_pow2(tm, x.b, n);
            if kb != NONE {
                let mut cb = self.take_v();
                self.get(tm, kb, nbb, &mut cb);
                self.barrel(&ua, &cb, false, false, &mut q0);
                self.put_v(cb);
                if x.op == T_REM {
                    let mut kv = self.take_v();
                    let mut mask = self.take_v();
                    Blaster::kbits(1, n, &mut kv);
                    self.sub(&ub, &kv, &mut mask);
                    for j in 0..n as usize {
                        rem.set(j, self.and2(ua[j], mask[j]));
                    }
                    self.put_v(mask);
                    self.put_v(kv);
                }
                b_hi_true = 0;
                self.put_v(ub);
                self.put_v(ua);
            } else {
                let mut wide_r = self.take_v();
                let mut negb = self.take_v();
                let mut diff = self.take_v();
                for j in 0..b_bits {
                    negb.push(ub[j] ^ 1);
                }
                self.put_v(ub);
                negb.push(L_TRUE);
                negb.push(L_TRUE);
                for s in 0..a_bits {
                    if !self.ok {
                        self.put_v(diff);
                        self.put_v(negb);
                        self.put_v(wide_r);
                        self.put_v(rem);
                        self.put_v(q0);
                        self.put_v(ua);
                        self.put_v(bv);
                        return;
                    }
                    let i = a_bits - 1 - s;
                    // When `ub` has a known 1-bit at `b_hi_true`, `wide_r < 2^(s+1) <= ub` for `s < b_hi_true`.
                    if b_hi_true < n as usize && s < b_hi_true {
                        let mut j = s;
                        while j > 0 {
                            rem.set(j, rem[j - 1]);
                            j -= 1;
                        }
                        rem.set(0, ua[i]);
                        continue;
                    }
                    wide_r.clear_copy();
                    wide_r.push(ua[i]);
                    for j in 0..b_bits {
                        wide_r.push(rem[j]);
                    }
                    wide_r.push(L_FALSE);
                    self.add(&wide_r, &negb, L_TRUE, &mut diff);
                    let ge = diff[b_bits + 1] ^ 1;
                    q0.set(i, ge);
                    for j in 0..b_bits {
                        rem.set(j, self.mux(ge, diff[j], wide_r[j]));
                    }
                }
                self.put_v(diff);
                self.put_v(negb);
                self.put_v(wide_r);
                self.put_v(ua);
            }
        }
        let mut nz = if b_hi_true < n as usize {
            L_TRUE
        } else {
            L_FALSE
        };
        if nz == L_FALSE && b_bits != 0 {
            for j in 0..n as usize {
                nz = self.and2(nz ^ 1, bv[j] ^ 1) ^ 1;
            }
        }
        self.put_v(bv);
        let mut q = self.take_v();
        q0.push(L_FALSE);
        let sq = self.xor2(sa, sb);
        self.neg_if(sq, &q0, &mut q);
        self.put_v(q0);
        let mut val = self.take_v();
        let mut other = self.take_v();
        // An exact quotient is defined for every nonzero divisor: its `a + 1` bits (`nat_of`).
        if exact_w(x.w) && x.op == T_DIV {
            let na = self.nat_of(tm, x.a) + 1;
            for i in 0..na {
                val.push(q[i.min(n) as usize]);
                other.push(self.fresh());
            }
            if nz == L_TRUE {
                r.extend_copy(&val);
            } else {
                self.mux_vec(nz, &val, &other, r);
            }
            self.put_v(other);
            self.put_v(val);
            self.put_v(q);
            self.put_v(rem);
            return;
        }
        // A remainder: its bits where the divisor is not zero, and for a fixed width where the quotient
        // lies in the type, lo <= q <= hi over n + 1 bits or the type's width.
        if x.op == T_REM {
            let kk = self.nat_of(tm, x.a).min(self.nat_of(tm, x.b));
            rem.push(L_FALSE);
            let mut rs = self.take_v();
            self.neg_if(sa, &rem, &mut rs);
            for i in 0..kk {
                val.push(rs[i.min(n) as usize]);
                other.push(self.fresh());
            }
            self.put_v(rs);
            if exact_w(x.w) {
                if nz == L_TRUE {
                    r.extend_copy(&val);
                } else {
                    self.mux_vec(nz, &val, &other, r);
                }
                self.put_v(other);
                self.put_v(val);
                self.put_v(q);
                self.put_v(rem);
                return;
            }
        }
        self.put_v(rem);
        let (lo, hi) = Terms::range(x.w, x.sg);
        let m = (n + 1).max(w + 1);
        let mut qm = self.take_v();
        let mut lv = self.take_v();
        let mut hv = self.take_v();
        for i in 0..m {
            qm.push(q[i.min(n) as usize]);
            lv.push(pick(num_bit(lo, i), L_TRUE, L_FALSE));
            hv.push(pick(num_bit(hi, i), L_TRUE, L_FALSE));
        }
        self.put_v(q);
        let under = self.slt(&qm, &lv);
        let over = self.slt(&hv, &qm);
        self.put_v(hv);
        self.put_v(lv);
        let fits = self.and2(under ^ 1, over ^ 1);
        let def = self.and2(nz, fits);
        if x.op == T_DIV {
            let kk = w + (!x.sg) as u32;
            for i in 0..kk {
                val.push(qm[i.min(m - 1) as usize]);
            }
            self.fresh_of(w, x.sg, &mut other);
        }
        self.put_v(qm);
        if def == L_TRUE {
            r.extend_copy(&val);
        } else {
            self.mux_vec(def, &val, &other, r);
        }
        self.put_v(other);
        self.put_v(val);
    }
    // ---- floats -----------------------------------------------------------------------------------
    //
    // A float of width w and format code fd (`Terms`) is the bits of its encoding: M = F fraction bits, E =
    // w - 1 - M exponent bits, the sign. Each operation computes its exact result as an integer X times 2^Z
    // (Z a signed exponent of `fx` bits), or X with a last bit that stands for a nonzero rest below it; one
    // rounding (`round_pack`) then gives the encoding. An exact result X with such a rest bit rounds as the
    // exact value when the rounding unit is at least 2 of X's units: the exact value lies strictly between
    // two such units, so it lies on the side of every midpoint that X does.

    // `v`'s low `n` bits as constants.
    fn kbits(v: i64, n: u32, out: &mut Vector<u32>) {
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

    // Whether any of `v[from..to)` holds.
    fn any(self: &mut Self, v: &Vector<u32>, from: usize, to: usize) u32 {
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

    // Whether all of `v[from..to)` hold.
    fn all(self: &mut Self, v: &Vector<u32>, from: usize, to: usize) u32 {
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

    fn or2(self: &mut Self, a: u32, b: u32) u32 {
        return self.and2(a ^ 1, b ^ 1) ^ 1;
    }

    // `x - y` modulo 2^n.
    fn sub(self: &mut Self, x: &Vector<u32>, y: &Vector<u32>, out: &mut Vector<u32>) {
        let mut ny = Vector::<u32>::with_capacity(y.len());
        for i in 0..y.len() {
            ny.push(y[i] ^ 1);
        }
        self.add(x, &ny, L_TRUE, out);
    }

    // `x - k` of a signed exponent.
    fn sub_k(self: &mut Self, x: &Vector<u32>, k: i64, out: &mut Vector<u32>) {
        let mut kv = Vector::<u32>::new();
        Blaster::kbits(k, x.len() as u32, &mut kv);
        self.sub(x, &kv, out);
    }

    // The format of width `w` and code `fd`: (E, M, whether it has no infinities).
    const fn fmt(w: u32, fd: u64) (u32, u32, bool) {
        let m = (fd & 0xFFFF) as u32;
        return w - 1 - m, m, (fd & FD_FINITE) != 0;
    }

    // The width of signed exponents that holds every exponent an operation on format (`w`, `fd`) computes:
    // the sum of two biased exponents, less twice the bias and the fraction bits.
    const fn fx_of(w: u32, fd: u64) u32 {
        let (e, _m, _fo) = Blaster::fmt(w, fd);
        return (e + 4).max(16);
    }

    // The fields of encoding `x` of width `w`, format `fd`.
    fn unpack(self: &mut Self, x: &Vector<u32>, w: u32, fd: u64) Fp {
        let (e, m, fo) = Blaster::fmt(w, fd);
        let en = self.any(x, m as usize, (m + e) as usize);
        let eall = self.all(x, m as usize, (m + e) as usize);
        let fnz = self.any(x, 0, m as usize);
        // The significand with its hidden bit; the exponent of a subnormal as 1.
        let mut sig = Vector::<u32>::with_capacity((m + 1) as usize);
        for i in 0..m {
            sig.push(x[i as usize]);
        }
        sig.push(en);
        let mut ee = Vector::<u32>::with_capacity(self.fx as usize);
        for i in 0..self.fx {
            ee.push(
                if i == 0 {
                    self.or2(x[m as usize], en ^ 1)
                } else if i < e {
                    x[(m + i) as usize]
                } else {
                    L_FALSE
                },
            );
        }
        let (inf, nan) = if fo {
            let fall = self.all(x, 0, m as usize);
            (L_FALSE, self.and2(eall, fall))
        } else {
            (self.and2(eall, fnz ^ 1), self.and2(eall, fnz))
        };
        return Fp { s: x[(w - 1) as usize], zero: self.and2(en ^ 1, fnz ^ 1), inf: inf, nan: nan, sig: sig, ee: ee };
    }

    // `v` shifted left until its top bit is set, into `out`, and the count of its leading zeros into
    // `lz` (fx bits); a zero `v` gives zeros.
    fn normalize(self: &mut Self, v: &Vector<u32>, out: &mut Vector<u32>, lz: &mut Vector<u32>) {
        let n = v.len();
        let mut cur = v.clone();
        let mut nxt = Vector::<u32>::with_capacity(n);
        lz.clear_copy();
        for _i in 0..self.fx {
            lz.push(L_FALSE);
        }
        let mut j: usize = 0;
        for _s in 0..16 {
            if 1usize << j + 1 >= n {
                break;
            }
            j += 1;
        }
        for s in 0..j + 1 {
            let jj = j - s;
            let k = 1usize << jj;
            if k >= n {
                continue;
            }
            let z = self.any(&cur, n - k, n) ^ 1;
            nxt.clear_copy();
            for i in 0..n {
                let moved = pick(i >= k, cur[i - pick(i >= k, k, 0)], L_FALSE);
                nxt.push(self.mux(z, moved, cur[i]));
            }
            cur.clear_copy();
            cur.extend_copy(&nxt);
            lz.set(jj, z);
        }
        out.clear_copy();
        out.extend_copy(&cur);
    }

    // `v` shifted right by the unsigned `amt`, the bits shifted out ORed into the last bit.
    fn shr_sticky(self: &mut Self, v: &Vector<u32>, amt: &Vector<u32>, out: &mut Vector<u32>) {
        let n = v.len();
        let mut cur = v.clone();
        let mut nxt = Vector::<u32>::with_capacity(n);
        let mut i: usize = 0;
        for _s in 0..32 {
            if 1usize << i >= n || i >= amt.len() {
                break;
            }
            let s = amt[i];
            let d = 1usize << i;
            let st = self.any(&cur, 0, d);
            nxt.clear_copy();
            for j in 0..n {
                let moved = pick(j + d < n, cur[(j + d).min(n - 1)], L_FALSE);
                nxt.push(self.mux(s, moved, cur[j]));
            }
            let lsb = self.and2(s, st);
            nxt.set(0, self.or2(nxt[0], lsb));
            cur.clear_copy();
            cur.extend_copy(&nxt);
            i += 1;
        }
        let big = self.any(amt, i, amt.len());
        let all = self.any(v, 0, n);
        out.clear_copy();
        for j in 0..n {
            out.push(self.mux(big, pick(j == 0, all, L_FALSE), cur[j]));
        }
    }

    // The encoding (w bits, format `fd`) of the exact value `(-1)^s * x * 2^z` rounded to nearest, ties to
    // even (`x` may end in a rest bit); an `x` of zero gives the zero of sign `zs`. Past the largest finite
    // value: infinity, or the largest finite value for a format without infinities. Without `norm` the
    // caller knows that `x`'s top bit is set, or that the value is below half the least subnormal.
    fn round_pack(
        self: &mut Self,
        s: u32,
        x0: &Vector<u32>,
        z0: &Vector<u32>,
        zs: u32,
        w: u32,
        fd: u64,
        norm: bool,
        out: &mut Vector<u32>,
    ) {
        let (e, m, fo) = Blaster::fmt(w, fd);
        let fx = self.fx;
        let bias = (1i64 << (e - 1) as i64) - 1;
        let mut x = Vector::<u32>::new();
        let mut z = Vector::<u32>::new();
        // At least M + 3 bits: the significand, the guard bit and one below.
        let pad = (m + 3).max(x0.len() as u32) - x0.len() as u32;
        for _i in 0..pad {
            x.push(L_FALSE);
        }
        x.extend_copy(x0);
        self.sub_k(z0, pad, &mut z);
        let n = x.len() as u32;
        let nz = self.any(&x, 0, n as usize);
        let mut xn = Vector::<u32>::new();
        let mut lz = Vector::<u32>::new();
        if norm {
            self.normalize(&x, &mut xn, &mut lz);
        } else {
            xn.extend_copy(&x);
            Blaster::kbits(0, fx, &mut lz);
        }
        // The biased exponent of the top bit: z + n - 1 + bias - lz.
        let mut t = Vector::<u32>::new();
        let mut be = Vector::<u32>::new();
        let mut kv = Vector::<u32>::new();
        Blaster::kbits(n as i64 - 1 + bias, fx, &mut kv);
        self.add(&z, &kv, L_FALSE, &mut t);
        self.sub(&t, &lz, &mut be);
        // A biased exponent below 1 is a subnormal: shifted right by 1 - be, at exponent field 0.
        Blaster::kbits(1, fx, &mut kv);
        let tiny = self.slt(&be, &kv);
        let mut d = Vector::<u32>::new();
        self.sub(&kv, &be, &mut d);
        let mut zero = Vector::<u32>::new();
        Blaster::kbits(0, fx, &mut zero);
        let mut sh = Vector::<u32>::new();
        self.mux_vec(tiny, &d, &zero, &mut sh);
        let mut y = Vector::<u32>::new();
        self.shr_sticky(&xn, &sh, &mut y);
        let top = (n - m - 1) as usize;
        let g = y[top - 1];
        let st = self.any(&y, 0, top - 1);
        let tie = if self.tie_on == L_FALSE {
            y[top]
        } else {
            self.mux(self.tie_on, self.tie_up, y[top])
        };
        let up0 = self.or2(st, tie);
        let up = self.and2(g, up0);
        // The encoding without its sign: (exponent - 1) << M plus the significand, whose top bit then adds
        // the 1 back; a carry of the rounding moves into the exponent.
        let mut em = Vector::<u32>::new();
        let mut bm1 = Vector::<u32>::new();
        self.sub_k(&be, 1, &mut bm1);
        self.mux_vec(tiny, &zero, &bm1, &mut em);
        let mut pb = Vector::<u32>::new();
        let mut ps = Vector::<u32>::new();
        for i in 0..m + fx {
            pb.push(pick(i < m, L_FALSE, em[(i - pick(i < m, 0, m)).min(fx - 1) as usize]));
            ps.push(pick(i <= m, y[(top as u32 + i.min(m)) as usize], L_FALSE));
        }
        let mut p = Vector::<u32>::new();
        self.add(&pb, &ps, up, &mut p);
        let mut phi = Vector::<u32>::new();
        for i in m..m + fx {
            phi.push(p[i as usize]);
        }
        // Past the largest exponent field (or, without infinities, on the NaN encoding): the largest
        // finite value (all ones but the last fraction bit), or infinity (an all-ones exponent).
        let ovf = if fo {
            Blaster::kbits(1i64 << e as i64, fx, &mut kv);
            let past = self.ult(&phi, &kv) ^ 1;
            Blaster::kbits((1i64 << e as i64) - 1, fx, &mut kv);
            let top_e = self.eqv(&phi, &kv);
            let fall = self.all(&p, 0, m as usize);
            let slot = self.and2(top_e, fall);
            self.or2(past, slot)
        } else {
            Blaster::kbits((1i64 << e as i64) - 1, fx, &mut kv);
            self.ult(&phi, &kv) ^ 1
        };
        out.clear_copy();
        for i in 0..e + m {
            let sat = pick(fo, pick(i == 0, L_FALSE, L_TRUE), pick(i >= m, L_TRUE, L_FALSE));
            let v = self.mux(ovf, sat, p[i as usize]);
            out.push(self.and2(nz, v));
        }
        out.push(self.mux(nz, s, zs));
    }

    // A NaN of width `w`, format `fd`: any sign and payload (without infinities, the one payload).
    fn fnan(self: &mut Self, w: u32, fd: u64, out: &mut Vector<u32>) {
        let (e, m, fo) = Blaster::fmt(w, fd);
        out.clear_copy();
        if fo {
            for _i in 0..m {
                out.push(L_TRUE);
            }
        } else {
            for _i in 0..m {
                out.push(self.fresh());
            }
            self.cnf.extend_clause(out);
        }
        for _i in 0..e {
            out.push(L_TRUE);
        }
        out.push(self.fresh());
    }

    // The infinity (without infinities, the largest finite value), or (`inf` false) the zero, of width `w`,
    // format `fd` and sign `s`.
    fn fspecial(inf: bool, s: u32, w: u32, fd: u64, out: &mut Vector<u32>) {
        let (_e, m, fo) = Blaster::fmt(w, fd);
        out.clear_copy();
        for i in 0..w - 1 {
            out.push(pick(inf && (i >= m || fo && i > 0), L_TRUE, L_FALSE));
        }
        out.push(s);
    }

    // `c ? t : v` into `v`.
    fn take_if(self: &mut Self, c: u32, t: &Vector<u32>, v: &mut Vector<u32>) {
        if c == L_FALSE {
            return;
        }
        let mut r = Vector::<u32>::new();
        self.mux_vec(c, t, v, &mut r);
        v.clear_copy();
        v.extend_copy(&r);
    }

    // `v` as a NaN where `c` holds (and `nan_c` with it).
    fn nan_if(self: &mut Self, c: u32, w: u32, fd: u64, v: &mut Vector<u32>) {
        if c == L_FALSE {
            return;
        }
        self.nan_c = self.or2(self.nan_c, c);
        let mut nv = Vector::<u32>::new();
        self.fnan(w, fd, &mut nv);
        self.take_if(c, &nv, v);
    }

    // The exponent `ee` of fx bits plus `k`, minus `lz` when given.
    fn exp_of(self: &mut Self, ee: &Vector<u32>, lz: &Vector<u32>, k: i64, out: &mut Vector<u32>) {
        let mut kv = Vector::<u32>::new();
        let mut t = Vector::<u32>::new();
        Blaster::kbits(k, self.fx, &mut kv);
        self.add(ee, &kv, L_FALSE, &mut t);
        if lz.len() == 0 {
            out.clear_copy();
            out.extend_copy(&t);
            return;
        }
        self.sub(&t, lz, out);
    }

    // The sum of exact values `(-1)^sa * a * 2^ea` and `(-1)^sb * b * 2^eb`, of `a` and `b` of one width,
    // `a` the greater magnitude, normalized or at the least exponent: X and its exponent. A part of `b`
    // shifted past the guard bits is a rest bit, which happens only where `b` is below a 16th of `a`.
    fn fsum(
        self: &mut Self,
        a: &Vector<u32>,
        ea: &Vector<u32>,
        b: &Vector<u32>,
        eb: &Vector<u32>,
        sub: u32,
        x: &mut Vector<u32>,
        z: &mut Vector<u32>,
    ) {
        let mut d = Vector::<u32>::new();
        self.sub(ea, eb, &mut d);
        let mut av = Vector::<u32>::new();
        let mut bv0 = Vector::<u32>::new();
        for _i in 0..FG {
            av.push(L_FALSE);
            bv0.push(L_FALSE);
        }
        av.extend_copy(a);
        bv0.extend_copy(b);
        av.push(L_FALSE);
        bv0.push(L_FALSE);
        let mut bv = Vector::<u32>::new();
        self.shr_sticky(&bv0, &d, &mut bv);
        for i in 0..bv.len() {
            bv.set(i, self.xor2(bv[i], sub));
        }
        self.add(&av, &bv, sub, x);
        self.sub_k(ea, FG, z);
    }

    // The value of float operation `x` (`Terms::farith`, `fconv`, `frint`, `ffma`) into `r`: its encoding or
    // its integer, then the zero sign bit of an unsigned value.
    fn float_value(self: &mut Self, tm: &Terms, x: &Term, r: &mut Vector<u32>) {
        let w = x.w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let hi = tm.k0(x) >> 32;
        let mut a = Vector::<u32>::new();
        let mut b = Vector::<u32>::new();
        let mut v = Vector::<u32>::new();
        let mut sp = Vector::<u32>::new();
        let none = Vector::<u32>::new();
        self.nan_c = L_FALSE;
        if x.op == T_FTOI {
            self.float_to_int(tm, x, r);
            return;
        }
        self.fx = Blaster::fx_of(w, fd);
        if x.op == T_ITOF {
            let n = self.nat_of(tm, x.a);
            self.get(tm, x.a, n, &mut a);
            let s = a[(n - 1) as usize];
            self.neg_if(s, &a, &mut b);
            let mut z = Vector::<u32>::new();
            Blaster::kbits(0, self.fx, &mut z);
            self.round_pack(s, &b, &z, L_FALSE, w, fd, true, &mut v);
        } else if x.op == T_FCVT || x.op == T_FSQRT {
            let k = tm.at(x.a).w as u32;
            let sfd = pick(x.op == T_FCVT, hi, fd);
            self.fx = self.fx.max(Blaster::fx_of(k, sfd));
            self.get(tm, x.a, k, &mut a);
            let fa = self.unpack(&a, k, sfd);
            let (e, m, _fo) = Blaster::fmt(k, sfd);
            let (e2, m2, _fo2) = Blaster::fmt(w, fd);
            let bias = (1i64 << (e - 1) as i64) - 1;
            if x.op == T_FSQRT {
                self.fsqrt(&a, &fa, bias + m as i64, w, fd, &mut v);
            } else {
                let bias2 = (1i64 << (e2 - 1) as i64) - 1;
                if m2 >= m && bias2 >= bias + m as i64 {
                    // Widening, where every value, a subnormal too, is a normal value of the target: the
                    // significand normalized, the exponent rebiased.
                    let mut mn = Vector::<u32>::new();
                    let mut lz = Vector::<u32>::new();
                    self.normalize(&fa.sig, &mut mn, &mut lz);
                    let mut ex = Vector::<u32>::new();
                    self.exp_of(&fa.ee, &lz, (1i64 << (e2 - 1) as i64) - 1 - bias, &mut ex);
                    for i in 0..m2 {
                        v.push(pick(i >= m2 - m, mn[(i - pick(i >= m2 - m, m2 - m, 0)).min(m) as usize], L_FALSE));
                    }
                    for i in 0..e2 {
                        v.push(ex[i as usize]);
                    }
                    v.push(fa.s);
                } else {
                    // Rounding. A source's subnormal below half the target's least one needs no
                    // normalizing: it rounds to zero either way.
                    let low = 1 - bias <= 1 - bias2 - m2 as i64 - 1;
                    let mut z = Vector::<u32>::new();
                    self.exp_of(&fa.ee, &none, -bias - m as i64, &mut z);
                    self.round_pack(fa.s, &fa.sig, &z, fa.s, w, fd, !low, &mut v);
                }
                Blaster::fspecial(false, fa.s, w, fd, &mut sp);
                self.take_if(fa.zero, &sp, &mut v);
                Blaster::fspecial(true, fa.s, w, fd, &mut sp);
                self.take_if(fa.inf, &sp, &mut v);
                self.nan_if(fa.nan, w, fd, &mut v);
            }
        } else if x.op == T_FRINT {
            self.frint(tm, x, &mut v);
        } else if x.op == T_FFMA {
            self.ffma(tm, x, &mut v);
        } else if x.op == T_FMID {
            self.fmid(tm, x, hi != 0, &mut v);
        } else if x.op == T_FREM {
            self.frem(tm, x, &mut v);
        } else if x.op == T_FKEY {
            // A positive value's bits with the sign set; a negative value's complemented.
            self.get(tm, x.a, w, &mut a);
            let s = a[(w - 1) as usize];
            for i in 0..w - 1 {
                v.push(self.xor2(a[i as usize], s));
            }
            v.push(s ^ 1);
        } else {
            self.float_arith(tm, x, &mut v);
        }
        r.clear_copy();
        r.extend_copy(&v);
        sign_of(r, false);
    }

    // `a + b`, `a * b` or `a / b` (`Terms::farith`) into `v`.
    fn float_arith(self: &mut Self, tm: &Terms, x: &Term, v: &mut Vector<u32>) {
        let w = x.w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let mut a = Vector::<u32>::new();
        let mut b = Vector::<u32>::new();
        let mut sp = Vector::<u32>::new();
        self.get(tm, x.a, w, &mut a);
        self.get(tm, x.b, w, &mut b);
        let fa = self.unpack(&a, w, fd);
        let fb = self.unpack(&b, w, fd);
        let (e, m, fo) = Blaster::fmt(w, fd);
        let bias = (1i64 << (e - 1) as i64) - 1;
        let s = self.xor2(fa.s, fb.s);
        if x.op == T_FADD {
            // The operand of greater magnitude first: its exponent is the greater too.
            let mut ma = Vector::<u32>::new();
            let mut mb = Vector::<u32>::new();
            for i in 0..w - 1 {
                ma.push(a[i as usize]);
                mb.push(b[i as usize]);
            }
            let swap = self.ult(&ma, &mb);
            let sbig = self.mux(swap, fb.s, fa.s);
            let mut eb = Vector::<u32>::new();
            let mut es = Vector::<u32>::new();
            let mut gb = Vector::<u32>::new();
            let mut gs = Vector::<u32>::new();
            self.mux_vec(swap, &fb.ee, &fa.ee, &mut eb);
            self.mux_vec(swap, &fa.ee, &fb.ee, &mut es);
            self.mux_vec(swap, &fb.sig, &fa.sig, &mut gb);
            self.mux_vec(swap, &fa.sig, &fb.sig, &mut gs);
            let mut xv = Vector::<u32>::new();
            let mut z = Vector::<u32>::new();
            self.fsum(&gb, &eb, &gs, &es, s, &mut xv, &mut z);
            let mut z2 = Vector::<u32>::new();
            self.sub_k(&z, bias + m as i64, &mut z2);
            // An exact zero is +0, but -0 for two -0s.
            let zs = self.and2(s ^ 1, fa.s);
            self.round_pack(sbig, &xv, &z2, zs, w, fd, true, v);
            self.take_if(fb.inf, &b, v);
            self.take_if(fa.inf, &a, v);
            let both = self.and2(fa.inf, fb.inf);
            let opp = self.and2(both, s);
            let n0 = self.or2(fa.nan, fb.nan);
            let nan = self.or2(n0, opp);
            self.nan_if(nan, w, fd, v);
        } else if x.op == T_FMUL {
            let n = 2 * m + 2;
            let mut p = Vector::<u32>::new();
            let mut q = Vector::<u32>::new();
            for i in 0..n {
                p.push(pick(i <= m, fa.sig[i.min(m) as usize], L_FALSE));
                q.push(pick(i <= m, fb.sig[i.min(m) as usize], L_FALSE));
            }
            let mut xv = Vector::<u32>::new();
            self.mul(&p, &q, &mut xv);
            let mut z0 = Vector::<u32>::new();
            let mut z = Vector::<u32>::new();
            self.add(&fa.ee, &fb.ee, L_FALSE, &mut z0);
            self.sub_k(&z0, 2 * bias + 2 * m as i64, &mut z);
            self.round_pack(s, &xv, &z, s, w, fd, true, v);
            let inf = self.or2(fa.inf, fb.inf);
            Blaster::fspecial(true, s, w, fd, &mut sp);
            self.take_if(inf, &sp, v);
            let n0 = self.or2(fa.nan, fb.nan);
            let i0 = self.and2(fa.inf, fb.zero);
            let i1 = self.and2(fa.zero, fb.inf);
            let n1 = self.or2(i0, i1);
            let nan = self.or2(n0, n1);
            self.nan_if(nan, w, fd, v);
        } else {
            // A quotient of normalized significands, K = M + 3 bits past the point.
            let k = m + 3;
            let mut an = Vector::<u32>::new();
            let mut bn = Vector::<u32>::new();
            let mut la = Vector::<u32>::new();
            let mut lb = Vector::<u32>::new();
            self.normalize(&fa.sig, &mut an, &mut la);
            self.normalize(&fb.sig, &mut bn, &mut lb);
            let mut num = Vector::<u32>::new();
            for _i in 0..k {
                num.push(L_FALSE);
            }
            num.extend_copy(&an);
            let mut q = Vector::<u32>::new();
            let rnz = self.udiv(&num, &bn, &mut q);
            let mut xv = Vector::<u32>::new();
            xv.push(rnz);
            for i in 0..k + 2 {
                xv.push(q[i as usize]);
            }
            let mut ea = Vector::<u32>::new();
            let mut eb = Vector::<u32>::new();
            let mut d = Vector::<u32>::new();
            let mut z = Vector::<u32>::new();
            self.exp_of(&fa.ee, &la, 0, &mut ea);
            self.exp_of(&fb.ee, &lb, 0, &mut eb);
            self.sub(&ea, &eb, &mut d);
            self.sub_k(&d, k as i64 + 1, &mut z);
            self.round_pack(s, &xv, &z, s, w, fd, true, v);
            let zero = self.or2(fa.zero, fb.inf);
            Blaster::fspecial(false, s, w, fd, &mut sp);
            self.take_if(zero, &sp, v);
            // A finite value over zero: infinity, or NaN without infinities.
            let inf = pick(fo, fa.inf, self.or2(fa.inf, fb.zero));
            Blaster::fspecial(true, s, w, fd, &mut sp);
            self.take_if(inf, &sp, v);
            let n0 = self.or2(fa.nan, fb.nan);
            let z2 = pick(fo, fb.zero, self.and2(fa.zero, fb.zero));
            let i2 = self.and2(fa.inf, fb.inf);
            let n1 = self.or2(z2, i2);
            let nan = self.or2(n0, n1);
            self.nan_if(nan, w, fd, v);
        }
    }

    // T_FMID: `b` plus the bound of the reals that round to `a` (`up`: the greatest), rounded once. The
    // reals that round to `a` lie within half the gaps to its neighbors: as integers of a quarter unit of
    // `a`, `4 sig + 2` away from zero and `4 sig - 2` toward it (`4 sig - 1` below a normal power of two,
    // whose lower gap is half; 0 for a zero, whose sign they keep). A bound is one of them when `a` is
    // even, the ties' choice; else a tie of the sum rounds toward `a`. Infinities and NaN as `a + b`.
    fn fmid(self: &mut Self, tm: &Terms, x: &Term, up: bool, v: &mut Vector<u32>) {
        let w = x.w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let mut a = Vector::<u32>::new();
        let mut b = Vector::<u32>::new();
        self.get(tm, x.a, w, &mut a);
        self.get(tm, x.b, w, &mut b);
        let fa = self.unpack(&a, w, fd);
        let fb = self.unpack(&b, w, fd);
        let (_e, m, _fo) = Blaster::fmt(w, fd);
        let bias = (1i64 << (_e - 1) as i64) - 1;
        let mut sm1 = Vector::<u32>::new();
        self.sub_k(&fa.sig, 1, &mut sm1);
        let mut outer = Vector::<u32>::new();
        let mut inner = Vector::<u32>::new();
        let mut quarter = Vector::<u32>::new();
        outer.push(L_FALSE);
        outer.push(L_TRUE);
        outer.extend_copy(&fa.sig);
        inner.push(L_FALSE);
        inner.push(L_TRUE);
        inner.extend_copy(&sm1);
        quarter.push(L_TRUE);
        quarter.push(L_TRUE);
        quarter.extend_copy(&sm1);
        let mut k1 = Vector::<u32>::new();
        Blaster::kbits(1, self.fx, &mut k1);
        let low = self.any(&fa.sig, 0, m as usize);
        let p2 = self.and2(fa.sig[m as usize], low ^ 1);
        let e1 = self.eqv(&fa.ee, &k1);
        let pow2 = self.and2(p2, e1 ^ 1);
        let mut in2 = Vector::<u32>::new();
        self.mux_vec(pow2, &quarter, &inner, &mut in2);
        let mut zeros = Vector::<u32>::new();
        for _i in 0..m + 3 {
            zeros.push(L_FALSE);
        }
        let mut in3 = Vector::<u32>::new();
        self.mux_vec(fa.zero, &zeros, &in2, &mut in3);
        // Away from zero for the upper bound of a positive `a` and the lower of a negative one.
        let away = pick(up, fa.s ^ 1, fa.s);
        let mut sa = Vector::<u32>::new();
        self.mux_vec(away, &outer, &in3, &mut sa);
        let mut sb = Vector::<u32>::new();
        sb.push(L_FALSE);
        sb.push(L_FALSE);
        sb.extend_copy(&fb.sig);
        // The operand of greater magnitude first: its exponent is the greater too.
        let mut ka = sa.clone();
        ka.extend_copy(&fa.ee);
        let mut kb = sb.clone();
        kb.extend_copy(&fb.ee);
        let swap = self.ult(&ka, &kb);
        let sbig = self.mux(swap, fb.s, fa.s);
        let mut eb = Vector::<u32>::new();
        let mut es = Vector::<u32>::new();
        let mut gb = Vector::<u32>::new();
        let mut gs = Vector::<u32>::new();
        self.mux_vec(swap, &fb.ee, &fa.ee, &mut eb);
        self.mux_vec(swap, &fa.ee, &fb.ee, &mut es);
        self.mux_vec(swap, &sb, &sa, &mut gb);
        self.mux_vec(swap, &sa, &sb, &mut gs);
        let s = self.xor2(fa.s, fb.s);
        let mut xv = Vector::<u32>::new();
        let mut z = Vector::<u32>::new();
        self.fsum(&gb, &eb, &gs, &es, s, &mut xv, &mut z);
        let mut z2 = Vector::<u32>::new();
        self.sub_k(&z, bias + m as i64 + 2, &mut z2);
        let zs = self.and2(s ^ 1, fa.s);
        // An odd `a`'s bound rounds away from `a`: the reals past it give the sum plus a little toward `a`,
        // so a tie rounds toward `a`: down for the upper bound, up for the lower, in value.
        self.tie_on = fa.sig[0];
        self.tie_up = pick(up, sbig, sbig ^ 1);
        self.round_pack(sbig, &xv, &z2, zs, w, fd, true, v);
        self.tie_on = L_FALSE;
        self.take_if(fb.inf, &b, v);
        self.take_if(fa.inf, &a, v);
        let both = self.and2(fa.inf, fb.inf);
        let opp = self.and2(both, s);
        let n0 = self.or2(fa.nan, fb.nan);
        let nan = self.or2(n0, opp);
        self.nan_if(nan, w, fd, v);
    }

    // `a % b` (`T_FREM`, C's `fmod`) into `v`: NaN for a NaN operand, an infinite `a` or a zero `b`; `a`
    // where `|a| < |b|` (an infinite `b` too); else `|a| * 2^d mod |b|` of the normalized significands, d
    // the difference of their exponents, by one doubling and subtraction per unit of d, exact, at `b`'s
    // exponent and with `a`'s sign. Where those steps would pass FREM_CELLS, the result is a value that
    // keeps what fmod keeps: below `|b|`, at most `|a|`, of `a`'s sign, not NaN.
    fn frem(self: &mut Self, tm: &Terms, x: &Term, v: &mut Vector<u32>) {
        let w = x.w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let (e, m, _fo) = Blaster::fmt(w, fd);
        let bias = (1i64 << (e - 1) as i64) - 1;
        let mut a = Vector::<u32>::new();
        let mut b = Vector::<u32>::new();
        self.get(tm, x.a, w, &mut a);
        self.get(tm, x.b, w, &mut b);
        let fa = self.unpack(&a, w, fd);
        let fb = self.unpack(&b, w, fd);
        let mut ma = Vector::<u32>::new();
        let mut mb = Vector::<u32>::new();
        for i in 0..w - 1 {
            ma.push(a[i as usize]);
            mb.push(b[i as usize]);
        }
        let less = self.ult(&ma, &mb);
        let keep0 = self.or2(fb.inf, fa.zero);
        let keep = self.or2(keep0, less);
        let n0 = self.or2(fa.nan, fb.nan);
        let n1 = self.or2(fa.inf, fb.zero);
        let nan = self.or2(n0, n1);
        // The steps: one per unit of the greatest exponent difference of normalized values.
        let steps = (1u32 << e) + m;
        if steps as u64 * (m as u64 + 2) <= FREM_CELLS {
            let mut an = Vector::<u32>::new();
            let mut bn = Vector::<u32>::new();
            let mut la = Vector::<u32>::new();
            let mut lb = Vector::<u32>::new();
            self.normalize(&fa.sig, &mut an, &mut la);
            self.normalize(&fb.sig, &mut bn, &mut lb);
            let mut ea = Vector::<u32>::new();
            let mut eb = Vector::<u32>::new();
            let mut d = Vector::<u32>::new();
            self.exp_of(&fa.ee, &la, 0, &mut ea);
            self.exp_of(&fb.ee, &lb, 0, &mut eb);
            self.sub(&ea, &eb, &mut d);
            // R over M + 2 bits, always below 2 * bn; one subtraction first (an < 2 * bn).
            let n = (m + 2) as usize;
            let mut nb = Vector::<u32>::new();
            for i in 0..n + 1 {
                nb.push(pick(i <= m as usize, bn[i.min(m as usize)], L_FALSE) ^ 1);
            }
            let mut rr = Vector::<u32>::new();
            for i in 0..n + 1 {
                rr.push(pick(i <= m as usize, an[i.min(m as usize)], L_FALSE));
            }
            let mut diff = Vector::<u32>::new();
            let mut pk = Vector::<u32>::new();
            self.add(&rr, &nb, L_TRUE, &mut diff);
            let ge0 = diff[n] ^ 1;
            self.mux_vec(ge0, &diff, &rr, &mut pk);
            rr.clear_copy();
            rr.extend_copy(&pk);
            let mut kv = Vector::<u32>::new();
            let mut sh = Vector::<u32>::new();
            for i in 1..steps as i64 + 1 {
                if !self.ok {
                    return;
                }
                // Step i runs where d >= i.
                Blaster::kbits(i, self.fx, &mut kv);
                let on = self.slt(&d, &kv) ^ 1;
                sh.clear_copy();
                sh.push(L_FALSE);
                for j in 0..n {
                    sh.push(rr[j]);
                }
                self.add(&sh, &nb, L_TRUE, &mut diff);
                let ge = self.and2(diff[n] ^ 1, on);
                self.mux_vec(ge, &diff, &sh, &mut pk);
                for j in 0..n + 1 {
                    rr.set(j, self.mux(on, pk[j], rr[j]));
                }
            }
            let mut z = Vector::<u32>::new();
            self.sub_k(&eb, bias + m as i64, &mut z);
            let mut xr = Vector::<u32>::new();
            for i in 0..m + 1 {
                xr.push(rr[i as usize]);
            }
            self.round_pack(fa.s, &xr, &z, fa.s, w, fd, true, v);
        } else {
            // Where neither `a` nor NaN is the result: |v| < |b|, |v| <= |a|, v not NaN, of a's sign.
            let mut mv = Vector::<u32>::new();
            for _i in 0..w - 1 {
                mv.push(self.fresh());
            }
            let mut vw = mv.clone();
            vw.push(fa.s);
            let fv = self.unpack(&vw, w, fd);
            v.clear_copy();
            v.extend_copy(&vw);
            let c0 = self.ult(&mv, &mb);
            let c1 = self.ult(&ma, &mv) ^ 1;
            let c2 = self.and2(c0, c1);
            let c3 = self.and2(c2, fv.nan ^ 1);
            self.cnf.push_clause(keep, nan, c3);
        }
        self.take_if(keep, &a, v);
        self.nan_if(nan, w, fd, v);
    }

    // The quotient of unsigned `num` by `den` (top bit set) into `q` (num's width), by restoring
    // division; whether the remainder is not zero.
    fn udiv(self: &mut Self, num: &Vector<u32>, den: &Vector<u32>, q: &mut Vector<u32>) u32 {
        let n = num.len();
        let m = den.len();
        let mut rem = Vector::<u32>::new();
        let mut nd = Vector::<u32>::new();
        for i in 0..m + 3 {
            nd.push(pick(i < m, den[i.min(m - 1)], L_FALSE) ^ 1);
            if i < m + 1 {
                rem.push(L_FALSE);
            }
        }
        q.clear_copy();
        for _i in 0..n {
            q.push(L_FALSE);
        }
        let mut sh = Vector::<u32>::new();
        let mut diff = Vector::<u32>::new();
        let mut pk = Vector::<u32>::new();
        for s in 0..n {
            if !self.ok {
                return L_FALSE;
            }
            let i = n - 1 - s;
            sh.clear_copy();
            sh.push(num[i]);
            sh.extend_copy(&rem);
            sh.push(L_FALSE);
            self.add(&sh, &nd, L_TRUE, &mut diff);
            let ge = diff[m + 2] ^ 1;
            q.set(i, ge);
            self.mux_vec(ge, &diff, &sh, &mut pk);
            for j in 0..m + 1 {
                rem.set(j, pk[j]);
            }
        }
        return self.any(&rem, 0, m + 1);
    }

    // The integer square root of `rad` (an even count of bits) into `root`; whether the remainder is not
    // zero.
    fn isqrt(self: &mut Self, rad: &Vector<u32>, root: &mut Vector<u32>) u32 {
        let n = rad.len() / 2;
        let mut rem = Vector::<u32>::new();
        for _i in 0..n + 2 {
            rem.push(L_FALSE);
        }
        root.clear_copy();
        for _i in 0..n {
            root.push(L_FALSE);
        }
        let mut sh = Vector::<u32>::new();
        let mut tr = Vector::<u32>::new();
        let mut diff = Vector::<u32>::new();
        let mut pk = Vector::<u32>::new();
        for s in 0..n {
            if !self.ok {
                return L_FALSE;
            }
            let i = n - 1 - s;
            // rem * 4 + the next two bits against root * 4 + 1, over n + 3 bits.
            sh.clear_copy();
            sh.push(rad[2 * i]);
            sh.push(rad[2 * i + 1]);
            for j in 0..n + 1 {
                sh.push(pick(j < n, rem[j.min(n - 1)], L_FALSE));
            }
            tr.clear_copy();
            tr.push(L_FALSE);
            tr.push(L_TRUE);
            for j in 0..n + 1 {
                tr.push(pick(j < n, root[j.min(n - 1)], L_FALSE) ^ 1);
            }
            self.add(&sh, &tr, L_TRUE, &mut diff);
            let ge = diff[n + 2] ^ 1;
            for j in 0..n - 1 {
                root.set(n - 1 - j, root[n - 2 - j]);
            }
            root.set(0, ge);
            self.mux_vec(ge, &diff, &sh, &mut pk);
            for j in 0..n + 2 {
                rem.set(j, pk[j]);
            }
        }
        return self.any(&rem, 0, n + 2);
    }

    // The square root of `a` (fields `fa`, `sb` its bias plus M), width `w`, format `fd`, into `v`.
    fn fsqrt(self: &mut Self, a: &Vector<u32>, fa: &Fp, sb: i64, w: u32, fd: u64, v: &mut Vector<u32>) {
        let (_e, m, _fo) = Blaster::fmt(w, fd);
        let fx = self.fx;
        // value = mn * 2^ex; an odd exponent moves one bit into the significand.
        let mut mn = Vector::<u32>::new();
        let mut lz = Vector::<u32>::new();
        self.normalize(&fa.sig, &mut mn, &mut lz);
        let mut ex = Vector::<u32>::new();
        self.exp_of(&fa.ee, &lz, -sb, &mut ex);
        let odd = ex[0];
        let k = (m + 5) / 2;
        let mut rad = Vector::<u32>::new();
        for _i in 0..2 * k {
            rad.push(L_FALSE);
        }
        for i in 0..m + 2 {
            let lo = pick(i >= 1, mn[(i - pick(i >= 1, 1, 0)).min(m) as usize], L_FALSE);
            let hi = pick(i <= m, mn[i.min(m) as usize], L_FALSE);
            rad.push(self.mux(odd, lo, hi));
        }
        if rad.len() % 2 != 0 {
            rad.push(L_FALSE);
        }
        let mut root = Vector::<u32>::new();
        let rnz = self.isqrt(&rad, &mut root);
        let mut xv = Vector::<u32>::new();
        xv.push(rnz);
        xv.extend_copy(&root);
        // z = (ex - odd) / 2 - K - 1.
        let mut e2 = Vector::<u32>::new();
        ex.set(0, L_FALSE);
        for i in 0..fx {
            e2.push(ex[(i + 1).min(fx - 1) as usize]);
        }
        let mut z = Vector::<u32>::new();
        self.sub_k(&e2, k as i64 + 1, &mut z);
        self.round_pack(L_FALSE, &xv, &z, L_FALSE, w, fd, true, v);
        let pinf = self.and2(fa.inf, fa.s ^ 1);
        let keep = self.or2(fa.zero, pinf);
        self.take_if(keep, a, v);
        let neg = self.and2(fa.s, fa.zero ^ 1);
        let nan = self.or2(fa.nan, neg);
        self.nan_if(nan, w, fd, v);
    }

    // `a` rounded to an integral value (`Terms::frint`) into `v`. On the magnitude's encoding, where the
    // value's fraction is its low M - u bits (u the unbiased exponent, 0 <= u < M): a sum that carries into
    // the next binade leaves less than the mask past it, so the mask gives that binade's first value, the
    // right result. Halves to even add one less than the half, and one more where the integral part is
    // odd.
    fn frint(self: &mut Self, tm: &Terms, x: &Term, v: &mut Vector<u32>) {
        let w = x.w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let md = (tm.k0(x) >> 32) as u16;
        let (e, m, _fo) = Blaster::fmt(w, fd);
        let fx = self.fx;
        let bias = (1i64 << (e - 1) as i64) - 1;
        let n = e + m;
        let mut a = Vector::<u32>::new();
        self.get(tm, x.a, w, &mut a);
        let fa = self.unpack(&a, w, fd);
        let mut mag = Vector::<u32>::new();
        for i in 0..n {
            mag.push(a[i as usize]);
        }
        let mut u = Vector::<u32>::new();
        self.sub_k(&fa.ee, bias, &mut u);
        let mut kv = Vector::<u32>::new();
        Blaster::kbits(m, fx, &mut kv);
        let big = self.slt(&u, &kv) ^ 1;
        let small = u[(fx - 1) as usize];
        // fb = M - u fraction bits: nm = ~0 << fb, half = 1 << (fb - 1).
        let mut fb = Vector::<u32>::new();
        self.sub(&kv, &u, &mut fb);
        let mut fb1 = Vector::<u32>::new();
        self.sub_k(&fb, 1, &mut fb1);
        let mut ones = Vector::<u32>::new();
        let mut one = Vector::<u32>::new();
        for i in 0..n {
            ones.push(L_TRUE);
            one.push(pick(i == 0, L_TRUE, L_FALSE));
        }
        let mut nm = Vector::<u32>::new();
        let mut half = Vector::<u32>::new();
        self.barrel(&ones, &fb, true, false, &mut nm);
        self.barrel(&one, &fb1, true, false, &mut half);
        let mut mask = Vector::<u32>::new();
        for i in 0..n {
            mask.push(nm[i as usize] ^ 1);
        }
        // Up: round adds half; ceil of a positive and floor of a negative add the mask.
        let up_all = if md == FR_CEIL {
            fa.s ^ 1
        } else if md == FR_FLOOR {
            fa.s
        } else {
            L_FALSE
        };
        let mut addend = Vector::<u32>::new();
        let mut cin = L_FALSE;
        if md == FR_ROUND {
            addend.extend_copy(&half);
        } else if md == FR_EVEN {
            // half - 1 is the mask shifted right; the integral part's last bit is at the half's next bit.
            let mut odd = L_FALSE;
            for i in 0..n {
                addend.push(pick(i + 1 < n, mask[(i + 1).min(n - 1) as usize], L_FALSE));
                if i >= 1 {
                    let at = self.and2(half[(i - 1) as usize], mag[i as usize]);
                    odd = self.or2(odd, at);
                }
            }
            cin = odd;
        } else {
            for i in 0..n {
                addend.push(self.and2(up_all, mask[i as usize]));
            }
        }
        let mut sum = Vector::<u32>::new();
        self.add(&mag, &addend, cin, &mut sum);
        let mut r = Vector::<u32>::new();
        for i in 0..n {
            r.push(self.and2(sum[i as usize], nm[i as usize]));
        }
        // Below 1: 0, or 1 where round meets at least a half (halves to even: past a half), or ceil and
        // floor move a nonzero away from 0.
        let mut onev = Vector::<u32>::new();
        Blaster::kbits(bias << m as i64, n, &mut onev);
        Blaster::kbits(-1, fx, &mut kv);
        let to_one = if md == FR_ROUND {
            self.eqv(&u, &kv)
        } else if md == FR_EVEN {
            let h = self.eqv(&u, &kv);
            let fnz = self.any(&a, 0, m as usize);
            self.and2(h, fnz)
        } else if md == FR_TRUNC {
            L_FALSE
        } else {
            self.and2(up_all, fa.zero ^ 1)
        };
        let mut sv = Vector::<u32>::new();
        for i in 0..n {
            sv.push(self.and2(to_one, onev[i as usize]));
        }
        let mut res = Vector::<u32>::new();
        let mut t = Vector::<u32>::new();
        self.mux_vec(small, &sv, &r, &mut t);
        self.mux_vec(big, &mag, &t, &mut res);
        v.clear_copy();
        v.extend_copy(&res);
        v.push(fa.s);
        self.nan_if(fa.nan, w, fd, v);
    }

    // `x * y + z` rounded once (`Terms::ffma`) into `v`.
    fn ffma(self: &mut Self, tm: &Terms, x: &Term, v: &mut Vector<u32>) {
        let w = x.w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let (e, m, _fo) = Blaster::fmt(w, fd);
        let bias = (1i64 << (e - 1) as i64) - 1;
        let mut xa = Vector::<u32>::new();
        let mut ya = Vector::<u32>::new();
        let mut za = Vector::<u32>::new();
        self.get(tm, tm.args[x.a as usize], w, &mut xa);
        self.get(tm, tm.args[(x.a + 1) as usize], w, &mut ya);
        self.get(tm, tm.args[(x.a + 2) as usize], w, &mut za);
        let fx = self.unpack(&xa, w, fd);
        let fy = self.unpack(&ya, w, fd);
        let fz = self.unpack(&za, w, fd);
        let sp = self.xor2(fx.s, fy.s);
        // The exact product, and both values normalized to its 2M + 2 bits.
        let n = 2 * m + 2;
        let mut p0 = Vector::<u32>::new();
        let mut q0 = Vector::<u32>::new();
        for i in 0..n {
            p0.push(pick(i <= m, fx.sig[i.min(m) as usize], L_FALSE));
            q0.push(pick(i <= m, fy.sig[i.min(m) as usize], L_FALSE));
        }
        let mut pr = Vector::<u32>::new();
        self.mul(&p0, &q0, &mut pr);
        let mut ep0 = Vector::<u32>::new();
        let mut ep = Vector::<u32>::new();
        self.add(&fx.ee, &fy.ee, L_FALSE, &mut ep0);
        self.sub_k(&ep0, 2 * bias + 2 * m as i64, &mut ep);
        let mut pn = Vector::<u32>::new();
        let mut lp = Vector::<u32>::new();
        self.normalize(&pr, &mut pn, &mut lp);
        let mut epn = Vector::<u32>::new();
        self.sub(&ep, &lp, &mut epn);
        let mut zv = Vector::<u32>::new();
        for i in 0..n {
            zv.push(pick(i > m, fz.sig[(i - pick(i > m, m + 1, 0)).min(m) as usize], L_FALSE));
        }
        let mut zn = Vector::<u32>::new();
        let mut lzz = Vector::<u32>::new();
        self.normalize(&zv, &mut zn, &mut lzz);
        let mut ezn = Vector::<u32>::new();
        self.exp_of(&fz.ee, &lzz, -bias - 2 * m as i64 - 1, &mut ezn);
        // The greater magnitude first: the greater exponent, then the greater significand.
        let elt = self.slt(&epn, &ezn);
        let eeq = self.eqv(&epn, &ezn);
        let slt0 = self.ult(&pn, &zn);
        let sl = self.and2(eeq, slt0);
        let zbig = self.or2(elt, sl);
        let mut gb = Vector::<u32>::new();
        let mut gs = Vector::<u32>::new();
        let mut eb = Vector::<u32>::new();
        let mut es = Vector::<u32>::new();
        self.mux_vec(zbig, &zn, &pn, &mut gb);
        self.mux_vec(zbig, &pn, &zn, &mut gs);
        self.mux_vec(zbig, &ezn, &epn, &mut eb);
        self.mux_vec(zbig, &epn, &ezn, &mut es);
        let sbig = self.mux(zbig, fz.s, sp);
        let sub = self.xor2(sp, fz.s);
        let mut xs = Vector::<u32>::new();
        let mut zs = Vector::<u32>::new();
        self.fsum(&gb, &eb, &gs, &es, sub, &mut xs, &mut zs);
        self.round_pack(sbig, &xs, &zs, L_FALSE, w, fd, true, v);
        // A zero product: `z`, or a zero of both signs' and; a zero `z`: the product rounded.
        let pz = self.or2(fx.zero, fy.zero);
        let mut alt = Vector::<u32>::new();
        self.round_pack(sp, &pr, &ep, sp, w, fd, true, &mut alt);
        self.take_if(fz.zero, &alt, v);
        let zz = self.and2(sp, fz.s);
        let mut sp0 = Vector::<u32>::new();
        Blaster::fspecial(false, zz, w, fd, &mut sp0);
        let mut pzv = za.clone();
        self.take_if(fz.zero, &sp0, &mut pzv);
        self.take_if(pz, &pzv, v);
        self.take_if(fz.inf, &za, v);
        let pinf = self.or2(fx.inf, fy.inf);
        Blaster::fspecial(true, sp, w, fd, &mut sp0);
        self.take_if(pinf, &sp0, v);
        let n0 = self.or2(fx.nan, fy.nan);
        let n1 = self.or2(n0, fz.nan);
        let i0 = self.and2(fx.inf, fy.zero);
        let i1 = self.and2(fx.zero, fy.inf);
        let i2 = self.or2(i0, i1);
        let pi = self.and2(pinf, fz.inf);
        let opp = self.and2(pi, sub);
        let n2 = self.or2(n1, i2);
        let nan = self.or2(n2, opp);
        self.nan_if(nan, w, fd, v);
    }

    // `a as` integer type (w, sg) of float `a` (`Terms::fconv`, its format `k`): truncated toward zero,
    // saturated at the type's ends, NaN 0; its exact value into `r`.
    fn float_to_int(self: &mut Self, tm: &Terms, x: &Term, r: &mut Vector<u32>) {
        let k = tm.at(x.a).w as u32;
        let sfd = tm.k0(x) & 0xFFFFFFFF;
        self.fx = Blaster::fx_of(k, sfd);
        let fxw = self.fx;
        let (e, m, _fo) = Blaster::fmt(k, sfd);
        let bias = (1i64 << (e - 1) as i64) - 1;
        let mut a = Vector::<u32>::new();
        self.get(tm, x.a, k, &mut a);
        let fa = self.unpack(&a, k, sfd);
        // The unbiased exponent u: below 0 the value truncates to 0, from 67 on it saturates.
        let mut u = Vector::<u32>::new();
        self.sub_k(&fa.ee, bias, &mut u);
        let below = u[(fxw - 1) as usize];
        let mut kv = Vector::<u32>::new();
        Blaster::kbits(67, fxw, &mut kv);
        let big = self.slt(&u, &kv) ^ 1;
        let wt = m + 1 + 67;
        let mut mw = Vector::<u32>::new();
        for i in 0..wt {
            mw.push(pick(i <= m, fa.sig[i.min(m) as usize], L_FALSE));
        }
        let mut amt = Vector::<u32>::new();
        for i in 0..7 {
            amt.push(u[i as usize]);
        }
        let mut sh = Vector::<u32>::new();
        self.barrel(&mw, &amt, true, false, &mut sh);
        // The magnitude floor(sig * 2^u / 2^M) over 68 bits, then the signed value over 70.
        let nb: u32 = 70;
        let mut mag = Vector::<u32>::new();
        for i in 0..nb {
            let t = pick(i < 68, sh[(m + i.min(67)) as usize], L_FALSE);
            let s0 = self.mux(big, pick(i < 68, L_TRUE, L_FALSE), t);
            mag.push(self.and2(below ^ 1, s0));
        }
        let mut sv = Vector::<u32>::new();
        self.neg_if(fa.s, &mag, &mut sv);
        let (lo, hi) = Terms::range(x.w, x.sg);
        let mut lv = Vector::<u32>::new();
        let mut hv = Vector::<u32>::new();
        for i in 0..nb {
            lv.push(pick(num_bit(lo, i), L_TRUE, L_FALSE));
            hv.push(pick(num_bit(hi, i), L_TRUE, L_FALSE));
        }
        let under = self.slt(&sv, &lv);
        let over = self.slt(&hv, &sv);
        let mut c1 = Vector::<u32>::new();
        let mut c2 = Vector::<u32>::new();
        self.mux_vec(under, &lv, &sv, &mut c1);
        self.mux_vec(over, &hv, &c1, &mut c2);
        let kk = x.w as u32 + (!x.sg) as u32;
        r.clear_copy();
        for i in 0..kk {
            r.push(self.and2(fa.nan ^ 1, c2[i as usize]));
        }
    }

    // The IEEE comparison `x` (T_FLT, T_FLE, T_FEQ) of two floats, as a literal.
    fn float_cmp(self: &mut Self, tm: &Terms, x: &Term) u32 {
        let w = tm.at(x.a).w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        self.fx = Blaster::fx_of(w, fd);
        let mut a = Vector::<u32>::new();
        let mut b = Vector::<u32>::new();
        self.get(tm, x.a, w, &mut a);
        self.get(tm, x.b, w, &mut b);
        return self.fcmp_bits(x.op, &a, &b, w, fd);
    }

    // ---- facts of rounded operations ------------------------------------------------------------
    //
    // Clauses that hold of every operation `float_value` builds, which a SAT search over the circuits
    // finds only at great cost: each rounds to nearest an exact result that is monotone in its operands,
    // and rounding to nearest is monotone. Where the results are not NaN:
    //
    // - against its operands: a + b >= a for b >= 0 (<= for b <= 0); a * b against a by b >= 1 or b in [0, 1]
    //   and a's sign; a / b against a likewise for b >= 1 or b in (0, 1]; sqrt(a) between 1 and a, or a and 1;
    //   floor(a) <= a <= ceil(a); trunc, round and their halves to even keep a's side of 0 and trunc does
    //   not grow; fmod: |r| <= |a|, |r| < |b|, r of a's sign;
    // - against an earlier operation of one kind and format (FPAIR_MAX of them): sums by their operands'
    //   order, either pairing; products of nonnegative operands likewise, and of one shared operand by
    //   its sign; quotients of one positive divisor by their dividends, and of one dividend by their
    //   positive divisors; one-operand operations (square root, one rounding mode, one conversion) by
    //   their operands' order.

    // The clause `!c[0] || ... || !c[n - 1] || r`.
    fn imply(self: &mut Self, c: &Vector<u32>, r: u32) {
        for j in 0..c.len() {
            if c[j] == L_FALSE {
                return;
            }
        }
        for j in 0..c.len() {
            if c[j] != L_TRUE {
                self.cnf.push_lit(c[j] ^ 1);
            }
        }
        self.cnf.push_lit(r);
        self.cnf.end();
    }

    // The low `w` bits of float `t`.
    fn fbits(self: &mut Self, tm: &Terms, t: u32, w: u32) Vector<u32> {
        let mut v = Vector::<u32>::new();
        self.get(tm, t, w, &mut v);
        return v;
    }

    // The encoding of `k` times 2^`p` (`k` of up to 2 bits) of width `w`, format `fd`: 0 or 1.
    fn fconst(w: u32, fd: u64, one: bool) Vector<u32> {
        let (e, m, _fo) = Blaster::fmt(w, fd);
        let mut v = Vector::<u32>::new();
        for i in 0..w {
            v.push(pick(one && i >= m && i < m + e - 1, L_TRUE, L_FALSE));
        }
        return v;
    }

    // The facts of float operation `t` (`x`), built.
    fn float_lemmas(self: &mut Self, tm: &Terms, t: u32, x: &Term) {
        let w = x.w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let nc = self.nan_c;
        self.nan_of.insert(t, nc);
        let mut c = Vector::<u32>::new();
        if x.op != T_FTOI && x.op != T_FKEY {
            // A result is NaN only where its operation makes one: every other value it takes is not.
            self.fx = Blaster::fx_of(w, fd);
            let r = self.fbits(tm, t, w);
            let fr = self.unpack(&r, w, fd);
            c.push(fr.nan);
            self.imply(&c, nc);
        }
        if x.op == T_FMID {
            // Either bound of `p + o` is at least `p` where `o >= 0` and at most where `o <= 0`, and at least
            // `o` where `p`'s sign is clear (the reals that round to it are not negative), at most where set.
            self.fx = Blaster::fx_of(w, fd);
            let r = self.fbits(tm, t, w);
            let p = self.fbits(tm, x.a, w);
            let o = self.fbits(tm, x.b, w);
            let zero = Blaster::fconst(w, fd, false);
            let o0 = self.fcmp_bits(T_FLE, &zero, &o, w, fd);
            let o1 = self.fcmp_bits(T_FLE, &o, &zero, w, fd);
            let rp = self.fcmp_bits(T_FLE, &p, &r, w, fd);
            let pr = self.fcmp_bits(T_FLE, &r, &p, w, fd);
            let ro = self.fcmp_bits(T_FLE, &o, &r, w, fd);
            let or0 = self.fcmp_bits(T_FLE, &r, &o, w, fd);
            let ps = p[(w - 1) as usize];
            for (cond, l) in [(o0, rp), (o1, pr), (ps ^ 1, ro), (ps, or0)] {
                c.clear_copy();
                c.push(nc ^ 1);
                c.push(cond);
                self.imply(&c, l);
            }
            self.box_lemmas(tm, t, x, nc);
            return;
        }
        if x.op == T_FFMA {
            // `fma(a, b, c)` is at least `c` where `a * b >= 0`, at most where `a * b <= 0`: the exact sum
            // moves `c` that way, and rounding keeps the order.
            self.fx = Blaster::fx_of(w, fd);
            let r = self.fbits(tm, t, w);
            let a = self.fbits(tm, tm.args[x.a as usize], w);
            let b = self.fbits(tm, tm.args[x.a as usize + 1], w);
            let cc = self.fbits(tm, tm.args[x.a as usize + 2], w);
            let zero = Blaster::fconst(w, fd, false);
            let a0 = self.fcmp_bits(T_FLE, &zero, &a, w, fd);
            let a1 = self.fcmp_bits(T_FLE, &a, &zero, w, fd);
            let b0 = self.fcmp_bits(T_FLE, &zero, &b, w, fd);
            let b1 = self.fcmp_bits(T_FLE, &b, &zero, w, fd);
            let pp = self.and2(a0, b0);
            let nn = self.and2(a1, b1);
            let pn = self.and2(a0, b1);
            let np = self.and2(a1, b0);
            let up = self.or2(pp, nn);
            let dn = self.or2(pn, np);
            let rc = self.fcmp_bits(T_FLE, &cc, &r, w, fd);
            let cr = self.fcmp_bits(T_FLE, &r, &cc, w, fd);
            for (cond, l) in [(up, rc), (dn, cr)] {
                c.clear_copy();
                c.push(nc ^ 1);
                c.push(cond);
                self.imply(&c, l);
            }
            self.box_lemmas(tm, t, x, nc);
            return;
        }
        if x.op == T_ITOF || x.op == T_FTOI || x.op == T_FKEY || x.op == T_FCVT {
            if x.op == T_FCVT {
                self.box_lemmas(tm, t, x, nc);
            }
            self.pair_lemmas(tm, t, x);
            return;
        }
        self.fx = Blaster::fx_of(w, fd);
        let r = self.fbits(tm, t, w);
        let a = self.fbits(tm, x.a, w);
        let zero = Blaster::fconst(w, fd, false);
        let one = Blaster::fconst(w, fd, true);
        let ok = nc ^ 1;
        let a0 = self.fcmp_bits(T_FLE, &zero, &a, w, fd);
        let a1 = self.fcmp_bits(T_FLE, &a, &zero, w, fd);
        let ra = self.fcmp_bits(T_FLE, &a, &r, w, fd);
        let ar = self.fcmp_bits(T_FLE, &r, &a, w, fd);
        if x.op == T_FADD || x.op == T_FMUL || x.op == T_FDIV || x.op == T_FREM {
            let b = self.fbits(tm, x.b, w);
            let b0 = self.fcmp_bits(T_FLE, &zero, &b, w, fd);
            let b1 = self.fcmp_bits(T_FLE, &b, &zero, w, fd);
            if x.op == T_FADD {
                let rb = self.fcmp_bits(T_FLE, &b, &r, w, fd);
                let br = self.fcmp_bits(T_FLE, &r, &b, w, fd);
                for (p, q, up, dn) in [(b0, b1, ra, ar), (a0, a1, rb, br)] {
                    c.clear_copy();
                    c.push(ok);
                    c.push(p);
                    self.imply(&c, up);
                    c.set(1, q);
                    self.imply(&c, dn);
                }
            } else if x.op == T_FMUL || x.op == T_FDIV {
                for i in 0..pick(x.op == T_FMUL, 2u32, 1) {
                    let (p, q) = if i == 0 {
                        (&a, &b)
                    } else {
                        (&b, &a)
                    };
                    let p0 = self.fcmp_bits(T_FLE, &zero, p, w, fd);
                    let p1 = self.fcmp_bits(T_FLE, p, &zero, w, fd);
                    let rp = self.fcmp_bits(T_FLE, p, &r, w, fd);
                    let pr = self.fcmp_bits(T_FLE, &r, p, w, fd);
                    let q_big = self.fcmp_bits(T_FLE, &one, q, w, fd);
                    let q_lo = self.fcmp_bits(pick(x.op == T_FMUL, T_FLE, T_FLT), &zero, q, w, fd);
                    let q_hi = self.fcmp_bits(T_FLE, q, &one, w, fd);
                    let small = self.and2(q_lo, q_hi);
                    // |r| >= |p| for a product by q >= 1 or a quotient by q in (0, 1]; |r| <= |p| the other way.
                    let (grow, shrink) = if x.op == T_FMUL {
                        (q_big, small)
                    } else {
                        (small, q_big)
                    };
                    for (cond, away) in [(grow, true), (shrink, false)] {
                        c.clear_copy();
                        c.push(ok);
                        c.push(cond);
                        c.push(p0);
                        self.imply(&c, pick(away, rp, pr));
                        c.set(2, p1);
                        self.imply(&c, pick(away, pr, rp));
                    }
                }
                // Sign of non-NaN product/quotient (`a.s ^ b.s`), non-negativity of squares, and `a / a == 1`.
                let sx = self.xor2(a[(w - 1) as usize], b[(w - 1) as usize]);
                let s_ok = self.xor2(r[(w - 1) as usize], sx) ^ 1;
                c.clear_copy();
                c.push(ok);
                self.imply(&c, s_ok);
                if x.a == x.b {
                    if x.op == T_FMUL {
                        let r0 = self.fcmp_bits(T_FLE, &zero, &r, w, fd);
                        self.imply(&c, r0);
                    } else {
                        let fa = self.unpack(&a, w, fd);
                        c.clear_copy();
                        c.push(fa.nan ^ 1);
                        c.push(fa.inf ^ 1);
                        c.push(fa.zero ^ 1);
                        let is_one = self.eqv(&r, &one);
                        self.imply(&c, is_one);
                    }
                }
            } else {
                // fmod: |r| <= |a|, |r| < |b|, r of a's sign.
                let mut ma = Vector::<u32>::new();
                let mut mb = Vector::<u32>::new();
                let mut mr = Vector::<u32>::new();
                for i in 0..w - 1 {
                    ma.push(a[i as usize]);
                    mb.push(b[i as usize]);
                    mr.push(r[i as usize]);
                }
                c.clear_copy();
                c.push(ok);
                let le_a = self.ult(&ma, &mr) ^ 1;
                self.imply(&c, le_a);
                let lt_b = self.ult(&mr, &mb);
                self.imply(&c, lt_b);
                let same = self.xor2(r[(w - 1) as usize], a[(w - 1) as usize]) ^ 1;
                self.imply(&c, same);
                return;
            }
        } else if x.op == T_FSQRT {
            let a_big = self.fcmp_bits(T_FLE, &one, &a, w, fd);
            let a_hi = self.fcmp_bits(T_FLE, &a, &one, w, fd);
            let r_big = self.fcmp_bits(T_FLE, &one, &r, w, fd);
            let r_hi = self.fcmp_bits(T_FLE, &r, &one, w, fd);
            c.clear_copy();
            c.push(a_big);
            self.imply(&c, r_big);
            self.imply(&c, ar);
            c.clear_copy();
            c.push(a0);
            c.push(a_hi);
            self.imply(&c, ra);
            self.imply(&c, r_hi);
            // Finite positive normal `a` gives finite positive normal `sqrt(a)` with biased exponent
            // `floor((Ea + bias) / 2)` (even unbiased exponent) or that plus 1 (odd).
            let (e, m, fo) = Blaster::fmt(w, fd);
            if !fo && e >= 2 && m >= 1 {
                let fa = self.unpack(&a, w, fd);
                let fr = self.unpack(&r, w, fd);
                let mut a_norm = self.and2(fa.sig[m as usize], fa.s ^ 1);
                a_norm = self.and2(a_norm, fa.inf ^ 1);
                a_norm = self.and2(a_norm, fa.nan ^ 1);
                c.clear_copy();
                c.push(a_norm);
                self.imply(&c, fr.sig[m as usize]);
                self.imply(&c, fr.s ^ 1);
                self.imply(&c, fr.inf ^ 1);
                self.imply(&c, fr.nan ^ 1);
                let bias = (1i64 << (e - 1) as i64) - 1;
                let mut ea = Vector::<u32>::with_capacity((e + 1) as usize);
                let mut er = Vector::<u32>::with_capacity(e as usize);
                for i in 0..e {
                    ea.push(a[(m + i) as usize]);
                    er.push(r[(m + i) as usize]);
                }
                ea.push(L_FALSE);
                let mut bv = Vector::<u32>::new();
                Blaster::kbits(bias, e + 1, &mut bv);
                let mut sum = Vector::<u32>::new();
                self.add(&ea, &bv, L_FALSE, &mut sum);
                let mut h = Vector::<u32>::with_capacity(e as usize);
                for i in 0..e {
                    h.push(sum[(i + 1) as usize]);
                }
                let mut h1 = Vector::<u32>::new();
                let mut zv = Vector::<u32>::new();
                Blaster::kbits(0, e, &mut zv);
                self.add(&h, &zv, L_TRUE, &mut h1);
                let eq_h = self.eqv(&er, &h);
                let eq_h1 = self.eqv(&er, &h1);
                let eq_either = self.or2(eq_h, eq_h1);
                // `bias = 2^(e - 1) - 1` is odd, so unbiased `Ea - bias` is even iff `Ea[0]` is 1.
                self.imply(&c, eq_either);
                c.push(ea[0]);
                self.imply(&c, eq_h);
            }
        } else if x.op == T_FRINT {
            let md = (tm.k0(x) >> 32) as u16;
            let r0 = self.fcmp_bits(T_FLE, &zero, &r, w, fd);
            let r1 = self.fcmp_bits(T_FLE, &r, &zero, w, fd);
            c.clear_copy();
            c.push(ok);
            if md == FR_FLOOR {
                self.imply(&c, ar);
            } else if md == FR_CEIL {
                self.imply(&c, ra);
            } else {
                c.push(a0);
                self.imply(&c, r0);
                if md == FR_TRUNC {
                    self.imply(&c, ar);
                }
                c.set(1, a1);
                self.imply(&c, r1);
                if md == FR_TRUNC {
                    self.imply(&c, ra);
                }
            }
        }
        self.box_lemmas(tm, t, x, nc);
        self.pair_lemmas(tm, t, x);
    }

    // The facts of float operation `t` (`x`) against the earlier operations of its kind and format.
    fn pair_lemmas(self: &mut Self, tm: &Terms, t: u32, x: &Term) {
        let mut seen: u32 = 0;
        let mut j = self.fterms.len();
        for _k in 0..self.fterms.len() {
            if seen >= FPAIR_MAX || !self.ok {
                break;
            }
            j -= 1;
            let u = self.fterms[j];
            let y = tm.at(u);
            if y.op != x.op || y.k_ix != x.k_ix && *tm.num_ref(&y) != *tm.num_ref(x) || y.w != x.w || y.sg != x.sg || tm.at(
                y.a,
            ).w != tm.at(x.a).w || tm.at(y.a).sg != tm.at(x.a).sg {
                continue;
            }
            seen += 1;
            self.pair(tm, t, x, u, &y);
        }
        self.cross_float_lemmas(tm, t, x);
        self.fterms.push(t);
    }

    // Whether two's-complement `v` fits in `k` signed bits (`-2^(k-1) <= v <= 2^(k-1) - 1`).
    fn fits_signed(self: &mut Self, v: &Vector<u32>, k: u32) u32 {
        let n = v.len() as u32;
        if n <= k {
            return L_TRUE;
        }
        let s = v[(k - 1) as usize];
        let mut ok = L_TRUE;
        for i in k..n {
            let same = self.xor2(v[i as usize], s) ^ 1;
            ok = self.and2(ok, same);
        }
        return ok;
    }

    // Whether two's-complement `v` fits in integer type `(w, sg)`.
    fn fits_int_ty(self: &mut Self, v: &Vector<u32>, w: u32, sg: bool) u32 {
        if sg {
            return self.fits_signed(v, w);
        }
        let n = v.len() as u32;
        let mut ok = v[(n - 1) as usize] ^ 1;
        for i in w..n {
            ok = self.and2(ok, v[i as usize] ^ 1);
        }
        return ok;
    }

    // Whether two integer terms `a` and `b` hold the same exact signed value.
    fn int_eq_term(self: &mut Self, tm: &Terms, a: u32, b: u32) u32 {
        if a == b {
            return L_TRUE;
        }
        let n = self.nat_of(tm, a).max(self.nat_of(tm, b));
        let mut va = Vector::<u32>::new();
        let mut vb = Vector::<u32>::new();
        self.get(tm, a, n, &mut va);
        self.get(tm, b, n, &mut vb);
        return self.eqv(&va, &vb);
    }

    // Duality between `sq_t = T_FSQRT(b)` and `mul_t = T_FMUL(a, a)` in one format (`m >= 3`):
    // where `p = a * a` is finite normal (or `a == 0`), `p <= b ==> |a| <= sqrt(b)` and
    // `0 <= b <= p ==> sqrt(b) <= |a|`.
    fn sqrt_mul_pair(self: &mut Self, tm: &Terms, sq_t: u32, mul_t: u32) {
        let sx = tm.at(sq_t);
        let mx = tm.at(mul_t);
        let w = sx.w as u32;
        let fd = tm.k0(&sx) & 0xFFFFFFFF;
        if mx.w as u32 != w || (tm.k0(&mx) & 0xFFFFFFFF) != fd || mx.a != mx.b {
            return;
        }
        let (_e, m, _fo) = Blaster::fmt(w, fd);
        if m < 3 {
            return;
        }
        self.fx = Blaster::fx_of(w, fd);
        let r = self.fbits(tm, sq_t, w);
        let b = self.fbits(tm, sx.a, w);
        let p = self.fbits(tm, mul_t, w);
        let a = self.fbits(tm, mx.a, w);
        let fa = self.unpack(&a, w, fd);
        let fp = self.unpack(&p, w, fd);
        let fr = self.unpack(&r, w, fd);
        let mut ma = a.clone();
        ma.set((w - 1) as usize, L_FALSE);
        let mut p_norm = self.and2(fp.sig[m as usize], fp.inf ^ 1);
        p_norm = self.and2(p_norm, fp.nan ^ 1);
        let p_ok = self.or2(p_norm, fa.zero);
        let mut ok = self.and2(fr.nan ^ 1, fp.nan ^ 1);
        ok = self.and2(ok, fa.nan ^ 1);
        ok = self.and2(ok, p_ok);
        let zero = Blaster::fconst(w, fd, false);
        let p_le_b = self.fcmp_bits(T_FLE, &p, &b, w, fd);
        let b_le_p = self.fcmp_bits(T_FLE, &b, &p, w, fd);
        let b_nn = self.fcmp_bits(T_FLE, &zero, &b, w, fd);
        let a_le_r = self.fcmp_bits(T_FLE, &ma, &r, w, fd);
        let r_le_a = self.fcmp_bits(T_FLE, &r, &ma, w, fd);
        let mut c = Vector::<u32>::new();
        c.push(ok);
        c.push(p_le_b);
        self.imply(&c, a_le_r);
        c.clear_copy();
        c.push(ok);
        c.push(b_nn);
        c.push(b_le_p);
        self.imply(&c, r_le_a);
    }

    // Exact-integer bridge between `itof_t = T_ITOF(n)` and `ftoi_t = T_FTOI(y)` in one IEEE format:
    // where `n` is exact in `(w, fd)` and fits `ftoi_t`'s integer type, truncation toward zero keeps
    // `n <= y ==> n <= trunc(y)` and `0 <= y < n ==> trunc(y) < n` (and the signed mirror for `n <= 0`).
    fn itof_ftoi_pair(self: &mut Self, tm: &Terms, itof_t: u32, ftoi_t: u32) {
        let ix = tm.at(itof_t);
        let fx = tm.at(ftoi_t);
        let fw = ix.w as u32;
        let fd = tm.k0(&ix) & 0xFFFFFFFF;
        if tm.at(fx.a).w as u32 != fw || (tm.k0(&fx) & 0xFFFFFFFF) != fd {
            return;
        }
        let (e, m, fo) = Blaster::fmt(fw, fd);
        let bias = (1i64 << (e - 1) as i64) - 1;
        if fo || bias < m as i64 + 1 {
            return;
        }
        self.fx = Blaster::fx_of(fw, fd);
        let u = self.fbits(tm, itof_t, fw);
        let y = self.fbits(tm, fx.a, fw);
        let nn = self.nat_of(tm, ix.a);
        let vn = self.nat_of(tm, ftoi_t);
        let k = nn.max(vn);
        let mut nb = Vector::<u32>::new();
        let mut vb = Vector::<u32>::new();
        self.get(tm, ix.a, k, &mut nb);
        self.get(tm, ftoi_t, k, &mut vb);
        let n_exact = self.fits_signed(&nb, m + 2);
        let n_fits = self.fits_int_ty(&nb, fx.w, fx.sg);
        let base = self.and2(n_exact, n_fits);
        let zero = Blaster::fconst(fw, fd, false);
        let n_nn = nb[(k - 1) as usize] ^ 1;
        let u_le_y = self.fcmp_bits(T_FLE, &u, &y, fw, fd);
        let y_lt_u = self.fcmp_bits(T_FLT, &y, &u, fw, fd);
        let y_nn = self.fcmp_bits(T_FLE, &zero, &y, fw, fd);
        let v_lt_n = self.slt(&vb, &nb);
        let mut c = Vector::<u32>::new();
        c.push(base);
        c.push(n_nn);
        c.push(u_le_y);
        self.imply(&c, v_lt_n ^ 1);
        c.clear_copy();
        c.push(base);
        c.push(n_nn);
        c.push(y_nn);
        c.push(y_lt_u);
        self.imply(&c, v_lt_n);
        if fx.sg {
            let mut iz = Vector::<u32>::new();
            Blaster::kbits(0, k, &mut iz);
            let n_np = self.slt(&iz, &nb) ^ 1;
            let y_le_u = self.fcmp_bits(T_FLE, &y, &u, fw, fd);
            let u_lt_y = self.fcmp_bits(T_FLT, &u, &y, fw, fd);
            let y_np = self.fcmp_bits(T_FLE, &y, &zero, fw, fd);
            let n_lt_v = self.slt(&nb, &vb);
            c.clear_copy();
            c.push(base);
            c.push(n_np);
            c.push(y_le_u);
            self.imply(&c, n_lt_v ^ 1);
            c.clear_copy();
            c.push(base);
            c.push(n_np);
            c.push(y_np);
            c.push(u_lt_y);
            self.imply(&c, n_lt_v);
        }
    }

    // Exact-factor integer bridge: `fl(a) * fl(b) == fl(a * b)` and `fl(a) + fl(b) == fl(a + b)` where
    // both integer operands are exact in `(w, fd)` and the integer operation does not wrap.
    fn itof_arith_pair(self: &mut Self, tm: &Terms, op_t: u32, itof_t: u32) {
        let ox = tm.at(op_t);
        let ix = tm.at(itof_t);
        let fw = ox.w as u32;
        let fd = tm.k0(&ox) & 0xFFFFFFFF;
        if ix.w as u32 != fw || (tm.k0(&ix) & 0xFFFFFFFF) != fd {
            return;
        }
        let (_e, m, fo) = Blaster::fmt(fw, fd);
        if fo {
            return;
        }
        let fa_t = tm.at(ox.a);
        let fb_t = tm.at(ox.b);
        if fa_t.op != T_ITOF || fb_t.op != T_ITOF {
            return;
        }
        let want_op = pick(ox.op == T_FMUL, T_MUL, T_ADD);
        let mut p = ix.a;
        let mut cast_ty = false;
        let mut cw: u32 = 0;
        let mut csg = false;
        let px0 = tm.at(p);
        if px0.op == T_CAST && !exact_w(px0.w) && !tm.is_bool(px0.a) {
            cast_ty = true;
            cw = px0.w;
            csg = px0.sg;
            p = px0.a;
        }
        let px = tm.at(p);
        if px.op != want_op {
            return;
        }
        let a = fa_t.a;
        let b = fb_t.a;
        let e1a = self.int_eq_term(tm, a, px.a);
        let e1b = self.int_eq_term(tm, b, px.b);
        let match1 = self.and2(e1a, e1b);
        let eq_args = if a == b && px.a == px.b {
            match1
        } else {
            let e2a = self.int_eq_term(tm, a, px.b);
            let e2b = self.int_eq_term(tm, b, px.a);
            let match2 = self.and2(e2a, e2b);
            self.or2(match1, match2)
        };
        if eq_args == L_FALSE {
            return;
        }
        let na = self.nat_of(tm, a);
        let nb = self.nat_of(tm, b);
        let mut va = Vector::<u32>::new();
        let mut vb = Vector::<u32>::new();
        self.get(tm, a, na, &mut va);
        self.get(tm, b, nb, &mut vb);
        let a_ex = self.fits_signed(&va, m + 2);
        let b_ex = self.fits_signed(&vb, m + 2);
        let mut cond = self.and2(eq_args, self.and2(a_ex, b_ex));
        if cast_ty {
            let np = self.nat_of(tm, p);
            let mut vp = Vector::<u32>::new();
            self.get(tm, p, np, &mut vp);
            let no_wrap = self.fits_int_ty(&vp, cw, csg);
            cond = self.and2(cond, no_wrap);
        }
        self.fx = Blaster::fx_of(fw, fd);
        let fr = self.fbits(tm, op_t, fw);
        let fi = self.fbits(tm, itof_t, fw);
        let eq_f = self.fcmp_bits(T_FEQ, &fr, &fi, fw, fd);
        let mut c = Vector::<u32>::new();
        c.push(cond);
        self.imply(&c, eq_f);
    }

    // Cross-operation IEEE-754 facts for float operation `t` (`x`):
    // - `sqrt(b) * sqrt(b)` lies within 1 ULP of finite positive normal `b`;
    // - `sqrt(b)` vs `a * a` duality;
    // - `T_ITOF` vs `T_FTOI` exact-integer truncation;
    // - `T_FMUL`/`T_FADD` of exact `T_ITOF`s against `T_ITOF` of the integer product/sum.
    fn cross_float_lemmas(self: &mut Self, tm: &Terms, t: u32, x: &Term) {
        // 1-ULP round-trip for `q = sqrt(b) * sqrt(b)` on finite positive normal `b`.
        if x.op == T_FMUL && x.a == x.b {
            let rx = tm.at(x.a);
            let w = x.w as u32;
            let fd = tm.k0(x) & 0xFFFFFFFF;
            let (_e, m, fo) = Blaster::fmt(w, fd);
            if rx.op == T_FSQRT && rx.w as u32 == w && (tm.k0(&rx) & 0xFFFFFFFF) == fd && !fo && m >= 3 {
                self.fx = Blaster::fx_of(w, fd);
                let b = self.fbits(tm, rx.a, w);
                let q = self.fbits(tm, t, w);
                let fb = self.unpack(&b, w, fd);
                let fq = self.unpack(&q, w, fd);
                let mut b_norm = self.and2(fb.sig[m as usize], fb.s ^ 1);
                b_norm = self.and2(b_norm, fb.inf ^ 1);
                b_norm = self.and2(b_norm, fb.nan ^ 1);
                b_norm = self.and2(b_norm, fq.nan ^ 1);
                let mw = w - 1;
                let mut bm = Vector::<u32>::with_capacity(mw as usize);
                let mut qm = Vector::<u32>::with_capacity(mw as usize);
                for i in 0..mw {
                    bm.push(b[i as usize]);
                    qm.push(q[i as usize]);
                }
                let mut one_m = Vector::<u32>::new();
                Blaster::kbits(1, mw, &mut one_m);
                let mut bm_lo = Vector::<u32>::new();
                let mut bm_hi = Vector::<u32>::new();
                self.sub(&bm, &one_m, &mut bm_lo);
                self.add(&bm, &one_m, L_FALSE, &mut bm_hi);
                let ge_lo = self.ult(&qm, &bm_lo) ^ 1;
                let le_hi = self.ult(&bm_hi, &qm) ^ 1;
                let mut c = Vector::<u32>::new();
                c.push(b_norm);
                self.imply(&c, fq.s ^ 1);
                self.imply(&c, ge_lo);
                self.imply(&c, le_hi);
            }
        }
        let mut seen_sm: u32 = 0;
        let mut seen_if: u32 = 0;
        let mut seen_ia: u32 = 0;
        let mut j = self.fterms.len();
        for _k in 0..self.fterms.len() {
            if !self.ok {
                break;
            }
            j -= 1;
            let u = self.fterms[j];
            let y = tm.at(u);
            if x.op == T_FSQRT && y.op == T_FMUL && y.a == y.b && seen_sm < FPAIR_MAX {
                seen_sm += 1;
                self.sqrt_mul_pair(tm, t, u);
            } else if x.op == T_FMUL && x.a == x.b && y.op == T_FSQRT && seen_sm < FPAIR_MAX {
                seen_sm += 1;
                self.sqrt_mul_pair(tm, u, t);
            }
            if x.op == T_ITOF && y.op == T_FTOI && seen_if < FPAIR_MAX {
                seen_if += 1;
                self.itof_ftoi_pair(tm, t, u);
            } else if x.op == T_FTOI && y.op == T_ITOF && seen_if < FPAIR_MAX {
                seen_if += 1;
                self.itof_ftoi_pair(tm, u, t);
            }
            if (x.op == T_FMUL || x.op == T_FADD) && y.op == T_ITOF && seen_ia < FPAIR_MAX {
                seen_ia += 1;
                self.itof_arith_pair(tm, t, u);
            } else if x.op == T_ITOF && (y.op == T_FMUL || y.op == T_FADD) && seen_ia < FPAIR_MAX {
                seen_ia += 1;
                self.itof_arith_pair(tm, u, t);
            }
        }
    }

    // The facts of two operations `t` (`x`) and `u` (`y`) of one kind and format.
    fn pair(self: &mut Self, tm: &Terms, t: u32, x: &Term, u: u32, y: &Term) {
        let w = x.w as u32;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let mut c = Vector::<u32>::new();
        if x.op == T_FTOI || x.op == T_ITOF {
            // `as` saturates and is monotone, NaN aside; an integer rounds monotonically.
            let (n, fl) = if x.op == T_FTOI {
                (w + (!x.sg) as u32, false)
            } else {
                (self.nat_of(tm, x.a).max(self.nat_of(tm, y.a)), true)
            };
            let sw = tm.at(x.a).w as u32;
            let sfd = tm.k0(x) & 0xFFFFFFFF;
            let (ta, ua) = if fl {
                let mut p = Vector::<u32>::new();
                let mut q = Vector::<u32>::new();
                self.get(tm, x.a, n, &mut p);
                self.get(tm, y.a, n, &mut q);
                (p, q)
            } else {
                self.fx = Blaster::fx_of(sw, sfd);
                (self.fbits(tm, x.a, sw), self.fbits(tm, y.a, sw))
            };
            let (tr, ur) = if fl {
                self.fx = Blaster::fx_of(w, sfd);
                (self.fbits(tm, t, w), self.fbits(tm, u, w))
            } else {
                let mut p = Vector::<u32>::new();
                let mut q = Vector::<u32>::new();
                self.get(tm, t, n, &mut p);
                self.get(tm, u, n, &mut q);
                (p, q)
            };
            for d in 0..2 {
                let (p, q, pr, qr) = pick(d == 0, (&ta, &ua, &tr, &ur), (&ua, &ta, &ur, &tr));
                let le = if fl {
                    self.slt(q, p) ^ 1
                } else {
                    self.fcmp_bits(T_FLE, p, q, sw, sfd)
                };
                let res = if fl {
                    self.fcmp_bits(T_FLE, pr, qr, w, sfd)
                } else {
                    self.slt(qr, pr) ^ 1
                };
                c.clear_copy();
                c.push(le);
                self.imply(&c, res);
            }
            return;
        }
        if x.op == T_FKEY {
            // Of values not NaN, the keys' order is the IEEE order but for -0 below +0.
            self.fx = Blaster::fx_of(w, fd);
            let xa = self.fbits(tm, x.a, w);
            let ya = self.fbits(tm, y.a, w);
            let kx = self.fbits(tm, t, w);
            let ky = self.fbits(tm, u, w);
            let fa = self.unpack(&xa, w, fd);
            let fb = self.unpack(&ya, w, fd);
            let ok = self.and2(fa.nan ^ 1, fb.nan ^ 1);
            for d in 0..2 {
                let (p, q, kp, kq) = if d == 0 {
                    (&xa, &ya, &kx, &ky)
                } else {
                    (&ya, &xa, &ky, &kx)
                };
                let lt = self.fcmp_bits(T_FLT, p, q, w, fd);
                let le = self.fcmp_bits(T_FLE, p, q, w, fd);
                let klt = self.ult(kp, kq);
                let kle = self.ult(kq, kp) ^ 1;
                c.clear_copy();
                c.push(ok);
                c.push(lt);
                self.imply(&c, klt);
                c.set(1, kle);
                self.imply(&c, le);
            }
            return;
        }
        let sw = tm.at(x.a).w as u32;
        let sfd = pick(x.op == T_FCVT, tm.k0(x) >> 32, fd);
        self.fx = Blaster::fx_of(w, fd).max(Blaster::fx_of(sw, sfd));
        let tr = self.fbits(tm, t, w);
        let ur = self.fbits(tm, u, w);
        let nt = *self.nan_of.get(&t).unwrap();
        let nu = *self.nan_of.get(&u).unwrap();
        let ok = self.and2(nt ^ 1, nu ^ 1);
        let t_le = self.fcmp_bits(T_FLE, &tr, &ur, w, fd);
        let u_le = self.fcmp_bits(T_FLE, &ur, &tr, w, fd);
        let xa = self.fbits(tm, x.a, sw);
        let ya = self.fbits(tm, y.a, sw);
        let le_a = self.fcmp_bits(T_FLE, &xa, &ya, sw, sfd);
        let ge_a = self.fcmp_bits(T_FLE, &ya, &xa, sw, sfd);
        if unary_op(x.op) {
            c.push(ok);
            c.push(le_a);
            self.imply(&c, t_le);
            c.set(1, ge_a);
            self.imply(&c, u_le);
            return;
        }
        let xb = self.fbits(tm, x.b, w);
        let yb = self.fbits(tm, y.b, w);
        let le_b = self.fcmp_bits(T_FLE, &xb, &yb, w, fd);
        let ge_b = self.fcmp_bits(T_FLE, &yb, &xb, w, fd);
        let zero = Blaster::fconst(w, fd, false);
        if x.op == T_FADD || x.op == T_FMUL {
            // Either pairing of the operands; products only of nonnegative ones.
            let le_ab = self.fcmp_bits(T_FLE, &xa, &yb, w, fd);
            let ge_ab = self.fcmp_bits(T_FLE, &yb, &xa, w, fd);
            let le_ba = self.fcmp_bits(T_FLE, &xb, &ya, w, fd);
            let ge_ba = self.fcmp_bits(T_FLE, &ya, &xb, w, fd);
            let mut pos = L_TRUE;
            if x.op == T_FMUL {
                for v in [&xa, &xb, &ya, &yb] {
                    let nn = self.fcmp_bits(T_FLE, &zero, v, w, fd);
                    pos = self.and2(pos, nn);
                }
            }
            for (p, q, side) in [(le_a, le_b, true), (le_ab, le_ba, true), (ge_a, ge_b, false), (ge_ab, ge_ba, false)] {
                c.clear_copy();
                c.push(ok);
                c.push(pos);
                c.push(p);
                c.push(q);
                self.imply(&c, pick(side, t_le, u_le));
            }
            if x.op == T_FADD {
                return;
            }
        }
        // One shared operand: products by its sign; quotients by a positive divisor or a shared dividend.
        for s in 0..4 {
            let (sx, sy, ox, oy) = if s == 0 {
                (x.a, y.a, &xb, &yb)
            } else if s == 1 {
                (x.b, y.b, &xa, &ya)
            } else if s == 2 {
                (x.a, y.b, &xb, &ya)
            } else {
                (x.b, y.a, &xa, &yb)
            };
            if sx != sy || x.op == T_FDIV && s >= 2 {
                continue;
            }
            let sv = self.fbits(tm, sx, w);
            let o_le = self.fcmp_bits(T_FLE, ox, oy, w, fd);
            let o_ge = self.fcmp_bits(T_FLE, oy, ox, w, fd);
            let (pos, neg) = if x.op == T_FDIV && s == 1 {
                (self.fcmp_bits(T_FLT, &zero, &sv, w, fd), self.fcmp_bits(T_FLT, &sv, &zero, w, fd))
            } else {
                (self.fcmp_bits(T_FLE, &zero, &sv, w, fd), self.fcmp_bits(T_FLE, &sv, &zero, w, fd))
            };
            if x.op == T_FDIV && s == 0 {
                // a / b against a / b' for 0 < b <= b': the greater divisor, the lesser quotient for a >= 0.
                let bx = self.fcmp_bits(T_FLT, &zero, ox, w, fd);
                let by = self.fcmp_bits(T_FLT, &zero, oy, w, fd);
                let both = self.and2(bx, by);
                for (o, side) in [(o_le, false), (o_ge, true)] {
                    c.clear_copy();
                    c.push(ok);
                    c.push(both);
                    c.push(o);
                    c.push(pos);
                    self.imply(&c, pick(side, t_le, u_le));
                    c.set(3, neg);
                    self.imply(&c, pick(side, u_le, t_le));
                }
                continue;
            }
            for (o, side) in [(o_le, true), (o_ge, false)] {
                c.clear_copy();
                c.push(ok);
                c.push(o);
                c.push(pos);
                self.imply(&c, pick(side, t_le, u_le));
                c.set(2, neg);
                self.imply(&c, pick(side, u_le, t_le));
            }
        }
    }

    // ---- bounds of `f32` and `f64` results ------------------------------------------------------------
    //
    // A result of a monotone rounded operation lies between the results at the corners of its operands'
    // bounds (an interval of each): rounding to nearest is monotone, and so is each exact operation in
    // each operand over such a box (a product, a quotient by a divisor of one sign: at a corner). The
    // bounds of a value are the constants the encoding's term table compares it with, a constant's own,
    // and those of the operations below it: the host computes each corner once, and the facts state the
    // results' bounds where the operands' hold. Only the host's formats: it computes their corners.

    // The constants term `t` is compared with, which bound it (`cands`, made once per encoding).
    fn cands_of(self: &mut Self, tm: &Terms, t: u32) Vector<u64> {
        if !self.cands_made {
            self.cands_made = true;
            for u in 0..tm.ts.len() {
                let x = tm.at(u as u32);
                if x.op != T_FLT && x.op != T_FLE && x.op != T_FEQ {
                    continue;
                }
                let (y, z) = (tm.at(x.a), tm.at(x.b));
                let (v, kv) = if y.op == T_INT && z.op != T_INT {
                    (x.b, tm.k0(&y))
                } else if z.op == T_INT && y.op != T_INT {
                    (x.a, tm.k0(&z))
                } else {
                    continue;
                };
                // A NaN bounds nothing: every order comparison with it is false.
                let vw = tm.at(v).w;
                if (vw == 32 || vw == 64) && host_nan(kv, vw) {
                    continue;
                }
                let cs = self.cands.entry(v).or_insert_with(|| Vector::<u64>::new());
                if !cs.contains(&kv) && cs.len() < BOX_CANDS {
                    cs.push(kv);
                }
            }
        }
        return switch self.cands.get(&t) {
            Some(c) => c.clone(),
            None => Vector::<u64>::new(),
        };
    }

    // The bounds (lo, hi pairs, encodings) known of float `t` of the host's width `w`: a constant's, a
    // negation's and a magnitude's from their operand's, an operation's (`boxes`), and pairs of the
    // constants `t` is compared with, each alone with an infinity on its other side.
    fn bounds_of(self: &mut Self, tm: &Terms, t: u32, w: u16) Vector<u64> {
        let x = tm.at(t);
        let mut out = Vector::<u64>::new();
        let (sb, mg) = (fsign(w), fsign(w) - 1);
        let inf = pick(w == 32, 0x7F800000u64, 0x7FF0000000000000u64);
        if x.op == T_INT {
            out.push(tm.k0(&x));
            out.push(tm.k0(&x));
            return out;
        }
        if (x.op == T_BXOR || x.op == T_BAND) && tm.at(x.b).op == T_INT && tm.k0_at(x.b) == pick(x.op == T_BXOR, sb, mg) {
            let inner = self.bounds_of(tm, x.a, w);
            for j in 0..inner.len() / 2 {
                let (lo, hi) = (inner[2 * j], inner[2 * j + 1]);
                if x.op == T_BXOR {
                    out.push(hi ^ sb);
                    out.push(lo ^ sb);
                } else if !host_lt(lo, 0, w) {
                    out.push(lo);
                    out.push(hi);
                } else if !host_lt(0, hi, w) {
                    out.push(hi & mg);
                    out.push(lo & mg);
                } else {
                    out.push(0);
                    out.push(pick(host_lt(lo & mg, hi, w), hi, lo & mg));
                }
            }
            return out;
        }
        if let Some(bx) = self.boxes.get(&t) {
            out.extend_copy(bx);
        }
        let cs = self.cands_of(tm, t);
        for i in 0..cs.len() {
            for j in 0..cs.len() {
                if out.len() >= 2 * BOX_MAX {
                    return out;
                }
                if i != j && host_lt(cs[i], cs[j], w) {
                    out.push(cs[i]);
                    out.push(cs[j]);
                }
            }
        }
        for i in 0..cs.len() {
            if out.len() >= 2 * BOX_MAX {
                break;
            }
            out.push(inf | sb);
            out.push(cs[i]);
            out.push(cs[i]);
            out.push(inf);
        }
        return out;
    }

    // The constant bits of encoding `k` of width `w`.
    const fn kvec(self: &Self, k: u64, w: u32) Vector<u32> {
        let mut kv = Vector::<u32>::with_capacity(w as usize);
        for i in 0..w {
            kv.push(pick((k >> i as u64 & 1) != 0, L_TRUE, L_FALSE));
        }
        return kv;
    }

    // The literal `k <= v` (`le`) or `v <= k` of float bits `v` and the encoding `k`, width `w`.
    fn kcmp(self: &mut Self, v: &Vector<u32>, k: u64, w: u32, fd: u64, le: bool) u32 {
        let kv = self.kvec(k, w);
        return if le {
            self.fcmp_bits(T_FLE, &kv, v, w, fd)
        } else {
            self.fcmp_bits(T_FLE, v, &kv, w, fd)
        };
    }

    // The bounds of float operation `t` (`x`, of the host's format) from its operands' (`bounds_of`): per
    // pair of their boxes whose corners the host computes without NaN, the clause that the operands in
    // their box put `t` in the corners' hull, and against each constant `t` is compared with that the
    // hull decides; the hull is one of `t`'s boxes.
    fn box_lemmas(self: &mut Self, tm: &Terms, t: u32, x: &Term, nc: u32) {
        let w = x.w;
        let fd = tm.k0(x) & 0xFFFFFFFF;
        let unary = x.op == T_FSQRT || x.op == T_FRINT || x.op == T_FCVT;
        let fma = x.op == T_FFMA;
        if !(x.op == T_FADD || x.op == T_FMUL || x.op == T_FDIV || x.op == T_FMID || unary || fma) || host_fw(w, fd) == 0 {
            return;
        }
        // The operands: a fused multiply-add's three lie in the argument pool.
        let (oa, ob, oc) = if fma {
            (tm.args[x.a as usize], tm.args[x.a as usize + 1], tm.args[x.a as usize + 2])
        } else {
            (x.a, x.b, x.b)
        };
        let sw = tm.at(oa).w;
        let sfd = pick(x.op == T_FCVT, tm.k0(x) >> 32, fd);
        if host_fw(sw, sfd) == 0 {
            return;
        }
        let mut none = Vector::<u64>::new();
        none.push(0);
        none.push(0);
        let ba = self.bounds_of(tm, oa, sw);
        let bb = if unary {
            none.clone()
        } else {
            self.bounds_of(tm, ob, w)
        };
        let bc = if fma {
            self.bounds_of(tm, oc, w)
        } else {
            none
        };
        if ba.len() == 0 || bb.len() == 0 || bc.len() == 0 {
            return;
        }
        let r = self.fbits(tm, t, w);
        let a = self.fbits(tm, oa, sw);
        let b = if unary {
            Vector::<u32>::new()
        } else {
            self.fbits(tm, ob, w)
        };
        let cv = if fma {
            self.fbits(tm, oc, w)
        } else {
            Vector::<u32>::new()
        };
        let cs = self.cands_of(tm, t);
        let mut hulls = Vector::<u64>::new();
        let mut c = Vector::<u32>::new();
        for ijl in 0..ba.len() / 2 * (bb.len() / 2) * (bc.len() / 2) {
            let i = ijl % (ba.len() / 2);
            let j = ijl / (ba.len() / 2) % (bb.len() / 2);
            let l = ijl / (ba.len() / 2) / (bb.len() / 2);
            {
                if hulls.len() >= 2 * BOX_MAX {
                    break;
                }
                let (la, ha, lb, hb) = (ba[2 * i], ba[2 * i + 1], bb[2 * j], bb[2 * j + 1]);
                let (lc, hc) = (bc[2 * l], bc[2 * l + 1]);
                let (lo, hi) = match_hull(tm, x, la, ha, lb, hb, lc, hc, sw);
                if lo == NONE64 {
                    continue;
                }
                c.clear_copy();
                c.push(nc ^ 1);
                c.push(self.kcmp(&a, la, sw, sfd, true));
                c.push(self.kcmp(&a, ha, sw, sfd, false));
                if !unary {
                    c.push(self.kcmp(&b, lb, w, fd, true));
                    c.push(self.kcmp(&b, hb, w, fd, false));
                }
                if fma {
                    c.push(self.kcmp(&cv, lc, w, fd, true));
                    c.push(self.kcmp(&cv, hc, w, fd, false));
                }
                let rl = self.kcmp(&r, lo, w, fd, true);
                let rh = self.kcmp(&r, hi, w, fd, false);
                self.imply(&c, rl);
                self.imply(&c, rh);
                for k in 0..cs.len() {
                    let kv = self.kvec(cs[k], w);
                    if !host_lt(cs[k], hi, w) {
                        let rk = self.fcmp_bits(pick(host_lt(hi, cs[k], w), T_FLT, T_FLE), &r, &kv, w, fd);
                        self.imply(&c, rk);
                        if host_lt(hi, cs[k], w) {
                            let rk2 = self.fcmp_bits(T_FLE, &r, &kv, w, fd);
                            self.imply(&c, rk2);
                        }
                    }
                    if !host_lt(lo, cs[k], w) {
                        let rk = self.fcmp_bits(pick(host_lt(cs[k], lo, w), T_FLT, T_FLE), &kv, &r, w, fd);
                        self.imply(&c, rk);
                        if host_lt(cs[k], lo, w) {
                            let rk2 = self.fcmp_bits(T_FLE, &kv, &r, w, fd);
                            self.imply(&c, rk2);
                        }
                    }
                }
                hulls.push(lo);
                hulls.push(hi);
            }
        }
        if hulls.len() != 0 {
            self.boxes.insert(t, hulls);
        }
    }

    // The IEEE comparison `op` of encodings `a` and `b` (width `w`, format `fd`).
    fn fcmp_bits(self: &mut Self, op: u8, a: &Vector<u32>, b: &Vector<u32>, w: u32, fd: u64) u32 {
        let fa = self.unpack(a, w, fd);
        let fb = self.unpack(b, w, fd);
        let n0 = self.or2(fa.nan, fb.nan);
        let both = self.and2(fa.zero, fb.zero);
        let same = self.eqv(a, b);
        let e0 = self.or2(same, both);
        let eq = self.and2(n0 ^ 1, e0);
        if op == T_FEQ {
            return eq;
        }
        let mut ma = Vector::<u32>::new();
        let mut mb = Vector::<u32>::new();
        for i in 0..w - 1 {
            ma.push(a[i as usize]);
            mb.push(b[i as usize]);
        }
        let lt_m = self.ult(&ma, &mb);
        let gt_m = self.ult(&mb, &ma);
        // Negative below positive; among negatives the greater magnitude is below.
        let neg = self.mux(fb.s, gt_m, L_TRUE);
        let pos = self.mux(fb.s, L_FALSE, lt_m);
        let ord = self.mux(fa.s, neg, pos);
        let ok = self.and2(n0 ^ 1, both ^ 1);
        let lt = self.and2(ok, ord);
        if op == T_FLT {
            return lt;
        }
        return self.or2(lt, eq);
    }
}

// The fields of a float (`Blaster::unpack`): sign, whether it is a zero, an infinity, a NaN; the
// significand with its hidden bit (M + 1 bits), the exponent (fx bits, a subnormal's as 1).
struct Fp {
    s: u32,
    zero: u32,
    inf: u32,
    nan: u32,
    sig: Vector<u32>,
    ee: Vector<u32>,
}

// The guard bits of a sum (`Blaster::fsum`), and the most cells (steps times bits) of an exact `fmod`
// circuit (`Blaster::frem`): `f32`'s 279 steps of 25 bits fit, `f64`'s 2100 of 54 do not.
const FG: u32 = 4;
const FREM_CELLS: u64 = 16384;
// The earlier operations of one kind and format each float operation gets facts against.
const FPAIR_MAX: u32 = 16;

const fn smix64(x0: u64) u64 {
    let mut z = x0.wrapping_add(0x9E3779B97F4A7C15u64);
    z = (z ^ z >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
    z = (z ^ z >> 27).wrapping_mul(0x94D049BB133111EBu64);
    return z ^ z >> 31;
}

// A zero sign bit after the `w` bits of an unsigned value.
fn sign_of(v: &mut Vector<u32>, sg: bool) {
    if !sg {
        v.push(L_FALSE);
    }
}

// Bit `i` of `k`'s two's complement.
@inline
fn num_bit(k: Num, i: u32) bool {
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

// The fewest bits that hold `k` as a signed number.
@inline
fn min_bits(k: Num) u32 {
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

// The most constants of one term (`Blaster::cands_of`) and boxes of one term (`bounds_of`, `box_lemmas`).
const BOX_CANDS: usize = 4;
const BOX_MAX: usize = 4;
const NONE64: u64 = u64::MAX;

// Whether encoding `a` is below encoding `b`, floats of the host's width `w` (IEEE: a NaN is neither).
const fn host_lt(a: u64, b: u64, w: u16) bool {
    return if w == 32 {
        f32::from_bits(a as u32) < f32::from_bits(b as u32)
    } else {
        f64::from_bits(a) < f64::from_bits(b)
    };
}

// Whether encoding `v` of the host's width `w` is a NaN.
const fn host_nan(v: u64, w: u16) bool {
    return if w == 32 {
        f32::from_bits(v as u32).is_nan()
    } else {
        f64::from_bits(v).is_nan()
    };
}

// Whether encoding `v` of width `w` is an infinity.
const fn host_inf(v: u64, w: u16) bool {
    let mg = fsign(w) - 1;
    return (v & mg) == pick(w == 32, 0x7F800000u64, 0x7FF0000000000000u64);
}

// The host's square root or rounding (`x.op`) of encoding `v` of width `w`; NONE64 for a NaN.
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

// The host float of width `w` next to encoding `v` toward +inf (`up`) or -inf: an infinity and a NaN stay.
const fn host_next(v: u64, up: bool, w: u16) u64 {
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

// `a * b + c` with one rounding, of host floats of width `w` (encodings); NONE64 for a NaN.
const fn host_fma(a: u64, b: u64, c: u64, w: u16) u64 {
    let r = if w == 32 {
        f32::from_bits(a as u32).mul_add(f32::from_bits(b as u32), f32::from_bits(c as u32)).to_bits() as u64
    } else {
        f64::from_bits(a).mul_add(f64::from_bits(b), f64::from_bits(c)).to_bits()
    };
    let mag = r & fsign(w) - 1;
    return pick(mag > pick(w == 32, 0x7F800000u64, 0x7FF0000000000000u64), NONE64, r);
}

// The hull (lo, hi) of the results of float operation `x` over the operand boxes [la, ha], [lb, hb] and,
// for a fused multiply-add, [lc, hc] (encodings; the first operand of width `sw`): the least and greatest
// of the host's results at the corners (`a * b + c` is linear in each operand, and rounding keeps the
// order); (NONE64, NONE64) where a NaN may lie inside (a corner's, an infinity against a zero factor or
// another infinity, a divisor's zero).
fn match_hull(tm: &Terms, x: &Term, la: u64, ha: u64, lb: u64, hb: u64, lc: u64, hc: u64, sw: u16) (u64, u64) {
    let _ = tm;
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
        // A bound of `p + o` lies between the sums with `p` and with its neighbor on the bound's side.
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

// ---- TCB soundness proofs ----------------------------------------------------------------------

lemma tlit_roundtrip(t: u32, sel: u64, pos: bool)
    requires sel <= 3
    ensures (tlit(t, sel, pos) >> 3) as u32 == t
    ensures (tlit(t, sel, pos) >> 1 & 3) == sel
    ensures (tlit(t, sel, pos) & 1) != 0 == pos
{}

lemma tlit_injective(t1: u32, s1: u64, p1: bool, t2: u32, s2: u64, p2: bool)
    requires s1 <= 3 && s2 <= 3
    requires tlit(t1, s1, p1) == tlit(t2, s2, p2)
    ensures t1 == t2 && s1 == s2 && p1 == p2
{
    tlit_roundtrip(t1, s1, p1);
    tlit_roundtrip(t2, s2, p2);
}

lemma blast_lit_polarity_involution(l: u32)
    ensures (l ^ 1 ^ 1) == l
    ensures (l ^ 1) != l
    ensures (L_TRUE ^ 1) == L_FALSE
    ensures (L_FALSE ^ 1) == L_TRUE
{}

const fn num_bit_w<const B: usize>(k: Int<B>, i: u32) bool {
    if i as usize >= B {
        return k.is_negative();
    }
    return (k.limb((i / 64) as usize) >> (i % 64) as u64 & 1) != 0;
}

const fn min_bits_w<const B: usize>(k: Int<B>) u32 {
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

lemma fmt_layout_and_fx_of(w: u32, fd: u64)
    requires w >= 3 && w <= 64
    requires (fd & 0xFFFF) as u32 + 2 <= w
    ensures Blaster::fx_of(w, fd) >= 16
    ensures Blaster::fx_of(w, fd) >= w - 1 - (fd & 0xFFFF) as u32 + 4
    ensures Blaster::fx_of(w, fd) <= 67
{}

lemma fmt_ieee_standard()
    ensures Blaster::fx_of(32, FD32) == 16
    ensures Blaster::fx_of(64, FD64) == 16
{}

lemma limb_congruence(x: &Int<NUM_NARROW>, a: usize, b: usize)
    requires a == b
    ensures x.limb(a) == x.limb(b)
{}

lemma num_bit_u64_exact(v: u64, x: Int<NUM_NARROW>, i: u32)
    requires x == u64_val_w::<NUM_NARROW>(v)
    ensures i < 64 ==> num_bit_w::<NUM_NARROW>(x, i) == ((v >> i as u64 & 1) != 0)
    ensures i >= 64 ==> !num_bit_w::<NUM_NARROW>(x, i)
{
    assert x.limb(0) == v && x.limb(1) == 0 && x.limb(2) == 0 && x.limb(3) == 0 by {};
    assert !x.is_negative() by {};
    if i < 64 {
        assert (i / 64) as usize == 0 && (i % 64) as u64 == i as u64 by {};
        limb_congruence(&x, (i / 64) as usize, 0);
    } else if i < 128 {
        assert (i / 64) as usize == 1 by {};
        limb_congruence(&x, (i / 64) as usize, 1);
    } else if i < 192 {
        assert (i / 64) as usize == 2 by {};
        limb_congruence(&x, (i / 64) as usize, 2);
    } else if i < 256 {
        assert (i / 64) as usize == 3 by {};
        limb_congruence(&x, (i / 64) as usize, 3);
    }
}

lemma kbits_bit_matches_twos_complement(v: i64, i: u32)
    requires i < 64
    ensures if i < 63 {
        (v >> i as i64 & 1) != 0
    } else {
        v < 0
    } == ((v as u64 >> i as u64 & 1) != 0)
{}

lemma min_bits_u64_bounds(v: u64)
    ensures min_bits_w::<NUM_NARROW>(u64_val_w::<NUM_NARROW>(v)) >= 1
    ensures min_bits_w::<NUM_NARROW>(u64_val_w::<NUM_NARROW>(v)) <= 65
    ensures v == 0 ==> min_bits_w::<NUM_NARROW>(u64_val_w::<NUM_NARROW>(v)) == 1
    ensures v == 1 ==> min_bits_w::<NUM_NARROW>(u64_val_w::<NUM_NARROW>(v)) == 2
{
    let x = u64_val_w::<NUM_NARROW>(v);
    assert !x.is_negative() && x.limb(0) == v && x.limb(1) == 0 && x.limb(2) == 0 && x.limb(3) == 0 by {};
    if v != 0 {
        assert v.leading_zeros() <= 63 by {};
    }
}

lemma smix64_deterministic(x: u64, y: u64)
    requires x == y
    ensures smix64(x) == smix64(y)
{}

lemma nat_of_width_no_overflow(a: u32, b: u32)
    requires a >= 1 && a <= NAT_MAX
    requires b >= 1 && b <= NAT_MAX
    ensures a.max(b) + 1 <= NAT_MAX + 1
    ensures a + b <= 2 * NAT_MAX
    ensures a.min(b) >= 1 && a.min(b) <= NAT_MAX
{}

lemma host_lt_irreflexive_asymmetric(a: u64, b: u64, w: u16)
    requires w == 32 || w == 64
    ensures !host_lt(a, a, w)
    ensures host_lt(a, b, w) ==> !host_lt(b, a, w)
    ensures host_nan(a, w) ==> !host_lt(a, b, w) && !host_lt(b, a, w)
{}

lemma host_nan_inf_disjoint(v: u64, w: u16)
    requires w == 32 || w == 64
    ensures !(host_nan(v, w) && host_inf(v, w))
{
    if w == 32 {
        assert !(f32::from_bits(v as u32).is_nan() && (v & 0x7FFFFFFFu64) == 0x7F800000u64) by {};
    } else {
        assert !(f64::from_bits(v).is_nan() && (v & 0x7FFFFFFFFFFFFFFFu64) == 0x7FF0000000000000u64) by {};
    }
}

lemma host_next_specials_fixed(v: u64, up: bool, w: u16)
    requires w == 32 || w == 64
    requires host_nan(v, w) || host_inf(v, w)
    ensures host_next(v, up, w) == v
{}

lemma host_next_finite_monotone_f32(v: u32, up: bool)
    requires !host_nan(v, 32) && !host_inf(v, 32)
    ensures !host_nan(host_next(v, up, 32), 32)
    ensures up ==> host_lt(v, host_next(v, true, 32), 32)
    ensures !up ==> host_lt(host_next(v, false, 32), v, 32)
{}

lemma host_next_finite_monotone_f64(v: u64, up: bool)
    requires !host_nan(v, 64) && !host_inf(v, 64)
    ensures !host_nan(host_next(v, up, 64), 64)
    ensures up ==> host_lt(v, host_next(v, true, 64), 64)
    ensures !up ==> host_lt(host_next(v, false, 64), v, 64)
{}

lemma blast_mul_nonneg(a: int, b: int)
    requires a >= 0 && b >= 0
    ensures a * b >= 0
    decreases a
{
    if a > 0 {
        blast_mul_nonneg(a - 1, b);
    }
}

lemma udiv_bounds_lemmas_sound(a: u64, b: u64)
    requires b >= 1
    ensures a / b <= a
    ensures a % b < b && a % b <= a
    ensures a < b ==> a / b == 0 && a % b == a
    ensures a >= b ==> a / b >= 1
    ensures b >= 2 && a >= 1 ==> a / b < a
    ensures b == 1 ==> a / b == a && a % b == 0
    ensures a == b ==> a / b == 1 && a % b == 0
{
    let qi: int = (a / b) as int;
    let ri: int = (a % b) as int;
    let ai: int = a as int;
    let bi: int = b as int;
    assert ai == qi * bi + ri by {};
    if b >= 2 && a >= 1 {
        if qi >= ai {
            blast_mul_nonneg(qi - ai, bi);
            blast_mul_nonneg(ai, bi - 2);
            assert qi * bi >= 2 * ai by {};
        }
    }
    if a == b {
        if qi >= 2 {
            blast_mul_nonneg(qi - 2, bi);
            assert qi * bi >= 2 * bi by {};
        }
    }
}

lemma ushr_var_lemmas_sound(a: u64, b: u64)
    requires b < 64
    ensures a >> b <= a
    ensures b >= 1 && a >= 1 ==> a >> b < a
{}

lemma float_identities_f64_sound(a: f64, b: f64)
    ensures !(a + b).is_nan() && a == 0.0 ==> a + b == b
    ensures !(a + b).is_nan() && b == 0.0 ==> a + b == a
    ensures !(a * b).is_nan() && a == 0.0 ==> a * b == 0.0
    ensures !(a * b).is_nan() && b == 0.0 ==> a * b == 0.0
    ensures !(a * b).is_nan() && a == 1.0 ==> a * b == b
    ensures !(a * b).is_nan() && b == 1.0 ==> a * b == a
    ensures !(a / b).is_nan() && a == 0.0 ==> a / b == 0.0
    ensures !(a / b).is_nan() && b == 1.0 ==> a / b == a
    ensures !a.is_nan() && a >= 0.0 ==> a.floor() >= 0.0
    ensures !a.is_nan() && a <= 0.0 ==> a.ceil() <= 0.0
    ensures a == 0.0 ==> a.sqrt() == 0.0
{}

lemma float_identities_f32_sound(a: f32, b: f32)
    ensures !(a + b).is_nan() && a == 0.0f32 ==> a + b == b
    ensures !(a + b).is_nan() && b == 0.0f32 ==> a + b == a
    ensures !(a * b).is_nan() && a == 0.0f32 ==> a * b == 0.0f32
    ensures !(a * b).is_nan() && b == 0.0f32 ==> a * b == 0.0f32
    ensures !(a * b).is_nan() && a == 1.0f32 ==> a * b == b
    ensures !(a * b).is_nan() && b == 1.0f32 ==> a * b == a
    ensures !(a / b).is_nan() && a == 0.0f32 ==> a / b == 0.0f32
    ensures !(a / b).is_nan() && b == 1.0f32 ==> a / b == a
    ensures !a.is_nan() && a >= 0.0f32 ==> a.floor() >= 0.0f32
    ensures !a.is_nan() && a <= 0.0f32 ==> a.ceil() <= 0.0f32
    ensures a == 0.0f32 ==> a.sqrt() == 0.0f32
{}
