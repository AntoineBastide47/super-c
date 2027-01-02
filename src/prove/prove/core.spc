// Core symbolic prover state (`Prover`, `Shared`, `Eval`, `Path`, `FactSets`, `ProverScratch`),
// constants, lifecycle/reset, scratch pools, budget/diagnostic helpers, and leaf IR queries.
import prove::terms::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import lexer::token as tok;
import ir::core as ir;
import ir::lower as irl;
import ir::interp as iri;
import std::simd;
import std::collections::heap as hp;
import ir::facts as fx;
import ir::capture as cap;
import ir::layout as lay;
import module::loader as loader;
import utils::errors as diag;
import utils::diag_codes as dc;

pub(module) const PATHS_MAX: usize = 4096;
pub(module) const UNWIND_DEPTH: u32 = 32;
pub(module) const APART_KINDS: usize = 8;
pub(package) const DEFAULT_STEP_BUDGET: u32 = STEP_BUDGET;

// Bit 62 saturates overflow slots so dependency masks remain sound supersets; bit 63 is `free`'s receiver.
pub(module) const fn drv_bit(j: usize) u64 {
    return 1u64 << pick(j < 62, j, 62usize) as u64;
}

pub(module) fn fill(v: &mut Vector<u32>, n: usize) {
    vec_simd_fill_u32(v, n, NONE);
}

@always_inline
pub(module) const fn simd_contains_u32(s: []u32, target: u32) bool {
    let n = s.len();
    let mut i: usize = 0;
    if n >= 4 {
        let tv = Simd::<u32, 4>::splat(target);
        while n - i >= 4 {
            let v = simd::load::<u32, 4>(s, i);
            if simd::reduce_min(v ^ tv) == 0 {
                return true;
            }
            i += 4;
        }
    }
    while i < n {
        if s[i] == target {
            return true;
        }
        i += 1;
    }
    return false;
}

@always_inline
pub(module) const fn simd_contains_u64(s: []u64, target: u64) bool {
    let n = s.len();
    let mut i: usize = 0;
    if n >= 2 {
        let tv = Simd::<u64, 2>::splat(target);
        while n - i >= 2 {
            let v = simd::load::<u64, 2>(s, i);
            if v.equal(tv).any() {
                return true;
            }
            i += 2;
        }
    }
    while i < n {
        if s[i] == target {
            return true;
        }
        i += 1;
    }
    return false;
}

@always_inline
pub(module) const fn simd_prefix_eq_u32(a: []u32, b: []u32, n: usize) usize
    requires n <= a.len() && n <= b.len()
{
    let mut k: usize = 0;
    if n >= 4 {
        let lim = n - 4;
        while k <= lim
            invariant k <= n
        {
            let va = simd::load::<u32, 4>(a, k);
            let vb = simd::load::<u32, 4>(b, k);
            if simd::reduce_or((va ^ vb).bitcast::<u64, 2>()) != 0 {
                break;
            }
            k += 4;
        }
    }
    while k < n && a[k] == b[k]
        invariant k <= n
    {
        k += 1;
    }
    return k;
}

pub(module) const ENUM_MAX: u64 = 65536;
pub(module) const SEARCH_MAX: u64 = 4096;
pub(module) const CANDIDATES_MAX: usize = 8;

// Concrete ground evaluator for `Terms` used in counterexample rendering and exhaustive small-domain
// checking (`check_kept` / `PJob`): generation-stamped `val`/`ok` memoize subterm evaluation in O(1) clear.
pub(module) struct Eval {
    pub(module) val: Vector<Num>, // evaluated concrete value per term ID
    pub(module) stamp: Vector<u32>, // generation epoch (`== now` means valid)
    pub(module) ok: Vector<bool>, // false when evaluation is undefined (e.g., div-by-zero or non-ground leaf)
    pub(module) now: u32,
    pub(module) stack: Vector<u32>,
    pub(module) leaves: Vector<u32>,
    pub(module) lo: Vector<Num>,
    pub(module) hi: Vector<Num>,
    pub(module) seen: Vector<u32>,
}

extend Eval {
    pub(module) const fn new() Eval {
        return Eval {};
    }

    pub(module) fn begin(self: &mut Self, n: usize) {
        if self.val.len() < n {
            self.val.resize_default(n);
            vec_grow_zero_u32(&mut self.stamp, n);
            self.ok.resize_default(n);
            vec_grow_zero_u32(&mut self.seen, n);
        }
        self.now += 1;
    }

    pub(module) const fn set(self: &mut Self, t: u32, v: Num) {
        self.val.set(t as usize, v);
        self.ok.set(t as usize, true);
        self.stamp.set(t as usize, self.now);
    }

    pub(module) const fn nleaves(self: &Self) usize {
        return self.leaves.len();
    }

    pub(module) const fn leaf_at(self: &Self, j: usize) u32 {
        return self.leaves[j];
    }

    pub(module) const fn lo_at(self: &Self, j: usize) Num {
        return self.lo[j];
    }

    pub(module) const fn hi_at(self: &Self, j: usize) Num {
        return self.hi[j];
    }

    pub(module) const fn val_at(self: &Self, t: u32) Num {
        return self.val[t as usize];
    }

    pub(module) const fn leaf(tm: &Terms, t: u32) bool {
        let x = tm.at(t);
        if x.op == T_INT || x.op == T_BOOL {
            return false;
        }
        if x.op >= T_LT && x.op <= T_NE {
            return !(tm.is_int(x.a) && tm.is_int(x.b) || tm.is_bool(x.a) && tm.is_bool(x.b));
        }
        return x.op == T_VAR || x.op == T_CALL || x.op >= T_AGG && x.op != T_ORD && x.op != T_CLZ && (!float_op(x.op) || x.op == T_FFMA || x.op == T_FMID || !Eval::host_op(
            tm,
            &x,
        )) || x.op == T_REF;
    }

    const fn host_op(tm: &Terms, x: &Term) bool {
        let fd = tm.k0(x) & 0xFFFFFFFF;
        if x.op == T_FKEY {
            return true;
        }
        let sw = tm.at(x.a).w;
        return if x.op == T_FLT || x.op == T_FLE || x.op == T_FEQ || x.op == T_FTOI {
            host_fw(sw, fd) != 0
        } else if x.op == T_FCVT {
            host_fw(x.w, fd) != 0 && host_fw(sw, tm.k0(x) >> 32) != 0
        } else {
            host_fw(x.w, fd) != 0
        };
    }

    pub(module) fn collect(self: &mut Self, tm: &Terms, roots: &Vector<u32>) bool {
        self.leaves.clear_copy();
        self.lo.clear();
        self.hi.clear();
        self.begin(tm.ts.len());
        self.stack.clear_copy();
        for j in 0..roots.len() {
            self.stack.push(roots[j]);
        }
        for _s in 0..LIN_MAX * 16 {
            if self.stack.len() == 0 {
                return true;
            }
            let t = self.stack.pop().unwrap();
            if self.seen[t as usize] == self.now {
                continue;
            }
            self.seen.set(t as usize, self.now);
            let x = tm.at(t);
            if Eval::leaf(tm, t) {
                if x.w == W_OTHER {
                    return false;
                }
                self.leaves.push(t);
                if x.w == W_BOOL {
                    self.lo.push(Num::zero());
                    self.hi.push(Num::one());
                } else {
                    switch tm.bounds(t) {
                        Some((l, h)) => {
                            self.lo.push(l);
                            self.hi.push(h);
                        },
                        None => {
                            return false;
                        },
                    }
                }
                continue;
            }
            if x.op == T_INT || x.op == T_BOOL {
                continue;
            }
            self.stack.push(x.a);
            if !unary_op(x.op) {
                self.stack.push(x.b);
            }
        }
        return false;
    }

    pub(module) fn value(self: &mut Self, tm: &Terms, t: u32) Option<Num> {
        self.stack.clear_copy();
        self.stack.push(t);
        for _s in 0..LIN_MAX * 16 {
            if self.stack.len() == 0 {
                break;
            }
            let u = self.stack[self.stack.len() - 1];
            if self.stamp[u as usize] == self.now {
                let _ = self.stack.pop();
                continue;
            }
            let x = tm.at(u);
            if x.op == T_INT || x.op == T_BOOL {
                self.set(u, tm.num(&x));
                let _ = self.stack.pop();
                continue;
            }
            let unary = unary_op(x.op);
            let need_a = self.stamp[x.a as usize] != self.now;
            let need_b = !unary && self.stamp[x.b as usize] != self.now;
            if need_a || need_b {
                if need_a {
                    self.stack.push(x.a);
                }
                if need_b {
                    self.stack.push(x.b);
                }
                continue;
            }
            let _ = self.stack.pop();
            let okv = self.ok[x.a as usize] && (unary || self.ok[x.b as usize]);
            let r = if okv {
                self.apply(tm, &x)
            } else {
                Option::<Num>::None
            };
            switch r {
                Some(v) => self.set(u, v),
                None => {
                    self.stamp.set(u as usize, self.now);
                    self.ok.set(u as usize, false);
                },
            }
        }
        if self.stamp[t as usize] != self.now || !self.ok[t as usize] {
            return None;
        }
        return Some(self.val[t as usize]);
    }

    // Evaluates one non-leaf term `x` from already-evaluated child values in `self.val`
    // (IEEE-754 floats, exact/fixed-width arithmetic, bit-ops, casts, and boolean connectives).
    // Returns `None` on undefined operations (div/rem by zero, shift out of range, >64-bit bit-ops).
    fn apply(self: &Self, tm: &Terms, x: &Term) Option<Num> {
        // Phase 1: floating-point comparisons, sqrt, rounding, and binary FP ops.
        let a = self.val[x.a as usize];
        let b = self.val[x.b as usize];
        let fd = tm.k0(x) & 0xFFFFFFFF;
        if x.op == T_FKEY {
            return Some(Terms::key_of(a, x.w));
        }
        if x.op == T_FLT || x.op == T_FLE || x.op == T_FEQ {
            return switch fold_fcmp(x.op, pick(fd == FD32, 32u16, 64u16), fd, a.limb(0), b.limb(0)) {
                Some(v) => Some(wide(v as i64)),
                None => None,
            };
        }
        if x.op == T_FSQRT {
            let r = if x.w == 32 {
                f32::from_bits(a.limb(0) as u32).sqrt() as f64
            } else {
                f64::from_bits(a.limb(0)).sqrt()
            };
            return pick(
                r.is_nan(),
                Option::<Num>::None,
                Some(u64_val(pick(x.w == 32, (r as f32).to_bits(), r.to_bits()))),
            );
        }
        if x.op == T_FRINT {
            let md = (tm.k0(x) >> 32) as u16;
            let f = pick(x.w == 32, f32::from_bits(a.limb(0) as u32), f64::from_bits(a.limb(0)));
            let r = if md == FR_ROUND {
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
            return pick(
                r.is_nan(),
                Option::<Num>::None,
                Some(u64_val(pick(x.w == 32, (r as f32).to_bits(), r.to_bits()))),
            );
        }
        if float_op(x.op) {
            let sf = pick(x.op == T_FCVT, tm.k0(x) >> 32, fd);
            return fold_float(x.op, x.w, x.sg, tm.k0(x), pick(sf == FD32, 32u16, 64u16), a, b);
        }
        let one = Num::one();
        // Phase 2: exact integer arithmetic (`+`, `-`, `*`, unary `-`, truncated `/` and `%`).
        let z = Num::zero();
        if x.op == T_ADD {
            return ck(a.checked_add(&b));
        }
        if x.op == T_SUB {
            return ck(a.checked_sub(&b));
        }
        if x.op == T_MUL {
            return ck(a.checked_mul(&b));
        }
        if x.op == T_NEG {
            return ck(z.checked_sub(&a));
        }
        if x.op == T_DIV || x.op == T_REM {
            if b.is_zero() {
                return None;
            }
            let ab = b.abs();
            let q0 = a.abs().div_euclid(&ab);
            let q = if a.is_negative() != b.is_negative() {
                z - q0
            } else {
                q0
            };
            if !exact_w(x.w) {
                let (lo, hi) = Terms::range(x.w, x.sg);
                if q < lo || hi < q {
                    return None;
                }
            }
            return if x.op == T_DIV {
                Some(q)
            } else {
                switch ck(b.checked_mul(&q)) {
                    Some(bq) => ck(a.checked_sub(&bq)),
                    None => Option::<Num>::None,
                }
            };
        }
        if x.w > 64 && (x.op == T_BAND || x.op == T_BOR || x.op == T_BXOR || x.op == T_BNOT || x.op == T_SHL || x.op == T_SHR) {
            return self.apply_wide(x, a, b);
        }
        // Phase 3: fixed-width bitwise ops (`&`, `|`, `^`, `clz`, `~`, shifts) and integer casts.
        if x.op == T_BAND || x.op == T_BOR || x.op == T_BXOR {
            let p = bits_of(a, x.w);
            let q = bits_of(b, x.w);
            let r = if x.op == T_BAND {
                p & q
            } else if x.op == T_BOR {
                p | q
            } else {
                p ^ q
            };
            return Some(val_of(r, x.w, x.sg));
        }
        if x.op == T_CLZ {
            let aw = tm.at(x.a).w as usize;
            if aw <= W_BOOL as usize || exact_w(aw as u16) {
                return None;
            }
            let mode = tm.num_ref(x).to_i64();
            let mut top: i64 = -1;
            let mut low: i64 = -1;
            for i in 0..aw {
                if a.bit(i) {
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
            return Some(wide(res));
        }
        if x.op == T_BNOT {
            return Some(val_of(bits_of(a, x.w) ^ bits_of(Num::zero() - one, x.w), x.w, x.sg));
        }
        if x.op == T_SHL || x.op == T_SHR {
            if x.k_ix != 0 && !b.is_negative() && wide(x.w) <= b {
                return Some(pick(x.op == T_SHR && x.sg && a.is_negative(), wide(-1), Num::zero()));
            }
            if b.is_negative() || wide(x.w) <= b {
                return None;
            }
            let c = b.to_i64() as u64;
            let p = bits_of(a, x.w);
            if x.op == T_SHL {
                return Some(val_of(bits_of(u64_val(p << c), x.w), x.w, x.sg));
            }
            if x.sg && a.is_negative() {
                let d = one.shl(c as usize);
                return Some(a.div_euclid(&d));
            }
            return Some(val_of(p >> c, x.w, x.sg));
        }
        if x.op == T_CAST {
            if exact_w(x.w) {
                return Some(a);
            }
            if x.w > 64 {
                return Some(Terms::wrap(a, x.w, x.sg));
            }
            return Some(val_of(bits_of(a, x.w), x.w, x.sg));
        }
        // Phase 4: relational comparisons (`<`, `<=`, `==`, `!=`, three-way `ord`) and boolean connectives.
        if x.op == T_ORD {
            return Some(wide(pick(a < b, -1i64, pick(a == b, 0i64, 1))));
        }
        if x.op == T_LT {
            return Some(wide((a < b) as i64));
        }
        if x.op == T_LE {
            return Some(wide((a <= b) as i64));
        }
        if x.op == T_EQ {
            return Some(wide((a == b) as i64));
        }
        if x.op == T_NE {
            return Some(wide((a != b) as i64));
        }
        if x.op == T_NOT {
            return Some(wide(a.is_zero() as i64));
        }
        if x.op == T_AND {
            return Some(wide((!a.is_zero() && !b.is_zero()) as i64));
        }
        if x.op == T_OR {
            return Some(wide((!a.is_zero() || !b.is_zero()) as i64));
        }
        return None;
    }

    fn apply_wide(self: &Self, x: &Term, a: Num, b: Num) Option<Num> {
        let m = Num::one().shl(x.w as usize);
        let p = a.rem_euclid(&m);
        let q = b.rem_euclid(&m);
        let r = if x.op == T_BAND {
            p & q
        } else if x.op == T_BOR {
            p | q
        } else if x.op == T_BXOR {
            p ^ q
        } else if x.op == T_BNOT {
            m - Num::one() - p
        } else {
            if b.is_negative() {
                return None;
            }
            if wide(x.w) <= b {
                if x.k_ix == 0 {
                    return None;
                }
                return Some(pick(x.op == T_SHR && x.sg && a.is_negative(), wide(-1), Num::zero()));
            }
            let c = b.to_i64() as usize;
            if x.op == T_SHL {
                p.shl(c).rem_euclid(&m)
            } else if x.sg && a.is_negative() {
                let d = Num::one().shl(c);
                return Some(a.div_euclid(&d));
            } else {
                p.shr(c)
            }
        };
        return Some(Terms::wrap(r, x.w, x.sg));
    }

    pub(module) fn check(self: &mut Self, tm: &Terms, hyps: &Vector<u32>, goal: u32) u8 {
        for j in 0..hyps.len() {
            switch self.value(tm, hyps[j]) {
                Some(v) => {
                    if v.is_zero() {
                        return 0;
                    }
                },
                None => {
                    return 2;
                },
            }
        }
        return switch self.value(tm, goal) {
            Some(v) => {
                if v.is_zero() {
                    1
                } else {
                    0
                }
            },
            None => 2,
        };
    }

    pub(module) const fn assign(self: &mut Self, k0: u64, cands: &Vector<Num>, cstart: &Vector<u32>) bool {
        self.now += 1;
        let mut k = k0;
        for j in 0..self.leaves.len() {
            if cands.len() == 0 {
                let span = (self.hi[j] - self.lo[j]).to_i64() as u64 + 1;
                let v = self.lo[j] + u64_val(k % span);
                k = k / span;
                self.set(self.leaves[j], v);
            } else {
                let c0 = cstart[j] as u64;
                let span = cstart[j + 1] as u64 - c0;
                self.set(self.leaves[j], cands[(c0 + k % span) as usize]);
                k = k / span;
            }
        }
        return k == 0;
    }
}

const fn sorted_range_within(pool: &Vector<u32>, s: usize, n: usize, b: &Vector<u32>) bool {
    let mut k: usize = 0;
    for j in s..s + n {
        let aj = pool[j];
        while k < b.len() && b[k] < aj {
            k += 1;
        }
        if k == b.len() || b[k] != aj {
            return false;
        }
    }
    return true;
}

const fn sorted_within_range(a: &Vector<u32>, pool: &Vector<u32>, s: usize, n: usize) bool {
    let end = s + n;
    let mut k = s;
    for j in 0..a.len() {
        let aj = a[j];
        while k < end && pool[k] < aj {
            k += 1;
        }
        if k == end || pool[k] != aj {
            return false;
        }
    }
    return true;
}

// Hash-indexed pool of verified fact lists keyed by leading formula term ID; used to
// deduplicate repeated goal queries and share proved invariant lemmas across sibling paths.
pub(module) struct FactSets {
    pub(module) head: Map<u32, u32>, // bucket head index per key term
    pub(module) next: Vector<u32>, // linked-list chain of sets sharing a bucket
    pub(module) off: Vector<u32>, // start offset in `pool`
    pub(module) len: Vector<u32>, // number of terms in this fact set
    pub(module) pool: Vector<u32>,
}

extend FactSets {
    pub(module) fn has_subset(self: &Self, key: u32, sup: &Vector<u32>) bool {
        if let Some(h) = self.head.get(&key) {
            let mut cur = *h;
            for _k in 0..PROVED_SETS + 1 {
                if cur == NONE {
                    break;
                }
                let ci = cur as usize;
                if sorted_range_within(&self.pool, self.off[ci] as usize, self.len[ci] as usize, sup) {
                    return true;
                }
                cur = self.next[ci];
            }
        }
        return false;
    }

    pub(module) fn has_superset(self: &Self, key: u32, sub: &Vector<u32>) bool {
        if let Some(h) = self.head.get(&key) {
            let mut cur = *h;
            for _k in 0..PROVED_SETS + 1 {
                if cur == NONE {
                    break;
                }
                let ci = cur as usize;
                if sorted_within_range(sub, &self.pool, self.off[ci] as usize, self.len[ci] as usize) {
                    return true;
                }
                cur = self.next[ci];
            }
        }
        return false;
    }

    pub(module) fn record(self: &mut Self, key: u32, sorted: &Vector<u32>, max_sets: usize) {
        let prev = switch self.head.get(&key) {
            Some(h) => *h,
            None => NONE,
        };
        let mut count: usize = 0;
        let mut cur = prev;
        for _k in 0..max_sets + 1 {
            if cur == NONE {
                break;
            }
            count += 1;
            cur = self.next[cur as usize];
        }
        if count >= max_sets {
            return;
        }
        let id = self.next.len() as u32;
        let s = self.pool.len() as u32;
        self.pool.extend_copy(sorted);
        self.next.push(prev);
        self.off.push(s);
        self.len.push(sorted.len() as u32);
        self.head.insert(key, id);
    }

    pub(module) fn clear(self: &mut Self) {
        reset_map(&mut self.head, 4096);
        if self.next.capacity() > 16384 {
            vec_decommit_keep(&mut self.next, 65536, 4 * 1024 * 1024);
            vec_decommit_keep(&mut self.off, 65536, 4 * 1024 * 1024);
            vec_decommit_keep(&mut self.len, 65536, 4 * 1024 * 1024);
        } else {
            self.next.clear_copy();
            self.off.clear_copy();
            self.len.clear_copy();
        }
        if self.pool.capacity() > 65536 {
            vec_decommit_keep(&mut self.pool, 65536, 4 * 1024 * 1024);
        } else {
            self.pool.clear_copy();
        }
    }
}

// Symbolic execution path state queued at a CFG basic block (`blk`, entered from `from`) in the
// untrusted VC generator (`Prover`, non-TCB): tracks local-to-term map (`state`), path condition (`pc`),
// memory/escape/view epochs, and linear `owns` version counter (`ov`) for sound join-point merging.
pub(module) struct Path {
    pub(module) state: Vector<u32>, // `local_idx -> TermId` (last slot holds current memory epoch term)
    pub(module) pc: Vector<u32>, // conjuncts assumed along this path
    pub(module) esc: Vector<u32>, // locals whose address escaped to raw memory
    pub(module) aesc: Vector<u32>, // aggregate/array-escaped locals
    pub(module) views: Vector<u64>, // active `(base, seq_view)` pairs
    pub(module) copen: Vector<u64>, // open counter/guard records
    pub(module) links: Vector<u64>, // slice/pointer aliasing links
    pub(module) lm: Vector<u64>, // loop-modified / borrowed-region markers
    pub(module) pend: Vector<u64>, // deferred postcondition obligations
    pub(module) ov: u32, // linear `owns` version epoch; differing `ov` inhibits lossy path merges
    pub(module) mi: Vector<u32>, // open mutable-invariant handles
    pub(module) fresh: Vector<u32>, // freshly allocated heap-block base terms on this path
    pub(module) wrote: Vector<u32>, // heap bases written since last invariant check
    pub(module) ens: Vector<u32>, // memoized ensures clauses already checked on this path
    pub(module) blk: u32, // target basic block index
    pub(module) from: u32, // predecessor block index (or `NONE` on entry)
    pub(module) m0: u32, // initial memory epoch term for `old(...)` references
}

extend Path {
    pub(module) const fn empty() Path {
        return Path { blk: NONE, from: NONE, m0: NONE };
    }

    pub(module) fn copy(self: &Self) Path {
        return Path {
            state: self.state.clone(),
            pc: self.pc.clone(),
            esc: self.esc.clone(),
            aesc: self.aesc.clone(),
            views: self.views.clone(),
            copen: self.copen.clone(),
            links: self.links.clone(),
            lm: self.lm.clone(),
            pend: self.pend.clone(),
            ov: self.ov,
            mi: self.mi.clone(),
            fresh: self.fresh.clone(),
            wrote: self.wrote.clone(),
            ens: self.ens.clone(),
            blk: self.blk,
            from: self.from,
            m0: self.m0,
        };
    }
}

// Generation-stamped index over currently stated conjuncts and syntactic equalities (`eq_head`/`eq_next`),
// accelerating syntactic entailment and congruence lookup without invoking the full SMT solver.
pub(module) struct StatedIx {
    pub(module) parts_stamp: Vector<u16>,
    pub(module) parts_now: u16,
    pub(module) eq_stamp: Vector<u16>,
    pub(module) eq_head: Vector<u32>,
    pub(module) eq_now: u16,
    pub(module) eq_val: Vector<u32>,
    pub(module) eq_next: Vector<u32>,
    pub(module) stack: Vector<u64>,
    pub(module) cs: Vector<u32>,
}

extend StatedIx {
    pub(module) const fn new() StatedIx {
        return StatedIx {
            parts_stamp: Vector::<u16>::new(),
            parts_now: 0,
            eq_stamp: Vector::<u16>::new(),
            eq_head: Vector::<u32>::new(),
            eq_now: 0,
            eq_val: Vector::<u32>::new(),
            eq_next: Vector::<u32>::new(),
            stack: Vector::<u64>::new(),
            cs: Vector::<u32>::new(),
        };
    }

    pub(module) fn clear_for(self: &mut Self, nt: usize) {
        if self.parts_stamp.len() < nt {
            vec_grow_zero_u16(&mut self.parts_stamp, nt);
        }
        if self.eq_stamp.len() < nt {
            vec_grow_zero_u16(&mut self.eq_stamp, nt);
            self.eq_head.resize_default(nt);
        }
        self.parts_now = self.parts_now.wrapping_add(1);
        if unlikely(self.parts_now == 0) {
            zero_vec(&mut self.parts_stamp);
            self.parts_now = 1;
        }
        self.eq_now = self.eq_now.wrapping_add(1);
        if unlikely(self.eq_now == 0) {
            zero_vec(&mut self.eq_stamp);
            self.eq_now = 1;
        }
        self.eq_val.clear_copy();
        self.eq_next.clear_copy();
        self.stack.clear_copy();
        self.cs.clear_copy();
    }

    @inline
    pub(module) const fn has_part(self: &Self, t: u32) bool {
        let i = t as usize;
        return i < self.parts_stamp.len() && self.parts_stamp[i] == self.parts_now;
    }

    @inline
    pub(module) fn add_part(self: &mut Self, t: u32) {
        let i = t as usize;
        if unlikely(i >= self.parts_stamp.len()) {
            vec_grow_zero_u16(&mut self.parts_stamp, i + 1);
        }
        self.parts_stamp.set(i, self.parts_now);
    }

    @inline
    pub(module) const fn eq_of(self: &Self, t: u32) u32 {
        let i = t as usize;
        if i < self.eq_stamp.len() && self.eq_stamp[i] == self.eq_now {
            return self.eq_head[i];
        }
        return NONE;
    }

    @inline
    pub(module) fn set_eq(self: &mut Self, t: u32, idx: u32) {
        let i = t as usize;
        if unlikely(i >= self.eq_stamp.len()) {
            vec_grow_zero_u16(&mut self.eq_stamp, i + 1);
            self.eq_head.resize_default(i + 1);
        }
        self.eq_stamp.set(i, self.eq_now);
        self.eq_head.set(i, idx);
    }

    fn shrink(self: &mut Self) {
        const KEEP: usize = 16384;
        const VA_CAP: usize = 65536;
        if self.parts_stamp.len() > 8192 {
            vec_decommit_keep(&mut self.parts_stamp, KEEP, VA_CAP);
            self.parts_now = 0;
        }
        if self.eq_stamp.len() > 8192 {
            vec_decommit_keep(&mut self.eq_stamp, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.eq_head, KEEP, VA_CAP);
            self.eq_now = 0;
        }
        vec_decommit_keep(&mut self.eq_val, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.eq_next, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.stack, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cs, KEEP, VA_CAP);
    }
}

extend StatedIx as Default {
    /// Return an empty stated-fact index.
    pub fn default() StatedIx {
        return StatedIx::new();
    }
}

// Captured closure for a `forall`/`exists` quantifier site in `CoreBody`, retaining the symbolic
// local/memory snapshot at the point the quantifier was encountered so bounded instantiation (`instantiate`)
// evaluates the quantifier body in the exact lexical environment (`state`, `mem`, `subst`, `ov`).
pub(module) struct QClo {
    pub(module) cb: *const ir::CoreBody, // lives in `irl::Keep` for the duration of `Prover`
    pub(module) cm: ModuleId,
    pub(module) qi: u32, // quantifier index in `cb`
    pub(module) state: Vector<u32>, // captured outer local bindings
    pub(module) mem: Vector<u32>, // captured memory-epoch snapshot
    pub(module) has_mem: bool,
    pub(module) all: bool, // true for `forall`, false for `exists`
    pub(module) lo: u32, // inclusive lower bound term (or `NONE` if unbounded)
    pub(module) hi: u32, // upper bound term (exclusive unless `QF_INCLUSIVE`)
    pub(module) k: u32, // bound variable's placeholder term ID
    pub(module) trig: Vector<u32>, // trigger pattern terms for `QI_TRIG` matching
    pub(module) w: u16,
    pub(module) sg: bool,
    pub(module) subst: Vector<u64>, // generic type-parameter substitution snapshot
    pub(module) ov: u32, // `owns` epoch active when the quantifier was formed
    pub(module) gift: u32, // optional witness term supplied by caller
}

extend QClo {
    @always_inline
    pub(module) const fn quant(self: &Self) &ir::QuantSite {
        // Safety: `self.cb` points to a pinned `CoreBody` in `irl::Keep` and `qi` came from its `quants` slice.
        return &(unsafe &*self.cb).quants[self.qi as usize];
    }
}

pub(module) const SQ_EMPTY: u64 = 1;
pub(module) const SQ_LEN: u64 = SEQ_LEN;
pub(module) const SQ_AT: u64 = SEQ_AT;
pub(module) const SQ_PUSH: u64 = 4;
pub(module) const SQ_UPD: u64 = 5;
pub(module) const SQ_SUB: u64 = 6;
pub(module) const SQ_CAT: u64 = 7;
pub(module) const SQ_VIEWV: u64 = 8;
pub(module) const SQ_VIEWS: u64 = 9;
pub(module) const SQ_VIEWA: u64 = SEQ_VIEWA;
pub(module) const SQ_VLEN: u64 = 11;
pub(module) const SQ_SLEN: u64 = 12;
pub(module) const SQ_EREF: u64 = 14;
pub(module) const SQ_SEREF: u64 = 15;
pub(module) const SQ_VIEW: u64 = 16;
pub(module) const SQ_STRV: u64 = 17;
pub(module) const SQ_BLOCK: u64 = 18;
pub(module) const SQ_TAKE: u64 = 19;
pub(module) const SQ_SKIP: u64 = 20;
pub(module) const SQ_FILL: u64 = 21;
pub(module) const MASK_BITS_KEY: u64 = 0x4D41534B42495453;
pub(module) const SQ_DEMPTY: u64 = 22;
pub(module) const SQ_DHAS: u64 = 23;
pub(module) const SQ_DGET: u64 = 24;
pub(module) const SQ_DINS: u64 = 25;
pub(module) const SQ_DREM: u64 = 26;
pub(module) const SQ_DLEN: u64 = 27;
pub(module) const SQ_MADDR: u64 = 28; // member address term key
pub(module) const VK_LEN: u64 = 32;
pub(module) const VK_INDEX: u64 = 34;
pub(module) const VK_INDEX_MUT: u64 = 40;
pub(module) const VK_AS_SLICE: u64 = 42;
pub(module) const VK_SINDEX_MUT: u64 = 43;
pub(module) const VK_SLEN: u64 = 44;
pub(module) const VK_SINDEX: u64 = 45;
pub(module) const VK_SHARE: u64 = 46;
pub(module) const VK_RANGE: u64 = 47;
pub(module) const VK_RANGE_MUT: u64 = 48;
pub(module) const VK_SPTR: u64 = 57;

pub(module) const QUANT_ROUNDS: u32 = 3;
pub(module) const OP_TERMS: usize = 48;
pub(module) const CHAIN_CALLS: u32 = 4;
pub(module) const NO_PANIC_NOTE: str = "a function with contracts proves that no operation of its body panics";
pub(module) const FROZEN_DEPTH: u32 = 4;
pub(module) const ETA_MAX: u64 = 32;
pub(module) const DEFS_ALL: u8 = 0;
pub(module) const DEFS_QUANTS: u8 = 1;
pub(module) const DEFS_NEAR: u8 = 2;
pub(module) const DEFS_REC: u8 = 3;
pub(module) const DEFS_OPEN: u8 = 4;
pub(module) const SEL_CASES: u32 = 32;
pub(module) const SPLIT_PARTS: u32 = 16;
const FACTS_WALK: u32 = 32768;
pub(module) const FACTS_WALK_ONLY: u32 = 4096;
pub(module) const FACTS_BUDGET: u32 = 64000;
pub(module) const PROOF_WALK: u32 = 262144;
pub(module) const MERGED_PER_BLOCK: u32 = 4;
pub(module) const FP_DEREF: u32 = 0xFFFFFFFE;
pub(module) const FP_VIEW: u32 = 0xFFFFFFFD;
pub(module) const FP_ELEMS: u32 = 0xFFFFFFFC;
pub(module) const FP_GHOST: u32 = 0xFFFFFFFB;
pub(module) const PTR_PAIRS: usize = 16;
pub(module) const WANT_ROUNDS: u32 = 3;
pub(module) const FP_ALL: u64 = 0xFFFFFFFFFFFFFFFF;
pub(module) const FP_STATIC: u64 = 1 << 31;
pub(module) const FP_LEN: u64 = 0x7FFFFFFF;
pub(module) const PD_UNKNOWN: u32 = 0xFFFFFFFF;
pub(module) const PD_LOCAL: u32 = 0xFFFFFFFE;
pub(module) const PD_STATIC: u32 = 0xFFFFFFFD;
pub(module) const FP_DEPTH: usize = 8;
pub(module) const FRAME_DEPTH: u32 = 16;
pub(module) const STAGE_STEPS: u32 = 200000;
pub(module) const FRAME_CONDS: usize = 16;
pub(module) const FRAME_STEPS: u32 = 50000;
pub(module) const FRAME_HOLD_STEPS: u32 = 200000;
pub(module) const FRAME_TOTAL: u32 = 400000;
pub(module) const FRAME_TRY_STEPS: u32 = 100000;
pub(module) const QIMP_MAX: usize = 2;
pub(module) const QIMP_FIRST: u32 = 32768;
pub(module) const COVER_STEPS: u32 = 32768;
pub(module) const QIMP_STEPS: u32 = 200000;
pub(module) const LATE_STEPS: u32 = 20000;
pub(module) const REFUTE_STEPS: u32 = 10000;
pub(module) const MULTIPLE_ROUNDS: u32 = 8;
pub(module) const OWN_STEPS: u32 = 8000;
pub(module) const FACT_STEPS: u32 = 16000;
pub(module) const FACT_STEPS_ONLY: u32 = 4000;
pub(module) const FACT_STEPS_BOUNDS: u32 = 8000;
pub(module) const FACT_BODY_CAP: u32 = 1200000;
pub(module) const FACT_ONLY_BODY_CAP: u32 = 64000;
pub(module) const PROVED_SETS: usize = 8;
pub(module) const PANIC_STEPS: u32 = 25000;
pub(module) const SEQ_DEFS_STEPS: u32 = 50000;
pub(module) const SEQ_NEAR_STEPS: u32 = 30000;
pub(module) const NOINV_STEPS: u32 = 30000;
pub(module) const BITS_PROBE_STEPS: u32 = 64000;
pub(module) const OMI_ATOMS: usize = 16;
pub(module) const NOSEQ_STEPS: u32 = 100000;
pub(module) const SEQ_CONG_STEPS: u32 = 2000;
pub(module) const SEQ_STEPS: u32 = 50000;
pub(module) const OPS_STEPS: u32 = 800000;
pub(module) const PRODUCT_SCAN: u32 = 4096;
pub(module) const PRUNE_DEPTH: u32 = 8;
pub(module) const SPLIT_STEPS: u32 = 4000;
pub(module) const STATED_PARTS: u32 = 256;

pub(module) fn push_uniq<T: Eq>(v: &mut Vector<T>, x: T) {
    if !v.contains(&x) {
        v.push(x);
    }
}

fn reset_map<K: Hash + Eq, V>(m: &mut Map<K, V>, max_len: usize) {
    if m.capacity() > max_len {
        *m = Map::<K, V>::new();
    } else if m.len() != 0 {
        m.clear();
    }
}

pub(module) const TF_RES_OF: u32 = 1u32 << 0;
pub(module) const TF_DEFINED: u32 = 1u32 << 1;
pub(module) const TF_REFL_OF: u32 = 1u32 << 2;
pub(module) const TF_QDEF: u32 = 1u32 << 3;
pub(module) const TF_SELD: u32 = 1u32 << 4;
pub(module) const TF_PTRD: u32 = 1u32 << 5;
pub(module) const TF_EQV: u32 = 1u32 << 6;
pub(module) const TF_CAPD: u32 = 1u32 << 7;
pub(module) const TF_INV_TERM: u32 = 1u32 << 8;
pub(module) const TF_SPECD: u32 = 1u32 << 9;
pub(module) const TF_RECD: u32 = 1u32 << 10;
pub(module) const TF_COHD: u32 = 1u32 << 11;
pub(module) const TF_OWNS_CALL: u32 = 1u32 << 12;
pub(module) const TF_MI_SEEN: u32 = 1u32 << 13;
pub(module) const TF_FW_DONE: u32 = 1u32 << 14;
pub(module) const TF_LIVE_Q: u32 = 1u32 << 15;
pub(module) const TF_FR_DONE: u32 = 1u32 << 16;
pub(module) const TF_DERIVED: u32 = 1u32 << 17;
pub(module) const TF_LATE: u32 = 1u32 << 18;
pub(module) const TF_OV_DEFD: u32 = 1u32 << 19;
pub(module) const TF_SPEC_TOTAL: u32 = 1u32 << 20;
pub(module) const TF_HAS_DEF: u32 = 1u32 << 21;
pub(module) const TF_INV_FACT: u32 = 1u32 << 22;

// Deferred unfolding record for a pure/spec call `r = callee(args...)`: kept opaque until the
// solver requests `r` (demand-driven unfolding) to prevent recursive spec blowup.
pub(module) struct LazySpec {
    pub(module) r: u32, // result `T_CALL` term ID
    pub(module) callee: DefId,
    pub(module) args_st: u32, // slice offset in `Prover.spec_pool`
    pub(module) args_n: u32,
    pub(module) binds_st: u32, // generic bindings slice offset
    pub(module) binds_n: u32,
    pub(module) mem: u32, // memory epoch at call site
    pub(module) unfold_at: u8, // unfolding depth counter
    pub(module) eager_ok: bool, // true if safe to unfold eagerly in fast path
}

pub(module) const TMPL_PARAM: u8 = 0;
pub(module) const TMPL_INT: u8 = 1;
pub(module) const TMPL_BOOL: u8 = 2;
pub(module) const TMPL_ADD: u8 = 3;
pub(module) const TMPL_SUB: u8 = 4;
pub(module) const TMPL_MUL: u8 = 5;
pub(module) const TMPL_NEG: u8 = 6;
pub(module) const TMPL_EQ: u8 = 7;
pub(module) const TMPL_NE: u8 = 8;
pub(module) const TMPL_LT: u8 = 9;
pub(module) const TMPL_LE: u8 = 10;
pub(module) const TMPL_NOT: u8 = 11;
pub(module) const TMPL_AND: u8 = 12;
pub(module) const TMPL_OR: u8 = 13;
pub(module) const TMPL_CALL: u8 = 14;

// Compiled expression-template node (`TMPL_*`) cached once per pure spec/lemma body so
// repeated instantiations replay directly into `Terms` without re-walking `CoreBody`.
pub(module) struct TmplNode {
    pub(module) op: u8,
    pub(module) sg: bool,
    pub(module) w: u16,
    pub(module) a: u32, // child template node index or parameter index
    pub(module) b: u32,
    pub(module) k: u64, // inline constant or call key
}

// Compiled branch-leaf summary of a pure spec function's `TmplNode` graph.
pub(module) struct SpecTmpl {
    pub(module) arity: u8,
    pub(module) leaves_st: u32, // offset in `Prover.tmpl_leaves`
    pub(module) leaves_n: u32,
}

// Memoized purity/footprint metadata for a `const fn` or spec callee (`key = DefId` hash).
pub(module) struct PureCallee {
    pub(module) key: u64,
    pub(module) rw: u16, // return bit width
    pub(module) rsg: bool, // return signedness
    pub(module) is_rec: bool, // participates in a recursive SCC
    pub(module) arity: u8,
    pub(module) rd_st: u32, // read-parameter bitmask/slice offset
    pub(module) rd_len: u32,
}

// Compiled contract template for a pure lemma (`ensures` + optional `decreases` measure),
// enabling O(1) instantiation at call sites without re-executing the lemma body.
pub(module) struct PureLemma {
    pub(module) arity: u8,
    pub(module) has_dec: bool,
    pub(module) ends: bool, // true if lemma terminates/returns cleanly
    pub(module) is_spec: bool,
    pub(module) dec_node: u32, // root `TmplNode` of `decreases` expression
    pub(module) ens_st: u32, // offset in `Prover.tmpl_leaves` for `ensures` roots
    pub(module) ens_n: u32,
    pub(module) scc_id: u32, // call-graph SCC ID for mutual recursion checks
}

// Generation-stamped DFS scratch buffer used to mark reachable subterms and collect opcodes in O(1) reset.
pub(module) struct TermMark {
    pub(module) stamp: Vector<u16>,
    pub(module) cur: u16, // active generation epoch
    pub(module) stack: Vector<u32>,
    pub(module) ops: Vector<u32>,
    pub(module) seen_n: usize,
}

extend TermMark {
    pub(module) fn new() TermMark {
        return TermMark {
            stamp: Vector::<u16>::new(),
            cur: 0,
            stack: Vector::<u32>::new(),
            ops: Vector::<u32>::new(),
            seen_n: 0,
        };
    }

    pub(module) fn reset_epoch(self: &mut Self, nt: usize) {
        if self.stamp.len() > 131072 && nt <= 32768 {
            vec_decommit_keep(&mut self.stamp, 16384, 65536);
            self.cur = 0;
        }
        if self.stamp.len() < nt {
            vec_grow_zero_u16(&mut self.stamp, nt);
        }
        self.cur = self.cur.wrapping_add(1);
        if self.cur == 0 {
            zero_vec(&mut self.stamp);
            self.cur = 1;
        }
        self.stack.clear_copy();
        self.seen_n = 0;
    }

    pub(module) const fn cap_over(self: &Self) bool {
        return self.stamp.capacity() > 32768 || self.stack.capacity() > 16384 || self.ops.capacity() > 16384;
    }

    /// Shrinks traversal stamp and work stacks back to `64 KiB` when any buffer exceeds its warm bound.
    pub(module) fn shrink(self: &mut Self) {
        if self.stamp.capacity() > 32768 {
            vec_decommit_keep(&mut self.stamp, 16384, 65536);
            self.cur = 0;
        }
        vec_decommit_keep(&mut self.stack, 16384, 65536);
        vec_decommit_keep(&mut self.ops, 16384, 65536);
        self.seen_n = 0;
    }

    pub(module) fn begin_one(self: &mut Self, nt: usize, root: u32) {
        self.reset_epoch(nt);
        self.stack.push(root);
    }

    @always_inline
    pub(module) const fn has(self: &Self, t: u32) bool {
        let ti = t as usize;
        return ti < self.stamp.len() && self.stamp[ti] == self.cur;
    }

    @always_inline
    pub(module) const fn mark(self: &mut Self, t: u32) {
        let ti = t as usize;
        if ti < self.stamp.len() {
            self.stamp.set(ti, self.cur);
        }
    }

    @inline
    pub(module) fn step(self: &mut Self, left: &mut usize) u32 {
        let cur = self.cur;
        while *left != 0 && self.stack.len() != 0 {
            *left -= 1;
            let t = self.stack.pop().unwrap();
            if t != NONE && self.stamp[t as usize] != cur {
                self.stamp.set(t as usize, cur);
                self.seen_n += 1;
                return t;
            }
        }
        return NONE;
    }

    @inline
    @always_inline
    pub(module) fn push_ops(self: &mut Self, tm: &Terms, t: u32) {
        tm.push_ops(t, &mut self.stack);
    }
}

// Reusable generation-stamped scratch arenas owned by `Prover` (behind `UnsafeCell` for shared
// read-only traversals): avoids per-query heap allocations across cone-of-influence slicing (`cone_*`),
// quantifier instantiation (`inst_*`), tautology/entailment checks (`sure_*`, `held_*`), and `near_atoms`.
pub(module) struct ProverScratch {
    pub(module) nt_stamp: Vector<u16>,
    pub(module) nt_bits: Vector<u8>,
    pub(module) nt_now: u16,
    pub(module) cone_pool: Vector<u32>,
    pub(module) cone_end: Vector<u32>,
    pub(module) cone_stamp: Vector<u16>,
    pub(module) cone_now: u16,
    pub(module) cone_keep: Vector<bool>,
    pub(module) cone_vstamp: Vector<u16>,
    pub(module) cone_vnow: u16,
    pub(module) cone_voff: Vector<u32>,
    pub(module) cone_vbuf: Vector<u32>,
    pub(module) inst_stamp: Vector<u16>,
    pub(module) inst_pol: Vector<u8>,
    pub(module) inst_now: u16,
    pub(module) inst_done: Vector<u16>,
    pub(module) inst_dnow: u16,
    pub(module) sure_stamp: Vector<u16>,
    pub(module) sure_val: Vector<u8>,
    pub(module) sure_now: u16,
    pub(module) sure_list: Vector<u32>,
    pub(module) sure_stack: Vector<u64>,
    pub(module) held_stamp: Vector<u16>,
    pub(module) held_now: u16,
    pub(module) held_stack: Vector<u32>,
    pub(module) sf_stamp: Vector<u16>,
    pub(module) sf_val: Vector<u32>,
    pub(module) sf_now: u16,
    pub(module) tw_stamp: Vector<u16>,
    pub(module) tw_now: u16,
    pub(module) tw_stack: Vector<u32>,
    pub(module) na_ors: Vector<u32>,
    pub(module) na_stack: Vector<u32>,
    pub(module) na_lits_stamp: Vector<u16>,
    pub(module) na_lits_val: Vector<u32>,
    pub(module) na_lits_now: u16,
    pub(module) hyps_stamp: Vector<u16>,
    pub(module) hyps_now: u16,
    pub(module) inst_hstamp: Vector<u16>,
    pub(module) inst_hnow: u16,
    pub(module) s_u64_a: Vector<u64>,
    pub(module) s_u64_b: Vector<u64>,
    pub(module) gs_eq: HashU32U32,
    pub(module) gs_seen: HashU32Set,
    pub(module) clause_cache: HashU64U32,
    pub(module) ty_inst_cache: HashU64U32,
    pub(module) frozen_cache: HashU64U32,
    pub(module) no_cell_cache: HashU64U32,
    pub(module) holds_owned_cache: HashU64U32,
    pub(module) enum_explicit_cache: HashU64U32,
    pub(module) inv_method_cache: Map<u64, u64>,
}

extend ProverScratch {
    pub(module) fn new() ProverScratch {
        return ProverScratch {
            gs_eq: HashU32U32::new(),
            gs_seen: HashU32Set::new(),
            clause_cache: HashU64U32::new(),
            ty_inst_cache: HashU64U32::new(),
            frozen_cache: HashU64U32::new(),
            no_cell_cache: HashU64U32::new(),
            holds_owned_cache: HashU64U32::new(),
            enum_explicit_cache: HashU64U32::new(),
            inv_method_cache: Map::<u64, u64>::new(),
        };
    }

    pub(module) fn hyps_begin(self: &mut Self, nt: usize) u16 {
        if self.hyps_stamp.len() < nt {
            vec_grow_zero_u16(&mut self.hyps_stamp, nt);
        }
        self.hyps_now = self.hyps_now.wrapping_add(1);
        if unlikely(self.hyps_now == 0) {
            zero_vec(&mut self.hyps_stamp);
            self.hyps_now = 1;
        }
        return self.hyps_now;
    }

    @inline
    pub(module) const fn hyps_has(self: &Self, t: u32, now: u16) bool {
        let i = t as usize;
        return i < self.hyps_stamp.len() && self.hyps_stamp[i] == now;
    }

    @inline
    pub(module) fn hyps_add(self: &mut Self, t: u32, now: u16) {
        let i = t as usize;
        if i >= self.hyps_stamp.len() {
            vec_grow_zero_u16(&mut self.hyps_stamp, i + 1);
        }
        self.hyps_stamp.set(i, now);
    }

    pub(module) fn inst_hyps_begin(self: &mut Self, nt: usize) u16 {
        if self.inst_hstamp.len() < nt {
            vec_grow_zero_u16(&mut self.inst_hstamp, nt);
        }
        self.inst_hnow = self.inst_hnow.wrapping_add(1);
        if unlikely(self.inst_hnow == 0) {
            zero_vec(&mut self.inst_hstamp);
            self.inst_hnow = 1;
        }
        return self.inst_hnow;
    }

    @inline
    pub(module) const fn inst_hyps_has(self: &Self, t: u32, now: u16) bool {
        let i = t as usize;
        return i < self.inst_hstamp.len() && self.inst_hstamp[i] == now;
    }

    @inline
    pub(module) fn inst_hyps_add(self: &mut Self, t: u32, now: u16) {
        let i = t as usize;
        if i >= self.inst_hstamp.len() {
            vec_grow_zero_u16(&mut self.inst_hstamp, i + 1);
        }
        self.inst_hstamp.set(i, now);
    }

    fn tw_reset(self: &mut Self, nt: usize) {
        if self.tw_stamp.len() < nt {
            vec_grow_zero_u16(&mut self.tw_stamp, nt);
        }
        self.tw_now = self.tw_now.wrapping_add(1);
        if unlikely(self.tw_now == 0) {
            zero_vec(&mut self.tw_stamp);
            self.tw_now = 1;
        }
        self.tw_stack.clear_copy();
    }

    pub(module) fn tw_begin_one(self: &mut Self, nt: usize, root: u32) {
        self.tw_reset(nt);
        self.tw_stack.push(root);
    }

    pub(module) fn tw_begin_from(self: &mut Self, nt: usize, roots: &Vector<u32>) {
        self.tw_reset(nt);
        self.tw_stack.extend_copy(roots);
    }

    @inline
    pub(module) fn tw_step(self: &mut Self, left: &mut usize) u32 {
        let now = self.tw_now;
        while *left != 0 && self.tw_stack.len() != 0 {
            *left -= 1;
            let t = self.tw_stack.pop().unwrap();
            if t != NONE && t as usize < self.tw_stamp.len() && self.tw_stamp[t as usize] != now {
                self.tw_stamp.set(t as usize, now);
                return t;
            }
        }
        return NONE;
    }

    fn shrink(self: &mut Self) {
        const KEEP: usize = 16384;
        const VA_CAP: usize = 65536;
        if self.nt_stamp.len() > 8192 {
            vec_decommit_keep(&mut self.nt_stamp, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.nt_bits, KEEP, VA_CAP);
            self.nt_now = 0;
        }
        vec_decommit_keep(&mut self.cone_pool, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cone_end, KEEP, VA_CAP);
        if self.cone_stamp.len() > 8192 {
            vec_decommit_keep(&mut self.cone_stamp, KEEP, VA_CAP);
            self.cone_now = 0;
        }
        vec_decommit_keep(&mut self.cone_keep, KEEP, VA_CAP);
        if self.cone_vstamp.len() > 8192 {
            vec_decommit_keep(&mut self.cone_vstamp, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.cone_voff, KEEP, VA_CAP);
            self.cone_vnow = 0;
        }
        vec_decommit_keep(&mut self.cone_vbuf, KEEP, VA_CAP);
        if self.inst_stamp.len() > 8192 {
            vec_decommit_keep(&mut self.inst_stamp, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.inst_pol, KEEP, VA_CAP);
            self.inst_now = 0;
        }
        if self.inst_done.len() > 8192 {
            vec_decommit_keep(&mut self.inst_done, KEEP, VA_CAP);
            self.inst_dnow = 0;
        }
        if self.sure_stamp.len() > 8192 {
            vec_decommit_keep(&mut self.sure_stamp, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.sure_val, KEEP, VA_CAP);
            self.sure_now = 0;
        }
        vec_decommit_keep(&mut self.sure_list, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.sure_stack, KEEP, VA_CAP);
        if self.held_stamp.len() > 8192 {
            vec_decommit_keep(&mut self.held_stamp, KEEP, VA_CAP);
            self.held_now = 0;
        }
        vec_decommit_keep(&mut self.held_stack, KEEP, VA_CAP);
        if self.sf_stamp.len() > 8192 {
            vec_decommit_keep(&mut self.sf_stamp, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.sf_val, KEEP, VA_CAP);
            self.sf_now = 0;
        }
        if self.tw_stamp.len() > 32768 {
            vec_decommit_keep(&mut self.tw_stamp, KEEP, VA_CAP);
            self.tw_now = 0;
        }
        vec_decommit_keep(&mut self.tw_stack, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.na_ors, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.na_stack, KEEP, VA_CAP);
        if self.na_lits_stamp.len() > 32768 {
            vec_decommit_keep(&mut self.na_lits_stamp, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.na_lits_val, KEEP, VA_CAP);
            self.na_lits_now = 0;
        }
        if self.hyps_stamp.len() > 32768 {
            vec_decommit_keep(&mut self.hyps_stamp, KEEP, VA_CAP);
            self.hyps_now = 0;
        }
        if self.inst_hstamp.len() > 32768 {
            vec_decommit_keep(&mut self.inst_hstamp, KEEP, VA_CAP);
            self.inst_hnow = 0;
        }
        vec_decommit_keep(&mut self.s_u64_a, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.s_u64_b, KEEP, VA_CAP);
        self.gs_eq.clear_keeping(4096);
        self.gs_seen.clear_keeping(4096);
    }
}

pub(module) const EXACT_TERMS: usize = 256;
pub(module) const ETA_DEPTH: u32 = 3;
pub(module) const CONST_EQS: usize = 8;
pub(module) const PEERS_MAX: usize = 8;
pub(module) const QUANT_TERMS: usize = 32;
pub(module) const QI_TRIG: u8 = 0;
pub(module) const QI_WIDE: u8 = 1;
pub(module) const QI_MODEL: u8 = 2;
pub(module) const MODEL_ROUNDS: u32 = 4;
pub(module) const TRIGGERS_MAX: usize = 16;
pub(module) const MATCH_WORK: u32 = 256;

// Lightweight symbolic state for pure sub-expression CFG evaluation (`chain_walk` / spec unfolding),
// tracking short-circuit boolean conjunction prefix (`and_len`/`and_val`) for O(N) diamond merging.
pub(module) struct Sub {
    pub(module) state: Vector<u32>,
    pub(module) conds: Vector<u32>,
    pub(module) blk: u32,
    pub(module) and_len: usize,
    pub(module) and_val: u32,
}

// Checked-operation overflow modes: OVF_PROVE obliges no overflow (contracted code); OVF_KEEP
// takes the exact value only where it fits and a fresh unknown otherwise; OVF_EXACT trusts the
// exact value (proved spec bodies); OVF_PATH guards exactness on the path (unproved `const fn`).
pub(module) const OVF_PROVE: u8 = 0;
pub(module) const OVF_KEEP: u8 = 1;
pub(module) const OVF_EXACT: u8 = 2;
pub(module) const OVF_PATH: u8 = 3;

pub(module) const WK_FROM: u8 = 1;
pub(module) const WK_EQ: u8 = 2;
pub(module) const WK_CMP: u8 = 3;
pub(module) const WK_ADD: u8 = 4;
pub(module) const WK_SUB: u8 = 5;
pub(module) const WK_MUL: u8 = 6;
pub(module) const WK_DIV: u8 = 7;
pub(module) const WK_REM: u8 = 8;
pub(module) const WK_AND: u8 = 9;
pub(module) const WK_OR: u8 = 10;
pub(module) const WK_XOR: u8 = 11;
pub(module) const WK_NOT: u8 = 12;
pub(module) const WK_SHL: u8 = 13;
pub(module) const WK_SHR: u8 = 14;
pub(module) const WK_WADD: u8 = 15;
pub(module) const WK_WSUB: u8 = 16;
pub(module) const WK_WMUL: u8 = 17;
pub(module) const WK_WNEG: u8 = 18;
pub(module) const WK_ROTL: u8 = 19;
pub(module) const WK_ROTR: u8 = 20;
pub(module) const WK_CLZ: u8 = 21;
pub(module) const WK_CTZ: u8 = 22;
pub(module) const WK_POPCNT: u8 = 23;
pub(module) const WK_TO: u8 = 24;
pub(module) const WK_CAST: u8 = 25;
pub(module) const WK_ZERO: u8 = 26;
pub(module) const WK_ONE: u8 = 27;
pub(module) const WK_MAX: u8 = 28;
pub(module) const WK_MIN: u8 = 29;
pub(module) const WK_FROM_U64: u8 = 30;
pub(module) const WK_IS_ZERO: u8 = 31;
pub(module) const WK_IS_NEG: u8 = 32;
pub(module) const WK_TO_U: u8 = 33;
pub(module) const WK_FROM_U: u8 = 34;
pub(module) const WK_BIT: u8 = 35;
pub(module) const WK_BIT_LEN: u8 = 36;
pub(module) const WK_LIMB: u8 = 37;
pub(module) const WK_SET_LIMB: u8 = 38;
pub(module) const WK_DIVMOD: u8 = 39;
pub(module) const FC_NAN: u8 = 1;
pub(module) const FC_INF: u8 = 2;
pub(module) const FC_FINITE: u8 = 3;
pub(module) const FC_ZERO: u8 = 4;
pub(module) const FC_NORMAL: u8 = 5;
pub(module) const FC_SUB: u8 = 6;
pub(module) const FC_NEG: u8 = 7;
pub(module) const FC_POS: u8 = 8;

pub(module) const SK_ADD: u8 = 1;
pub(module) const SK_SUB: u8 = 2;
pub(module) const SK_MUL: u8 = 3;
pub(module) const SK_DIV: u8 = 4;
pub(module) const SK_REM: u8 = 5;
pub(module) const SK_SQRT: u8 = 6;
pub(module) const SK_FMA: u8 = 7;
pub(module) const SK_NEG: u8 = 8;
pub(module) const SK_ABS: u8 = 9;
pub(module) const SK_COPYSIGN: u8 = 10;
pub(module) const SK_TRUNC: u8 = 11;
pub(module) const SK_FLOOR: u8 = 12;
pub(module) const SK_CEIL: u8 = 13;
pub(module) const SK_ROUND: u8 = 14;
pub(module) const SK_EVEN: u8 = 15;
pub(module) const SK_EQ: u8 = 16;
pub(module) const SK_CMP: u8 = 17;
pub(module) const SK_IEQ: u8 = 18;
pub(module) const SK_ILT: u8 = 19;
pub(module) const SK_ILE: u8 = 20;
pub(module) const SK_TO_RAW: u8 = 21;
pub(module) const SK_FROM_RAW: u8 = 22;
pub(module) const SK_FROM_F32: u8 = 23;
pub(module) const SK_FROM_F64: u8 = 24;
pub(module) const SK_TO_F32: u8 = 25;
pub(module) const SK_TO_F64: u8 = 26;
pub(module) const SK_CONVERT: u8 = 27;
pub(module) const SK_FROM_UINT: u8 = 28;
pub(module) const SK_FROM_INT: u8 = 29;
pub(module) const SK_ZERO: u8 = 30;
pub(module) const SK_NEG_ZERO: u8 = 31;
pub(module) const SK_ONE: u8 = 32;
pub(module) const SK_INF: u8 = 33;
pub(module) const SK_NAN: u8 = 34;
pub(module) const SK_MAX: u8 = 35;
const SK_MIN_POS: u8 = 36;
pub(module) const SK_CLASS: u8 = 64;

// Acyclic rank for `Float<E, F, FAMILY>` ops: `prove_soft_equiv` disables `soft_op` for all
// ranks `>= R` while verifying an op of rank `R` so IEEE-754 equivalence proofs cannot be circular.
pub(module) const fn soft_rank(k: u8) u8 {
    if k == 0 {
        return 0;
    }
    if k == SK_TO_RAW || k == SK_FROM_RAW || k >= SK_ZERO && k <= SK_MIN_POS || k == SK_NEG || k == SK_ABS || k == SK_EQ || k == SK_CMP || k == SK_CLASS + FC_NAN || k == SK_CLASS + FC_INF || k == SK_CLASS + FC_ZERO || k == SK_CLASS + FC_NEG {
        return 1;
    }
    if k == SK_CLASS + FC_FINITE || k == SK_COPYSIGN || k == SK_IEQ || k == SK_ILT || k == SK_TRUNC {
        return 2;
    }
    if k == SK_ILE || k >= SK_FROM_F32 && k <= SK_FROM_INT {
        return 3;
    }
    if k == SK_ADD || k == SK_MUL || k == SK_DIV || k == SK_REM || k == SK_SQRT || k == SK_FMA {
        return 4;
    }
    if k == SK_SUB {
        return 5;
    }
    return 6;
}

pub(module) const fn soft_is_exact(k: u8) bool {
    if k >= SK_CLASS || k == SK_TO_RAW || k == SK_FROM_RAW || k >= SK_ZERO && k <= SK_MIN_POS {
        return true;
    }
    return k == SK_NEG || k == SK_ABS || k == SK_COPYSIGN || k == SK_EQ || k == SK_CMP || k == SK_IEQ || k == SK_ILT || k == SK_ILE;
}

pub(module) const fn soft_of(n: str) u8 {
    let names: [str; 36] = [
        "add",
        "sub",
        "mul",
        "div",
        "rem",
        "sqrt",
        "fma",
        "neg",
        "abs",
        "copysign",
        "trunc",
        "floor",
        "ceil",
        "round",
        "round_ties_even",
        "eq",
        "cmp",
        "ieee_eq",
        "ieee_lt",
        "ieee_le",
        "to_raw",
        "from_raw",
        "from_f32",
        "from_f64",
        "to_f32",
        "to_f64",
        "convert",
        "from_uint",
        "from_int",
        "zero",
        "neg_zero",
        "one",
        "infinity",
        "nan",
        "max_finite",
        "min_positive",
    ];
    for i in 0..36 {
        if names[i] == n {
            return (i + 1) as u8;
        }
    }
    let c = class_of(n);
    return pick(c != 0 && c != FC_NORMAL && c != FC_SUB && c != FC_POS, SK_CLASS + c, 0u8);
}

pub(module) const fn class_of(n: str) u8 {
    return if n == "is_nan" {
        FC_NAN
    } else if n == "is_infinite" {
        FC_INF
    } else if n == "is_finite" {
        FC_FINITE
    } else if n == "is_zero" {
        FC_ZERO
    } else if n == "is_normal" {
        FC_NORMAL
    } else if n == "is_subnormal" {
        FC_SUB
    } else if n == "is_sign_negative" || n == "is_negative" {
        FC_NEG
    } else if n == "is_sign_positive" {
        FC_POS
    } else {
        0
    };
}

pub(module) const fn soft_value(bits: u64, w: u16, fd: u64) f64 {
    let m = fd & 0xFFFF;
    let e = w as u64 - 1 - m;
    let bias = (1i64 << (e - 1) as i64) - 1;
    let ex = (bits >> m & (1u64 << e) - 1) as i64;
    let fr = bits & (1u64 << m) - 1;
    let neg = (bits >> (w - 1) as u64 & 1) != 0;
    let fo = (fd & FD_FINITE) != 0;
    let top = ex == (1i64 << e as i64) - 1;
    let mut v = if fo && top && fr == (1u64 << m) - 1 || !fo && top && fr != 0 {
        f64::NAN
    } else if !fo && top {
        f64::INFINITY
    } else {
        let sig = pick(ex == 0, fr, fr | 1u64 << m) as f64;
        let k = ex.max(1) - bias - m as i64;
        let mut p = sig;
        for _i in 0..k.abs() {
            p = pick(k < 0, p * 0.5, p * 2.0);
        }
        p
    };
    if neg {
        v = -v;
    }
    return v;
}

pub(module) const fn host_fd(fw: u16) u64 {
    return pick(fw == 32, FD32, FD64);
}
pub(module) const fn op_local(cb: &ir::CoreBody, y: &ir::Operand) u32 {
    if y.kind != ir::OP_COPY && y.kind != ir::OP_MOVE || cb.place(y.data).proj_len != 0 {
        return NONE;
    }
    return cb.place(y.data).base;
}

pub(module) const fn set_once(cb: &ir::CoreBody, l: u32) u32 {
    if l == NONE {
        return NONE;
    }
    let mut src = NONE;
    for sid in 0..cb.stmts_len() {
        let st = cb.stmt(sid as u32);
        if st.kind != ir::ST_ASSIGN {
            continue;
        }
        let r = cb.rvalue(st.rvalue);
        if (r.kind == ir::RV_REF || r.kind == ir::RV_ADDR) && cb.place(r.a).base == l {
            return NONE;
        }
        if cb.place(st.place).base == l {
            if src != NONE || cb.place(st.place).proj_len != 0 {
                return NONE;
            }
            src = st.rvalue;
        }
    }
    return src;
}

pub(module) fn has_cycle(cb: &ir::CoreBody) bool {
    let n = cb.blocks_len();
    let mut mark = Vector::<u8>::with_capacity(n);
    mark.resize_default(n);
    let mut stack = Vector::<u64>::with_capacity(n);
    let mut succ = Vector::<u32>::new();
    stack.push(cb.entry as u64 << 32);
    mark.set(cb.entry as usize, 1);
    for _k in 0..n * 4 + cb.switch_pool_len() * 2 + 2 {
        if stack.len() == 0 {
            return false;
        }
        let top = stack[stack.len() - 1];
        let (blk, at) = ((top >> 32) as u32, (top & 0xFFFFFFFFu64) as u32);
        let t = cb.block(blk).term;
        succ.clear();
        if t.kind == ir::TM_GOTO || t.kind == ir::TM_ASSERT || t.kind == ir::TM_CALL || t.kind == ir::TM_DROP || t.kind == ir::TM_SWITCH {
            succ.push(t.t0);
        }
        if t.kind == ir::TM_SWITCH {
            for j in t.sw_start..t.sw_start + t.sw_len {
                succ.push((cb.switch_pair(j as usize) & 0xFFFFFFFFu64) as u32);
            }
        }
        if at as usize >= succ.len() {
            mark.set(blk as usize, 2);
            let _ = stack.pop();
            continue;
        }
        stack.set(stack.len() - 1, top + 1);
        let nx = succ[at as usize];
        if nx as usize >= n {
            continue;
        }
        if mark[nx as usize] == 1 {
            let mut ranged = false;
            for q in 0..cb.ranges.len() {
                let r = cb.ranges[q];
                ranged = ranged || r.head == nx && (r.end_pl != ir::IR_NONE || r.end_k != ir::IR_NONE);
            }
            if !ranged {
                return true;
            }
        }
        if mark[nx as usize] == 0 {
            mark.set(nx as usize, 1);
            stack.push(nx as u64 << 32);
        }
    }
    return true;
}

pub(module) const UNION_LEAVES: usize = 64;
pub(module) const CONG_NODES: u32 = 4096;
pub(module) const CONG_PAIRS: u32 = 8;
pub(module) const STATED_CONG_STEPS: u32 = 20000;
pub(module) const PATHS_MIN: u32 = 4;
pub(module) const PATHS_STEPS: u32 = 50000;
pub(module) const COST_STEPS: u32 = 200000;
pub(module) const CASE_STEPS: u32 = 2000;
pub(module) const PTR_DEPTH: u32 = 8;
pub(module) const DECIDE_DEPTH: u32 = 16;
pub(module) const BOOL_STATED: u32 = 3;
pub(module) const FIX_TERMS: u32 = 4096;
pub(module) const FIX_VALUES: u32 = 2;
pub(module) const FIX_BOUNDS: usize = 16;
pub(module) const FIX_CASES: u32 = 16;
pub(module) const FIX_STEPS: u32 = 5000;
pub(module) const FIX_CAP: u32 = 3000000;
pub(module) const FIX_DEPTH: u32 = 64;
pub(module) const FIX_ROUNDS: u32 = 8;
pub(module) const fn match_def(def_of: &HybridU32Map, defs: &Vector<u32>, t: u32) u32 {
    return switch def_of.get(&t) {
        Some(i) => defs[(*i) as usize],
        None => NONE,
    };
}

pub(module) const OV_BASE: u8 = 0;
pub(module) const OV_REMOVE: u8 = 1;
pub(module) const OV_ADD: u8 = 2;
pub(module) const OV_VALUE: u32 = 0xFFFFFFF0;
pub(module) const OV_MEM: u32 = 0xFFFFFFF1;
pub(module) const HELD_KEY: u64 = 0x48454C4400000000;
pub(module) const SHARE_KEY: u64 = 0x5348415200000000;
pub(module) const NSH_KEY: u64 = 0x4E53480000000000;
pub(module) const DSH_KEY: u64 = 0x4453480000000000;
pub(module) const OV_KEY: u64 = 0x4F56000000000000;
pub(module) const EP_KEY: u64 = 0x4550000000000000;

pub(module) const fn ep_key(key: u64, xs: &Vector<u32>) u64 {
    let mut k = key;
    for j in 0..xs.len() {
        k = skey_mix(k, xs[j]);
    }
    return k;
}
pub(module) const SRC_REF: u32 = 0x80000000;
pub(module) const SRC_REQ: u32 = 0x40000000;
pub(module) const SRC_RES: u32 = 0x20000000;
pub(module) const SRC_LOC: u32 = 0x10000000;
pub(module) const SRC_MEM: u32 = 0x08000000;
pub(module) const SRC_LOOP: u32 = SRC_MEM | 0x04000000;

pub(module) const FACTOR_DEPTH: u32 = 16;
pub(module) const CONF_DEPTH: u32 = 4;

// Cached transitive interface-extension lookup (`iface_key -> super-interface keys`) built lazily
// to resolve inherited interface contracts and laws during proof checking.
pub(module) struct IfaceExtends {
    pub(module) built: bool,
    pub(module) by_iface: Map<u64, Vector<u64>>,
}

// Buffered write to a mutable-invariant (`mi`) pointer target recorded during a block so invariant
// re-establishment sees the updated value at safepoints and call boundaries.
pub(module) struct MiWrite {
    pub(module) ptr: u32,
    pub(module) val: u32,
    pub(module) m: ModuleId,
    pub(module) ty: TypeId,
    pub(module) set: bool,
}

// Single-threaded per-worker prover state. Raw pointers (`p`, `keep`, `sh`) outlive the worker;
// `b`, `wpc`, `mem`, and `refine` are valid only for the active body walk; `UnsafeCell` fields
// (`ps`, `rd`, `rd_seen`, `tw1`, `tw2`) rely on non-reentrant single-worker access.
pub(module) struct Prover {
    pub(module) p: *const loader::Package,
    pub(module) keep: *const irl::Keep,
    pub(module) slice: loader::LookupHit,
    pub(module) wuint: loader::LookupHit,
    pub(module) wint: loader::LookupHit,
    pub(module) wcore: loader::LookupHit,
    pub(module) wflt: loader::LookupHit,
    pub(module) const_subst: Vector<u64>,
    pub(module) soft_rank_cap: u8,
    pub(module) soft_check_k: u8,
    pub(module) soft_model: u32,
    pub(module) soft_model_w: u16,
    pub(module) soft_model_fd: u64,
    pub(module) soft_splits: Vector<u64>,
    pub(module) soft_exact: bool,
    pub(module) soft_inst_tag: u64,
    pub(module) walloc: loader::LookupHit,
    pub(module) weq: loader::LookupHit,
    pub(module) word: loader::LookupHit,
    pub(module) whash: loader::LookupHit,
    pub(module) reveal: Vector<u64>,
    pub(module) wbhash: loader::LookupHit,
    pub(module) wmask: loader::LookupHit,
    pub(module) wsimd: loader::LookupHit,
    pub(module) wsimdi: loader::LookupHit,
    pub(module) wsimde: loader::LookupHit,
    pub(module) wsimdf: loader::LookupHit,
    pub(module) wrequiv: loader::LookupHit,
    pub(module) wrless: loader::LookupHit,
    pub(module) wbless: loader::LookupHit,
    pub(module) wckeep: loader::LookupHit,
    pub(module) wcfree: loader::LookupHit,
    pub(module) wclone: loader::LookupHit,
    pub(module) wdefault: loader::LookupHit,
    pub(module) wrclone: loader::LookupHit,
    pub(module) eq_assumed: Vector<u64>,
    pub(module) cf_assumed: Vector<u64>,
    pub(module) cf_denied: Vector<u64>,
    pub(module) clone_self: u64,
    pub(module) clone_pre: u32,
    pub(module) site_kind: u32,
    pub(module) fp_memo: Map<u64, u64>,
    pub(module) fp_tmp: Map<u64, u64>,
    pub(module) ao_memo: Map<u64, u32>,
    pub(module) ao_tmp: Map<u64, u32>,
    pub(module) mp_tmp: Map<u64, u32>,
    pub(module) fp_busy: Vector<u64>,
    pub(module) ao_busy: Vector<u64>,
    pub(module) ao_open: bool,
    pub(module) fp_cut: bool,
    pub(module) fp_guess: Vector<bool>,
    pub(module) fp_rests: Vector<bool>,
    pub(module) fp_cyc: Vector<bool>,
    pub(module) fp_par: Vector<u32>,
    pub(module) fp_at: Vector<u32>,
    pub(module) fp_n: Vector<u32>,
    pub(module) fp_steps: Vector<u32>,
    pub(module) fp_vty: Vector<u64>,
    pub(module) fp_vbind: Vector<Vector<u64>>,
    pub(module) fr_fk: Vector<u64>,
    pub(module) fr_ok: Vector<bool>,
    pub(module) rp_memo: Map<u64, u32>,
    pub(module) dp_memo: Map<u64, u64>,
    pub(module) fr_of: Map<u32, u32>,
    pub(module) fr_old: Vector<u32>,
    pub(module) fr_ov: Vector<u32>,
    pub(module) fr_at: Vector<u32>,
    pub(module) fr_n: Vector<u32>,
    pub(module) fr_static: Vector<bool>,
    pub(module) fr_base: Vector<u32>,
    pub(module) fr_key: Vector<u32>,
    pub(module) fr_ty: Vector<u64>,
    pub(module) fp_col: bool,
    pub(module) fp_bad: bool,
    pub(module) fp_ep: u32,
    pub(module) fp_pc: *const Vector<u32>,
    pub(module) fp_buf: Vector<u64>,
    pub(module) fp_of: Map<u32, Vector<u64>>,
    pub(module) ep_seen: Map<u64, u32>,
    pub(module) ep_fn: Map<u64, bool>,
    pub(module) wreq: loader::LookupHit,
    pub(module) wrcmp: loader::LookupHit,
    pub(module) wrhash: loader::LookupHit,
    pub(module) wshare: loader::LookupHit,
    pub(module) wunits: loader::LookupHit,
    pub(module) wpre: loader::LookupHit,
    pub(module) wpre_any: loader::LookupHit,
    pub(module) fn_items: Map<u32, u32>,
    pub(module) fn_defs: Vector<DefId>,
    pub(module) fn_binds: Vector<Vector<u64>>,
    pub(module) sh_p: Map<u32, u64>,
    pub(module) sh_kn: Map<u32, u64>,
    pub(module) ctr_tmp: Map<u32, u32>,
    pub(module) ctr_ty: Map<u64, bool>,
    pub(module) sh_mode: bool,
    pub(module) ov_take_sh: Vector<u32>,
    pub(module) sh_seen: Vector<u32>,
    pub(module) sh_tk: Map<u32, Vector<u32>>,
    pub(module) ov_had: Vector<u32>,
    pub(module) sh_gv: Map<u32, Vector<u32>>,
    pub(module) nsh_wait: Vector<u32>,
    pub(module) line_mod: u32,
    pub(module) line_starts: Vector<u32>,
    pub(module) tm: Terms,
    pub(module) term_flags: Vector<u32>,
    pub(module) has_inv_term: bool,
    pub(module) sv: Solver,
    pub(module) splits: Map<u32, u32>,
    pub(module) split_parts: Vector<u32>,
    pub(module) late_on: bool,
    pub(module) refuted_goal: bool,
    pub(module) prods: Map<u64, Vector<u32>>,
    pub(module) fx: fx::Facts,
    pub(module) pw: u16,
    pub(module) big: bool,
    pub(module) lsv: lay::Svc,
    pub(module) errs: Vector<diag::Errors>,
    pub(module) failed: Map<u64, bool>,
    pub(module) proved: FactSets,
    pub(module) fcond: Map<u32, Vector<u64>>,
    pub(module) fc_fail: FactSets,
    pub(module) fc_false: FactSets,
    pub(module) fc_ok: Map<u32, bool>,
    pub(module) held_alt: Map<u32, Vector<u32>>,
    pub(module) pwrites: Map<u64, u64>,
    pub(module) rd: UnsafeCell<Vector<u64>>,
    pub(module) rd_seen: UnsafeCell<HashU64U32>,
    pub(module) rd_on: bool,
    pub(module) b: *const ir::CoreBody,
    pub(module) m: ModuleId,
    pub(module) slot_ty: Vector<TypeId>,
    pub(module) fld_slots: Vector<u32>,
    pub(module) slot_of: Vector<u32>,
    pub(module) pref_tg: Vector<u32>,
    pub(module) pref_tgty: Vector<TypeId>,
    pub(module) pref_m: Vector<ModuleId>,
    pub(module) pref_at: Vector<u32>,
    pub(module) pref_n: Vector<u32>,
    pub(module) pref_key: Vector<u32>,
    pub(module) pref_ty: Vector<TypeId>,
    pub(module) pref_km: Vector<ModuleId>,
    pub(module) pref_by: Map<u64, u32>,
    pub(module) scoped: Vector<bool>,
    pub(module) scoped_in: Map<u32, u32>,
    pub(module) lazy: Vector<bool>,
    pub(module) dest_tmp: u32,
    pub(module) tracked: Vector<bool>,
    pub(module) is_mem: Vector<bool>,
    pub(module) cblocks: Vector<u64>,
    pub(module) cell_tmp: Vector<bool>,
    pub(module) ghost_tmp: Vector<bool>,
    pub(module) chain_end: Map<u32, u32>,
    pub(module) vec_elem_ref: Map<u32, bool>,
    pub(module) slice_elem_ref: Map<u32, bool>,
    pub(module) view_ub: Map<u32, u32>,
    pub(module) ep_ubs: Map<u32, Vector<u64>>,
    pub(module) ep_ub_meta: Map<u64, u32>,
    pub(module) chain_only: Vector<bool>,
    pub(module) copen: Vector<u64>,
    pub(module) conf_memo: Map<u64, u64>,
    pub(module) conf_one: Map<u64, bool>,
    pub(module) iface_extends: UnsafeCell<IfaceExtends>,
    pub(module) refine_subst: Vector<u64>,
    pub(module) refine_olds: Vector<u64>,
    pub(module) refine_args: Vector<u32>,
    pub(module) refine_ep: u32,
    pub(module) refine_spec: DefId,
    pub(module) refine_from_attr: bool,
    pub(module) havoc_idx: bool,
    pub(module) in_cong: bool,
    pub(module) vborrow: Map<u32, bool>,
    pub(module) in_vborrow: bool,
    pub(module) mem_list: Vector<u32>,
    pub(module) esc: Vector<u32>,
    pub(module) aesc: Vector<u32>,
    pub(module) views: Vector<u64>,
    pub(module) pend: Vector<u64>,
    pub(module) me: u32,
    pub(module) owner: DefId,
    pub(module) skip_recv: bool,
    pub(module) fn_dec: bool,
    pub(module) ptr_cast: bool,
    pub(module) mem: *const Vector<u32>,
    pub(module) site_of_chain: Vector<u32>,
    pub(module) chunk_of: Vector<u32>,
    pub(module) ueq_k: Vector<Num>,
    pub(module) ueq_u: Vector<u32>,
    pub(module) vptr_v: Map<u32, u32>,
    pub(module) vptr_k: Map<u32, u32>,
    pub(module) vptr_t: Map<u32, u64>,
    pub(module) slice_alias: Vector<u64>,
    pub(module) const_arr_def: Map<u32, u64>,
    pub(module) mask_bits: Map<u32, u64>,
    pub(module) simd_sym_elem: Map<u32, u64>,
    pub(module) site_of_pred: Vector<u32>,
    pub(module) ghost_fn: bool,
    pub(module) gblk: Vector<bool>,
    pub(module) sblk: Vector<bool>,
    pub(module) in_static: bool,
    pub(module) in_ghost: bool,
    pub(module) ghost_blk: bool,
    pub(module) closed_def: bool,
    pub(module) def_blocks: u32,
    pub(module) def_cut: bool,
    pub(module) def_walk: bool,
    pub(module) rd_conds: Vector<u32>,
    pub(module) def_wrote: bool,
    pub(module) call_wrote: bool,
    pub(module) last_wrote: bool,
    pub(module) last_walked: bool,
    pub(module) ptr_slice: Map<u32, u64>,
    pub(module) links: Vector<u64>,
    pub(module) eq_unf: bool,
    pub(module) byval: Vector<u32>,
    pub(module) def_out: u32,
    pub(module) out_param: u32,
    pub(module) def_bad: bool,
    pub(module) def_guard: bool,
    pub(module) call_outs: Vector<u64>,
    pub(module) call_outs_id: u32,
    pub(module) call_via: DefId,
    pub(module) call_via_binds: Vector<u64>,
    pub(module) call_seq: u32,
    pub(module) no_panic: bool,
    pub(module) own_chk: Vector<u32>,
    pub(module) globall: loader::LookupHit,
    pub(module) freel: loader::LookupHit,
    pub(module) alloc_of: Map<u32, u32>,
    pub(module) alloc_rec: Vector<u32>,
    pub(module) keep_own: bool,
    pub(module) inv_locs: Vector<u32>,
    pub(module) inv_dead: Vector<u32>,
    pub(module) p_entry: Vector<u64>,
    pub(module) hdr_none: Map<u32, Vector<u32>>,
    pub(module) inv_end: u32,
    pub(module) pan_cond: u32,
    pub(module) refine_pan: u32,
    pub(module) own_exp: Vector<bool>,
    pub(module) defs: Vector<u32>,
    pub(module) def_of: HybridU32Map,
    pub(module) def_dom: Map<u32, u32>,
    pub(module) call_bounds: Map<u32, (Num, Num)>,
    pub(module) call_dom: u32,
    pub(module) own_src: Map<u32, u64>,
    pub(module) own_srck: Map<u32, u32>,
    pub(module) unfold: u32,
    pub(module) qclo: Vector<QClo>,
    pub(module) qof: Map<u32, u32>,
    pub(module) qinst: Map<u64, u32>,
    pub(module) cell_free: Map<u64, u64>,
    pub(module) const_eval_cache: Map<u64, iri::IVal>,
    pub(module) cell_shallow: UnsafeCell<Map<u64, bool>>,
    pub(module) tw1: UnsafeCell<TermMark>,
    pub(module) tw2: UnsafeCell<TermMark>,
    pub(module) ps: UnsafeCell<ProverScratch>,
    pub(module) sorted_pc: Vector<u32>,
    pub(module) lf_gterms: Vector<u32>,
    pub(module) lf_eqs: HashU32U32,
    pub(module) lf_eq_fact: HashU32U32,
    pub(module) lf_cs: Vector<u32>,
    pub(module) s_sm: Vector<u32>,
    pub(module) s_sv: Vector<Num>,
    pub(module) s_lin: UnsafeCell<Vector<LinTerm>>,
    pub(module) s_lin_st: UnsafeCell<Vector<LinTerm>>,
    pub(module) s_mv: Map<u32, Num>,
    pub(module) s_decide_memo: Map<u32, u32>,
    pub(module) s_inst_vals: Vector<Num>,
    pub(module) fac_pool: Vector<u32>,
    pub(module) fac_spans: Vector<u64>,
    pub(module) sub_pool: Vector<Sub>,
    pub(module) path_pool: Vector<Path>,
    pub(module) has_seq_term: bool,
    pub(module) subs_pool: Vector<Vector<Sub>>,
    pub(module) u32_pool: Vector<Vector<u32>>,
    pub(module) u64_pool: Vector<Vector<u64>>,
    pub(module) sc_fseen: HashU64U32,
    pub(module) sc_seen: HashU64U32,
    pub(module) sc_proved: HashU64U32,
    pub(module) pp_known: HashU32Set,
    pub(module) pp_def_seen: HashU32Set,
    pub(module) pp_list: Vector<u32>,
    pub(module) op_cbound: HashU32U32,
    pub(module) op_cupper_ix: HashU32U32,
    pub(module) op_cupper_vals: Vector<Num>,
    pub(module) op_ceq_ix: HashU32U32,
    pub(module) op_ceq_vals: Vector<u32>,
    pub(module) op_peers_ix: HashU64U32,
    pub(module) op_peers_vals: Vector<u32>,
    pub(module) op_const_pool: Vector<Vector<(Num, u32)>>,
    pub(module) seqeqs: Vector<u32>,
    pub(module) pf: PathFacts,
    pub(module) lazy_spec: HashU32U32,
    pub(module) lazy_specs: Vector<LazySpec>,
    pub(module) lazy_args: Vector<u32>,
    pub(module) lazy_binds: Vector<u64>,
    pub(module) lazy_eager_n: u32,
    pub(module) eager_lazy: bool,
    pub(module) key_to_def: Map<u64, DefId>,
    pub(module) spec_tmpls: Map<u64, u32>,
    pub(module) spec_tmpl_rd: Map<u64, u64>,
    pub(module) spec_tmpl_list: Vector<SpecTmpl>,
    pub(module) tmpl_leaves: Vector<u64>,
    pub(module) tmpl_nodes: Vector<TmplNode>,
    pub(module) tmpl_args: Vector<u32>,
    pub(module) tmpl_reads: Vector<u64>,
    pub(module) pure_callee: Map<u64, PureCallee>,
    pub(module) pure_lemmas: Map<u64, u32>,
    pub(module) pure_lemma_rd: Map<u64, u64>,
    pub(module) pure_lemma_list: Vector<PureLemma>,
    pub(module) pure_lemma_ens: Vector<u32>,
    pub(module) gbits_buf: Vector<u64>,
    pub(module) sbits_buf: Vector<u64>,
    pub(module) ob_count: u32,
    pub(module) ens_memo_si: Vector<u32>,
    pub(module) ens_memo_f: Vector<u32>,
    pub(module) ens_memo_mem: Vector<u32>,
    pub(module) ens_memo_st: Vector<u32>,
    pub(module) ens_memo_args: Vector<u32>,
    pub(module) conv_out: Vector<LinTerm>,
    pub(module) conv_vis: Vector<u32>,
    pub(module) pure_body: bool,
    pub(module) pure_clean: bool,
    pub(module) wnf_memo: HashU32U32,
    pub(module) wnf_gen: u32,
    pub(module) conv_memo: HashU64U32,
    pub(module) conv_gen: u32,
    pub(module) lwnf_map: HashU32U32,
    pub(module) lwnf_gen: u32,
    pub(module) lwnf_k: Vector<Num>,
    pub(module) lwnf_st: Vector<u32>,
    pub(module) lwnf_len: Vector<u32>,
    pub(module) lwnf_pool: Vector<LinTerm>,
    pub(module) seqwit: Map<u32, u32>,
    pub(module) seq_inst: bool,
    pub(module) ends_memo: Map<u64, bool>,
    pub(module) ends_busy: Vector<u64>,
    pub(module) ends_open: bool,
    pub(module) ro_memo: Map<u64, bool>,
    pub(module) ro_busy: Vector<u64>,
    pub(module) ro_open: bool,
    pub(module) mp_memo: Map<u64, u32>,
    pub(module) mp_busy: Vector<u64>,
    pub(module) mp_open: bool,
    pub(module) mp_why: Vector<(ModuleId, tok::Span)>,
    pub(module) uw_memo: Map<u64, bool>,
    pub(module) uw_busy: Vector<u64>,
    pub(module) uw_open: bool,
    pub(module) sref: Vector<u32>,
    pub(module) inv_goal: bool,
    pub(module) noinv: bool,
    pub(module) vdef: Map<u32, u32>,
    pub(module) subst: Vector<u64>,
    pub(module) unfolding: Vector<u64>,
    pub(module) exact: Map<u32, u32>,
    pub(module) ret_ref: Map<u32, u32>,
    pub(module) qvalue: Map<u32, u32>,
    pub(module) qvalue_big: Map<u32, u32>,
    pub(module) key_base: Map<u64, u64>,
    pub(module) eta_src: Map<u32, u32>,
    pub(module) six: StatedIx,
    pub(module) kept_cache: UnsafeCell<Map<usize, Box<ir::CoreBody>>>,
    pub(module) kept_raw: UnsafeCell<Vector<u8>>,
    pub(module) parts: u32,
    pub(module) alias: Map<u32, u64>,
    pub(module) alias_pool: Vector<u32>,
    pub(module) spec_leaves: Map<u32, u64>,
    pub(module) spec_pool: Vector<u64>,
    pub(module) vleaf: Map<u32, u64>,
    pub(module) vleaf_pool: Vector<u64>,
    pub(module) seqw: Map<u32, u32>,
    pub(module) seqt: Map<u32, u64>,
    pub(module) ref_place: Map<u32, u64>,
    pub(module) ref_locals: Vector<u64>,
    pub(module) ro_ref: Map<u32, u64>,
    pub(module) ro_own_at: Map<u32, u32>,
    pub(module) ro_own_par: Vector<u32>,
    pub(module) ro_own_key: Vector<u32>,
    pub(module) ro_own_idx: Vector<u32>,
    pub(module) ref_reading: Vector<u32>,
    pub(module) clause_cb: *const ir::CoreBody,
    pub(module) dlen_on: bool,
    pub(module) dhas_wait: Vector<u32>,
    pub(module) dhas_wty: Vector<u64>,
    pub(module) deq_wait: Vector<u32>,
    pub(module) deq_wty: Vector<u64>,
    pub(module) dictw: Map<u32, u64>,
    pub(module) dictk: Map<u32, u64>,
    pub(module) dictm: i32,
    pub(module) dictd: NodeId,
    pub(module) deciding: bool,
    pub(module) fixing: bool,
    pub(module) pdef: Vector<u64>,
    pub(module) pdef_esc: u64,
    pub(module) mi_dirty: Vector<u32>,
    pub(module) mi_fresh: Vector<u32>,
    pub(module) mi_wrote: Vector<u32>,
    pub(module) wpc: *mut Vector<u32>,
    pub(module) omi: Map<u64, bool>,
    pub(module) omi_done: bool,
    pub(module) omi_on: bool,
    pub(module) omi_lend: bool,
    pub(module) cur_q: u64,
    pub(module) atom_q: Map<u32, u64>,
    pub(module) cur_ci: u32,
    pub(module) atom_ci: Map<u32, u32>,
    pub(module) atom_in: Map<u64, bool>,
    pub(module) qap_of: Map<u32, u32>,
    pub(module) asm_ci: Vector<u32>,
    pub(module) asm_src: Map<u32, u64>,
    pub(module) qinst_e: Map<u64, u32>,
    pub(module) qrem_done: Map<u64, u64>,
    pub(module) qsame: Map<u64, bool>,
    pub(module) qcover: Map<u64, bool>,
    pub(module) quiet: bool,
    pub(module) qap_done: Map<u64, bool>,
    pub(module) gift: Map<u32, bool>,
    pub(module) no_inst: bool,
    pub(module) uw_pre: Vector<u32>,
    pub(module) uw_reach: u64,
    pub(module) uw_far: u64,
    pub(module) uw_took: bool,
    pub(module) ev_spare: u64,
    pub(module) drv: Vector<u64>,
    pub(module) hg_qs: Vector<u32>,
    pub(module) hg_cut: bool,
    pub(module) gift_pc: Vector<u32>,
    pub(module) wsp: tok::Span,
    pub(module) mi_next: MiWrite,
    // Linear ownership version chain: BASE (unknown), REMOVE (`ov_prev` minus taken blocks),
    // ADD (`ov_prev` plus gifted blocks; `ov_psn == NONE` while collecting a call's clauses).
    pub(module) ov: u32,
    pub(module) ov_col: u32,
    pub(module) ov_seen: Vector<u32>,
    pub(module) ov_kind: Vector<u8>,
    pub(module) ov_prev: Vector<u32>,
    pub(module) ov_pst: Vector<u32>,
    pub(module) ov_psn: Vector<u32>,
    pub(module) ov_ps: Vector<u32>,
    pub(module) held_p: Map<u32, u64>,
    pub(module) held_k: Map<u32, u64>,
    pub(module) ov_pre: u32,
    pub(module) recv_pre: u32,
    pub(module) recv_pre_inv: u32,
    pub(module) ov_terms: Map<u64, u32>,
    pub(module) ov_later: Map<u64, Vector<u64>>,
    pub(module) ov_fr: Map<u32, u64>,
    pub(module) fr_depth: u32,
    pub(module) held_depth: u32,
    pub(module) inv_split: u32,
    pub(module) ptr_apart: Map<u32, Vector<u32>>,
    pub(module) held_by_ptr: Map<u32, Vector<u32>>,
    pub(module) held_all: Vector<u32>,
    pub(module) claims_span: Map<u32, u64>,
    pub(module) claims_pool: Vector<u32>,
    pub(module) ov_take: Vector<u32>,
    pub(module) ov_take_ex: Vector<u32>,
    pub(module) own_alloc: u64,
    pub(module) ov_src: u32,
    pub(module) src_tab: Map<u32, Vector<u32>>,
    pub(module) src_lent: Map<u32, Vector<u32>>,
    pub(module) tk_atoms: Vector<u32>,
    pub(module) tk_src: Vector<u32>,
    pub(module) owns_d: Map<u64, bool>,
    pub(module) owns_m: Map<u64, u8>, // 1 no, 2 yes, 3 in progress
    pub(module) raw_m: Map<u64, u8>, // 1 no, 2 yes, 3 in progress
    pub(module) ent_ref: Vector<u32>,
    pub(module) st_inv: Map<u32, u64>,
    pub(module) st_decl: Map<u32, NodeId>,
    pub(module) st_err: Vector<u32>,
    pub(module) st_list: Vector<u32>,
    pub(module) has_st_inv: bool,
    pub(module) mi_lds: Vector<u32>,
    pub(module) mi_fwd: Map<u32, u32>,
    pub(module) fw_ep: Map<u32, Vector<u64>>,
    pub(module) ld_at: Map<u64, Vector<u64>>,
    pub(module) fw_ty: Map<u32, u64>,
    pub(module) fw_prev: Map<u32, u32>,
    pub(module) wr_ep: Map<u32, u32>,
    pub(module) wr_prev: Vector<u32>,
    pub(module) wr_ptr: Vector<u32>,
    pub(module) wr_size: Vector<u32>,
    pub(module) wr_ov: Vector<u32>,
    pub(module) wr_ghost: Vector<bool>,
    pub(module) wr_tk: Vector<u64>,
    pub(module) wr_loc: Vector<bool>,
    pub(module) sep_done: Map<u32, u32>,
    pub(module) sep_depth: u32,
    pub(module) al_ep: Map<u32, u32>,
    pub(module) al_prev: Vector<u32>,
    pub(module) al_ov: Vector<u32>,
    pub(module) al_kind: Vector<u64>,
    pub(module) al_take: Vector<u32>,
    pub(module) al_free: Vector<bool>,
    pub(module) al_rm: Vector<u32>,
    pub(module) al_pend: u32,
    pub(module) ci_cl: Map<u32, bool>,
    pub(module) al_pend_ov: u32,
    pub(module) al_done: Map<u32, u32>,
    pub(module) ma_base: Map<u32, u64>,
    pub(module) ma_ty: Map<u32, u32>,
    pub(module) ma_res: Map<u32, u32>,
    pub(module) ma_sub: Map<u32, Vector<u64>>,
    pub(module) mi_sub: Vector<u64>,
    pub(module) mi_sub_on: bool,
    pub(module) mi_ghost: bool,
    pub(module) hg_exact: bool,
    pub(module) pb_memo: Map<u64, u8>,
    pub(module) lk_memo: Map<u64, u64>,
    pub(module) sdef: Map<u64, u32>,
    pub(module) seqm: i32,
    pub(module) trigm: i32,
    pub(module) trigd: NodeId,
    pub(module) utrig: Vector<u32>,
    pub(module) utrig_on: bool,
    pub(module) inst_on: bool,
    pub(module) inst_specd: Vector<u32>,
    pub(module) seqd: NodeId,
    pub(module) secm: i32,
    pub(module) secd: NodeId,
    pub(module) vecl: loader::LookupHit,
    pub(module) strl: loader::LookupHit,
    pub(module) smut: loader::LookupHit,
    pub(module) strv: loader::LookupHit,
    pub(module) arrl: loader::LookupHit,
    pub(module) chain_ovf: u8,
    pub(module) chain_depth: u32,
    pub(module) exact_body: bool,
    pub(module) ovf: u8,
    pub(module) steps: u32,
    pub(module) over: bool,
    pub(module) ob_sp: tok::Span,
    pub(module) ob_msg_ptr: *const u8,
    pub(module) ob_msg_len: usize,
    pub(module) ob_proved: bool,
    pub(module) over_at: String,
    // Exact walks pop LIFO; merged walks use `work_q` keyed by `(!rpo << 32) | (seq20 << 12) | slot`
    // so every predecessor reaches a join block before the join is walked.
    pub(module) work: Vector<Path>,
    pub(module) work_q: hp::BinaryHeap<u64>,
    pub(module) work_free: Vector<u32>,
    pub(module) work_at: Map<u32, u32>,
    pub(module) work_n: u32,
    pub(module) work_seq: u32,
    pub(module) merging: bool,
    pub(module) walk_cap: u32,
    pub(module) walk_steps: u32,
    pub(module) ev: Eval,
    pub(module) vname: Map<u32, u32>,
    pub(module) cost_on: bool,
    pub(module) costs: Vector<u32>,
    pub(module) spent: u64,
    pub(module) hints: Vector<loader::ProofHint>,
    pub(module) cap: u64,
    pub(module) budget: u32,
    pub(module) live: u64,
    pub(module) spare_frame: bool,
    pub(module) pvars: Map<u64, u32>,
    pub(module) chk_ok: Map<u32, bool>,
    pub(module) chk_dead: Map<u32, bool>,
    pub(module) sw_seen: Set<u32>,
    pub(module) sw_live: Set<u32>,
    pub(module) after_req_blk: u32,
    pub(module) facts_on: bool,
    pub(module) bin_facts: bool,
    pub(module) facts_only: bool,
    pub(module) fact_steps: u32,
    pub(module) facts: Vector<u64>,
    pub(module) refining: bool,
    pub(module) refine_all: bool,
    pub(module) own_iface: u64, // `module << 32 | node` for an interface default body, `u64::MAX` otherwise
    pub(module) refine: *const ir::CoreBody,
    pub(module) sh: *const Shared,
    pub(module) st_lit: HashU32U32,
    pub(module) st_whole: HashU32U32,
    pub(module) st_arg_of: HashU32U32,
    pub(module) st_varg0: HashU32U32,
    pub(module) st_bad_el: Vector<bool>,
    pub(module) st_bad: Vector<bool>,
}

// Read-only package context shared across parallel worker threads in `check_kept`.
pub(module) struct Shared {
    pub(module) shells: Vector<ir::CoreBody>,
    pub(module) shell_ix: Map<u64, u32>,
    pub(module) scc: Vector<u32>,
    pub(module) impure: Map<u64, bool>,
    pub(module) deps: Map<u64, Vector<u64>>,
    pub(module) omi: *const Map<u64, bool>,
    pub(module) caps: *const cap::CaptureStore,
    pub(module) iface_extends: *const Map<u64, Vector<u64>>,
    pub(module) bits_pool: BitsPool,
}

pub(module) const OB_ENSURES: u64 = 1;
pub(module) const OB_INV_START: u64 = 2;
pub(module) const OB_INV_STEP: u64 = 3;
pub(module) const OB_REQUIRES: u64 = 4;
pub(module) const OB_DECREASES: u64 = 5;
pub(module) const OB_OVERFLOW: u64 = 6;
pub(module) const FZ_FROZEN: u8 = 0;
pub(module) const FZ_NO_BORROW: u8 = 1;
pub(module) const FZ_SPEC_ARG: u8 = 2;
pub(module) const FZ_GHOST_ARG: u8 = 3;
const OB_BUDGET: u64 = 7;
pub(module) const OB_REFINE: u64 = 8;
pub(module) const OB_EVAL: u64 = 9;
pub(module) const OB_GHOST: u64 = 10;
pub(module) const OB_PATTERN: u64 = 11;
pub(module) const OB_PANIC: u64 = 12;
pub(module) const OB_TYPE_INV: u64 = 13;
pub(module) const OB_BLOCK: u64 = 14;
pub(module) const OB_COUNTER: u64 = 15;

pub(module) const INV_SUB_SHIFT: u64 = 50;
pub(module) const INV_SUB_RET_LOCAL: u64 = 1;
pub(module) const INV_SUB_CALL_ARG: u64 = 2;
pub(module) const INV_SUB_CALL_UNWIND: u64 = 3;
pub(module) const INV_SUB_RET_SLOT: u64 = 4;
pub(module) const INV_SUB_DROP_VAL: u64 = 5;
pub(module) const INV_SUB_ASSERT_UNWIND: u64 = 6;
pub(module) const INV_SUB_STMT_UNWIND: u64 = 7;
pub(module) const INV_SUB_DROP_UNWIND: u64 = 8;
pub(module) const INV_SUB_LOOP_BACK: u64 = 9;
pub(module) const INV_SUB_RET_APART: u64 = 10;
pub(module) const INV_SUB_LAUNDER_STATIC: u64 = 11;
pub(module) const INV_SUB_LAUNDER_MEM: u64 = 12;
pub(module) const INV_SUB_LAUNDER_RET: u64 = 13;
pub(module) const INV_SUB_LAUNDER_CALL: u64 = 14;
pub(module) const INV_SUB_QCLAIMS_APART: u64 = 15;
pub(module) const INV_SUB_LENT_TAKE: u64 = 16;
pub(module) const INV_SUB_OMI_READ: u64 = 17;
pub(module) const INV_SUB_MI_STATIC: u64 = 18;
pub(module) const INV_SUB_MI_STRUCT: u64 = 19;
pub(module) const INV_SUB_STATIC_WRITE: u64 = 20;
pub(module) const INV_SUB_STATIC_REF: u64 = 21;
pub(module) const INV_SUB_OMI_WRITE: u64 = 22;
pub(module) const INV_SUB_OMI_BORROW: u64 = 23;
pub(module) const INV_SUB_SAFEPOINT_UNWIND: u64 = 24;
pub(module) const INV_SUB_FOREIGN_WRITE: u64 = 25;
pub(module) const INV_SUB_CMP_PURE: u64 = 26;
pub(module) const INV_SUB_LOOP_RECV_BACK: u64 = 27;
pub(module) const INV_SUB_LOOP_RECV_START: u64 = 28;
pub(module) const INV_SUB_LOOP_HDR_NONE: u64 = 29;
pub(module) const INV_SUB_OMI_CALL_ARG: u64 = 30;

const SEQ_TAG_SHIFT: usize = 72;
pub(module) const GHOST_KEY_SHIFT: usize = 40;
pub(module) const OWN_KEY_SHIFT: usize = 41;

pub(module) const CS_PLAIN: u8 = 0;
pub(module) const CS_ADD: u8 = 1;
pub(module) const CS_SUB: u8 = 2;
pub(module) const CS_CAS: u8 = 3;
pub(module) const CS_STORE: u8 = 4;
pub(module) const CS_INIT: u8 = 5;

pub(module) const LOCK_UNIT: u32 = 64;
pub(module) const PI_NONE: u8 = 0;
pub(module) const PI_OWNED: u8 = 1;
pub(module) const PI_MEM: u8 = 2;
pub(module) const ARR_OF_KEY: u64 = 0x6172726F66000000;
pub(module) const ARR_REP_KEY: u64 = 0x6172727270000000;
pub(module) const SIMD_SYM_BASE: u64 = 0x73696D64_0000_0000;
pub(module) const SIMD_SYM_MASK: u64 = 0xFFFF_FFFF_0000_0000;
pub(module) const SIMD_BYTE_KEY: u64 = 0x73696D62_79746500;
pub(module) const SS_IOTA: u64 = 1;
pub(module) const SS_FNEG: u64 = 2;
pub(module) const SS_FABS: u64 = 3;
pub(module) const SS_FSQRT: u64 = 4;
pub(module) const SS_FRINT: u64 = 5;
pub(module) const SS_FCLASS: u64 = 6;
pub(module) const SS_FBIN: u64 = 7;
pub(module) const SS_FCOPYSIGN: u64 = 8;
pub(module) const SS_FMINMAX: u64 = 9;
pub(module) const SS_FFMA: u64 = 10;
pub(module) const SS_CHOOSE: u64 = 11;
pub(module) const SS_MNOT: u64 = 12;
pub(module) const SS_MBIN: u64 = 13;
pub(module) const SS_MFROM_BITS: u64 = 14;
pub(module) const SS_ICMP: u64 = 15;
pub(module) const SS_IMINMAX: u64 = 16;
pub(module) const SS_IBNOT: u64 = 17;
pub(module) const SS_IBIT: u64 = 18;
pub(module) const SS_IWRAP_BIN: u64 = 19;
pub(module) const SS_IWRAP_NEG: u64 = 20;
pub(module) const SS_BITCAST_EQ: u64 = 21;
pub(module) const SS_LOAD: u64 = 22;
pub(module) const SS_CAST: u64 = 23;
pub(module) const SS_GICMP: u64 = 24;
pub(module) const SS_GIMINMAX: u64 = 25;
pub(module) const RK_NONE: u8 = 0;
pub(module) const RK_SLICE: u8 = 1;
pub(module) const RK_SLICE_MUT: u8 = 2;
pub(module) const RK_STR: u8 = 3;
pub(module) const AK_NONE: u32 = 0;
pub(module) const AK_ALLOC: u32 = 1;
pub(module) const AK_REALLOC: u32 = 2;
pub(module) const AK_DEALLOC: u32 = 3;
pub(module) const UNFOLD_MAX: u32 = 64;
pub(module) const MA_NONE: u64 = 0;
pub(module) const MA_PLACE: u64 = 1;
pub(module) const MA_SLOT: u64 = 2;
pub(module) const MA_UNKNOWN: u64 = 3 << 32;
pub(module) const FP_KEY: u64 = 0x5F50_0000_0000_0001;
pub(module) const OUT_KEY: u64 = 0x6F75740000000000;

pub(module) const DEF_BLOCKS: u32 = 2048;
pub(module) const KNOWN_DEPTH: u32 = 8;
pub(module) const NEST_MAX: u32 = 8;

extend Prover {
    @always_inline
    pub(module) const fn tflag(self: &Self, t: u32, bit: u32) bool {
        let i = t as usize;
        return i < self.term_flags.len() && (self.term_flags[i] & bit) != 0;
    }

    @always_inline
    pub(module) fn tflag_set(self: &mut Self, t: u32, bit: u32) {
        if unlikely(t == NONE) {
            return;
        }
        let i = t as usize;
        if unlikely(i >= self.term_flags.len()) {
            let nl = (i + 1).max(self.term_flags.len() * 2).max(64);
            self.term_flags.resize_default(nl);
        }
        self.term_flags.set(i, self.term_flags[i] | bit);
    }

    @always_inline
    pub(module) const fn tflag_clear(self: &mut Self, t: u32, bit: u32) {
        let i = t as usize;
        if i < self.term_flags.len() {
            self.term_flags.set(i, self.term_flags[i] & ~bit);
        }
    }

    // Initializes a fresh per-worker `Prover` instance (untrusted VC generator; all solver proofs are
    // checked by TCB `kernel.spc`): resolves well-known stdlib spec/allocator/SIMD/float `DefId`s once
    // and pre-allocates empty per-module diagnostic sinks and reusable scratch tables.
    pub(module) fn new(p: &loader::Package, keep: &irl::Keep, slice: loader::LookupHit) Prover {
        let mut errs = Vector::<diag::Errors>::with_capacity(p.modules.len());
        for _m in 0..p.modules.len() {
            errs.push(diag::Errors::new());
        }
        let dictm = p.find("std::spec::dict");
        let seqm = p.find("std::spec::seq");
        let trigm = p.find("std::spec::quant");
        let secm = p.find("std::crypto::secret");
        return Prover {
            p: p,
            keep: keep,
            slice: slice,
            wuint: p.prelude_lookup("UInt", true),
            wint: p.prelude_lookup("Int", true),
            wcore: p.prelude_lookup("UnsafeCell", true),
            wflt: p.prelude_lookup("Float", true),
            const_subst: Vector::<u64>::new(),
            soft_rank_cap: 0,
            soft_check_k: 0,
            soft_model: NONE,
            soft_model_w: 0,
            soft_model_fd: 0,
            soft_splits: Vector::<u64>::new(),
            soft_exact: false,
            soft_inst_tag: 0,
            walloc: p.prelude_lookup("Allocator", true),
            weq: p.prelude_lookup("Eq", true),
            word: p.prelude_lookup("Ord", true),
            whash: p.prelude_lookup("Hash", true),
            reveal: Vector::<u64>::new(),
            wbhash: p.prelude_lookup("BuildHasher", true),
            wmask: p.prelude_lookup("Mask", true),
            wsimd: p.prelude_lookup("Simd", true),
            wsimdi: p.prelude_lookup("SimdInt", true),
            wsimde: p.prelude_lookup("SimdElement", true),
            wsimdf: p.prelude_lookup("SimdFloat", true),
            wrequiv: p.prelude_lookup("reflect_equiv", false),
            wrless: p.prelude_lookup("reflect_less", false),
            wbless: p.prelude_lookup("bytes_less", false),
            wckeep: p.prelude_lookup("clone_keeps", false),
            wcfree: p.prelude_lookup("cell_free", false),
            wclone: p.prelude_lookup("Clone", true),
            wdefault: p.prelude_lookup("Default", true),
            wrclone: p.prelude_lookup("reflect_clone", false),
            eq_assumed: Vector::<u64>::new(),
            cf_assumed: Vector::<u64>::new(),
            cf_denied: Vector::<u64>::new(),
            clone_self: 0,
            clone_pre: NONE,
            site_kind: u32::MAX,
            fp_memo: Map::<u64, u64>::new(),
            fp_tmp: Map::<u64, u64>::new(),
            ao_memo: Map::<u64, u32>::new(),
            ao_tmp: Map::<u64, u32>::new(),
            mp_tmp: Map::<u64, u32>::new(),
            fp_busy: Vector::<u64>::new(),
            ao_busy: Vector::<u64>::new(),
            ao_open: false,
            fp_cut: false,
            fp_guess: Vector::<bool>::new(),
            fp_rests: Vector::<bool>::new(),
            fp_cyc: Vector::<bool>::new(),
            fp_par: Vector::<u32>::new(),
            fp_at: Vector::<u32>::new(),
            fp_n: Vector::<u32>::new(),
            fp_steps: Vector::<u32>::new(),
            fp_vty: Vector::<u64>::new(),
            fp_vbind: Vector::<Vector<u64>>::new(),
            fr_fk: Vector::<u64>::new(),
            fr_ok: Vector::<bool>::new(),
            rp_memo: Map::<u64, u32>::new(),
            dp_memo: Map::<u64, u64>::new(),
            fr_of: Map::<u32, u32>::new(),
            fr_old: Vector::<u32>::new(),
            fr_ov: Vector::<u32>::new(),
            fr_at: Vector::<u32>::new(),
            fr_n: Vector::<u32>::new(),
            fr_static: Vector::<bool>::new(),
            fr_base: Vector::<u32>::new(),
            fr_key: Vector::<u32>::new(),
            fr_ty: Vector::<u64>::new(),
            fp_col: false,
            fp_bad: false,
            fp_ep: NONE,
            fp_pc: null,
            fp_buf: Vector::<u64>::new(),
            fp_of: Map::<u32, Vector<u64>>::new(),
            ep_seen: Map::<u64, u32>::new(),
            ep_fn: Map::<u64, bool>::new(),
            wreq: p.prelude_lookup("reflect_any_eq", false),
            wrcmp: p.prelude_lookup("reflect_any_cmp", false),
            wrhash: p.prelude_lookup("reflect_any_hash_into", false),
            wshare: p.prelude_lookup("rc_share", false),
            wunits: p.prelude_lookup("rc_units", false),
            wpre: p.prelude_lookup("pre_of", false),
            wpre_any: p.prelude_lookup("pre_any", false),
            line_mod: NONE,
            tm: Terms::new(),
            sv: Solver::new(),
            fx: fx::Facts::new(false),
            pw: lay::target_for(p.arch).ptr as u16 * 8,
            big: p.bc_value(BC_ENDIAN) == 1,
            lsv: lay::Svc::new(p),
            errs: errs,
            rd: UnsafeCell::<Vector<u64>>::new(Vector::<u64>::new()),
            rd_seen: UnsafeCell::<HashU64U32>::new(HashU64U32::new()),
            cell_shallow: UnsafeCell::<Map<u64, bool>>::new(Map::<u64, bool>::new()),
            iface_extends: UnsafeCell::<IfaceExtends>::new(
                IfaceExtends { built: false, by_iface: Map::<u64, Vector<u64>>::new() },
            ),
            tw1: UnsafeCell::<TermMark>::new(TermMark::new()),
            tw2: UnsafeCell::<TermMark>::new(TermMark::new()),
            ps: UnsafeCell::<ProverScratch>::new(ProverScratch::new()),
            s_lin: UnsafeCell::<Vector<LinTerm>>::new(Vector::<LinTerm>::new()),
            s_lin_st: UnsafeCell::<Vector<LinTerm>>::new(Vector::<LinTerm>::new()),
            s_mv: Map::<u32, Num>::new(),
            s_decide_memo: Map::<u32, u32>::new(),
            s_inst_vals: Vector::<Num>::new(),
            sc_fseen: HashU64U32::new(),
            sc_seen: HashU64U32::new(),
            sc_proved: HashU64U32::new(),
            lf_eqs: HashU32U32::new(),
            lf_eq_fact: HashU32U32::new(),
            pp_known: HashU32Set::new(),
            pp_def_seen: HashU32Set::new(),
            pp_list: Vector::<u32>::new(),
            op_cbound: HashU32U32::new(),
            op_cupper_ix: HashU32U32::new(),
            op_cupper_vals: Vector::<Num>::new(),
            op_ceq_ix: HashU32U32::new(),
            op_ceq_vals: Vector::<u32>::new(),
            op_peers_ix: HashU64U32::new(),
            op_peers_vals: Vector::<u32>::new(),
            op_const_pool: Vector::<Vector<(Num, u32)>>::new(),
            pf: PathFacts::new(),
            lazy_spec: HashU32U32::new(),
            lazy_specs: Vector::<LazySpec>::new(),
            lazy_args: Vector::<u32>::new(),
            lazy_binds: Vector::<u64>::new(),
            lazy_eager_n: 0,
            eager_lazy: false,
            key_to_def: Map::<u64, DefId>::new(),
            spec_tmpls: Map::<u64, u32>::new(),
            spec_tmpl_rd: Map::<u64, u64>::new(),
            spec_tmpl_list: Vector::<SpecTmpl>::new(),
            tmpl_leaves: Vector::<u64>::new(),
            tmpl_nodes: Vector::<TmplNode>::new(),
            tmpl_args: Vector::<u32>::new(),
            tmpl_reads: Vector::<u64>::new(),
            pure_callee: Map::<u64, PureCallee>::new(),
            pure_lemmas: Map::<u64, u32>::new(),
            pure_lemma_rd: Map::<u64, u64>::new(),
            pure_lemma_list: Vector::<PureLemma>::new(),
            pure_lemma_ens: Vector::<u32>::new(),
            gbits_buf: Vector::<u64>::new(),
            sbits_buf: Vector::<u64>::new(),
            ob_count: 0,
            ens_memo_si: Vector::<u32>::new(),
            ens_memo_f: Vector::<u32>::new(),
            ens_memo_mem: Vector::<u32>::new(),
            ens_memo_st: Vector::<u32>::new(),
            ens_memo_args: Vector::<u32>::new(),
            conv_out: Vector::<LinTerm>::new(),
            conv_vis: Vector::<u32>::new(),
            pure_body: false,
            pure_clean: false,
            wnf_memo: HashU32U32::new(),
            wnf_gen: 0,
            conv_memo: HashU64U32::new(),
            conv_gen: 0,
            lwnf_map: HashU32U32::new(),
            lwnf_gen: 0,
            lwnf_k: Vector::<Num>::new(),
            lwnf_st: Vector::<u32>::new(),
            lwnf_len: Vector::<u32>::new(),
            lwnf_pool: Vector::<LinTerm>::new(),
            dest_tmp: NONE,
            me: NONE,
            owner: DefId { module: 0, node: NODE_NONE },
            globall: p.prelude_lookup("Global", true),
            freel: p.prelude_lookup("Free", true),
            inv_end: NONE,
            pan_cond: NONE,
            refine_pan: NONE,
            refine_ep: NONE,
            refine_spec: DefId { module: 0, node: NODE_NONE },
            def_out: NONE,
            out_param: NONE,
            call_wrote: true,
            call_via: DefId { module: 0, node: NODE_NONE },
            call_bounds: Map::<u32, (Num, Num)>::new(),
            call_dom: NONE,
            cur_ci: NONE,
            al_pend: NONE,
            al_pend_ov: NONE,
            dictm: dictm,
            dictd: if dictm >= 0 {
                p.lookup(loader::FROM_ANY, dictm as ModuleId, "Dict", true)
            } else {
                NODE_NONE
            },
            uw_far: u64::MAX,
            own_iface: u64::MAX,
            wsp: tok::Span { start: 0, end: 0 },
            ov_col: NONE,
            recv_pre: NONE,
            recv_pre_inv: NONE,
            seqm: seqm,
            trigm: trigm,
            trigd: if trigm >= 0 {
                p.lookup(loader::FROM_ANY, trigm as ModuleId, "trigger", false)
            } else {
                NODE_NONE
            },
            seqd: if seqm >= 0 {
                p.lookup(loader::FROM_ANY, seqm as ModuleId, "Seq", true)
            } else {
                NODE_NONE
            },
            secm: secm,
            secd: if secm >= 0 {
                p.lookup(loader::FROM_ANY, secm as ModuleId, "Secret", true)
            } else {
                NODE_NONE
            },
            vecl: p.prelude_lookup("Vector", true),
            strl: p.prelude_lookup("String", true),
            smut: p.prelude_lookup("SliceMut", true),
            strv: p.prelude_lookup("str", true),
            arrl: p.prelude_lookup("Array", true),
            chain_ovf: OVF_PROVE,
            ovf: OVF_KEEP,
            work_q: hp::BinaryHeap::<u64>::new(),
            walk_cap: FACTS_WALK,
            ev: Eval::new(),
            cost_on: p.lint_proofs,
            cap: p.proof_cap,
            budget: STEP_BUDGET,
            def_of: HybridU32Map::new(),
            st_lit: HashU32U32::new(),
            st_whole: HashU32U32::new(),
            st_arg_of: HashU32U32::new(),
            st_varg0: HashU32U32::new(),
            six: StatedIx::new(),
            kept_cache: UnsafeCell::<Map<usize, Box<ir::CoreBody>>>::new(Map::<usize, Box<ir::CoreBody>>::new()),
            kept_raw: UnsafeCell::<Vector<u8>>::new(Vector::<u8>::new()),
        };
    }

    @always_inline
    pub(module) const fn pkg(self: &Self) &'static loader::Package {
        return unsafe &*self.p;
    }

    @always_inline
    pub(module) const fn ast_of(self: &Self, m: ModuleId) &'static Ast {
        return self.pkg().module_syntax(m);
    }

    @always_inline
    pub(module) const fn keep_ref(self: &Self) &'static irl::Keep {
        return unsafe &*self.keep;
    }

    @always_inline
    pub(module) const fn body_ref(self: &Self) &'static ir::CoreBody {
        return unsafe &*self.b;
    }

    @always_inline
    pub(module) const fn wpc_ref(self: &Self) &'static Vector<u32> {
        return unsafe &*self.wpc;
    }

    @always_inline
    pub(module) const fn mem_ref(self: &Self) &'static Vector<u32> {
        return unsafe &*self.mem;
    }

    @always_inline
    pub(module) const fn refine_ref(self: &Self) &'static ir::CoreBody {
        return unsafe &*self.refine;
    }

    pub(module) fn kept_idx(self: &Self, k: usize) &'static ir::CoreBody {
        let kp = self.keep_ref();
        let kb = kp.kept.at(k);
        if kb.is_unpacked() {
            return unsafe &*(kb.unpacked_ref() as *const ir::CoreBody);
        }
        let kc = unsafe &mut *self.kept_cache.get();
        return switch kc.entry(k) {
            Occupied(o) => unsafe &*(o.get().deref() as *const ir::CoreBody),
            Vacant(v) => {
                let raw = unsafe &mut *self.kept_raw.get();
                let mut bx = Box::new(ir::CoreBody::new(kb.owner, kb.module));
                let ok = kb.unpack_into(kp.spill_ptr(), raw, bx.deref_mut());
                assert(ok, "Prover::kept_idx unpack failed");
                let p = bx.deref() as *const ir::CoreBody;
                let _ = v.insert(bx);
                unsafe &*p
            },
        };
    }

    pub(module) fn kept(self: &Self, d: DefId) Option<&'static ir::CoreBody> {
        self.note_read(d);
        let k = self.keep_ref();
        return switch k.ix.get(&skey_mix(0, d.module as u64 << 32 | d.node as u64)) {
            Some(v) => Some(self.kept_idx((*v) as usize)),
            None => None,
        };
    }

    pub(module) fn enum_explicit_cached(self: &Self, dm: ModuleId, dn: NodeId) bool {
        let ck = dm as u64 << 32 | dn as u64;
        let ps = unsafe &mut *self.ps.get();
        if let Some(v) = ps.enum_explicit_cache.get(&ck) {
            return *v != 0;
        }
        let res = self.ast_of(dm).enum_explicit(dn);
        ps.enum_explicit_cache.insert(ck, res as u32);
        return res;
    }

    pub(module) fn has_clause(self: &Self, d: DefId, kind: u32) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || d.module as usize >= self.pkg().modules.len() || !self.pkg().modules.at(
            d.module as usize,
        ).has_ast {
            return false;
        }
        if likely(kind < 32) {
            let ck = d.module as u64 << 32 | d.node as u64;
            let ps = unsafe &mut *self.ps.get();
            if let Some(m) = ps.clause_cache.get(&ck) {
                return (*m >> kind & 1u32) != 0;
            }
            let a = self.ast_of(d.module);
            let (cs, ce) = a.contracts_of(d.node);
            let mut mask: u32 = 0;
            for j in cs..ce {
                let k = a.contracts.at(j as usize).kind;
                if k < 32 {
                    mask |= 1u32 << k;
                }
            }
            ps.clause_cache.insert(ck, mask);
            return (mask >> kind & 1u32) != 0;
        }
        let a = self.ast_of(d.module);
        let (cs, ce) = a.contracts_of(d.node);
        for j in cs..ce {
            if a.contracts.at(j as usize).kind == kind {
                return true;
            }
        }
        return false;
    }

    pub(module) fn note_read(self: &Self, d: DefId) {
        if !self.rd_on {
            return;
        }
        let mut node = d.node;
        if (d.node & NODE_BODY) != 0 {
            node = NODE_NONE;
        } else if d.module as usize < self.pkg().modules.len() && self.pkg().modules.at(d.module as usize).has_ast {
            let a = self.ast_of(d.module);
            if a.past_decls(d.node) && a.valid(d.node) && a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
                node = NODE_NONE;
            }
        }
        let k = d.module as u64 << 32 | node as u64;
        if unsafe (*self.rd_seen.get()).insert_if_new(k, 1) {
            unsafe (*self.rd.get()).push(k);
        }
    }

    fn note_read_key(self: &Self, k: u64) {
        if !self.rd_on {
            return;
        }
        if unsafe (*self.rd_seen.get()).insert_if_new(k, 1) {
            unsafe (*self.rd.get()).push(k);
        }
    }

    pub(module) fn replay_tmpl_reads(self: &Self, span: u64) {
        if !self.rd_on || span == 0 {
            return;
        }
        let st = (span >> 32) as usize;
        let len = (span & 0xFFFFFFFFu64) as usize;
        for i in st..st + len {
            self.note_read_key(self.tmpl_reads[i]);
        }
    }

    // Isolate read tracking and body-scoped memos while compiling a persistent per-worker cache
    // entry so its captured dependency set is independent of earlier jobs on the same worker.
    pub(module) fn cap_reads_begin(self: &mut Self) (
        Vector<u64>,
        HashU64U32,
        Map<u64, bool>,
        Map<u64, u8>,
        Map<u64, u8>
    ) {
        let rd = replace(self.rd.get_mut(), Vector::<u64>::new());
        let seen = replace(self.rd_seen.get_mut(), HashU64U32::new());
        let em = replace(&mut self.ends_memo, Map::<u64, bool>::new());
        let om = replace(&mut self.owns_m, Map::<u64, u8>::new());
        let rm = replace(&mut self.raw_m, Map::<u64, u8>::new());
        return (rd, seen, em, om, rm);
    }

    pub(module) fn cap_reads_end(
        self: &mut Self,
        saved: (Vector<u64>, HashU64U32, Map<u64, bool>, Map<u64, u8>, Map<u64, u8>),
    ) u64 {
        let (rd, seen, em, om, rm) = saved;
        let cap = replace(self.rd.get_mut(), rd);
        *self.rd_seen.get_mut() = seen;
        self.ends_memo = em;
        self.owns_m = om;
        self.raw_m = rm;
        let st = self.tmpl_reads.len() as u64;
        let len = cap.len() as u64;
        if len != 0 {
            self.tmpl_reads.extend_copy(&cap);
            self.replay_tmpl_reads(st << 32 | len);
        }
        return st << 32 | len;
    }

    /// Drain body read keys `(module << 32 | node)` recorded since the last call into `dst` and
    /// clear all body-scoped analysis memos.
    ///
    /// Note: clearing memos prevents a later job from hitting a cached answer without recording
    /// its dependency read, and prevents cyclic callee memos from omitting caller dependencies.
    pub(package) fn take_reads_into(self: &mut Self, dst: &mut Vector<u64>) {
        self.ends_memo.clear();
        self.owns_m.clear();
        self.ro_memo.clear();
        self.mp_memo.clear();
        self.mp_why.clear();
        self.uw_memo.clear();
        self.raw_m.clear();
        self.fp_memo.clear();
        self.rp_memo.clear();
        self.ao_memo.clear();
        self.dp_memo.clear();
        self.fp_par.clear_copy();
        self.fp_at.clear_copy();
        self.fp_n.clear_copy();
        self.fp_steps.clear_copy();
        self.fp_vty.clear_copy();
        self.fp_vbind.clear();
        let v = self.rd.get_mut();
        if v.len() != 0 {
            dst.extend_copy(v);
            if v.capacity() > 4096 {
                *v = Vector::<u64>::new();
            } else {
                v.clear_copy();
            }
        }
        self.rd_seen.get_mut().clear_keeping(256);
    }

    /// Drain body read keys since the last call into a new sorted `Vector<u64>`, clearing
    /// body-scoped analysis memos.
    pub(package) fn take_reads(self: &mut Self) Vector<u64> {
        let mut out = Vector::<u64>::new();
        self.take_reads_into(&mut out);
        if out.len() > 1 {
            out.sort();
        }
        return out;
    }

    pub(module) fn spend(self: &mut Self) bool {
        self.steps += 1;
        return !(self.sv.polling && self.sv.tick(1)) && self.steps + self.sv.steps <= self.budget && (self.merging || self.steps <= self.walk_cap);
    }

    pub(module) fn spend_walk(self: &mut Self) bool {
        self.walk_steps += 1;
        return self.spend() && self.walk_steps <= self.walk_cap;
    }

    pub(module) fn source_line(self: &mut Self, m: ModuleId, at: u32) u32 {
        if self.line_mod != m as u32 {
            self.line_mod = m;
            self.line_starts = diag::line_starts_of(&self.pkg().modules.at(m as usize).source);
        }
        return diag::line_in(&self.line_starts, at);
    }

    @always_inline
    pub(module) const fn text(self: &Self, m: ModuleId, sp: tok::Span) str {
        return self.pkg().source_of(m as usize).slice(sp.start as usize, sp.end as usize);
    }

    pub(module) fn report(self: &mut Self, key: u64, code: u16, sp: tok::Span, msg: String, note: String) {
        self.report2(key, code, sp, msg, note, String::new());
    }

    pub(module) fn report2(
        self: &mut Self,
        key: u64,
        code: u16,
        sp: tok::Span,
        msg: String,
        note: String,
        note2: String,
    ) {
        if self.failed.contains_key(&key) {
            return;
        }
        self.failed.insert(key, true);
        let ix = self.errs.index_mut(self.m as usize).emit_ordered(code, 0, sp.start, sp.end - sp.start, msg);
        if ix < diag::ERRORS_MAX {
            if note.len() != 0 {
                self.errs.index_mut(self.m as usize).note_at(ix, note);
            }
            if note2.len() != 0 {
                self.errs.index_mut(self.m as usize).note_at(ix, note2);
            }
        }
    }

    pub(module) fn take_u32(self: &mut Self) Vector<u32> {
        if let Some(mut v) = self.u32_pool.pop() {
            v.clear_copy();
            return v;
        }
        return Vector::<u32>::new();
    }

    pub(module) fn put_u32(self: &mut Self, v: Vector<u32>) {
        if v.capacity() != 0 && self.u32_pool.len() < 64 && v.capacity() <= 32768 {
            self.u32_pool.push(v);
        }
    }

    pub(module) fn take_u64(self: &mut Self) Vector<u64> {
        if let Some(mut v) = self.u64_pool.pop() {
            v.clear_copy();
            return v;
        }
        return Vector::<u64>::new();
    }

    pub(module) fn put_u64(self: &mut Self, v: Vector<u64>) {
        if v.capacity() != 0 && self.u64_pool.len() < 32 && v.capacity() <= 16384 {
            self.u64_pool.push(v);
        }
    }

    pub(module) fn take_sub(self: &mut Self, state: &Vector<u32>, blk: u32) Sub {
        if let Some(mut s) = self.sub_pool.pop() {
            s.state.clear_copy();
            s.state.extend_copy(state);
            s.conds.clear_copy();
            s.blk = blk;
            s.and_len = 0;
            s.and_val = NONE;
            return s;
        }
        return Sub { state: state.clone(), conds: Vector::<u32>::new(), blk: blk, and_len: 0, and_val: NONE };
    }

    pub(module) fn sub_conds_and(self: &mut Self, sb: &mut Sub) u32 {
        let clen = sb.conds.len();
        if clen == 0 {
            return self.tm.boolean(true);
        }
        let mut path = if sb.and_len > 0 && sb.and_len <= clen {
            sb.and_val
        } else {
            sb.and_len = 0;
            self.tm.boolean(true)
        };
        let cs = sb.conds.as_slice();
        for j in sb.and_len..clen {
            path = self.tm.and(path, cs[j]);
        }
        sb.and_len = clen;
        sb.and_val = path;
        return path;
    }

    pub(module) fn put_sub(self: &mut Self, s: Sub) {
        if self.sub_pool.len() < 64 && s.state.capacity() <= 16384 && s.conds.capacity() <= 8192 {
            self.sub_pool.push(s);
        }
    }

    pub(module) fn take_path_copy(self: &mut Self, src: &Path) Path {
        if let Some(mut p) = self.path_pool.pop() {
            p.state.clear_copy();
            p.state.extend_copy(&src.state);
            p.pc.clear_copy();
            p.pc.extend_copy(&src.pc);
            p.esc.clear_copy();
            p.esc.extend_copy(&src.esc);
            p.aesc.clear_copy();
            p.aesc.extend_copy(&src.aesc);
            p.views.clear_copy();
            p.views.extend_copy(&src.views);
            p.copen.clear_copy();
            p.copen.extend_copy(&src.copen);
            p.links.clear_copy();
            p.links.extend_copy(&src.links);
            p.lm.clear_copy();
            p.lm.extend_copy(&src.lm);
            p.pend.clear_copy();
            p.pend.extend_copy(&src.pend);
            p.ov = src.ov;
            p.mi.clear_copy();
            p.mi.extend_copy(&src.mi);
            p.fresh.clear_copy();
            p.fresh.extend_copy(&src.fresh);
            p.wrote.clear_copy();
            p.wrote.extend_copy(&src.wrote);
            p.ens.clear_copy();
            p.ens.extend_copy(&src.ens);
            p.blk = src.blk;
            p.from = src.from;
            p.m0 = src.m0;
            return p;
        }
        return src.copy();
    }

    pub(module) fn put_path(self: &mut Self, p: Path) {
        if self.path_pool.len() < 32 && p.state.capacity() <= 16384 && p.pc.capacity() <= 8192 {
            self.path_pool.push(p);
        }
    }

    pub(module) fn take_subs(self: &mut Self) Vector<Sub> {
        if let Some(v) = self.subs_pool.pop() {
            return v;
        }
        return Vector::<Sub>::new();
    }

    pub(module) fn put_subs(self: &mut Self, mut v: Vector<Sub>) {
        while let Some(s) = v.pop() {
            self.put_sub(s);
        }
        if self.subs_pool.len() < 16 && v.capacity() <= 256 {
            self.subs_pool.push(v);
        }
    }

    pub(module) fn note_over(self: &mut Self, sp: tok::Span, msg: str) {
        if self.over_at.len() != 0 {
            return;
        }
        let at = self.text(self.m, sp);
        self.over_at = format(
            "{} at line {} ('{}')",
            msg,
            self.line_at(sp.start),
            if at.len() > 60 {
                at.slice(0, 60)
            } else {
                at
            },
        );
    }

    const fn line_at(self: &Self, at: u32) u32 {
        let src = self.pkg().source_of(self.m as usize);
        let mut line: u32 = 1;
        for q in 0..(at as usize).min(src.len()) {
            line += (src.byte_at(q) == 10u8) as u32;
        }
        return line;
    }

    pub(module) fn budget_spent(self: &mut Self) {
        if self.over {
            return;
        }
        self.over = true;
        if self.facts_only {
            return;
        }
        let b = self.body_ref();
        let a = self.ast_of(self.m);
        let sp = if !Ast::in_body(b.owner.node) && a.at_const(b.owner.node).kind == NodeKind::NODE_FUNCTION {
            a.at_const(a.ext_name(b.owner.node)).span
        } else {
            a.span_of_node(b.owner.node)
        };
        if self.ob_sp.end > self.ob_sp.start {
            self.over_at.clear();
            let m = if self.ob_msg_ptr != null {
                // Safety: `ob_msg_ptr`/`ob_msg_len` borrow a static literal or live caller string for the obligation check.
                unsafe str::from_raw(self.ob_msg_ptr, self.ob_msg_len)
            } else {
                ""
            };
            self.note_over(self.ob_sp, m);
        }
        let mut on = if self.over_at.len() != 0 {
            format("; it was on: {}", self.over_at.as_str())
        } else {
            String::new()
        };
        self.over_at.clear();
        let mut top: usize = self.costs.len();
        let mut j: usize = 2;
        while j < self.costs.len() {
            if top == self.costs.len() || self.costs[j] > self.costs[top] {
                top = j;
            }
            j += 3;
        }
        if top < self.costs.len() {
            let t = format(
                "; its costliest proved obligation: line {}, {} steps",
                self.line_at(self.costs[top - 2]),
                self.costs[top],
            );
            on.push_string(&t);
        }
        self.report(
            OB_BUDGET << 56,
            dc::CANNOT_PROVE_CONTRACT,
            sp,
            format("the proof of this function exceeds its step budget"),
            format(
                "split the function, state more facts as contracts, or raise build.toml's 'prove-steps' (now {}){}",
                self.budget,
                on.as_str(),
            ),
        );
    }

    pub(module) fn ov_new(self: &mut Self, k: u8, prev: u32) u32 {
        self.ov_kind.push(k);
        self.ov_prev.push(prev);
        self.ov_pst.push(self.ov_ps.len() as u32);
        self.ov_psn.push(pick(k == OV_ADD, NONE, 0u32));
        return (self.ov_kind.len() - 1) as u32;
    }

    pub(module) fn ov_fin(self: &mut Self, v: u32, ps: &Vector<u32>) {
        self.ov_pst.set(v as usize, self.ov_ps.len() as u32);
        for j in 0..ps.len() {
            self.ov_ps.push(ps[j]);
        }
        self.ov_psn.set(v as usize, ps.len() as u32);
    }

    pub(module) fn take_const(self: &mut Self) Vector<(Num, u32)> {
        if let Some(mut v) = self.op_const_pool.pop() {
            v.clear_copy();
            return v;
        }
        return Vector::<(Num, u32)>::new();
    }

    pub(module) fn put_const(self: &mut Self, v: Vector<(Num, u32)>) {
        if self.op_const_pool.len() < 8 && v.capacity() <= 32 {
            self.op_const_pool.push(v);
        }
    }

    pub(module) fn site_span(self: &Self, cm: ModuleId, s: ir::ContractSite) tok::Span {
        if s.kind == CT_PATTERN || s.kind == CT_STATIC {
            return self.body_ref().block(s.check).term.span;
        }
        let a = self.ast_of(cm);
        return a.span_of_node(a.contracts.at(s.clause as usize).expr);
    }

    pub(module) fn site_extent(self: &Self, b: &ir::CoreBody, s: ir::ContractSite) tok::Span {
        if s.kind == CT_GHOST || s.kind == CT_STATIC {
            return b.block(s.check).term.span;
        }
        let sp = self.site_span(b.module, s);
        if s.kind != CT_ASSERT && s.kind != CT_CALC && !is_calc_step(s.kind) {
            return sp;
        }
        let a = self.ast_of(b.module);
        let c = *a.contracts.at(s.clause as usize);
        return tok::Span { start: c.at, end: a.span_of_node(c.owner).end.max(sp.end) };
    }

    pub(module) const fn clear_ov_take(self: &mut Self) {
        self.ov_take.clear_copy();
        self.ov_take_ex.clear_copy();
        self.ov_take_sh.clear_copy();
        self.tk_atoms.clear_copy();
        self.tk_src.clear_copy();
    }

    pub(module) fn clear_terms_pure(self: &mut Self) {
        let ps = unsafe &mut *self.ps.get();
        ps.cone_vbuf.clear_copy();
        ps.cone_vnow = ps.cone_vnow.wrapping_add(1);
        if unlikely(ps.cone_vnow == 0) {
            zero_vec(&mut ps.cone_vstamp);
            ps.cone_vnow = 1;
        }
        let nt_clear = self.tm.ts.len();
        if nt_clear != 0 && self.term_flags.len() != 0 {
            let zn = nt_clear.min(self.term_flags.len());
            for zi in 0..zn {
                self.term_flags.set(zi, 0);
            }
        }
        self.tm.reset_fast();
        if self.pf.cap_over() {
            if self.sv.dirty {
                self.sv.forget();
            }
            self.pf.shrink();
        } else {
            self.pf.reset();
        }
        if self.proved.head.len() != 0 {
            self.proved.clear();
        }
        if self.lazy_spec.len() != 0 {
            self.lazy_spec.clear_keeping(4096);
        }
        self.lazy_specs.clear_copy();
        self.lazy_args.clear_copy();
        self.lazy_binds.clear_copy();
        self.lazy_eager_n = 0;
        self.eager_lazy = false;
        self.ens_memo_si.clear_copy();
        self.ens_memo_f.clear_copy();
        self.ens_memo_mem.clear_copy();
        self.ens_memo_st.clear_copy();
        self.ens_memo_args.clear_copy();
        if self.wnf_memo.len() != 0 {
            self.wnf_memo.clear_keeping(4096);
        }
        self.wnf_gen = 0;
        if self.conv_memo.len() != 0 {
            self.conv_memo.clear_keeping(4096);
        }
        self.conv_gen = 0;
        if self.lwnf_map.len() != 0 {
            self.lwnf_map.clear_keeping(4096);
        }
        self.lwnf_gen = 0;
        self.lwnf_k.clear_copy();
        self.lwnf_st.clear_copy();
        self.lwnf_len.clear_copy();
        self.lwnf_pool.clear_copy();
        if self.prods.len() != 0 {
            self.prods.clear_keeping(4096);
        }
        if self.exact.len() != 0 {
            self.exact.clear_keeping(4096);
        }
        if self.def_of.len() != 0 {
            self.def_of.clear_keeping(8192);
        }
        self.defs.clear_copy();
        self.unfolding.clear_copy();
        if self.lf_eqs.len() != 0 {
            self.lf_eqs.clear_keeping(4096);
        }
        if self.lf_eq_fact.len() != 0 {
            self.lf_eq_fact.clear_keeping(4096);
        }
        if self.vname.len() != 0 {
            self.vname.clear();
        }
        self.pdef.clear_copy();
        self.pan_cond = NONE;
        self.refine_pan = NONE;
        self.refine_ep = NONE;
        self.ov_src = 0;
        self.ov = 0;
        self.exact_body = false;
    }

    // Resets all per-body term-keyed caches, quantifier closures, lazy-spec records, and scratch pools
    // on `Prover` between verified functions while dropping oversized buffers (>64 KiB) to bound RSS.
    pub(module) fn clear_terms(self: &mut Self) {
        // Phase 1: bump scratch epochs and clear term-indexed maps (`term_flags`, `wnf_memo`, `st_*`, `def_of`).
        let ps = unsafe &mut *self.ps.get();
        ps.cone_vbuf.clear_copy();
        ps.cone_vnow = ps.cone_vnow.wrapping_add(1);
        if unlikely(ps.cone_vnow == 0) {
            zero_vec(&mut ps.cone_vstamp);
            ps.cone_vnow = 1;
        }
        let nt_clear = self.tm.ts.len();
        if self.term_flags.capacity() > 16384 {
            vec_decommit_keep(&mut self.term_flags, 16384, 65536);
        } else if nt_clear != 0 && self.term_flags.len() != 0 {
            let zn = nt_clear.min(self.term_flags.len());
            for zi in 0..zn {
                self.term_flags.set(zi, 0);
            }
        }
        self.has_inv_term = false;
        self.has_seq_term = false;
        self.sv.forget();
        self.tm.clear();
        if self.pf.cap_over() {
            self.pf.shrink();
        } else {
            self.pf.reset();
        }
        if self.tw1.get_ref().cap_over() {
            self.tw1.get_mut().shrink();
        }
        if self.tw2.get_ref().cap_over() {
            self.tw2.get_mut().shrink();
        }
        reset_map(&mut self.fr_of, 4096);
        reset_map(&mut self.fp_of, 4096);
        self.fp_buf.clear_copy();
        self.fp_col = false;
        self.fp_bad = false;
        self.fp_ep = NONE;
        reset_map(&mut self.ep_seen, 4096);
        reset_map(&mut self.ep_fn, 4096);
        self.fr_old.clear_copy();
        self.fr_ov.clear_copy();
        self.fr_at.clear_copy();
        self.fr_n.clear_copy();
        self.fr_static.clear_copy();
        self.fr_base.clear_copy();
        self.fr_key.clear_copy();
        self.fr_ty.clear_copy();
        self.fr_fk.clear_copy();
        self.fr_ok.clear_copy();
        self.own_chk.clear_copy();
        self.proved.clear();
        self.pf.reset();
        if self.lazy_spec.len() != 0 {
            self.lazy_spec.clear_keeping(4096);
        }
        self.lazy_specs.clear_copy();
        self.lazy_args.clear_copy();
        self.lazy_binds.clear_copy();
        self.lazy_eager_n = 0;
        self.eager_lazy = false;
        self.ens_memo_si.clear_copy();
        self.ens_memo_f.clear_copy();
        self.ens_memo_mem.clear_copy();
        self.ens_memo_st.clear_copy();
        self.ens_memo_args.clear_copy();
        if self.wnf_memo.len() != 0 {
            self.wnf_memo.clear_keeping(4096);
        }
        self.wnf_gen = 0;
        if self.conv_memo.len() != 0 {
            self.conv_memo.clear_keeping(4096);
        }
        self.conv_gen = 0;
        if self.lwnf_map.len() != 0 {
            self.lwnf_map.clear_keeping(4096);
        }
        self.lwnf_gen = 0;
        self.lwnf_k.clear_copy();
        self.lwnf_st.clear_copy();
        self.lwnf_len.clear_copy();
        self.lwnf_pool.clear_copy();
        reset_map(&mut self.fcond, 4096);
        self.fc_fail.clear();
        self.fc_false.clear();
        reset_map(&mut self.fc_ok, 4096);
        reset_map(&mut self.held_alt, 4096);
        reset_map(&mut self.splits, 4096);
        self.split_parts.clear_copy();
        reset_map(&mut self.prods, 4096);
        self.defs.clear_copy();
        if self.st_lit.len() != 0 {
            self.st_lit.clear_keeping(4096);
        }
        if self.st_whole.len() != 0 {
            self.st_whole.clear_keeping(4096);
        }
        if self.st_arg_of.len() != 0 {
            self.st_arg_of.clear_keeping(4096);
        }
        if self.st_varg0.len() != 0 {
            self.st_varg0.clear_keeping(4096);
        }
        vec_decommit_keep(&mut self.st_bad_el, 32768, 65536);
        vec_decommit_keep(&mut self.st_bad, 32768, 65536);
        if self.def_of.len() != 0 {
            self.def_of.clear_keeping(8192);
        }
        self.six.shrink();
        self.ps.get_mut().shrink();
        vec_decommit_keep(&mut self.s_sm, 32768, 65536);
        vec_decommit_keep(&mut self.s_sv, 32768, 65536);
        vec_decommit_keep(self.s_lin.get_mut(), 32768, 65536);
        vec_decommit_keep(self.s_lin_st.get_mut(), 32768, 65536);
        reset_map(&mut self.s_mv, 4096);
        reset_map(&mut self.s_decide_memo, 4096);
        vec_decommit_keep(&mut self.s_inst_vals, 32768, 65536);
        if self.lf_eqs.len() != 0 {
            self.lf_eqs.clear_keeping(4096);
        }
        if self.lf_eq_fact.len() != 0 {
            self.lf_eq_fact.clear_keeping(4096);
        }
        reset_map(&mut self.def_dom, 4096);
        reset_map(&mut self.call_bounds, 4096);
        self.call_dom = NONE;
        reset_map(&mut self.own_src, 4096);
        // Phase 2: recycle `QClo` vector buffers back to `u32_pool`/`u64_pool` and clear heap/ownership maps.
        reset_map(&mut self.own_srck, 4096);
        while self.qclo.len() != 0 {
            let mut qc = self.qclo.pop().unwrap();
            self.put_u32(replace(&mut qc.state, Vector::<u32>::new()));
            self.put_u32(replace(&mut qc.mem, Vector::<u32>::new()));
            self.put_u32(replace(&mut qc.trig, Vector::<u32>::new()));
            self.put_u64(replace(&mut qc.subst, Vector::<u64>::new()));
        }
        reset_map(&mut self.qof, 4096);
        reset_map(&mut self.qinst, 4096);
        reset_map(&mut self.qinst_e, 4096);
        self.seqeqs.clear_copy();
        reset_map(&mut self.seqwit, 4096);
        reset_map(&mut self.vdef, 4096);
        reset_map(&mut self.sdef, 4096);
        reset_map(&mut self.alias, 4096);
        self.alias_pool.clear_copy();
        reset_map(&mut self.spec_leaves, 4096);
        self.spec_pool.clear_copy();
        reset_map(&mut self.vleaf, 4096);
        self.vleaf_pool.clear_copy();
        reset_map(&mut self.seqw, 4096);
        reset_map(&mut self.seqt, 4096);
        reset_map(&mut self.dictw, 4096);
        reset_map(&mut self.dictk, 4096);
        reset_map(&mut self.ptr_slice, 4096);
        self.ueq_k.clear();
        self.ueq_u.clear_copy();
        self.dlen_on = false;
        self.dhas_wait.clear_copy();
        self.dhas_wty.clear_copy();
        self.deq_wait.clear_copy();
        self.deq_wty.clear_copy();
        reset_map(&mut self.vptr_v, 4096);
        reset_map(&mut self.vptr_k, 4096);
        reset_map(&mut self.vptr_t, 4096);
        self.slice_alias.clear_copy();
        reset_map(&mut self.const_arr_def, 1024);
        reset_map(&mut self.mask_bits, 1024);
        reset_map(&mut self.simd_sym_elem, 1024);
        reset_map(&mut self.ref_place, 4096);
        self.ref_locals.clear_copy();
        self.ref_reading.clear_copy();
        reset_map(&mut self.ro_ref, 4096);
        reset_map(&mut self.ro_own_at, 4096);
        self.ro_own_par.clear_copy();
        self.ro_own_key.clear_copy();
        self.ro_own_idx.clear_copy();
        reset_map(&mut self.exact, 4096);
        reset_map(&mut self.ret_ref, 4096);
        reset_map(&mut self.qvalue, 4096);
        reset_map(&mut self.qvalue_big, 4096);
        reset_map(&mut self.key_base, 4096);
        self.unfolding.clear_copy();
        reset_map(&mut self.eta_src, 4096);
        self.mi_dirty.clear_copy();
        self.mi_fresh.clear_copy();
        self.mi_wrote.clear_copy();
        self.mi_lds.clear_copy();
        self.mi_next.set = false;
        self.mi_sub.clear_copy();
        self.mi_sub_on = false;
        self.mi_ghost = false;
        reset_map(&mut self.mi_fwd, 4096);
        reset_map(&mut self.fw_ep, 4096);
        reset_map(&mut self.ld_at, 4096);
        reset_map(&mut self.fw_ty, 4096);
        reset_map(&mut self.fw_prev, 4096);
        reset_map(&mut self.ma_base, 4096);
        reset_map(&mut self.ma_ty, 4096);
        reset_map(&mut self.ma_res, 4096);
        reset_map(&mut self.ma_sub, 4096);
        reset_map(&mut self.lk_memo, 4096);
        reset_map(&mut self.wr_ep, 4096);
        self.wr_prev.clear_copy();
        self.wr_ptr.clear_copy();
        self.wr_size.clear_copy();
        self.wr_ghost.clear_copy();
        self.wr_ov.clear_copy();
        self.wr_tk.clear_copy();
        self.wr_loc.clear_copy();
        reset_map(&mut self.sep_done, 4096);
        reset_map(&mut self.al_ep, 4096);
        self.al_prev.clear_copy();
        self.al_ov.clear_copy();
        self.al_kind.clear_copy();
        self.al_take.clear_copy();
        self.al_free.clear_copy();
        self.al_rm.clear_copy();
        self.al_pend = NONE;
        self.al_pend_ov = NONE;
        reset_map(&mut self.ci_cl, 4096);
        reset_map(&mut self.al_done, 4096);
        reset_map(&mut self.st_inv, 4096);
        reset_map(&mut self.st_decl, 4096);
        self.st_err.clear_copy();
        self.st_list.clear_copy();
        reset_map(&mut self.held_p, 4096);
        self.held_all.clear_copy();
        reset_map(&mut self.gift, 4096);
        self.cur_q = 0;
        self.cur_ci = NONE;
        reset_map(&mut self.atom_q, 4096);
        reset_map(&mut self.atom_ci, 4096);
        reset_map(&mut self.atom_in, 4096);
        reset_map(&mut self.qap_of, 4096);
        self.asm_ci.clear_copy();
        reset_map(&mut self.asm_src, 4096);
        reset_map(&mut self.qrem_done, 4096);
        reset_map(&mut self.qsame, 4096);
        reset_map(&mut self.qcover, 4096);
        reset_map(&mut self.qap_done, 4096);
        reset_map(&mut self.held_k, 4096);
        reset_map(&mut self.sh_p, 4096);
        reset_map(&mut self.sh_kn, 4096);
        reset_map(&mut self.fn_items, 4096);
        self.fn_defs.clear();
        self.fn_binds.clear();
        self.clear_ov_take();
        self.ov_pre = NONE;
        self.recv_pre = NONE;
        self.recv_pre_inv = NONE;
        self.clone_pre = NONE;
        self.sh_seen.clear_copy();
        reset_map(&mut self.sh_tk, 4096);
        self.ov_had.clear_copy();
        reset_map(&mut self.sh_gv, 4096);
        self.nsh_wait.clear_copy();
        self.ov_kind.clear_copy();
        self.ov_prev.clear_copy();
        self.ov_pst.clear_copy();
        self.ov_psn.clear_copy();
        self.ov_ps.clear_copy();
        self.ov_seen.clear_copy();
        self.ov_col = NONE;
        reset_map(&mut self.src_tab, 4096);
        reset_map(&mut self.src_lent, 4096);
        reset_map(&mut self.ov_terms, 4096);
        reset_map(&mut self.ov_later, 4096);
        reset_map(&mut self.ov_fr, 4096);
        self.uw_pre.clear_copy();
        self.hg_qs.clear_copy();
        self.gift_pc.clear_copy();
        self.pdef.clear_copy();
        self.rd_conds.clear_copy();
        self.call_outs.clear_copy();
        self.utrig.clear_copy();
        self.utrig_on = false;
        self.inst_specd.clear_copy();
        self.inst_on = false;
        reset_map(&mut self.vname, 4096);
        self.sref.clear_copy();
        self.p_entry.clear_copy();
        self.ent_ref.clear_copy();
        self.refine_olds.clear_copy();
        self.refine_args.clear_copy();
        self.refine_ep = NONE;
        self.links.clear_copy();
        self.views.clear_copy();
        self.pend.clear_copy();
        self.pan_cond = NONE;
        self.refine_pan = NONE;

        reset_map(&mut self.ptr_apart, 4096);
        reset_map(&mut self.held_by_ptr, 4096);
        reset_map(&mut self.claims_span, 4096);
        vec_decommit_keep(&mut self.claims_pool, 32768, 65536);
        self.ov_src = 0;
        self.ov = self.ov_new(OV_BASE, NONE);
        reset_map(&mut self.pvars, 4096);
        reset_map(&mut self.alloc_of, 4096);
        self.alloc_rec.clear_copy();
        self.exact_body = false;
        self.sc_fseen.clear_keeping(8192);
        self.sc_seen.clear_keeping(8192);
        self.sc_proved.clear_keeping(8192);
        self.pp_known.clear_keeping(8192);
        self.pp_def_seen.clear_keeping(8192);
        self.op_cbound.clear_keeping(4096);
        self.op_cupper_ix.clear_keeping(4096);
        vec_decommit_keep(&mut self.op_cupper_vals, 32768, 65536);
        self.op_ceq_ix.clear_keeping(4096);
        vec_decommit_keep(&mut self.op_ceq_vals, 32768, 65536);
        self.op_peers_ix.clear_keeping(4096);
        // Phase 3: cap recycled pool lengths and decommit oversized scratch vectors (>64 KiB) before next body.
        vec_decommit_keep(&mut self.op_peers_vals, 32768, 65536);
        if self.op_const_pool.len() > 8 {
            self.op_const_pool.truncate(8);
        }
        vec_decommit_keep(&mut self.pp_list, 32768, 65536);
        vec_decommit_keep(&mut self.fac_pool, 32768, 65536);
        if self.fac_spans.capacity() > 8192 {
            self.fac_spans = Vector::<u64>::new();
        } else {
            self.fac_spans.clear_copy();
        }
        if self.sub_pool.len() > 8 {
            self.sub_pool.truncate(8);
        }
        for i in 0..self.sub_pool.len() {
            if self.sub_pool.at(i).state.capacity() > 2048 || self.sub_pool.at(i).conds.capacity() > 1024 {
                *self.sub_pool.index_mut(i) = Sub {
                    state: Vector::<u32>::new(),
                    conds: Vector::<u32>::new(),
                    blk: 0,
                    and_len: 0,
                    and_val: NONE,
                };
            }
        }
        if self.path_pool.len() > 8 {
            self.path_pool.truncate(8);
        }
        for i in 0..self.path_pool.len() {
            if self.path_pool.at(i).state.capacity() > 2048 || self.path_pool.at(i).pc.capacity() > 1024 {
                *self.path_pool.index_mut(i) = Path::empty();
            }
        }
        if self.subs_pool.len() > 8 {
            self.subs_pool.truncate(8);
        }
        for i in 0..self.subs_pool.len() {
            if self.subs_pool.at(i).capacity() > 64 {
                *self.subs_pool.index_mut(i) = Vector::<Sub>::new();
            }
        }
        if self.u32_pool.len() > 8 {
            self.u32_pool.truncate(8);
        }
        for i in 0..self.u32_pool.len() {
            if self.u32_pool.at(i).capacity() > 2048 {
                *self.u32_pool.index_mut(i) = Vector::<u32>::new();
            }
        }
        if self.u64_pool.len() > 8 {
            self.u64_pool.truncate(8);
        }
        for i in 0..self.u64_pool.len() {
            if self.u64_pool.at(i).capacity() > 2048 {
                *self.u64_pool.index_mut(i) = Vector::<u64>::new();
            }
        }
        if self.defs.capacity() > 32768 {
            self.defs = Vector::<u32>::new();
        }
        if self.split_parts.capacity() > 32768 {
            self.split_parts = Vector::<u32>::new();
        }
        if self.alias_pool.capacity() > 32768 {
            self.alias_pool = Vector::<u32>::new();
        }
        if self.spec_pool.capacity() > 32768 {
            self.spec_pool = Vector::<u64>::new();
        }
        if self.vleaf_pool.capacity() > 32768 {
            self.vleaf_pool = Vector::<u64>::new();
        }
        if self.ov_ps.capacity() > 32768 {
            self.ov_ps = Vector::<u32>::new();
        }
        if self.pdef.capacity() > 32768 {
            self.pdef = Vector::<u64>::new();
        }
        if self.utrig.capacity() > 32768 {
            self.utrig = Vector::<u32>::new();
        }
        if self.inst_specd.capacity() > 32768 {
            self.inst_specd = Vector::<u32>::new();
        }
    }

    pub(module) fn is_lemma(self: &Self, d: DefId) bool {
        if !self.is_ghost(d) {
            return false;
        }
        return self.ast_of(d.module).ext(d.node).function.is_lemma();
    }

    pub(module) fn is_ghost(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || d.module as usize >= self.pkg().modules.len() || !self.pkg().modules.at(
            d.module as usize,
        ).has_ast {
            return false;
        }
        let a = self.ast_of(d.module);
        return a.at_const(d.node).kind == NodeKind::NODE_FUNCTION && a.ext(d.node).function.is_ghost();
    }

    pub(module) fn total(self: &Self, d: DefId) bool {
        return self.is_ghost(d) || self.exhaustive(d);
    }

    pub(module) fn fn_name(self: &Self, d: DefId) String {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return String::from_str("?");
        }
        let a = self.ast_of(d.module);
        return String::from_str(self.text(d.module, a.at_const(a.ext_name(d.node)).span));
    }

    pub(module) const fn site_block(self: &Self, cb: &ir::CoreBody, blk: usize) bool {
        for q in 0..cb.contracts.len() {
            let cs = &cb.contracts[q];
            if cs.chain as usize <= blk && blk < cs.cont as usize {
                return true;
            }
        }
        return false;
    }

    pub(module) const fn return_span(self: &Self, b: &ir::CoreBody, blk: u32) tok::Span {
        let mut x = blk;
        for _k in 0..64 {
            let t = b.block(x).term;
            if t.kind == ir::TM_RETURN {
                return t.span;
            }
            if t.kind != ir::TM_GOTO && t.kind != ir::TM_DROP && t.kind != ir::TM_ASSERT && t.kind != ir::TM_CALL {
                break;
            }
            x = t.t0;
        }
        return tok::Span { start: 0, end: 0 };
    }

    pub(module) fn kept_index(self: &Self, d: DefId) u32 {
        if d.node == NODE_NONE {
            return NONE;
        }
        return switch self.keep_ref().ix.get(&skey_mix(0, d.module as u64 << 32 | d.node as u64)) {
            Some(v) => (*v) as u32,
            None => NONE,
        };
    }

    pub(module) const fn shared(self: &Self) &'static Shared {
        return unsafe &*self.sh;
    }

    pub(module) fn exhaustive(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || d.module as usize >= self.pkg().modules.len() || !self.pkg().modules.at(
            d.module as usize,
        ).has_ast {
            return false;
        }
        return self.ast_of(d.module).attr_of(d.node, AttrKind::ATTR_PROVE_EXHAUSTIVE) != null;
    }

    pub(module) fn contract_body(self: &Self, d: DefId) Option<&'static ir::CoreBody> {
        if let Some(kb) = self.kept(d) {
            return Some(kb);
        }
        let sh = self.shared();
        return switch sh.shell_ix.get(&skey_mix(0, d.module as u64 << 32 | d.node as u64)) {
            Some(v) => Some(sh.shells.at((*v) as usize)),
            None => None,
        };
    }

    pub(module) const fn cancel_item(self: &Self, d: DefId) bool {
        let p = self.pkg();
        let ks: [loader::SugarItem; 5] = [
            loader::SugarItem::SI_CANCEL_PROBE,
            loader::SugarItem::SI_CANCEL_LBEGIN,
            loader::SugarItem::SI_CANCEL_LEND,
            loader::SugarItem::SI_CANCEL_MENTER,
            loader::SugarItem::SI_CANCEL_MEXIT,
        ];
        for i in 0..5 {
            let s = p.sugar_item(ks[i]);
            if s.node == d.node && s.module == d.module {
                return true;
            }
        }
        return false;
    }

    pub(module) const fn set_budget(self: &mut Self, m: ModuleId) {
        let ps = self.pkg().prove_steps;
        self.budget = pick(ps != 0 && !self.pkg().in_std(m as usize), ps, STEP_BUDGET);
        self.sv.limit = self.budget;
    }
}

pub(module) const fn has_sites(b: &ir::CoreBody) bool {
    for j in 0..b.contracts.len() {
        if b.contracts[j].kind != CT_STATIC {
            return true;
        }
    }
    return false;
}

pub(module) const fn overlaps(b: &ir::CoreBody, p: u32, q: u32) bool {
    let x = b.place(p);
    let y = b.place(q);
    if x.base != y.base {
        return false;
    }
    for j in 0..x.proj_len.min(y.proj_len) {
        let a = b.proj(x.proj_start + j);
        let c = b.proj(y.proj_start + j);
        let ai = a.kind == ir::PJ_INDEX_OP || a.kind == ir::PJ_INDEX_CONST;
        let ci = c.kind == ir::PJ_INDEX_OP || c.kind == ir::PJ_INDEX_CONST;
        if ai && ci {
            continue;
        }
        if a.kind != c.kind || a.kind == ir::PJ_FIELD && (a.data != c.data || a.sub != c.sub) || a.kind == ir::PJ_DOWNCAST && a.data != c.data {
            return false;
        }
    }
    return true;
}

pub(module) const fn member_of_ref(b: &ir::CoreBody, pl: u32) bool {
    let p = b.place(pl);
    return p.proj_len >= 2 && b.proj(p.proj_start).kind == ir::PJ_DEREF && b.proj(p.proj_start + 1).kind == ir::PJ_FIELD;
}

pub(module) const fn member_place(cb: &ir::CoreBody, p: &ir::Place) bool {
    for j in 0..p.proj_len {
        let pj = cb.proj(p.proj_start + j);
        if pj.kind == ir::PJ_DEREF && j != 0 || pj.kind == ir::PJ_DOWNCAST || pj.kind == ir::PJ_FIELD && pj.data == ir::PJ_UNION_FIELD {
            return false;
        }
    }
    return true;
}

pub(module) fn ref_origin(cb: &ir::CoreBody, ldef: &Map<u32, u32>, l: u32) u32 {
    let mut x = l;
    for _k in 0..8 {
        if !ldef.contains_key(&x) {
            return x;
        }
        let rid = *ldef.get(&x).unwrap();
        let rv = cb.rvalue(rid);
        if rv.kind == ir::RV_USE && rv.b == 0 {
            let op = cb.operand(rv.a);
            if op.kind == ir::OP_CONST || cb.place(op.data).proj_len != 0 {
                return x;
            }
            x = cb.place(op.data).base;
        } else if rv.kind == ir::RV_REF {
            let p = cb.place(rv.a);
            if p.proj_len == 0 {
                return p.base;
            }
            if p.proj_len != 1 || cb.proj(p.proj_start).kind != ir::PJ_DEREF {
                return x;
            }
            x = p.base;
        } else {
            return x;
        }
    }
    return x;
}

pub(module) const fn param_bit(cb: &ir::CoreBody, l: u32) u64 {
    if l < cb.returns || l >= cb.returns + cb.args || l - cb.returns >= 64 {
        return 0;
    }
    return 1u64 << (l - cb.returns) as u64;
}
