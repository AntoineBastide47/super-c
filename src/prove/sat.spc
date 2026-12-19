// The SAT solver of the contract prover: conflict-driven clause learning over a CNF (`blast::Cnf`),
// with two watched literals (each watch caching the clause's other watched literal and binary
// clauses stored inline without `pool` allocation), inline clause headers in `pool`, packed
// per-variable state, first-UIP learning with minimization, LBD-based clause reduction, gated
// root-level failed-literal probing, activity-ordered decisions, saved phases and Luby restarts. It
// is not trusted: a refutation writes an LRAT proof (`proof`) that the kernel checks (`Lrat::check`).
// Each learned clause names its hints, the clauses that unit propagation over the negated clause
// uses, in order: the unit clauses of the level-0 literals it reads, the reasons of the resolved
// and dropped literals by trail position, then the conflict.
//
// A literal is `var << 1 | negated`. Clause ids: the CNF's clauses are 1 to m in order; each step of
// the proof adds the next one.
import prove::terms as *;
import prove::blast as *;
import prove::kernel as *;
import std::simd;

// The answers of `solve`.
pub(package) const SAT_MODEL: u8 = 0;
pub(package) const SAT_REFUTED: u8 = 1;
pub(package) const SAT_ABORT: u8 = 2;

// The conflicts between restarts, times the Luby sequence.
const RESTART_UNIT: u32 = 64;
// Initial conflict threshold and growth step for learned-clause database reduction.
const REDUCE_INIT: u32 = 2000;
const REDUCE_STEP: u32 = 500;
// Keep core (LBD <= 2) and mid-tier (LBD <= 6) learned clauses; only evict high-LBD clauses.
const REDUCE_KEEP_LBD: u16 = 6;
// Root-level failed-literal probing gates, caps, and continue status.
const PROBE_CONT: u8 = 0;
const PROBE_MIN_CLAUSES: usize = 200;
const PROBE_MAX_DRY: u32 = 8;
const PROBE_DRY_STEPS: u32 = 256;
const PROBE_MAX_STEPS: u32 = 4096;
// Clause status flags stored in the upper 16 bits of each clause's inline `HDR_META` word.
const CF_LIVE: u8 = 0;
const CF_DELETED: u8 = 1;
const CF_LOCKED: u8 = 2;
// Inline header word offsets before each long clause's literals in `Sat.pool`.
// `HDR_LEN` sits adjacent to `lit[0]` so propagation touches only `HDR_LEN` and the literals.
const HDR_CID: usize = 0;
const HDR_META: usize = 1; // cflag << 16 | lbd
const HDR_LEN: usize = 2;
const HDR_WORDS: usize = 3;
// The proof's u32 words, the buffered-to-online spill threshold (512 KiB), and activity rescale limit.
const PROOF_MAX: usize = 1 << 22;
const PROOF_SPILL: usize = 131072;
const ACT_MAX: u64 = 1 << 42;
const HVAR_SHIFT: u64 = 20;
const HVAR_MASK: u64 = 0xFFFFFu64;

const fn next_pow2_sat(n: usize) usize {
    let mut p: usize = 2;
    while p < n && p < 0x40000000usize {
        p <<= 1;
    }
    return p;
}

// A literal's value (`Sat.val`, by literal).
const V_UNSET: u8 = 0;
const V_TRUE: u8 = 1;
const V_FALSE: u8 = 2;

// Intrusive singly-linked watch entry stored in flat `Sat.wlink`:
// - Binary clause: `blk = BIN_WATCH_BIT | other_lit`, `cref_of[c] = proof cid`.
// - Long clause:   `blk = exact other watched literal`, `cref_of[c] = pool cref`.
const BIN_WATCH_BIT: u32 = 0x80000000u32;

@derive(Copy, Default)
struct WLink {
    next: u32,
    blk: u32,
}

// Reason/conflict encoding in `VarData.reason` and `propagate` return values:
// - `NONE` (`0xFFFFFFFF`): decision or level-0 unit.
// - `BIN_CONFLICT` (`0xFFFFFFFE`): binary clause conflict returned by `propagate` (stored in `conflict_*`).
// - `BIN_REASON_BIT | other_lit`: binary clause reason (`other_lit` in low 31 bits, proof id in `VarData.aux`).
// - `< BIN_REASON_BIT`: long clause word offset (`cref`) in `Sat.pool`.
const BIN_REASON_BIT: u32 = 0x80000000u32;
const BIN_CONFLICT: u32 = 0xFFFFFFFEu32;
const LIT_MASK: u32 = 0x7FFFFFFFu32;

// Packing of `VarData.tpos_seen`: trail position in low 24 bits, `seen` mark (0/1/2) in high 8 bits.
const TPOS_MASK: u32 = 0x00FFFFFFu32;
const SEEN_1: u32 = 1u32 << 24;
const SEEN_2: u32 = 2u32 << 24;

// Per-variable hot fields read together in `analyze`, `redundant`, and `assign` (16 bytes).
@derive(Copy, Default)
struct VarData {
    level: u32,
    reason: u32,
    tpos_seen: u32,
    aux: u32, // level-0 unit proof id when `level == 0`; binary clause proof cid when `level > 0`
}

// Per-variable decision and unwind fields read together in `unwind_trail`, `bump`, and heap ops (16 bytes).
@derive(Copy)
struct DecVar {
    act: u64,
    hpos: u32,
    phase_epoch: u16,
    phase: u8, // saved literal sign (`l & 1`), valid when `phase_epoch == Sat.phase_epoch`
    _pad: u8,
}

extend DecVar as Default {
    pub const fn default() DecVar {
        return DecVar { act: 0, hpos: NONE, phase_epoch: 0, phase: 0, _pad: 0 };
    }
}

pub(package) struct Sat {
    // Long clauses (len >= 3) stored inline in `pool` as `[cid, meta, len, lit0, lit1, ...]`.
    // Binary clauses live directly in `watches` and never allocate in `pool`.
    nclauses: usize,
    orig_pool_end: u32,
    pool: Vector<u32>,
    pool_len: usize,
    pool_hi: usize,
    pool_cap: usize,
    // Pool offsets (`cref`) of live learned long clauses eligible for `reduce_db` (`lbd > REDUCE_KEEP_LBD`).
    learnt_crefs: Vector<u32>,
    // Packed `(l0 << 32) | l1` pairs for original binary clauses, scanned sequentially by `probe`.
    orig_bins: Vector<u64>,
    // Two watched literals per clause (`2 * c` and `2 * c + 1`), linked by literal from `whead`.
    whead: Vector<u32>,
    wlink: Vector<WLink>,
    cref_of: Vector<u32>,
    cl_cap: usize,
    cl_hi: usize,
    free_clauses: Vector<u32>,
    // Binary conflict descriptor populated when `propagate` returns `BIN_CONFLICT`.
    conflict_l0: u32,
    conflict_l1: u32,
    conflict_cid: u32,
    nl: usize,
    lit_mask: u32,
    val: Vector<u8>,
    vdata: Vector<VarData>,
    dec: Vector<DecVar>,
    phase_epoch: u16,
    phase_dirty: bool,
    bumped: Vector<u32>,
    bumped_len: usize,
    bumped_cap: usize,
    inc: u64,
    // The decision order: variables of activity above 0 in a 4-ary max-heap of packed `u64` keys
    // `(act << 20) | (HVAR_MASK ^ v)` (`DecVar.hpos`: a variable's place, NONE outside), the others
    // by index from `cursor` on; every unassigned variable is in one.
    hact: Vector<u64>,
    heap_len: usize,
    heap_cap: usize,
    cursor: u32,
    // Literal `l` is in the clause `load` reads when `lmark[l] == lstamp`.
    lmark: Vector<u16>,
    lstamp: u16,
    trail: Vector<u32>,
    trail_len: usize,
    lims: Vector<u32>,
    lims_len: usize,
    lims_cap: usize,
    qhead: usize,
    learnt: Vector<u32>,
    learnt_len: usize,
    learnt_cap: usize,
    hints: Vector<u64>, // trail position << 32 | clause id
    hints_len: usize,
    hints_cap: usize,
    units: Vector<u32>,
    units_len: usize,
    units_cap: usize,
    touched: Vector<u32>,
    touched_len: usize,
    touched_cap: usize,
    // Bitset of trail positions marked `SEEN_1` at the current conflict level (`analyze` backward scan).
    trail_seen: Vector<u64>,
    trail_seen_cap: usize,
    mstack: Vector<u32>,
    mstack_cap: usize,
    lv_mark: Vector<u16>,
    lv_stamp: u16,
    reduce_cands: Vector<u64>,
    sort_buf: Vector<u64>,
    probe_deg: Vector<u32>,
    probe_skip: Vector<u16>,
    probe_stamp: u16,
    conflicts: u32,
    next_reduce: u32,
    reduce_inc: u32,
    next_id: u32,
    pub(package) steps: u32,
    pub(package) proof: Vector<u32>,
    proof_len: usize,
    proof_cap: usize,
    proof_words: usize,
    lr: *mut Lrat,
    lr_spill: *mut Lrat,
    // Incremental assumption-based SAT session state (`solve_inc`).
    inc_active: bool,
    inc_gen: u32,
    inc_nv: u32,
    inc_nc: usize,
    inc_root_unsat: bool,
    inc_assump_lv: u32,
    inc_last_assump: u32,
    inc_proof_over_flag: bool,
}

extend Sat {
    pub(package) const fn new() Sat {
        return Sat { inc: 1, next_id: 1, phase_epoch: 1, next_reduce: REDUCE_INIT, reduce_inc: REDUCE_INIT };
    }

    // Estimated retained VA footprint of this SAT solver, used by `BitsPool::take` to prefer warm slots.
    pub(package) const fn footprint(self: &Self) usize {
        return self.pool.capacity() + self.proof.capacity() + self.wlink.capacity() * 2 + self.cref_of.capacity();
    }

    // Whether any buffer dirtied enough physical pages to warrant tail decommit on pool return.
    pub(package) const fn needs_shrink(self: &Self) bool {
        return self.pool_len.max(self.pool_hi) > 524288 || self.proof_len > 524288 || self.nclauses.max(self.cl_hi) > 262144;
    }

    // Tighter threshold for light-tier pool slots so wide light pools stay low-RSS between blasts.
    pub(package) const fn needs_shrink_light(self: &Self) bool {
        return self.pool_len.max(self.pool_hi) > 262144 || self.proof_len > 262144 || self.nclauses.max(self.cl_hi) > 131072;
    }

    // Decommit physical tail pages of oversized working buffers between bodies while retaining VA for reuse.
    pub(package) fn shrink(self: &mut Self, tight: bool) {
        let keep: usize = pick(tight, 32768, 65536);
        let va_pool: usize = pick(tight, 64 * 1024 * 1024, 64 * 1024 * 1024);
        let va_cl: usize = pick(tight, 64 * 1024 * 1024, 64 * 1024 * 1024);
        let va_aux: usize = pick(tight, 32 * 1024 * 1024, 32 * 1024 * 1024);
        self.lr = null;
        self.lr_spill = null;
        self.inc_active = false;
        self.inc_nc = 0;
        self.inc_nv = 0;
        self.inc_root_unsat = false;
        self.inc_assump_lv = 0;
        self.inc_last_assump = NONE;
        self.inc_proof_over_flag = false;
        let keep_u32 = keep / sizeof(u32);
        let keep_u64 = keep / sizeof(u64);
        let keep_wl = keep / sizeof(WLink);
        let pool_used = self.pool_len.max(self.pool_hi) * sizeof(u32);
        if self.pool.capacity() * sizeof(u32) > va_pool {
            vec_decommit_used(&mut self.pool, pool_used, keep, va_pool);
            self.pool_cap = 0;
        } else if pool_used > keep || self.pool.len() > keep_u32 {
            vec_decommit_trunc(&mut self.pool, self.pool.len().min(keep_u32), keep, va_pool);
            self.pool_cap = self.pool.len();
        }
        self.pool_len = 0;
        self.pool_hi = 0;
        let proof_used = self.proof_len.max(self.proof.len()) * sizeof(u32);
        if self.proof.capacity() * sizeof(u32) > va_pool {
            vec_decommit_used(&mut self.proof, proof_used, keep, va_pool);
            self.proof_cap = 0;
        } else if proof_used > keep || self.proof.len() > keep_u32 {
            vec_decommit_trunc(&mut self.proof, self.proof.len().min(keep_u32), keep, va_pool);
            self.proof_cap = self.proof.len();
        }
        self.proof_len = 0;
        self.nclauses = 0;
        vec_decommit_keep(&mut self.learnt_crefs, keep, va_aux);
        vec_decommit_keep(&mut self.orig_bins, keep, va_aux);
        vec_decommit_keep(&mut self.reduce_cands, keep, va_aux);
        vec_decommit_keep(&mut self.sort_buf, keep, va_aux);
        if self.lims_cap * sizeof(u32) > keep {
            if self.lims.capacity() * sizeof(u32) > va_aux {
                vec_decommit_used(&mut self.lims, self.lims_cap * sizeof(u32), keep, va_aux);
            } else {
                vec_decommit_trunc(&mut self.lims, self.lims.len().min(keep_u32), keep, va_aux);
            }
            self.lims_cap = self.lims.len();
        }
        self.lims_len = 0;
        if self.learnt_cap * sizeof(u32) > keep {
            if self.learnt.capacity() * sizeof(u32) > va_aux {
                vec_decommit_used(&mut self.learnt, self.learnt_cap * sizeof(u32), keep, va_aux);
            } else {
                vec_decommit_trunc(&mut self.learnt, self.learnt.len().min(keep_u32), keep, va_aux);
            }
            self.learnt_cap = self.learnt.len();
        }
        self.learnt_len = 0;
        if self.hints_cap * sizeof(u64) > keep {
            if self.hints.capacity() * sizeof(u64) > va_aux {
                vec_decommit_used(&mut self.hints, self.hints_cap * sizeof(u64), keep, va_aux);
            } else {
                vec_decommit_trunc(&mut self.hints, self.hints.len().min(keep_u64), keep, va_aux);
            }
            self.hints_cap = self.hints.len();
        }
        self.hints_len = 0;
        if self.units_cap * sizeof(u32) > keep {
            if self.units.capacity() * sizeof(u32) > va_aux {
                vec_decommit_used(&mut self.units, self.units_cap * sizeof(u32), keep, va_aux);
            } else {
                vec_decommit_trunc(&mut self.units, self.units.len().min(keep_u32), keep, va_aux);
            }
            self.units_cap = self.units.len();
        }
        self.units_len = 0;
        if self.touched_cap * sizeof(u32) > keep {
            if self.touched.capacity() * sizeof(u32) > va_aux {
                vec_decommit_used(&mut self.touched, self.touched_cap * sizeof(u32), keep, va_aux);
            } else {
                vec_decommit_trunc(&mut self.touched, self.touched.len().min(keep_u32), keep, va_aux);
            }
            self.touched_cap = self.touched.len();
        }
        self.touched_len = 0;
        vec_decommit_keep(&mut self.trail_seen, keep, va_aux);
        self.trail_seen_cap = 0;
        if self.mstack_cap * sizeof(u32) > keep {
            if self.mstack.capacity() * sizeof(u32) > va_aux {
                vec_decommit_used(&mut self.mstack, self.mstack_cap * sizeof(u32), keep, va_aux);
            } else {
                vec_decommit_trunc(&mut self.mstack, self.mstack.len().min(keep_u32), keep, va_aux);
            }
            self.mstack_cap = self.mstack.len();
        }
        if self.lv_mark.len() * sizeof(u16) > keep {
            vec_decommit_keep(&mut self.lv_mark, keep, va_aux);
            self.lv_stamp = 0;
        }
        if self.lmark.len() * sizeof(u16) > keep {
            vec_decommit_keep(&mut self.lmark, keep, va_aux);
            self.lstamp = 0;
        }
        if self.probe_skip.len() * sizeof(u16) > keep {
            vec_decommit_keep(&mut self.probe_skip, keep, va_aux);
            self.probe_stamp = 0;
        }
        vec_decommit_keep(&mut self.probe_deg, keep, va_aux);
        let nc_used = self.nclauses.max(self.cl_hi);
        let wl_used = nc_used * 2 * sizeof(WLink);
        let co_used = nc_used * sizeof(u32);
        if self.wlink.capacity() * sizeof(WLink) > va_cl {
            vec_decommit_used(&mut self.wlink, wl_used, keep, va_cl);
            vec_decommit_used(&mut self.cref_of, co_used, keep, va_cl);
            self.cl_cap = 0;
        } else if wl_used > keep || self.wlink.len() > keep_wl {
            let new_cl = (self.wlink.len() >> 1).min(keep_wl >> 1).min(self.cref_of.len().min(keep_u32));
            vec_decommit_trunc(&mut self.wlink, new_cl * 2, keep, va_cl);
            vec_decommit_trunc(&mut self.cref_of, new_cl, keep, va_cl);
            self.cl_cap = new_cl;
        }
        self.cl_hi = 0;
        vec_decommit_keep(&mut self.free_clauses, keep, va_aux);
        vec_decommit_keep(&mut self.whead, keep, va_cl);
        vec_decommit_keep(&mut self.val, keep, va_aux);
        vec_decommit_keep(&mut self.vdata, keep, va_cl);
        vec_decommit_keep(&mut self.dec, keep, va_cl);
        if self.bumped_cap * sizeof(u32) > keep {
            if self.bumped.capacity() * sizeof(u32) > va_aux {
                vec_decommit_used(&mut self.bumped, self.bumped_cap * sizeof(u32), keep, va_aux);
            } else {
                vec_decommit_trunc(&mut self.bumped, self.bumped.len().min(keep_u32), keep, va_aux);
            }
            self.bumped_cap = self.bumped.len();
        }
        self.bumped_len = 0;
        if self.heap_cap * sizeof(u64) > keep {
            if self.hact.capacity() * sizeof(u64) > va_aux {
                vec_decommit_used(&mut self.hact, self.heap_cap * sizeof(u64), keep, va_aux);
            } else {
                vec_decommit_trunc(&mut self.hact, self.hact.len().min(keep_u64), keep, va_aux);
            }
            self.heap_cap = self.hact.len();
        }
        self.heap_len = 0;
        let tr_used = (self.nl >> 1) * sizeof(u32);
        if self.trail.capacity() * sizeof(u32) > va_aux {
            vec_decommit_used(&mut self.trail, tr_used, keep, va_aux);
        } else if tr_used > keep || self.trail.len() > keep_u32 {
            vec_decommit_trunc(&mut self.trail, self.trail.len().min(keep_u32), keep, va_aux);
        }
        self.trail_len = 0;
        self.phase_epoch = 1;
        self.phase_dirty = false;
        self.nl = 0;
        self.lit_mask = 0;
    }

    @cold
    fn grow_units(self: &mut Self, need: usize) {
        let cap = self.units.capacity();
        let mut nc = self.units_cap * 2;
        if nc < 64 {
            nc = 64;
        }
        if nc < need {
            nc = need;
        }
        if need > cap {
            self.units.reserve_exact(nc - self.units.len());
        } else if nc > cap {
            nc = cap;
        }
        vec_grow_zero_u32(&mut self.units, nc);
        self.units_cap = self.units.len();
    }

    @cold
    fn grow_lims(self: &mut Self, need: usize) {
        let cap = self.lims.capacity();
        let mut nc = self.lims_cap * 2;
        if nc < 256 {
            nc = 256;
        }
        if nc < need {
            nc = need;
        }
        if need > cap {
            self.lims.reserve_exact(nc - self.lims.len());
        } else if nc > cap {
            nc = cap;
        }
        vec_grow_zero_u32(&mut self.lims, nc);
        self.lims_cap = self.lims.len();
    }

    @cold
    fn grow_touched(self: &mut Self, need: usize) {
        let cap = self.touched.capacity();
        let mut nc = self.touched_cap * 2;
        if nc < 256 {
            nc = 256;
        }
        if nc < need {
            nc = need;
        }
        if need > cap {
            self.touched.reserve_exact(nc - self.touched.len());
        } else if nc > cap {
            nc = cap;
        }
        vec_grow_zero_u32(&mut self.touched, nc);
        self.touched_cap = self.touched.len();
    }

    @cold
    fn grow_learnt(self: &mut Self, need: usize) {
        let cap = self.learnt.capacity();
        let mut nc = self.learnt_cap * 2;
        if nc < 256 {
            nc = 256;
        }
        if nc < need {
            nc = need;
        }
        if need > cap {
            self.learnt.reserve_exact(nc - self.learnt.len());
        } else if nc > cap {
            nc = cap;
        }
        vec_grow_zero_u32(&mut self.learnt, nc);
        self.learnt_cap = self.learnt.len();
    }

    @cold
    fn grow_hints(self: &mut Self, need: usize) {
        let cap = self.hints.capacity();
        let mut nc = self.hints_cap * 2;
        if nc < 256 {
            nc = 256;
        }
        if nc < need {
            nc = need;
        }
        if need > cap {
            self.hints.reserve_exact(nc - self.hints.len());
        } else if nc > cap {
            nc = cap;
        }
        self.hints.resize_default(nc);
        self.hints_cap = self.hints.len();
    }

    @cold
    fn grow_mstack(self: &mut Self, need: usize) {
        let cap = self.mstack.capacity();
        let mut nc = self.mstack_cap * 2;
        if nc < 256 {
            nc = 256;
        }
        if nc < need {
            nc = need;
        }
        if need > cap {
            self.mstack.reserve_exact(nc - self.mstack.len());
        } else if nc > cap {
            nc = cap;
        }
        vec_grow_zero_u32(&mut self.mstack, nc);
        self.mstack_cap = self.mstack.len();
    }

    // Allocate decision/heap buffers once on entry to the search loop (skipped by root-only calls).
    @cold
    fn ensure_search_bufs(self: &mut Self, nv: usize) {
        let need = (nv + 1).max(64);
        if self.lims_cap == 0 {
            self.grow_lims(256);
        }
        if self.heap_cap < need {
            if self.hact.capacity() < need {
                self.hact.reserve_exact(need - self.hact.len());
            }
            self.hact.resize_default(need);
            self.heap_cap = self.hact.len();
        }
        if self.bumped_cap < need {
            if self.bumped.capacity() < need {
                self.bumped.reserve_exact(need - self.bumped.len());
            }
            vec_grow_zero_u32(&mut self.bumped, need);
            self.bumped_cap = self.bumped.len();
        }
    }

    // Allocate small initial conflict-analysis buffers on the first conflict; they grow on demand
    // instead of reserving `nv + 1` elements for every large CNF.
    @cold
    fn ensure_analyze_bufs(self: &mut Self, nv: usize) {
        let need = (nv + 1).max(64);
        if self.touched_cap == 0 {
            self.grow_touched(256);
        }
        if self.learnt_cap == 0 {
            self.grow_learnt(256);
        }
        if self.hints_cap == 0 {
            self.grow_hints(256);
        }
        if self.units_cap == 0 {
            self.grow_units(256);
        }
        if self.mstack_cap == 0 {
            self.grow_mstack(256);
        }
        if self.bumped_cap < need {
            if self.bumped.capacity() < need {
                self.bumped.reserve_exact(need - self.bumped.len());
            }
            vec_grow_zero_u32(&mut self.bumped, need);
            self.bumped_cap = self.bumped.len();
        }
        if self.heap_cap < need {
            if self.hact.capacity() < need {
                self.hact.reserve_exact(need - self.hact.len());
            }
            self.hact.resize_default(need);
            self.heap_cap = self.hact.len();
        }
        let need_ts = (nv + 63 >> 6) + 2;
        if self.trail_seen_cap < need_ts {
            if self.trail_seen.capacity() < need_ts {
                self.trail_seen.clear_copy();
                self.trail_seen.reserve_exact(need_ts);
            }
            self.trail_seen.resize_default(need_ts);
            self.trail_seen_cap = self.trail_seen.len();
        }
    }

    @cold
    fn grow_pool(self: &mut Self, need: usize) {
        let cap = self.pool.capacity();
        let mut nc = self.pool_cap * 2;
        if nc < 1024 {
            nc = 1024;
        }
        if nc < need {
            nc = need;
        }
        if need > cap {
            let alloc = (cap * 2).max(1024).max(nc);
            self.pool.reserve_exact(alloc - self.pool.len());
        } else if nc > cap {
            nc = cap;
        }
        vec_grow_zero_u32(&mut self.pool, nc);
        self.pool_cap = self.pool.len();
    }

    @cold
    fn grow_proof(self: &mut Self, need: usize) {
        let cap = self.proof.capacity();
        let mut nc = self.proof_cap * 2;
        if nc < 1024 {
            nc = 1024;
        }
        if nc < need {
            nc = need;
        }
        let soft_max = PROOF_MAX + 65536;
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
            self.proof.reserve_exact(alloc - self.proof.len());
        } else if nc > cap {
            nc = cap;
        }
        vec_grow_zero_u32(&mut self.proof, nc);
        self.proof_cap = self.proof.len();
    }

    @cold
    @noinline
    fn grow_clauses(self: &mut Self, need_c: usize) {
        let cap = (self.wlink.capacity() >> 1).min(self.cref_of.capacity());
        let mut nc = self.cl_cap * 2;
        if nc < 512 {
            nc = 512;
        }
        if nc < need_c {
            nc = need_c;
        }
        if need_c > cap {
            let alloc = (cap * 2).max(512).max(nc);
            if self.wlink.capacity() < alloc * 2 {
                self.wlink.reserve_exact(alloc * 2 - self.wlink.len());
            }
            if self.cref_of.capacity() < alloc {
                self.cref_of.reserve_exact(alloc - self.cref_of.len());
            }
        } else if nc > cap {
            nc = cap;
        }
        self.wlink.resize_default(nc * 2);
        vec_grow_zero_u32(&mut self.cref_of, nc);
        self.cl_cap = nc;
    }

    @always_inline
    fn alloc_clause(self: &mut Self) usize {
        if unlikely(self.free_clauses.len() != 0) {
            return self.free_clauses.pop().unwrap() as usize;
        }
        let c = self.nclauses;
        self.nclauses = c + 1;
        if unlikely(c >= self.cl_cap) {
            self.grow_clauses(c + 1);
        }
        return c;
    }

    // Whether variable `v` is true in the model `solve` found.
    @always_inline
    pub(package) const fn holds(self: &Self, v: u32) bool {
        let vp = self.val.as_slice();
        let idx = (v << 1) as usize;
        return likely(idx < vp.len()) && vp[idx] == V_TRUE;
    }

    // The decision level at which `solve` assigned variable `v`.
    @always_inline
    pub(package) const fn level_of(self: &Self, v: u32) u32 {
        let vd = self.vdata.as_slice();
        let vi = v as usize;
        if likely(vi < vd.len()) {
            return vd[vi].level;
        }
        return 0;
    }

    // Whether variable `v` was forced at decision level 0.
    @always_inline
    pub(package) const fn root_fixed(self: &Self, v: u32) bool {
        let vp = self.val.as_slice();
        let vd = self.vdata.as_slice();
        let vi = v as usize;
        let li = (v << 1) as usize;
        return likely(li < vp.len() && vi < vd.len()) && vp[li] != V_UNSET && vd[vi].level == 0;
    }

    // Current VSIDS activity of variable `v`.
    @always_inline
    pub(package) const fn activity(self: &Self, v: u32) u64 {
        let dp = self.dec.as_slice();
        let vi = v as usize;
        if likely(vi < dp.len()) {
            return dp[vi].act;
        }
        return 0;
    }

    // Decide `cnf` within `budget` steps: SAT_MODEL (a model, `holds`), SAT_REFUTED (`proof` derives the
    // empty clause) or SAT_ABORT.
    @cold
    fn spill_proof(self: &mut Self) {
        let lr = unsafe &mut *self.lr_spill;
        let _ = lr.replay_buf(self.proof[0..self.proof_len]);
        self.proof_len = 0;
        self.lr = self.lr_spill;
    }

    // Decide `cnf` within `budget` steps, writing an LRAT proof into `self.proof`.
    pub(package) fn solve(self: &mut Self, cnf: &Cnf, budget: u32) u8 {
        return self.solve_in(cnf, budget, true);
    }

    // Decide `cnf` within `budget` steps with root-level failed-literal probing controlled by `do_probe`.
    pub(package) fn solve_in(self: &mut Self, cnf: &Cnf, budget: u32, do_probe: bool) u8 {
        let empty = Vector::<u32>::new();
        return self.solve_prior(cnf, budget, do_probe, &empty);
    }

    // Decide `cnf` within `budget` steps, seeding initial VSIDS activity on `prior` variables in order.
    pub(package) fn solve_prior(self: &mut Self, cnf: &Cnf, budget: u32, do_probe: bool, prior: &Vector<u32>) u8 {
        self.lr = null;
        self.lr_spill = null;
        self.inc_active = false;
        self.inc_nc = 0;
        self.inc_nv = 0;
        self.inc_root_unsat = false;
        self.inc_assump_lv = 0;
        self.inc_last_assump = NONE;
        self.inc_proof_over_flag = false;
        return self.solve_core(cnf, budget, do_probe, prior);
    }

    // Decide the CNF bound to `lr` within `budget` steps: buffers up to `PROOF_SPILL` (512 KiB) so
    // `SAT_MODEL`/`SAT_ABORT` calls pay zero LRAT work, and spills online into `lr` for larger proofs.
    pub(package) fn solve_checked(self: &mut Self, lr: &mut Lrat, budget: u32, do_probe: bool) u8 {
        let empty = Vector::<u32>::new();
        return self.solve_prior_checked(lr, budget, do_probe, &empty);
    }

    // Decide the CNF bound to `lr` with initial VSIDS seeding on `prior` and hybrid buffered-to-online LRAT.
    pub(package) fn solve_prior_checked(
        self: &mut Self,
        lr: &mut Lrat,
        budget: u32,
        do_probe: bool,
        prior: &Vector<u32>,
    ) u8 {
        let cnf = unsafe &*lr.cnf;
        self.lr = null;
        self.lr_spill = lr;
        let res = self.solve_core(cnf, budget, do_probe, prior);
        if res == SAT_REFUTED && self.lr == null {
            let _ = lr.check_buf(self.proof[0..self.proof_len]);
        }
        self.lr = null;
        self.lr_spill = null;
        self.inc_active = false;
        self.inc_nc = 0;
        self.inc_nv = 0;
        self.inc_root_unsat = false;
        self.inc_assump_lv = 0;
        self.inc_last_assump = NONE;
        self.inc_proof_over_flag = false;
        return res;
    }

    fn solve_core(self: &mut Self, cnf: &Cnf, budget: u32, do_probe: bool, prior: &Vector<u32>) u8 {
        self.reset(cnf.nv);
        let nc = cnf.ends_len;
        let need_pool = cnf.pool_words;
        if unlikely(need_pool > self.pool_cap) {
            self.grow_pool(need_pool);
        }
        if unlikely(nc > self.cl_cap) {
            self.grow_clauses(nc);
        }
        let want_bins = do_probe && nc >= PROBE_MIN_CLAUSES;
        self.steps = 0;
        let mut s: u32 = 0;
        self.next_id = nc as u32 + 1;
        let ep_all = cnf.ends_slice();
        let clits = cnf.lits_slice();
        let nc_safe = nc.min(ep_all.len());
        let ep = ep_all[0..nc_safe];
        for j in 0..nc_safe {
            let e = ep[j];
            if !self.load(clits, s, e, j as u32 + 1, want_bins) {
                return SAT_REFUTED;
            }
            s = e;
        }
        self.orig_pool_end = self.pool_len as u32;
        if budget == 0 {
            return SAT_ABORT;
        }
        let c0 = self.propagate();
        if unlikely(self.steps > budget || self.proof_words > PROOF_MAX) {
            return SAT_ABORT;
        }
        if c0 != NONE {
            self.refute_at_root(c0);
            return SAT_REFUTED;
        }
        if do_probe && self.nclauses >= PROBE_MIN_CLAUSES && self.trail_len < cnf.nv as usize {
            let pr = self.probe(budget);
            if pr != PROBE_CONT {
                return pr;
            }
        }
        let nv = cnf.nv as usize;
        if unlikely(self.lims_cap == 0 || self.heap_cap <= nv || self.bumped_cap <= nv) {
            self.ensure_search_bufs(nv);
        }
        if prior.len() != 0 {
            let np = prior.len();
            let prp = prior.as_slice();
            let cnf_nv = cnf.nv;
            for j in 0..np {
                let v = prp[j];
                if v == 0 || v >= cnf_nv {
                    continue;
                }
                let vi = v as usize;
                let w = (np - j) as u64 << 2;
                let mut na = w;
                let mut hp = NONE;
                let mut unset = false;
                {
                    let dp = self.dec.as_mut_slice();
                    let vp = self.val.as_slice();
                    let bp = self.bumped.as_mut_slice();
                    if likely(vi < dp.len() && vi << 1 < vp.len()) {
                        let d = &mut dp[vi];
                        let cur_a = d.act;
                        if cur_a == 0 {
                            let bl = self.bumped_len;
                            if likely(bl < bp.len()) {
                                bp[bl] = v;
                            }
                            self.bumped_len = bl + 1;
                        }
                        if w > cur_a {
                            d.act = w;
                        } else {
                            na = cur_a;
                        }
                        if vp[vi << 1] == V_UNSET {
                            unset = true;
                            hp = d.hpos;
                        }
                    }
                }
                if unset {
                    let kv = na << HVAR_SHIFT | HVAR_MASK ^ v as u64;
                    if hp == NONE {
                        self.heap_push_key(kv);
                    } else {
                        self.heap_up_key(hp, kv);
                    }
                }
            }
        }
        return self.search(budget);
    }

    fn search(self: &mut Self, budget: u32) u8 {
        let mut luby_u: u32 = 1;
        let mut luby_v: u32 = 1;
        let mut left = RESTART_UNIT;
        for _k in 0..budget {
            let c = self.propagate();
            if unlikely(self.steps > budget || self.proof_words > PROOF_MAX) {
                return SAT_ABORT;
            }
            if c != NONE {
                if unlikely(self.lims_len == 0) {
                    self.refute_at_root(c);
                    return SAT_REFUTED;
                }
                self.conflicts += 1;
                let _ = self.analyze(c);
                left = left.saturating_sub(1);
                continue;
            }
            if unlikely(left == 0) {
                // Luby: (u, v) -> (u & -u == v) ? (u + 1, 1) : (u, 2v).
                if (luby_u & luby_u.wrapping_neg()) == luby_v {
                    luby_u += 1;
                    luby_v = 1;
                } else {
                    luby_v = luby_v.saturating_mul(2);
                }
                left = RESTART_UNIT.saturating_mul(luby_v);
                self.backtrack(0);
                if unlikely(self.conflicts >= self.next_reduce) {
                    self.reduce_db();
                }
                continue;
            }
            if unlikely(self.conflicts >= self.next_reduce) {
                self.reduce_db();
            }
            let v = self.pick_var();
            if unlikely(v == NONE) {
                return SAT_MODEL;
            }
            if unlikely(self.lims_len == self.lims_cap) {
                self.grow_lims(self.lims_len + 1);
            }
            self.lims[self.lims_len] = self.trail_len as u32;
            self.lims_len += 1;
            let vi = v as usize;
            let sign: u32 = pick(self.dec[vi].phase_epoch == self.phase_epoch, self.dec[vi].phase, 1u32);
            self.assign_no_reason(v << 1 | sign);
        }
        return SAT_ABORT;
    }

    // Empty state for `nv` variables: buffers stay allocated, with sparse reset of activity/heap/phase.
    fn reset(self: &mut Self, nv: u32) {
        self.cl_hi = self.cl_hi.max(self.nclauses);
        self.nclauses = 0;
        self.free_clauses.clear_copy();
        self.orig_pool_end = 0;
        self.pool_hi = self.pool_hi.max(self.pool_len);
        self.pool_len = 0;
        self.learnt_crefs.clear_copy();
        self.orig_bins.clear_copy();
        let nl = 2 * nv as usize;
        let nl_pow2 = next_pow2_sat(nl);
        vec_simd_fill_u32(&mut self.whead, nl_pow2, NONE);
        self.nl = nl;
        self.lit_mask = (nl_pow2 - 1) as u32;
        if self.cl_cap == 0 {
            self.cl_cap = (self.wlink.len() >> 1).min(self.cref_of.len());
        }
        vec_simd_fill_u8(&mut self.val, nl_pow2, V_UNSET);
        let n = nv as usize;
        if self.vdata.len() < n {
            self.vdata.resize_default(n);
        }
        if self.trail.len() < n {
            vec_grow_zero_u32(&mut self.trail, n);
        }
        let hpp = self.hact.as_slice();
        let dp = self.dec.as_mut_slice();
        let hlen = self.heap_len;
        for hj in 0..hlen {
            dp[(hpp[hj] ^ HVAR_MASK) as usize & HVAR_MASK as usize].hpos = NONE;
        }
        self.heap_len = 0;
        let bmp = self.bumped.as_slice();
        let blen = self.bumped_len;
        for bj in 0..blen {
            dp[bmp[bj] as usize].act = 0;
        }
        self.bumped_len = 0;
        if self.dec.len() < n {
            self.dec.resize_default(n);
        }
        if self.phase_dirty {
            self.phase_epoch = self.phase_epoch.wrapping_add(1);
            if unlikely(self.phase_epoch == 0) {
                let dn = self.dec.len();
                let dp2 = self.dec.as_mut_slice();
                for j in 0..dn {
                    dp2[j].phase_epoch = 0;
                }
                self.phase_epoch = 1;
            }
            self.phase_dirty = false;
        }
        self.proof_cap = self.proof.len();
        self.proof_len = 0;
        self.proof_words = 0;
        self.cursor = 0;
        self.trail_len = 0;
        self.lims_len = 0;
        self.touched_len = 0;
        self.learnt_len = 0;
        self.hints_len = 0;
        self.units_len = 0;
        self.reduce_cands.clear_copy();
        self.qhead = 0;
        self.inc = 1;
        self.conflicts = 0;
        self.next_reduce = REDUCE_INIT;
        self.reduce_inc = REDUCE_INIT;
        self.next_id = 1;
        self.inc_active = false;
        self.inc_nv = 0;
        self.inc_nc = 0;
        self.inc_root_unsat = false;
        self.inc_assump_lv = 0;
        self.inc_last_assump = NONE;
        self.inc_proof_over_flag = false;
    }

    // Drop any live incremental SAT session.
    pub(package) const fn inc_reset(self: &mut Self) {
        self.inc_active = false;
        self.inc_nv = 0;
        self.inc_nc = 0;
        self.inc_root_unsat = false;
        self.inc_assump_lv = 0;
        self.inc_last_assump = NONE;
        self.inc_proof_over_flag = false;
    }

    // Decision level of forced root/assumption assignments in the last `SAT_MODEL` result.
    pub(package) const fn root_level(self: &Self) u32 {
        return self.inc_assump_lv;
    }

    // Slice of the current proof buffer (used by `Kernel::covered_inc`).
    pub(package) const fn proof_slice(self: &Self) []u32 {
        return self.proof[0..self.proof_len];
    }

    pub(package) const fn inc_proof_over(self: &Self) bool {
        return self.inc_proof_over_flag;
    }

    // Emit a 3-word origin clause record `(cid, LRAT_ORIG_TAG, cnf_idx)` into `self.proof`.
    fn emit_orig(self: &mut Self, cid: u32, cnf_idx: u32) {
        let need = self.proof_len + 3;
        if unlikely(need > self.proof_cap) {
            self.grow_proof(need);
        }
        let pf = self.proof.as_mut_slice();
        let pw = self.proof_len;
        pf[pw] = cid;
        pf[pw + 1] = LRAT_ORIG_TAG;
        pf[pw + 2] = cnf_idx;
        self.proof_len = pw + 3;
        self.proof_words = self.proof_len;
    }

    // Grow per-variable/per-literal incremental tables from `self.inc_nv` to `new_nv`,
    // preserving all assignments, watches, activities, and learned clauses on `[0..old_nv)`.
    fn grow_vars_inc(self: &mut Self, new_nv: u32) {
        let old_nv = self.inc_nv as usize;
        let old_nl = 2 * old_nv;
        let new_n = new_nv as usize;
        let new_nl = 2 * new_n;
        let new_nl_pow2 = next_pow2_sat(new_nl);
        let old_wh_len = self.whead.len();
        if old_wh_len < new_nl_pow2 {
            self.whead.reserve(new_nl_pow2 - old_wh_len);
            while self.whead.len() < new_nl_pow2 {
                self.whead.push(NONE);
            }
        }
        let wh_end = old_wh_len.min(new_nl);
        if old_nl < wh_end {
            let wp = self.whead.index_range_mut(old_nl..wh_end);
            for i in 0..wp.len() {
                wp[i] = NONE;
            }
        }
        if self.cl_cap == 0 {
            self.cl_cap = (self.wlink.len() >> 1).min(self.cref_of.len());
        }
        let old_val_len = self.val.len();
        if old_val_len < new_nl_pow2 {
            self.val.reserve(new_nl_pow2 - old_val_len);
            while self.val.len() < new_nl_pow2 {
                self.val.push(V_UNSET);
            }
        }
        let val_end = old_val_len.min(new_nl);
        if old_nl < val_end {
            let vp = self.val.index_range_mut(old_nl..val_end);
            for i in 0..vp.len() {
                vp[i] = V_UNSET;
            }
        }
        let old_vd_len = self.vdata.len();
        if old_vd_len < new_n {
            self.vdata.resize_default(new_n);
        }
        let vd_end = old_vd_len.min(new_n);
        if old_nv < vd_end {
            let vdp = self.vdata.index_range_mut(old_nv..vd_end);
            for i in 0..vdp.len() {
                vdp[i] = VarData::default();
            }
        }
        let old_dec_len = self.dec.len();
        if old_dec_len < new_n {
            self.dec.resize_default(new_n);
        }
        let dec_end = old_dec_len.min(new_n);
        if old_nv < dec_end {
            let dp = self.dec.index_range_mut(old_nv..dec_end);
            for i in 0..dp.len() {
                dp[i] = DecVar::default();
            }
        }
        if self.trail.len() < new_n {
            vec_grow_zero_u32(&mut self.trail, new_n);
        }
        let old_lm_len = self.lmark.len();
        if old_lm_len < new_nl {
            vec_grow_zero_u16(&mut self.lmark, new_nl);
        }
        let lm_end = old_lm_len.min(new_nl);
        if old_nl < lm_end {
            let lmp = self.lmark.index_range_mut(old_nl..lm_end);
            for i in 0..lmp.len() {
                lmp[i] = 0;
            }
        }
        self.nl = new_nl;
        self.lit_mask = (new_nl_pow2 - 1) as u32;
        self.inc_nv = new_nv;
        if self.cursor as usize > old_nv {
            self.cursor = old_nv as u32;
        }
        if unlikely(self.lims_cap == 0 || self.heap_cap <= new_n || self.bumped_cap <= new_n) {
            self.ensure_search_bufs(new_n);
        }
    }

    // Load one delta clause `[s, e)` with proof id `id` at level 0 in incremental mode, preserving
    // the 2-watched-literal invariant when some literals are already assigned at level 0.
    fn inc_load_clause(self: &mut Self, clits: []u32, s: u32, e: u32, id: u32) bool {
        let raw = e - s;
        if raw == 0 {
            self.step0(id);
            return false;
        }
        if raw == 1 {
            return self.load_unit(clits[s as usize], id);
        }
        if raw == 2 {
            let a = clits[s as usize];
            let b = clits[(s + 1) as usize];
            if a == (b ^ 1) {
                return true;
            }
            if a == b {
                return self.load_unit(a, id);
            }
            let va = self.val[a as usize];
            let vb = self.val[b as usize];
            if va == V_TRUE || vb == V_TRUE {
                return true;
            }
            if va == V_UNSET && vb == V_UNSET {
                let _ = self.add_binary(a, b, id);
                return true;
            }
            if va == V_UNSET || vb == V_UNSET {
                let (u0, f0) = pick(va == V_UNSET, (a, b), (b, a));
                let uid = self.next_id;
                self.next_id += 1;
                let need = self.proof_len + 6;
                if unlikely(need > self.proof_cap) {
                    self.grow_proof(need);
                }
                let pw = self.proof_len;
                {
                    let pf = self.proof.as_mut_slice();
                    let vd = self.vdata.as_slice();
                    pf[pw] = uid;
                    pf[pw + 1] = 1;
                    pf[pw + 2] = u0;
                    pf[pw + 3] = 2;
                    pf[pw + 4] = vd[(f0 >> 1) as usize].aux;
                    pf[pw + 5] = id;
                }
                self.proof_len = pw + 6;
                self.proof_words = self.proof_len;
                self.assign_no_reason(u0);
                self.vdata.index_mut((u0 >> 1) as usize).aux = uid;
                return true;
            }
            if unlikely(self.units_cap < 3) {
                self.grow_units(3);
            }
            {
                let uout = self.units.as_mut_slice();
                let vd = self.vdata.as_slice();
                uout[0] = vd[(a >> 1) as usize].aux;
                uout[1] = vd[(b >> 1) as usize].aux;
                uout[2] = id;
            }
            self.units_len = 3;
            self.empty_step();
            return false;
        }
        if raw == 3 {
            let a = clits[s as usize];
            let b = clits[(s + 1) as usize];
            let c = clits[(s + 2) as usize];
            if a == (b ^ 1) || a == (c ^ 1) || b == (c ^ 1) {
                return true;
            }
            if a != b && a != c && b != c {
                let va = self.val[a as usize];
                let vb = self.val[b as usize];
                let vc = self.val[c as usize];
                if va == V_TRUE || vb == V_TRUE || vc == V_TRUE {
                    return true;
                }
                let nu = (va == V_UNSET) as u32 + (vb == V_UNSET) as u32 + (vc == V_UNSET) as u32;
                if nu >= 2 {
                    let start = self.pool_len;
                    let lbase = start + HDR_WORDS;
                    {
                        let pp = self.pool.as_mut_slice();
                        if va == V_UNSET && vb == V_UNSET {
                            pp[lbase] = a;
                            pp[lbase + 1] = b;
                            pp[lbase + 2] = c;
                        } else if va == V_UNSET {
                            pp[lbase] = a;
                            pp[lbase + 1] = c;
                            pp[lbase + 2] = b;
                        } else {
                            pp[lbase] = b;
                            pp[lbase + 1] = c;
                            pp[lbase + 2] = a;
                        }
                    }
                    self.pool_len = lbase + 3;
                    let _ = self.add_long_clause(start as u32, 3, id, 0);
                    return true;
                }
            }
        }
        if unlikely(self.lmark.len() < self.nl) {
            vec_grow_zero_u16(&mut self.lmark, self.nl);
        }
        self.lstamp = self.lstamp.wrapping_add(1);
        if unlikely(self.lstamp == 0) {
            zero_vec(&mut self.lmark);
            self.lstamp = 1;
        }
        let st = self.lstamp;
        let start = self.pool_len;
        let lbase = start + HDR_WORDS;
        let mut p = lbase;
        let mut n_unset: usize = 0;
        let mut u0_pos: usize = 0;
        let mut u1_pos: usize = 0;
        {
            let lmp = self.lmark.as_mut_slice();
            let pp = self.pool.as_mut_slice();
            let vp = self.val.as_slice();
            for j in s..e {
                let l = clits[j as usize];
                if lmp[(l ^ 1) as usize] == st {
                    return true;
                }
                if lmp[l as usize] != st {
                    lmp[l as usize] = st;
                    let lv = vp[l as usize];
                    if lv == V_TRUE {
                        return true;
                    }
                    if lv == V_UNSET {
                        if n_unset == 0 {
                            u0_pos = p - lbase;
                        } else if n_unset == 1 {
                            u1_pos = p - lbase;
                        }
                        n_unset += 1;
                    }
                    pp[p] = l;
                    p += 1;
                }
            }
        }
        let n = p - lbase;
        if n == 0 {
            self.step0(id);
            return false;
        }
        if n == 1 {
            return self.load_unit(self.pool[lbase], id);
        }
        if n_unset == 0 {
            if unlikely(self.units_cap <= n) {
                self.grow_units(n + 1);
            }
            {
                let uout = self.units.as_mut_slice();
                let pp = self.pool.as_slice();
                let vd = self.vdata.as_slice();
                for j in 0..n {
                    uout[j] = vd[(pp[lbase + j] >> 1) as usize].aux;
                }
                uout[n] = id;
            }
            self.units_len = n + 1;
            self.empty_step();
            return false;
        }
        if n_unset == 1 {
            let u0 = self.pool[lbase + u0_pos];
            let uid = self.next_id;
            self.next_id += 1;
            let need = self.proof_len + 4 + n;
            if unlikely(need > self.proof_cap) {
                self.grow_proof(need);
            }
            {
                let pf = self.proof.as_mut_slice();
                let pp = self.pool.as_slice();
                let vd = self.vdata.as_slice();
                let mut pw = self.proof_len;
                pf[pw] = uid;
                pf[pw + 1] = 1;
                pf[pw + 2] = u0;
                pf[pw + 3] = n as u32;
                pw += 4;
                for j in 0..n {
                    if j != u0_pos {
                        pf[pw] = vd[(pp[lbase + j] >> 1) as usize].aux;
                        pw += 1;
                    }
                }
                pf[pw] = id;
                self.proof_len = pw + 1;
                self.proof_words = self.proof_len;
            }
            self.assign_no_reason(u0);
            self.vdata[(u0 >> 1) as usize].aux = uid;
            return true;
        }
        // Place two `V_UNSET` literals at watched positions 0 and 1 (`u0_pos < u1_pos` always).
        if u0_pos != 0 {
            let tmp = self.pool[lbase];
            self.pool[lbase] = self.pool[lbase + u0_pos];
            self.pool[lbase + u0_pos] = tmp;
        }
        if u1_pos != 1 {
            let tmp = self.pool[lbase + 1];
            self.pool[lbase + 1] = self.pool[lbase + u1_pos];
            self.pool[lbase + u1_pos] = tmp;
        }
        if n == 2 {
            let _ = self.add_binary(self.pool[lbase], self.pool[lbase + 1], id);
            return true;
        }
        self.pool_len = p;
        let _ = self.add_long_clause(start as u32, n as u32, id, 0);
        return true;
    }

    // Incrementally sync delta variables/clauses from `cnf` (session generation `gen`) and solve
    // under optional single assumption literal `assump` (or `NONE`), preserving learned clauses,
    // watches, VSIDS activities, and level-0 units across calls.
    pub(package) fn solve_inc(self: &mut Self, cnf: &Cnf, gen: u32, assump: u32, budget: u32) u8 {
        self.lr = null;
        self.lr_spill = null;
        self.steps = 0;
        self.inc_proof_over_flag = false;
        let fresh = !self.inc_active || self.inc_gen != gen || self.inc_nc > cnf.ends_len || self.inc_nv > cnf.nv;
        if fresh {
            self.reset(cnf.nv);
            self.inc_active = true;
            self.inc_gen = gen;
            self.inc_nv = cnf.nv;
            self.inc_nc = 0;
            self.inc_root_unsat = false;
            self.inc_assump_lv = 0;
            self.inc_last_assump = assump;
        } else {
            if self.lims_len > 0 {
                let keep = self.lims[0] as usize;
                self.unwind_trail(keep, 0, false);
            }
            if self.phase_dirty {
                self.phase_epoch = self.phase_epoch.wrapping_add(1);
                if unlikely(self.phase_epoch == 0) {
                    let dn = self.dec.len();
                    let dp2 = self.dec.as_mut_slice();
                    for j in 0..dn {
                        dp2[j].phase_epoch = 0;
                    }
                    self.phase_epoch = 1;
                }
                self.phase_dirty = false;
            }
            if self.heap_len != 0 || self.bumped_len != 0 {
                let hpp = self.hact.as_slice();
                let dp = self.dec.as_mut_slice();
                let hlen = self.heap_len;
                for hj in 0..hlen {
                    dp[(hpp[hj] ^ HVAR_MASK) as usize & HVAR_MASK as usize].hpos = NONE;
                }
                self.heap_len = 0;
                let bmp = self.bumped.as_slice();
                let blen = self.bumped_len;
                for bj in 0..blen {
                    dp[bmp[bj] as usize].act = 0;
                }
                self.bumped_len = 0;
                self.inc = 1;
                self.cursor = 0;
            }
            self.inc_last_assump = assump;
            if cnf.nv > self.inc_nv {
                self.grow_vars_inc(cnf.nv);
            }
        }
        if self.inc_root_unsat {
            return SAT_REFUTED;
        }
        let nc = cnf.ends_len;
        if nc > self.inc_nc {
            let ep = cnf.ends_slice();
            let prev_lits = if self.inc_nc == 0 {
                0usize
            } else {
                ep[self.inc_nc - 1] as usize
            };
            let delta_lits = cnf.lits_len - prev_lits;
            let delta_cls = nc - self.inc_nc;
            let need_pool = self.pool_len + delta_lits + delta_cls * HDR_WORDS + 16;
            if unlikely(need_pool > self.pool_cap) {
                self.grow_pool(need_pool);
            }
            if unlikely(self.nclauses + delta_cls > self.cl_cap) {
                self.grow_clauses(self.nclauses + delta_cls);
            }
            let clits = cnf.lits_slice();
            let mut s: u32 = if self.inc_nc == 0 {
                0u32
            } else {
                ep[self.inc_nc - 1]
            };
            for j in self.inc_nc..nc {
                let e = ep[j];
                let cid = self.next_id;
                self.next_id += 1;
                self.emit_orig(cid, j as u32);
                if !self.inc_load_clause(clits, s, e, cid) {
                    self.inc_root_unsat = true;
                    self.inc_nc = j + 1;
                    return SAT_REFUTED;
                }
                s = e;
            }
            if fresh {
                self.orig_pool_end = self.pool_len as u32;
            }
            self.inc_nc = nc;
        }
        if budget == 0 {
            return SAT_ABORT;
        }
        let c0 = self.propagate();
        if unlikely(self.steps > budget || self.proof_words > PROOF_MAX) {
            self.inc_proof_over_flag = self.proof_words > PROOF_MAX;
            return SAT_ABORT;
        }
        if c0 != NONE {
            self.refute_at_root(c0);
            self.inc_root_unsat = true;
            return SAT_REFUTED;
        }
        if assump != NONE && self.val[assump as usize] == V_FALSE {
            return SAT_REFUTED;
        }
        let nv = cnf.nv as usize;
        if unlikely(self.lims_cap == 0 || self.heap_cap <= nv || self.bumped_cap <= nv) {
            self.ensure_search_bufs(nv);
        }
        return self.search_assuming(assump, budget);
    }

    fn search_assuming(self: &mut Self, assump: u32, budget: u32) u8 {
        let mut luby_u: u32 = 1;
        let mut luby_v: u32 = 1;
        let mut left = RESTART_UNIT;
        self.inc_assump_lv = 0;
        if assump != NONE && self.val[assump as usize] == V_UNSET {
            if unlikely(self.lims_len == self.lims_cap) {
                self.grow_lims(self.lims_len + 1);
            }
            self.lims[self.lims_len] = self.trail_len as u32;
            self.lims_len += 1;
            self.assign_no_reason(assump);
            self.inc_assump_lv = 1;
        }
        for _k in 0..budget {
            let c = self.propagate();
            if unlikely(self.steps > budget || self.proof_words > PROOF_MAX) {
                self.inc_proof_over_flag = self.proof_words > PROOF_MAX;
                return SAT_ABORT;
            }
            if c != NONE {
                if unlikely(self.lims_len == 0) {
                    self.refute_at_root(c);
                    self.inc_root_unsat = true;
                    return SAT_REFUTED;
                }
                self.conflicts += 1;
                let _ = self.analyze(c);
                left = left.saturating_sub(1);
                if self.lims_len == 0 && assump != NONE && self.val[assump as usize] == V_FALSE {
                    return SAT_REFUTED;
                }
                continue;
            }
            if self.lims_len == 0 && assump != NONE {
                let av = self.val[assump as usize];
                if av == V_FALSE {
                    return SAT_REFUTED;
                }
                if av == V_UNSET {
                    if unlikely(self.lims_len == self.lims_cap) {
                        self.grow_lims(self.lims_len + 1);
                    }
                    self.lims[self.lims_len] = self.trail_len as u32;
                    self.lims_len += 1;
                    self.assign_no_reason(assump);
                    self.inc_assump_lv = 1;
                    continue;
                }
                self.inc_assump_lv = 0;
            }
            if unlikely(left == 0) {
                if (luby_u & luby_u.wrapping_neg()) == luby_v {
                    luby_u += 1;
                    luby_v = 1;
                } else {
                    luby_v = luby_v.saturating_mul(2);
                }
                left = RESTART_UNIT.saturating_mul(luby_v);
                self.backtrack(0);
                if unlikely(self.conflicts >= self.next_reduce) {
                    self.reduce_db();
                }
                continue;
            }
            if unlikely(self.conflicts >= self.next_reduce) {
                self.reduce_db();
            }
            let v = self.pick_var();
            if unlikely(v == NONE) {
                return SAT_MODEL;
            }
            if unlikely(self.lims_len == self.lims_cap) {
                self.grow_lims(self.lims_len + 1);
            }
            self.lims[self.lims_len] = self.trail_len as u32;
            self.lims_len += 1;
            let vi = v as usize;
            let sign: u32 = pick(self.dec[vi].phase_epoch == self.phase_epoch, self.dec[vi].phase, 1u32);
            self.assign_no_reason(v << 1 | sign);
        }
        return SAT_ABORT;
    }

    fn load_unit(self: &mut Self, l: u32, id: u32) bool {
        let lv = self.val[l as usize];
        if lv == V_TRUE {
            return true;
        }
        if lv == V_FALSE {
            if unlikely(self.units_cap < 2) {
                self.grow_units(2);
            }
            self.units[0] = self.vdata[(l >> 1) as usize].aux;
            self.units[1] = id;
            self.units_len = 2;
            self.empty_step();
            return false;
        }
        self.assign_no_reason(l);
        self.vdata[(l >> 1) as usize].aux = id;
        return true;
    }

    // Clause [s, e) of `clits` with proof id `id`: dropped when it holds both a literal and its negation,
    // assigned at level 0 when it is a unit. False when it refutes the clauses loaded before (the
    // proof then ends with the empty clause).
    fn load(self: &mut Self, clits: []u32, s: u32, e: u32, id: u32, want_bins: bool) bool {
        let su = s as usize;
        let eu = e as usize;
        if unlikely(su > eu || eu > clits.len()) {
            return true;
        }
        let cl = clits[su..eu];
        let raw = cl.len();
        if raw == 2 {
            let l0 = cl[0];
            let l1 = cl[1];
            if l0 == (l1 ^ 1) {
                return true;
            }
            if l0 != l1 {
                let _ = self.add_binary(l0, l1, id);
                if want_bins {
                    self.orig_bins.push(l0 as u64 << 32 | l1 as u64);
                }
                return true;
            }
            return self.load_unit(l0, id);
        }
        let start = self.pool_len;
        if raw == 3 {
            let l0 = cl[0];
            let l1 = cl[1];
            let l2 = cl[2];
            if l0 == (l1 ^ 1) || l0 == (l2 ^ 1) || l1 == (l2 ^ 1) {
                return true;
            }
            if l0 != l1 && l0 != l2 && l1 != l2 {
                let lbase = start + HDR_WORDS;
                let pp = self.pool.as_mut_slice();
                if likely(lbase + 2 < pp.len()) {
                    pp[start + HDR_CID] = id;
                    pp[start + HDR_META] = 0;
                    pp[start + HDR_LEN] = 3;
                    pp[lbase] = l0;
                    pp[lbase + 1] = l1;
                    pp[lbase + 2] = l2;
                }
                self.pool_len = lbase + 3;
                let c = self.alloc_clause();
                let wh = self.whead.as_mut_slice();
                let wl = self.wlink.as_mut_slice();
                let co = self.cref_of.as_mut_slice();
                let wn = (c << 1) as u32;
                let w0 = c << 1;
                let i0 = l0 as usize;
                let i1 = l1 as usize;
                if likely(i0 < wh.len() && i1 < wh.len() && w0 + 1 < wl.len() && w0 < wl.len() && c < co.len()) {
                    wl[w0] = WLink { next: wh[i0], blk: l1 };
                    wh[i0] = wn;
                    wl[w0 + 1] = WLink { next: wh[i1], blk: l0 };
                    wh[i1] = wn | 1;
                    co[c] = start as u32;
                }
                return true;
            }
        }
        if raw == 1 {
            return self.load_unit(cl[0], id);
        }
        if unlikely(self.lmark.len() < self.nl) {
            vec_grow_zero_u16(&mut self.lmark, self.nl);
        }
        self.lstamp = self.lstamp.wrapping_add(1);
        if unlikely(self.lstamp == 0) {
            zero_vec(&mut self.lmark);
            self.lstamp = 1;
        }
        let st = self.lstamp;
        let lbase = start + HDR_WORDS;
        let mut p = lbase;
        {
            let lmp = self.lmark.as_mut_slice();
            let pp = self.pool.as_mut_slice();
            for j in 0..raw {
                let l = cl[j];
                if lmp[(l ^ 1) as usize] == st {
                    return true;
                }
                if lmp[l as usize] != st {
                    lmp[l as usize] = st;
                    pp[p] = l;
                    p += 1;
                }
            }
        }
        let n = (p - lbase) as u32;
        if n == 0 {
            self.step0(id);
            return false;
        }
        if n == 1 {
            return self.load_unit(self.pool[lbase], id);
        }
        if n == 2 {
            let l0 = self.pool[lbase];
            let l1 = self.pool[lbase + 1];
            let _ = self.add_binary(l0, l1, id);
            if want_bins {
                self.orig_bins.push(l0 as u64 << 32 | l1 as u64);
            }
            return true;
        }
        self.pool_len = p;
        let _ = self.add_long_clause(start as u32, n, id, 0);
        return true;
    }

    // The proof step that derives the empty clause from the hint `id`, itself empty.
    fn step0(self: &mut Self, id: u32) {
        if unlikely(self.units_cap < 1) {
            self.grow_units(1);
        }
        self.units[0] = id;
        self.units_len = 1;
        self.empty_step();
    }

    // The empty clause, from the hints in `units`.
    fn empty_step(self: &mut Self) {
        let nu = self.units_len;
        let need = self.proof_len + 3 + nu;
        if self.lr == null && self.lr_spill != null && unlikely(need > PROOF_SPILL) {
            self.spill_proof();
        }
        if self.lr != null {
            let id = self.next_id;
            self.next_id += 1;
            let lr = unsafe &mut *self.lr;
            let empty: [u32; 0] = [];
            if lr.step_begin(id, empty) {
                let up = self.units.as_slice();
                for j in 0..nu {
                    lr.step_hint(up[j], id);
                }
                let _ = lr.step_end(empty);
            }
            self.proof_words += 3 + nu;
            return;
        }
        if unlikely(need > self.proof_cap) {
            self.grow_proof(need);
        }
        let mut p = self.proof_len;
        let pf = self.proof.as_mut_slice();
        let up = self.units.as_slice();
        pf[p] = self.next_id;
        self.next_id += 1;
        pf[p + 1] = 0;
        pf[p + 2] = nu as u32;
        p += 3;
        for j in 0..nu {
            pf[p + j] = up[j];
        }
        self.proof_len = p + nu;
        self.proof_words = self.proof_len;
        if self.lr_spill == null {
            self.proof.truncate_copy(self.proof_len);
            self.proof_cap = self.proof_len;
        }
    }

    @always_inline
    fn add_binary(self: &mut Self, l0: u32, l1: u32, id: u32) u32 {
        let c = self.alloc_clause();
        let wh = self.whead.as_mut_slice();
        let wl = self.wlink.as_mut_slice();
        let co = self.cref_of.as_mut_slice();
        let base = (c << 1) as u32;
        let w0 = c << 1;
        let i0 = l0 as usize;
        let i1 = l1 as usize;
        if likely(i0 < wh.len() && i1 < wh.len() && w0 + 1 < wl.len() && w0 < wl.len() && c < co.len()) {
            wl[w0] = WLink { next: wh[i0], blk: BIN_WATCH_BIT | l1 };
            wh[i0] = base;
            wl[w0 + 1] = WLink { next: wh[i1], blk: BIN_WATCH_BIT | l0 };
            wh[i1] = base | 1;
            co[c] = id;
        }
        return id;
    }

    @always_inline
    fn add_long_clause(self: &mut Self, start: u32, n: u32, id: u32, clause_lbd: u16) u32 {
        let c = self.alloc_clause();
        let base = start as usize;
        let pp = self.pool.as_mut_slice();
        if unlikely(base + HDR_WORDS + 1 >= pp.len()) {
            return start;
        }
        pp[base + HDR_CID] = id;
        pp[base + HDR_META] = clause_lbd; // CF_LIVE == 0 in upper 16 bits
        pp[base + HDR_LEN] = n;
        let l0 = pp[base + HDR_WORDS];
        let l1 = pp[base + HDR_WORDS + 1];
        let wh = self.whead.as_mut_slice();
        let wl = self.wlink.as_mut_slice();
        let co = self.cref_of.as_mut_slice();
        let wn = (c << 1) as u32;
        let w0 = c << 1;
        let i0 = l0 as usize;
        let i1 = l1 as usize;
        if likely(i0 < wh.len() && i1 < wh.len() && w0 + 1 < wl.len() && w0 < wl.len() && c < co.len()) {
            wl[w0] = WLink { next: wh[i0], blk: l1 };
            wh[i0] = wn;
            wl[w0 + 1] = WLink { next: wh[i1], blk: l0 };
            wh[i1] = wn | 1;
            co[c] = start;
        }
        return start;
    }

    @always_inline
    fn assign(self: &mut Self, l: u32, r: u32) {
        let v = (l >> 1) as usize;
        let vp = self.val.as_mut_slice();
        if likely((v << 1 | 1) < vp.len()) {
            vp[l as usize] = V_TRUE;
            vp[(l ^ 1) as usize] = V_FALSE;
        }
        let lv = self.lims_len as u32;
        let tn = self.trail_len;
        let d = &mut self.vdata[v];
        d.level = lv;
        d.reason = r;
        d.tpos_seen = tn as u32;
        self.trail[tn] = l;
        self.trail_len = tn.wrapping_add(1);
        if unlikely(lv == 0 && r != NONE) {
            self.unit_step(l, r);
        }
    }

    @always_inline
    const fn assign_no_reason(self: &mut Self, l: u32) {
        let v = (l >> 1) as usize;
        let vp = self.val.as_mut_slice();
        if likely((v << 1 | 1) < vp.len()) {
            vp[l as usize] = V_TRUE;
            vp[(l ^ 1) as usize] = V_FALSE;
        }
        let lv = self.lims_len as u32;
        let tn = self.trail_len;
        let d = &mut self.vdata[v];
        d.level = lv;
        d.reason = NONE;
        d.tpos_seen = tn as u32;
        self.trail[tn] = l;
        self.trail_len = tn.wrapping_add(1);
    }

    @always_inline
    fn assign_bin(self: &mut Self, l: u32, other: u32, cid: u32) {
        let v = (l >> 1) as usize;
        let vp = self.val.as_mut_slice();
        if likely((v << 1 | 1) < vp.len()) {
            vp[l as usize] = V_TRUE;
            vp[(l ^ 1) as usize] = V_FALSE;
        }
        let lv = self.lims_len as u32;
        let tn = self.trail_len;
        let d = &mut self.vdata[v];
        d.level = lv;
        d.reason = BIN_REASON_BIT | other;
        d.tpos_seen = tn as u32;
        d.aux = cid;
        self.trail[tn] = l;
        self.trail_len = tn.wrapping_add(1);
        if unlikely(lv == 0) {
            self.unit_step_bin(l, other, cid);
        }
    }

    // The unit clause of `l`, propagated at level 0 by long clause `r`: its hints are the units of `r`'s
    // other literals, then `r`.
    @cold
    @noinline
    fn unit_step(self: &mut Self, l: u32, r: u32) {
        let id = self.next_id;
        self.next_id += 1;
        let s = r as usize + HDR_WORDS;
        let n = self.pool[r as usize + HDR_LEN] as usize;
        let need = self.proof_len + 4 + n;
        if self.lr == null && self.lr_spill != null && unlikely(need > PROOF_SPILL) {
            self.spill_proof();
        }
        if self.lr != null {
            let lr = unsafe &mut *self.lr;
            let lit = [l];
            if lr.step_begin(id, lit) {
                let pp = self.pool.as_slice();
                let vd = self.vdata.as_slice();
                for j in s..s + n {
                    let m = pp[j];
                    if m != l {
                        lr.step_hint(vd[(m >> 1) as usize].aux, id);
                    }
                }
                lr.step_hint(pp[r as usize + HDR_CID], id);
                let _ = lr.step_end(lit);
            }
            self.proof_words += 4 + n;
        } else {
            if unlikely(need > self.proof_cap) {
                self.grow_proof(need);
            }
            let pf = self.proof.as_mut_slice();
            let pp = self.pool.as_slice();
            let vd = self.vdata.as_slice();
            let mut p = self.proof_len;
            pf[p] = id;
            pf[p + 1] = 1;
            pf[p + 2] = l;
            pf[p + 3] = n as u32;
            p += 4;
            for j in s..s + n {
                let m = pp[j];
                if m != l {
                    pf[p] = vd[(m >> 1) as usize].aux;
                    p += 1;
                }
            }
            pf[p] = pp[r as usize + HDR_CID];
            self.proof_len = p + 1;
            self.proof_words = self.proof_len;
        }
        let vi = (l >> 1) as usize;
        self.vdata[vi].aux = id;
        self.vdata[vi].reason = NONE;
    }

    // The unit clause of `l`, propagated at level 0 by binary clause `(l, other)` of proof id `cid`.
    @cold
    @noinline
    fn unit_step_bin(self: &mut Self, l: u32, other: u32, cid: u32) {
        let id = self.next_id;
        self.next_id += 1;
        let need = self.proof_len + 6;
        if self.lr == null && self.lr_spill != null && unlikely(need > PROOF_SPILL) {
            self.spill_proof();
        }
        if self.lr != null {
            let lr = unsafe &mut *self.lr;
            let lit = [l];
            if lr.step_begin(id, lit) {
                lr.step_hint(self.vdata[(other >> 1) as usize].aux, id);
                lr.step_hint(cid, id);
                let _ = lr.step_end(lit);
            }
            self.proof_words += 6;
        } else {
            if unlikely(need > self.proof_cap) {
                self.grow_proof(need);
            }
            let pf = self.proof.as_mut_slice();
            let p = self.proof_len;
            pf[p] = id;
            pf[p + 1] = 1;
            pf[p + 2] = l;
            pf[p + 3] = 2;
            pf[p + 4] = self.vdata[(other >> 1) as usize].aux;
            pf[p + 5] = cid;
            self.proof_len = p + 6;
            self.proof_words = self.proof_len;
        }
        let vi = (l >> 1) as usize;
        self.vdata[vi].aux = id;
        self.vdata[vi].reason = NONE;
    }

    // Scan `pool[start..end]` for a non-false literal (kept out-of-line so `propagate` keeps hot state in registers).
    @noinline
    const fn scan_clause_rest(vp: []u8, cl: []u32, mask: u32) usize
        requires vp.len() > mask as usize
    {
        let n = cl.len();
        let mut j: usize = 0;
        while j <= n && n - j >= 4 {
            let w = cl[j..j + 4];
            if vp[(w[0] & mask) as usize] != V_FALSE {
                return j + 1;
            }
            if vp[(w[1] & mask) as usize] != V_FALSE {
                return j + 2;
            }
            if vp[(w[2] & mask) as usize] != V_FALSE {
                return j + 3;
            }
            if vp[(w[3] & mask) as usize] != V_FALSE {
                return j + 4;
            }
            j += 4;
        }
        while j < n {
            if vp[(cl[j] & mask) as usize] != V_FALSE {
                return j + 1;
            }
            j += 1;
        }
        return 0;
    }

    // Level-0 propagation (cold path: emits LRAT unit steps for forced assignments).
    @cold
    @noinline
    fn propagate_root(self: &mut Self) u32 {
        let mut steps = self.steps;
        let mut qh = self.qhead;
        let mut tlen = self.trail_len;
        let max_q = tlen.wrapping_add(self.nl);
        let max_w = self.nclauses.wrapping_mul(2).wrapping_add(1);
        for _q in 0..max_q {
            if qh >= tlen {
                break;
            }
            let f = self.trail[qh] ^ 1;
            qh = qh.wrapping_add(1);
            let mut prev_node: u32 = NONE;
            let mut node = self.whead[f as usize];
            for _w in 0..max_w {
                if node == NONE {
                    break;
                }
                steps = steps.wrapping_add(1);
                let entry = self.wlink[node as usize];
                let next = entry.next;
                let raw = entry.blk;
                let other = raw & LIT_MASK;
                let ov = self.val[other as usize];
                if ov == V_TRUE {
                    prev_node = node;
                    node = next;
                    continue;
                }
                let ref_id = self.cref_of[(node >> 1) as usize];
                if (raw & BIN_WATCH_BIT) != 0 {
                    if unlikely(ov == V_FALSE) {
                        self.trail_len = tlen;
                        self.steps = steps;
                        self.qhead = tlen;
                        self.conflict_l0 = f;
                        self.conflict_l1 = other;
                        self.conflict_cid = ref_id;
                        return BIN_CONFLICT;
                    }
                    let v = (other >> 1) as usize;
                    self.val[other as usize] = V_TRUE;
                    self.val[(other ^ 1) as usize] = V_FALSE;
                    self.vdata[v].level = 0;
                    self.vdata[v].reason = BIN_REASON_BIT | f;
                    self.vdata[v].tpos_seen = tlen as u32;
                    self.vdata[v].aux = ref_id;
                    self.trail[tlen] = other;
                    tlen = tlen.wrapping_add(1);
                    self.unit_step_bin(other, f, ref_id);
                    prev_node = node;
                    node = next;
                    continue;
                }
                let s = ref_id as usize + HDR_WORDS;
                let mut found: usize = 0;
                if self.val[self.pool[s + 2] as usize] != V_FALSE {
                    found = s + 2;
                } else {
                    let n = self.pool[ref_id as usize + HDR_LEN] as usize;
                    if n > 3 {
                        if self.val[self.pool[s + 3] as usize] != V_FALSE {
                            found = s + 3;
                        } else if n > 4 && s + 4 < (s + n).min(self.pool.len()) && self.lit_mask as usize < self.val.len() {
                            let end = (s + n).min(self.pool.len());
                            let rel = Sat::scan_clause_rest(&self.val, self.pool.as_slice()[s + 4..end], self.lit_mask);
                            if rel != 0 {
                                found = s + 3 + rel;
                            }
                        }
                    }
                }
                if found != 0 {
                    let m = self.pool[found];
                    self.pool[found] = f;
                    self.pool[s + (node & 1) as usize] = m;
                    if prev_node == NONE {
                        self.whead[f as usize] = next;
                    } else {
                        self.wlink[prev_node as usize].next = next;
                    }
                    self.wlink[node as usize].next = self.whead[m as usize];
                    self.whead[m as usize] = node;
                    self.wlink[(node ^ 1) as usize].blk = m;
                    node = next;
                    continue;
                }
                if unlikely(ov == V_FALSE) {
                    self.trail_len = tlen;
                    self.steps = steps;
                    self.qhead = tlen;
                    return ref_id;
                }
                let v = (other >> 1) as usize;
                self.val[other as usize] = V_TRUE;
                self.val[(other ^ 1) as usize] = V_FALSE;
                self.vdata[v].level = 0;
                self.vdata[v].reason = ref_id;
                self.vdata[v].tpos_seen = tlen as u32;
                self.trail[tlen] = other;
                tlen = tlen.wrapping_add(1);
                if ref_id != NONE {
                    self.unit_step(other, ref_id);
                }
                prev_node = node;
                node = next;
            }
        }
        self.trail_len = tlen;
        self.qhead = qh;
        self.steps = steps;
        return NONE;
    }

    // Propagate the trail from `qhead`: the conflicting long `cref`, `BIN_CONFLICT`, or `NONE`.
    fn propagate(self: &mut Self) u32 {
        if unlikely(self.lims_len == 0) {
            return self.propagate_root();
        }
        let mut qh = self.qhead;
        let mut tlen = self.trail_len;
        if qh >= tlen {
            return NONE;
        }
        let mask = self.lit_mask;
        if unlikely(mask == 0 || mask as usize >= self.val.len() || mask as usize >= self.whead.len()) {
            return NONE;
        }
        let need = mask as usize + 1;
        let vp = self.val.index_range_mut(0..need);
        let wh = self.whead.index_range_mut(0..need);
        let co = self.cref_of.as_slice();
        let nc = (self.wlink.len() >> 1).min(co.len());
        let nw = nc << 1;
        if unlikely(nw > self.wlink.len()) {
            return NONE;
        }
        let wl = self.wlink.index_range_mut(0..nw);
        let pp = self.pool.as_mut_slice();
        let pp_len = pp.len();
        let mut steps = self.steps;
        let lv = self.lims_len as u32;
        while qh < tlen {
            let f = {
                let tp = self.trail.as_slice();
                if unlikely(qh >= tp.len()) {
                    break;
                }
                tp[qh] ^ 1
            };
            qh = qh.wrapping_add(1);
            let fi = (f & mask) as usize;
            let mut prev_node: u32 = NONE;
            let mut node = wh[fi];
            while node as usize < nw {
                let mut entry = wl[node as usize];
                let mut next = entry.next;
                let mut raw = entry.blk;
                let mut other = (raw & mask) as usize;
                let mut ov = vp[other];
                while ov == V_TRUE {
                    steps = steps.wrapping_add(1);
                    prev_node = node;
                    node = next;
                    if node as usize >= nw {
                        break;
                    }
                    entry = wl[node as usize];
                    next = entry.next;
                    raw = entry.blk;
                    other = (raw & mask) as usize;
                    ov = vp[other];
                }
                if node as usize >= nw {
                    break;
                }
                steps = steps.wrapping_add(1);
                let ref_id = co[(node >> 1) as usize];
                if (raw & BIN_WATCH_BIT) != 0 {
                    if unlikely(ov == V_FALSE) {
                        self.trail_len = tlen;
                        self.steps = steps;
                        self.qhead = tlen;
                        self.conflict_l0 = f;
                        self.conflict_l1 = other as u32;
                        self.conflict_cid = ref_id;
                        return BIN_CONFLICT;
                    }
                    let v = other >> 1;
                    let oi = (other as u32 & mask) as usize;
                    let other_neg = ((other as u32 ^ 1) & mask) as usize;
                    vp[oi] = V_TRUE;
                    vp[other_neg] = V_FALSE;
                    let vd = self.vdata.as_mut_slice();
                    if likely(v < vd.len()) {
                        let d = &mut vd[v];
                        d.level = lv;
                        d.reason = BIN_REASON_BIT | f;
                        d.tpos_seen = tlen as u32;
                        d.aux = ref_id;
                    }
                    let tp = self.trail.as_mut_slice();
                    if likely(tlen < tp.len()) {
                        tp[tlen] = other as u32;
                    }
                    tlen = tlen.wrapping_add(1);
                    prev_node = node;
                    node = next;
                    continue;
                }
                let ci = ref_id as usize;
                if unlikely(pp_len < HDR_WORDS + 3 || ci > pp_len - (HDR_WORDS + 3)) {
                    break;
                }
                let s = ci + HDR_WORDS;
                let mut found: usize = 0;
                if vp[(pp[ci + HDR_WORDS + 2] & mask) as usize] != V_FALSE {
                    found = s + 2;
                } else {
                    let n = pp[ci + HDR_LEN] as usize;
                    if n > 3 && likely(ci + HDR_WORDS + 3 < pp_len) {
                        if vp[(pp[ci + HDR_WORDS + 3] & mask) as usize] != V_FALSE {
                            found = s + 3;
                        } else if n > 4 {
                            let end = s.wrapping_add(n).min(pp_len);
                            if likely(s + 4 < end) {
                                let rel = Sat::scan_clause_rest(vp, pp[s + 4..end], mask);
                                if rel != 0 {
                                    found = s.wrapping_add(3).wrapping_add(rel);
                                }
                            }
                        }
                    }
                }
                if found != 0 && likely(found < pp_len) {
                    let m = pp[found];
                    let mi = (m & mask) as usize;
                    pp[found] = f;
                    if (node & 1) == 0 {
                        pp[ci + HDR_WORDS] = m;
                    } else {
                        pp[ci + HDR_WORDS + 1] = m;
                    }
                    if prev_node as usize < nw {
                        wl[prev_node as usize].next = next;
                    } else {
                        wh[fi] = next;
                    }
                    wl[node as usize].next = wh[mi];
                    wh[mi] = node;
                    let mate = (node ^ 1) as usize;
                    if likely(mate < nw) {
                        wl[mate].blk = m;
                    }
                    node = next;
                    continue;
                }
                if unlikely(ov == V_FALSE) {
                    self.trail_len = tlen;
                    self.steps = steps;
                    self.qhead = tlen;
                    return ref_id;
                }
                let v = other >> 1;
                let oi = (other as u32 & mask) as usize;
                let other_neg = ((other as u32 ^ 1) & mask) as usize;
                vp[oi] = V_TRUE;
                vp[other_neg] = V_FALSE;
                let vd = self.vdata.as_mut_slice();
                if likely(v < vd.len()) {
                    let d = &mut vd[v];
                    d.level = lv;
                    d.reason = ref_id;
                    d.tpos_seen = tlen as u32;
                }
                let tp = self.trail.as_mut_slice();
                if likely(tlen < tp.len()) {
                    tp[tlen] = other as u32;
                }
                tlen = tlen.wrapping_add(1);
                prev_node = node;
                node = next;
            }
        }
        self.trail_len = tlen;
        self.qhead = qh;
        self.steps = steps;
        return NONE;
    }

    // The empty clause from conflict `c` at level 0: the units of its literals, then `c`.
    fn refute_at_root(self: &mut Self, c: u32) {
        if c == BIN_CONFLICT {
            if unlikely(self.units_cap < 3) {
                self.grow_units(3);
            }
            self.units[0] = self.vdata[(self.conflict_l0 >> 1) as usize].aux;
            self.units[1] = self.vdata[(self.conflict_l1 >> 1) as usize].aux;
            self.units[2] = self.conflict_cid;
            self.units_len = 3;
            self.empty_step();
            return;
        }
        let s = c as usize + HDR_WORDS;
        let n = self.pool[c as usize + HDR_LEN] as usize;
        if unlikely(self.units_cap <= n) {
            self.grow_units(n + 1);
        }
        {
            let uout = self.units.as_mut_slice();
            let pp = self.pool.as_slice();
            let vd = self.vdata.as_slice();
            for j in 0..n {
                uout[j] = vd[(pp[s + j] >> 1) as usize].aux;
            }
            uout[n] = pp[c as usize + HDR_CID];
        }
        self.units_len = n + 1;
        self.empty_step();
    }

    // First-UIP learning from conflict `c0`: the learned clause, its proof step, the backjump and the
    // assignment it asserts. Returns the learned clause's LBD.
    fn analyze(self: &mut Self, c0: u32) u16 {
        let nv = self.nl >> 1;
        let need_ts = (nv + 63 >> 6) + 2;
        if unlikely(
            self.touched_cap == 0 || self.learnt_cap == 0 || self.hints_cap == 0 || self.units_cap == 0 || self.mstack_cap == 0 || self.bumped_cap <= nv || self.heap_cap <= nv || self.trail_seen_cap < need_ts,
        ) {
            self.ensure_analyze_bufs(nv);
        }
        self.learnt[0] = NONE;
        let mut learnt_len: usize = 1;
        let mut hints_len: usize = 0;
        let mut units_len: usize = 0;
        let mut touched_len: usize = 0;
        let top = self.lims_len as u32;
        let mut count: u32 = 0;
        let mut abs_lv: u64 = 0;
        let mut p = NONE;
        let mut idx = self.trail_len;
        static_assert(sizeof(VarData) == 16, "VarData layout");
        let c0_cid = if c0 == BIN_CONFLICT {
            let bin_lits: [u32; 2] = [self.conflict_l0, self.conflict_l1];
            for j in 0..2 {
                let q = bin_lits[j];
                let v = (q >> 1) as usize;
                let d = &mut self.vdata[v];
                let ts = d.tpos_seen;
                if (ts & SEEN_1) != 0 {
                    continue;
                }
                d.tpos_seen = ts | SEEN_1;
                let lv = d.level;
                let aux = d.aux;
                if unlikely(touched_len == self.touched_cap) {
                    self.grow_touched(touched_len + 1);
                }
                self.touched[touched_len] = v as u32;
                touched_len += 1;
                if unlikely(lv == 0) {
                    if unlikely(units_len == self.units_cap) {
                        self.grow_units(units_len + 1);
                    }
                    self.units[units_len] = aux;
                    units_len += 1;
                } else if lv == top {
                    let tpos = (ts & TPOS_MASK) as usize;
                    self.trail_seen[tpos >> 6] |= 1u64 << (tpos & 63) as u64;
                    count += 1;
                } else {
                    if unlikely(learnt_len == self.learnt_cap) {
                        self.grow_learnt(learnt_len + 1);
                    }
                    self.learnt[learnt_len] = q;
                    learnt_len += 1;
                    abs_lv |= 1u64 << (lv & 63) as u64;
                }
            }
            self.conflict_cid
        } else {
            let s = c0 as usize + HDR_WORDS;
            let end = (s + self.pool[c0 as usize + HDR_LEN] as usize).min(self.pool.len());
            let clen = end.saturating_sub(s);
            if unlikely(touched_len + clen > self.touched_cap) {
                self.grow_touched(touched_len + clen);
            }
            if unlikely(learnt_len + clen > self.learnt_cap) {
                self.grow_learnt(learnt_len + clen);
            }
            if unlikely(units_len + clen > self.units_cap) {
                self.grow_units(units_len + clen);
            }
            {
                let pp = self.pool.as_slice();
                let vd = self.vdata.as_mut_slice();
                let tch = self.touched.as_mut_slice();
                let lrn = self.learnt.as_mut_slice();
                let tsp = self.trail_seen.as_mut_slice();
                let ec = end.min(pp.len());
                for j in s..ec {
                    let q = pp[j];
                    let v = (q >> 1) as usize;
                    if unlikely(v >= vd.len()) {
                        continue;
                    }
                    let d = &mut vd[v];
                    let ts = d.tpos_seen;
                    if (ts & SEEN_1) != 0 {
                        continue;
                    }
                    d.tpos_seen = ts | SEEN_1;
                    let lv = d.level;
                    let aux = d.aux;
                    if likely(touched_len < tch.len()) {
                        tch[touched_len] = v as u32;
                    }
                    touched_len += 1;
                    if unlikely(lv == 0) {
                        if likely(units_len < self.units.len()) {
                            self.units[units_len] = aux;
                        }
                        units_len += 1;
                    } else if lv == top {
                        let tpos = (ts & TPOS_MASK) as usize;
                        let tw = tpos >> 6;
                        if likely(tw < tsp.len()) {
                            tsp[tw] |= 1u64 << (tpos & 63) as u64;
                        }
                        count += 1;
                    } else {
                        if likely(learnt_len < lrn.len()) {
                            lrn[learnt_len] = q;
                        }
                        learnt_len += 1;
                        abs_lv |= 1u64 << (lv & 63) as u64;
                    }
                }
            }
            self.pool[c0 as usize + HDR_CID]
        };
        for _r in 0..self.trail_len + 1 {
            // Find the highest seen trail position `< idx`.
            let mut wi = idx - 1 >> 6;
            let rem = idx - 1 & 63;
            let tsp = self.trail_seen.as_slice();
            if unlikely(wi >= tsp.len()) {
                break;
            }
            let mut w = tsp[wi] & u64::MAX >> (63 - rem) as u64;
            while w == 0 && wi > 0 {
                wi -= 1;
                w = tsp[wi];
            }
            idx = (wi << 6) + (63 - w.leading_zeros());
            p = self.trail[idx];
            count -= 1;
            if count == 0 {
                break;
            }
            let pv = (p >> 1) as usize;
            let pd = &self.vdata[pv];
            let c = pd.reason;
            if (c & BIN_REASON_BIT) != 0 {
                let rcid = pd.aux;
                if unlikely(hints_len == self.hints_cap) {
                    self.grow_hints(hints_len + 1);
                }
                self.hints[hints_len] = idx as u64 << 32 | rcid as u64;
                hints_len += 1;
                let q = c & LIT_MASK;
                let v = (q >> 1) as usize;
                let d = &mut self.vdata[v];
                let ts = d.tpos_seen;
                if (ts & SEEN_1) == 0 {
                    d.tpos_seen = ts | SEEN_1;
                    let lv = d.level;
                    let aux = d.aux;
                    if unlikely(touched_len == self.touched_cap) {
                        self.grow_touched(touched_len + 1);
                    }
                    self.touched[touched_len] = v as u32;
                    touched_len += 1;
                    if unlikely(lv == 0) {
                        if unlikely(units_len == self.units_cap) {
                            self.grow_units(units_len + 1);
                        }
                        self.units[units_len] = aux;
                        units_len += 1;
                    } else if lv == top {
                        let tpos = (ts & TPOS_MASK) as usize;
                        self.trail_seen[tpos >> 6] |= 1u64 << (tpos & 63) as u64;
                        count += 1;
                    } else {
                        if unlikely(learnt_len == self.learnt_cap) {
                            self.grow_learnt(learnt_len + 1);
                        }
                        self.learnt[learnt_len] = q;
                        learnt_len += 1;
                        abs_lv |= 1u64 << (lv & 63) as u64;
                    }
                }
            } else {
                let rcid = self.pool[c as usize + HDR_CID];
                if unlikely(hints_len == self.hints_cap) {
                    self.grow_hints(hints_len + 1);
                }
                self.hints[hints_len] = idx as u64 << 32 | rcid as u64;
                hints_len += 1;
                let s = c as usize + HDR_WORDS;
                let end = (s + self.pool[c as usize + HDR_LEN] as usize).min(self.pool.len());
                let clen = end.saturating_sub(s);
                if unlikely(touched_len + clen > self.touched_cap) {
                    self.grow_touched(touched_len + clen);
                }
                if unlikely(learnt_len + clen > self.learnt_cap) {
                    self.grow_learnt(learnt_len + clen);
                }
                if unlikely(units_len + clen > self.units_cap) {
                    self.grow_units(units_len + clen);
                }
                {
                    let pp = self.pool.as_slice();
                    let vd = self.vdata.as_mut_slice();
                    let tch = self.touched.as_mut_slice();
                    let lrn = self.learnt.as_mut_slice();
                    let tsp = self.trail_seen.as_mut_slice();
                    let ec = end.min(pp.len());
                    for j in s..ec {
                        let q = pp[j];
                        let v = (q >> 1) as usize;
                        if unlikely(v >= vd.len()) {
                            continue;
                        }
                        let d = &mut vd[v];
                        let ts = d.tpos_seen;
                        if (ts & SEEN_1) != 0 {
                            continue;
                        }
                        d.tpos_seen = ts | SEEN_1;
                        let lv = d.level;
                        let aux = d.aux;
                        if likely(touched_len < tch.len()) {
                            tch[touched_len] = v as u32;
                        }
                        touched_len += 1;
                        if unlikely(lv == 0) {
                            if likely(units_len < self.units.len()) {
                                self.units[units_len] = aux;
                            }
                            units_len += 1;
                        } else if lv == top {
                            let tpos = (ts & TPOS_MASK) as usize;
                            let tw = tpos >> 6;
                            if likely(tw < tsp.len()) {
                                tsp[tw] |= 1u64 << (tpos & 63) as u64;
                            }
                            count += 1;
                        } else {
                            if likely(learnt_len < lrn.len()) {
                                lrn[learnt_len] = q;
                            }
                            learnt_len += 1;
                            abs_lv |= 1u64 << (lv & 63) as u64;
                        }
                    }
                }
            }
        }
        self.learnt[0] = p ^ 1;
        self.learnt_len = learnt_len;
        self.hints_len = hints_len;
        self.units_len = units_len;
        self.touched_len = touched_len;
        self.bump_touched_simd(touched_len);
        let n_uip = hints_len;
        // Drop each literal whose reason's other literals are in the clause, at level 0, or dropped the
        // same way: their reasons join the hints.
        let mut o: usize = 1;
        let ll_lim = self.learnt_len.min(self.learnt.len());
        for j in 1..ll_lim {
            let q = self.learnt[j];
            let vi = (q >> 1) as usize;
            let no_reason = vi < self.vdata.len() && self.vdata[vi].reason == NONE;
            if no_reason || !self.redundant(q >> 1, abs_lv) {
                if likely(o < self.learnt.len()) {
                    self.learnt[o] = q;
                }
                o += 1;
            }
        }
        self.learnt_len = o;
        let clause_lbd = self.learnt_lbd();
        let total = self.hints_len;
        let tail = total - n_uip;
        // `hints[0..n_uip]` is strictly descending in trail position; sort only `hints[n_uip..total]`
        // and stream-merge the two runs directly into `self.proof`.
        if tail > 1 {
            if tail <= 48 {
                let hp = self.hints.as_mut_slice();
                let hlim = total.min(hp.len());
                for j in n_uip + 1..hlim {
                    let key = hp[j];
                    let mut p2 = j;
                    while p2 > n_uip && hp[p2 - 1] > key {
                        hp[p2] = hp[p2 - 1];
                        p2 -= 1;
                    }
                    hp[p2] = key;
                }
            } else {
                let hlim = (n_uip + tail).min(self.hints.len());
                if likely(n_uip < hlim) {
                    sort_u64_hi32_scratch(self.hints.as_mut_slice()[n_uip..hlim], &mut self.sort_buf);
                }
            }
        }
        {
            let tn_touched = self.touched_len.min(self.touched.len());
            let tchm = self.touched.index_range(0..tn_touched);
            let vd = self.vdata.as_mut_slice();
            let vlen = vd.len();
            let tsp = self.trail_seen.as_mut_slice();
            let tslen = tsp.len();
            for tj in 0..tn_touched {
                let vi = tchm[tj] as usize;
                if likely(vi < vlen) {
                    let tpos = vd[vi].tpos_seen & TPOS_MASK;
                    vd[vi].tpos_seen = tpos;
                    let tw = tpos as usize >> 6;
                    if likely(tw < tslen) {
                        tsp[tw] = 0;
                    }
                }
            }
        }
        self.inc += self.inc / 19 + 1;
        if unlikely(self.inc > ACT_MAX) {
            self.rescale();
        }
        // The step: the units, the reasons by trail position, the conflict.
        return self.emit_proof_and_learn(n_uip, total, tail, c0_cid, clause_lbd);
    }

    @cold
    @noinline
    fn emit_proof_stream(self: &mut Self, id: u32, n_uip: usize, total: usize, tail: usize, c0_cid: u32) {
        let ll = self.learnt_len;
        let nu = self.units_len;
        let lslice = self.learnt[0..ll];
        let hp = self.hints.as_slice();
        let uout = self.units.as_slice();
        let lr = unsafe &mut *self.lr;
        if lr.step_begin(id, lslice) {
            for j in 0..nu {
                lr.step_hint(uout[j], id);
            }
            if tail == 0 {
                for j in 0..n_uip {
                    lr.step_hint(hp[n_uip - 1 - j] as u32, id);
                }
            } else {
                let mut a = n_uip;
                let mut b = n_uip;
                while a > 0 && b < total {
                    let va = hp[a - 1];
                    let vb = hp[b];
                    let take_a = va <= vb;
                    lr.step_hint(pick(take_a, va, vb) as u32, id);
                    a -= take_a as usize;
                    b += (!take_a) as usize;
                }
                while a > 0 {
                    a -= 1;
                    lr.step_hint(hp[a] as u32, id);
                }
                while b < total {
                    lr.step_hint(hp[b] as u32, id);
                    b += 1;
                }
            }
            lr.step_hint(c0_cid, id);
            let _ = lr.step_end(lslice);
        }
        self.proof_words += ll + nu + total + 4;
    }

    @noinline
    fn emit_proof_and_learn(self: &mut Self, n_uip: usize, total: usize, tail: usize, c0_cid: u32, clause_lbd: u16) u16 {
        let id = self.next_id;
        self.next_id += 1;
        let ll = self.learnt_len;
        let nu = self.units_len;
        let need = self.proof_len + ll + nu + total + 4;
        if self.lr == null && self.lr_spill != null && unlikely(need > PROOF_SPILL) {
            self.spill_proof();
        }
        if unlikely(self.lr != null) {
            self.emit_proof_stream(id, n_uip, total, tail, c0_cid);
        } else {
            if unlikely(need > self.proof_cap) {
                self.grow_proof(need);
            }
            let pw0 = self.proof_len;
            if likely(
                need <= self.proof.len() && ll <= self.learnt.len() && nu <= self.units.len() && total <= self.hints.len() && n_uip <= total,
            ) {
                let pf = self.proof.index_range_mut(pw0..need);
                let lp = self.learnt.index_range(0..ll);
                let uout = self.units.index_range(0..nu);
                let hp = self.hints.index_range(0..total);
                pf[0] = id;
                pf[1] = ll as u32;
                let mut pw: usize = 2;
                for ci in 0..ll {
                    pf[pw + ci] = lp[ci];
                }
                pw += ll;
                pf[pw] = (nu + total + 1) as u32;
                pw += 1;
                for ci in 0..nu {
                    pf[pw + ci] = uout[ci];
                }
                pw += nu;
                if tail == 0 {
                    for hj in 0..n_uip {
                        pf[pw + hj] = hp[n_uip - 1 - hj] as u32;
                    }
                } else {
                    let mut a = n_uip;
                    let mut b = n_uip;
                    let mut dst = pw;
                    while a > 0 && b < total {
                        let va = hp[a - 1];
                        let vb = hp[b];
                        let take_a = va <= vb;
                        if likely(dst < pf.len()) {
                            pf[dst] = pick(take_a, va, vb) as u32;
                        }
                        a -= take_a as usize;
                        b += (!take_a) as usize;
                        dst += 1;
                    }
                    while a > 0 {
                        a -= 1;
                        if likely(dst < pf.len()) {
                            pf[dst] = hp[a] as u32;
                        }
                        dst += 1;
                    }
                    while b < total {
                        if likely(dst < pf.len()) {
                            pf[dst] = hp[b] as u32;
                        }
                        b += 1;
                        dst += 1;
                    }
                }
                pw += total;
                pf[pw] = c0_cid;
            }
            self.proof_len = need;
            self.proof_words = need;
        }
        // Backjump to the highest level among the other literals, which goes second (watched).
        let mut back: u32 = 0;
        if ll > 1 && likely(ll <= self.learnt.len()) {
            let lp = self.learnt.index_range_mut(0..ll);
            let vd = self.vdata.as_slice();
            let vlen = vd.len();
            for bj in 1..ll {
                let vi = (lp[bj] >> 1) as usize;
                if likely(vi < vlen) {
                    let lv = vd[vi].level;
                    if lv > back {
                        back = lv;
                        let x = lp[1];
                        lp[1] = lp[bj];
                        lp[bj] = x;
                    }
                }
            }
        }
        self.backtrack(back);
        let l = self.learnt[0];
        if ll == 1 {
            self.assign_no_reason(l);
            self.vdata[(l >> 1) as usize].aux = id;
            return clause_lbd;
        }
        if ll == 2 {
            let l1 = self.learnt[1];
            let c = self.add_binary(l, l1, id);
            self.assign_bin(l, l1, c);
            return clause_lbd;
        }
        let start = self.pool_len;
        let words = HDR_WORDS + ll;
        if unlikely(start + words > self.pool_cap) {
            self.grow_pool(start + words);
        }
        {
            let pp2 = self.pool.as_mut_slice();
            let lp = self.learnt.as_slice();
            let lbase = start + HDR_WORDS;
            if likely(lbase <= pp2.len() && pp2.len() - lbase >= ll && ll <= lp.len()) {
                for ci in 0..ll {
                    pp2[lbase + ci] = lp[ci];
                }
            }
        }
        self.pool_len = start + words;
        let r = self.add_long_clause(start as u32, ll as u32, id, clause_lbd);
        if clause_lbd > REDUCE_KEEP_LBD {
            self.learnt_crefs.push(r);
        }
        self.assign(l, r);
        return clause_lbd;
    }

    // Distinct decision levels among literals of `self.learnt` (called before backjumping).
    fn learnt_lbd(self: &mut Self) u16 {
        let mut count: u32 = 1;
        let ll = self.learnt_len;
        if ll > 1 {
            let need = self.lims_len + 1;
            if unlikely(self.lv_mark.len() < need) {
                vec_grow_zero_u16(&mut self.lv_mark, need);
            }
            self.lv_stamp = self.lv_stamp.wrapping_add(1);
            if unlikely(self.lv_stamp == 0) {
                zero_vec(&mut self.lv_mark);
                self.lv_stamp = 1;
            }
            let vd = self.vdata.as_slice();
            let mp = self.lv_mark.as_mut_slice();
            let lp = self.learnt.as_slice();
            let st = self.lv_stamp;
            for j in 1..ll {
                let lv = vd[(lp[j] >> 1) as usize].level as usize;
                if mp[lv] != st {
                    mp[lv] = st;
                    count += 1;
                }
            }
        }
        return pick(count > 0xFFFF, 0xFFFFu16, count as u16);
    }

    // Drop the worst half of non-binary, non-glue learned clauses and sweep them from watch lists.
    // Proof entries stay in `self.proof` so earlier LRAT ids remain valid; deleted clauses are never
    // referenced again because they are unlinked from watches and not locked as trail reasons.
    fn reduce_db(self: &mut Self) {
        self.next_reduce = self.conflicts.saturating_add(self.reduce_inc);
        self.reduce_inc = self.reduce_inc.saturating_add(REDUCE_STEP);
        let orig_end = self.orig_pool_end;
        let tlen = self.trail_len;
        {
            let tp = self.trail.as_slice();
            let vd = self.vdata.as_slice();
            let pp = self.pool.as_mut_slice();
            for tj in 0..tlen {
                let r = vd[(tp[tj] >> 1) as usize].reason;
                if r < BIN_REASON_BIT && r >= orig_end {
                    let mp = r as usize + HDR_META;
                    pp[mp] = pp[mp] & 0xFFFF | CF_LOCKED as u32 << 16;
                }
            }
        }
        self.reduce_cands.clear_copy();
        let lc_n = self.learnt_crefs.len();
        for cj in 0..lc_n {
            let cref = self.learnt_crefs[cj];
            let meta = self.pool[cref as usize + HDR_META];
            if meta >> 16 == CF_LIVE as u32 && (meta & 0xFFFF) as u16 > REDUCE_KEEP_LBD {
                let lb = (meta & 0xFFFF) as u64;
                let cl = self.pool[cref as usize + HDR_LEN];
                let cl16: u64 = pick(cl > 0xFFFF, 0xFFFFu64, cl);
                self.reduce_cands.push(lb << 48 | cl16 << 32 | cref as u64);
            }
        }
        let m = self.reduce_cands.len();
        if m >= 2 {
            sort_u64_scratch(self.reduce_cands.as_mut_slice()[0..m], &mut self.sort_buf);
            let keep = m / 2;
            {
                let rcp = self.reduce_cands.as_slice();
                let pp = self.pool.as_mut_slice();
                for j in keep..m {
                    let cref = (rcp[j] & 0xFFFFFFFFu64) as usize;
                    let mp = cref + HDR_META;
                    pp[mp] = pp[mp] & 0xFFFF | CF_DELETED as u32 << 16;
                }
            }
            self.sweep_deleted_watches();
            let mut o: usize = 0;
            {
                let lc_mp = self.learnt_crefs.as_mut_slice();
                let pp = self.pool.as_slice();
                for j in 0..lc_n {
                    let cref = lc_mp[j];
                    if pp[cref as usize + HDR_META] >> 16 != CF_DELETED as u32 {
                        lc_mp[o] = cref;
                        o += 1;
                    }
                }
            }
            self.learnt_crefs.truncate_copy(o);
        }
        {
            let tp = self.trail.as_slice();
            let vd = self.vdata.as_slice();
            let pp = self.pool.as_mut_slice();
            for uj in 0..tlen {
                let r = vd[(tp[uj] >> 1) as usize].reason;
                if r < BIN_REASON_BIT && r >= orig_end {
                    let mp = r as usize + HDR_META;
                    if pp[mp] >> 16 == CF_LOCKED as u32 {
                        pp[mp] = pp[mp] & 0xFFFF;
                    }
                }
            }
        }
        if m >= 2 {
            self.compact_pool();
        }
    }

    // Compact live clauses in `pool[orig_pool_end..pool_len]` in place and remap `wlink` crefs, `learnt_crefs`,
    // and trail reasons so deleted learned clauses reclaim pool memory instead of growing `pool` unboundedly.
    fn compact_pool(self: &mut Self) {
        let orig_end = self.orig_pool_end as usize;
        let plen = self.pool_len;
        self.pool_hi = self.pool_hi.max(plen);
        if plen <= orig_end + 16384 {
            return;
        }
        self.reduce_cands.clear_copy();
        let mut src = orig_end;
        let mut dst = orig_end;
        for _ in 0..plen {
            if src >= plen {
                break;
            }
            let meta = self.pool[src + HDR_META];
            let clen = self.pool[src + HDR_LEN] as usize;
            let words = HDR_WORDS + clen;
            if meta >> 16 == CF_DELETED as u32 {
                src += words;
                continue;
            }
            self.reduce_cands.push(src as u64 << 32 | dst as u64);
            if dst != src {
                let pp = self.pool.as_mut_slice();
                for wi in 0..words {
                    pp[dst + wi] = pp[src + wi];
                }
            }
            dst += words;
            src += words;
        }
        if dst == plen {
            return;
        }
        self.pool_len = dst;
        let map_n = self.reduce_cands.len();
        let mp = self.reduce_cands.as_slice();
        let cop = self.cref_of.as_mut_slice();
        let wlp = self.wlink.as_slice();
        let nc = self.nclauses.min(cop.len()).min(wlp.len() >> 1);
        for c in 0..nc {
            let old = cop[c];
            if old == NONE || old < self.orig_pool_end || (wlp[c << 1].blk & BIN_WATCH_BIT) != 0 {
                continue;
            }
            let mut lo: usize = 0;
            let mut hi: usize = map_n;
            for _ in 0..32 {
                if lo >= hi {
                    break;
                }
                let mid = lo + (hi - lo >> 1);
                if (mp[mid] >> 32) as u32 < old {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            cop[c] = (mp[lo] & 0xFFFFFFFFu64) as u32;
        }
        let lc_n = self.learnt_crefs.len();
        let lcp = self.learnt_crefs.as_mut_slice();
        let mut li: usize = 0;
        for j in 0..lc_n {
            let old = lcp[j];
            let old64 = old as u64;
            while li < map_n && mp[li] >> 32 < old64 {
                li += 1;
            }
            lcp[j] = (mp[li] & 0xFFFFFFFFu64) as u32;
        }
        let tp = self.trail.as_slice();
        let vd = self.vdata.as_mut_slice();
        for j in 0..self.trail_len {
            let vi = (tp[j] >> 1) as usize;
            let r = vd[vi].reason;
            if r < BIN_REASON_BIT && r >= self.orig_pool_end {
                let mut lo: usize = 0;
                let mut hi: usize = map_n;
                for _ in 0..32 {
                    if lo >= hi {
                        break;
                    }
                    let mid = lo + (hi - lo >> 1);
                    let k = (mp[mid] >> 32) as u32;
                    if k < r {
                        lo = mid + 1;
                    } else {
                        hi = mid;
                    }
                }
                vd[vi].reason = (mp[lo] & 0xFFFFFFFFu64) as u32;
            }
        }
    }

    // Unlink all watch entries belonging to `CF_DELETED` learned long clauses and recycle clause slots.
    fn sweep_deleted_watches(self: &mut Self) {
        let orig_end = self.orig_pool_end;
        let nl = self.nl;
        let max_w = 2 * self.nclauses + 1;
        let mut l: usize = 0;
        while l < nl {
            if l + 4 <= nl && (self.whead[l] & self.whead[l + 1] & self.whead[l + 2] & self.whead[l + 3]) == NONE {
                l += 4;
                continue;
            }
            let mut prev_node: u32 = NONE;
            let mut node = self.whead[l];
            for _w in 0..max_w {
                if node == NONE {
                    break;
                }
                let c = (node >> 1) as usize;
                let entry = self.wlink[node as usize];
                let next = entry.next;
                let cref = self.cref_of[c];
                if (entry.blk & BIN_WATCH_BIT) == 0 && cref >= orig_end && self.pool[cref as usize + HDR_META] >> 16 == CF_DELETED as u32 {
                    if prev_node == NONE {
                        self.whead[l] = next;
                    } else {
                        self.wlink[prev_node as usize].next = next;
                    }
                    if (node & 1) == 0 {
                        self.free_clauses.push(c as u32);
                    }
                } else {
                    prev_node = node;
                }
                node = next;
            }
            l += 1;
        }
        // Mark freed clause slots `NONE` after both watch nodes are unlinked so `compact_pool` skips them.
        let fn_len = self.free_clauses.len();
        let fnp = self.free_clauses.as_slice();
        let cop = self.cref_of.as_mut_slice();
        for fi in 0..fn_len {
            let c = fnp[fi] as usize;
            if likely(c < cop.len()) {
                cop[c] = NONE;
            }
        }
    }

    // Advance the generation stamp used by root-level probing to skip already-covered literals.
    const fn next_probe_stamp(self: &mut Self) u16 {
        self.probe_stamp = self.probe_stamp.wrapping_add(1);
        if unlikely(self.probe_stamp == 0) {
            zero_vec(&mut self.probe_skip);
            self.probe_stamp = 1;
        }
        return self.probe_stamp;
    }

    // Gated root-level failed-literal probing: assume top binary-implication candidates at level 1,
    // derive level-0 units via 1-UIP `analyze` on conflict, and propagate at level 0.
    // Returns PROBE_CONT to continue CDCL, SAT_REFUTED on root refutation, or SAT_ABORT on budget exhaustion.
    fn probe(self: &mut Self, budget: u32) u8 {
        let pb = budget / 64;
        let probe_budget = pick(pb > PROBE_MAX_STEPS, PROBE_MAX_STEPS, pb);
        if probe_budget == 0 {
            return PROBE_CONT;
        }
        let probe_limit = self.steps.saturating_add(probe_budget);
        let nb = self.orig_bins.len();
        if nb == 0 {
            return PROBE_CONT;
        }
        let nl = self.nl;
        vec_simd_fill_u32(&mut self.probe_deg, nl, 0);
        let mut has_bin = false;
        {
            let vpp = self.val.as_slice();
            let pdp = self.probe_deg.as_mut_slice();
            let obp = self.orig_bins.as_slice();
            for j in 0..nb {
                let pair = obp[j];
                let l0 = (pair >> 32) as usize;
                let l1 = (pair & 0xFFFFFFFFu64) as usize;
                if vpp[l0] != V_UNSET || vpp[l1] != V_UNSET {
                    continue;
                }
                let f0 = l0 ^ 1;
                let f1 = l1 ^ 1;
                let d0 = pdp[f0];
                if d0 < 0xFFFF {
                    pdp[f0] = d0 + 1;
                }
                let d1 = pdp[f1];
                if d1 < 0xFFFF {
                    pdp[f1] = d1 + 1;
                }
                has_bin = true;
            }
            if !has_bin {
                return PROBE_CONT;
            }
            // Pack 1-hop binary out-degree in the low 16 bits and 2-hop chain score in the high 16 bits.
            for j in 0..nb {
                let pair = obp[j];
                let l0 = (pair >> 32) as usize;
                let l1 = (pair & 0xFFFFFFFFu64) as usize;
                if vpp[l0] != V_UNSET || vpp[l1] != V_UNSET {
                    continue;
                }
                let f0 = l0 ^ 1;
                let f1 = l1 ^ 1;
                let d_l1 = pdp[l1] & 0xFFFF;
                let c0 = pdp[f0];
                let h0 = (c0 >> 16).saturating_add(d_l1);
                pdp[f0] = pick(h0 > 0xFFFF, 0xFFFFu32, h0) << 16 | c0 & 0xFFFF;
                let d_l0 = pdp[l0] & 0xFFFF;
                let c1 = pdp[f1];
                let h1 = (c1 >> 16).saturating_add(d_l0);
                pdp[f1] = pick(h1 > 0xFFFF, 0xFFFFu32, h1) << 16 | c1 & 0xFFFF;
            }
        }
        self.reduce_cands.clear_copy();
        for l in 0..nl {
            let deg = self.probe_deg[l];
            if deg >> 16 == 0 || self.val[l] != V_UNSET {
                continue;
            }
            let is_root: u64 = pick((self.probe_deg[l ^ 1] & 0xFFFF) == 0, 1u64, 0u64);
            let score: u64 = ((deg >> 16) + (deg & 0xFFFF)) as u64 & 0x7FFFFFFFu64;
            let tie: u64 = 0xFFFFFFFFu32 - l as u32;
            self.reduce_cands.push(is_root << 63 | score << 32 | tie);
        }
        let m = self.reduce_cands.len();
        if m == 0 {
            return PROBE_CONT;
        }
        sort_u64_scratch(self.reduce_cands.as_mut_slice()[0..m], &mut self.sort_buf);
        if unlikely(self.probe_skip.len() < nl) {
            self.probe_skip.resize_default(nl);
        }
        let mut skip_stamp = self.next_probe_stamp();
        let mut dry: u32 = 0;
        let mut dry_steps: u32 = 0;
        for k in 0..m {
            if self.steps >= probe_limit || self.proof_words > PROOF_MAX || dry >= PROBE_MAX_DRY || dry_steps >= PROBE_DRY_STEPS {
                break;
            }
            let key = self.reduce_cands[m - 1 - k];
            let l = 0xFFFFFFFFu32 - (key & 0xFFFFFFFFu64) as u32;
            if self.val[l as usize] != V_UNSET || self.probe_skip[l as usize] == skip_stamp {
                continue;
            }
            let s0 = self.steps;
            let base = self.trail_len;
            if unlikely(self.lims_cap == 0) {
                self.ensure_search_bufs(self.nl >> 1);
            }
            if unlikely(self.lims_len == self.lims_cap) {
                self.grow_lims(self.lims_len + 1);
            }
            self.lims[self.lims_len] = base as u32;
            self.lims_len += 1;
            self.assign_no_reason(l);
            let c = self.propagate();
            if unlikely(self.steps > budget || self.proof_words > PROOF_MAX) {
                self.unwind_trail(base, 0, false);
                return SAT_ABORT;
            }
            if c != NONE {
                let _ = self.analyze(c);
                let rc = self.propagate();
                if unlikely(self.steps > budget || self.proof_words > PROOF_MAX) {
                    return SAT_ABORT;
                }
                if rc != NONE {
                    self.refute_at_root(rc);
                    return SAT_REFUTED;
                }
                skip_stamp = self.next_probe_stamp();
                dry = 0;
                dry_steps = 0;
            } else {
                for j in base..self.trail_len {
                    self.probe_skip[self.trail[j] as usize] = skip_stamp;
                }
                self.unwind_trail(base, 0, false);
                dry += 1;
                dry_steps = dry_steps.saturating_add(self.steps - s0);
            }
        }
        return PROBE_CONT;
    }

    // Whether variable `v` of the learned clause follows from the others: every literal of its reason
    // is in the clause, at level 0, or follows the same way. Uses MiniSat's `abstractLevel` bitmask and
    // per-conflict failed-variable marking (`seen == 2`) to prune unreachable levels in O(1).
    @noinline
    fn redundant(self: &mut Self, v0: u32, abs_lv: u64) bool {
        let top = self.touched_len;
        let mut touched_len = top;
        let mut hints_len = self.hints_len;
        let mut units_len = self.units_len;
        // Fast depth-1 check for `v0`'s own reason before initializing `mstack`.
        let v0d = &self.vdata[v0 as usize];
        let r0 = v0d.reason;
        let v0_cid = v0d.aux;
        let v0_tpos = v0d.tpos_seen;
        if (r0 & BIN_REASON_BIT) != 0 {
            let u = (r0 & LIT_MASK) >> 1;
            let ui = u as usize;
            let ud = &mut self.vdata[ui];
            let ts = ud.tpos_seen;
            let st = ts >> 24;
            if st == 1 {
                if unlikely(hints_len == self.hints_cap) {
                    self.grow_hints(hints_len + 1);
                }
                self.hints[hints_len] = (v0_tpos & TPOS_MASK) as u64 << 32 | v0_cid as u64;
                self.hints_len = hints_len + 1;
                return true;
            }
            if st == 2 {
                return false;
            }
            let lv = ud.level;
            let ru = ud.reason;
            if lv != 0 && (ru == NONE || (abs_lv & 1u64 << (lv & 63) as u64) == 0) {
                ud.tpos_seen = ts | SEEN_2;
                if unlikely(top == self.touched_cap) {
                    self.grow_touched(top + 1);
                }
                self.touched[top] = u;
                self.touched_len = top + 1;
                return false;
            }
        }
        self.mstack[0] = v0;
        let mut msn: usize = 1;
        let mut bad_u = NONE;
        let mut bad_v = NONE;
        for _k in 0..self.trail_len + 1 {
            if msn == 0 {
                self.touched_len = touched_len;
                self.hints_len = hints_len;
                self.units_len = units_len;
                return true;
            }
            msn -= 1;
            let v = self.mstack[msn];
            let vi = v as usize;
            let vd = &self.vdata[vi];
            let r = vd.reason;
            let v_cid = vd.aux;
            let v_tpos = vd.tpos_seen;
            let mut ok = true;
            if (r & BIN_REASON_BIT) != 0 {
                let u = (r & LIT_MASK) >> 1;
                let ui = u as usize;
                let ud = &mut self.vdata[ui];
                let ts = ud.tpos_seen;
                let st = ts >> 24;
                if st != 0 {
                    if unlikely(st == 2) {
                        ok = false;
                    }
                } else {
                    let lv = ud.level;
                    let ru = ud.reason;
                    let u_aux = ud.aux;
                    if lv != 0 && (ru == NONE || (abs_lv & 1u64 << (lv & 63) as u64) == 0) {
                        bad_u = u;
                        ok = false;
                    } else {
                        ud.tpos_seen = ts | SEEN_1;
                        if unlikely(touched_len == self.touched_cap) {
                            self.grow_touched(touched_len + 1);
                        }
                        self.touched[touched_len] = u;
                        touched_len += 1;
                        if unlikely(lv == 0) {
                            if unlikely(units_len == self.units_cap) {
                                self.grow_units(units_len + 1);
                            }
                            self.units[units_len] = u_aux;
                            units_len += 1;
                        } else {
                            if unlikely(msn == self.mstack_cap) {
                                self.grow_mstack(msn + 1);
                            }
                            self.mstack[msn] = u;
                            msn += 1;
                        }
                    }
                }
                if ok {
                    if unlikely(hints_len == self.hints_cap) {
                        self.grow_hints(hints_len + 1);
                    }
                    self.hints[hints_len] = (v_tpos & TPOS_MASK) as u64 << 32 | v_cid as u64;
                    hints_len += 1;
                }
            } else {
                let s = r as usize + HDR_WORDS;
                let end = (s + self.pool[r as usize + HDR_LEN] as usize).min(self.pool.len());
                let clen = end.saturating_sub(s);
                if unlikely(touched_len + clen > self.touched_cap) {
                    self.grow_touched(touched_len + clen);
                }
                if unlikely(units_len + clen > self.units_cap) {
                    self.grow_units(units_len + clen);
                }
                if unlikely(msn + clen > self.mstack_cap) {
                    self.grow_mstack(msn + clen);
                }
                {
                    let pp = self.pool.as_slice();
                    let vdp = self.vdata.as_mut_slice();
                    let tch = self.touched.as_mut_slice();
                    let mst = self.mstack.as_mut_slice();
                    let ec = end.min(pp.len());
                    for j in s..ec {
                        let u = pp[j] >> 1;
                        if u == v {
                            continue;
                        }
                        let ui = u as usize;
                        if unlikely(ui >= vdp.len()) {
                            continue;
                        }
                        let ud = &mut vdp[ui];
                        let ts = ud.tpos_seen;
                        let st = ts >> 24;
                        if st != 0 {
                            if unlikely(st == 2) {
                                ok = false;
                                break;
                            }
                            continue;
                        }
                        let lv = ud.level;
                        let ru = ud.reason;
                        let u_aux = ud.aux;
                        if lv != 0 && (ru == NONE || (abs_lv & 1u64 << (lv & 63) as u64) == 0) {
                            bad_u = u;
                            ok = false;
                            break;
                        }
                        ud.tpos_seen = ts | SEEN_1;
                        if likely(touched_len < tch.len()) {
                            tch[touched_len] = u;
                        }
                        touched_len += 1;
                        if unlikely(lv == 0) {
                            if likely(units_len < self.units.len()) {
                                self.units[units_len] = u_aux;
                            }
                            units_len += 1;
                        } else {
                            if likely(msn < mst.len()) {
                                mst[msn] = u;
                            }
                            msn += 1;
                        }
                    }
                }
                if ok {
                    let cid = self.pool[r as usize + HDR_CID];
                    if unlikely(hints_len == self.hints_cap) {
                        self.grow_hints(hints_len + 1);
                    }
                    self.hints[hints_len] = (v_tpos & TPOS_MASK) as u64 << 32 | cid as u64;
                    hints_len += 1;
                }
            }
            if !ok {
                if v != v0 {
                    bad_v = v;
                }
                break;
            }
        }
        {
            let tch = self.touched.as_slice();
            let vd = self.vdata.as_mut_slice();
            let lim = touched_len.min(tch.len());
            for j in top..lim {
                let ui = tch[j] as usize;
                if likely(ui < vd.len()) {
                    vd[ui].tpos_seen &= TPOS_MASK;
                }
            }
        }
        let mut nt = top;
        if bad_u != NONE {
            let bi = bad_u as usize;
            self.vdata[bi].tpos_seen = self.vdata[bi].tpos_seen & TPOS_MASK | SEEN_2;
            if unlikely(nt == self.touched_cap) {
                self.grow_touched(nt + 1);
            }
            self.touched[nt] = bad_u;
            nt += 1;
        }
        if bad_v != NONE {
            let bi = bad_v as usize;
            self.vdata[bi].tpos_seen = self.vdata[bi].tpos_seen & TPOS_MASK | SEEN_2;
            if unlikely(nt == self.touched_cap) {
                self.grow_touched(nt + 1);
            }
            self.touched[nt] = bad_v;
            nt += 1;
        }
        self.touched_len = nt;
        return false;
    }

    @always_inline
    const fn unwind_trail(self: &mut Self, keep: usize, lims_len: usize, save_phase: bool) {
        static_assert(sizeof(DecVar) == 16, "DecVar layout");
        let tn = self.trail_len;
        if tn > keep {
            if save_phase {
                self.phase_dirty = true;
            }
            let pe = self.phase_epoch;
            let mask = self.lit_mask;
            let mut cur = self.cursor;
            let mut hlen = self.heap_len;
            {
                let tp = self.trail.as_slice();
                let vp = self.val.as_mut_slice();
                let dp = self.dec.as_mut_slice();
                let ha = self.hact.as_mut_slice();
                if likely(tn <= tp.len() && mask as usize < vp.len()) {
                    let mut j = tn;
                    while j > keep {
                        j -= 1;
                        let l = tp[j];
                        vp[(l & mask) as usize] = V_UNSET;
                        vp[((l ^ 1) & mask) as usize] = V_UNSET;
                        let v = l >> 1;
                        let vi = v as usize;
                        if likely(vi < dp.len()) {
                            let d = &mut dp[vi];
                            if save_phase {
                                d.phase = (l & 1) as u8;
                                d.phase_epoch = pe;
                            }
                            if d.hpos == NONE {
                                let act = d.act;
                                if act != 0 {
                                    let p = hlen as u32;
                                    hlen += 1;
                                    Sat::heap_up_raw(ha, dp, p, act << HVAR_SHIFT | HVAR_MASK ^ v as u64);
                                } else if v < cur {
                                    cur = v;
                                }
                            }
                        }
                    }
                }
            }
            self.heap_len = hlen;
            self.cursor = cur;
            self.trail_len = keep;
        }
        self.lims_len = lims_len;
        self.qhead = keep;
    }

    const fn backtrack(self: &mut Self, lv: u32) {
        if self.lims_len as u32 <= lv {
            return;
        }
        let keep = self.lims[lv as usize] as usize;
        self.unwind_trail(keep, lv as usize, true);
    }

    // ---- decisions: a 4-ary max-heap of the variables by activity (SIMD 4-child selection) -------

    // Every activity and the increment halved 18 times: each stays below 2 * ACT_MAX. Built in place
    // with 4-ary Floyd O(n) heapify (zero allocation).
    @cold
    const fn rescale(self: &mut Self) {
        let mut o: usize = 0;
        let blen = self.bumped_len;
        {
            let bmp = self.bumped.as_mut_slice();
            let dp = self.dec.as_mut_slice();
            for j in 0..blen {
                let v = bmp[j];
                let nv_a = dp[v as usize].act >> 18;
                dp[v as usize].act = nv_a;
                if nv_a != 0 {
                    bmp[o] = v;
                    o += 1;
                }
            }
        }
        self.bumped_len = o;
        self.inc = (self.inc >> 18) + 1;
        let n = self.heap_len;
        {
            let ha = self.hact.as_mut_slice();
            for i in 0..n {
                let k = ha[i];
                ha[i] = k >> 38 << HVAR_SHIFT | k & HVAR_MASK;
            }
        }
        if n > 1 {
            let mut p = (n - 2 >> 2) + 1;
            while p > 0 {
                p -= 1;
                self.heap_down(p as u32);
            }
        }
    }

    // Batch-bump all `n` distinct variables in `touched[0..n]`. Preserves exact sequential
    // `bump` semantics (including `rescale` point and `heap_up` order).
    @noinline
    const fn bump_touched_simd(self: &mut Self, n: usize) {
        let inc = self.inc;
        let mut bl = self.bumped_len;
        let mut j: usize = 0;
        let mut hit_max = false;
        {
            let tch = self.touched.as_slice();
            let dp = self.dec.as_mut_slice();
            let bmp = self.bumped.as_mut_slice();
            let ha = self.hact.as_mut_slice();
            let lim = n.min(tch.len());
            while j < lim {
                let v = tch[j];
                let vi = v as usize;
                if unlikely(vi >= dp.len()) {
                    j += 1;
                    continue;
                }
                let old = dp[vi].act;
                let na = old + inc;
                if unlikely(na > ACT_MAX) {
                    hit_max = true;
                    break;
                }
                dp[vi].act = na;
                let hp = dp[vi].hpos;
                if unlikely(old == 0) {
                    if likely(bl < bmp.len()) {
                        bmp[bl] = v;
                    }
                    bl += 1;
                }
                if hp != NONE {
                    Sat::heap_up_raw(ha, dp, hp, na << HVAR_SHIFT | HVAR_MASK ^ v as u64);
                }
                j += 1;
            }
        }
        self.bumped_len = bl;
        if unlikely(hit_max) {
            while j < n {
                self.bump(self.touched[j]);
                j += 1;
            }
        }
    }

    const fn bump(self: &mut Self, v: u32) {
        let vi = v as usize;
        let old = self.dec[vi].act;
        self.bumped[self.bumped_len] = v;
        self.bumped_len += (old == 0) as usize;
        let na = old + self.inc;
        self.dec[vi].act = na;
        let p = self.dec[vi].hpos;
        let kv = na << HVAR_SHIFT | HVAR_MASK ^ v as u64;
        if p != NONE {
            self.hact[p as usize] = kv;
        }
        if unlikely(na > ACT_MAX) {
            self.rescale();
            return;
        }
        if p != NONE {
            self.heap_up_key(p, kv);
        }
    }

    // The unassigned variable of highest activity, the lower index first, NONE when every variable has a
    // value: the heap's first unassigned one, or the first unassigned one of activity 0 from `cursor`.
    const fn pick_var(self: &mut Self) u32 {
        let nv = (self.nl >> 1) as u32;
        // Fast path: when heap top has positive activity it strictly beats any zero-activity `cursor` var.
        for _k in 0..nv + 1 {
            let hl = self.heap_len;
            if hl == 0 || unlikely(hl > self.hact.len()) {
                break;
            }
            let top = self.hact[0];
            if unlikely(top < 1u64 << HVAR_SHIFT) {
                break;
            }
            let v = (top ^ HVAR_MASK) as u32 & HVAR_MASK as u32;
            let nhl = hl - 1;
            self.heap_len = nhl;
            let last_k = self.hact[nhl];
            let vi = v as usize;
            if likely(vi < self.dec.len()) {
                self.dec[vi].hpos = NONE;
            }
            if nhl != 0 {
                self.heap_down_key(0, last_k);
            }
            let li = (v << 1) as usize;
            if likely(li < self.val.len()) && self.val[li] == V_UNSET {
                return v;
            }
        }
        let mut c = self.cursor as usize;
        let nv_u = nv as usize;
        {
            let vp = self.val.as_slice();
            let max_c = nv_u.min(vp.len() >> 1);
            while c <= max_c && max_c - c >= 8 {
                let v16 = simd::load::<u8, 16>(vp, c << 1);
                if simd::reduce_min(v16) != 0 {
                    c += 8;
                } else {
                    break;
                }
            }
            let dp = self.dec.as_slice();
            let max_d = max_c.min(dp.len());
            while c < max_d {
                if vp[c << 1] == V_UNSET && dp[c].hpos == NONE && dp[c].act == 0 {
                    break;
                }
                c += 1;
            }
        }
        self.cursor = c as u32;
        for _k in 0..nv + 1 {
            let hl = self.heap_len;
            if hl == 0 || unlikely(hl > self.hact.len()) {
                break;
            }
            let top = self.hact[0];
            let v = (top ^ HVAR_MASK) as u32 & HVAR_MASK as u32;
            let li = (v << 1) as usize;
            if likely(li < self.val.len()) && self.val[li] == V_UNSET && self.cursor < nv && self.before(self.cursor, v) {
                return self.cursor;
            }
            let nhl = hl - 1;
            self.heap_len = nhl;
            let last_k = self.hact[nhl];
            let vi = v as usize;
            if likely(vi < self.dec.len()) {
                self.dec[vi].hpos = NONE;
            }
            if nhl != 0 {
                self.heap_down_key(0, last_k);
            }
            if likely(li < self.val.len()) && self.val[li] == V_UNSET {
                return v;
            }
        }
        return pick(self.cursor < nv, self.cursor, NONE);
    }

    @always_inline
    const fn heap_push_key(self: &mut Self, kv: u64) {
        let p = self.heap_len as u32;
        self.heap_len += 1;
        self.heap_up_key(p, kv);
    }

    // Whether variable `a` goes before `b`: higher activity, then lower index.
    @always_inline
    const fn before(self: &Self, a: u32, b: u32) bool {
        let x = self.dec[a as usize].act;
        let y = self.dec[b as usize].act;
        return x > y || x == y && a < b;
    }

    @always_inline
    const fn heap_up_raw(ha: []mut u64, dp: []mut DecVar, p0: u32, kv: u64) {
        let mut p = p0 as usize;
        let ha_len = ha.len();
        let dp_len = dp.len();
        if unlikely(p >= ha_len) {
            return;
        }
        for _k in 0..16 {
            if p == 0 {
                break;
            }
            let up = p - 1 >> 2;
            if unlikely(up >= ha_len) {
                break;
            }
            let ku = ha[up];
            if kv <= ku {
                break;
            }
            ha[p] = ku;
            let vi = (ku ^ HVAR_MASK) as usize & HVAR_MASK as usize;
            if likely(vi < dp_len) {
                dp[vi].hpos = p as u32;
            }
            p = up;
        }
        if likely(p < ha_len) {
            ha[p] = kv;
        }
        let vi = (kv ^ HVAR_MASK) as usize & HVAR_MASK as usize;
        if likely(vi < dp_len) {
            dp[vi].hpos = p as u32;
        }
    }

    const fn heap_up_key(self: &mut Self, p0: u32, kv: u64) {
        let ha = self.hact.as_mut_slice();
        let dp = self.dec.as_mut_slice();
        Sat::heap_up_raw(ha, dp, p0, kv);
    }

    const fn heap_down(self: &mut Self, p0: u32) {
        let kv = self.hact[p0 as usize];
        self.heap_down_key(p0, kv);
    }

    const fn heap_down_key(self: &mut Self, p0: u32, kv: u64) {
        let mut p = p0 as usize;
        let ha = self.hact.as_mut_slice();
        let n = self.heap_len.min(ha.len());
        if unlikely(p >= n) {
            return;
        }
        let dp = self.dec.as_mut_slice();
        let dp_len = dp.len();
        for _k in 0..16 {
            let mut ch = (p << 2).wrapping_add(1);
            if ch >= n {
                break;
            }
            let ku = if n >= 4 && ch <= n - 4 {
                let k0 = ha[ch];
                let k1 = ha[ch + 1];
                let k2 = ha[ch + 2];
                let k3 = ha[ch + 3];
                let m01 = pick(k1 > k0, k1, k0);
                let i01: usize = pick(k1 > k0, 1, 0);
                let m23 = pick(k3 > k2, k3, k2);
                let i23: usize = pick(k3 > k2, 3, 2);
                let best = pick(m23 > m01, m23, m01);
                ch = ch.wrapping_add(pick(m23 > m01, i23, i01));
                best
            } else {
                let mut best = ha[ch];
                let mut best_ch = ch;
                if n >= 2 && ch <= n - 2 {
                    let kr = ha[ch + 1];
                    if kr > best {
                        best = kr;
                        best_ch = ch + 1;
                    }
                }
                if n >= 3 && ch <= n - 3 {
                    let kr = ha[ch + 2];
                    if kr > best {
                        best = kr;
                        best_ch = ch + 2;
                    }
                }
                ch = best_ch;
                best
            };
            if ku <= kv {
                break;
            }
            if likely(p < n) {
                ha[p] = ku;
            }
            let vi = (ku ^ HVAR_MASK) as usize & HVAR_MASK as usize;
            if likely(vi < dp_len) {
                dp[vi].hpos = p as u32;
            }
            p = ch;
        }
        if likely(p < n) {
            ha[p] = kv;
        }
        let vi = (kv ^ HVAR_MASK) as usize & HVAR_MASK as usize;
        if likely(vi < dp_len) {
            dp[vi].hpos = p as u32;
        }
    }
}
