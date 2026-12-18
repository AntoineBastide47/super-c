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

// A literal's value (`Sat.val`, by literal).
const V_UNSET: u8 = 0;
const V_TRUE: u8 = 1;
const V_FALSE: u8 = 2;

// 8-byte linked-list watch node stored in flat `Sat.wlink` (16 nodes per 128 B cache line, power-of-2
// indexing; `2*c` and `2*c+1` sit adjacent so partner `blk` updates stay on the same cache line):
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
    p_pool: *mut u32,
    // Pool offsets (`cref`) of live learned long clauses eligible for `reduce_db` (`lbd > REDUCE_KEEP_LBD`).
    learnt_crefs: Vector<u32>,
    // Packed `(l0 << 32) | l1` pairs for original binary clauses, scanned sequentially by `probe`.
    orig_bins: Vector<u64>,
    // Two watched literals per clause (`2 * c` and `2 * c + 1`), linked by literal from `whead`.
    whead: Vector<u32>,
    p_whead: *mut u32,
    wlink: Vector<WLink>,
    p_wlink: *mut WLink,
    cref_of: Vector<u32>,
    p_cref_of: *mut u32,
    cl_cap: usize,
    cl_hi: usize,
    free_clauses: Vector<u32>,
    // Binary conflict descriptor populated when `propagate` returns `BIN_CONFLICT`.
    conflict_l0: u32,
    conflict_l1: u32,
    conflict_cid: u32,
    nl: usize,
    val: Vector<u8>,
    p_val: *mut u8,
    vdata: Vector<VarData>,
    p_vdata: *mut VarData,
    dec: Vector<DecVar>,
    p_dec: *mut DecVar,
    phase_epoch: u16,
    phase_dirty: bool,
    bumped: Vector<u32>,
    p_bumped: *mut u32,
    bumped_len: usize,
    bumped_cap: usize,
    inc: u64,
    // The decision order: variables of activity above 0 in a 4-ary max-heap of packed `u64` keys
    // `(act << 20) | (HVAR_MASK ^ v)` (`DecVar.hpos`: a variable's place, NONE outside), the others
    // by index from `cursor` on; every unassigned variable is in one.
    hact: Vector<u64>,
    p_hact: *mut u64,
    heap_len: usize,
    heap_cap: usize,
    cursor: u32,
    // Literal `l` is in the clause `load` reads when `lmark[l] == lstamp`.
    lmark: Vector<u16>,
    p_lmark: *mut u16,
    lstamp: u16,
    trail: Vector<u32>,
    p_trail: *mut u32,
    trail_len: usize,
    lims: Vector<u32>,
    p_lims: *mut u32,
    lims_len: usize,
    lims_cap: usize,
    qhead: usize,
    learnt: Vector<u32>,
    p_learnt: *mut u32,
    learnt_len: usize,
    learnt_cap: usize,
    hints: Vector<u64>, // trail position << 32 | clause id
    p_hints: *mut u64,
    hints_len: usize,
    hints_cap: usize,
    units: Vector<u32>,
    p_units: *mut u32,
    units_len: usize,
    units_cap: usize,
    touched: Vector<u32>,
    p_touched: *mut u32,
    touched_len: usize,
    touched_cap: usize,
    // Bitset of trail positions marked `SEEN_1` at the current conflict level (`analyze` backward scan).
    trail_seen: Vector<u64>,
    p_trail_seen: *mut u64,
    trail_seen_cap: usize,
    mstack: Vector<u32>,
    p_mstack: *mut u32,
    mstack_cap: usize,
    lv_mark: Vector<u16>,
    p_lv_mark: *mut u16,
    lv_stamp: u16,
    reduce_cands: Vector<u64>,
    sort_buf: Vector<u64>,
    probe_deg: Vector<u32>,
    probe_skip: Vector<u16>,
    p_probe_skip: *mut u16,
    probe_stamp: u16,
    conflicts: u32,
    next_reduce: u32,
    reduce_inc: u32,
    next_id: u32,
    pub(package) steps: u32,
    pub(package) proof: Vector<u32>,
    proof_len: usize,
    proof_cap: usize,
    p_proof: *mut u32,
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
        let pool_used = self.pool_len.max(self.pool_hi) * sizeof(u32);
        if pool_used > keep || self.pool.capacity() * sizeof(u32) > va_pool {
            vec_decommit_used(&mut self.pool, pool_used, keep, va_pool);
            self.pool_cap = 0;
            self.p_pool = null;
        }
        self.pool_len = 0;
        self.pool_hi = 0;
        let proof_used = self.proof_len.max(self.proof.len()) * sizeof(u32);
        if proof_used > keep || self.proof.capacity() * sizeof(u32) > va_pool {
            vec_decommit_used(&mut self.proof, proof_used, keep, va_pool);
            self.proof_cap = 0;
            self.p_proof = null;
        }
        self.proof_len = 0;
        self.nclauses = 0;
        vec_decommit_keep(&mut self.learnt_crefs, keep, va_aux);
        vec_decommit_keep(&mut self.orig_bins, keep, va_aux);
        vec_decommit_keep(&mut self.reduce_cands, keep, va_aux);
        vec_decommit_keep(&mut self.sort_buf, keep, va_aux);
        if self.lims_cap * sizeof(u32) > keep {
            vec_decommit_used(&mut self.lims, self.lims_cap * sizeof(u32), keep, va_aux);
            self.p_lims = null;
            self.lims_cap = 0;
        }
        self.lims_len = 0;
        if self.learnt_cap * sizeof(u32) > keep {
            vec_decommit_used(&mut self.learnt, self.learnt_cap * sizeof(u32), keep, va_aux);
            self.p_learnt = null;
            self.learnt_cap = 0;
        }
        self.learnt_len = 0;
        if self.hints_cap * sizeof(u64) > keep {
            vec_decommit_used(&mut self.hints, self.hints_cap * sizeof(u64), keep, va_aux);
            self.p_hints = null;
            self.hints_cap = 0;
        }
        self.hints_len = 0;
        if self.units_cap * sizeof(u32) > keep {
            vec_decommit_used(&mut self.units, self.units_cap * sizeof(u32), keep, va_aux);
            self.p_units = null;
            self.units_cap = 0;
        }
        self.units_len = 0;
        if self.touched_cap * sizeof(u32) > keep {
            vec_decommit_used(&mut self.touched, self.touched_cap * sizeof(u32), keep, va_aux);
            self.p_touched = null;
            self.touched_cap = 0;
        }
        self.touched_len = 0;
        vec_decommit_keep(&mut self.trail_seen, keep, va_aux);
        self.p_trail_seen = null;
        self.trail_seen_cap = 0;
        if self.mstack_cap * sizeof(u32) > keep {
            vec_decommit_used(&mut self.mstack, self.mstack_cap * sizeof(u32), keep, va_aux);
            self.p_mstack = null;
            self.mstack_cap = 0;
        }
        if self.lv_mark.len() * sizeof(u16) > keep {
            vec_decommit_keep(&mut self.lv_mark, keep, va_aux);
            self.p_lv_mark = null;
            self.lv_stamp = 0;
        }
        if self.lmark.len() * sizeof(u16) > keep {
            vec_decommit_keep(&mut self.lmark, keep, va_aux);
            self.p_lmark = null;
            self.lstamp = 0;
        }
        if self.probe_skip.len() * sizeof(u16) > keep {
            vec_decommit_keep(&mut self.probe_skip, keep, va_aux);
            self.p_probe_skip = null;
            self.probe_stamp = 0;
        }
        vec_decommit_keep(&mut self.probe_deg, keep, va_aux);
        let nc_used = self.nclauses.max(self.cl_hi);
        let wl_used = 2 * nc_used * sizeof(WLink);
        let cr_used = nc_used * sizeof(u32);
        if wl_used > keep || self.wlink.capacity() * sizeof(WLink) > va_cl {
            vec_decommit_used(&mut self.wlink, wl_used, keep, va_cl);
            vec_decommit_used(&mut self.cref_of, cr_used, keep, va_cl);
            self.cl_cap = 0;
            self.p_wlink = null;
            self.p_cref_of = null;
        } else if cr_used > keep || self.cref_of.capacity() * sizeof(u32) > va_cl {
            vec_decommit_used(&mut self.cref_of, cr_used, keep, va_cl);
            self.cl_cap = 0;
            self.p_cref_of = null;
        }
        self.cl_hi = 0;
        vec_decommit_keep(&mut self.free_clauses, keep, va_aux);
        vec_decommit_keep(&mut self.whead, keep, va_cl);
        self.nl = 0;
        self.p_whead = null;
        vec_decommit_keep(&mut self.val, keep, va_aux);
        self.p_val = null;
        vec_decommit_keep(&mut self.vdata, keep, va_cl);
        self.p_vdata = null;
        vec_decommit_keep(&mut self.dec, keep, va_cl);
        self.p_dec = null;
        if self.bumped_cap * sizeof(u32) > keep {
            vec_decommit_used(&mut self.bumped, self.bumped_cap * sizeof(u32), keep, va_aux);
            self.p_bumped = null;
            self.bumped_cap = 0;
        }
        self.bumped_len = 0;
        if self.heap_cap * sizeof(u64) > keep {
            vec_decommit_used(&mut self.hact, self.heap_cap * sizeof(u64), keep, va_aux);
            self.p_hact = null;
            self.heap_cap = 0;
        }
        self.heap_len = 0;
        let tr_used = (self.nl >> 1) * sizeof(u32);
        if tr_used > keep || self.trail.capacity() * sizeof(u32) > va_aux {
            vec_decommit_used(&mut self.trail, tr_used, keep, va_aux);
            self.p_trail = null;
        }
        self.trail_len = 0;
        self.phase_epoch = 1;
        self.phase_dirty = false;
        self.nl = 0;
    }

    @cold
    fn grow_units(self: &mut Self, need: usize) *mut u32 {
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
        }
        self.units_cap = self.units.capacity();
        self.p_units = self.units.as_mut_ptr();
        return self.p_units;
    }

    @cold
    fn grow_lims(self: &mut Self, need: usize) *mut u32 {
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
        }
        self.lims_cap = self.lims.capacity();
        self.p_lims = self.lims.as_mut_ptr();
        return self.p_lims;
    }

    @cold
    fn grow_touched(self: &mut Self, need: usize) *mut u32 {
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
        }
        self.touched_cap = self.touched.capacity();
        self.p_touched = self.touched.as_mut_ptr();
        return self.p_touched;
    }

    @cold
    fn grow_learnt(self: &mut Self, need: usize) *mut u32 {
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
        }
        self.learnt_cap = self.learnt.capacity();
        self.p_learnt = self.learnt.as_mut_ptr();
        return self.p_learnt;
    }

    @cold
    fn grow_hints(self: &mut Self, need: usize) *mut u64 {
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
        }
        self.hints_cap = self.hints.capacity();
        self.p_hints = self.hints.as_mut_ptr();
        return self.p_hints;
    }

    @cold
    fn grow_mstack(self: &mut Self, need: usize) *mut u32 {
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
        }
        self.mstack_cap = self.mstack.capacity();
        self.p_mstack = self.mstack.as_mut_ptr();
        return self.p_mstack;
    }

    // Allocate decision/heap buffers once on entry to the search loop (skipped by root-only calls).
    @cold
    fn ensure_search_bufs(self: &mut Self, nv: usize) {
        let need = (nv + 1).max(64);
        if self.lims_cap == 0 {
            let _ = self.grow_lims(256);
        }
        if self.heap_cap < need {
            if self.hact.capacity() < need {
                self.hact.reserve_exact(need - self.hact.len());
            }
            self.heap_cap = self.hact.capacity();
            self.p_hact = self.hact.as_mut_ptr();
        }
        if self.bumped_cap < need {
            if self.bumped.capacity() < need {
                self.bumped.reserve_exact(need - self.bumped.len());
            }
            self.bumped_cap = self.bumped.capacity();
            self.p_bumped = self.bumped.as_mut_ptr();
        }
    }

    // Allocate small initial conflict-analysis buffers on the first conflict; they grow on demand
    // instead of reserving `nv + 1` elements for every large CNF.
    @cold
    fn ensure_analyze_bufs(self: &mut Self, nv: usize) {
        let need = (nv + 1).max(64);
        if self.touched_cap == 0 {
            let _ = self.grow_touched(256);
        }
        if self.learnt_cap == 0 {
            let _ = self.grow_learnt(256);
        }
        if self.hints_cap == 0 {
            let _ = self.grow_hints(256);
        }
        if self.units_cap == 0 {
            let _ = self.grow_units(256);
        }
        if self.mstack_cap == 0 {
            let _ = self.grow_mstack(256);
        }
        if self.bumped_cap < need {
            if self.bumped.capacity() < need {
                self.bumped.reserve_exact(need - self.bumped.len());
            }
            self.bumped_cap = self.bumped.capacity();
            self.p_bumped = self.bumped.as_mut_ptr();
        }
        if self.heap_cap < need {
            if self.hact.capacity() < need {
                self.hact.reserve_exact(need - self.hact.len());
            }
            self.heap_cap = self.hact.capacity();
            self.p_hact = self.hact.as_mut_ptr();
        }
        let need_ts = (nv + 63 >> 6) + 2;
        if self.trail_seen_cap < need_ts {
            if self.trail_seen.capacity() < need_ts {
                self.trail_seen.clear_copy();
                self.trail_seen.reserve_exact(need_ts);
            }
            self.trail_seen.resize_default(need_ts);
            self.trail_seen_cap = self.trail_seen.len();
            self.p_trail_seen = self.trail_seen.as_mut_ptr();
        }
    }

    @cold
    fn grow_pool(self: &mut Self, need: usize) {
        let cap = self.pool.capacity();
        if need > cap {
            let alloc = (cap * 2).max(1024).max(need);
            self.pool.reserve_exact(alloc - self.pool.len());
        }
        self.pool_cap = self.pool.capacity();
        self.p_pool = self.pool.as_mut_ptr();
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
        if self.lr_spill == null {
            vec_grow_zero_u32(&mut self.proof, nc);
            self.proof_cap = nc;
        } else {
            self.proof_cap = self.proof.capacity();
        }
        self.p_proof = self.proof.as_mut_ptr();
    }

    @cold
    @noinline
    fn grow_clauses(self: &mut Self, need_c: usize) {
        let cap = self.cref_of.capacity();
        if need_c > cap {
            let alloc = (cap * 2).max(512).max(need_c);
            self.cref_of.reserve_exact(alloc - self.cref_of.len());
            let need_w = 2 * alloc;
            if need_w > self.wlink.capacity() {
                self.wlink.reserve_exact(need_w - self.wlink.len());
            }
        } else {
            let need_w = 2 * need_c;
            if need_w > self.wlink.capacity() {
                let alloc_w = (self.wlink.capacity() * 2).max(1024).max(need_w);
                self.wlink.reserve_exact(alloc_w - self.wlink.len());
            }
        }
        self.cl_cap = self.cref_of.capacity().min(self.wlink.capacity() >> 1);
        self.p_wlink = self.wlink.as_mut_ptr();
        self.p_cref_of = self.cref_of.as_mut_ptr();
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

    @always_inline
    const fn add_watch(self: &mut Self, node: u32, l: u32, blk: u32) {
        let li = l as usize;
        let wh = self.p_whead;
        unsafe self.p_wlink[node as usize] = WLink { next: unsafe wh[li], blk: blk };
        unsafe wh[li] = node;
    }

    // Whether variable `v` is true in the model `solve` found.
    pub(package) const fn holds(self: &Self, v: u32) bool {
        return unsafe self.p_val[(v << 1) as usize] == V_TRUE;
    }

    // The decision level at which `solve` assigned variable `v`.
    pub(package) const fn level_of(self: &Self, v: u32) u32 {
        return unsafe self.p_vdata[v as usize].level;
    }

    // Whether variable `v` was forced at decision level 0.
    pub(package) const fn root_fixed(self: &Self, v: u32) bool {
        return unsafe self.p_val[(v << 1) as usize] != V_UNSET && unsafe self.p_vdata[v as usize].level == 0;
    }

    // Current VSIDS activity of variable `v`.
    pub(package) const fn activity(self: &Self, v: u32) u64 {
        return unsafe self.p_dec[v as usize].act;
    }

    // Decide `cnf` within `budget` steps: SAT_MODEL (a model, `holds`), SAT_REFUTED (`proof` derives the
    // empty clause) or SAT_ABORT.
    @cold
    fn spill_proof(self: &mut Self) {
        let lr = unsafe &mut *self.lr_spill;
        let _ = lr.replay_buf(self.p_proof, self.proof_len);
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
            let _ = lr.check_buf(self.p_proof, self.proof_len);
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
        let want_bins = do_probe && nc >= PROBE_MIN_CLAUSES;
        self.steps = 0;
        let mut s: u32 = 0;
        self.next_id = nc as u32 + 1;
        let ep = cnf.p_ends;
        let clits = cnf.p_lits;
        for j in 0..nc {
            let e = unsafe ep[j];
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
            let prp = prior.as_ptr();
            let dp = self.p_dec;
            for j in 0..np {
                let v = unsafe prp[j];
                if v == 0 || v >= cnf.nv {
                    continue;
                }
                let vi = v as usize;
                let w = (np - j) as u64 << 2;
                let cur_a = unsafe dp[vi].act;
                if cur_a == 0 {
                    unsafe self.p_bumped[self.bumped_len] = v;
                    self.bumped_len += 1;
                }
                let na = if w > cur_a {
                    unsafe dp[vi].act = w;
                    w
                } else {
                    cur_a
                };
                if unsafe self.p_val[(v << 1) as usize] == V_UNSET {
                    let hp = unsafe dp[vi].hpos;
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
                let _ = self.grow_lims(self.lims_len + 1);
            }
            unsafe self.p_lims[self.lims_len] = self.trail_len as u32;
            self.lims_len += 1;
            let dp = self.p_dec;
            let vi = v as usize;
            let sign: u32 = pick(unsafe dp[vi].phase_epoch == self.phase_epoch, unsafe dp[vi].phase, 1u32);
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
        vec_simd_fill_u32(&mut self.whead, nl, NONE);
        self.nl = nl;
        self.p_whead = self.whead.as_mut_ptr();
        if self.cl_cap == 0 {
            self.p_wlink = self.wlink.as_mut_ptr();
            self.p_cref_of = self.cref_of.as_mut_ptr();
            self.cl_cap = self.cref_of.capacity().min(self.wlink.capacity() >> 1);
        }
        vec_simd_fill_u8(&mut self.val, nl, V_UNSET);
        let n = nv as usize;
        if self.vdata.len() < n {
            self.vdata.resize_default(n);
        }
        if self.trail.capacity() < n {
            self.trail.reserve_exact(n - self.trail.len());
        }
        let hpp = self.hact.as_ptr();
        let dp = self.dec.as_mut_ptr();
        let hlen = self.heap_len;
        for hj in 0..hlen {
            unsafe dp[(unsafe hpp[hj] ^ HVAR_MASK) as usize & HVAR_MASK as usize].hpos = NONE;
        }
        self.heap_len = 0;
        let bmp = self.bumped.as_ptr();
        let blen = self.bumped_len;
        for bj in 0..blen {
            unsafe dp[(unsafe bmp[bj]) as usize].act = 0;
        }
        self.bumped_len = 0;
        if self.dec.len() < n {
            self.dec.resize_default(n);
        }
        if self.phase_dirty {
            self.phase_epoch = self.phase_epoch.wrapping_add(1);
            if unlikely(self.phase_epoch == 0) {
                let dn = self.dec.len();
                let dp2 = self.dec.as_mut_ptr();
                for j in 0..dn {
                    unsafe dp2[j].phase_epoch = 0;
                }
                self.phase_epoch = 1;
            }
            self.phase_dirty = false;
        }
        self.p_val = self.val.as_mut_ptr();
        self.p_vdata = self.vdata.as_mut_ptr();
        self.p_dec = self.dec.as_mut_ptr();
        self.p_trail = self.trail.as_mut_ptr();
        self.p_proof = self.proof.as_mut_ptr();
        self.proof_cap = if self.lr_spill == null {
            self.proof.len()
        } else {
            self.proof.capacity()
        };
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

    // Pointer and word length of the current proof buffer (used by `Kernel::covered_inc`).
    pub(package) const fn proof_ptr(self: &Self) *const u32 {
        return self.p_proof;
    }

    pub(package) const fn proof_len(self: &Self) usize {
        return self.proof_len;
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
        let pf = self.p_proof;
        let pw = self.proof_len;
        unsafe pf[pw] = cid;
        unsafe pf[pw + 1] = LRAT_ORIG_TAG;
        unsafe pf[pw + 2] = cnf_idx;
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
        if self.whead.len() < new_nl {
            self.whead.reserve(new_nl - self.whead.len());
            while self.whead.len() < new_nl {
                self.whead.push(NONE);
            }
        }
        let wp = self.whead.as_mut_ptr();
        for i in old_nl..new_nl {
            unsafe wp[i] = NONE;
        }
        self.p_whead = wp;
        self.nl = new_nl;
        if self.cl_cap == 0 {
            self.p_wlink = self.wlink.as_mut_ptr();
            self.p_cref_of = self.cref_of.as_mut_ptr();
            self.cl_cap = self.cref_of.capacity().min(self.wlink.capacity() >> 1);
        }
        if self.val.len() < new_nl {
            self.val.reserve(new_nl - self.val.len());
            while self.val.len() < new_nl {
                self.val.push(V_UNSET);
            }
        }
        let vp = self.val.as_mut_ptr();
        for i in old_nl..new_nl {
            unsafe vp[i] = V_UNSET;
        }
        self.p_val = vp;
        if self.vdata.len() < new_n {
            self.vdata.resize_default(new_n);
        }
        let vdp = self.vdata.as_mut_ptr();
        for i in old_nv..new_n {
            unsafe vdp[i] = VarData::default();
        }
        self.p_vdata = vdp;
        if self.dec.len() < new_n {
            self.dec.resize_default(new_n);
        }
        let dp = self.dec.as_mut_ptr();
        for i in old_nv..new_n {
            unsafe dp[i] = DecVar::default();
        }
        self.p_dec = dp;
        if self.trail.capacity() < new_n {
            self.trail.reserve_exact(new_n - self.trail.len());
            self.p_trail = self.trail.as_mut_ptr();
        }
        if self.lmark.len() < new_nl {
            vec_grow_zero_u16(&mut self.lmark, new_nl);
        }
        let lmp = self.lmark.as_mut_ptr();
        for i in old_nl..new_nl {
            unsafe lmp[i] = 0;
        }
        self.p_lmark = lmp;
        self.nl = new_nl;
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
    fn inc_load_clause(self: &mut Self, clits: *const u32, s: u32, e: u32, id: u32) bool {
        let raw = e - s;
        if raw == 0 {
            self.step0(id);
            return false;
        }
        if raw == 1 {
            return self.load_unit(unsafe clits[s as usize], id);
        }
        let vp = self.p_val;
        if raw == 2 {
            let a = unsafe clits[s as usize];
            let b = unsafe clits[(s + 1) as usize];
            if a == (b ^ 1) {
                return true;
            }
            if a == b {
                return self.load_unit(a, id);
            }
            let va = unsafe vp[a as usize];
            let vb = unsafe vp[b as usize];
            if va == V_TRUE || vb == V_TRUE {
                return true;
            }
            if va == V_UNSET && vb == V_UNSET {
                let _ = self.add_binary(a, b, id);
                return true;
            }
            let vd = self.p_vdata;
            if va == V_UNSET || vb == V_UNSET {
                let (u0, f0) = pick(va == V_UNSET, (a, b), (b, a));
                let uid = self.next_id;
                self.next_id += 1;
                let need = self.proof_len + 6;
                if unlikely(need > self.proof_cap) {
                    self.grow_proof(need);
                }
                let pf = self.p_proof;
                let pw = self.proof_len;
                unsafe pf[pw] = uid;
                unsafe pf[pw + 1] = 1;
                unsafe pf[pw + 2] = u0;
                unsafe pf[pw + 3] = 2;
                unsafe pf[pw + 4] = unsafe vd[(f0 >> 1) as usize].aux;
                unsafe pf[pw + 5] = id;
                self.proof_len = pw + 6;
                self.proof_words = self.proof_len;
                self.assign_no_reason(u0);
                unsafe vd[(u0 >> 1) as usize].aux = uid;
                return true;
            }
            if unlikely(self.units_cap < 3) {
                let _ = self.grow_units(3);
            }
            let uout = self.p_units;
            unsafe uout[0] = unsafe vd[(a >> 1) as usize].aux;
            unsafe uout[1] = unsafe vd[(b >> 1) as usize].aux;
            unsafe uout[2] = id;
            self.units_len = 3;
            self.empty_step();
            return false;
        }
        if raw == 3 {
            let a = unsafe clits[s as usize];
            let b = unsafe clits[(s + 1) as usize];
            let c = unsafe clits[(s + 2) as usize];
            if a == (b ^ 1) || a == (c ^ 1) || b == (c ^ 1) {
                return true;
            }
            if a != b && a != c && b != c {
                let va = unsafe vp[a as usize];
                let vb = unsafe vp[b as usize];
                let vc = unsafe vp[c as usize];
                if va == V_TRUE || vb == V_TRUE || vc == V_TRUE {
                    return true;
                }
                let nu = (va == V_UNSET) as u32 + (vb == V_UNSET) as u32 + (vc == V_UNSET) as u32;
                if nu >= 2 {
                    let start = self.pool_len;
                    let lbase = start + HDR_WORDS;
                    let pp = self.p_pool;
                    if va == V_UNSET && vb == V_UNSET {
                        unsafe pp[lbase] = a;
                        unsafe pp[lbase + 1] = b;
                        unsafe pp[lbase + 2] = c;
                    } else if va == V_UNSET {
                        unsafe pp[lbase] = a;
                        unsafe pp[lbase + 1] = c;
                        unsafe pp[lbase + 2] = b;
                    } else {
                        unsafe pp[lbase] = b;
                        unsafe pp[lbase + 1] = c;
                        unsafe pp[lbase + 2] = a;
                    }
                    self.pool_len = lbase + 3;
                    let _ = self.add_long_clause(start as u32, 3, id, 0);
                    return true;
                }
            }
        }
        if unlikely(self.lmark.len() < self.nl) {
            vec_grow_zero_u16(&mut self.lmark, self.nl);
            self.p_lmark = self.lmark.as_mut_ptr();
        }
        self.lstamp = self.lstamp.wrapping_add(1);
        if unlikely(self.lstamp == 0) {
            zero_vec(&mut self.lmark);
            self.lstamp = 1;
        }
        let st = self.lstamp;
        let lmp = self.p_lmark;
        let start = self.pool_len;
        let lbase = start + HDR_WORDS;
        let pp = self.p_pool;
        let mut p = lbase;
        let mut n_unset: usize = 0;
        let mut u0_pos: usize = 0;
        let mut u1_pos: usize = 0;
        for j in s..e {
            let l = unsafe clits[j as usize];
            if unsafe lmp[(l ^ 1) as usize] == st {
                return true;
            }
            if unsafe lmp[l as usize] != st {
                unsafe lmp[l as usize] = st;
                let lv = unsafe vp[l as usize];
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
                unsafe pp[p] = l;
                p += 1;
            }
        }
        let n = p - lbase;
        if n == 0 {
            self.step0(id);
            return false;
        }
        if n == 1 {
            return self.load_unit(unsafe pp[lbase], id);
        }
        let vd = self.p_vdata;
        if n_unset == 0 {
            if unlikely(self.units_cap <= n) {
                let _ = self.grow_units(n + 1);
            }
            let uout = self.p_units;
            for j in 0..n {
                unsafe uout[j] = unsafe vd[(unsafe pp[lbase + j] >> 1) as usize].aux;
            }
            unsafe uout[n] = id;
            self.units_len = n + 1;
            self.empty_step();
            return false;
        }
        if n_unset == 1 {
            let u0 = unsafe pp[lbase + u0_pos];
            let uid = self.next_id;
            self.next_id += 1;
            let need = self.proof_len + 4 + n;
            if unlikely(need > self.proof_cap) {
                self.grow_proof(need);
            }
            let pf = self.p_proof;
            let mut pw = self.proof_len;
            unsafe pf[pw] = uid;
            unsafe pf[pw + 1] = 1;
            unsafe pf[pw + 2] = u0;
            unsafe pf[pw + 3] = n as u32;
            pw += 4;
            for j in 0..n {
                if j != u0_pos {
                    unsafe pf[pw] = unsafe vd[(unsafe pp[lbase + j] >> 1) as usize].aux;
                    pw += 1;
                }
            }
            unsafe pf[pw] = id;
            self.proof_len = pw + 1;
            self.proof_words = self.proof_len;
            self.assign_no_reason(u0);
            unsafe vd[(u0 >> 1) as usize].aux = uid;
            return true;
        }
        // Place two `V_UNSET` literals at watched positions 0 and 1 (`u0_pos < u1_pos` always).
        if u0_pos != 0 {
            let tmp = unsafe pp[lbase];
            unsafe pp[lbase] = unsafe pp[lbase + u0_pos];
            unsafe pp[lbase + u0_pos] = tmp;
        }
        if u1_pos != 1 {
            let tmp = unsafe pp[lbase + 1];
            unsafe pp[lbase + 1] = unsafe pp[lbase + u1_pos];
            unsafe pp[lbase + u1_pos] = tmp;
        }
        if n == 2 {
            let _ = self.add_binary(unsafe pp[lbase], unsafe pp[lbase + 1], id);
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
                let keep = (unsafe self.p_lims[0]) as usize;
                self.unwind_trail(keep, 0, false);
            }
            if self.phase_dirty {
                self.phase_epoch = self.phase_epoch.wrapping_add(1);
                if unlikely(self.phase_epoch == 0) {
                    let dn = self.dec.len();
                    let dp2 = self.dec.as_mut_ptr();
                    for j in 0..dn {
                        unsafe dp2[j].phase_epoch = 0;
                    }
                    self.phase_epoch = 1;
                }
                self.phase_dirty = false;
            }
            if self.heap_len != 0 || self.bumped_len != 0 {
                let hpp = self.hact.as_ptr();
                let dp = self.dec.as_mut_ptr();
                let hlen = self.heap_len;
                for hj in 0..hlen {
                    unsafe dp[(unsafe hpp[hj] ^ HVAR_MASK) as usize & HVAR_MASK as usize].hpos = NONE;
                }
                self.heap_len = 0;
                let bmp = self.bumped.as_ptr();
                let blen = self.bumped_len;
                for bj in 0..blen {
                    unsafe dp[(unsafe bmp[bj]) as usize].act = 0;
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
            let prev_lits = if self.inc_nc == 0 {
                0usize
            } else {
                (unsafe cnf.p_ends[self.inc_nc - 1]) as usize
            };
            let delta_lits = cnf.lits_len - prev_lits;
            let delta_cls = nc - self.inc_nc;
            let need_pool = self.pool_len + delta_lits + delta_cls * HDR_WORDS + 16;
            if unlikely(need_pool > self.pool_cap) {
                self.grow_pool(need_pool);
            }
            let ep = cnf.p_ends;
            let clits = cnf.p_lits;
            let mut s: u32 = if self.inc_nc == 0 {
                0u32
            } else {
                unsafe ep[self.inc_nc - 1]
            };
            for j in self.inc_nc..nc {
                let e = unsafe ep[j];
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
        if assump != NONE && unsafe self.p_val[assump as usize] == V_FALSE {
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
        if assump != NONE && unsafe self.p_val[assump as usize] == V_UNSET {
            if unlikely(self.lims_len == self.lims_cap) {
                let _ = self.grow_lims(self.lims_len + 1);
            }
            unsafe self.p_lims[self.lims_len] = self.trail_len as u32;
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
                if self.lims_len == 0 && assump != NONE && unsafe self.p_val[assump as usize] == V_FALSE {
                    return SAT_REFUTED;
                }
                continue;
            }
            if self.lims_len == 0 && assump != NONE {
                let av = unsafe self.p_val[assump as usize];
                if av == V_FALSE {
                    return SAT_REFUTED;
                }
                if av == V_UNSET {
                    if unlikely(self.lims_len == self.lims_cap) {
                        let _ = self.grow_lims(self.lims_len + 1);
                    }
                    unsafe self.p_lims[self.lims_len] = self.trail_len as u32;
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
                let _ = self.grow_lims(self.lims_len + 1);
            }
            unsafe self.p_lims[self.lims_len] = self.trail_len as u32;
            self.lims_len += 1;
            let dp = self.p_dec;
            let vi = v as usize;
            let sign: u32 = pick(unsafe dp[vi].phase_epoch == self.phase_epoch, unsafe dp[vi].phase, 1u32);
            self.assign_no_reason(v << 1 | sign);
        }
        return SAT_ABORT;
    }

    fn load_unit(self: &mut Self, l: u32, id: u32) bool {
        let lv = unsafe self.p_val[l as usize];
        if lv == V_TRUE {
            return true;
        }
        if lv == V_FALSE {
            if unlikely(self.units_cap < 2) {
                let _ = self.grow_units(2);
            }
            unsafe self.p_units[0] = unsafe self.p_vdata[(l >> 1) as usize].aux;
            unsafe self.p_units[1] = id;
            self.units_len = 2;
            self.empty_step();
            return false;
        }
        self.assign_no_reason(l);
        unsafe self.p_vdata[(l >> 1) as usize].aux = id;
        return true;
    }

    // Clause [s, e) of `clits` with proof id `id`: dropped when it holds both a literal and its negation,
    // assigned at level 0 when it is a unit. False when it refutes the clauses loaded before (the
    // proof then ends with the empty clause).
    fn load(self: &mut Self, clits: *const u32, s: u32, e: u32, id: u32, want_bins: bool) bool {
        let raw = e - s;
        if raw == 2 {
            let l0 = unsafe clits[s as usize];
            let l1 = unsafe clits[(s + 1) as usize];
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
        let pp = self.p_pool;
        if raw == 3 {
            let l0 = unsafe clits[s as usize];
            let l1 = unsafe clits[(s + 1) as usize];
            let l2 = unsafe clits[(s + 2) as usize];
            if l0 == (l1 ^ 1) || l0 == (l2 ^ 1) || l1 == (l2 ^ 1) {
                return true;
            }
            if l0 != l1 && l0 != l2 && l1 != l2 {
                let lbase = start + HDR_WORDS;
                unsafe pp[lbase] = l0;
                unsafe pp[lbase + 1] = l1;
                unsafe pp[lbase + 2] = l2;
                self.pool_len = lbase + 3;
                let _ = self.add_long_clause(start as u32, 3, id, 0);
                return true;
            }
        }
        if raw == 1 {
            return self.load_unit(unsafe clits[s as usize], id);
        }
        if unlikely(self.lmark.len() < self.nl) {
            vec_grow_zero_u16(&mut self.lmark, self.nl);
            self.p_lmark = self.lmark.as_mut_ptr();
        }
        self.lstamp = self.lstamp.wrapping_add(1);
        if unlikely(self.lstamp == 0) {
            zero_vec(&mut self.lmark);
            self.lstamp = 1;
        }
        let st = self.lstamp;
        let lmp = self.p_lmark;
        let lbase = start + HDR_WORDS;
        let mut p = lbase;
        for j in s..e {
            let l = unsafe clits[j as usize];
            if unsafe lmp[(l ^ 1) as usize] == st {
                return true;
            }
            if unsafe lmp[l as usize] != st {
                unsafe lmp[l as usize] = st;
                unsafe pp[p] = l;
                p += 1;
            }
        }
        let n = (p - lbase) as u32;
        if n == 0 {
            self.step0(id);
            return false;
        }
        if n == 1 {
            return self.load_unit(unsafe pp[lbase], id);
        }
        if n == 2 {
            let l0 = unsafe pp[lbase];
            let l1 = unsafe pp[lbase + 1];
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
            let _ = self.grow_units(1);
        }
        unsafe self.p_units[0] = id;
        self.units_len = 1;
        self.empty_step();
    }

    // The empty clause, from the hints in `units`.
    fn empty_step(self: &mut Self) {
        let nu = self.units_len;
        let up = self.p_units;
        let need = self.proof_len + 3 + nu;
        if self.lr == null && self.lr_spill != null && unlikely(need > PROOF_SPILL) {
            self.spill_proof();
        }
        if self.lr != null {
            let id = self.next_id;
            self.next_id += 1;
            let lr = unsafe &mut *self.lr;
            if lr.step_begin(id, null, 0) {
                for j in 0..nu {
                    lr.step_hint(unsafe up[j], id);
                }
                let _ = lr.step_end(null, 0);
            }
            self.proof_words += 3 + nu;
            return;
        }
        if unlikely(need > self.proof_cap) {
            self.grow_proof(need);
        }
        let pf = self.p_proof;
        let mut p = self.proof_len;
        unsafe pf[p] = self.next_id;
        self.next_id += 1;
        unsafe pf[p + 1] = 0;
        unsafe pf[p + 2] = nu as u32;
        p += 3;
        for j in 0..nu {
            unsafe pf[p + j] = unsafe up[j];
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
        unsafe self.p_cref_of[c] = id;
        let base = (c << 1) as u32;
        self.add_watch(base, l0, BIN_WATCH_BIT | l1);
        self.add_watch(base | 1, l1, BIN_WATCH_BIT | l0);
        return id;
    }

    @always_inline
    fn add_long_clause(self: &mut Self, start: u32, n: u32, id: u32, clause_lbd: u16) u32 {
        let c = self.alloc_clause();
        unsafe self.p_cref_of[c] = start;
        let pp = self.p_pool;
        let base = start as usize;
        unsafe pp[base + HDR_CID] = id;
        unsafe pp[base + HDR_META] = clause_lbd; // CF_LIVE == 0 in upper 16 bits
        unsafe pp[base + HDR_LEN] = n;
        let l0 = unsafe pp[base + HDR_WORDS];
        let l1 = unsafe pp[base + HDR_WORDS + 1];
        let wn = (c << 1) as u32;
        self.add_watch(wn, l0, l1);
        self.add_watch(wn | 1, l1, l0);
        return start;
    }

    @always_inline
    fn assign(self: &mut Self, l: u32, r: u32) {
        let v = (l >> 1) as usize;
        let vp = self.p_val;
        unsafe vp[l as usize] = V_TRUE;
        unsafe vp[(l ^ 1) as usize] = V_FALSE;
        let lv = self.lims_len as u32;
        let tn = self.trail_len;
        let vd = self.p_vdata;
        unsafe vd[v].level = lv;
        unsafe vd[v].reason = r;
        unsafe vd[v].tpos_seen = tn as u32;
        unsafe self.p_trail[tn] = l;
        self.trail_len = tn.wrapping_add(1);
        if unlikely(lv == 0 && r != NONE) {
            self.unit_step(l, r);
        }
    }

    @always_inline
    const fn assign_no_reason(self: &mut Self, l: u32) {
        let v = (l >> 1) as usize;
        let vp = self.p_val;
        unsafe vp[l as usize] = V_TRUE;
        unsafe vp[(l ^ 1) as usize] = V_FALSE;
        let lv = self.lims_len as u32;
        let tn = self.trail_len;
        let vd = self.p_vdata;
        unsafe vd[v].level = lv;
        unsafe vd[v].reason = NONE;
        unsafe vd[v].tpos_seen = tn as u32;
        unsafe self.p_trail[tn] = l;
        self.trail_len = tn.wrapping_add(1);
    }

    @always_inline
    fn assign_bin(self: &mut Self, l: u32, other: u32, cid: u32) {
        let v = (l >> 1) as usize;
        let vp = self.p_val;
        unsafe vp[l as usize] = V_TRUE;
        unsafe vp[(l ^ 1) as usize] = V_FALSE;
        let lv = self.lims_len as u32;
        let tn = self.trail_len;
        let vd = self.p_vdata;
        unsafe vd[v].level = lv;
        unsafe vd[v].reason = BIN_REASON_BIT | other;
        unsafe vd[v].tpos_seen = tn as u32;
        unsafe vd[v].aux = cid;
        unsafe self.p_trail[tn] = l;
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
        let pp = self.p_pool;
        let s = r as usize + HDR_WORDS;
        let n = (unsafe pp[r as usize + HDR_LEN]) as usize;
        let vd = self.p_vdata;
        let need = self.proof_len + 4 + n;
        if self.lr == null && self.lr_spill != null && unlikely(need > PROOF_SPILL) {
            self.spill_proof();
        }
        if self.lr != null {
            let lr = unsafe &mut *self.lr;
            let lit = l;
            if lr.step_begin(id, &lit, 1) {
                for j in s..s + n {
                    let m = unsafe pp[j];
                    if m != l {
                        lr.step_hint(unsafe vd[(m >> 1) as usize].aux, id);
                    }
                }
                lr.step_hint(unsafe pp[r as usize + HDR_CID], id);
                let _ = lr.step_end(&lit, 1);
            }
            self.proof_words += 4 + n;
        } else {
            if unlikely(need > self.proof_cap) {
                self.grow_proof(need);
            }
            let pf = self.p_proof;
            let mut p = self.proof_len;
            unsafe pf[p] = id;
            unsafe pf[p + 1] = 1;
            unsafe pf[p + 2] = l;
            unsafe pf[p + 3] = n as u32;
            p += 4;
            for j in s..s + n {
                let m = unsafe pp[j];
                if m != l {
                    unsafe pf[p] = unsafe vd[(m >> 1) as usize].aux;
                    p += 1;
                }
            }
            unsafe pf[p] = unsafe pp[r as usize + HDR_CID];
            self.proof_len = p + 1;
            self.proof_words = self.proof_len;
        }
        let vi = (l >> 1) as usize;
        unsafe vd[vi].aux = id;
        unsafe vd[vi].reason = NONE;
    }

    // The unit clause of `l`, propagated at level 0 by binary clause `(l, other)` of proof id `cid`.
    @cold
    @noinline
    fn unit_step_bin(self: &mut Self, l: u32, other: u32, cid: u32) {
        let id = self.next_id;
        self.next_id += 1;
        let vd = self.p_vdata;
        let need = self.proof_len + 6;
        if self.lr == null && self.lr_spill != null && unlikely(need > PROOF_SPILL) {
            self.spill_proof();
        }
        if self.lr != null {
            let lr = unsafe &mut *self.lr;
            let lit = l;
            if lr.step_begin(id, &lit, 1) {
                lr.step_hint(unsafe vd[(other >> 1) as usize].aux, id);
                lr.step_hint(cid, id);
                let _ = lr.step_end(&lit, 1);
            }
            self.proof_words += 6;
        } else {
            if unlikely(need > self.proof_cap) {
                self.grow_proof(need);
            }
            let pf = self.p_proof;
            let p = self.proof_len;
            unsafe pf[p] = id;
            unsafe pf[p + 1] = 1;
            unsafe pf[p + 2] = l;
            unsafe pf[p + 3] = 2;
            unsafe pf[p + 4] = unsafe vd[(other >> 1) as usize].aux;
            unsafe pf[p + 5] = cid;
            self.proof_len = p + 6;
            self.proof_words = self.proof_len;
        }
        let vi = (l >> 1) as usize;
        unsafe vd[vi].aux = id;
        unsafe vd[vi].reason = NONE;
    }

    // Scan `pp[start..end]` for a non-false literal (kept out-of-line so `propagate` keeps hot pointers in registers).
    @noinline
    const fn scan_clause_rest(vp: *const u8, pp: *const u32, start: usize, end: usize) usize {
        let mut j = start;
        while j + 4 <= end {
            if unsafe vp[(unsafe pp[j]) as usize] != V_FALSE {
                return j;
            }
            if unsafe vp[(unsafe pp[j + 1]) as usize] != V_FALSE {
                return j + 1;
            }
            if unsafe vp[(unsafe pp[j + 2]) as usize] != V_FALSE {
                return j + 2;
            }
            if unsafe vp[(unsafe pp[j + 3]) as usize] != V_FALSE {
                return j + 3;
            }
            j += 4;
        }
        while j < end {
            if unsafe vp[(unsafe pp[j]) as usize] != V_FALSE {
                return j;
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
        let vp = self.p_val;
        let vd = self.p_vdata;
        let wh = self.p_whead;
        let wl = self.p_wlink;
        let cref_p = self.p_cref_of;
        let pp = self.p_pool;
        let tp = self.p_trail;
        while qh < tlen {
            let f = unsafe tp[qh] ^ 1;
            qh = qh.wrapping_add(1);
            let mut prev_next = unsafe (wh + f as usize);
            let mut node = unsafe *prev_next;
            while node != NONE {
                steps = steps.wrapping_add(1);
                let wp = unsafe (wl + node as usize);
                let next = unsafe (*wp).next;
                let raw = unsafe (*wp).blk;
                let other = raw & LIT_MASK;
                let ov = unsafe vp[other as usize];
                if ov == V_TRUE {
                    prev_next = unsafe &mut (*wp).next;
                    node = next;
                    continue;
                }
                let ref_id = unsafe cref_p[(node >> 1) as usize];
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
                    unsafe vp[other as usize] = V_TRUE;
                    unsafe vp[(other ^ 1) as usize] = V_FALSE;
                    unsafe vd[v].level = 0;
                    unsafe vd[v].reason = BIN_REASON_BIT | f;
                    unsafe vd[v].tpos_seen = tlen as u32;
                    unsafe vd[v].aux = ref_id;
                    unsafe tp[tlen] = other;
                    tlen = tlen.wrapping_add(1);
                    self.unit_step_bin(other, f, ref_id);
                    prev_next = unsafe &mut (*wp).next;
                    node = next;
                    continue;
                }
                let s = ref_id as usize + HDR_WORDS;
                let mut found: usize = 0;
                if unsafe vp[(unsafe pp[s + 2]) as usize] != V_FALSE {
                    found = s + 2;
                } else {
                    let n = (unsafe pp[ref_id as usize + HDR_LEN]) as usize;
                    if n > 3 {
                        if unsafe vp[(unsafe pp[s + 3]) as usize] != V_FALSE {
                            found = s + 3;
                        } else if n > 4 {
                            found = Sat::scan_clause_rest(vp, pp, s + 4, s + n);
                        }
                    }
                }
                if found != 0 {
                    let m = unsafe pp[found];
                    unsafe pp[found] = f;
                    unsafe pp[s + (node & 1) as usize] = m;
                    unsafe *prev_next = next;
                    unsafe (*wp).next = unsafe wh[m as usize];
                    unsafe wh[m as usize] = node;
                    unsafe wl[(node ^ 1) as usize].blk = m;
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
                unsafe vp[other as usize] = V_TRUE;
                unsafe vp[(other ^ 1) as usize] = V_FALSE;
                unsafe vd[v].level = 0;
                unsafe vd[v].reason = ref_id;
                unsafe vd[v].tpos_seen = tlen as u32;
                unsafe tp[tlen] = other;
                tlen = tlen.wrapping_add(1);
                if ref_id != NONE {
                    self.unit_step(other, ref_id);
                }
                prev_next = unsafe &mut (*wp).next;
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
        let mut steps = self.steps;
        let mut qh = self.qhead;
        let mut tlen = self.trail_len;
        let lv = self.lims_len as u32;
        let vp = self.p_val;
        let vd = self.p_vdata;
        let wh = self.p_whead;
        let wl = self.p_wlink;
        let cref_p = self.p_cref_of;
        let pp = self.p_pool;
        let tp = self.p_trail;
        while qh < tlen {
            let f = unsafe tp[qh] ^ 1;
            qh = qh.wrapping_add(1);
            let mut prev_next = unsafe (wh + f as usize);
            let mut node = unsafe *prev_next;
            while node != NONE {
                let mut wp = unsafe (wl + node as usize);
                let mut next = unsafe (*wp).next;
                let mut raw = unsafe (*wp).blk;
                let mut other = raw & LIT_MASK;
                let mut ov = unsafe vp[other as usize];
                while ov == V_TRUE {
                    steps = steps.wrapping_add(1);
                    prev_next = unsafe &mut (*wp).next;
                    node = next;
                    if node == NONE {
                        break;
                    }
                    wp = unsafe (wl + node as usize);
                    next = unsafe (*wp).next;
                    raw = unsafe (*wp).blk;
                    other = raw & LIT_MASK;
                    ov = unsafe vp[other as usize];
                }
                if node == NONE {
                    break;
                }
                steps = steps.wrapping_add(1);
                let ref_id = unsafe cref_p[(node >> 1) as usize];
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
                    unsafe vp[other as usize] = V_TRUE;
                    unsafe vp[(other ^ 1) as usize] = V_FALSE;
                    unsafe vd[v].level = lv;
                    unsafe vd[v].reason = BIN_REASON_BIT | f;
                    unsafe vd[v].tpos_seen = tlen as u32;
                    unsafe vd[v].aux = ref_id;
                    unsafe tp[tlen] = other;
                    tlen = tlen.wrapping_add(1);
                    prev_next = unsafe &mut (*wp).next;
                    node = next;
                    continue;
                }
                let s = ref_id as usize + HDR_WORDS;
                let mut found: usize = 0;
                if unsafe vp[(unsafe pp[s + 2]) as usize] != V_FALSE {
                    found = s + 2;
                } else {
                    let n = (unsafe pp[ref_id as usize + HDR_LEN]) as usize;
                    if n > 3 {
                        if unsafe vp[(unsafe pp[s + 3]) as usize] != V_FALSE {
                            found = s + 3;
                        } else if n > 4 {
                            found = Sat::scan_clause_rest(vp, pp, s + 4, s + n);
                        }
                    }
                }
                if found != 0 {
                    let m = unsafe pp[found];
                    unsafe pp[found] = f;
                    unsafe pp[s + (node & 1) as usize] = m;
                    unsafe *prev_next = next;
                    unsafe (*wp).next = unsafe wh[m as usize];
                    unsafe wh[m as usize] = node;
                    unsafe wl[(node ^ 1) as usize].blk = m;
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
                unsafe vp[other as usize] = V_TRUE;
                unsafe vp[(other ^ 1) as usize] = V_FALSE;
                unsafe vd[v].level = lv;
                unsafe vd[v].reason = ref_id;
                unsafe vd[v].tpos_seen = tlen as u32;
                unsafe tp[tlen] = other;
                tlen = tlen.wrapping_add(1);
                prev_next = unsafe &mut (*wp).next;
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
        let vd = self.p_vdata;
        if c == BIN_CONFLICT {
            if unlikely(self.units_cap < 3) {
                let _ = self.grow_units(3);
            }
            let uout = self.p_units;
            unsafe uout[0] = unsafe vd[(self.conflict_l0 >> 1) as usize].aux;
            unsafe uout[1] = unsafe vd[(self.conflict_l1 >> 1) as usize].aux;
            unsafe uout[2] = self.conflict_cid;
            self.units_len = 3;
            self.empty_step();
            return;
        }
        let pp = self.p_pool;
        let s = c as usize + HDR_WORDS;
        let n = (unsafe pp[c as usize + HDR_LEN]) as usize;
        if unlikely(self.units_cap <= n) {
            let _ = self.grow_units(n + 1);
        }
        let uout = self.p_units;
        for j in 0..n {
            unsafe uout[j] = unsafe vd[(unsafe pp[s + j] >> 1) as usize].aux;
        }
        unsafe uout[n] = unsafe pp[c as usize + HDR_CID];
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
        let mut lp = self.p_learnt;
        let mut hp = self.p_hints;
        let mut uout = self.p_units;
        let mut tchm = self.p_touched;
        let tsp = self.p_trail_seen;
        unsafe lp[0] = NONE;
        let mut learnt_len: usize = 1;
        let mut hints_len: usize = 0;
        let mut units_len: usize = 0;
        let mut touched_len: usize = 0;
        let top = self.lims_len as u32;
        let mut count: u32 = 0;
        let mut abs_lv: u64 = 0;
        let mut p = NONE;
        let mut idx = self.trail_len;
        let pp = self.p_pool;
        let vd = self.p_vdata;
        let tp = self.p_trail;
        static_assert(sizeof(VarData) == 16, "VarData layout");
        let c0_cid = if c0 == BIN_CONFLICT {
            let bin_lits: [u32; 2] = [self.conflict_l0, self.conflict_l1];
            for j in 0..2 {
                let q = bin_lits[j];
                let v = (q >> 1) as usize;
                let ts = unsafe vd[v].tpos_seen;
                if (ts & SEEN_1) != 0 {
                    continue;
                }
                unsafe vd[v].tpos_seen = ts | SEEN_1;
                if unlikely(touched_len == self.touched_cap) {
                    tchm = self.grow_touched(touched_len + 1);
                }
                unsafe tchm[touched_len] = v as u32;
                touched_len += 1;
                let lv = unsafe vd[v].level;
                if unlikely(lv == 0) {
                    if unlikely(units_len == self.units_cap) {
                        uout = self.grow_units(units_len + 1);
                    }
                    unsafe uout[units_len] = unsafe vd[v].aux;
                    units_len += 1;
                } else {
                    let is_top = lv == top;
                    if is_top {
                        let tpos = (ts & TPOS_MASK) as usize;
                        unsafe tsp[tpos >> 6] |= 1u64 << (tpos & 63) as u64;
                        count += 1;
                    } else {
                        if unlikely(learnt_len == self.learnt_cap) {
                            lp = self.grow_learnt(learnt_len + 1);
                        }
                        unsafe lp[learnt_len] = q;
                        learnt_len += 1;
                        abs_lv |= 1u64 << (lv & 63) as u64;
                    }
                }
            }
            self.conflict_cid
        } else {
            let s = c0 as usize + HDR_WORDS;
            let end = s + (unsafe pp[c0 as usize + HDR_LEN]) as usize;
            let mut j = s;
            while j < end {
                let q = unsafe pp[j];
                j += 1;
                let v = (q >> 1) as usize;
                let ts = unsafe vd[v].tpos_seen;
                if (ts & SEEN_1) != 0 {
                    continue;
                }
                unsafe vd[v].tpos_seen = ts | SEEN_1;
                if unlikely(touched_len == self.touched_cap) {
                    tchm = self.grow_touched(touched_len + 1);
                }
                unsafe tchm[touched_len] = v as u32;
                touched_len += 1;
                let lv = unsafe vd[v].level;
                if unlikely(lv == 0) {
                    if unlikely(units_len == self.units_cap) {
                        uout = self.grow_units(units_len + 1);
                    }
                    unsafe uout[units_len] = unsafe vd[v].aux;
                    units_len += 1;
                } else {
                    let is_top = lv == top;
                    if is_top {
                        let tpos = (ts & TPOS_MASK) as usize;
                        unsafe tsp[tpos >> 6] |= 1u64 << (tpos & 63) as u64;
                        count += 1;
                    } else {
                        if unlikely(learnt_len == self.learnt_cap) {
                            lp = self.grow_learnt(learnt_len + 1);
                        }
                        unsafe lp[learnt_len] = q;
                        learnt_len += 1;
                        abs_lv |= 1u64 << (lv & 63) as u64;
                    }
                }
            }
            unsafe pp[c0 as usize + HDR_CID]
        };
        for _r in 0..self.trail_len + 1 {
            // Find the highest seen trail position `< idx`.
            let mut wi = idx - 1 >> 6;
            let rem = idx - 1 & 63;
            let mut w = unsafe tsp[wi] & u64::MAX >> (63 - rem) as u64;
            while w == 0 && wi > 0 {
                wi -= 1;
                w = unsafe tsp[wi];
            }
            idx = (wi << 6) + (63 - w.leading_zeros());
            p = unsafe tp[idx];
            count -= 1;
            if count == 0 {
                break;
            }
            let pv = (p >> 1) as usize;
            let c = unsafe vd[pv].reason;
            if (c & BIN_REASON_BIT) != 0 {
                let rcid = unsafe vd[pv].aux;
                if unlikely(hints_len == self.hints_cap) {
                    hp = self.grow_hints(hints_len + 1);
                }
                unsafe hp[hints_len] = idx as u64 << 32 | rcid as u64;
                hints_len += 1;
                let q = c & LIT_MASK;
                let v = (q >> 1) as usize;
                let ts = unsafe vd[v].tpos_seen;
                if (ts & SEEN_1) == 0 {
                    unsafe vd[v].tpos_seen = ts | SEEN_1;
                    if unlikely(touched_len == self.touched_cap) {
                        tchm = self.grow_touched(touched_len + 1);
                    }
                    unsafe tchm[touched_len] = v as u32;
                    touched_len += 1;
                    let lv = unsafe vd[v].level;
                    if unlikely(lv == 0) {
                        if unlikely(units_len == self.units_cap) {
                            uout = self.grow_units(units_len + 1);
                        }
                        unsafe uout[units_len] = unsafe vd[v].aux;
                        units_len += 1;
                    } else {
                        let is_top = lv == top;
                        if is_top {
                            let tpos = (ts & TPOS_MASK) as usize;
                            unsafe tsp[tpos >> 6] |= 1u64 << (tpos & 63) as u64;
                            count += 1;
                        } else {
                            if unlikely(learnt_len == self.learnt_cap) {
                                lp = self.grow_learnt(learnt_len + 1);
                            }
                            unsafe lp[learnt_len] = q;
                            learnt_len += 1;
                            abs_lv |= 1u64 << (lv & 63) as u64;
                        }
                    }
                }
            } else {
                let rcid = unsafe pp[c as usize + HDR_CID];
                if unlikely(hints_len == self.hints_cap) {
                    hp = self.grow_hints(hints_len + 1);
                }
                unsafe hp[hints_len] = idx as u64 << 32 | rcid as u64;
                hints_len += 1;
                let s = c as usize + HDR_WORDS;
                let end = s + (unsafe pp[c as usize + HDR_LEN]) as usize;
                let mut j = s;
                while j < end {
                    let q = unsafe pp[j];
                    j += 1;
                    let v = (q >> 1) as usize;
                    let ts = unsafe vd[v].tpos_seen;
                    if (ts & SEEN_1) != 0 {
                        continue;
                    }
                    unsafe vd[v].tpos_seen = ts | SEEN_1;
                    if unlikely(touched_len == self.touched_cap) {
                        tchm = self.grow_touched(touched_len + 1);
                    }
                    unsafe tchm[touched_len] = v as u32;
                    touched_len += 1;
                    let lv = unsafe vd[v].level;
                    if unlikely(lv == 0) {
                        if unlikely(units_len == self.units_cap) {
                            uout = self.grow_units(units_len + 1);
                        }
                        unsafe uout[units_len] = unsafe vd[v].aux;
                        units_len += 1;
                    } else {
                        let is_top = lv == top;
                        if is_top {
                            let tpos = (ts & TPOS_MASK) as usize;
                            unsafe tsp[tpos >> 6] |= 1u64 << (tpos & 63) as u64;
                            count += 1;
                        } else {
                            if unlikely(learnt_len == self.learnt_cap) {
                                lp = self.grow_learnt(learnt_len + 1);
                            }
                            unsafe lp[learnt_len] = q;
                            learnt_len += 1;
                            abs_lv |= 1u64 << (lv & 63) as u64;
                        }
                    }
                }
            }
        }
        unsafe lp[0] = p ^ 1;
        self.learnt_len = learnt_len;
        self.hints_len = hints_len;
        self.units_len = units_len;
        self.touched_len = touched_len;
        self.bump_touched_simd(touched_len);
        let n_uip = hints_len;
        // Drop each literal whose reason's other literals are in the clause, at level 0, or dropped the
        // same way: their reasons join the hints.
        let mut o: usize = 1;
        for j in 1..self.learnt_len {
            let q = unsafe lp[j];
            if unsafe vd[(q >> 1) as usize].reason == NONE || !self.redundant(q >> 1, abs_lv) {
                unsafe lp[o] = q;
                o += 1;
            }
        }
        self.learnt_len = o;
        let clause_lbd = self.learnt_lbd();
        hp = self.p_hints;
        uout = self.p_units;
        tchm = self.p_touched;
        let total = self.hints_len;
        let tail = total - n_uip;
        // `hp[0..n_uip]` is strictly descending in trail position; sort only `hp[n_uip..total]`
        // and stream-merge the two runs directly into `self.proof`.
        if tail > 1 {
            if tail <= 48 {
                for j in n_uip + 1..total {
                    let key = unsafe hp[j];
                    let mut p2 = j;
                    while p2 > n_uip && unsafe hp[p2 - 1] > key {
                        unsafe hp[p2] = unsafe hp[p2 - 1];
                        p2 -= 1;
                    }
                    unsafe hp[p2] = key;
                }
            } else {
                sort_u64_hi32_scratch(unsafe (hp + n_uip), tail, &mut self.sort_buf);
            }
        }
        let tn_touched = self.touched_len;
        for tj in 0..tn_touched {
            let vi = (unsafe tchm[tj]) as usize;
            let tpos = unsafe vd[vi].tpos_seen & TPOS_MASK;
            unsafe vd[vi].tpos_seen = tpos;
            unsafe tsp[tpos as usize >> 6] = 0;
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
        let lp = self.p_learnt;
        let hp = self.p_hints;
        let uout = self.p_units;
        let ll = self.learnt_len;
        let nu = self.units_len;
        let lr = unsafe &mut *self.lr;
        if lr.step_begin(id, lp, ll) {
            for j in 0..nu {
                lr.step_hint(unsafe uout[j], id);
            }
            if tail == 0 {
                for j in 0..n_uip {
                    lr.step_hint((unsafe hp[n_uip - 1 - j]) as u32, id);
                }
            } else {
                let mut a = n_uip;
                let mut b = n_uip;
                while a > 0 && b < total {
                    let va = unsafe hp[a - 1];
                    let vb = unsafe hp[b];
                    let take_a = va <= vb;
                    lr.step_hint(pick(take_a, va, vb) as u32, id);
                    a -= take_a as usize;
                    b += (!take_a) as usize;
                }
                while a > 0 {
                    a -= 1;
                    lr.step_hint((unsafe hp[a]) as u32, id);
                }
                while b < total {
                    lr.step_hint((unsafe hp[b]) as u32, id);
                    b += 1;
                }
            }
            lr.step_hint(c0_cid, id);
            let _ = lr.step_end(lp, ll);
        }
        self.proof_words += ll + nu + total + 4;
    }

    @noinline
    fn emit_proof_and_learn(self: &mut Self, n_uip: usize, total: usize, tail: usize, c0_cid: u32, clause_lbd: u16) u16 {
        let id = self.next_id;
        self.next_id += 1;
        let lp = self.p_learnt;
        let hp = self.p_hints;
        let uout = self.p_units;
        let vd = self.p_vdata;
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
            let pf = self.p_proof;
            let mut pw = self.proof_len;
            unsafe pf[pw] = id;
            unsafe pf[pw + 1] = ll as u32;
            pw += 2;
            simd_copy_u32(unsafe (pf + pw), lp, ll);
            pw += ll;
            unsafe pf[pw] = (nu + total + 1) as u32;
            pw += 1;
            simd_copy_u32(unsafe (pf + pw), uout, nu);
            pw += nu;
            if tail == 0 {
                let mut hj: usize = 0;
                while hj + 4 <= n_uip {
                    let base = n_uip - hj - 4;
                    let a = (unsafe simd::load_unaligned::<u64, 2>(hp + base)).bitcast::<u32, 4>();
                    let b = (unsafe simd::load_unaligned::<u64, 2>(hp + base + 2)).bitcast::<u32, 4>();
                    let lo = simd::deinterleave_even(a, b);
                    unsafe simd::store_unaligned::<u32, 4>(pf + pw + hj, simd::reverse(lo));
                    hj += 4;
                }
                while hj < n_uip {
                    unsafe pf[pw + hj] = (unsafe hp[n_uip - 1 - hj]) as u32;
                    hj += 1;
                }
            } else {
                let mut a = n_uip;
                let mut b = n_uip;
                let mut dst = pw;
                while a > 0 && b < total {
                    let va = unsafe hp[a - 1];
                    let vb = unsafe hp[b];
                    let take_a = va <= vb;
                    unsafe pf[dst] = pick(take_a, va, vb) as u32;
                    a -= take_a as usize;
                    b += (!take_a) as usize;
                    dst += 1;
                }
                while a > 0 {
                    a -= 1;
                    unsafe pf[dst] = (unsafe hp[a]) as u32;
                    dst += 1;
                }
                while b < total {
                    unsafe pf[dst] = (unsafe hp[b]) as u32;
                    b += 1;
                    dst += 1;
                }
            }
            pw += total;
            unsafe pf[pw] = c0_cid;
            self.proof_len = pw + 1;
            self.proof_words = self.proof_len;
        }
        // Backjump to the highest level among the other literals, which goes second (watched).
        let mut back: u32 = 0;
        for bj in 1..ll {
            let lv = unsafe vd[(unsafe lp[bj] >> 1) as usize].level;
            if lv > back {
                back = lv;
                let x = unsafe lp[1];
                unsafe lp[1] = unsafe lp[bj];
                unsafe lp[bj] = x;
            }
        }
        self.backtrack(back);
        let l = unsafe lp[0];
        if ll == 1 {
            self.assign_no_reason(l);
            unsafe vd[(l >> 1) as usize].aux = id;
            return clause_lbd;
        }
        if ll == 2 {
            let l1 = unsafe lp[1];
            let c = self.add_binary(l, l1, id);
            self.assign_bin(l, l1, c);
            return clause_lbd;
        }
        let start = self.pool_len;
        let words = HDR_WORDS + ll;
        if unlikely(start + words > self.pool_cap) {
            self.grow_pool(start + words);
        }
        let pp2 = self.p_pool;
        let lbase = start + HDR_WORDS;
        simd_copy_u32(unsafe (pp2 + lbase), lp, ll);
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
                self.p_lv_mark = self.lv_mark.as_mut_ptr();
            }
            self.lv_stamp = self.lv_stamp.wrapping_add(1);
            if unlikely(self.lv_stamp == 0) {
                zero_vec(&mut self.lv_mark);
                self.lv_stamp = 1;
            }
            let vd = self.p_vdata;
            let mp = self.p_lv_mark;
            let lp = self.p_learnt;
            let st = self.lv_stamp;
            for j in 1..ll {
                let lv = (unsafe vd[(unsafe lp[j] >> 1) as usize].level) as usize;
                if unsafe mp[lv] != st {
                    unsafe mp[lv] = st;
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
        let tp = self.p_trail;
        let vd = self.p_vdata;
        let pp = self.p_pool;
        let orig_end = self.orig_pool_end;
        let tlen = self.trail_len;
        for tj in 0..tlen {
            let r = unsafe vd[(unsafe tp[tj] >> 1) as usize].reason;
            if r < BIN_REASON_BIT && r >= orig_end {
                let mp = r as usize + HDR_META;
                unsafe pp[mp] = unsafe pp[mp] & 0xFFFF | CF_LOCKED as u32 << 16;
            }
        }
        self.reduce_cands.clear_copy();
        let lc_n = self.learnt_crefs.len();
        let lcp = self.learnt_crefs.as_ptr();
        for cj in 0..lc_n {
            let cref = unsafe lcp[cj];
            let meta = unsafe pp[cref as usize + HDR_META];
            if meta >> 16 == CF_LIVE as u32 && (meta & 0xFFFF) as u16 > REDUCE_KEEP_LBD {
                let lb = (meta & 0xFFFF) as u64;
                let cl = unsafe pp[cref as usize + HDR_LEN];
                let cl16: u64 = pick(cl > 0xFFFF, 0xFFFFu64, cl);
                self.reduce_cands.push(lb << 48 | cl16 << 32 | cref as u64);
            }
        }
        let m = self.reduce_cands.len();
        if m >= 2 {
            sort_u64_scratch(self.reduce_cands.as_mut_ptr(), m, &mut self.sort_buf);
            let keep = m / 2;
            let rcp = self.reduce_cands.as_ptr();
            for j in keep..m {
                let cref = (unsafe rcp[j] & 0xFFFFFFFFu64) as usize;
                let mp = cref + HDR_META;
                unsafe pp[mp] = unsafe pp[mp] & 0xFFFF | CF_DELETED as u32 << 16;
            }
            self.sweep_deleted_watches();
            let lc_mp = self.learnt_crefs.as_mut_ptr();
            let mut o: usize = 0;
            for j in 0..lc_n {
                let cref = unsafe lc_mp[j];
                if unsafe pp[cref as usize + HDR_META] >> 16 != CF_DELETED as u32 {
                    unsafe lc_mp[o] = cref;
                    o += 1;
                }
            }
            self.learnt_crefs.truncate_copy(o);
        }
        for uj in 0..tlen {
            let r = unsafe vd[(unsafe tp[uj] >> 1) as usize].reason;
            if r < BIN_REASON_BIT && r >= orig_end {
                let mp = r as usize + HDR_META;
                if unsafe pp[mp] >> 16 == CF_LOCKED as u32 {
                    unsafe pp[mp] = unsafe pp[mp] & 0xFFFF;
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
        let pp = self.p_pool;
        let mut src = orig_end;
        let mut dst = orig_end;
        for _ in 0..plen {
            if src >= plen {
                break;
            }
            let meta = unsafe pp[src + HDR_META];
            let clen = (unsafe pp[src + HDR_LEN]) as usize;
            let words = HDR_WORDS + clen;
            if meta >> 16 == CF_DELETED as u32 {
                src += words;
                continue;
            }
            self.reduce_cands.push(src as u64 << 32 | dst as u64);
            if dst != src {
                simd_copy_u32(unsafe (pp + dst), unsafe (pp + src), words);
            }
            dst += words;
            src += words;
        }
        if dst == plen {
            return;
        }
        self.pool_len = dst;
        let map_n = self.reduce_cands.len();
        let mp = self.reduce_cands.as_ptr();
        let crp = self.p_cref_of;
        let wlp = self.p_wlink;
        let nc = self.nclauses;
        for c in 0..nc {
            let old = unsafe crp[c];
            if old == NONE || old < self.orig_pool_end || (unsafe wlp[c << 1].blk & BIN_WATCH_BIT) != 0 {
                continue;
            }
            let mut lo: usize = 0;
            let mut hi: usize = map_n;
            for _ in 0..32 {
                if lo >= hi {
                    break;
                }
                let mid = lo + (hi - lo >> 1);
                if (unsafe mp[mid] >> 32) as u32 < old {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            unsafe crp[c] = (unsafe mp[lo] & 0xFFFFFFFFu64) as u32;
        }
        let lc_n = self.learnt_crefs.len();
        let lcp = self.learnt_crefs.as_mut_ptr();
        let mut li: usize = 0;
        for j in 0..lc_n {
            let old = unsafe lcp[j];
            let old64 = old as u64;
            while li < map_n && unsafe mp[li] >> 32 < old64 {
                li += 1;
            }
            unsafe lcp[j] = (unsafe mp[li] & 0xFFFFFFFFu64) as u32;
        }
        let tp = self.p_trail;
        let vd = self.p_vdata;
        for j in 0..self.trail_len {
            let vi = (unsafe tp[j] >> 1) as usize;
            let r = unsafe vd[vi].reason;
            if r < BIN_REASON_BIT && r >= self.orig_pool_end {
                let mut lo: usize = 0;
                let mut hi: usize = map_n;
                for _ in 0..32 {
                    if lo >= hi {
                        break;
                    }
                    let mid = lo + (hi - lo >> 1);
                    let k = (unsafe mp[mid] >> 32) as u32;
                    if k < r {
                        lo = mid + 1;
                    } else {
                        hi = mid;
                    }
                }
                unsafe vd[vi].reason = (unsafe mp[lo] & 0xFFFFFFFFu64) as u32;
            }
        }
    }

    // Unlink all watch entries belonging to `CF_DELETED` learned long clauses and recycle clause slots.
    fn sweep_deleted_watches(self: &mut Self) {
        let pp = self.p_pool;
        let orig_end = self.orig_pool_end;
        let wh = self.p_whead;
        let wl = self.p_wlink;
        let crp = self.p_cref_of;
        let nl = self.nl;
        for l in 0..nl {
            let mut prev_next = unsafe (wh + l);
            let mut node = unsafe *prev_next;
            while node != NONE {
                let wp = unsafe (wl + node as usize);
                let next = unsafe (*wp).next;
                let raw = unsafe (*wp).blk;
                let c = (node >> 1) as usize;
                let cref = unsafe crp[c];
                if (raw & BIN_WATCH_BIT) == 0 && cref >= orig_end && unsafe pp[cref as usize + HDR_META] >> 16 == CF_DELETED as u32 {
                    unsafe *prev_next = next;
                    if (node & 1) == 0 {
                        self.free_clauses.push(c as u32);
                    }
                } else {
                    prev_next = unsafe &mut (*wp).next;
                }
                node = next;
            }
        }
        // Mark freed clause slots `NONE` after both watch nodes are unlinked so `compact_pool` skips them.
        let fn_len = self.free_clauses.len();
        let fnp = self.free_clauses.as_ptr();
        for fi in 0..fn_len {
            unsafe crp[(unsafe fnp[fi]) as usize] = NONE;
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
        let vpp = self.p_val;
        let pdp = self.probe_deg.as_mut_ptr();
        let obp = self.orig_bins.as_ptr();
        for j in 0..nb {
            let pair = unsafe obp[j];
            let l0 = (pair >> 32) as usize;
            let l1 = (pair & 0xFFFFFFFFu64) as usize;
            if unsafe vpp[l0] != V_UNSET || unsafe vpp[l1] != V_UNSET {
                continue;
            }
            let f0 = l0 ^ 1;
            let f1 = l1 ^ 1;
            let d0 = unsafe pdp[f0];
            if d0 < 0xFFFF {
                unsafe pdp[f0] = d0 + 1;
            }
            let d1 = unsafe pdp[f1];
            if d1 < 0xFFFF {
                unsafe pdp[f1] = d1 + 1;
            }
            has_bin = true;
        }
        if !has_bin {
            return PROBE_CONT;
        }
        // Pack 1-hop binary out-degree in the low 16 bits and 2-hop chain score in the high 16 bits.
        for j in 0..nb {
            let pair = unsafe obp[j];
            let l0 = (pair >> 32) as usize;
            let l1 = (pair & 0xFFFFFFFFu64) as usize;
            if unsafe vpp[l0] != V_UNSET || unsafe vpp[l1] != V_UNSET {
                continue;
            }
            let f0 = l0 ^ 1;
            let f1 = l1 ^ 1;
            let d_l1 = unsafe pdp[l1] & 0xFFFF;
            let c0 = unsafe pdp[f0];
            let h0 = (c0 >> 16).saturating_add(d_l1);
            unsafe pdp[f0] = pick(h0 > 0xFFFF, 0xFFFFu32, h0) << 16 | c0 & 0xFFFF;
            let d_l0 = unsafe pdp[l0] & 0xFFFF;
            let c1 = unsafe pdp[f1];
            let h1 = (c1 >> 16).saturating_add(d_l0);
            unsafe pdp[f1] = pick(h1 > 0xFFFF, 0xFFFFu32, h1) << 16 | c1 & 0xFFFF;
        }
        self.reduce_cands.clear_copy();
        for l in 0..nl {
            let deg = unsafe pdp[l];
            if deg >> 16 == 0 || unsafe vpp[l] != V_UNSET {
                continue;
            }
            let is_root: u64 = pick((unsafe pdp[l ^ 1] & 0xFFFF) == 0, 1u64, 0u64);
            let score: u64 = ((deg >> 16) + (deg & 0xFFFF)) as u64 & 0x7FFFFFFFu64;
            let tie: u64 = 0xFFFFFFFFu32 - l as u32;
            self.reduce_cands.push(is_root << 63 | score << 32 | tie);
        }
        let m = self.reduce_cands.len();
        if m == 0 {
            return PROBE_CONT;
        }
        sort_u64_scratch(self.reduce_cands.as_mut_ptr(), m, &mut self.sort_buf);
        if unlikely(self.probe_skip.len() < nl) {
            self.probe_skip.resize_default(nl);
            self.p_probe_skip = self.probe_skip.as_mut_ptr();
        }
        let rcp = self.reduce_cands.as_ptr();
        let mut skip_stamp = self.next_probe_stamp();
        let mut dry: u32 = 0;
        let mut dry_steps: u32 = 0;
        let psp = self.p_probe_skip;
        let tp = self.p_trail;
        for k in 0..m {
            if self.steps >= probe_limit || self.proof_words > PROOF_MAX || dry >= PROBE_MAX_DRY || dry_steps >= PROBE_DRY_STEPS {
                break;
            }
            let key = unsafe rcp[m - 1 - k];
            let l = 0xFFFFFFFFu32 - (key & 0xFFFFFFFFu64) as u32;
            if unsafe vpp[l as usize] != V_UNSET || unsafe psp[l as usize] == skip_stamp {
                continue;
            }
            let s0 = self.steps;
            let base = self.trail_len;
            if unlikely(self.lims_cap == 0) {
                self.ensure_search_bufs(self.nl >> 1);
            }
            if unlikely(self.lims_len == self.lims_cap) {
                let _ = self.grow_lims(self.lims_len + 1);
            }
            unsafe self.p_lims[self.lims_len] = base as u32;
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
                    unsafe psp[(unsafe tp[j]) as usize] = skip_stamp;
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
        let vd = self.p_vdata;
        let pp = self.p_pool;
        let top = self.touched_len;
        let mut touched_len = top;
        let mut hints_len = self.hints_len;
        let mut units_len = self.units_len;
        let mut tchm = self.p_touched;
        let mut hp = self.p_hints;
        let mut uout = self.p_units;
        // Fast depth-1 check for `v0`'s own reason before initializing `mstack`.
        let r0 = unsafe vd[v0 as usize].reason;
        if (r0 & BIN_REASON_BIT) != 0 {
            let u = (r0 & LIT_MASK) >> 1;
            let ui = u as usize;
            let ts = unsafe vd[ui].tpos_seen;
            let st = ts >> 24;
            if st == 1 {
                let cid = unsafe vd[v0 as usize].aux;
                if unlikely(hints_len == self.hints_cap) {
                    hp = self.grow_hints(hints_len + 1);
                }
                unsafe hp[hints_len] = (unsafe vd[v0 as usize].tpos_seen & TPOS_MASK) as u64 << 32 | cid as u64;
                self.hints_len = hints_len + 1;
                return true;
            }
            if st == 2 {
                return false;
            }
            let lv = unsafe vd[ui].level;
            let ru = unsafe vd[ui].reason;
            if lv != 0 && (ru == NONE || (abs_lv & 1u64 << (lv & 63) as u64) == 0) {
                unsafe vd[ui].tpos_seen = ts | SEEN_2;
                if unlikely(top == self.touched_cap) {
                    tchm = self.grow_touched(top + 1);
                }
                unsafe tchm[top] = u;
                self.touched_len = top + 1;
                return false;
            }
        }
        let mut msp = self.p_mstack;
        unsafe msp[0] = v0;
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
            let v = unsafe msp[msn];
            let vi = v as usize;
            let r = unsafe vd[vi].reason;
            let mut ok = true;
            if (r & BIN_REASON_BIT) != 0 {
                let u = (r & LIT_MASK) >> 1;
                let ui = u as usize;
                let ts = unsafe vd[ui].tpos_seen;
                let st = ts >> 24;
                if st != 0 {
                    if unlikely(st == 2) {
                        ok = false;
                    }
                } else {
                    let lv = unsafe vd[ui].level;
                    let ru = unsafe vd[ui].reason;
                    if lv != 0 && (ru == NONE || (abs_lv & 1u64 << (lv & 63) as u64) == 0) {
                        bad_u = u;
                        ok = false;
                    } else {
                        unsafe vd[ui].tpos_seen = ts | SEEN_1;
                        if unlikely(touched_len == self.touched_cap) {
                            tchm = self.grow_touched(touched_len + 1);
                        }
                        unsafe tchm[touched_len] = u;
                        touched_len += 1;
                        if unlikely(lv == 0) {
                            if unlikely(units_len == self.units_cap) {
                                uout = self.grow_units(units_len + 1);
                            }
                            unsafe uout[units_len] = unsafe vd[ui].aux;
                            units_len += 1;
                        } else {
                            if unlikely(msn == self.mstack_cap) {
                                msp = self.grow_mstack(msn + 1);
                            }
                            unsafe msp[msn] = u;
                            msn += 1;
                        }
                    }
                }
                if ok {
                    let cid = unsafe vd[vi].aux;
                    if unlikely(hints_len == self.hints_cap) {
                        hp = self.grow_hints(hints_len + 1);
                    }
                    unsafe hp[hints_len] = (unsafe vd[vi].tpos_seen & TPOS_MASK) as u64 << 32 | cid as u64;
                    hints_len += 1;
                }
            } else {
                let s = r as usize + HDR_WORDS;
                let end = s + (unsafe pp[r as usize + HDR_LEN]) as usize;
                for j in s..end {
                    let u = unsafe pp[j] >> 1;
                    if u == v {
                        continue;
                    }
                    let ui = u as usize;
                    let ts = unsafe vd[ui].tpos_seen;
                    let st = ts >> 24;
                    if st != 0 {
                        if unlikely(st == 2) {
                            ok = false;
                            break;
                        }
                        continue;
                    }
                    let lv = unsafe vd[ui].level;
                    let ru = unsafe vd[ui].reason;
                    if lv != 0 && (ru == NONE || (abs_lv & 1u64 << (lv & 63) as u64) == 0) {
                        bad_u = u;
                        ok = false;
                        break;
                    }
                    unsafe vd[ui].tpos_seen = ts | SEEN_1;
                    if unlikely(touched_len == self.touched_cap) {
                        tchm = self.grow_touched(touched_len + 1);
                    }
                    unsafe tchm[touched_len] = u;
                    touched_len += 1;
                    if unlikely(lv == 0) {
                        if unlikely(units_len == self.units_cap) {
                            uout = self.grow_units(units_len + 1);
                        }
                        unsafe uout[units_len] = unsafe vd[ui].aux;
                        units_len += 1;
                    } else {
                        if unlikely(msn == self.mstack_cap) {
                            msp = self.grow_mstack(msn + 1);
                        }
                        unsafe msp[msn] = u;
                        msn += 1;
                    }
                }
                if ok {
                    let cid = unsafe pp[r as usize + HDR_CID];
                    if unlikely(hints_len == self.hints_cap) {
                        hp = self.grow_hints(hints_len + 1);
                    }
                    unsafe hp[hints_len] = (unsafe vd[vi].tpos_seen & TPOS_MASK) as u64 << 32 | cid as u64;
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
        for j in top..touched_len {
            unsafe vd[(unsafe tchm[j]) as usize].tpos_seen &= TPOS_MASK;
        }
        let mut nt = top;
        if bad_u != NONE {
            let bi = bad_u as usize;
            unsafe vd[bi].tpos_seen = unsafe vd[bi].tpos_seen & TPOS_MASK | SEEN_2;
            if unlikely(nt == self.touched_cap) {
                tchm = self.grow_touched(nt + 1);
            }
            unsafe tchm[nt] = bad_u;
            nt += 1;
        }
        if bad_v != NONE {
            let bi = bad_v as usize;
            unsafe vd[bi].tpos_seen = unsafe vd[bi].tpos_seen & TPOS_MASK | SEEN_2;
            if unlikely(nt == self.touched_cap) {
                tchm = self.grow_touched(nt + 1);
            }
            unsafe tchm[nt] = bad_v;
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
            let tp = self.p_trail;
            let vp16 = self.p_val as *mut u16;
            let dp = self.p_dec;
            let pe = self.phase_epoch;
            let mut cur = self.cursor;
            let mut j = tn;
            while j > keep {
                j -= 1;
                let l = unsafe tp[j];
                let v = l >> 1;
                let vi = v as usize;
                unsafe vp16[vi] = 0;
                let d = unsafe (dp + vi);
                if save_phase {
                    unsafe (*d).phase = (l & 1) as u8;
                    unsafe (*d).phase_epoch = pe;
                }
                if unsafe (*d).hpos == NONE {
                    let act = unsafe (*d).act;
                    if act != 0 {
                        self.heap_push_key(act << HVAR_SHIFT | HVAR_MASK ^ v as u64);
                    } else if v < cur {
                        cur = v;
                    }
                }
            }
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
        let keep = (unsafe self.p_lims[lv as usize]) as usize;
        self.unwind_trail(keep, lv as usize, true);
    }

    // ---- decisions: a 4-ary max-heap of the variables by activity (SIMD 4-child selection) -------

    // Every activity and the increment halved 18 times: each stays below 2 * ACT_MAX. Built in place
    // with 4-ary Floyd O(n) heapify (zero allocation).
    @cold
    const fn rescale(self: &mut Self) {
        let mut o: usize = 0;
        let bmp = self.p_bumped;
        let dp = self.p_dec;
        let blen = self.bumped_len;
        for j in 0..blen {
            let v = unsafe bmp[j];
            let nv_a = unsafe dp[v as usize].act >> 18;
            unsafe dp[v as usize].act = nv_a;
            if nv_a != 0 {
                unsafe bmp[o] = v;
                o += 1;
            }
        }
        self.bumped_len = o;
        self.inc = (self.inc >> 18) + 1;
        let n = self.heap_len;
        let ha = self.p_hact;
        for i in 0..n {
            let k = unsafe ha[i];
            unsafe ha[i] = k >> 38 << HVAR_SHIFT | k & HVAR_MASK;
        }
        if n > 1 {
            let mut p = (n - 2 >> 2) + 1;
            while p > 0 {
                p -= 1;
                self.heap_down(p as u32);
            }
        }
    }

    // Batch-bump all `n` distinct variables in `p_touched[0..n]`. Preserves exact sequential
    // `bump` semantics (including `rescale` point and `heap_up` order).
    @noinline
    const fn bump_touched_simd(self: &mut Self, n: usize) {
        let tchm = self.p_touched;
        let dp = self.p_dec;
        let bmp = self.p_bumped;
        let inc = self.inc;
        let mut bl = self.bumped_len;
        let mut j: usize = 0;
        while j < n {
            let v = unsafe tchm[j];
            let d = unsafe (dp + v as usize);
            let old = unsafe (*d).act;
            let na = old + inc;
            if unlikely(na > ACT_MAX) {
                self.bumped_len = bl;
                while j < n {
                    self.bump(unsafe tchm[j]);
                    j += 1;
                }
                return;
            }
            unsafe (*d).act = na;
            if unlikely(old == 0) {
                unsafe bmp[bl] = v;
                bl += 1;
            }
            let hp = unsafe (*d).hpos;
            if hp != NONE {
                self.heap_up_key(hp, na << HVAR_SHIFT | HVAR_MASK ^ v as u64);
            }
            j += 1;
        }
        self.bumped_len = bl;
    }

    const fn bump(self: &mut Self, v: u32) {
        let vi = v as usize;
        let dp = self.p_dec;
        let old = unsafe dp[vi].act;
        unsafe self.p_bumped[self.bumped_len] = v;
        self.bumped_len += (old == 0) as usize;
        let na = old + self.inc;
        unsafe dp[vi].act = na;
        let p = unsafe dp[vi].hpos;
        let kv = na << HVAR_SHIFT | HVAR_MASK ^ v as u64;
        if p != NONE {
            unsafe self.p_hact[p as usize] = kv;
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
        let vp = self.p_val;
        let dp = self.p_dec;
        let hap = self.p_hact;
        // Fast path: when heap top has positive activity it strictly beats any zero-activity `cursor` var.
        for _k in 0..nv + 1 {
            if self.heap_len == 0 {
                break;
            }
            let top = unsafe hap[0];
            if unlikely(top < 1u64 << HVAR_SHIFT) {
                break;
            }
            let v = (top ^ HVAR_MASK) as u32 & HVAR_MASK as u32;
            self.heap_len -= 1;
            let last_k = unsafe hap[self.heap_len];
            unsafe dp[v as usize].hpos = NONE;
            if self.heap_len != 0 {
                self.heap_down_key(0, last_k);
            }
            if unsafe vp[(v << 1) as usize] == V_UNSET {
                return v;
            }
        }
        let mut c = self.cursor;
        while c + 8 <= nv {
            let v16 = unsafe simd::load_unaligned::<u8, 16>(vp + (c as usize << 1));
            if simd::reduce_min(v16) != 0 {
                c += 8;
            } else {
                break;
            }
        }
        self.cursor = c;
        for _k in 0..nv + 1 {
            if self.cursor >= nv {
                break;
            }
            let ci = self.cursor as usize;
            if unsafe vp[ci << 1] == V_UNSET && unsafe dp[ci].hpos == NONE && unsafe dp[ci].act == 0 {
                break;
            }
            self.cursor += 1;
        }
        for _k in 0..nv + 1 {
            if self.heap_len == 0 {
                break;
            }
            let top = unsafe hap[0];
            let v = (top ^ HVAR_MASK) as u32 & HVAR_MASK as u32;
            if unsafe vp[(v << 1) as usize] == V_UNSET && self.cursor < nv && self.before(self.cursor, v) {
                return self.cursor;
            }
            self.heap_len -= 1;
            let last_k = unsafe hap[self.heap_len];
            unsafe dp[v as usize].hpos = NONE;
            if self.heap_len != 0 {
                self.heap_down_key(0, last_k);
            }
            if unsafe vp[(v << 1) as usize] == V_UNSET {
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
        let dp = self.p_dec;
        let x = unsafe dp[a as usize].act;
        let y = unsafe dp[b as usize].act;
        return x > y || x == y && a < b;
    }

    const fn heap_up_key(self: &mut Self, p0: u32, kv: u64) {
        let mut p = p0;
        let ha = self.p_hact;
        let dp = self.p_dec;
        for _k in 0..16 {
            if p == 0 {
                break;
            }
            let up = p - 1 >> 2;
            let ku = unsafe ha[up as usize];
            if kv <= ku {
                break;
            }
            unsafe ha[p as usize] = ku;
            unsafe dp[(ku ^ HVAR_MASK) as usize & HVAR_MASK as usize].hpos = p;
            p = up;
        }
        unsafe ha[p as usize] = kv;
        unsafe dp[(kv ^ HVAR_MASK) as usize & HVAR_MASK as usize].hpos = p;
    }

    const fn heap_down(self: &mut Self, p0: u32) {
        let kv = unsafe self.p_hact[p0 as usize];
        self.heap_down_key(p0, kv);
    }

    const fn heap_down_key(self: &mut Self, p0: u32, kv: u64) {
        let mut p = p0 as usize;
        let n = self.heap_len;
        let ha = self.p_hact;
        let dp = self.p_dec;
        for _k in 0..16 {
            let mut ch = (p << 2).wrapping_add(1);
            if ch >= n {
                break;
            }
            let ku = if ch.wrapping_add(3) < n {
                let k0 = unsafe ha[ch];
                let k1 = unsafe ha[ch.wrapping_add(1)];
                let k2 = unsafe ha[ch.wrapping_add(2)];
                let k3 = unsafe ha[ch.wrapping_add(3)];
                let m01 = pick(k1 > k0, k1, k0);
                let i01: usize = pick(k1 > k0, 1, 0);
                let m23 = pick(k3 > k2, k3, k2);
                let i23: usize = pick(k3 > k2, 3, 2);
                let best = pick(m23 > m01, m23, m01);
                ch = ch.wrapping_add(pick(m23 > m01, i23, i01));
                best
            } else {
                let mut best = unsafe ha[ch];
                let mut best_ch = ch;
                if ch.wrapping_add(1) < n {
                    let kr = unsafe ha[ch.wrapping_add(1)];
                    if kr > best {
                        best = kr;
                        best_ch = ch.wrapping_add(1);
                    }
                }
                if ch.wrapping_add(2) < n {
                    let kr = unsafe ha[ch.wrapping_add(2)];
                    if kr > best {
                        best = kr;
                        best_ch = ch.wrapping_add(2);
                    }
                }
                ch = best_ch;
                best
            };
            if ku <= kv {
                break;
            }
            unsafe ha[p] = ku;
            unsafe dp[(ku ^ HVAR_MASK) as usize & HVAR_MASK as usize].hpos = p as u32;
            p = ch;
        }
        unsafe ha[p] = kv;
        unsafe dp[(kv ^ HVAR_MASK) as usize & HVAR_MASK as usize].hpos = p as u32;
    }
}
