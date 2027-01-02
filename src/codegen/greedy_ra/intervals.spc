// Greedy register allocator public IR/result types, live-interval construction, and splitting helpers.

pub(package) const NO_REG: u32 = 0xFFFFFFFF;
pub(package) const VREG_BASE: u32 = 64; // 0..63 physical regs (x86-64: 0..15 GP, 16..47 FP; ARM64: 0..31 GP, 32..63 FP), >= 64 virtual regs
pub(package) const PHYS_MASK: u64 = 0xFFFFFFFFFFFFFFFFu64;
pub(package) const PHYS_FOLDED: u8 = 0xFE; // operand folded directly to `[rsp + slot]`
pub(package) const PHYS_NONE: u8 = 0xFF;

pub(package) const RAF_CALL: u16 = 1;
pub(package) const RAF_BRANCH: u16 = 2;
pub(package) const RAF_VOLATILE: u16 = 4;
pub(package) const RAF_FP: u16 = 8;
pub(package) const RAF_DEAD: u16 = 16;
pub(package) const RAF_TIED: u16 = 32; /// two-address: `wr[0]` tied to `rd[0]`
pub(package) const RAF_COPY: u16 = 64; /// coalescable pure copy `wr[0] <- rd[0]`
pub(package) const RAF_REMAT: u16 = 128; /// pure rematerializable def (`mov imm`, `lea`, `symaddr`)
pub(package) const RAF_WFLAGS: u16 = 256;
pub(package) const RAF_RFLAGS: u16 = 512;
pub(package) const RAF_NO_COALESCE: u16 = 1024; /// copy that must not coalesce across a shrink-wrap boundary
pub(package) const RAF_EARLY_CLOB: u16 = 2048; /// all reads interfere with `wr[0]` and `clob`
pub(package) const RAF_REMAT_HEAVY: u16 = 4096; /// heavy remat (`symaddr`, 64-bit `movabs`, `MEM_FB` load): prefer CSR over in-loop remat

pub(package) const EDIT_NONE: u8 = 0;
pub(package) const EDIT_RELOAD: u8 = 1; /// before inst: load `slot` into `phys`
pub(package) const EDIT_STORE: u8 = 2; /// after inst: store `phys` into `slot`
pub(package) const EDIT_REMAT: u8 = 3; /// before inst: rematerialize `vreg` into `phys`
pub(package) const EDIT_COPY: u8 = 4; /// before inst: copy `phys2` -> `phys`
pub(package) const EDIT_FOLD_MEM: u8 = 5; /// at inst: rewrite `rd[op_idx]` to `[rsp + slot]`
pub(package) const EDIT_DEL_COPY: u8 = 6; /// delete coalesced copy or rematerialized def at `inst`
pub(package) const EDIT_STORE_BEFORE: u8 = 7; /// before inst (prior to reload/remat/copy): store `phys` to `slot`

/// One pre-RA machine instruction in `RaFunc`.
/// Operands `0..15` are GP physical regs, `16..47` FP physical regs, `>= VREG_BASE` virtual regs,
/// and `NO_REG` marks an unused operand slot.
pub(package) struct RaInst {
    pub(package) rd: [u32; 4],
    pub(package) wr: [u32; 2],
    pub(package) nrd: u8,
    pub(package) nwr: u8,
    pub(package) fold_idx: i8, /// `-1` none, else `0..3` index in `rd` eligible for `[rsp + slot]` fold
    pub(package) fl: u16,
    pub(package) clob: u64, /// physical clobber mask (bits 0..15 GP, 16..47 FP)
    pub(package) fix_rd: u64, /// additional fixed physical reads (e.g. ABI call args / return)
    pub(package) fix_wr: u64, /// additional fixed physical writes (e.g. ABI call results)
}

extend RaInst as Copy {}

/// Basic block interval `[lo, hi)` in `RaFunc.insts` with up to two inline CFG successors.
/// Additional switch/jump-table successors live in `RaFunc.extra_succs` (`NO_REG` = absent).
pub(package) struct RaBlock {
    pub(package) lo: u32, /// inclusive start instruction index
    pub(package) hi: u32, /// exclusive end instruction index
    pub(package) succ0: u32, /// primary successor block id, or `NO_REG`
    pub(package) succ1: u32, /// secondary successor block id, or `NO_REG`
    pub(package) freq: u32, /// profile or estimated execution weight (0 treated as 1)
    pub(package) loop_depth: u16,
    pub(package) flags: u16,
}

extend RaBlock as Copy {}

/// Flat pre-RA function representation consumed and mutated (coalesced) by `solve`.
/// Optional per-vreg constraint vectors (`vreg_no_csr`, `vreg_no_upper`, `vreg_size`) are either
/// empty or length `nvregs`.
pub(package) struct RaFunc {
    pub(package) insts: Vector<RaInst>,
    pub(package) blocks: Vector<RaBlock>,
    pub(package) extra_succ_off: Vector<u32>,
    pub(package) extra_succ_len: Vector<u32>,
    pub(package) extra_succs: Vector<u32>,
    pub(package) nvregs: u32,
    pub(package) vreg_fp: Vector<bool>,
    pub(package) vreg_remat: Vector<bool>,
    pub(package) vreg_def: Vector<u32>, /// defining inst index, or `NO_REG` for multi-def/entry
    pub(package) vreg_no_csr: Vector<bool>, /// optional (len 0 or `nvregs`): forbid CSRs (shrink-wrap warm region)
    pub(package) vreg_no_upper: Vector<bool>, /// optional (len 0 or `nvregs`): forbid upper AVX-512 `xmm16..31`
    pub(package) vreg_size: Vector<u8>, /// optional (len 0 or `nvregs`): spill byte width (8/16/32/64)
}

extend RaFunc {
    pub(package) fn new() Self {
        return Self {
            insts: Vector::<RaInst>::new(),
            blocks: Vector::<RaBlock>::new(),
            extra_succ_off: Vector::<u32>::new(),
            extra_succ_len: Vector::<u32>::new(),
            extra_succs: Vector::<u32>::new(),
            nvregs: 0,
            vreg_fp: Vector::<bool>::new(),
            vreg_remat: Vector::<bool>::new(),
            vreg_def: Vector::<u32>::new(),
            vreg_no_csr: Vector::<bool>::new(),
            vreg_no_upper: Vector::<bool>::new(),
            vreg_size: Vector::<u8>::new(),
        };
    }

    pub(package) fn clear(self: &mut Self) {
        self.insts.truncate(0);
        self.blocks.truncate(0);
        self.extra_succ_off.truncate(0);
        self.extra_succ_len.truncate(0);
        self.extra_succs.truncate(0);
        self.nvregs = 0;
        self.vreg_fp.truncate(0);
        self.vreg_remat.truncate(0);
        self.vreg_def.truncate(0);
        self.vreg_no_csr.truncate(0);
        self.vreg_no_upper.truncate(0);
        self.vreg_size.truncate(0);
    }
}

/// Target physical register pools (48-bit masks: `0..15` GP, `16..47` FP) and pass gates for `solve`.
pub(package) struct RaConfig {
    pub(package) gp_alloc: u64, /// allocatable GP physical register mask
    pub(package) gp_caller: u64, /// caller-saved subset of `gp_alloc`
    pub(package) gp_callee: u64, /// callee-saved subset of `gp_alloc`
    pub(package) fp_alloc: u64, /// allocatable FP/vector register mask (`16..47`)
    pub(package) fp_caller: u64, /// caller-saved subset of `fp_alloc`
    pub(package) fp_callee: u64, /// callee-saved subset of `fp_alloc`
    pub(package) fp_base: u8, // first FP physical reg index (16 on x86-64, 32 on ARM64; 0 defaults to 16)
    pub(package) csr_cost: u32, /// minimum spill cost required before activating an unused CSR
    pub(package) csr_pair_free: bool, /// true when CSRs are saved in pairs (`stp`/`ldp`), making an even-up CSR free
    pub(package) allow_split: bool,
    pub(package) allow_remat: bool,
    pub(package) allow_fold: bool,
}

pub(module) const fn cfg_fp_base(cfg: &RaConfig) u8 {
    return if cfg.fp_base != 0 {
        cfg.fp_base
    } else {
        16
    };
}

extend RaConfig as Copy {}

/// One rewrite action emitted by `solve` around `RaFunc.insts[inst]`, sorted by `(inst, phase)`.
/// `phase` orders `EDIT_STORE_BEFORE` < `RELOAD`/`REMAT`/`COPY`/`FOLD_MEM`/`DEL_COPY` < `EDIT_STORE`.
pub(package) struct RaEdit {
    pub(package) inst: u32, /// target instruction index in `RaFunc.insts`
    pub(package) kind: u8, /// `EDIT_*` action tag
    pub(package) op_idx: u8, /// operand index for `EDIT_FOLD_MEM` or tie/copy ordering hint
    pub(package) phys: u8, /// destination/target physical register (`PHYS_FOLDED` for mem fold)
    pub(package) phys2: u8, /// source physical register for `EDIT_COPY`, else `PHYS_NONE`
    pub(package) is_fp: bool,
    pub(package) slot: u32, /// colored spill-slot index into `RaResult.slot_off`
    pub(package) vreg: u32, /// original virtual reg (`0..nvregs`) for `EDIT_REMAT` or diagnostics
}

extend RaEdit as Copy {}

/// Physical register assignments, sorted spill/copy edits, colored spill-slot layout, and counters
/// produced by `solve` and checked by `verify_code`. Reusable across functions via `clear()`.
pub(package) struct RaResult {
    pub(package) inst_rd: Vector<[u8; 4]>,
    pub(package) inst_wr: Vector<[u8; 2]>,
    pub(package) edits: Vector<RaEdit>,
    pub(package) used_regs: u64,
    pub(package) used_csr: u64,
    pub(package) num_slots: u32,
    pub(package) slot_size: Vector<u8>,
    pub(package) slot_off: Vector<u32>,
    pub(package) spill_bytes: u32,
    pub(package) coalesced: u32,
    pub(package) evictions: u32,
    pub(package) splits: u32,
    pub(package) remats: u32,
    pub(package) folded: u32,
    pub(package) spills: u32,
}

extend RaResult {
    pub(package) fn new() Self {
        return Self {
            inst_rd: Vector::<[u8; 4]>::new(),
            inst_wr: Vector::<[u8; 2]>::new(),
            edits: Vector::<RaEdit>::new(),
            used_regs: 0,
            used_csr: 0,
            num_slots: 0,
            slot_size: Vector::<u8>::new(),
            slot_off: Vector::<u32>::new(),
            spill_bytes: 0,
            coalesced: 0,
            evictions: 0,
            splits: 0,
            remats: 0,
            folded: 0,
            spills: 0,
        };
    }

    pub(package) fn clear(self: &mut Self) {
        self.inst_rd.truncate(0);
        self.inst_wr.truncate(0);
        self.edits.truncate(0);
        self.used_regs = 0;
        self.used_csr = 0;
        self.num_slots = 0;
        self.slot_size.truncate(0);
        self.slot_off.truncate(0);
        self.spill_bytes = 0;
        self.coalesced = 0;
        self.evictions = 0;
        self.splits = 0;
        self.remats = 0;
        self.folded = 0;
        self.spills = 0;
    }
}

pub(module) const LOCAL_RELOAD_AND_STORE: u8 = 7;

// Half-open live-range interval `[start, end)` in 2-slot instruction coordinates (`2*i` use, `2*i+1` def).
pub(module) struct Segment {
    pub(module) start: u32,
    pub(module) end: u32,
}

extend Segment as Copy {}

// Unsorted `(reg, start, end)` interval emitted during backward liveness construction before per-reg bucketing.
pub(module) struct RawSeg {
    pub(module) reg: u32,
    pub(module) start: u32,
    pub(module) end: u32,
}

extend RawSeg as Copy {}

// Contiguous slice `seg_pool[off..off + len]` of sorted, coalesced, non-overlapping `Segment`s.
pub(module) struct Range {
    pub(module) off: u32,
    pub(module) len: u32,
}

extend Range as Copy {}

extend Range as Default {
    const fn default() Self {
        return Range { off: 0, len: 0 };
    }
}

// One occupied interval `[start, end)` on a physical register, attributed to `DynVreg` index `vreg`.
pub(module) struct PhysSeg {
    pub(module) start: u32,
    pub(module) end: u32,
    pub(module) vreg: u32,
}

extend PhysSeg as Copy {}

// Coalescing candidate (`RAF_COPY` or `RAF_TIED` instruction) prioritized by loop depth and frequency.
pub(module) struct CopyCand {
    pub(module) inst: u32,
    pub(module) freq: u32,
    pub(module) depth: u16,
    pub(module) is_copy: bool,
}

extend CopyCand as Copy {}

// Intrusive singly-linked operand occurrence node (`next == NO_REG` terminates `DynVreg.occ_head`).
pub(module) struct Occ {
    pub(module) inst: u32,
    pub(module) is_wr: bool,
    pub(module) op_idx: u8,
    pub(module) next: u32, // next `Occ` index, or `NO_REG`
}

extend Occ as Copy {}

// Deferred memory-operand fold (`EDIT_FOLD_MEM`) awaiting spill-slot coloring or post-RA spill promotion.
pub(module) struct PendingFold {
    pub(module) inst: u32,
    pub(module) op_idx: u8,
    pub(module) is_fp: bool,
    pub(module) vspill: u32, // virtual spill id (`NO_REG` if canceled by promotion)
    pub(module) occ_id: u32, // `Occ` index restored if the parent spill is promoted back to a register
    pub(module) orig_vreg: u32,
}

extend PendingFold as Copy {}

// Spill-slot coloring sort key ordered by `(start, end, vspill)` for linear-scan slot reuse.
pub(module) struct SpillOrder {
    pub(module) vspill: u32,
    pub(module) start: u32,
    pub(module) end: u32,
}

extend SpillOrder as Copy {}

// Priority-queue entry in the greedy allocation max-heap (ordered by `weight`, tie-broken by `id`).
pub(module) struct HeapItem {
    pub(module) weight: u64,
    pub(module) id: u32, // index into `vregs`
}

extend HeapItem as Copy {}

// Allocatable live-range entity in `solve`: starts 1:1 with coalesced virtual regs and grows as
// range splitting, rematerialization, and local reload/store spilling spawn child intervals.
pub(module) struct DynVreg {
    pub(module) is_fp: bool,
    pub(module) is_remat: bool,
    pub(module) is_heavy_remat: bool,
    pub(module) has_loop_use: bool,
    pub(module) has_deeper_loop_use: bool,
    pub(module) is_split_local: bool, // single-instruction reload/store/remat child (highest priority, cannot split)
    pub(module) split_count: u8, // capped at 3 to guarantee termination
    pub(module) has_coalesced: bool,
    pub(module) spilled: bool,
    pub(module) rematted: bool,
    pub(module) evict_count: u8,
    pub(module) assigned_phys: u8, // allocated physical register (`0..47`), or `PHYS_NONE`
    pub(module) local_edit_kind: u8, // `EDIT_*` or `LOCAL_RELOAD_AND_STORE` for local split children
    pub(module) local_edit_op_idx: u8,
    pub(module) def_loop_depth: u16,
    pub(module) orig_vreg: u32, // root virtual reg id (`0..nvregs`) for constraint lookups and remat
    pub(module) def_inst: u32, // unique defining inst index, or `NO_REG` for multi-def/entry values
    pub(module) range: Range, // sorted disjoint segments in `seg_pool`
    pub(module) min_pos: u32, // cached `range[0].start` for O(1) bounding-box rejection
    pub(module) max_pos: u32, // cached `range[len - 1].end`
    pub(module) raw_cost: u64, // accumulated frequency/loop-weighted operand cost
    pub(module) weight: u64, // spill priority (`raw_cost / length`, or `WEIGHT_LOCAL` for local children)
    pub(module) vspill_id: u32, // shared virtual spill-slot id before coloring, or `NO_REG`
    pub(module) split_store_inst: u32, // instruction after which this piece stores into `vspill_id`, or `NO_REG`
    pub(module) split_reload_inst: u32, // instruction before which this piece reloads from `vspill_id`, or `NO_REG`
    pub(module) extra_reloads_lo: u32, // slice start in `split_reloads` (loop/call-hole splits)
    pub(module) extra_reloads_hi: u32, // slice end in `split_reloads`
    pub(module) extra_stores_lo: u32, // slice start in `split_stores` (bit 31 = `EDIT_STORE_BEFORE`)
    pub(module) extra_stores_hi: u32, // slice end in `split_stores`
    pub(module) local_edit_inst: u32,
    pub(module) occ_head: u32, // head of intrusive `Occ` list (`NO_REG` if empty)
    pub(module) hint_reg: [u8; 4], // top physical register copy hints (`PHYS_NONE` = unused)
    pub(module) hint_w: [u32; 4], // accumulated copy-frequency weights parallel to `hint_reg`
    pub(module) copy_partner: [u32; 4], // top uncoalesced vreg-to-vreg `RAF_COPY` partners (`NO_REG` = unused)
    pub(module) copy_w: [u32; 4], // accumulated loop-weighted copy frequencies parallel to `copy_partner`
}

extend DynVreg as Copy {}

pub(module) const fn empty_dyn_vreg() DynVreg {
    return DynVreg {
        is_fp: false,
        is_remat: false,
        is_heavy_remat: false,
        has_loop_use: false,
        has_deeper_loop_use: false,
        is_split_local: false,
        split_count: 0,
        has_coalesced: false,
        spilled: false,
        rematted: false,
        evict_count: 0,
        assigned_phys: PHYS_NONE,
        local_edit_kind: EDIT_NONE,
        local_edit_op_idx: 0,
        def_loop_depth: 0,
        orig_vreg: NO_REG,
        def_inst: NO_REG,
        range: Range { off: 0, len: 0 },
        min_pos: 0,
        max_pos: 0,
        raw_cost: 0,
        weight: 1,
        vspill_id: NO_REG,
        split_store_inst: NO_REG,
        split_reload_inst: NO_REG,
        extra_reloads_lo: 0,
        extra_reloads_hi: 0,
        extra_stores_lo: 0,
        extra_stores_hi: 0,
        local_edit_inst: NO_REG,
        occ_head: NO_REG,
        hint_reg: [PHYS_NONE; 4],
        hint_w: [0; 4],
        copy_partner: [NO_REG; 4],
        copy_w: [0; 4],
    };
}

const fn sat_add_u32(a: u32, b: u32) u32 {
    let s: u64 = a as u64 + b as u64;
    return if s > 0xFFFFFFFFu64 {
        0xFFFFFFFFu32
    } else {
        s as u32
    };
}

pub(module) const fn edit_phase(kind: u8) u8 {
    if kind == EDIT_STORE_BEFORE {
        return 0;
    }
    if kind == EDIT_RELOAD || kind == EDIT_REMAT || kind == EDIT_COPY {
        return 1;
    }
    if kind == EDIT_FOLD_MEM || kind == EDIT_DEL_COPY {
        return 2;
    }
    if kind == EDIT_STORE {
        return 3;
    }
    return 4;
}

pub(module) const fn is_remat_def_inst(f: &RaFunc, idx: u32) bool {
    let inst = f.insts[idx as usize];
    if (inst.fl & RAF_REMAT) != 0 {
        return true;
    }
    if inst.nwr == 1 && inst.wr[0] >= VREG_BASE && inst.wr[0] != NO_REG {
        let v = (inst.wr[0] - VREG_BASE) as usize;
        if v < f.nvregs as usize && f.vreg_remat[v] {
            return true;
        }
    }
    return false;
}

@always_inline
const fn edit_lt(a: &RaEdit, b: &RaEdit) bool {
    if a.inst != b.inst {
        return a.inst < b.inst;
    }
    let pa = edit_phase(a.kind);
    let pb = edit_phase(b.kind);
    if pa != pb {
        return pa < pb;
    }
    if a.op_idx != b.op_idx {
        return a.op_idx < b.op_idx;
    }
    if a.kind != b.kind {
        return a.kind < b.kind;
    }
    if a.phys != b.phys {
        return a.phys < b.phys;
    }
    return a.slot < b.slot;
}

pub(module) const fn edit_order_ok(a: RaEdit, b: RaEdit) bool {
    if a.inst != b.inst {
        return a.inst < b.inst;
    }
    let pa = edit_phase(a.kind);
    let pb = edit_phase(b.kind);
    if pa != pb {
        return pa < pb;
    }
    return a.op_idx <= b.op_idx;
}

pub(module) const fn sort_edits(edits: &mut Vector<RaEdit>) {
    let n = edits.len();
    if n <= 1 {
        return;
    }
    let mut sorted = true;
    for i in 1..n {
        if edit_lt(&edits[i], &edits[i - 1]) {
            sorted = false;
            break;
        }
    }
    if sorted {
        return;
    }
    if n <= 24 {
        for i in 1..n {
            let key = edits[i];
            let mut j = i;
            while j > 0 && edit_lt(&key, &edits[j - 1]) {
                edits[j] = edits[j - 1];
                j -= 1;
            }
            edits[j] = key;
        }
        return;
    }
    let mut start = n / 2;
    while start > 0 {
        start -= 1;
        let mut root = start;
        loop {
            let child = root * 2 + 1;
            if child >= n {
                break;
            }
            let mut swap_i = root;
            if edit_lt(&edits[swap_i], &edits[child]) {
                swap_i = child;
            }
            if child + 1 < n && edit_lt(&edits[swap_i], &edits[child + 1]) {
                swap_i = child + 1;
            }
            if swap_i == root {
                break;
            }
            let tmp = edits[root];
            edits[root] = edits[swap_i];
            edits[swap_i] = tmp;
            root = swap_i;
        }
    }
    let mut end = n - 1;
    while end > 0 {
        let tmp = edits[end];
        edits[end] = edits[0];
        edits[0] = tmp;
        let mut root: usize = 0;
        loop {
            let child = root * 2 + 1;
            if child >= end {
                break;
            }
            let mut swap_i = root;
            if edit_lt(&edits[swap_i], &edits[child]) {
                swap_i = child;
            }
            if child + 1 < end && edit_lt(&edits[swap_i], &edits[child + 1]) {
                swap_i = child + 1;
            }
            if swap_i == root {
                break;
            }
            let t2 = edits[root];
            edits[root] = edits[swap_i];
            edits[swap_i] = t2;
            root = swap_i;
        }
        end -= 1;
    }
}

pub(module) const fn copy_cand_gt(a: CopyCand, b: CopyCand) bool {
    if a.freq != b.freq {
        return a.freq > b.freq;
    }
    if a.depth != b.depth {
        return a.depth > b.depth;
    }
    if a.is_copy != b.is_copy {
        return a.is_copy;
    }
    return a.inst < b.inst;
}

pub(module) const fn vreg_pools(cfg: &RaConfig, is_fp: bool, no_csr: bool, no_upper: bool) (u64, u64, u64) {
    let base_pool = if is_fp {
        if no_upper {
            cfg.fp_alloc & ~0xFFFF00000000u64
        } else {
            cfg.fp_alloc
        }
    } else {
        cfg.gp_alloc
    } & PHYS_MASK;
    let clr = if is_fp {
        cfg.fp_caller
    } else {
        cfg.gp_caller
    };
    let cle = if is_fp {
        cfg.fp_callee
    } else {
        cfg.gp_callee
    };
    let pool = if no_csr {
        base_pool & clr
    } else {
        base_pool
    };
    return (pool, clr & pool, cle & pool);
}

fn can_promote_phys(
    seg_pool: &Vector<Segment>,
    reg_ranges: &Vector<Range>,
    phys_segs: &Vector<Vector<PhysSeg>>,
    vregs: &Vector<DynVreg>,
    v: DynVreg,
    sid: u32,
    p: u8,
    confs: &mut Vector<u32>,
) bool {
    if ranges_overlap(seg_pool, v.range, reg_ranges[p as usize]) {
        return false;
    }
    phys_collect_conflicts(seg_pool, &phys_segs[p as usize], v.range, v.min_pos, v.max_pos, confs);
    for ck in 0..confs.len() {
        let cv = vregs[confs[ck] as usize];
        if !cv.is_split_local || cv.vspill_id != sid {
            return false;
        }
    }
    return true;
}

fn color_spill_group(
    order: &Vector<SpillOrder>,
    seg_pool: &Vector<Segment>,
    vspill_range: &Vector<Range>,
    start_color: usize,
    color_members: &mut Vector<Vector<u32>>,
    n_colors: &mut usize,
    vspill_color: &mut Vector<u32>,
) {
    for i in 0..order.len() {
        let s = order[i].vspill;
        let sr = vspill_range[s as usize];
        let mut chosen_c: u32 = NO_REG;
        for c in start_color..*n_colors {
            let mut clash = false;
            for m in 0..color_members[c].len() {
                let other = color_members[c][m];
                if ranges_overlap(seg_pool, sr, vspill_range[other as usize]) {
                    clash = true;
                    break;
                }
            }
            if !clash {
                chosen_c = c as u32;
                break;
            }
        }
        if chosen_c == NO_REG {
            let c = *n_colors;
            *n_colors = c + 1;
            chosen_c = c as u32;
            if c < color_members.len() {
                color_members[c].truncate(0);
                color_members[c].push(s);
            } else {
                let mut v_mem = Vector::<u32>::new();
                v_mem.push(s);
                color_members.push(v_mem);
            }
        } else {
            color_members[chosen_c as usize].push(s);
        }
        vspill_color[s as usize] = chosen_c;
    }
}

const fn spill_order_lt(a: SpillOrder, b: SpillOrder) bool {
    if a.start != b.start {
        return a.start < b.start;
    }
    if a.end != b.end {
        return a.end < b.end;
    }
    return a.vspill < b.vspill;
}

@always_inline
pub(module) const fn sort_and_coalesce_range(pool: &mut Vector<Segment>, r: Range) u32 {
    if r.len <= 1 {
        return r.len;
    }
    let off = r.off as usize;
    return sort_and_coalesce_slice(pool.as_mut_slice()[off..off + r.len as usize]);
}

@noinline
const fn heapsort_segments(sl: []mut Segment) {
    let n = sl.len();
    let mut start = n >> 1;
    while start > 0 {
        start -= 1;
        let mut root = start;
        let half = n >> 1;
        while root < half {
            let child = (root << 1) + 1;
            let mut sw = root;
            let a = sl[sw];
            let b = sl[child];
            if a.start < b.start || a.start == b.start && a.end < b.end {
                sw = child;
            }
            if child + 1 < n {
                let c = sl[sw];
                let d = sl[child + 1];
                if c.start < d.start || c.start == d.start && c.end < d.end {
                    sw = child + 1;
                }
            }
            if sw == root {
                break;
            }
            let tmp = sl[root];
            sl[root] = sl[sw];
            sl[sw] = tmp;
            root = sw;
        }
    }
    let mut end = n - 1;
    while end > 0 {
        let tmp = sl[end];
        sl[end] = sl[0];
        sl[0] = tmp;
        let mut root: usize = 0;
        let half = end >> 1;
        while root < half {
            let child = (root << 1) + 1;
            let mut sw = root;
            let a = sl[sw];
            let b = sl[child];
            if a.start < b.start || a.start == b.start && a.end < b.end {
                sw = child;
            }
            if child + 1 < end {
                let c = sl[sw];
                let d = sl[child + 1];
                if c.start < d.start || c.start == d.start && c.end < d.end {
                    sw = child + 1;
                }
            }
            if sw == root {
                break;
            }
            let t2 = sl[root];
            sl[root] = sl[sw];
            sl[sw] = t2;
            root = sw;
        }
        end -= 1;
    }
}

@inline
const fn sort_and_coalesce_slice(sl: []mut Segment) u32 {
    let n = sl.len();
    if sl[0].start > sl[n - 1].start {
        let mut lo: usize = 0;
        let mut hi: usize = n - 1;
        while lo < hi {
            let tmp = sl[lo];
            sl[lo] = sl[hi];
            sl[hi] = tmp;
            lo += 1;
            hi -= 1;
        }
    }
    let mut sorted = true;
    for i in 1..n {
        let p = sl[i - 1];
        let c = sl[i];
        if p.start > c.start || p.start == c.start && p.end > c.end {
            sorted = false;
            break;
        }
    }
    if !sorted {
        if n <= 16 {
            for i in 1..n {
                let key = sl[i];
                let mut j = i;
                while j > 0 {
                    let prev = sl[j - 1];
                    if prev.start < key.start || prev.start == key.start && prev.end <= key.end {
                        break;
                    }
                    sl[j] = prev;
                    j -= 1;
                }
                sl[j] = key;
            }
        } else {
            heapsort_segments(sl);
        }
    }
    let mut out_len: usize = 0;
    for i in 0..n {
        let s = sl[i];
        if s.start >= s.end {
            continue;
        }
        if out_len > 0 && s.start <= sl[out_len - 1].end {
            if s.end > sl[out_len - 1].end {
                sl[out_len - 1].end = s.end;
            }
        } else {
            sl[out_len] = s;
            out_len += 1;
        }
    }
    return out_len as u32;
}

@noinline
const fn range_overlaps_seg(pool: &Vector<Segment>, r: Range, s: Segment) bool {
    let mut lo: u32 = 0;
    let mut hi: u32 = r.len;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if pool[(r.off + mid) as usize].end <= s.start {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo < r.len && pool[(r.off + lo) as usize].start < s.end;
}

@noinline
const fn ranges_overlap_multi(pool: &Vector<Segment>, a: Range, b: Range) bool {
    let a_first = pool[a.off as usize].start;
    let a_last = pool[(a.off + a.len - 1) as usize].end;
    let b_first = pool[b.off as usize].start;
    let b_last = pool[(b.off + b.len - 1) as usize].end;
    if a_last <= b_first || b_last <= a_first {
        return false;
    }
    if a.len == 1 {
        return range_overlaps_seg(pool, b, pool[a.off as usize]);
    }
    if b.len == 1 {
        return range_overlaps_seg(pool, a, pool[b.off as usize]);
    }
    let mut ia: u32 = 0;
    let mut ib: u32 = 0;
    if pool[a.off as usize].end <= b_first {
        let mut lo: u32 = 0;
        let mut hi: u32 = a.len;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if pool[(a.off + mid) as usize].end <= b_first {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        ia = lo;
    } else if pool[b.off as usize].end <= a_first {
        let mut lo: u32 = 0;
        let mut hi: u32 = b.len;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if pool[(b.off + mid) as usize].end <= a_first {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        ib = lo;
    }
    while ia < a.len && ib < b.len {
        let sa = pool[(a.off + ia) as usize];
        let sb = pool[(b.off + ib) as usize];
        if sa.start < sb.end && sb.start < sa.end {
            return true;
        }
        if sa.end <= sb.start {
            ia += 1;
        } else {
            ib += 1;
        }
    }
    return false;
}

@always_inline
pub(module) const fn ranges_overlap(pool: &Vector<Segment>, a: Range, b: Range) bool {
    if a.len == 1 && b.len == 1 {
        let sa = pool[a.off as usize];
        let sb = pool[b.off as usize];
        return sa.start < sb.end && sb.start < sa.end;
    }
    if a.len == 0 || b.len == 0 {
        return false;
    }
    return ranges_overlap_multi(pool, a, b);
}

pub(module) const fn range_contains_slot(pool: &Vector<Segment>, r: Range, slot: u32) bool {
    if r.len == 0 {
        return false;
    }
    let mut lo: u32 = 0;
    let mut hi: u32 = r.len;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let s = pool[(r.off + mid) as usize];
        if slot < s.start {
            hi = mid;
        } else if slot >= s.end {
            lo = mid + 1;
        } else {
            return true;
        }
    }
    return false;
}

pub(module) fn merge_ranges(pool: &mut Vector<Segment>, a: Range, b: Range) Range {
    let new_off = pool.len() as u32;
    let mut ia: u32 = 0;
    let mut ib: u32 = 0;
    let mut out_len: u32 = 0;
    while ia < a.len || ib < b.len {
        let pick_a = if ib >= b.len {
            true
        } else if ia >= a.len {
            false
        } else {
            let sa = pool[(a.off + ia) as usize];
            let sb = pool[(b.off + ib) as usize];
            sa.start < sb.start || sa.start == sb.start && sa.end <= sb.end
        };
        let seg = if pick_a {
            let s = pool[(a.off + ia) as usize];
            ia += 1;
            s
        } else {
            let s = pool[(b.off + ib) as usize];
            ib += 1;
            s
        };
        if out_len > 0 && seg.start <= pool[(new_off + out_len - 1) as usize].end {
            if seg.end > pool[(new_off + out_len - 1) as usize].end {
                pool[(new_off + out_len - 1) as usize].end = seg.end;
            }
        } else {
            pool.push(seg);
            out_len += 1;
        }
    }
    return Range { off: new_off, len: out_len };
}

pub(module) fn append_single_seg(pool: &mut Vector<Segment>, start: u32, end: u32) Range {
    let off = pool.len() as u32;
    pool.push(Segment { start: start, end: end });
    return Range { off: off, len: 1 };
}

pub(module) const fn range_total_len(pool: &Vector<Segment>, r: Range) u32 {
    let mut tot: u32 = 0;
    for k in 0..r.len {
        let s = pool[(r.off + k) as usize];
        tot = sat_add_u32(tot, s.end - s.start);
    }
    return tot;
}

pub(module) const fn uf_find(parent: &mut Vector<u32>, mut x: u32) u32 {
    while parent[x as usize] != x {
        let p = parent[x as usize];
        let gp = parent[p as usize];
        parent[x as usize] = gp;
        x = gp;
    }
    return x;
}

// Compute exact per-register live intervals in 2-slot instruction coordinates (`2*i` read,
// `2*i + 1` write/clobber, `2*i + 2` after) via backward bitvector CFG liveness.
// Populates `seg_pool` and `reg_ranges[0..VREG_BASE + nvregs]` with sorted, coalesced segments,
// extending `RAF_EARLY_CLOB` / non-tied reads and preserving pre-call/pre-return physical setup defs.
pub(module) fn build_intervals(
    f: &RaFunc,
    blocks: &Vector<RaBlock>,
    skip_inst: &Vector<bool>,
    seg_pool: &mut Vector<Segment>,
    reg_ranges: &mut Vector<Range>,
    liveness: &mut Vector<u64>,
    raw_segs: &mut Vector<RawSeg>,
    cur_end: &mut Vector<u32>,
    touched: &mut Vector<u32>,
) {
    let ni = f.insts.len();
    let nb = blocks.len();
    let nregs: u32 = VREG_BASE + f.nvregs;
    let nwords: usize = ((nregs + 63) / 64) as usize;

    seg_pool.truncate(0);
    reg_ranges.assign_fill(nregs as usize, Range { off: 0, len: 0 });
    if ni == 0 || nb == 0 {
        return;
    }

    let stride = nb * nwords;
    let fi = f.insts.as_slice();
    let has_sk = skip_inst.len() == ni;
    let sk_s = skip_inst.as_slice();
    let blks_s = blocks.as_slice();
    let has_ex_tbl = f.extra_succ_len.len() == nb;
    let single_acyclic = nb == 1 && blks_s[0].succ0 as usize >= nb && blks_s[0].succ1 as usize >= nb && (!has_ex_tbl || f.extra_succ_len[0] == 0);

    if !single_acyclic {
        liveness.assign_fill(stride * 4, 0u64);
        let lv_s = liveness.as_mut_slice();
        let (bu_s, lv_r1) = lv_s.split_at_mut(stride);
        let (bd_s, lv_r2) = lv_r1.split_at_mut(stride);
        let (li_s, lo_s) = lv_r2.split_at_mut(stride);

        // Phase 1: compute per-block upward-exposed uses (`bu_s`) and kills (`bd_s`).
        for b in 0..nb {
            let blk = blks_s[b];
            let lo = blk.lo as usize;
            let hi = if blk.hi as usize <= ni {
                blk.hi as usize
            } else {
                ni
            };
            let base = b * nwords;
            let bu_b = &mut bu_s[base..base + nwords];
            let bd_b = &mut bd_s[base..base + nwords];
            for i in lo..hi {
                let inst = fi[i];
                if (inst.fl & RAF_DEAD) != 0 || has_sk && sk_s[i] {
                    continue;
                }
                for k in 0..inst.nrd as usize {
                    let r = inst.rd[k];
                    if r < nregs {
                        let w = (r >> 6) as usize;
                        let bit = 1u64 << (r & 63);
                        if (bd_b[w] & bit) == 0 {
                            bu_b[w] |= bit;
                        }
                    }
                }
                if inst.fix_rd != 0 {
                    bu_b[0] |= inst.fix_rd & PHYS_MASK & ~bd_b[0];
                }
                for k in 0..inst.nwr as usize {
                    let r = inst.wr[k];
                    if r < nregs {
                        let w = (r >> 6) as usize;
                        let bit = 1u64 << (r & 63);
                        bd_b[w] |= bit;
                    }
                }
                if inst.fix_wr != 0 {
                    bd_b[0] |= inst.fix_wr & PHYS_MASK;
                }
                if inst.clob != 0 {
                    bd_b[0] |= inst.clob & PHYS_MASK;
                }
            }
        }
        if stride > 0 {
            li_s.copy_from_slice(bu_s);
        }

        // Phase 2: backward bitvector dataflow fixpoint for `live_in` (`li_s`) and `live_out` (`lo_s`).
        let max_iters = nb * 64 + 64;
        for _iter in 0..max_iters {
            let mut changed = false;
            let mut b = nb;
            while b > 0 {
                b -= 1;
                let blk = blks_s[b];
                let s0 = blk.succ0 as usize;
                let s1 = blk.succ1 as usize;
                let has_ex = has_ex_tbl && f.extra_succ_len[b] != 0;
                if !has_ex && s0 >= nb && s1 >= nb {
                    continue;
                }
                let base = b * nwords;
                let bu_b = &bu_s[base..base + nwords];
                let bd_b = &bd_s[base..base + nwords];
                let lo_b = &mut lo_s[base..base + nwords];
                if !has_ex && s0 < nb && s1 < nb {
                    let b0 = s0 * nwords;
                    let b1 = s1 * nwords;
                    for w in 0..nwords {
                        let ow = li_s[b0 + w] | li_s[b1 + w];
                        if ow != lo_b[w] {
                            lo_b[w] = ow;
                            let iw = bu_b[w] | ow & ~bd_b[w];
                            if iw != li_s[base + w] {
                                li_s[base + w] = iw;
                                changed = true;
                            }
                        }
                    }
                } else if !has_ex && s0 < nb {
                    let b0 = s0 * nwords;
                    for w in 0..nwords {
                        let ow = li_s[b0 + w];
                        if ow != lo_b[w] {
                            lo_b[w] = ow;
                            let iw = bu_b[w] | ow & ~bd_b[w];
                            if iw != li_s[base + w] {
                                li_s[base + w] = iw;
                                changed = true;
                            }
                        }
                    }
                } else {
                    let ex_lo = if has_ex {
                        f.extra_succ_off[b] as usize
                    } else {
                        0usize
                    };
                    let ex_hi = if has_ex {
                        ex_lo + f.extra_succ_len[b] as usize
                    } else {
                        0usize
                    };
                    for w in 0..nwords {
                        let mut ow: u64 = 0;
                        if s0 < nb {
                            ow |= li_s[s0 * nwords + w];
                        }
                        if s1 < nb {
                            ow |= li_s[s1 * nwords + w];
                        }
                        for ei in ex_lo..ex_hi {
                            let es = f.extra_succs[ei] as usize;
                            if es < nb {
                                ow |= li_s[es * nwords + w];
                            }
                        }
                        if ow != lo_b[w] {
                            lo_b[w] = ow;
                            let iw = bu_b[w] | ow & ~bd_b[w];
                            if iw != li_s[base + w] {
                                li_s[base + w] = iw;
                                changed = true;
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    // Phase 3: walk each block backwards to emit raw `[start, end)` segments per register.
    raw_segs.truncate(0);
    raw_segs.reserve(ni * 2 + 32);
    cur_end.assign_fill(nregs as usize, 0u32);
    let ce_s = cur_end.as_mut_slice();
    touched.truncate(0);
    touched.reserve(64);
    let mut pending_phys: [u32; 64] = [NO_REG; 64];
    let lv_ro = liveness.as_slice();

    let mut b = nb;
    while b > 0 {
        b -= 1;
        let blk = blks_s[b];
        let lo = blk.lo as usize;
        let hi = if blk.hi as usize <= ni {
            blk.hi as usize
        } else {
            ni
        };
        if lo >= hi {
            continue;
        }
        let b_start: u32 = blk.lo * 2;
        let b_end: u32 = hi as u32 * 2;
        let base = b * nwords;

        if !single_acyclic {
            let lo_off = stride * 3 + base;
            for w in 0..nwords {
                let mut m = lv_ro[lo_off + w];
                while m != 0 {
                    let tz = m.trailing_zeros() as u32;
                    let r: u32 = (w as u32 << 6) + tz;
                    if r < nregs {
                        ce_s[r as usize] = b_end;
                        touched.push(r);
                    }
                    m &= m - 1;
                }
            }
        }

        let mut has_call = false;
        let mut any_phys_bd = false;
        let mut i = hi;
        while i > lo {
            i -= 1;
            let inst = fi[i];
            if (inst.fl & RAF_DEAD) != 0 || has_sk && sk_s[i] {
                continue;
            }
            if (inst.fl & RAF_CALL) != 0 {
                has_call = true;
            }
            let def_pos: u32 = i as u32 * 2 + 1;
            let after_pos: u32 = def_pos + 1;

            for k in 0..inst.nwr as usize {
                let r = inst.wr[k];
                if r >= nregs {
                    continue;
                }
                if r < VREG_BASE {
                    any_phys_bd = true;
                }
                if k == 1 && inst.wr[1] == inst.wr[0] {
                    continue;
                }
                let ce = ce_s[r as usize];
                if ce > def_pos {
                    raw_segs.push(RawSeg { reg: r, start: def_pos, end: ce });
                } else {
                    raw_segs.push(RawSeg { reg: r, start: def_pos, end: after_pos });
                }
                ce_s[r as usize] = 0;
            }

            let mut cm = (inst.clob | inst.fix_wr) & PHYS_MASK;
            if cm != 0 {
                any_phys_bd = true;
            }
            while cm != 0 {
                let p = cm.trailing_zeros() as u32;
                let ce = ce_s[p as usize];
                if ce > def_pos {
                    raw_segs.push(RawSeg { reg: p, start: def_pos, end: ce });
                } else {
                    raw_segs.push(RawSeg { reg: p, start: def_pos, end: after_pos });
                }
                ce_s[p as usize] = 0;
                cm &= cm - 1;
            }

            // Extend `RAF_EARLY_CLOB` and non-tied `RAF_TIED` reads (`k >= 1`) to `after_pos` (`2*i + 2`)
            // so `wr[0]` at `2*i + 1` never collides with a dying read operand.
            let is_tied = (inst.fl & RAF_TIED) != 0 && inst.nwr >= 1 && inst.nrd >= 1;
            let is_ec = (inst.fl & RAF_EARLY_CLOB) != 0;
            for k in 0..inst.nrd as usize {
                let r = inst.rd[k];
                if r >= nregs {
                    continue;
                }
                let need_end = if is_ec || is_tied && k >= 1 && r != inst.rd[0] && r != inst.wr[0] {
                    after_pos
                } else {
                    def_pos
                };
                if ce_s[r as usize] == 0 {
                    ce_s[r as usize] = need_end;
                    touched.push(r);
                } else if need_end > ce_s[r as usize] {
                    ce_s[r as usize] = need_end;
                }
            }
            let mut rm = inst.fix_rd & PHYS_MASK;
            while rm != 0 {
                let p = rm.trailing_zeros() as u32;
                if ce_s[p as usize] == 0 {
                    ce_s[p as usize] = def_pos;
                    touched.push(p);
                }
                rm &= rm - 1;
            }
        }

        for t in 0..touched.len() {
            let r = touched[t];
            let ce = ce_s[r as usize];
            if ce > b_start {
                raw_segs.push(RawSeg { reg: r, start: b_start, end: ce });
            }
            ce_s[r as usize] = 0;
        }
        touched.truncate(0);

        // Keep physical registers live across explicit pre-call/pre-return setup defs up to their
        // consuming call clobber or block exit (e.g. >4 ABI call args or return values before `ret`).
        let is_exit_blk = blk.succ0 == NO_REG && blk.succ1 == NO_REG && (!has_ex_tbl || f.extra_succ_len[b] == 0);
        let has_phys_bd = if single_acyclic {
            any_phys_bd
        } else {
            (lv_ro[stride + base] & PHYS_MASK) != 0
        };
        if (has_call || is_exit_blk) && has_phys_bd {
            for p in 0..64 {
                pending_phys[p] = NO_REG;
            }
            for j in lo..hi {
                let inst = fi[j];
                if (inst.fl & RAF_DEAD) != 0 || has_sk && sk_s[j] {
                    continue;
                }
                for k in 0..inst.nrd as usize {
                    let r = inst.rd[k];
                    if r < VREG_BASE {
                        pending_phys[r as usize] = NO_REG;
                    }
                }
                let mut cm = inst.clob & PHYS_MASK;
                let consumes_pending = (inst.fl & RAF_CALL) != 0 || is_exit_blk && inst.nwr == 0;
                while cm != 0 {
                    let p = cm.trailing_zeros() as u32;
                    let pd = pending_phys[p as usize];
                    if pd != NO_REG && consumes_pending {
                        raw_segs.push(RawSeg { reg: p, start: pd * 2 + 1, end: j as u32 * 2 + 1 });
                    }
                    pending_phys[p as usize] = NO_REG;
                    cm &= cm - 1;
                }
                for k in 0..inst.nwr as usize {
                    let r = inst.wr[k];
                    if r < VREG_BASE {
                        pending_phys[r as usize] = j as u32;
                    }
                }
            }
        }
    }

    // Phase 4: bucket raw segments by register into `seg_pool` and sort/coalesce adjacent spans.
    let raw_s = raw_segs.as_slice();
    let nraw = raw_s.len();
    let counts = cur_end.as_mut_slice();
    for i in 0..nraw {
        counts[raw_s[i].reg as usize] += 1;
    }
    let rr_s = reg_ranges.as_mut_slice();
    let mut off: u32 = 0;
    for r in 0..nregs as usize {
        rr_s[r] = Range { off: off, len: 0 };
        off += counts[r];
    }
    seg_pool.reserve(off as usize);
    for _i in 0..off {
        seg_pool.push(Segment { start: 0, end: 0 });
    }
    let sp_s = seg_pool.as_mut_slice();
    let mut ri = nraw;
    while ri > 0 {
        ri -= 1;
        let rs = raw_s[ri];
        let r = rs.reg as usize;
        let rr = rr_s[r];
        if rr.len > 0 {
            let last_i = (rr.off + rr.len - 1) as usize;
            let prev = sp_s[last_i];
            if prev.start <= rs.start && rs.start <= prev.end {
                if rs.end > prev.end {
                    sp_s[last_i].end = rs.end;
                }
                continue;
            }
        }
        sp_s[(rr.off + rr.len) as usize] = Segment { start: rs.start, end: rs.end };
        rr_s[r].len = rr.len + 1;
    }
    for r in 0..nregs as usize {
        let rr = rr_s[r];
        if rr.len == 2 {
            let o = rr.off as usize;
            let a = sp_s[o];
            let b = sp_s[o + 1];
            if a.start <= b.start && b.start > a.end {
                continue;
            }
            rr_s[r].len = sort_and_coalesce_slice(sp_s[o..o + 2]);
        } else if rr.len > 1 {
            let o = rr.off as usize;
            rr_s[r].len = sort_and_coalesce_slice(sp_s[o..o + rr.len as usize]);
        }
    }
}

pub(module) const fn add_hint(v: &mut DynVreg, phys: u8, w: u32) {
    if phys >= VREG_BASE as u8 {
        return;
    }
    let add_w = if w == 0 {
        1u32
    } else {
        w
    };
    for i in 0..4 {
        if v.hint_reg[i] == phys {
            v.hint_w[i] = sat_add_u32(v.hint_w[i], add_w);
            return;
        }
        if v.hint_reg[i] == PHYS_NONE {
            v.hint_reg[i] = phys;
            v.hint_w[i] = add_w;
            return;
        }
    }
    let mut min_i: usize = 0;
    for i in 1usize..4usize {
        if v.hint_w[i] < v.hint_w[min_i] {
            min_i = i;
        }
    }
    if add_w > v.hint_w[min_i] {
        v.hint_reg[min_i] = phys;
        v.hint_w[min_i] = add_w;
    }
}

pub(module) const fn add_copy_partner(v: &mut DynVreg, partner: u32, w: u32) {
    if partner == NO_REG {
        return;
    }
    let add_w = if w == 0 {
        1u32
    } else {
        w
    };
    for i in 0..4 {
        if v.copy_partner[i] == partner {
            v.copy_w[i] = sat_add_u32(v.copy_w[i], add_w);
            return;
        }
        if v.copy_partner[i] == NO_REG {
            v.copy_partner[i] = partner;
            v.copy_w[i] = add_w;
            return;
        }
    }
    let mut min_i: usize = 0;
    for i in 1usize..4usize {
        if v.copy_w[i] < v.copy_w[min_i] {
            min_i = i;
        }
    }
    if add_w > v.copy_w[min_i] {
        v.copy_partner[min_i] = partner;
        v.copy_w[min_i] = add_w;
    }
}

const fn push_pref_cand(cand_reg: &mut [u8; 8], cand_w: &mut [u32; 8], n_cands: &mut usize, phys: u8, w: u32) {
    if phys >= VREG_BASE as u8 || w == 0 {
        return;
    }
    for i in 0..*n_cands {
        if cand_reg[i] == phys {
            cand_w[i] = sat_add_u32(cand_w[i], w);
            return;
        }
    }
    if *n_cands < 8 {
        cand_reg[*n_cands] = phys;
        cand_w[*n_cands] = w;
        *n_cands += 1;
        return;
    }
    let mut min_i: usize = 0;
    for i in 1usize..8usize {
        if cand_w[i] < cand_w[min_i] {
            min_i = i;
        }
    }
    if w > cand_w[min_i] {
        cand_reg[min_i] = phys;
        cand_w[min_i] = w;
    }
}

pub(module) const fn collect_pref_regs(
    vregs: &Vector<DynVreg>,
    v: DynVreg,
    hint_count: &[u16; 64],
    out_reg: &mut [u8; 8],
) usize {
    let mut cand_w: [u32; 8] = [0; 8];
    let mut n_direct: usize = 0;
    for hi in 0..4usize {
        push_pref_cand(out_reg, &mut cand_w, &mut n_direct, v.hint_reg[hi], v.hint_w[hi]);
    }
    for a in 0..n_direct {
        for b in a + 1..n_direct {
            let wa = cand_w[a];
            let wb = cand_w[b];
            let ra = out_reg[a];
            let rb = out_reg[b];
            let ca = hint_count[ra as usize];
            let cb = hint_count[rb as usize];
            if wb > wa || wb == wa && (cb < ca || cb == ca && rb < ra) {
                out_reg[a] = rb;
                out_reg[b] = ra;
                cand_w[a] = wb;
                cand_w[b] = wa;
            }
        }
    }
    let mut p_reg: [u8; 8] = [PHYS_NONE; 8];
    let mut p_w: [u32; 8] = [0; 8];
    let mut n_part: usize = 0;
    let nv = vregs.len();
    for ci in 0..4usize {
        let partner = v.copy_partner[ci];
        let w = v.copy_w[ci];
        if partner == NO_REG || partner as usize >= nv || w == 0 {
            continue;
        }
        let pv = vregs[partner as usize];
        if pv.assigned_phys < VREG_BASE as u8 {
            let mut in_direct = false;
            for d in 0..n_direct {
                if out_reg[d] == pv.assigned_phys {
                    in_direct = true;
                    break;
                }
            }
            if !in_direct {
                push_pref_cand(&mut p_reg, &mut p_w, &mut n_part, pv.assigned_phys, w);
            }
        }
    }
    for a in 0..n_part {
        for b in a + 1..n_part {
            let wa = p_w[a];
            let wb = p_w[b];
            let ra = p_reg[a];
            let rb = p_reg[b];
            let ca = hint_count[ra as usize];
            let cb = hint_count[rb as usize];
            if wb > wa || wb == wa && (cb < ca || cb == ca && rb < ra) {
                p_reg[a] = rb;
                p_reg[b] = ra;
                p_w[a] = wb;
                p_w[b] = wa;
            }
        }
    }
    let mut n_cands = n_direct;
    for pi in 0..n_part {
        if n_cands >= 8 {
            break;
        }
        out_reg[n_cands] = p_reg[pi];
        n_cands += 1;
    }
    return n_cands;
}

@always_inline
const fn heap_gt(a: HeapItem, b: HeapItem) bool {
    return a.weight > b.weight || a.weight == b.weight && a.id < b.id;
}

@always_inline
pub(module) fn heap_push(heap: &mut Vector<HeapItem>, vregs: &Vector<DynVreg>, id: u32) {
    let item = HeapItem { weight: vregs[id as usize].weight, id: id };
    let mut idx = heap.len();
    heap.push(item);
    while idx > 0 {
        let parent = idx - 1 >> 1;
        let pv = heap[parent];
        if heap_gt(item, pv) {
            heap[idx] = pv;
            idx = parent;
        } else {
            break;
        }
    }
    heap[idx] = item;
}

@always_inline
pub(module) fn heap_pop(heap: &mut Vector<HeapItem>) u32 {
    let top = heap[0].id;
    let last = heap.pop().unwrap();
    let n = heap.len();
    if n == 0 {
        return top;
    }
    let half = n >> 1;
    let mut root: usize = 0;
    while root < half {
        let mut best = (root << 1) + 1;
        let right = best + 1;
        if right < n && heap_gt(heap[right], heap[best]) {
            best = right;
        }
        let bv = heap[best];
        if !heap_gt(bv, last) {
            break;
        }
        heap[root] = bv;
        root = best;
    }
    heap[root] = last;
    return top;
}

const fn phys_lower_bound(segs: &Vector<PhysSeg>, pos: u32) usize {
    let mut lo: usize = 0;
    let mut hi: usize = segs.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if segs[mid].end <= pos {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

@always_inline
const fn phys_has_assigned_conflict(
    pool: &Vector<Segment>,
    segs: &Vector<PhysSeg>,
    r: Range,
    min_pos: u32,
    max_pos: u32,
) bool {
    let np = segs.len();
    if r.len == 0 || np == 0 {
        return false;
    }
    if segs[np - 1].end <= min_pos || segs[0].start >= max_pos {
        return false;
    }
    if r.len == 1 {
        let ip = phys_lower_bound(segs, min_pos);
        return ip < np && segs[ip].start < max_pos;
    }
    return phys_has_assigned_conflict_multi(pool, segs, r, min_pos, max_pos);
}

@noinline
const fn phys_has_assigned_conflict_multi(
    pool: &Vector<Segment>,
    segs: &Vector<PhysSeg>,
    r: Range,
    min_pos: u32,
    max_pos: u32,
) bool {
    let mut ip = phys_lower_bound(segs, min_pos);
    let np = segs.len();
    let mut iv: u32 = 0;
    while iv < r.len && ip < np {
        let sv = pool[(r.off + iv) as usize];
        let sp = segs[ip];
        if sp.start >= max_pos {
            break;
        }
        if sv.start < sp.end && sp.start < sv.end {
            return true;
        }
        if sv.end <= sp.start {
            iv += 1;
        } else {
            ip += 1;
        }
    }
    return false;
}

@always_inline
pub(module) const fn phys_contains_slot(segs: &Vector<PhysSeg>, slot: u32) bool {
    let idx = phys_lower_bound(segs, slot);
    if idx < segs.len() {
        let s = segs[idx];
        return s.start <= slot && slot < s.end;
    }
    return false;
}

pub(module) fn phys_collect_conflicts(
    pool: &Vector<Segment>,
    segs: &Vector<PhysSeg>,
    r: Range,
    min_pos: u32,
    max_pos: u32,
    out: &mut Vector<u32>,
) {
    out.truncate(0);
    let np = segs.len();
    if r.len == 0 || np == 0 || segs[np - 1].end <= min_pos || segs[0].start >= max_pos {
        return;
    }
    let mut ip = phys_lower_bound(segs, min_pos);
    let mut iv: u32 = 0;
    while iv < r.len && ip < np {
        let sv = pool[(r.off + iv) as usize];
        let sp = segs[ip];
        if sp.start >= max_pos {
            break;
        }
        if sv.start < sp.end && sp.start < sv.end {
            let mut dup = false;
            for k in 0..out.len() {
                if out[k] == sp.vreg {
                    dup = true;
                    break;
                }
            }
            if !dup {
                out.push(sp.vreg);
            }
            if sv.end <= sp.end {
                iv += 1;
            } else {
                ip += 1;
            }
        } else if sv.end <= sp.start {
            iv += 1;
        } else {
            ip += 1;
        }
    }
}

pub(module) fn phys_assign(
    pool: &Vector<Segment>,
    phys_segs: &mut Vector<Vector<PhysSeg>>,
    vregs: &mut Vector<DynVreg>,
    vid: u32,
    p: u8,
) {
    let r = vregs[vid as usize].range;
    vregs[vid as usize].assigned_phys = p;
    let dst = &mut phys_segs[p as usize];
    if r.len == 0 {
        return;
    }
    let old_n = dst.len();
    let first_start = pool[r.off as usize].start;
    if old_n == 0 || dst[old_n - 1].end <= first_start {
        if r.len == 1 {
            let s = pool[r.off as usize];
            dst.push(PhysSeg { start: s.start, end: s.end, vreg: vid });
            return;
        }
        for k in 0..r.len {
            let s = pool[(r.off + k) as usize];
            dst.push(PhysSeg { start: s.start, end: s.end, vreg: vid });
        }
        return;
    }
    if r.len == 1 {
        let s = pool[r.off as usize];
        let mut lo: usize = 0;
        let mut hi: usize = old_n;
        while lo < hi {
            let mid = lo + (hi - lo >> 1);
            if dst[mid].start < s.start {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        dst.push(PhysSeg { start: s.start, end: s.end, vreg: vid });
        let mut k = old_n;
        while k > lo {
            dst[k] = dst[k - 1];
            k -= 1;
        }
        dst[lo] = PhysSeg { start: s.start, end: s.end, vreg: vid };
        return;
    }
    let add = r.len as usize;
    let new_n = old_n + add;
    dst.reserve(new_n);
    for _ in 0..add {
        dst.push(PhysSeg { start: 0, end: 0, vreg: 0 });
    }
    let mut ia = old_n;
    let mut ib = add;
    let mut w = new_n;
    while ib > 0 {
        w -= 1;
        let sb = pool[r.off as usize + ib - 1];
        if ia > 0 && dst[ia - 1].start > sb.start {
            ia -= 1;
            dst[w] = dst[ia];
        } else {
            ib -= 1;
            dst[w] = PhysSeg { start: sb.start, end: sb.end, vreg: vid };
        }
    }
}

pub(module) fn phys_remove(phys_segs: &mut Vector<Vector<PhysSeg>>, p: u8, vid: u32) {
    let dst = &mut phys_segs[p as usize];
    let mut w: usize = 0;
    for i in 0..dst.len() {
        if dst[i].vreg != vid {
            dst[w] = dst[i];
            w += 1;
        }
    }
    dst.truncate(w);
}

pub(module) const WEIGHT_LOCAL: u64 = 0xFFFFFFFFFFFFFFFFu64;
const WEIGHT_MAX: u64 = 0xFFFFFFFFFFFFFFFEu64;

// Logarithmic length damping prevents heavily-used function-wide values from being evicted by
// short two-use values while still prioritizing tight hot loops over long sparse spans.
pub(module) const fn compute_weight(raw_cost: u64, total_len: u32) u64 {
    let lg: u64 = if total_len <= 1 {
        0u64
    } else {
        (63usize - (total_len as u64).leading_zeros()) as u64
    };
    let denom: u64 = lg + 4u64;
    let w64: u64 = raw_cost.saturating_mul(256u64) / denom;
    if w64 > WEIGHT_MAX {
        return WEIGHT_MAX;
    }
    if w64 == 0 {
        return 1u64;
    }
    return w64;
}

@always_inline
const fn is_phys_free_span(pool: &Vector<Segment>, fixed_r: Range, segs: &Vector<PhysSeg>, start: u32, end: u32) bool {
    if fixed_r.len > 0 {
        let mut lo: u32 = 0;
        let mut hi: u32 = fixed_r.len;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if pool[(fixed_r.off + mid) as usize].end <= start {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        if lo < fixed_r.len && pool[(fixed_r.off + lo) as usize].start < end {
            return false;
        }
    }
    let np = segs.len();
    if np > 0 && segs[np - 1].end > start && segs[0].start < end {
        let ip = phys_lower_bound(segs, start);
        if ip < np && segs[ip].start < end {
            return false;
        }
    }
    return true;
}

pub(module) const fn is_phys_free_for(
    pool: &Vector<Segment>,
    fixed_ranges: &Vector<Range>,
    phys_segs: &Vector<Vector<PhysSeg>>,
    v: DynVreg,
    p: u8,
) bool {
    if ranges_overlap(pool, v.range, fixed_ranges[p as usize]) {
        return false;
    }
    return !phys_has_assigned_conflict(pool, &phys_segs[p as usize], v.range, v.min_pos, v.max_pos);
}

pub(module) const fn range_has_free_reg(
    pool: &Vector<Segment>,
    fixed_ranges: &Vector<Range>,
    phys_segs: &Vector<Vector<PhysSeg>>,
    r: Range,
    allowed: u64,
) bool {
    if r.len == 0 {
        return false;
    }
    let min_pos = pool[r.off as usize].start;
    let max_pos = pool[(r.off + r.len - 1) as usize].end;
    let mut m = allowed & PHYS_MASK;
    while m != 0 {
        let p = m.trailing_zeros();
        m &= m - 1;
        if ranges_overlap(pool, r, fixed_ranges[p]) {
            continue;
        }
        if !phys_has_assigned_conflict(pool, &phys_segs[p], r, min_pos, max_pos) {
            return true;
        }
    }
    return false;
}

pub(module) fn range_can_allocate(
    pool: &Vector<Segment>,
    fixed_ranges: &Vector<Range>,
    phys_segs: &Vector<Vector<PhysSeg>>,
    vregs: &Vector<DynVreg>,
    r: Range,
    v_weight: u64,
    allowed: u64,
    confs: &mut Vector<u32>,
) bool {
    if r.len == 0 {
        return false;
    }
    let min_pos = pool[r.off as usize].start;
    let max_pos = pool[(r.off + r.len - 1) as usize].end;
    let mut m = allowed & PHYS_MASK;
    while m != 0 {
        let p = m.trailing_zeros();
        m &= m - 1;
        if ranges_overlap(pool, r, fixed_ranges[p]) {
            continue;
        }
        if !phys_has_assigned_conflict(pool, &phys_segs[p], r, min_pos, max_pos) {
            return true;
        }
        phys_collect_conflicts(pool, &phys_segs[p], r, min_pos, max_pos, confs);
        let mut ok = confs.len() > 0;
        for k in 0..confs.len() {
            let cv = vregs[confs[k] as usize];
            if cv.is_split_local || cv.evict_count >= 2 || cv.weight >= v_weight {
                ok = false;
                break;
            }
        }
        if ok {
            return true;
        }
    }
    return false;
}

pub(module) fn try_evict(
    pool: &Vector<Segment>,
    fixed_ranges: &Vector<Range>,
    phys_segs: &mut Vector<Vector<PhysSeg>>,
    vregs: &mut Vector<DynVreg>,
    heap: &mut Vector<HeapItem>,
    vid: u32,
    evict_mask: u64,
    confs: &mut Vector<u32>,
    best_confs: &mut Vector<u32>,
    evictions: &mut u32,
) u8 {
    let v = vregs[vid as usize];
    let mut best_p: u8 = PHYS_NONE;
    let mut best_max_w: u64 = WEIGHT_LOCAL;
    let mut best_cnt: usize = 0xFFFFFFFF;
    best_confs.truncate(0);

    let mut m = evict_mask & PHYS_MASK;
    while m != 0 {
        let p = m.trailing_zeros() as u8;
        m &= m - 1;
        if ranges_overlap(pool, v.range, fixed_ranges[p as usize]) {
            continue;
        }
        phys_collect_conflicts(pool, &phys_segs[p as usize], v.range, v.min_pos, v.max_pos, confs);
        if confs.len() == 0 {
            return p;
        }
        let mut ok = true;
        let mut max_w: u64 = 0;
        for k in 0..confs.len() {
            let cid = confs[k];
            let cv = vregs[cid as usize];
            if cv.is_split_local {
                ok = false;
                break;
            }
            if !v.is_split_local {
                if cv.evict_count >= 2 || cv.weight >= v.weight {
                    ok = false;
                    break;
                }
            }
            if cv.weight > max_w {
                max_w = cv.weight;
            }
        }
        if !ok {
            continue;
        }
        let better = if best_p == PHYS_NONE {
            true
        } else if max_w != best_max_w {
            max_w < best_max_w
        } else if confs.len() != best_cnt {
            confs.len() < best_cnt
        } else {
            p < best_p
        };
        if better {
            best_p = p;
            best_max_w = max_w;
            best_cnt = confs.len();
            best_confs.truncate(0);
            for k in 0..confs.len() {
                best_confs.push(confs[k]);
            }
        }
    }

    if best_p == PHYS_NONE {
        return PHYS_NONE;
    }

    for k in 0..best_confs.len() {
        let cid = best_confs[k];
        phys_remove(phys_segs, best_p, cid);
        vregs[cid as usize].assigned_phys = PHYS_NONE;
        if vregs[cid as usize].evict_count < 255 {
            vregs[cid as usize].evict_count += 1;
        }
        heap_push(heap, vregs, cid);
        *evictions += 1;
    }
    return best_p;
}

@noinline
pub(module) fn build_split_cfg(
    f: &RaFunc,
    blocks: &Vector<RaBlock>,
    pred_at: &mut Vector<u32>,
    preds: &mut Vector<u32>,
    has_jtbl_pred: &mut Vector<bool>,
    loop_in: &mut Vector<bool>,
    pcnt: &mut Vector<u32>,
    pcur: &mut Vector<u32>,
) {
    let nb = blocks.len();
    pred_at.truncate(0);
    preds.truncate(0);
    pcnt.assign_fill(nb, 0u32);
    has_jtbl_pred.assign_fill(nb, false);
    loop_in.assign_fill(nb, false);
    let has_extra = f.extra_succ_off.len() == nb && f.extra_succ_len.len() == nb;
    for b in 0..nb {
        let blk = blocks[b];
        if blk.succ0 != NO_REG && blk.succ0 as usize < nb {
            pcnt[blk.succ0 as usize] += 1;
        }
        if blk.succ1 != NO_REG && blk.succ1 as usize < nb && blk.succ1 != blk.succ0 {
            pcnt[blk.succ1 as usize] += 1;
        }
        if has_extra {
            let eo = f.extra_succ_off[b] as usize;
            let el = f.extra_succ_len[b] as usize;
            for k in eo..eo + el {
                let s = f.extra_succs[k];
                if s != NO_REG && s as usize < nb {
                    has_jtbl_pred[s as usize] = true;
                    pcnt[s as usize] += 1;
                }
            }
        }
    }
    pred_at.reserve(nb + 1);
    let mut acc: u32 = 0;
    for b in 0..nb {
        pred_at.push(acc);
        acc += pcnt[b];
    }
    pred_at.push(acc);
    preds.assign_fill(acc as usize, 0u32);
    pcur.truncate(0);
    pcur.reserve(nb);
    for b in 0..nb {
        pcur.push(pred_at[b]);
    }
    for b in 0..nb {
        let blk = blocks[b];
        if blk.succ0 != NO_REG && blk.succ0 as usize < nb {
            let s = blk.succ0 as usize;
            preds[pcur[s] as usize] = b as u32;
            pcur[s] += 1;
        }
        if blk.succ1 != NO_REG && blk.succ1 as usize < nb && blk.succ1 != blk.succ0 {
            let s = blk.succ1 as usize;
            preds[pcur[s] as usize] = b as u32;
            pcur[s] += 1;
        }
        if has_extra {
            let eo = f.extra_succ_off[b] as usize;
            let el = f.extra_succ_len[b] as usize;
            for k in eo..eo + el {
                let s = f.extra_succs[k];
                if s != NO_REG && s as usize < nb {
                    preds[pcur[s as usize] as usize] = b as u32;
                    pcur[s as usize] += 1;
                }
            }
        }
    }
}

// Post-allocation spill cleanup: first tries up to 3 rounds of promoting spilled virtual regs back
// into already-used CSRs or free caller-saved regs (reclaiming local reload/store children and
// pending memory folds), then colors remaining non-interfering virtual spills onto stack slots
// (FP/vector slots first at 16/32/64B alignment, then 8B GP slots) and fills `out.slot_off`.
@noinline
pub(module) fn promote_and_color_spills(
    f: &RaFunc,
    cfg: &RaConfig,
    out: &mut RaResult,
    vregs: &mut Vector<DynVreg>,
    seg_pool: &Vector<Segment>,
    occs: &mut Vector<Occ>,
    reg_ranges: &Vector<Range>,
    phys_segs: &mut Vector<Vector<PhysSeg>>,
    vspill_range: &mut Vector<Range>,
    vspill_fp: &Vector<bool>,
    pending_folds: &mut Vector<PendingFold>,
    confs: &mut Vector<u32>,
    has_no_csr: bool,
    has_no_upper: bool,
    used_csr: u64,
    vspill_color: &mut Vector<u32>,
    sid_owner: &mut Vector<u32>,
    sid_nonlocal: &mut Vector<u32>,
    sid_child_head: &mut Vector<u32>,
    sid_fold_cnt: &mut Vector<u32>,
    child_next: &mut Vector<u32>,
    promo_cands: &mut Vector<u64>,
    fp_order: &mut Vector<SpillOrder>,
    gp_order: &mut Vector<SpillOrder>,
    color_members: &mut Vector<Vector<u32>>,
) {
    let nv = f.nvregs as usize;
    let n_vspills = vspill_range.len();
    sid_owner.assign_fill(n_vspills, NO_REG);
    sid_nonlocal.assign_fill(n_vspills, 0u32);
    sid_child_head.assign_fill(n_vspills, NO_REG);
    sid_fold_cnt.assign_fill(n_vspills, 0u32);
    let n_all_v = vregs.len();
    child_next.assign_fill(n_all_v, NO_REG);
    for vid in 0..n_all_v {
        let v = vregs[vid];
        if v.vspill_id == NO_REG || v.vspill_id as usize >= n_vspills {
            continue;
        }
        let sid = v.vspill_id as usize;
        if v.is_split_local {
            child_next[vid] = sid_child_head[sid];
            sid_child_head[sid] = vid as u32;
        } else {
            sid_nonlocal[sid] += 1;
            sid_owner[sid] = vid as u32;
        }
    }
    for fi in 0..pending_folds.len() {
        let sid = pending_folds[fi].vspill;
        if sid != NO_REG && sid as usize < n_vspills {
            sid_fold_cnt[sid as usize] += 1;
        }
    }
    // Phase 1: rank spilled single-owner vregs by descending spill cost and attempt free-reg promotion.
    promo_cands.truncate(0);
    for sid in 0..n_vspills {
        if sid_nonlocal[sid] != 1 {
            continue;
        }
        let vid = sid_owner[sid];
        let v = vregs[vid as usize];
        if !v.spilled || v.assigned_phys != PHYS_NONE || v.range.len == 0 || v.extra_stores_lo < v.extra_stores_hi || v.extra_reloads_lo < v.extra_reloads_hi {
            continue;
        }
        let rc32: u64 = if v.raw_cost > 0xFFFFFFFFu64 {
            0xFFFFFFFFu64
        } else {
            v.raw_cost
        };
        promo_cands.push(0xFFFFFFFFu64 - rc32 << 32 | vid as u64);
    }
    if promo_cands.len() > 1 {
        promo_cands.sort();
    }
    let zero_hints: [u16; 64] = [0; 64];
    for _round in 0..3usize {
        let mut round_promoted = false;
        for pi in 0..promo_cands.len() {
            let vid = (promo_cands[pi] & 0xFFFFFFFFu64) as u32;
            let v = vregs[vid as usize];
            if !v.spilled || v.assigned_phys != PHYS_NONE || v.vspill_id == NO_REG {
                continue;
            }
            let sid = v.vspill_id;
            let no_csr = has_no_csr && v.orig_vreg as usize < nv && f.vreg_no_csr[v.orig_vreg as usize];
            let no_upper = has_no_upper && v.is_fp && v.orig_vreg as usize < nv && f.vreg_no_upper[v.orig_vreg as usize];
            let (_, caller, callee) = vreg_pools(cfg, v.is_fp, no_csr, no_upper);
            let allowed = caller | callee & used_csr;
            let mut chosen: u8 = PHYS_NONE;
            let mut pref_regs: [u8; 8] = [PHYS_NONE; 8];
            let n_prefs = collect_pref_regs(vregs, v, &zero_hints, &mut pref_regs);
            for hi in 0..n_prefs {
                let p = pref_regs[hi];
                if p >= VREG_BASE as u8 || (allowed >> p & 1u64) == 0 {
                    continue;
                }
                if can_promote_phys(seg_pool, reg_ranges, phys_segs, vregs, v, sid, p, confs) {
                    chosen = p;
                    break;
                }
            }
            if chosen == PHYS_NONE {
                let pass_masks: [u64; 2] = [caller, callee & used_csr];
                for pm_i in 0..2usize {
                    let mut m = pass_masks[pm_i];
                    while m != 0 {
                        let p = m.trailing_zeros() as u8;
                        m &= m - 1;
                        if can_promote_phys(seg_pool, reg_ranges, phys_segs, vregs, v, sid, p, confs) {
                            chosen = p;
                            break;
                        }
                    }
                    if chosen != PHYS_NONE {
                        break;
                    }
                }
            }
            if chosen == PHYS_NONE {
                continue;
            }
            vregs[vid as usize].occ_head = NO_REG;
            let mut ch = sid_child_head[sid as usize];
            while ch != NO_REG {
                let next_ch = child_next[ch as usize];
                let cp = vregs[ch as usize].assigned_phys;
                if cp < VREG_BASE as u8 {
                    phys_remove(phys_segs, cp, ch);
                }
                let mut cur_o = vregs[ch as usize].occ_head;
                while cur_o != NO_REG {
                    let next_o = occs[cur_o as usize].next;
                    occs[cur_o as usize].next = vregs[vid as usize].occ_head;
                    vregs[vid as usize].occ_head = cur_o;
                    cur_o = next_o;
                }
                vregs[ch as usize].assigned_phys = PHYS_NONE;
                vregs[ch as usize].spilled = true;
                vregs[ch as usize].vspill_id = NO_REG;
                vregs[ch as usize].occ_head = NO_REG;
                vregs[ch as usize].local_edit_kind = 0;
                ch = next_ch;
            }
            if sid_fold_cnt[sid as usize] > 0 {
                for fi in 0..pending_folds.len() {
                    if pending_folds[fi].vspill == sid {
                        let oid = pending_folds[fi].occ_id;
                        occs[oid as usize].next = vregs[vid as usize].occ_head;
                        vregs[vid as usize].occ_head = oid;
                        pending_folds[fi].vspill = NO_REG;
                        if out.folded > 0 {
                            out.folded -= 1;
                        }
                    }
                }
            }
            vregs[vid as usize].spilled = false;
            vregs[vid as usize].vspill_id = NO_REG;
            vregs[vid as usize].split_store_inst = NO_REG;
            vregs[vid as usize].split_reload_inst = NO_REG;
            vspill_range[sid as usize] = Range { off: 0, len: 0 };
            if out.spills > 0 {
                out.spills -= 1;
            }
            phys_assign(seg_pool, phys_segs, vregs, vid, chosen);
            round_promoted = true;
        }
        if !round_promoted {
            break;
        }
    }

    // Phase 2: sort active spill intervals and color FP/vector slots separately from GP slots.
    vspill_color.assign_fill(n_vspills, 0u32);
    fp_order.truncate(0);
    gp_order.truncate(0);
    for s in 0..n_vspills {
        let r = vspill_range[s];
        if r.len == 0 {
            continue;
        }
        let st = seg_pool[r.off as usize].start;
        let en = seg_pool[(r.off + r.len - 1) as usize].end;
        let so = SpillOrder { vspill: s as u32, start: st, end: en };
        if vspill_fp[s] {
            fp_order.push(so);
        } else {
            gp_order.push(so);
        }
    }
    fp_order.sort_by(
        |a: &SpillOrder, b: &SpillOrder| if spill_order_lt(*a, *b) {
            -1
        } else if spill_order_lt(*b, *a) {
            1
        } else {
            0
        },
    );
    gp_order.sort_by(
        |a: &SpillOrder, b: &SpillOrder| if spill_order_lt(*a, *b) {
            -1
        } else if spill_order_lt(*b, *a) {
            1
        } else {
            0
        },
    );

    let mut n_colors: usize = 0;
    color_spill_group(fp_order, seg_pool, vspill_range, 0, color_members, &mut n_colors, vspill_color);
    let n_fp_colors = n_colors;
    color_spill_group(gp_order, seg_pool, vspill_range, n_fp_colors, color_members, &mut n_colors, vspill_color);

    let total_slots = n_colors;
    out.num_slots = total_slots as u32;
    let mut cur_off: u32 = 0;
    let has_vsz = f.vreg_size.len() == f.nvregs as usize;
    for c in 0..total_slots {
        let mut sz: u8 = if c < n_fp_colors {
            if has_vsz {
                0
            } else {
                16
            }
        } else {
            8
        };
        if has_vsz && c < n_fp_colors {
            for m in 0..color_members[c].len() {
                let s = color_members[c][m] as usize;
                let ow = sid_owner[s];
                let orig = if ow as usize < vregs.len() {
                    vregs[ow as usize].orig_vreg
                } else {
                    ow
                };
                if orig < f.nvregs && f.vreg_size[orig as usize] > sz {
                    sz = f.vreg_size[orig as usize];
                }
            }
            if sz == 0 {
                sz = 16;
            }
        }
        let align = sz as u32;
        cur_off = cur_off + align - 1 & ~(align - 1);
        out.slot_size.push(sz);
        out.slot_off.push(cur_off);
        cur_off += align;
    }
    out.spill_bytes = cur_off;
}

@noinline
pub(module) fn enforce_tied_ops(
    f: &RaFunc,
    cfg: &RaConfig,
    out: &mut RaResult,
    is_deleted_copy: &Vector<bool>,
    seg_pool: &Vector<Segment>,
    reg_ranges: &Vector<Range>,
    phys_segs: &Vector<Vector<PhysSeg>>,
    used_csr: &mut u64,
) bool {
    let ni = f.insts.len();
    for i in 0..ni {
        let inst = f.insts[i];
        if (inst.fl & RAF_DEAD) != 0 || is_deleted_copy[i] {
            continue;
        }
        if (inst.fl & RAF_TIED) == 0 || inst.nwr < 1 || inst.nrd < 1 {
            continue;
        }
        let dst_p = out.inst_wr[i][0];
        let src0_p = out.inst_rd[i][0];
        if dst_p >= VREG_BASE as u8 || src0_p >= VREG_BASE as u8 {
            return false;
        }
        if dst_p == src0_p {
            continue;
        }
        let fp_base = cfg_fp_base(cfg);
        let is_fp = dst_p >= fp_base;
        let mut collides = false;
        for m in 1..inst.nrd as usize {
            if out.inst_rd[i][m] == dst_p {
                collides = true;
                break;
            }
        }
        if collides {
            let nv = f.nvregs as usize;
            let mut no_upper_t = is_fp && fp_base == 16 && f.vreg_no_upper.len() == nv && (inst.wr[0] >= VREG_BASE && inst.wr[0] != NO_REG && f.vreg_no_upper[(inst.wr[0] - VREG_BASE) as usize] || inst.rd[0] >= VREG_BASE && inst.rd[0] != NO_REG && f.vreg_no_upper[(inst.rd[0] - VREG_BASE) as usize]);
            let mut no_csr_t = f.vreg_no_csr.len() == nv && inst.wr[0] >= VREG_BASE && inst.wr[0] != NO_REG && f.vreg_no_csr[(inst.wr[0] - VREG_BASE) as usize];
            for m in 1..inst.nrd as usize {
                if out.inst_rd[i][m] == dst_p && inst.rd[m] >= VREG_BASE && inst.rd[m] != NO_REG {
                    let vm = (inst.rd[m] - VREG_BASE) as usize;
                    if is_fp && fp_base == 16 && f.vreg_no_upper.len() == nv && f.vreg_no_upper[vm] {
                        no_upper_t = true;
                    }
                    if f.vreg_no_csr.len() == nv && f.vreg_no_csr[vm] {
                        no_csr_t = true;
                    }
                }
            }
            let pool = if is_fp {
                if no_upper_t {
                    cfg.fp_alloc & ~0xFFFF00000000u64
                } else {
                    cfg.fp_alloc
                }
            } else {
                cfg.gp_alloc
            } & PHYS_MASK;
            let caller = if is_fp {
                cfg.fp_caller
            } else {
                cfg.gp_caller
            } & pool;
            let callee = if no_csr_t {
                0u64
            } else if is_fp {
                cfg.fp_callee & pool
            } else {
                cfg.gp_callee & pool
            };
            let mut busy_mask: u64 = 0;
            for k in 0..inst.nrd as usize {
                if out.inst_rd[i][k] < VREG_BASE as u8 {
                    busy_mask |= 1u64 << out.inst_rd[i][k];
                }
            }
            for k in 0..inst.nwr as usize {
                if out.inst_wr[i][k] < VREG_BASE as u8 {
                    busy_mask |= 1u64 << out.inst_wr[i][k];
                }
            }
            let slot_use: u32 = i as u32 * 2;
            let mut scav: u8 = PHYS_NONE;
            let order: [u64; 3] = [caller, callee & *used_csr, callee & ~*used_csr];
            for oi in 0..3 {
                let mut m = order[oi] & ~busy_mask;
                while m != 0 {
                    let p = m.trailing_zeros() as u8;
                    m &= m - 1;
                    if !range_contains_slot(seg_pool, reg_ranges[p as usize], slot_use) && !phys_contains_slot(
                        &phys_segs[p as usize],
                        slot_use,
                    ) {
                        scav = p;
                        break;
                    }
                }
                if scav != PHYS_NONE {
                    break;
                }
            }
            if scav == PHYS_NONE {
                return false;
            }
            if (callee >> scav & 1u64) != 0 {
                *used_csr |= 1u64 << scav;
            }
            out.edits.push(
                RaEdit {
                    inst: i as u32,
                    kind: EDIT_COPY,
                    op_idx: 4,
                    phys: scav,
                    phys2: dst_p,
                    is_fp: is_fp,
                    slot: 0,
                    vreg: NO_REG,
                },
            );
            for m in 1..inst.nrd as usize {
                if out.inst_rd[i][m] == dst_p {
                    out.inst_rd[i][m] = scav;
                }
            }
        }
        out.edits.push(
            RaEdit {
                inst: i as u32,
                kind: EDIT_COPY,
                op_idx: 5,
                phys: dst_p,
                phys2: src0_p,
                is_fp: is_fp,
                slot: 0,
                vreg: NO_REG,
            },
        );
        out.inst_rd[i][0] = dst_p;
    }
    return true;
}

pub(module) const fn split_read_end(f: &RaFunc, occs: &Vector<Occ>, tmp_occ_ids: &Vector<u32>, inst_i: u32) u32 {
    let fl = f.insts[inst_i as usize].fl;
    if (fl & RAF_EARLY_CLOB) != 0 {
        return inst_i * 2 + 2;
    }
    if (fl & RAF_TIED) != 0 {
        for oi in 0..tmp_occ_ids.len() {
            let o = occs[tmp_occ_ids[oi] as usize];
            if !o.is_wr && o.inst == inst_i && o.op_idx >= 1 {
                return inst_i * 2 + 2;
            }
        }
    }
    return inst_i * 2 + 1;
}

// Reusable BFS/dominance scratch workspace for `try_prefix_split`, avoiding per-split allocations.
pub(module) struct PrefixScratch {
    pub(module) pref_in: Vector<bool>, // block reached by candidate single-entry prefix region
    pub(module) pref_leaf: Vector<bool>, // block where physical reg runs free only up to its last use
    pub(module) pref_keep: Vector<bool>, // trimmed prefix blocks on paths to at least one use
    pub(module) pref_blk_uses: Vector<u32>, // read count of candidate vreg per block
    pub(module) pref_blk_max_u: Vector<u32>, // last reading inst index per block
    pub(module) pref_order: Vector<u32>, // BFS traversal order of `pref_in` blocks (capped at 128)
    pub(module) pref_segs: Vector<Segment>,
    pub(module) best_pref_blks: Vector<u32>,
    pub(module) best_pref_segs: Vector<Segment>,
}

pub(module) fn new_prefix_scratch() PrefixScratch {
    return PrefixScratch {
        pref_in: Vector::<bool>::new(),
        pref_leaf: Vector::<bool>::new(),
        pref_keep: Vector::<bool>::new(),
        pref_blk_uses: Vector::<u32>::new(),
        pref_blk_max_u: Vector::<u32>::new(),
        pref_order: Vector::<u32>::new(),
        pref_segs: Vector::<Segment>::new(),
        best_pref_blks: Vector::<u32>::new(),
        best_pref_segs: Vector::<Segment>::new(),
    };
}

// Split out the highest-scoring CFG prefix region rooted at `def_blk` where one register in
// `pre_pool` is continuously free (requiring every predecessor of each included block to lie in
// the region so no edge copies are needed). Immediately assigns the prefix child to `best_p` and
// returns `(did_split, all_uses_covered)`.
@noinline
pub(module) fn try_prefix_split(
    f: &RaFunc,
    blocks: &Vector<RaBlock>,
    inst_blk: &Vector<u32>,
    pred_at: &Vector<u32>,
    preds: &Vector<u32>,
    has_jtbl_pred: &Vector<bool>,
    reg_ranges: &Vector<Range>,
    tmp_occ_ids: &Vector<u32>,
    tmp_insts: &mut Vector<u32>,
    occs: &mut Vector<Occ>,
    seg_pool: &mut Vector<Segment>,
    phys_segs: &mut Vector<Vector<PhysSeg>>,
    vregs: &mut Vector<DynVreg>,
    vspill_range: &mut Vector<Range>,
    vspill_fp: &mut Vector<bool>,
    ps: &mut PrefixScratch,
    vid: u32,
    def_i: u32,
    def_blk: u32,
    n_uses: u32,
    pre_pool: u64,
    out: &mut RaResult,
) (bool, bool) {
    let nb = blocks.len();
    let v = vregs[vid as usize];
    let dblk = blocks[def_blk as usize];
    if pre_pool == 0 || dblk.hi <= def_i {
        return (false, false);
    }
    for oi in 0..tmp_occ_ids.len() {
        let o = occs[tmp_occ_ids[oi] as usize];
        if !o.is_wr && inst_blk[o.inst as usize] == def_blk && o.inst <= def_i {
            return (false, false);
        }
    }
    if ps.pref_in.len() < nb {
        ps.pref_in.resize_default(nb);
        ps.pref_leaf.resize_default(nb);
        ps.pref_keep.resize_default(nb);
        ps.pref_blk_uses.resize_default(nb);
        ps.pref_blk_max_u.resize_default(nb);
    }
    tmp_insts.truncate(0);
    for oi in 0..tmp_occ_ids.len() {
        let o = occs[tmp_occ_ids[oi] as usize];
        if !o.is_wr {
            let ub = inst_blk[o.inst as usize] as usize;
            if ps.pref_blk_uses[ub] == 0 {
                tmp_insts.push(ub as u32);
                ps.pref_blk_max_u[ub] = o.inst;
            } else if o.inst > ps.pref_blk_max_u[ub] {
                ps.pref_blk_max_u[ub] = o.inst;
            }
            ps.pref_blk_uses[ub] += 1;
        }
    }

    let mut best_p: u8 = PHYS_NONE;
    let mut best_pscore: u64 = 0;
    let mut best_phint: bool = false;
    let mut best_puses: u32 = 0;
    ps.best_pref_blks.truncate(0);
    ps.best_pref_segs.truncate(0);

    // Phase 1: for each candidate register in `pre_pool`, grow a closed-predecessor BFS prefix and score kept uses.
    let mut pm = pre_pool & PHYS_MASK;
    while pm != 0 {
        let p = pm.trailing_zeros() as u8;
        pm &= pm - 1;
        if !is_phys_free_span(seg_pool, reg_ranges[p as usize], &phys_segs[p as usize], def_i * 2 + 1, dblk.hi * 2) {
            continue;
        }
        ps.pref_order.truncate(0);
        ps.pref_in[def_blk as usize] = true;
        ps.pref_order.push(def_blk);
        let mut qi: usize = 0;
        while qi < ps.pref_order.len() && ps.pref_order.len() < 128 {
            let u = ps.pref_order[qi] as usize;
            qi += 1;
            if ps.pref_leaf[u] {
                continue;
            }
            let succs: [u32; 2] = [blocks[u].succ0, blocks[u].succ1];
            for si in 0..2usize {
                let sc = succs[si];
                if sc == NO_REG || sc == def_blk || ps.pref_order.len() >= 128 {
                    continue;
                }
                let scu = sc as usize;
                if ps.pref_in[scu] || has_jtbl_pred[scu] || blocks[scu].hi <= blocks[scu].lo {
                    continue;
                }
                if blocks[scu].succ0 == def_blk || blocks[scu].succ1 == def_blk {
                    continue;
                }
                if !range_contains_slot(seg_pool, v.range, blocks[scu].lo * 2) {
                    continue;
                }
                let plo = pred_at[scu] as usize;
                let phi = pred_at[scu + 1] as usize;
                if plo == phi {
                    continue;
                }
                let mut all_preds_in = true;
                for pi in plo..phi {
                    let pr = preds[pi] as usize;
                    if !ps.pref_in[pr] || ps.pref_leaf[pr] {
                        all_preds_in = false;
                        break;
                    }
                }
                if !all_preds_in {
                    continue;
                }
                let sc_lo = blocks[scu].lo * 2;
                let sc_hi = blocks[scu].hi * 2;
                if is_phys_free_span(seg_pool, reg_ranges[p as usize], &phys_segs[p as usize], sc_lo, sc_hi) {
                    ps.pref_in[scu] = true;
                    ps.pref_order.push(sc);
                } else if ps.pref_blk_uses[scu] > 0 {
                    let lu_end = split_read_end(f, occs, tmp_occ_ids, ps.pref_blk_max_u[scu]);
                    if lu_end > sc_lo && is_phys_free_span(
                        seg_pool,
                        reg_ranges[p as usize],
                        &phys_segs[p as usize],
                        sc_lo,
                        lu_end,
                    ) {
                        ps.pref_in[scu] = true;
                        ps.pref_leaf[scu] = true;
                        ps.pref_order.push(sc);
                    }
                }
            }
        }

        let mut other_uses: u32 = 0;
        let mut tot_uses: u32 = 0;
        let mut pscore: u64 = 0;
        let mut ti = ps.pref_order.len();
        while ti > 0 {
            ti -= 1;
            let u = ps.pref_order[ti] as usize;
            let mut keep = ps.pref_blk_uses[u] > 0 || u as u32 == def_blk;
            if !keep && !ps.pref_leaf[u] {
                let s0 = blocks[u].succ0;
                let s1 = blocks[u].succ1;
                if s0 != NO_REG && ps.pref_keep[s0 as usize] || s1 != NO_REG && ps.pref_keep[s1 as usize] {
                    keep = true;
                }
            }
            ps.pref_keep[u] = keep;
            if keep && ps.pref_blk_uses[u] > 0 {
                let uc = ps.pref_blk_uses[u];
                tot_uses += uc;
                if u as u32 != def_blk {
                    other_uses += uc;
                }
                let blk = blocks[u];
                let fq: u64 = if blk.freq > 0 {
                    blk.freq
                } else {
                    1u64
                };
                pscore = pscore.saturating_add(
                    fq.saturating_mul((1u64 + 8u64 * blk.loop_depth as u64).saturating_mul(uc)),
                );
            }
        }

        if other_uses > 0 {
            let mut is_hint = false;
            for hi in 0..4usize {
                if v.hint_reg[hi] == p && v.hint_w[hi] > 0 {
                    is_hint = true;
                    break;
                }
            }
            if pscore > best_pscore || pscore == best_pscore && is_hint && !best_phint {
                ps.pref_segs.truncate(0);
                for pi in 0..ps.pref_order.len() {
                    let u = ps.pref_order[pi] as usize;
                    if !ps.pref_keep[u] {
                        continue;
                    }
                    let s0 = blocks[u].succ0;
                    let s1 = blocks[u].succ1;
                    let has_kept_succ = !ps.pref_leaf[u] && (s0 != NO_REG && ps.pref_keep[s0 as usize] || s1 != NO_REG && ps.pref_keep[s1 as usize]);
                    let slo = if u as u32 == def_blk {
                        def_i * 2 + 1
                    } else {
                        blocks[u].lo * 2
                    };
                    let shi = if has_kept_succ {
                        blocks[u].hi * 2
                    } else {
                        split_read_end(f, occs, tmp_occ_ids, ps.pref_blk_max_u[u])
                    };
                    if shi > slo {
                        ps.pref_segs.push(Segment { start: slo, end: shi });
                    }
                }
                if ps.pref_segs.len() > 0 {
                    best_p = p;
                    best_pscore = pscore;
                    best_phint = is_hint;
                    best_puses = tot_uses;
                    ps.best_pref_blks.truncate(0);
                    for pi in 0..ps.pref_order.len() {
                        let u = ps.pref_order[pi];
                        if ps.pref_keep[u as usize] {
                            ps.best_pref_blks.push(u);
                        }
                    }
                    ps.best_pref_segs.truncate(0);
                    for si in 0..ps.pref_segs.len() {
                        ps.best_pref_segs.push(ps.pref_segs[si]);
                    }
                }
            }
        }

        for pi in 0..ps.pref_order.len() {
            let u = ps.pref_order[pi] as usize;
            ps.pref_in[u] = false;
            ps.pref_leaf[u] = false;
            ps.pref_keep[u] = false;
        }
    }

    for bi in 0..tmp_insts.len() {
        let u = tmp_insts[bi] as usize;
        ps.pref_blk_uses[u] = 0;
        ps.pref_blk_max_u[u] = 0;
    }

    // Phase 2: materialize the winning prefix `DynVreg`, assign `best_p`, and partition occurrences.
    if best_p == PHYS_NONE || ps.best_pref_segs.len() == 0 {
        return (false, false);
    }
    let seg_save = seg_pool.len();
    for si in 0..ps.best_pref_segs.len() {
        seg_pool.push(ps.best_pref_segs[si]);
    }
    let raw_r = Range { off: seg_save as u32, len: ps.best_pref_segs.len() as u32 };
    let nlen = sort_and_coalesce_range(seg_pool, raw_r);
    let pre_r = Range { off: seg_save as u32, len: nlen };
    let mut v_pre = empty_dyn_vreg();
    v_pre.is_fp = v.is_fp;
    v_pre.split_count = 3;
    v_pre.orig_vreg = v.orig_vreg;
    v_pre.def_inst = def_i;
    v_pre.range = pre_r;
    v_pre.min_pos = seg_pool[seg_save].start;
    v_pre.max_pos = seg_pool[seg_save + nlen as usize - 1].end;
    v_pre.raw_cost = best_pscore;
    v_pre.weight = compute_weight(best_pscore, range_total_len(seg_pool, pre_r));
    v_pre.hint_reg = v.hint_reg;
    v_pre.hint_w = v.hint_w;
    v_pre.copy_partner = v.copy_partner;
    v_pre.copy_w = v.copy_w;

    if !is_phys_free_for(seg_pool, reg_ranges, phys_segs, v_pre, best_p) {
        seg_pool.truncate(seg_save);
        return (false, false);
    }
    for bi in 0..ps.best_pref_blks.len() {
        ps.pref_keep[ps.best_pref_blks[bi] as usize] = true;
    }
    let all_covered = best_puses == n_uses && v.vspill_id == NO_REG;
    let vspill = if all_covered {
        NO_REG
    } else if v.vspill_id != NO_REG {
        v.vspill_id
    } else {
        let sid = vspill_range.len() as u32;
        vspill_range.push(v.range);
        vspill_fp.push(v.is_fp);
        out.spills += 1;
        sid
    };
    v_pre.vspill_id = vspill;
    if !all_covered {
        v_pre.split_store_inst = def_i;
        vregs[vid as usize].is_remat = false;
    }
    let mut rest_head: u32 = NO_REG;
    for oi in 0..tmp_occ_ids.len() {
        let oid = tmp_occ_ids[oi];
        let o = occs[oid as usize];
        let in_pre = o.is_wr || ps.pref_keep[inst_blk[o.inst as usize] as usize];
        if in_pre {
            occs[oid as usize].next = v_pre.occ_head;
            v_pre.occ_head = oid;
        } else {
            occs[oid as usize].next = rest_head;
            rest_head = oid;
        }
    }
    for bi in 0..ps.best_pref_blks.len() {
        ps.pref_keep[ps.best_pref_blks[bi] as usize] = false;
    }
    let pre_id = vregs.len() as u32;
    vregs.push(v_pre);
    phys_assign(seg_pool, phys_segs, vregs, pre_id, best_p);
    out.splits += 1;
    if all_covered {
        vregs[vid as usize].spilled = true;
        vregs[vid as usize].occ_head = NO_REG;
        return (true, true);
    }
    vregs[vid as usize].vspill_id = vspill;
    vregs[vid as usize].occ_head = rest_head;
    return (true, false);
}
