// Instruction-granular Greedy Register Allocator (`codegen::greedy_ra`).
// Shared target-parameterized RA operating on a flat pre-RA MIR with exact instruction-index
// live intervals, copy coalescing, active eviction, mid-block/loop live-range splitting,
// rematerialization, spill-to-memory folding, local scratch scavenging, and spill-slot coloring.

pub(package) const NO_REG: u32 = 0xFFFFFFFF;
pub(package) const VREG_BASE: u32 = 48; // 0..15 GP phys, 16..47 FP phys, >= 48 virtual regs
pub(package) const PHYS_MASK: u64 = 0x0000FFFFFFFFFFFFu64;
pub(package) const PHYS_FOLDED: u8 = 0xFE; // operand folded directly to `[rsp + slot]`
pub(package) const PHYS_NONE: u8 = 0xFF;

// Per-instruction flags (`RaInst.fl`).
pub(package) const RAF_CALL: u16 = 1;
pub(package) const RAF_BRANCH: u16 = 2;
pub(package) const RAF_VOLATILE: u16 = 4;
pub(package) const RAF_FP: u16 = 8;
pub(package) const RAF_DEAD: u16 = 16;
pub(package) const RAF_TIED: u16 = 32; // two-address: wr[0] tied to rd[0]
pub(package) const RAF_COPY: u16 = 64; // pure mov wr[0], rd[0] (coalescable)
pub(package) const RAF_REMAT: u16 = 128; // pure rematerializable def (mov imm / lea / symaddr)
pub(package) const RAF_WFLAGS: u16 = 256;
pub(package) const RAF_RFLAGS: u16 = 512;
pub(package) const RAF_NO_COALESCE: u16 = 1024; // pure copy that must not coalesce across a shrink-wrap boundary
pub(package) const RAF_EARLY_CLOB: u16 = 2048; // all reads interfere with wr[0] and clob (early-clobber)

// Post-RA edit kinds (`RaEdit.kind`).
pub(package) const EDIT_NONE: u8 = 0;
pub(package) const EDIT_RELOAD: u8 = 1; // before inst: load `slot` into `phys`
pub(package) const EDIT_STORE: u8 = 2; // after inst: store `phys` into `slot`
pub(package) const EDIT_REMAT: u8 = 3; // before inst: rematerialize `vreg` into `phys`
pub(package) const EDIT_COPY: u8 = 4; // before inst: copy `phys2` -> `phys`
pub(package) const EDIT_FOLD_MEM: u8 = 5; // at inst: rewrite `rd[op_idx]` to `[rsp + slot]`
pub(package) const EDIT_DEL_COPY: u8 = 6; // delete coalesced copy `inst`
pub(package) const EDIT_STORE_BEFORE: u8 = 7; // before inst (before RELOAD/REMAT/COPY): store `phys` into `slot`

pub(package) struct RaInst {
    pub(package) rd: [u32; 4],
    pub(package) wr: [u32; 2],
    pub(package) nrd: u8,
    pub(package) nwr: u8,
    pub(package) fold_idx: i8, // -1 none, else 0..3 index into `rd` eligible for `[rsp+slot]` fold
    pub(package) fl: u16,
    pub(package) clob: u64, // physical register clobber mask (bit 0..15 GP, 16..31 FP)
    pub(package) fix_rd: u64, // additional fixed physical register reads (bits 0..31, e.g. ABI call args / ret)
    pub(package) fix_wr: u64, // additional fixed physical register writes (bits 0..31, e.g. ABI call rets)
}

extend RaInst as Copy {}

pub(package) struct RaBlock {
    pub(package) lo: u32,
    pub(package) hi: u32,
    pub(package) succ0: u32,
    pub(package) succ1: u32,
    pub(package) freq: u32,
    pub(package) loop_depth: u16,
    pub(package) flags: u16,
}

extend RaBlock as Copy {}

pub(package) struct RaFunc {
    pub(package) insts: Vector<RaInst>,
    pub(package) blocks: Vector<RaBlock>,
    pub(package) extra_succ_off: Vector<u32>,
    pub(package) extra_succ_len: Vector<u32>,
    pub(package) extra_succs: Vector<u32>,
    pub(package) nvregs: u32,
    pub(package) vreg_fp: Vector<bool>,
    pub(package) vreg_remat: Vector<bool>,
    pub(package) vreg_def: Vector<u32>, // defining inst index (NO_REG if multi-def / entry)
    pub(package) vreg_no_csr: Vector<bool>, // optional (len == 0 or nv): forbid callee-saved regs (shrink-wrap warm region)
    pub(package) vreg_no_upper: Vector<bool>, // optional (len == 0 or nv): forbid upper AVX-512 xmm16..31 (non-EVEX ops)
    pub(package) vreg_size: Vector<u8>, // optional (len == 0 or nv): spill byte width per vreg (8/16/32/64)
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

pub(package) struct RaConfig {
    pub(package) gp_alloc: u64,
    pub(package) gp_caller: u64,
    pub(package) gp_callee: u64,
    pub(package) fp_alloc: u64,
    pub(package) fp_caller: u64,
    pub(package) fp_callee: u64,
    pub(package) csr_cost: u32,
    pub(package) allow_split: bool,
    pub(package) allow_remat: bool,
    pub(package) allow_fold: bool,
}

extend RaConfig as Copy {}

pub(package) struct RaEdit {
    pub(package) inst: u32,
    pub(package) kind: u8,
    pub(package) op_idx: u8,
    pub(package) phys: u8,
    pub(package) phys2: u8,
    pub(package) is_fp: bool,
    pub(package) slot: u32,
    pub(package) vreg: u32,
}

extend RaEdit as Copy {}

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

// Internal sentinel for a tied spill that reloads before `inst` and stores after `inst`.
const LOCAL_RELOAD_AND_STORE: u8 = 7;

struct Segment {
    start: u32,
    end: u32,
}

extend Segment as Copy {}

struct RawSeg {
    reg: u32,
    start: u32,
    end: u32,
}

extend RawSeg as Copy {}

struct Range {
    off: u32,
    len: u32,
}

extend Range as Copy {}

extend Range as Default {
    const fn default() Self {
        return Range { off: 0, len: 0 };
    }
}

struct PhysSeg {
    start: u32,
    end: u32,
    vreg: u32,
}

extend PhysSeg as Copy {}

struct CopyCand {
    inst: u32,
    freq: u32,
    depth: u16,
    is_copy: bool,
}

extend CopyCand as Copy {}

struct Occ {
    inst: u32,
    is_wr: bool,
    op_idx: u8,
    next: u32,
}

extend Occ as Copy {}

struct PendingFold {
    inst: u32,
    op_idx: u8,
    is_fp: bool,
    vspill: u32,
    occ_id: u32,
    orig_vreg: u32,
}

extend PendingFold as Copy {}

struct SpillOrder {
    vspill: u32,
    start: u32,
    end: u32,
}

extend SpillOrder as Copy {}

struct HeapItem {
    weight: u64,
    id: u32,
}

extend HeapItem as Copy {}

struct DynVreg {
    is_fp: bool,
    is_remat: bool,
    is_split_local: bool,
    split_count: u8,
    has_coalesced: bool,
    spilled: bool,
    rematted: bool,
    evict_count: u8,
    assigned_phys: u8,
    local_edit_kind: u8,
    local_edit_op_idx: u8,
    orig_vreg: u32,
    def_inst: u32,
    range: Range,
    min_pos: u32,
    max_pos: u32,
    raw_cost: u64,
    weight: u64,
    vspill_id: u32,
    split_store_inst: u32,
    split_reload_inst: u32,
    extra_reloads_lo: u32,
    extra_reloads_hi: u32,
    extra_stores_lo: u32,
    extra_stores_hi: u32,
    local_edit_inst: u32,
    occ_head: u32,
    hint_reg: [u8; 4],
    hint_w: [u32; 4],
}

extend DynVreg as Copy {}

const fn empty_dyn_vreg() DynVreg {
    return DynVreg {
        is_fp: false,
        is_remat: false,
        is_split_local: false,
        split_count: 0,
        has_coalesced: false,
        spilled: false,
        rematted: false,
        evict_count: 0,
        assigned_phys: PHYS_NONE,
        local_edit_kind: EDIT_NONE,
        local_edit_op_idx: 0,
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

const fn edit_phase(kind: u8) u8 {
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

const fn is_remat_def_inst(f: &RaFunc, idx: u32) bool {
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

const fn edit_order_ok(a: RaEdit, b: RaEdit) bool {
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

const fn sort_edits(edits: &mut Vector<RaEdit>) {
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
    // Deterministic heapsort.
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

const fn copy_cand_gt(a: CopyCand, b: CopyCand) bool {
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

const fn sort_copy_cands(cands: &mut Vector<CopyCand>) {
    let n = cands.len();
    if n <= 1 {
        return;
    }
    // Sort in descending priority (`copy_cand_gt(a, b)` comes first), so max-heap uses `copy_cand_gt` inverted.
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
            if copy_cand_gt(cands[swap_i], cands[child]) {
                swap_i = child;
            }
            if child + 1 < n && copy_cand_gt(cands[swap_i], cands[child + 1]) {
                swap_i = child + 1;
            }
            if swap_i == root {
                break;
            }
            let tmp = cands[root];
            cands[root] = cands[swap_i];
            cands[swap_i] = tmp;
            root = swap_i;
        }
    }
    let mut end = n - 1;
    while end > 0 {
        let tmp = cands[end];
        cands[end] = cands[0];
        cands[0] = tmp;
        let mut root: usize = 0;
        loop {
            let child = root * 2 + 1;
            if child >= end {
                break;
            }
            let mut swap_i = root;
            if copy_cand_gt(cands[swap_i], cands[child]) {
                swap_i = child;
            }
            if child + 1 < end && copy_cand_gt(cands[swap_i], cands[child + 1]) {
                swap_i = child + 1;
            }
            if swap_i == root {
                break;
            }
            let t2 = cands[root];
            cands[root] = cands[swap_i];
            cands[swap_i] = t2;
            root = swap_i;
        }
        end -= 1;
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

const fn sort_spill_order(arr: &mut Vector<SpillOrder>) {
    let n = arr.len();
    if n <= 1 {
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
            if spill_order_lt(arr[swap_i], arr[child]) {
                swap_i = child;
            }
            if child + 1 < n && spill_order_lt(arr[swap_i], arr[child + 1]) {
                swap_i = child + 1;
            }
            if swap_i == root {
                break;
            }
            let tmp = arr[root];
            arr[root] = arr[swap_i];
            arr[swap_i] = tmp;
            root = swap_i;
        }
    }
    let mut end = n - 1;
    while end > 0 {
        let tmp = arr[end];
        arr[end] = arr[0];
        arr[0] = tmp;
        let mut root: usize = 0;
        loop {
            let child = root * 2 + 1;
            if child >= end {
                break;
            }
            let mut swap_i = root;
            if spill_order_lt(arr[swap_i], arr[child]) {
                swap_i = child;
            }
            if child + 1 < end && spill_order_lt(arr[swap_i], arr[child + 1]) {
                swap_i = child + 1;
            }
            if swap_i == root {
                break;
            }
            let t2 = arr[root];
            arr[root] = arr[swap_i];
            arr[swap_i] = t2;
            root = swap_i;
        }
        end -= 1;
    }
}

const fn sort_u32(arr: &mut Vector<u32>) {
    let n = arr.len();
    if n <= 1 {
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
            if arr[swap_i] < arr[child] {
                swap_i = child;
            }
            if child + 1 < n && arr[swap_i] < arr[child + 1] {
                swap_i = child + 1;
            }
            if swap_i == root {
                break;
            }
            let tmp = arr[root];
            arr[root] = arr[swap_i];
            arr[swap_i] = tmp;
            root = swap_i;
        }
    }
    let mut end = n - 1;
    while end > 0 {
        let tmp = arr[end];
        arr[end] = arr[0];
        arr[0] = tmp;
        let mut root: usize = 0;
        loop {
            let child = root * 2 + 1;
            if child >= end {
                break;
            }
            let mut swap_i = root;
            if arr[swap_i] < arr[child] {
                swap_i = child;
            }
            if child + 1 < end && arr[swap_i] < arr[child + 1] {
                swap_i = child + 1;
            }
            if swap_i == root {
                break;
            }
            let t2 = arr[root];
            arr[root] = arr[swap_i];
            arr[swap_i] = t2;
            root = swap_i;
        }
        end -= 1;
    }
}

@always_inline
const fn sort_and_coalesce_range(pool: &mut Vector<Segment>, r: Range) u32 {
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
    // Segments arrive nearly reverse-sorted from the backward liveness pass: reverse in-place
    // when descending so the linear sorted check succeeds in O(n) with zero sort work.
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
    // Coalesce overlapping or adjacent segments in-place.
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
const fn ranges_overlap(pool: &Vector<Segment>, a: Range, b: Range) bool {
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

const fn range_contains_slot(pool: &Vector<Segment>, r: Range, slot: u32) bool {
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

fn merge_ranges(pool: &mut Vector<Segment>, a: Range, b: Range) Range {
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

fn append_single_seg(pool: &mut Vector<Segment>, start: u32, end: u32) Range {
    let off = pool.len() as u32;
    pool.push(Segment { start: start, end: end });
    return Range { off: off, len: 1 };
}

const fn range_total_len(pool: &Vector<Segment>, r: Range) u32 {
    let mut tot: u32 = 0;
    for k in 0..r.len {
        let s = pool[(r.off + k) as usize];
        tot = sat_add_u32(tot, s.end - s.start);
    }
    return tot;
}

const fn uf_find(parent: &mut Vector<u32>, mut x: u32) u32 {
    while parent[x as usize] != x {
        let p = parent[x as usize];
        let gp = parent[p as usize];
        parent[x as usize] = gp;
        x = gp;
    }
    return x;
}

// Compute exact backward CFG liveness and sorted/coalesced live intervals for all 0..32+nvregs.
// Skips instructions with `RAF_DEAD` or `skip_inst[i] == true`.
fn build_intervals(
    f: &RaFunc,
    blocks: &Vector<RaBlock>,
    skip_inst: &Vector<bool>,
    seg_pool: &mut Vector<Segment>,
    reg_ranges: &mut Vector<Range>,
) {
    let ni = f.insts.len();
    let nb = blocks.len();
    let nregs: u32 = VREG_BASE + f.nvregs;
    let nwords: usize = ((nregs + 63) / 64) as usize;

    seg_pool.truncate(0);
    reg_ranges.truncate(0);
    reg_ranges.resize_default(nregs as usize);
    if ni == 0 || nb == 0 {
        return;
    }

    let stride = nb * nwords;
    let mut liveness = Vector::<u64>::new();
    liveness.resize_default(stride * 4);
    let lv_s = liveness.as_mut_slice();
    let (bu_s, lv_r1) = lv_s.split_at_mut(stride);
    let (bd_s, lv_r2) = lv_r1.split_at_mut(stride);
    let (li_s, lo_s) = lv_r2.split_at_mut(stride);
    let fi = f.insts.as_slice();
    let has_sk = skip_inst.len() == ni;
    let sk_s = skip_inst.as_slice();
    let blks_s = blocks.as_slice();
    let has_ex_tbl = f.extra_succ_len.len() == nb;

    // 1. Compute per-block upward-exposed uses and defs.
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

    // 2. Exact backward CFG liveness fixpoint (single flat dense u64 buffer).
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

    // 3. Emit raw segments per block using O(live_in_block) touched tracking.
    let mut raw_segs = Vector::<RawSeg>::new();
    raw_segs.reserve(ni * 2 + 32);
    let mut cur_end = Vector::<u32>::new();
    cur_end.resize_default(nregs as usize);
    let ce_s = cur_end.as_mut_slice();
    let mut touched = Vector::<u32>::new();
    touched.reserve(64);
    let mut pending_phys: [u32; 48] = [NO_REG; 48];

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
        let lo_b = &lo_s[base..base + nwords];

        // Seed live-out registers at block exit.
        for w in 0..nwords {
            let mut m = lo_b[w];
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

        // Walk block instructions backward.
        let mut has_call = false;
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

            // Defs first: split/close live range at `def_pos`, or emit dead def `[2*i+1, 2*i+2)`.
            for k in 0..inst.nwr as usize {
                let r = inst.wr[k];
                if r >= nregs {
                    continue;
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

            // Physical clobbers and `fix_wr` kill/def at `[2*i+1, 2*i+2)`.
            let mut cm = (inst.clob | inst.fix_wr) & PHYS_MASK;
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

            // Uses: extend upward to `def_pos` (`2*i + 1`, covering slot `2*i`, disjoint from `2*i + 1`).
            // For `RAF_TIED` non-tied reads (`k >= 1`, `r != rd[0]`), extend to `after_pos` (`2*i + 2`)
            // so `wr[0]` (starting at `2*i + 1`) never collides with a dying `rd[k]` and avoids Stage 4
            // scavenge copies / full-pressure fallback.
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

        // Close live-in ranges at block entry `2*lo`.
        for t in 0..touched.len() {
            let r = touched[t];
            let ce = ce_s[r as usize];
            if ce > b_start {
                raw_segs.push(RawSeg { reg: r, start: b_start, end: ce });
            }
            ce_s[r as usize] = 0;
        }
        touched.truncate(0);

        // Protect physical registers explicitly written before a call/ret whose `clob` consumes them
        // (e.g. >4 ABI call args or return values before `MI_RET`). Skip entirely when no physical
        // register is defined in this block or neither a call nor a block exit exists.
        let is_exit_blk = blk.succ0 == NO_REG && blk.succ1 == NO_REG && (!has_ex_tbl || f.extra_succ_len[b] == 0);
        if (has_call || is_exit_blk) && (bd_s[base] & PHYS_MASK) != 0 {
            for p in 0..48 {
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

    // 4. Bucket-scatter backward into flat `seg_pool` with on-the-fly coalescing, then finish any
    // remaining unsorted multi-segment slices.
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

const fn add_hint(v: &mut DynVreg, phys: u8, w: u32) {
    if phys >= 48 {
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
    // Replace smallest hint if incoming weight is higher.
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

@always_inline
const fn heap_gt(a: HeapItem, b: HeapItem) bool {
    return a.weight > b.weight || a.weight == b.weight && a.id < b.id;
}

@always_inline
fn heap_push(heap: &mut Vector<HeapItem>, vregs: &Vector<DynVreg>, id: u32) {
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
fn heap_pop(heap: &mut Vector<HeapItem>) u32 {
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

// Binary search for first `PhysSeg` in sorted `segs` with `end > pos`.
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
const fn phys_contains_slot(segs: &Vector<PhysSeg>, slot: u32) bool {
    let idx = phys_lower_bound(segs, slot);
    if idx < segs.len() {
        let s = segs[idx];
        return s.start <= slot && slot < s.end;
    }
    return false;
}

fn phys_collect_conflicts(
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

fn phys_assign(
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
    // Fast path: append when all new segments start at or after the existing tail.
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
    // In-place backward merge for multi-segment ranges (zero temporary heap allocations).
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

fn phys_remove(phys_segs: &mut Vector<Vector<PhysSeg>>, p: u8, vid: u32) {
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

const WEIGHT_LOCAL: u64 = 0xFFFFFFFFFFFFFFFFu64;
const WEIGHT_MAX: u64 = 0xFFFFFFFFFFFFFFFEu64;

const fn compute_weight(raw_cost: u64, total_len: u32) u64 {
    // Logarithmic length damping prevents function-wide heavily-used values (e.g. `self`, `b`,
    // switch parameters) from being starved/evicted by short 2-use temps while still preferring
    // tight hot loops over long low-use spans.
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

const fn is_phys_free_for(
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

const fn range_has_free_reg(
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

// Check if `r` has at least one candidate reg in `allowed` that is free of fixed conflicts
// and either immediately free or evictable by `v_weight`.
fn range_can_allocate(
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

// Try Step B active eviction for `vid` across candidate mask `evict_mask`.
// Returns chosen physical register (0..31) or `PHYS_NONE`.
fn try_evict(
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
            // Free register (should have been caught in Step A, handle cleanly).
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

    // Evict all conflicting vregs on `best_p` and push them back onto the priority queue.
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

// Lazily build CSR predecessor lists & jump-table flags on the first Step C.2 loop split.
@noinline
fn build_split_cfg(
    f: &RaFunc,
    blocks: &Vector<RaBlock>,
    pred_at: &mut Vector<u32>,
    preds: &mut Vector<u32>,
    has_jtbl_pred: &mut Vector<bool>,
    loop_in: &mut Vector<bool>,
) {
    let nb = blocks.len();
    let mut pcnt = Vector::<u32>::new();
    pcnt.resize_default(nb);
    has_jtbl_pred.resize_default(nb);
    loop_in.resize_default(nb);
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
    preds.resize_default(acc as usize);
    let mut pcur = Vector::<u32>::with_capacity(nb);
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

// Stage 4b (post-allocation spill-to-register promotion) + Stage 5 (spill-slot coloring & layout).
@noinline
fn promote_and_color_spills(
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
) {
    let nv = f.nvregs as usize;
    let n_vspills = vspill_range.len();
    let mut sid_owner = Vector::<u32>::new();
    let mut sid_nonlocal = Vector::<u32>::new();
    let mut sid_child_head = Vector::<u32>::new();
    let mut sid_fold_cnt = Vector::<u32>::new();
    sid_owner.reserve(n_vspills);
    sid_nonlocal.resize_default(n_vspills);
    sid_child_head.reserve(n_vspills);
    sid_fold_cnt.resize_default(n_vspills);
    for _s in 0..n_vspills {
        sid_owner.push(NO_REG);
        sid_child_head.push(NO_REG);
    }
    let n_all_v = vregs.len();
    let mut child_next = Vector::<u32>::new();
    child_next.reserve(n_all_v);
    for _i in 0..n_all_v {
        child_next.push(NO_REG);
    }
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
    let mut promo_cands = Vector::<u64>::new();
    for sid in 0..n_vspills {
        if sid_nonlocal[sid] != 1 {
            continue;
        }
        let vid = sid_owner[sid];
        if vid == NO_REG {
            continue;
        }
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
            let base_pool = if v.is_fp {
                if no_upper {
                    cfg.fp_alloc & ~0xFFFF00000000u64
                } else {
                    cfg.fp_alloc
                }
            } else {
                cfg.gp_alloc
            } & PHYS_MASK;
            let pool = if no_csr {
                base_pool & if v.is_fp {
                    cfg.fp_caller
                } else {
                    cfg.gp_caller
                }
            } else {
                base_pool
            };
            let caller = if v.is_fp {
                cfg.fp_caller
            } else {
                cfg.gp_caller
            } & pool;
            let callee = if v.is_fp {
                cfg.fp_callee
            } else {
                cfg.gp_callee
            } & pool;
            let allowed = caller | callee & used_csr;
            let mut chosen: u8 = PHYS_NONE;
            for hi in 0..4usize {
                let p = v.hint_reg[hi];
                if p >= 48 || (allowed >> p & 1u64) == 0 {
                    continue;
                }
                if ranges_overlap(seg_pool, v.range, reg_ranges[p as usize]) {
                    continue;
                }
                phys_collect_conflicts(seg_pool, &phys_segs[p as usize], v.range, v.min_pos, v.max_pos, confs);
                let mut ok = true;
                for ck in 0..confs.len() {
                    let cv = vregs[confs[ck] as usize];
                    if !cv.is_split_local || cv.vspill_id != sid {
                        ok = false;
                        break;
                    }
                }
                if ok {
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
                        if ranges_overlap(seg_pool, v.range, reg_ranges[p as usize]) {
                            continue;
                        }
                        phys_collect_conflicts(seg_pool, &phys_segs[p as usize], v.range, v.min_pos, v.max_pos, confs);
                        let mut ok = true;
                        for ck in 0..confs.len() {
                            let cv = vregs[confs[ck] as usize];
                            if !cv.is_split_local || cv.vspill_id != sid {
                                ok = false;
                                break;
                            }
                        }
                        if ok {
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
                if cp < 48 {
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

    // Stage 5: Spill-Slot Coloring & Layout (16B FP slots packed first, then 8B GP slots).
    vspill_color.resize_default(n_vspills);
    let mut fp_order = Vector::<SpillOrder>::new();
    let mut gp_order = Vector::<SpillOrder>::new();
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
    sort_spill_order(&mut fp_order);
    sort_spill_order(&mut gp_order);

    let mut color_members = Vector::<Vector<u32>>::new();
    for i in 0..fp_order.len() {
        let s = fp_order[i].vspill;
        let sr = vspill_range[s as usize];
        let mut chosen_c: u32 = NO_REG;
        for c in 0..color_members.len() {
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
            chosen_c = color_members.len() as u32;
            let mut v_mem = Vector::<u32>::new();
            v_mem.push(s);
            color_members.push(v_mem);
        } else {
            color_members[chosen_c as usize].push(s);
        }
        vspill_color[s as usize] = chosen_c;
    }
    let n_fp_colors = color_members.len();

    for i in 0..gp_order.len() {
        let s = gp_order[i].vspill;
        let sr = vspill_range[s as usize];
        let mut chosen_c: u32 = NO_REG;
        for c in n_fp_colors..color_members.len() {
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
            chosen_c = color_members.len() as u32;
            let mut v_mem = Vector::<u32>::new();
            v_mem.push(s);
            color_members.push(v_mem);
        } else {
            color_members[chosen_c as usize].push(s);
        }
        vspill_color[s as usize] = chosen_c;
    }

    let total_slots = color_members.len();
    out.num_slots = total_slots as u32;
    let mut cur_off: u32 = 0;
    let has_vsz = f.vreg_size.len() == f.nvregs as usize;
    for c in 0..total_slots {
        let mut sz: u8 = if c < n_fp_colors {
            16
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
        }
        let align = sz as u32;
        cur_off = cur_off + align - 1 & ~(align - 1);
        out.slot_size.push(sz);
        out.slot_off.push(cur_off);
        cur_off += align;
    }
    out.spill_bytes = cur_off;
}

// Stage 4: Two-Address Tied Operand Enforcement (`RAF_TIED`).
@noinline
fn enforce_tied_ops(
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
        if dst_p >= 48 || src0_p >= 48 {
            return false;
        }
        if dst_p == src0_p {
            continue;
        }
        let is_fp = dst_p >= 16;
        let mut collides = false;
        for m in 1..inst.nrd as usize {
            if out.inst_rd[i][m] == dst_p {
                collides = true;
                break;
            }
        }
        if collides {
            let nv = f.nvregs as usize;
            let mut no_upper_t = is_fp && f.vreg_no_upper.len() == nv && (inst.wr[0] >= VREG_BASE && inst.wr[0] != NO_REG && f.vreg_no_upper[(inst.wr[0] - VREG_BASE) as usize] || inst.rd[0] >= VREG_BASE && inst.rd[0] != NO_REG && f.vreg_no_upper[(inst.rd[0] - VREG_BASE) as usize]);
            let mut no_csr_t = f.vreg_no_csr.len() == nv && inst.wr[0] >= VREG_BASE && inst.wr[0] != NO_REG && f.vreg_no_csr[(inst.wr[0] - VREG_BASE) as usize];
            for m in 1..inst.nrd as usize {
                if out.inst_rd[i][m] == dst_p && inst.rd[m] >= VREG_BASE && inst.rd[m] != NO_REG {
                    let vm = (inst.rd[m] - VREG_BASE) as usize;
                    if is_fp && f.vreg_no_upper.len() == nv && f.vreg_no_upper[vm] {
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
                if out.inst_rd[i][k] < 48 {
                    busy_mask |= 1u64 << out.inst_rd[i][k];
                }
            }
            for k in 0..inst.nwr as usize {
                if out.inst_wr[i][k] < 48 {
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

const fn split_read_end(f: &RaFunc, occs: &Vector<Occ>, tmp_occ_ids: &Vector<u32>, inst_i: u32) u32 {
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

struct PrefixScratch {
    pref_in: Vector<bool>,
    pref_leaf: Vector<bool>,
    pref_keep: Vector<bool>,
    pref_blk_uses: Vector<u32>,
    pref_blk_max_u: Vector<u32>,
    pref_order: Vector<u32>,
    pref_segs: Vector<Segment>,
    best_pref_blks: Vector<u32>,
    best_pref_segs: Vector<Segment>,
}

fn new_prefix_scratch() PrefixScratch {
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

// Step C.2b (outlined so `solve` stays compact and I-cache-hot): dominated multi-block prefix
// split for a single-def vreg defined outside loops (`blocks[def_blk].loop_depth == 0`).
// Returns `(did_prefix_split, all_covered)`.
@noinline
fn try_prefix_split(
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

pub(package) fn solve(f: &mut RaFunc, cfg: &RaConfig, out: &mut RaResult) bool {
    out.clear();
    let ni = f.insts.len();
    if ni == 0 {
        return true;
    }
    let nv = f.nvregs as usize;
    if f.vreg_fp.len() < nv || f.vreg_remat.len() < nv || f.vreg_def.len() < nv {
        return false;
    }

    // Build effective block list (fallback to single block if caller left `blocks` empty).
    let mut blocks = Vector::<RaBlock>::new();
    if f.blocks.len() > 0 {
        blocks.reserve(f.blocks.len());
        for b in 0..f.blocks.len() {
            blocks.push(f.blocks[b]);
        }
    } else {
        blocks.push(RaBlock { lo: 0, hi: ni as u32, succ0: NO_REG, succ1: NO_REG, freq: 1, loop_depth: 0, flags: 0 });
    }
    let nb = blocks.len();

    let mut inst_blk = Vector::<u32>::new();
    inst_blk.resize_default(ni);
    for b in 0..nb {
        let blk = blocks[b];
        let lo = blk.lo as usize;
        let hi = if blk.hi as usize <= ni {
            blk.hi as usize
        } else {
            ni
        };
        for i in lo..hi {
            inst_blk[i] = b as u32;
        }
    }

    // Flat CSR predecessor lists & jump-table target flags for loop-region live-range splitting
    // (built lazily on the first Step C.2 loop split so non-splitting functions pay zero cost).
    let mut pred_at = Vector::<u32>::new();
    let mut preds = Vector::<u32>::new();
    let mut has_jtbl_pred = Vector::<bool>::new();
    let mut has_any_loop = false;
    let mut split_cfg_built = false;
    if cfg.allow_split && nb > 1 {
        for b in 0..nb {
            if blocks[b].loop_depth > 0 {
                has_any_loop = true;
                break;
            }
        }
    }
    let mut split_reloads = Vector::<u32>::new();
    let mut split_stores = Vector::<u32>::new();
    let mut hole_stores = Vector::<u32>::new();
    let mut hole_reloads = Vector::<u32>::new();
    let mut loop_in = Vector::<bool>::new();
    let mut loop_q = Vector::<u32>::new();
    let mut loop_blks = Vector::<u32>::new();
    let mut loop_out_preds = Vector::<u32>::new();
    let mut loop_reloads = Vector::<u32>::new();
    let mut best_loop_blks = Vector::<u32>::new();
    let mut best_loop_reloads = Vector::<u32>::new();
    let mut best_loop_segs = Vector::<Segment>::new();
    let mut pref_sc = new_prefix_scratch();

    // Stage 1: Exact instruction-index backward CFG liveness & live intervals.
    let mut seg_pool = Vector::<Segment>::new();
    let mut reg_ranges = Vector::<Range>::new();
    let empty_skip = Vector::<bool>::new();
    build_intervals(f, &blocks, &empty_skip, &mut seg_pool, &mut reg_ranges);

    // Count defs and identify single defining instruction per original vreg.
    let mut def_count = Vector::<u32>::new();
    let mut single_def = Vector::<u32>::new();
    def_count.resize_default(nv);
    single_def.reserve(nv);
    for v in 0..nv {
        single_def.push(NO_REG);
    }
    for i in 0..ni {
        let inst = f.insts[i];
        if (inst.fl & RAF_DEAD) != 0 {
            continue;
        }
        for k in 0..inst.nwr as usize {
            let r = inst.wr[k];
            if r >= VREG_BASE && r != NO_REG {
                let v = (r - VREG_BASE) as usize;
                if v >= nv {
                    return false;
                }
                if k == 1 && inst.wr[1] == inst.wr[0] {
                    continue;
                }
                def_count[v] += 1;
                if def_count[v] == 1 {
                    single_def[v] = i as u32;
                } else {
                    single_def[v] = NO_REG;
                }
            }
        }
        for k in 0..inst.nrd as usize {
            let r = inst.rd[k];
            if r >= VREG_BASE && r != NO_REG {
                let v = (r - VREG_BASE) as usize;
                if v >= nv {
                    return false;
                }
            }
        }
    }
    for v in 0..nv {
        if f.vreg_def[v] < ni as u32 && def_count[v] == 1 {
            single_def[v] = f.vreg_def[v];
        }
    }

    // Stage 2: Two-address & copy coalescing + physical-register hinting.
    let has_no_csr = f.vreg_no_csr.len() == nv;
    let has_no_upper = f.vreg_no_upper.len() == nv && (cfg.fp_alloc & 0xFFFF00000000u64) != 0;
    let has_vsize = f.vreg_size.len() == nv;
    let mut uf_parent = Vector::<u32>::new();
    let mut vreg_range = Vector::<Range>::new();
    let mut vreg_remat_cur = Vector::<bool>::new();
    let mut vreg_def_cur = Vector::<u32>::new();
    let mut vreg_defs_cur = Vector::<u32>::new();
    let mut vreg_coalesced = Vector::<bool>::new();
    uf_parent.reserve(nv);
    vreg_range.reserve(nv);
    vreg_remat_cur.reserve(nv);
    vreg_def_cur.reserve(nv);
    vreg_defs_cur.reserve(nv);
    vreg_coalesced.resize_default(nv);
    for v in 0..nv {
        uf_parent.push(v as u32);
        vreg_range.push(reg_ranges[VREG_BASE as usize + v]);
        vreg_remat_cur.push(f.vreg_remat[v]);
        vreg_def_cur.push(single_def[v]);
        vreg_defs_cur.push(def_count[v]);
    }

    let mut is_deleted_copy = Vector::<bool>::new();
    is_deleted_copy.resize_default(ni);

    let mut cands = Vector::<CopyCand>::new();
    for i in 0..ni {
        let inst = f.insts[i];
        if (inst.fl & RAF_DEAD) != 0 {
            continue;
        }
        let is_cp = (inst.fl & RAF_COPY) != 0 && (inst.fl & RAF_NO_COALESCE) == 0;
        let is_td = (inst.fl & RAF_TIED) != 0;
        if !is_cp && !is_td || inst.nwr < 1 || inst.nrd < 1 {
            continue;
        }
        let dst = inst.wr[0];
        let src = inst.rd[0];
        if dst == NO_REG || src == NO_REG {
            continue;
        }
        let blk = blocks[inst_blk[i] as usize];
        let freq = if blk.freq > 0 {
            blk.freq
        } else {
            1u32
        };
        cands.push(CopyCand { inst: i as u32, freq: freq, depth: blk.loop_depth, is_copy: is_cp });
    }
    sort_copy_cands(&mut cands);

    // 2a. Vreg-to-Vreg coalescing for `RAF_COPY` and `RAF_TIED` in descending frequency/depth order.
    for ci in 0..cands.len() {
        let cand = cands[ci];
        let i = cand.inst as usize;
        let inst = f.insts[i];
        let dst = inst.wr[0];
        let src = inst.rd[0];
        if dst < VREG_BASE || src < VREG_BASE {
            if cand.is_copy && dst == src {
                is_deleted_copy[i] = true;
                out.coalesced += 1;
            }
            continue;
        }
        let vd = uf_find(&mut uf_parent, dst - VREG_BASE);
        let vs = uf_find(&mut uf_parent, src - VREG_BASE);
        if vd == vs {
            if cand.is_copy {
                is_deleted_copy[i] = true;
                out.coalesced += 1;
            }
            continue;
        }
        if f.vreg_fp[vd as usize] != f.vreg_fp[vs as usize] {
            continue;
        }
        if has_no_csr && f.vreg_no_csr[vd as usize] != f.vreg_no_csr[vs as usize] {
            continue;
        }
        if has_no_upper && f.vreg_no_upper[vd as usize] != f.vreg_no_upper[vs as usize] {
            continue;
        }
        if has_vsize && f.vreg_size[vd as usize] != f.vreg_size[vs as usize] {
            continue;
        }
        // Preserve `vreg_remat` invariant.
        let rd_remat = vreg_remat_cur[vd as usize];
        let rs_remat = vreg_remat_cur[vs as usize];
        if rd_remat {
            continue;
        }
        if rs_remat {
            if !cand.is_copy || vreg_defs_cur[vd as usize] != 1 || vreg_def_cur[vd as usize] != cand.inst {
                continue;
            }
        }
        if ranges_overlap(&seg_pool, vreg_range[vd as usize], vreg_range[vs as usize]) {
            continue;
        }
        // Merge intervals and union-find sets deterministically.
        let root = if rs_remat {
            vs
        } else if vd < vs {
            vd
        } else {
            vs
        };
        let child = if root == vd {
            vs
        } else {
            vd
        };
        uf_parent[child as usize] = root;
        vreg_coalesced[root as usize] = true;
        let merged = merge_ranges(&mut seg_pool, vreg_range[root as usize], vreg_range[child as usize]);
        vreg_range[root as usize] = merged;
        if cand.is_copy {
            let new_defs = vreg_defs_cur[root as usize] + vreg_defs_cur[child as usize] - 1;
            vreg_defs_cur[root as usize] = new_defs;
            if new_defs == 1 {
                if vreg_def_cur[root as usize] == cand.inst {
                    vreg_def_cur[root as usize] = vreg_def_cur[child as usize];
                }
            } else {
                vreg_def_cur[root as usize] = NO_REG;
            }
            is_deleted_copy[i] = true;
        } else {
            let new_defs = vreg_defs_cur[root as usize] + vreg_defs_cur[child as usize];
            vreg_defs_cur[root as usize] = new_defs;
            vreg_def_cur[root as usize] = NO_REG;
        }
        out.coalesced += 1;
    }

    // Build dynamic vreg table (`0..nv` correspond to original vreg ids; only canonical roots are active).
    let mut vregs = Vector::<DynVreg>::new();
    vregs.reserve(nv + 32);
    for v in 0..nv {
        let mut dv = empty_dyn_vreg();
        dv.is_fp = f.vreg_fp[v];
        dv.is_remat = vreg_remat_cur[v];
        dv.orig_vreg = v as u32;
        dv.def_inst = vreg_def_cur[v];
        dv.has_coalesced = vreg_coalesced[v];
        dv.range = vreg_range[v];
        if dv.range.len > 0 {
            dv.min_pos = seg_pool[dv.range.off as usize].start;
            dv.max_pos = seg_pool[(dv.range.off + dv.range.len - 1) as usize].end;
        }
        vregs.push(dv);
    }

    // Record operand occurrences and accumulate raw spill cost & physreg hints onto canonical vregs.
    let entry_freq0: u32 = if blocks.len() > 0 && blocks[0].freq > 0 {
        blocks[0].freq
    } else {
        1u32
    };
    let static_floor: u32 = if entry_freq0 >= 32 {
        entry_freq0 / 32
    } else {
        0u32
    };
    let mut occs = Vector::<Occ>::new();
    occs.reserve(ni * 3 + 16);
    for i in 0..ni {
        let inst = f.insts[i];
        if (inst.fl & RAF_DEAD) != 0 || is_deleted_copy[i] {
            continue;
        }
        let blk = blocks[inst_blk[i] as usize];
        let freq = if blk.freq > 0 {
            blk.freq
        } else {
            1u32
        };
        let eff_freq: u64 = freq as u64 + static_floor as u64;
        let depth: u64 = blk.loop_depth;
        let ref_cost: u64 = eff_freq.saturating_mul(1u64 + 8u64 * depth);

        for k in 0..inst.nrd as usize {
            let r = inst.rd[k];
            if r >= VREG_BASE && r != NO_REG {
                let c = uf_find(&mut uf_parent, r - VREG_BASE) as usize;
                let idx = occs.len() as u32;
                occs.push(Occ { inst: i as u32, is_wr: false, op_idx: k as u8, next: vregs[c].occ_head });
                vregs[c].occ_head = idx;
                let foldable = cfg.allow_fold && inst.fold_idx == k as i8 && !((inst.fl & RAF_TIED) != 0 && k == 0);
                let add_c = if vregs[c].is_remat {
                    (ref_cost / 2).max(1)
                } else if foldable {
                    (ref_cost / 3 * 2).max(1)
                } else {
                    ref_cost
                };
                vregs[c].raw_cost = vregs[c].raw_cost.saturating_add(add_c);
            }
        }
        for k in 0..inst.nwr as usize {
            let r = inst.wr[k];
            if r >= VREG_BASE && r != NO_REG {
                let c = uf_find(&mut uf_parent, r - VREG_BASE) as usize;
                let idx = occs.len() as u32;
                occs.push(Occ { inst: i as u32, is_wr: true, op_idx: k as u8, next: vregs[c].occ_head });
                vregs[c].occ_head = idx;
                // Rematerializing deletes the original def, so only real values pay spill-store cost on write.
                if !vregs[c].is_remat {
                    vregs[c].raw_cost = vregs[c].raw_cost.saturating_add(ref_cost);
                }
            }
        }

        // 2b. Vreg-to-Physreg hinting from `RAF_COPY` and `RAF_TIED`.
        if (inst.fl & (RAF_COPY | RAF_TIED)) != 0 && inst.nwr >= 1 && inst.nrd >= 1 {
            let dst = inst.wr[0];
            let src = inst.rd[0];
            if dst < VREG_BASE && src >= VREG_BASE && src != NO_REG {
                let c = uf_find(&mut uf_parent, src - VREG_BASE) as usize;
                let p = dst as u8;
                let pool = if vregs[c].is_fp {
                    cfg.fp_alloc
                } else {
                    cfg.gp_alloc
                };
                if p >= 16 == vregs[c].is_fp && (pool >> p & 1u64) != 0 {
                    add_hint(&mut vregs[c], p, freq);
                }
            } else if src < VREG_BASE && dst >= VREG_BASE && dst != NO_REG {
                let c = uf_find(&mut uf_parent, dst - VREG_BASE) as usize;
                let p = src as u8;
                let pool = if vregs[c].is_fp {
                    cfg.fp_alloc
                } else {
                    cfg.gp_alloc
                };
                if p >= 16 == vregs[c].is_fp && (pool >> p & 1u64) != 0 {
                    add_hint(&mut vregs[c], p, freq);
                }
            }
        }
    }

    // Compute fixed-point integer spill weights and populate deterministic max-heap.
    let mut heap = Vector::<HeapItem>::new();
    heap.reserve(nv);
    let mut hinted_mask: u64 = 0;
    for v in 0..nv {
        if uf_parent[v] != v as u32 || vregs[v].range.len == 0 || vregs[v].occ_head == NO_REG {
            continue;
        }
        for hi in 0..4usize {
            let hp = vregs[v].hint_reg[hi];
            if hp < 48 {
                hinted_mask |= 1u64 << hp as u64;
            }
        }
        let tlen = range_total_len(&seg_pool, vregs[v].range);
        let eff_cost = if cfg.allow_remat && vregs[v].is_remat {
            (vregs[v].raw_cost >> 2).max(1)
        } else {
            vregs[v].raw_cost
        };
        vregs[v].weight = compute_weight(eff_cost, tlen);
        heap_push(&mut heap, &vregs, v as u32);
    }

    // Stage 3: Priority-Queue RAGreedy Allocation.
    let mut phys_segs = Vector::<Vector<PhysSeg>>::new();
    phys_segs.reserve(48);
    for _p in 0..48 {
        phys_segs.push(Vector::<PhysSeg>::new());
    }

    let mut vspill_range = Vector::<Range>::new();
    let mut vspill_fp = Vector::<bool>::new();
    let mut pending_folds = Vector::<PendingFold>::new();
    let mut used_csr: u64 = 0;
    let mut rr_gp: u8 = 0;
    let mut rr_fp: u8 = 16;

    let mut confs = Vector::<u32>::new();
    let mut best_confs = Vector::<u32>::new();
    let mut tmp_insts = Vector::<u32>::new();
    let mut tmp_occ_ids = Vector::<u32>::new();

    let entry_freq: u32 = if blocks.len() > 0 && blocks[0].freq > 0 {
        blocks[0].freq
    } else {
        1u32
    };
    let remat_csr_thresh: u64 = (entry_freq as u64 * 8u64).max(cfg.csr_cost);

    // Bound iterations generously to guard against any unexpected cycle.
    let max_ra_steps: usize = (nv + ni + 64) * 32;
    let mut ra_steps: usize = 0;

    while heap.len() > 0 {
        ra_steps += 1;
        if ra_steps > max_ra_steps {
            return false;
        }
        let vid = heap_pop(&mut heap);
        let mut v = vregs[vid as usize];
        if v.assigned_phys != PHYS_NONE || v.spilled || v.rematted || v.range.len == 0 {
            continue;
        }

        let no_csr = has_no_csr && v.orig_vreg as usize < nv && f.vreg_no_csr[v.orig_vreg as usize];
        let no_upper = has_no_upper && v.is_fp && v.orig_vreg as usize < nv && f.vreg_no_upper[v.orig_vreg as usize];
        let base_pool = if v.is_fp {
            if no_upper {
                cfg.fp_alloc & ~0xFFFF00000000u64
            } else {
                cfg.fp_alloc
            }
        } else {
            cfg.gp_alloc
        } & PHYS_MASK;
        let pool = if no_csr {
            base_pool & if v.is_fp {
                cfg.fp_caller
            } else {
                cfg.gp_caller
            }
        } else {
            base_pool
        };
        let caller = if v.is_fp {
            cfg.fp_caller
        } else {
            cfg.gp_caller
        } & pool;
        let callee = if v.is_fp {
            cfg.fp_callee
        } else {
            cfg.gp_callee
        } & pool;
        let csr_allowed = if v.is_remat {
            v.raw_cost > remat_csr_thresh
        } else {
            v.raw_cost > cfg.csr_cost as u64
        };

        // --- Step A: Direct Assignment ---
        let mut chosen: u8 = PHYS_NONE;

        // A.1: Preferred hints ordered by descending weight, tie-break lowest physreg.
        let mut h_order: [usize; 4] = [0, 1, 2, 3];
        for a in 0..4 {
            for b in a + 1..4 {
                let ia = h_order[a];
                let ib = h_order[b];
                let wa = v.hint_w[ia];
                let wb = v.hint_w[ib];
                let ra = v.hint_reg[ia];
                let rb = v.hint_reg[ib];
                if wb > wa || wb == wa && rb < ra {
                    h_order[a] = ib;
                    h_order[b] = ia;
                }
            }
        }
        for hi in 0..4 {
            let p = v.hint_reg[h_order[hi]];
            if p >= 48 || (pool >> p & 1u64) == 0 {
                continue;
            }
            let is_unused_csr = ((callee & ~used_csr) >> p & 1u64) != 0;
            if is_unused_csr && !csr_allowed {
                continue;
            }
            if is_phys_free_for(&seg_pool, &reg_ranges, &phys_segs, v, p) {
                chosen = p;
                break;
            }
        }

        // A.2: Free caller-saved register: prefer unhinted regs first so short-lived loop temps
        // do not steal incoming argument / return registers hinted by longer-lived vregs, rotating
        // within equal-encoding-cost tiers to preserve ILP / pairing.
        if chosen == PHYS_NONE {
            let rr = if v.is_fp {
                rr_fp
            } else {
                rr_gp
            };
            let unh = caller & ~hinted_mask;
            let hnt = caller & hinted_mask;
            let tiers: [u64; 4] = if v.is_fp {
                [unh & 0xFFFF0000u64, unh & 0xFFFF00000000u64, hnt & 0xFFFF0000u64, hnt & 0xFFFF00000000u64]
            } else {
                [unh & 0xFFu64, unh & ~0xFFu64, hnt & 0xFFu64, hnt & ~0xFFu64]
            };
            for ti in 0..4usize {
                let tier = tiers[ti];
                if tier == 0 {
                    continue;
                }
                let hi_m = if rr < 47 {
                    tier & ~((1u64 << rr as u64 + 1) - 1u64)
                } else {
                    0u64
                };
                let lo_m = tier & ~hi_m;
                let halves: [u64; 2] = [hi_m, lo_m];
                for hi_i in 0..2usize {
                    let mut m = halves[hi_i];
                    while m != 0 {
                        let p = m.trailing_zeros() as u8;
                        m &= m - 1;
                        if is_phys_free_for(&seg_pool, &reg_ranges, &phys_segs, v, p) {
                            chosen = p;
                            break;
                        }
                    }
                    if chosen != PHYS_NONE {
                        break;
                    }
                }
                if chosen != PHYS_NONE {
                    break;
                }
            }
            if chosen != PHYS_NONE {
                if v.is_fp {
                    rr_fp = chosen;
                } else {
                    rr_gp = chosen;
                }
            }
        }

        // A.3: Free already-used CSR.
        if chosen == PHYS_NONE {
            let mut m = callee & used_csr;
            while m != 0 {
                let p = m.trailing_zeros() as u8;
                m &= m - 1;
                if is_phys_free_for(&seg_pool, &reg_ranges, &phys_segs, v, p) {
                    chosen = p;
                    break;
                }
            }
        }

        // A.4: Unused CSR (only if `raw_cost > cfg.csr_cost` for normal vregs).
        if chosen == PHYS_NONE && !v.is_split_local && csr_allowed {
            let mut m = callee & ~used_csr;
            while m != 0 {
                let p = m.trailing_zeros() as u8;
                m &= m - 1;
                if is_phys_free_for(&seg_pool, &reg_ranges, &phys_segs, v, p) {
                    chosen = p;
                    break;
                }
            }
        }

        if chosen != PHYS_NONE {
            phys_assign(&seg_pool, &mut phys_segs, &mut vregs, vid, chosen);
            if (callee >> chosen & 1u64) != 0 {
                used_csr |= 1u64 << chosen;
            }
            continue;
        }

        // --- Step B: Active Eviction ---
        let primary_evict_mask = if v.is_split_local {
            caller | callee & used_csr
        } else if csr_allowed {
            pool
        } else {
            caller | callee & used_csr
        };
        chosen = try_evict(
            &seg_pool,
            &reg_ranges,
            &mut phys_segs,
            &mut vregs,
            &mut heap,
            vid,
            primary_evict_mask,
            &mut confs,
            &mut best_confs,
            &mut out.evictions,
        );

        // Fallback for `is_split_local`: open a free unused CSR or evict in full `pool` before failing.
        if chosen == PHYS_NONE && v.is_split_local {
            let mut m = callee & ~used_csr;
            while m != 0 {
                let p = m.trailing_zeros() as u8;
                m &= m - 1;
                if is_phys_free_for(&seg_pool, &reg_ranges, &phys_segs, v, p) {
                    chosen = p;
                    break;
                }
            }
            if chosen == PHYS_NONE {
                chosen = try_evict(
                    &seg_pool,
                    &reg_ranges,
                    &mut phys_segs,
                    &mut vregs,
                    &mut heap,
                    vid,
                    pool,
                    &mut confs,
                    &mut best_confs,
                    &mut out.evictions,
                );
            }
        }

        if chosen != PHYS_NONE {
            phys_assign(&seg_pool, &mut phys_segs, &mut vregs, vid, chosen);
            if (callee >> chosen & 1u64) != 0 {
                used_csr |= 1u64 << chosen;
            }
            continue;
        }

        // Step B.2 (CSR relocation before spill): if `v` was only blocked from unused CSRs because
        // `!csr_allowed` AND spilling `v` would force an unused CSR open anyway (every reg in
        // `caller | (callee & used_csr)` is busy at `v`'s def), relocate a single conflicting
        // high-cost caller-saved vreg (`cv.raw_cost > cfg.csr_cost`) into a free unused CSR `c`
        // and assign `v` to `p`. Zero extra CSRs, zero spill.
        if chosen == PHYS_NONE && !v.is_split_local && !v.is_remat && !csr_allowed && (callee & ~used_csr) != 0 && v.def_inst != NO_REG {
            let def_slot = v.def_inst * 2 + 1;
            let mut def_blocked = true;
            let mut dm = caller | callee & used_csr;
            while dm != 0 {
                let dp = dm.trailing_zeros();
                dm &= dm - 1;
                if !range_contains_slot(&seg_pool, reg_ranges[dp], def_slot) && !phys_contains_slot(
                    &phys_segs[dp],
                    def_slot,
                ) {
                    def_blocked = false;
                    break;
                }
            }
            if def_blocked {
                let mut reloc_p: u8 = PHYS_NONE;
                let mut reloc_c: u8 = PHYS_NONE;
                let mut reloc_cid: u32 = NO_REG;
                let mut pm = caller;
                while pm != 0 && reloc_p == PHYS_NONE {
                    let p = pm.trailing_zeros() as u8;
                    pm &= pm - 1;
                    if ranges_overlap(&seg_pool, v.range, reg_ranges[p as usize]) {
                        continue;
                    }
                    phys_collect_conflicts(&seg_pool, &phys_segs[p as usize], v.range, v.min_pos, v.max_pos, &mut confs);
                    if confs.len() != 1 {
                        continue;
                    }
                    let cid = confs[0];
                    let cv = vregs[cid as usize];
                    if cv.is_split_local || cv.raw_cost <= cfg.csr_cost as u64 {
                        continue;
                    }
                    if has_no_csr && cv.orig_vreg as usize < nv && f.vreg_no_csr[cv.orig_vreg as usize] {
                        continue;
                    }
                    let cv_no_upper = has_no_upper && cv.is_fp && cv.orig_vreg as usize < nv && f.vreg_no_upper[cv.orig_vreg as usize];
                    let mut cm = if cv_no_upper {
                        callee & 0xFFFFFFFFu64
                    } else {
                        callee
                    } & ~used_csr;
                    while cm != 0 {
                        let c = cm.trailing_zeros() as u8;
                        cm &= cm - 1;
                        if is_phys_free_for(&seg_pool, &reg_ranges, &phys_segs, cv, c) {
                            reloc_p = p;
                            reloc_c = c;
                            reloc_cid = cid;
                            break;
                        }
                    }
                }
                if reloc_p != PHYS_NONE {
                    phys_remove(&mut phys_segs, reloc_p, reloc_cid);
                    phys_assign(&seg_pool, &mut phys_segs, &mut vregs, reloc_cid, reloc_c);
                    used_csr |= 1u64 << reloc_c;
                    phys_assign(&seg_pool, &mut phys_segs, &mut vregs, vid, reloc_p);
                    continue;
                }
            }
        }

        // Tiny local vregs cannot split, remat, or spill further.
        if v.is_split_local {
            return false;
        }

        // --- Step C: Live-Range Splitting (bounded: up to 3 sequential loop/block splits per vreg, single-def non-remat) ---
        if cfg.allow_split && v.split_count < 3 && !v.is_remat && (!v.has_coalesced || !v.is_fp) && v.def_inst != NO_REG {
            let def_i = v.def_inst;
            let def_blk = inst_blk[def_i as usize];
            // Collect all occurrences of `vid`.
            tmp_occ_ids.truncate(0);
            let mut cur_o = v.occ_head;
            while cur_o != NO_REG {
                tmp_occ_ids.push(cur_o);
                cur_o = occs[cur_o as usize].next;
            }
            let mut all_in_def_blk = true;
            let mut max_use_i: u32 = def_i;
            let mut n_uses: u32 = 0;
            for oi in 0..tmp_occ_ids.len() {
                let o = occs[tmp_occ_ids[oi] as usize];
                if !o.is_wr {
                    n_uses += 1;
                    if o.inst > max_use_i {
                        max_use_i = o.inst;
                    }
                    if o.inst <= def_i || inst_blk[o.inst as usize] != def_blk {
                        all_in_def_blk = false;
                    }
                }
            }

            let mut did_split = false;

            // C.1: Intra-block split around a call/clobber boundary strictly inside `(def_i, max_use_i]`.
            if v.split_count == 0 && all_in_def_blk && n_uses >= 1 && max_use_i > def_i {
                let mut split_call: u32 = NO_REG;
                for ci in def_i + 1..max_use_i {
                    let cinst = f.insts[ci as usize];
                    if (cinst.fl & RAF_DEAD) != 0 || is_deleted_copy[ci as usize] {
                        continue;
                    }
                    if (cinst.fl & RAF_CALL) != 0 || (cinst.clob & caller) == caller && caller != 0 {
                        split_call = ci;
                        break;
                    }
                }
                if split_call != NO_REG {
                    let mut pre_uses: u32 = 0;
                    let mut post_uses: u32 = 0;
                    let mut max_pre: u32 = def_i;
                    let mut min_post: u32 = 0xFFFFFFFF;
                    let mut max_post: u32 = 0;
                    for oi in 0..tmp_occ_ids.len() {
                        let o = occs[tmp_occ_ids[oi] as usize];
                        if o.is_wr {
                            continue;
                        }
                        if o.inst <= split_call {
                            pre_uses += 1;
                            if o.inst > max_pre {
                                max_pre = o.inst;
                            }
                        } else {
                            post_uses += 1;
                            if o.inst < min_post {
                                min_post = o.inst;
                            }
                            if o.inst > max_post {
                                max_post = o.inst;
                            }
                        }
                    }
                    if post_uses >= 1 && (pre_uses >= 1 || post_uses >= 2) {
                        let pre_start = def_i * 2 + 1;
                        let pre_end = if pre_uses > 0 {
                            split_read_end(f, &occs, &tmp_occ_ids, max_pre)
                        } else {
                            def_i * 2 + 2
                        };
                        let post_start = min_post * 2;
                        let post_end = split_read_end(f, &occs, &tmp_occ_ids, max_post);
                        let pre_r = append_single_seg(&mut seg_pool, pre_start, pre_end);
                        let post_r = append_single_seg(&mut seg_pool, post_start, post_end);
                        let check_pool = if csr_allowed {
                            pool
                        } else {
                            caller | callee & used_csr
                        };
                        let pre_ok = range_can_allocate(
                            &seg_pool,
                            &reg_ranges,
                            &phys_segs,
                            &vregs,
                            pre_r,
                            compute_weight(v.raw_cost, pre_end - pre_start),
                            check_pool,
                            &mut confs,
                        );
                        let post_ok = range_can_allocate(
                            &seg_pool,
                            &reg_ranges,
                            &phys_segs,
                            &vregs,
                            post_r,
                            compute_weight(v.raw_cost, post_end - post_start),
                            check_pool,
                            &mut confs,
                        );
                        if pre_ok || post_ok {
                            let vspill = vspill_range.len() as u32;
                            vspill_range.push(v.range);
                            vspill_fp.push(v.is_fp);
                            out.spills += 1;

                            let mut v_pre = empty_dyn_vreg();
                            v_pre.is_fp = v.is_fp;
                            v_pre.split_count = 3;
                            v_pre.orig_vreg = v.orig_vreg;
                            v_pre.def_inst = def_i;
                            v_pre.range = pre_r;
                            v_pre.min_pos = pre_start;
                            v_pre.max_pos = pre_end;
                            v_pre.vspill_id = vspill;
                            v_pre.split_store_inst = def_i;

                            let mut v_post = empty_dyn_vreg();
                            v_post.is_fp = v.is_fp;
                            v_post.split_count = 3;
                            v_post.orig_vreg = v.orig_vreg;
                            v_post.range = post_r;
                            v_post.min_pos = post_start;
                            v_post.max_pos = post_end;
                            v_post.vspill_id = vspill;
                            v_post.split_reload_inst = min_post;

                            let blk = blocks[def_blk as usize];
                            let freq = if blk.freq > 0 {
                                blk.freq
                            } else {
                                1u32
                            };
                            let rc: u64 = (freq as u64).saturating_mul(1u64 + 8u64 * blk.loop_depth as u64);

                            for oi in 0..tmp_occ_ids.len() {
                                let oid = tmp_occ_ids[oi];
                                let o = occs[oid as usize];
                                if o.is_wr || o.inst <= split_call {
                                    occs[oid as usize].next = v_pre.occ_head;
                                    v_pre.occ_head = oid;
                                    v_pre.raw_cost = v_pre.raw_cost.saturating_add(rc);
                                } else {
                                    occs[oid as usize].next = v_post.occ_head;
                                    v_post.occ_head = oid;
                                    v_post.raw_cost = v_post.raw_cost.saturating_add(rc);
                                }
                            }
                            v_pre.weight = compute_weight(v_pre.raw_cost, pre_end - pre_start);
                            v_post.weight = compute_weight(v_post.raw_cost, post_end - post_start);

                            let pre_id = vregs.len() as u32;
                            vregs.push(v_pre);
                            let post_id = vregs.len() as u32;
                            vregs.push(v_post);
                            vregs[vid as usize].spilled = true;
                            out.splits += 1;
                            heap_push(&mut heap, &vregs, pre_id);
                            heap_push(&mut heap, &vregs, post_id);
                            did_split = true;
                        }
                    }
                }
            }

            // C.1b: Loop-region / cold-call split: keep a loop-invariant vreg that is blocked from caller-saved
            // registers by a clobbering call in a caller-saved register across a single-entry natural loop `L`
            // (with 0..2 cold clobbering calls inside `L`), reloading once at each outside entry edge into `H`
            // and once after each clobbering call in `L`.
            if !did_split && !all_in_def_blk && n_uses >= 1 && has_any_loop {
                // Caller-saved registers that a tick thunk (`R10|R11` only on GP) does NOT clobber.
                let call_clob_check = if v.is_fp {
                    caller
                } else {
                    caller & ~(1u64 << 10 | 1u64 << 11)
                };
                // Only loop-split if `v` actually crosses a clobbering call (otherwise all caller-saved
                // registers were already tried for `v` and splitting would only trigger an eviction cascade).
                let mut crosses_clob_call = false;
                if call_clob_check != 0 {
                    for s_i in 0..v.range.len as usize {
                        let seg = seg_pool[v.range.off as usize + s_i];
                        let i_lo = (seg.start / 2) as usize;
                        let i_hi = ((seg.end + 1) / 2) as usize;
                        let lim = if i_hi <= ni {
                            i_hi
                        } else {
                            ni
                        };
                        for ci in i_lo..lim {
                            let cinst = f.insts[ci];
                            if (cinst.fl & RAF_DEAD) == 0 && !is_deleted_copy[ci] && (cinst.fl & RAF_CALL) != 0 && (cinst.clob & call_clob_check) != 0 {
                                let cp = ci as u32 * 2 + 1;
                                if cp >= seg.start && cp < seg.end {
                                    crosses_clob_call = true;
                                    break;
                                }
                            }
                        }
                        if crosses_clob_call {
                            break;
                        }
                    }
                }
                let check_pool = if crosses_clob_call {
                    caller
                } else {
                    caller | callee & used_csr
                };
                let mut best_lscore: u64 = 0;
                let mut best_lrc: u64 = 0;
                best_loop_blks.truncate(0);
                best_loop_reloads.truncate(0);
                best_loop_segs.truncate(0);

                // Candidate headers: loop blocks `h > 0` with `h != def_blk` and `!has_jtbl_pred[h]`
                // that have at least one outside pred (lower depth) and one backedge pred (same/deeper depth).
                // When `!crosses_clob_call`, only accept loops that have an immediately free register
                // (`range_has_free_reg`) so we hoist spill loads out of secondary loops without evictions.
                if check_pool != 0 && !split_cfg_built {
                    build_split_cfg(f, &blocks, &mut pred_at, &mut preds, &mut has_jtbl_pred, &mut loop_in);
                    split_cfg_built = true;
                }
                let hdr_hi = if check_pool != 0 {
                    nb
                } else {
                    1usize
                };
                for h in 1..hdr_hi {
                    let hd = blocks[h].loop_depth;
                    if hd == 0 || h as u32 == def_blk || has_jtbl_pred[h] {
                        continue;
                    }
                    let plo = pred_at[h] as usize;
                    let phi = pred_at[h + 1] as usize;
                    if phi - plo < 2 {
                        continue;
                    }
                    let mut has_in = false;
                    let mut has_out = false;
                    for pi in plo..phi {
                        let p = preds[pi] as usize;
                        if blocks[p].loop_depth >= hd {
                            has_in = true;
                        } else {
                            has_out = true;
                        }
                    }
                    if !has_in || !has_out {
                        continue;
                    }
                    // Build natural loop `L` via backward BFS from inside preds of `h`, staying at depth >= hd.
                    loop_blks.truncate(0);
                    loop_q.truncate(0);
                    loop_in[h] = true;
                    loop_blks.push(h as u32);
                    let mut bad_loop = false;
                    for pi in plo..phi {
                        let p = preds[pi] as usize;
                        if blocks[p].loop_depth >= hd {
                            if p == 0 || p as u32 == def_blk || has_jtbl_pred[p] {
                                bad_loop = true;
                                break;
                            }
                            if !loop_in[p] {
                                loop_in[p] = true;
                                loop_blks.push(p as u32);
                                loop_q.push(p as u32);
                            }
                        }
                    }
                    let mut qi: usize = 0;
                    while !bad_loop && qi < loop_q.len() {
                        let u = loop_q[qi] as usize;
                        qi += 1;
                        let uplo = pred_at[u] as usize;
                        let uphi = pred_at[u + 1] as usize;
                        for pi in uplo..uphi {
                            let p = preds[pi] as usize;
                            if p == h {
                                continue;
                            }
                            if p == 0 || p as u32 == def_blk || has_jtbl_pred[p] || blocks[p].loop_depth < hd {
                                bad_loop = true;
                                break;
                            }
                            if !loop_in[p] {
                                loop_in[p] = true;
                                loop_blks.push(p as u32);
                                loop_q.push(p as u32);
                            }
                        }
                    }
                    if !bad_loop && loop_blks.len() <= 64 {
                        // Collect unique outside predecessors of `h` and verify clean reload points + liveness.
                        // `loop_out_preds` stores the exact reload instruction index `term` for each outside pred.
                        loop_out_preds.truncate(0);
                        if !range_contains_slot(&seg_pool, v.range, blocks[h].lo * 2) {
                            bad_loop = true;
                        }
                        for pi in plo..phi {
                            if bad_loop {
                                break;
                            }
                            let p = preds[pi];
                            if loop_in[p as usize] {
                                continue;
                            }
                            let pb = blocks[p as usize];
                            if pb.hi <= pb.lo {
                                bad_loop = true;
                                break;
                            }
                            let term = if pb.succ1 != NO_REG && pb.succ1 != pb.succ0 && pb.succ0 == h as u32 {
                                if pb.hi < pb.lo + 2 {
                                    bad_loop = true;
                                    break;
                                }
                                pb.hi - 2
                            } else {
                                pb.hi - 1
                            };
                            let mut dup = false;
                            for k in 0..loop_out_preds.len() {
                                if loop_out_preds[k] == term {
                                    dup = true;
                                    break;
                                }
                            }
                            if dup {
                                continue;
                            }
                            for ti in term..pb.hi {
                                let tinst = f.insts[ti as usize];
                                if (tinst.fl & (RAF_DEAD | RAF_CALL)) != 0 || (tinst.fl & RAF_BRANCH) == 0 || tinst.nwr != 0 || tinst.nrd != 0 || tinst.clob != 0 || tinst.fix_rd != 0 || tinst.fix_wr != 0 {
                                    bad_loop = true;
                                    break;
                                }
                            }
                            if bad_loop || !range_contains_slot(&seg_pool, v.range, term * 2) {
                                bad_loop = true;
                                break;
                            }
                            loop_out_preds.push(term);
                        }
                        if !bad_loop && loop_out_preds.len() >= 1 && loop_out_preds.len() <= 4 {
                            // Count read occurrences inside `L` and verify no clobbering call reads `v`.
                            let mut l_uses: u32 = 0;
                            let mut l_rc: u64 = 0;
                            let mut l_score: u64 = 0;
                            let mut max_use_freq: u32 = 0;
                            for oi in 0..tmp_occ_ids.len() {
                                let o = occs[tmp_occ_ids[oi] as usize];
                                if !o.is_wr {
                                    let b = inst_blk[o.inst as usize];
                                    if loop_in[b as usize] {
                                        l_uses += 1;
                                        let blk = blocks[b as usize];
                                        let fq = if blk.freq > 0 {
                                            blk.freq
                                        } else {
                                            1u32
                                        };
                                        if fq > max_use_freq {
                                            max_use_freq = fq;
                                        }
                                        let rc: u64 = (fq as u64).saturating_mul(1u64 + 8u64 * blk.loop_depth as u64);
                                        l_rc = l_rc.saturating_add(rc);
                                        l_score = l_score.saturating_add(rc);
                                    }
                                }
                            }
                            if l_uses >= 1 && l_score > best_lscore {
                                // Build candidate segments (punching holes at clobbering calls inside `L`) and reload points.
                                loop_reloads.truncate(0);
                                let seg_save = seg_pool.len();
                                for pi in 0..loop_out_preds.len() {
                                    let term = loop_out_preds[pi];
                                    let pb = blocks[inst_blk[term as usize] as usize];
                                    loop_reloads.push(term);
                                    seg_pool.push(Segment { start: term * 2, end: pb.hi * 2 });
                                }
                                let mut n_clob_calls: u32 = 0;
                                let mut max_call_freq: u32 = 0;
                                for bi in 0..loop_blks.len() {
                                    let b = loop_blks[bi] as usize;
                                    let blk = blocks[b];
                                    if blk.hi <= blk.lo {
                                        continue;
                                    }
                                    let mut seg_s = blk.lo * 2;
                                    let mut pending_reload: u32 = NO_REG;
                                    let mut ci = blk.lo;
                                    while ci < blk.hi {
                                        let cinst = f.insts[ci as usize];
                                        let is_clob = (cinst.fl & RAF_DEAD) == 0 && !is_deleted_copy[ci as usize] && (cinst.fl & RAF_CALL) != 0 && (cinst.clob & call_clob_check) != 0;
                                        if !is_clob {
                                            ci += 1;
                                            continue;
                                        }
                                        n_clob_calls += 1;
                                        let cfq = if blk.freq > 0 {
                                            blk.freq
                                        } else {
                                            1u32
                                        };
                                        if cfq > max_call_freq {
                                            max_call_freq = cfq;
                                        }
                                        if n_clob_calls > 8 {
                                            bad_loop = true;
                                            break;
                                        }
                                        // Reject if the clobbering call itself reads `v`.
                                        for oi in 0..tmp_occ_ids.len() {
                                            if occs[tmp_occ_ids[oi] as usize].inst == ci {
                                                bad_loop = true;
                                                break;
                                            }
                                        }
                                        if bad_loop {
                                            break;
                                        }
                                        // Punch hole starting after the last pre-call arg copy reading `v` (or before all
                                        // contiguous pre-call fixed-phys arg setup writes) so `v_hot` never interferes
                                        // with `%rcx/%rdx/%r8/%r9/%rsi/%rdi` call args.
                                        let mut call_start_pos = ci * 2;
                                        let mut scan = ci;
                                        let mut last_read_end: u32 = 0;
                                        while scan > blk.lo && scan * 2 > seg_s {
                                            let pi_idx = scan - 1;
                                            let pinst = f.insts[pi_idx as usize];
                                            if (pinst.fl & RAF_DEAD) != 0 || is_deleted_copy[pi_idx as usize] {
                                                scan = pi_idx;
                                                continue;
                                            }
                                            let is_arg_setup = pinst.nwr == 1 && pinst.wr[0] < VREG_BASE && (pinst.fl & (RAF_CALL | RAF_BRANCH)) == 0;
                                            if !is_arg_setup {
                                                break;
                                            }
                                            if last_read_end == 0 {
                                                for oi in 0..tmp_occ_ids.len() {
                                                    if occs[tmp_occ_ids[oi] as usize].inst == pi_idx {
                                                        last_read_end = split_read_end(f, &occs, &tmp_occ_ids, pi_idx);
                                                        break;
                                                    }
                                                }
                                            }
                                            scan = pi_idx;
                                        }
                                        if last_read_end != 0 {
                                            call_start_pos = last_read_end;
                                        } else {
                                            call_start_pos = scan * 2;
                                        }
                                        if call_start_pos > seg_s {
                                            if pending_reload != NO_REG {
                                                loop_reloads.push(pending_reload);
                                                pending_reload = NO_REG;
                                            }
                                            seg_pool.push(Segment { start: seg_s, end: call_start_pos });
                                        } else {
                                            pending_reload = NO_REG;
                                        }
                                        // Advance `ri` past any adjacent clobbering calls or fixed-phys return-value copies.
                                        let mut ri = ci + 1;
                                        while ri < blk.hi {
                                            let rinst = f.insts[ri as usize];
                                            if (rinst.fl & RAF_DEAD) != 0 || is_deleted_copy[ri as usize] {
                                                ri += 1;
                                                continue;
                                            }
                                            if (rinst.fl & RAF_CALL) != 0 && (rinst.clob & call_clob_check) != 0 {
                                                n_clob_calls += 1;
                                                if n_clob_calls > 8 {
                                                    bad_loop = true;
                                                    break;
                                                }
                                                for oi in 0..tmp_occ_ids.len() {
                                                    if occs[tmp_occ_ids[oi] as usize].inst == ri {
                                                        bad_loop = true;
                                                        break;
                                                    }
                                                }
                                                if bad_loop {
                                                    break;
                                                }
                                                ri += 1;
                                                continue;
                                            }
                                            // Stop immediately if `ri` reads `v`.
                                            let mut reads_v = false;
                                            for oi in 0..tmp_occ_ids.len() {
                                                if occs[tmp_occ_ids[oi] as usize].inst == ri {
                                                    reads_v = true;
                                                    break;
                                                }
                                            }
                                            if reads_v {
                                                break;
                                            }
                                            if (rinst.fl & RAF_COPY) != 0 && rinst.nrd == 1 && rinst.rd[0] < VREG_BASE || is_remat_def_inst(
                                                f,
                                                ri,
                                            ) {
                                                ri += 1;
                                                continue;
                                            }
                                            break;
                                        }
                                        if bad_loop || ri >= blk.hi || is_remat_def_inst(f, ri) || !range_contains_slot(
                                            &seg_pool,
                                            v.range,
                                            ri * 2,
                                        ) {
                                            bad_loop = true;
                                            break;
                                        }
                                        pending_reload = ri;
                                        seg_s = ri * 2;
                                        ci = ri;
                                    }
                                    if bad_loop {
                                        break;
                                    }
                                    if blk.hi * 2 > seg_s {
                                        if pending_reload != NO_REG {
                                            loop_reloads.push(pending_reload);
                                        }
                                        seg_pool.push(Segment { start: seg_s, end: blk.hi * 2 });
                                    }
                                }
                                // Profitable if call-free loop OR hot uses beat cold call reload cost.
                                let profitable = !bad_loop && (n_clob_calls == 0 || max_use_freq > max_call_freq || l_uses >= 2);
                                if profitable && seg_pool.len() > seg_save {
                                    let raw_r = Range { off: seg_save as u32, len: (seg_pool.len() - seg_save) as u32 };
                                    let nlen = sort_and_coalesce_range(&mut seg_pool, raw_r);
                                    let hot_r = Range { off: seg_save as u32, len: nlen };
                                    let hot_w = v.weight;
                                    let can_alloc = if crosses_clob_call {
                                        range_can_allocate(
                                            &seg_pool,
                                            &reg_ranges,
                                            &phys_segs,
                                            &vregs,
                                            hot_r,
                                            hot_w,
                                            check_pool,
                                            &mut confs,
                                        )
                                    } else {
                                        range_has_free_reg(&seg_pool, &reg_ranges, &phys_segs, hot_r, check_pool)
                                    };
                                    if can_alloc {
                                        best_lscore = l_score;
                                        best_lrc = l_rc;
                                        best_loop_blks.truncate(0);
                                        for k in 0..loop_blks.len() {
                                            best_loop_blks.push(loop_blks[k]);
                                        }
                                        best_loop_reloads.truncate(0);
                                        for k in 0..loop_reloads.len() {
                                            best_loop_reloads.push(loop_reloads[k]);
                                        }
                                        best_loop_segs.truncate(0);
                                        for k in 0..nlen as usize {
                                            best_loop_segs.push(seg_pool[seg_save + k]);
                                        }
                                    }
                                }
                                seg_pool.truncate(seg_save);
                            }
                        }
                    }
                    for k in 0..loop_blks.len() {
                        loop_in[loop_blks[k] as usize] = false;
                    }
                }

                if best_lscore > 0 && best_loop_segs.len() > 0 {
                    for k in 0..best_loop_blks.len() {
                        loop_in[best_loop_blks[k] as usize] = true;
                    }
                    let vspill = if v.vspill_id != NO_REG {
                        v.vspill_id
                    } else {
                        let sid = vspill_range.len() as u32;
                        vspill_range.push(v.range);
                        vspill_fp.push(v.is_fp);
                        out.spills += 1;
                        sid
                    };

                    let seg_off = seg_pool.len() as u32;
                    for k in 0..best_loop_segs.len() {
                        seg_pool.push(best_loop_segs[k]);
                    }
                    let hot_r = Range { off: seg_off, len: best_loop_segs.len() as u32 };
                    let rel_lo = split_reloads.len() as u32;
                    for k in 0..best_loop_reloads.len() {
                        split_reloads.push(best_loop_reloads[k]);
                    }
                    let rel_hi = split_reloads.len() as u32;

                    let mut v_hot = empty_dyn_vreg();
                    v_hot.is_fp = v.is_fp;
                    v_hot.split_count = 3;
                    v_hot.orig_vreg = v.orig_vreg;
                    v_hot.range = hot_r;
                    v_hot.min_pos = best_loop_segs[0].start;
                    v_hot.max_pos = best_loop_segs[best_loop_segs.len() - 1].end;
                    v_hot.vspill_id = vspill;
                    v_hot.extra_reloads_lo = rel_lo;
                    v_hot.extra_reloads_hi = rel_hi;
                    v_hot.raw_cost = best_lrc;

                    let mut v_rest = empty_dyn_vreg();
                    v_rest.is_fp = v.is_fp;
                    v_rest.split_count = v.split_count + 1;
                    v_rest.orig_vreg = v.orig_vreg;
                    v_rest.def_inst = def_i;
                    v_rest.vspill_id = vspill;
                    v_rest.split_store_inst = def_i;

                    let mut rest_has_uses = false;
                    for oi in 0..tmp_occ_ids.len() {
                        let oid = tmp_occ_ids[oi];
                        let o = occs[oid as usize];
                        let b = inst_blk[o.inst as usize];
                        if !o.is_wr && loop_in[b as usize] {
                            occs[oid as usize].next = v_hot.occ_head;
                            v_hot.occ_head = oid;
                        } else {
                            let blk = blocks[b as usize];
                            let fq = if blk.freq > 0 {
                                blk.freq
                            } else {
                                1u32
                            };
                            let rc: u64 = (fq as u64).saturating_mul(1u64 + 8u64 * blk.loop_depth as u64);
                            if !o.is_wr {
                                rest_has_uses = true;
                            }
                            occs[oid as usize].next = v_rest.occ_head;
                            v_rest.occ_head = oid;
                            v_rest.raw_cost = v_rest.raw_cost.saturating_add(rc);
                        }
                    }
                    for k in 0..best_loop_blks.len() {
                        loop_in[best_loop_blks[k] as usize] = false;
                    }

                    if !rest_has_uses {
                        let def_r = append_single_seg(&mut seg_pool, def_i * 2 + 1, def_i * 2 + 2);
                        v_rest.range = def_r;
                        v_rest.min_pos = def_i * 2 + 1;
                        v_rest.max_pos = def_i * 2 + 2;
                    } else {
                        v_rest.range = v.range;
                        v_rest.min_pos = v.min_pos;
                        v_rest.max_pos = v.max_pos;
                    }
                    v_hot.weight = compute_weight(v_hot.raw_cost, range_total_len(&seg_pool, v_hot.range));
                    v_rest.weight = compute_weight(v_rest.raw_cost, range_total_len(&seg_pool, v_rest.range));

                    let hot_id = vregs.len() as u32;
                    vregs.push(v_hot);
                    let rest_id = vregs.len() as u32;
                    vregs.push(v_rest);
                    vregs[vid as usize].spilled = true;
                    out.splits += 1;
                    heap_push(&mut heap, &vregs, hot_id);
                    heap_push(&mut heap, &vregs, rest_id);
                    did_split = true;
                }
            }

            // C.2: Multi-block hot-block split (isolate hottest call-free block with >= 2 uses).
            if !did_split && !all_in_def_blk && n_uses >= 2 {
                let mut best_blk: u32 = NO_REG;
                let mut best_score: u64 = 0;
                let mut best_first: u32 = 0;
                let mut best_last: u32 = 0;
                let check_pool = if csr_allowed {
                    pool
                } else {
                    caller | callee & used_csr
                };

                // Collect unique candidate blocks from read occurrences.
                tmp_insts.truncate(0);
                for oi in 0..tmp_occ_ids.len() {
                    let o = occs[tmp_occ_ids[oi] as usize];
                    if !o.is_wr {
                        let b = inst_blk[o.inst as usize];
                        if b != def_blk {
                            let mut seen = false;
                            for k in 0..tmp_insts.len() {
                                if tmp_insts[k] == b {
                                    seen = true;
                                    break;
                                }
                            }
                            if !seen {
                                tmp_insts.push(b);
                            }
                        }
                    }
                }
                sort_u32(&mut tmp_insts);

                for bi in 0..tmp_insts.len() {
                    let b = tmp_insts[bi];
                    let mut cnt: u32 = 0;
                    let mut fu: u32 = 0xFFFFFFFF;
                    let mut lu: u32 = 0;
                    for oi in 0..tmp_occ_ids.len() {
                        let o = occs[tmp_occ_ids[oi] as usize];
                        if !o.is_wr && inst_blk[o.inst as usize] == b {
                            cnt += 1;
                            if o.inst < fu {
                                fu = o.inst;
                            }
                            if o.inst > lu {
                                lu = o.inst;
                            }
                        }
                    }
                    if cnt < 2 {
                        continue;
                    }
                    let mut has_call = false;
                    for ci in fu..lu {
                        let cinst = f.insts[ci as usize];
                        if (cinst.fl & RAF_DEAD) != 0 || is_deleted_copy[ci as usize] {
                            continue;
                        }
                        if (cinst.fl & RAF_CALL) != 0 {
                            has_call = true;
                            break;
                        }
                    }
                    if has_call {
                        continue;
                    }
                    let blk = blocks[b as usize];
                    let freq: u64 = if blk.freq > 0 {
                        blk.freq
                    } else {
                        1u64
                    };
                    let score: u64 = freq * (1u64 + 8u64 * blk.loop_depth as u64) * cnt as u64;
                    if score > best_score {
                        let lu_end = split_read_end(f, &occs, &tmp_occ_ids, lu);
                        let hot_r = append_single_seg(&mut seg_pool, fu * 2, lu_end);
                        let hot_rc: u64 = freq.saturating_mul((1u64 + 8u64 * blk.loop_depth as u64).saturating_mul(cnt));
                        let hot_w = compute_weight(hot_rc, lu_end - fu * 2);
                        if range_can_allocate(
                            &seg_pool,
                            &reg_ranges,
                            &phys_segs,
                            &vregs,
                            hot_r,
                            hot_w,
                            check_pool,
                            &mut confs,
                        ) {
                            best_score = score;
                            best_blk = b;
                            best_first = fu;
                            best_last = lu;
                        }
                    }
                }

                if best_blk != NO_REG {
                    let vspill = if v.vspill_id != NO_REG {
                        v.vspill_id
                    } else {
                        let sid = vspill_range.len() as u32;
                        vspill_range.push(v.range);
                        vspill_fp.push(v.is_fp);
                        out.spills += 1;
                        sid
                    };

                    let hot_start = best_first * 2;
                    let hot_end = split_read_end(f, &occs, &tmp_occ_ids, best_last);
                    let hot_r = append_single_seg(&mut seg_pool, hot_start, hot_end);

                    let mut v_hot = empty_dyn_vreg();
                    v_hot.is_fp = v.is_fp;
                    v_hot.split_count = 3;
                    v_hot.orig_vreg = v.orig_vreg;
                    v_hot.range = hot_r;
                    v_hot.min_pos = hot_start;
                    v_hot.max_pos = hot_end;
                    v_hot.vspill_id = vspill;
                    v_hot.split_reload_inst = best_first;

                    let mut v_rest = empty_dyn_vreg();
                    v_rest.is_fp = v.is_fp;
                    v_rest.split_count = v.split_count + 1;
                    v_rest.orig_vreg = v.orig_vreg;
                    v_rest.def_inst = def_i;
                    v_rest.vspill_id = vspill;
                    v_rest.split_store_inst = def_i;

                    let mut rest_has_uses = false;
                    for oi in 0..tmp_occ_ids.len() {
                        let oid = tmp_occ_ids[oi];
                        let o = occs[oid as usize];
                        let b = inst_blk[o.inst as usize];
                        let blk = blocks[b as usize];
                        let freq = if blk.freq > 0 {
                            blk.freq
                        } else {
                            1u32
                        };
                        let rc: u64 = (freq as u64).saturating_mul(1u64 + 8u64 * blk.loop_depth as u64);
                        if !o.is_wr && b == best_blk {
                            occs[oid as usize].next = v_hot.occ_head;
                            v_hot.occ_head = oid;
                            v_hot.raw_cost = v_hot.raw_cost.saturating_add(rc);
                        } else {
                            if !o.is_wr {
                                rest_has_uses = true;
                            }
                            occs[oid as usize].next = v_rest.occ_head;
                            v_rest.occ_head = oid;
                            v_rest.raw_cost = v_rest.raw_cost.saturating_add(rc);
                        }
                    }

                    if !rest_has_uses {
                        let def_r = append_single_seg(&mut seg_pool, def_i * 2 + 1, def_i * 2 + 2);
                        v_rest.range = def_r;
                        v_rest.min_pos = def_i * 2 + 1;
                        v_rest.max_pos = def_i * 2 + 2;
                    } else {
                        v_rest.range = v.range;
                        v_rest.min_pos = v.min_pos;
                        v_rest.max_pos = v.max_pos;
                    }
                    v_hot.weight = compute_weight(v_hot.raw_cost, hot_end - hot_start);
                    v_rest.weight = compute_weight(v_rest.raw_cost, range_total_len(&seg_pool, v_rest.range));

                    let hot_id = vregs.len() as u32;
                    vregs.push(v_hot);
                    let rest_id = vregs.len() as u32;
                    vregs.push(v_rest);
                    vregs[vid as usize].spilled = true;
                    out.splits += 1;
                    heap_push(&mut heap, &vregs, hot_id);
                    heap_push(&mut heap, &vregs, rest_id);
                    did_split = true;
                }
            }

            // C.2b: Outlined dominated multi-block prefix split.
            let mut did_prefix_split = false;
            if !did_split && !all_in_def_blk && n_uses >= 1 && blocks[def_blk as usize].loop_depth == 0 {
                if !split_cfg_built {
                    build_split_cfg(f, &blocks, &mut pred_at, &mut preds, &mut has_jtbl_pred, &mut loop_in);
                    split_cfg_built = true;
                }
                let (ps_ok, ps_all) = try_prefix_split(
                    f,
                    &blocks,
                    &inst_blk,
                    &pred_at,
                    &preds,
                    &has_jtbl_pred,
                    &reg_ranges,
                    &tmp_occ_ids,
                    &mut tmp_insts,
                    &mut occs,
                    &mut seg_pool,
                    &mut phys_segs,
                    &mut vregs,
                    &mut vspill_range,
                    &mut vspill_fp,
                    &mut pref_sc,
                    vid,
                    def_i,
                    def_blk,
                    n_uses,
                    caller | callee & used_csr,
                    out,
                );
                if ps_ok {
                    did_prefix_split = true;
                    v = vregs[vid as usize];
                    if ps_all {
                        did_split = true;
                    }
                }
            }

            // C.3: Def-block call-free prefix split right before spilling: keep `v` in a free
            // caller-saved or already-used CSR from `def_i` through its last call-free read in
            // `def_blk`, storing once to `vspill` right after `def_i`, and spill only the
            // remaining post-call / other-block reads in Step E.
            if !did_split && !did_prefix_split && !all_in_def_blk && n_uses >= 1 {
                let dblk = blocks[def_blk as usize];
                let mut first_call: u32 = dblk.hi;
                for ci in def_i + 1..dblk.hi {
                    let cinst = f.insts[ci as usize];
                    if (cinst.fl & RAF_DEAD) != 0 || is_deleted_copy[ci as usize] {
                        continue;
                    }
                    if (cinst.fl & RAF_CALL) != 0 && cinst.clob != 0 {
                        first_call = ci;
                        break;
                    }
                }
                let mut pre_cnt: u32 = 0;
                let mut max_pre: u32 = def_i;
                let mut has_nonfold = false;
                let mut read_at_def = false;
                for oi in 0..tmp_occ_ids.len() {
                    let o = occs[tmp_occ_ids[oi] as usize];
                    if !o.is_wr {
                        if o.inst == def_i {
                            read_at_def = true;
                            break;
                        }
                        if inst_blk[o.inst as usize] == def_blk && o.inst > def_i && o.inst < first_call {
                            pre_cnt += 1;
                            if o.inst > max_pre {
                                max_pre = o.inst;
                            }
                            let rinst = f.insts[o.inst as usize];
                            if !cfg.allow_fold || rinst.fold_idx < 0 || o.op_idx != rinst.fold_idx as u8 || (rinst.fl & RAF_TIED) != 0 && o.op_idx == 0 {
                                has_nonfold = true;
                            }
                        }
                    }
                }
                if !read_at_def && (pre_cnt >= 2 || pre_cnt == 1 && has_nonfold) {
                    let pre_start = def_i * 2 + 1;
                    let pre_end = if (f.insts[max_pre as usize].fl & (RAF_TIED | RAF_EARLY_CLOB)) != 0 {
                        max_pre * 2 + 2
                    } else {
                        max_pre * 2 + 1
                    };
                    let pre_r = append_single_seg(&mut seg_pool, pre_start, pre_end);
                    let freq: u64 = if dblk.freq > 0 {
                        dblk.freq
                    } else {
                        1u64
                    };
                    let pre_rc: u64 = freq.saturating_mul(
                        (1u64 + 8u64 * dblk.loop_depth as u64).saturating_mul(pre_cnt as u64 + 1u64),
                    );
                    let pre_w = compute_weight(pre_rc, pre_end - pre_start);
                    let pre_pool = caller | callee & used_csr;
                    if range_can_allocate(
                        &seg_pool,
                        &reg_ranges,
                        &phys_segs,
                        &vregs,
                        pre_r,
                        pre_w,
                        pre_pool,
                        &mut confs,
                    ) {
                        let vspill = if v.vspill_id != NO_REG {
                            v.vspill_id
                        } else {
                            let sid = vspill_range.len() as u32;
                            vspill_range.push(v.range);
                            vspill_fp.push(v.is_fp);
                            vregs[vid as usize].vspill_id = sid;
                            out.spills += 1;
                            sid
                        };
                        let mut v_pre = empty_dyn_vreg();
                        v_pre.is_fp = v.is_fp;
                        v_pre.split_count = 3;
                        v_pre.orig_vreg = v.orig_vreg;
                        v_pre.def_inst = def_i;
                        v_pre.range = pre_r;
                        v_pre.min_pos = pre_start;
                        v_pre.max_pos = pre_end;
                        v_pre.vspill_id = vspill;
                        v_pre.split_store_inst = def_i;
                        v_pre.raw_cost = pre_rc;
                        v_pre.weight = pre_w;

                        let mut rest_head: u32 = NO_REG;
                        for oi in 0..tmp_occ_ids.len() {
                            let oid = tmp_occ_ids[oi];
                            let o = occs[oid as usize];
                            let in_pre = o.is_wr || inst_blk[o.inst as usize] == def_blk && o.inst > def_i && o.inst <= max_pre;
                            if in_pre {
                                occs[oid as usize].next = v_pre.occ_head;
                                v_pre.occ_head = oid;
                            } else {
                                occs[oid as usize].next = rest_head;
                                rest_head = oid;
                            }
                        }
                        let pre_id = vregs.len() as u32;
                        vregs.push(v_pre);
                        out.splits += 1;
                        heap_push(&mut heap, &vregs, pre_id);
                        v.vspill_id = vspill;
                        v.occ_head = rest_head;
                        vregs[vid as usize].vspill_id = vspill;
                        vregs[vid as usize].occ_head = rest_head;
                    }
                }
            }

            if did_split {
                continue;
            }
        }

        // C.4: Multi-def / loop-carried phi / arbitrary-CFG cold-call hole split: when a hot vreg
        // (loop-used or straight-line multi-use) fails allocation only because it crosses 1..=8
        // strictly colder clobbering calls, punch holes around those cold calls (`EDIT_STORE_BEFORE`
        // before each cold call's arg setup, `EDIT_RELOAD` after) so the vreg stays in a
        // caller-saved register on the hot path with zero hot-path stack ops.
        if cfg.allow_split && v.split_count == 0 && v.vspill_id == NO_REG && !v.is_remat && caller != 0 {
            let call_clob_check = if v.is_fp {
                caller
            } else {
                caller & ~(1u64 << 10 | 1u64 << 11)
            };
            tmp_occ_ids.truncate(0);
            let mut cur_o = v.occ_head;
            let mut max_use_freq: u32 = 0;
            let mut total_use_freq: u64 = 0;
            let mut has_loop_use = false;
            while cur_o != NO_REG {
                let o = occs[cur_o as usize];
                tmp_occ_ids.push(cur_o);
                let ob = blocks[inst_blk[o.inst as usize] as usize];
                let fq = if ob.freq > 0 {
                    ob.freq
                } else {
                    1u32
                };
                if fq > max_use_freq {
                    max_use_freq = fq;
                }
                total_use_freq += fq;
                if ob.loop_depth > 0 {
                    has_loop_use = true;
                }
                cur_o = o.next;
            }
            if has_loop_use && max_use_freq > 1 && call_clob_check != 0 && tmp_occ_ids.len() >= 1 {
                hole_stores.truncate(0);
                hole_reloads.truncate(0);
                let seg_save = seg_pool.len();
                let mut n_holes: u32 = 0;
                let mut total_hole_freq: u64 = 0;
                let mut holes_ok = true;
                for s_i in 0..v.range.len as usize {
                    if !holes_ok {
                        break;
                    }
                    let seg = seg_pool[v.range.off as usize + s_i];
                    let mut seg_s = seg.start;
                    let mut ci = seg.start / 2;
                    let ci_hi = ((seg.end + 1) / 2).min(ni as u32);
                    while ci < ci_hi {
                        let cinst = f.insts[ci as usize];
                        let is_clob = (cinst.fl & RAF_DEAD) == 0 && !is_deleted_copy[ci as usize] && (cinst.fl & RAF_CALL) != 0 && (cinst.clob & call_clob_check) != 0 && ci * 2 + 1 >= seg_s && ci * 2 + 1 < seg.end;
                        if !is_clob {
                            ci += 1;
                            continue;
                        }
                        let cb = inst_blk[ci as usize];
                        let blk = blocks[cb as usize];
                        let cfq = if blk.freq > 0 {
                            blk.freq
                        } else {
                            1u32
                        };
                        let cold_ok = if has_loop_use {
                            cfq < max_use_freq
                        } else {
                            cfq * 2 <= max_use_freq
                        };
                        if !cold_ok || n_holes >= 8 {
                            holes_ok = false;
                            break;
                        }
                        // Walk backwards over contiguous pre-call fixed-phys arg setup copies.
                        let mut scan = ci;
                        while scan > blk.lo && scan * 2 > seg_s {
                            let pi_idx = scan - 1;
                            let pinst = f.insts[pi_idx as usize];
                            if (pinst.fl & RAF_DEAD) != 0 || is_deleted_copy[pi_idx as usize] || is_remat_def_inst(
                                f,
                                pi_idx,
                            ) {
                                scan = pi_idx;
                                continue;
                            }
                            let is_arg_setup = pinst.nwr == 1 && pinst.wr[0] < VREG_BASE && (pinst.fl & (RAF_CALL | RAF_BRANCH)) == 0;
                            if !is_arg_setup {
                                break;
                            }
                            let mut touches_v = false;
                            for oi in 0..tmp_occ_ids.len() {
                                if occs[tmp_occ_ids[oi] as usize].inst == pi_idx {
                                    touches_v = true;
                                    break;
                                }
                            }
                            if touches_v {
                                break;
                            }
                            scan = pi_idx;
                        }
                        if scan * 2 < seg_s || (f.insts[scan as usize].fl & RAF_DEAD) != 0 || is_deleted_copy[scan as usize] {
                            holes_ok = false;
                            break;
                        }
                        // Advance `ri` past any adjacent cold clobbering calls and fixed-phys return copies.
                        let mut ri = ci + 1;
                        while ri < blk.hi && ri * 2 < seg.end {
                            let rinst = f.insts[ri as usize];
                            if (rinst.fl & RAF_DEAD) != 0 || is_deleted_copy[ri as usize] || is_remat_def_inst(f, ri) {
                                ri += 1;
                                continue;
                            }
                            let mut touches_v = false;
                            for oi in 0..tmp_occ_ids.len() {
                                if occs[tmp_occ_ids[oi] as usize].inst == ri {
                                    touches_v = true;
                                    break;
                                }
                            }
                            if touches_v {
                                break;
                            }
                            if (rinst.fl & RAF_CALL) != 0 && (rinst.clob & call_clob_check) != 0 {
                                n_holes += 1;
                                if n_holes > 8 {
                                    holes_ok = false;
                                    break;
                                }
                                ri += 1;
                                continue;
                            }
                            if (rinst.fl & RAF_COPY) != 0 && rinst.nrd == 1 && rinst.rd[0] < VREG_BASE {
                                ri += 1;
                                continue;
                            }
                            break;
                        }
                        if !holes_ok || ri >= blk.hi || ri * 2 >= seg.end || (f.insts[ri as usize].fl & RAF_DEAD) != 0 || is_deleted_copy[ri as usize] {
                            holes_ok = false;
                            break;
                        }
                        // Verify no occurrence of `v` falls inside `[scan, ri)`.
                        for oi in 0..tmp_occ_ids.len() {
                            let oinst = occs[tmp_occ_ids[oi] as usize].inst;
                            if oinst >= scan && oinst < ri {
                                holes_ok = false;
                                break;
                            }
                        }
                        if !holes_ok {
                            break;
                        }
                        n_holes += 1;
                        total_hole_freq += cfq;
                        let st_end = scan * 2;
                        if hole_reloads.len() > 0 && hole_reloads[hole_reloads.len() - 1] == scan && st_end == seg_s {
                            // Back-to-back cold calls in the same block: extend the previous hole across
                            // this call instead of reloading and immediately re-storing at `scan`.
                            hole_reloads[hole_reloads.len() - 1] = ri;
                        } else {
                            if st_end > seg_s {
                                seg_pool.push(Segment { start: seg_s, end: st_end });
                            }
                            hole_stores.push(scan | 0x80000000u32);
                            hole_reloads.push(ri);
                        }
                        seg_s = ri * 2;
                        ci = ri;
                    }
                    if !holes_ok {
                        break;
                    }
                    if seg.end > seg_s {
                        seg_pool.push(Segment { start: seg_s, end: seg.end });
                    }
                }
                if holes_ok && n_holes >= 1 && (has_loop_use || total_hole_freq * 2 < total_use_freq) && seg_pool.len() > seg_save {
                    let raw_r = Range { off: seg_save as u32, len: (seg_pool.len() - seg_save) as u32 };
                    let nlen = sort_and_coalesce_range(&mut seg_pool, raw_r);
                    let hot_r = Range { off: seg_save as u32, len: nlen };
                    if range_has_free_reg(&seg_pool, &reg_ranges, &phys_segs, hot_r, caller) {
                        let vspill = if v.vspill_id != NO_REG {
                            v.vspill_id
                        } else {
                            let sid = vspill_range.len() as u32;
                            vspill_range.push(v.range);
                            vspill_fp.push(v.is_fp);
                            vregs[vid as usize].vspill_id = sid;
                            out.spills += 1;
                            sid
                        };
                        let st_lo = split_stores.len() as u32;
                        for k in 0..hole_stores.len() {
                            split_stores.push(hole_stores[k]);
                        }
                        let st_hi = split_stores.len() as u32;
                        let rl_lo = split_reloads.len() as u32;
                        for k in 0..hole_reloads.len() {
                            split_reloads.push(hole_reloads[k]);
                        }
                        let rl_hi = split_reloads.len() as u32;
                        let mut v_hot = empty_dyn_vreg();
                        v_hot.is_fp = v.is_fp;
                        v_hot.split_count = 3;
                        v_hot.has_coalesced = v.has_coalesced;
                        v_hot.orig_vreg = v.orig_vreg;
                        v_hot.range = hot_r;
                        v_hot.min_pos = seg_pool[seg_save].start;
                        v_hot.max_pos = seg_pool[seg_save + nlen as usize - 1].end;
                        v_hot.vspill_id = vspill;
                        v_hot.extra_stores_lo = st_lo;
                        v_hot.extra_stores_hi = st_hi;
                        v_hot.extra_reloads_lo = rl_lo;
                        v_hot.extra_reloads_hi = rl_hi;
                        v_hot.occ_head = v.occ_head;
                        v_hot.raw_cost = v.raw_cost;
                        v_hot.weight = compute_weight(v_hot.raw_cost, range_total_len(&seg_pool, hot_r));
                        let hot_id = vregs.len() as u32;
                        vregs.push(v_hot);
                        vregs[vid as usize].spilled = true;
                        vregs[vid as usize].occ_head = NO_REG;
                        out.splits += 1;
                        heap_push(&mut heap, &vregs, hot_id);
                        continue;
                    }
                }
                seg_pool.truncate(seg_save);
            }
        }

        // --- Step D: Rematerialization (never allocate a spill slot) ---
        if cfg.allow_remat && v.is_remat {
            vregs[vid as usize].rematted = true;
            // Delete the original pure defining instruction if safe.
            if v.def_inst != NO_REG {
                let di = v.def_inst as usize;
                let dinst = f.insts[di];
                if dinst.nwr == 1 && (dinst.fl & (RAF_VOLATILE | RAF_WFLAGS | RAF_CALL | RAF_BRANCH)) == 0 {
                    is_deleted_copy[di] = true;
                }
            }
            // Collect unique read instructions in ascending order.
            tmp_insts.truncate(0);
            tmp_occ_ids.truncate(0);
            let mut cur_o = v.occ_head;
            while cur_o != NO_REG {
                let o = occs[cur_o as usize];
                if !o.is_wr {
                    tmp_occ_ids.push(cur_o);
                    let mut seen = false;
                    for k in 0..tmp_insts.len() {
                        if tmp_insts[k] == o.inst {
                            seen = true;
                            break;
                        }
                    }
                    if !seen {
                        tmp_insts.push(o.inst);
                    }
                }
                cur_o = o.next;
            }
            sort_u32(&mut tmp_insts);

            for ii in 0..tmp_insts.len() {
                let inst_i = tmp_insts[ii];
                let mut tv = empty_dyn_vreg();
                tv.is_fp = v.is_fp;
                tv.is_split_local = true;
                tv.split_count = 3;
                tv.orig_vreg = v.orig_vreg;
                let mut min_op: u8 = 4;
                for oi in 0..tmp_occ_ids.len() {
                    let oid = tmp_occ_ids[oi];
                    let o = occs[oid as usize];
                    if o.inst == inst_i {
                        if o.op_idx < min_op {
                            min_op = o.op_idx;
                        }
                        occs[oid as usize].next = tv.occ_head;
                        tv.occ_head = oid;
                    }
                }
                let r_end = if (f.insts[inst_i as usize].fl & RAF_EARLY_CLOB) != 0 || (f.insts[inst_i as usize].fl & RAF_TIED) != 0 && min_op >= 1 {
                    inst_i * 2 + 2
                } else {
                    inst_i * 2 + 1
                };
                let r = append_single_seg(&mut seg_pool, inst_i * 2, r_end);
                tv.range = r;
                tv.min_pos = inst_i * 2;
                tv.max_pos = r_end;
                tv.weight = WEIGHT_LOCAL;
                tv.local_edit_kind = EDIT_REMAT;
                tv.local_edit_inst = inst_i;
                tv.local_edit_op_idx = if min_op < 4 {
                    min_op
                } else {
                    0
                };
                let tid = vregs.len() as u32;
                vregs.push(tv);
                heap_push(&mut heap, &vregs, tid);
                out.remats += 1;
            }
            continue;
        }

        // --- Step E: Spill with Memory-Operand Folding + Tiny Local Reload/Store Vregs ---
        vregs[vid as usize].spilled = true;
        let vspill = if v.vspill_id != NO_REG {
            v.vspill_id
        } else {
            let sid = vspill_range.len() as u32;
            vspill_range.push(v.range);
            vspill_fp.push(v.is_fp);
            vregs[vid as usize].vspill_id = sid;
            out.spills += 1;
            sid
        };

        tmp_insts.truncate(0);
        tmp_occ_ids.truncate(0);
        let mut cur_o = v.occ_head;
        while cur_o != NO_REG {
            let o = occs[cur_o as usize];
            tmp_occ_ids.push(cur_o);
            let mut seen = false;
            for k in 0..tmp_insts.len() {
                if tmp_insts[k] == o.inst {
                    seen = true;
                    break;
                }
            }
            if !seen {
                tmp_insts.push(o.inst);
            }
            cur_o = o.next;
        }
        sort_u32(&mut tmp_insts);

        for ii in 0..tmp_insts.len() {
            let inst_i = tmp_insts[ii];
            let inst = f.insts[inst_i as usize];
            let mut rd_mask: u8 = 0;
            let mut wr_mask: u8 = 0;
            for oi in 0..tmp_occ_ids.len() {
                let o = occs[tmp_occ_ids[oi] as usize];
                if o.inst == inst_i {
                    if o.is_wr {
                        wr_mask |= 1u8 << o.op_idx;
                    } else {
                        rd_mask |= 1u8 << o.op_idx;
                    }
                }
            }

            // Fold eligible read operand into `[rsp + slot]`.
            let mut folded_k: i8 = -1;
            if cfg.allow_fold && inst.fold_idx >= 0 {
                let fk = inst.fold_idx as u8;
                if fk < 4 && (rd_mask >> fk & 1u8) != 0 && !((inst.fl & RAF_TIED) != 0 && fk == 0) {
                    let mut fold_oid: u32 = NO_REG;
                    for oi in 0..tmp_occ_ids.len() {
                        let oid = tmp_occ_ids[oi];
                        let o = occs[oid as usize];
                        if o.inst == inst_i && !o.is_wr && o.op_idx == fk {
                            fold_oid = oid;
                            break;
                        }
                    }
                    if fold_oid != NO_REG {
                        folded_k = inst.fold_idx;
                        pending_folds.push(
                            PendingFold {
                                inst: inst_i,
                                op_idx: fk,
                                is_fp: v.is_fp,
                                vspill: vspill,
                                occ_id: fold_oid,
                                orig_vreg: v.orig_vreg,
                            },
                        );
                        out.folded += 1;
                        rd_mask &= ~(1u8 << fk);
                    }
                }
            }

            let tied_both = (inst.fl & RAF_TIED) != 0 && (rd_mask & 1u8) != 0 && (wr_mask & 1u8) != 0;
            if tied_both {
                let mut tv = empty_dyn_vreg();
                tv.is_fp = v.is_fp;
                tv.is_split_local = true;
                tv.split_count = 3;
                tv.orig_vreg = v.orig_vreg;
                let r = append_single_seg(&mut seg_pool, inst_i * 2, inst_i * 2 + 2);
                tv.range = r;
                tv.min_pos = inst_i * 2;
                tv.max_pos = inst_i * 2 + 2;
                tv.weight = WEIGHT_LOCAL;
                tv.vspill_id = vspill;
                tv.local_edit_kind = LOCAL_RELOAD_AND_STORE;
                tv.local_edit_inst = inst_i;
                tv.local_edit_op_idx = 0;
                for oi in 0..tmp_occ_ids.len() {
                    let oid = tmp_occ_ids[oi];
                    let o = occs[oid as usize];
                    if o.inst == inst_i && (o.is_wr || o.op_idx as i8 != folded_k) {
                        occs[oid as usize].next = tv.occ_head;
                        tv.occ_head = oid;
                    }
                }
                let tid = vregs.len() as u32;
                vregs.push(tv);
                heap_push(&mut heap, &vregs, tid);
            } else {
                if rd_mask != 0 {
                    let mut min_rk: u8 = 4;
                    let mut tv = empty_dyn_vreg();
                    tv.is_fp = v.is_fp;
                    tv.is_split_local = true;
                    tv.split_count = 3;
                    tv.orig_vreg = v.orig_vreg;
                    let rd_end = if (inst.fl & RAF_EARLY_CLOB) != 0 || (inst.fl & RAF_TIED) != 0 && (rd_mask & ~1u8) != 0 {
                        inst_i * 2 + 2
                    } else {
                        inst_i * 2 + 1
                    };
                    let r = append_single_seg(&mut seg_pool, inst_i * 2, rd_end);
                    tv.range = r;
                    tv.min_pos = inst_i * 2;
                    tv.max_pos = rd_end;
                    tv.weight = WEIGHT_LOCAL;
                    tv.vspill_id = vspill;
                    tv.local_edit_kind = EDIT_RELOAD;
                    tv.local_edit_inst = inst_i;
                    for oi in 0..tmp_occ_ids.len() {
                        let oid = tmp_occ_ids[oi];
                        let o = occs[oid as usize];
                        if o.inst == inst_i && !o.is_wr && o.op_idx as i8 != folded_k {
                            if o.op_idx < min_rk {
                                min_rk = o.op_idx;
                            }
                            occs[oid as usize].next = tv.occ_head;
                            tv.occ_head = oid;
                        }
                    }
                    tv.local_edit_op_idx = if min_rk < 4 {
                        min_rk
                    } else {
                        0
                    };
                    let tid = vregs.len() as u32;
                    vregs.push(tv);
                    heap_push(&mut heap, &vregs, tid);
                }
                if wr_mask != 0 {
                    let mut min_wk: u8 = 2;
                    let mut tv = empty_dyn_vreg();
                    tv.is_fp = v.is_fp;
                    tv.is_split_local = true;
                    tv.split_count = 3;
                    tv.orig_vreg = v.orig_vreg;
                    let r = append_single_seg(&mut seg_pool, inst_i * 2 + 1, inst_i * 2 + 2);
                    tv.range = r;
                    tv.min_pos = inst_i * 2 + 1;
                    tv.max_pos = inst_i * 2 + 2;
                    tv.weight = WEIGHT_LOCAL;
                    tv.vspill_id = vspill;
                    tv.local_edit_kind = EDIT_STORE;
                    tv.local_edit_inst = inst_i;
                    for oi in 0..tmp_occ_ids.len() {
                        let oid = tmp_occ_ids[oi];
                        let o = occs[oid as usize];
                        if o.inst == inst_i && o.is_wr {
                            if o.op_idx < min_wk {
                                min_wk = o.op_idx;
                            }
                            occs[oid as usize].next = tv.occ_head;
                            tv.occ_head = oid;
                        }
                    }
                    tv.local_edit_op_idx = if min_wk < 2 {
                        min_wk
                    } else {
                        0
                    };
                    // Hint tied or copy spilled def toward `rd[0]`'s register to avoid unnecessary copies/collisions.
                    if (inst.fl & (RAF_TIED | RAF_COPY)) != 0 && (wr_mask & 1u8) != 0 && inst.nrd >= 1 {
                        let r0 = inst.rd[0];
                        if r0 < VREG_BASE {
                            add_hint(&mut tv, r0 as u8, 100);
                        } else if r0 != NO_REG {
                            let c0 = uf_find(&mut uf_parent, r0 - VREG_BASE);
                            let p0 = vregs[c0 as usize].assigned_phys;
                            if p0 < 48 {
                                add_hint(&mut tv, p0, 100);
                            }
                        }
                    }
                    let tid = vregs.len() as u32;
                    vregs.push(tv);
                    heap_push(&mut heap, &vregs, tid);
                }
            }
        }
    }

    // Stage 4b + Stage 5: Post-allocation spill promotion & spill-slot coloring (only when spills exist).
    let mut vspill_color = Vector::<u32>::new();
    if vspill_range.len() > 0 {
        promote_and_color_spills(
            f,
            cfg,
            out,
            &mut vregs,
            &seg_pool,
            &mut occs,
            &reg_ranges,
            &mut phys_segs,
            &mut vspill_range,
            &vspill_fp,
            &mut pending_folds,
            &mut confs,
            has_no_csr,
            has_no_upper,
            used_csr,
            &mut vspill_color,
        );
    }

    // Populate `out.inst_rd` and `out.inst_wr` and materialize edits.
    out.inst_rd.reserve(ni);
    out.inst_wr.reserve(ni);
    for i in 0..ni {
        let inst = f.insts[i];
        let mut rda: [u8; 4] = [PHYS_NONE; 4];
        let mut wra: [u8; 2] = [PHYS_NONE; 2];
        if (inst.fl & RAF_DEAD) == 0 {
            for k in 0..inst.nrd as usize {
                if inst.rd[k] < VREG_BASE {
                    rda[k] = inst.rd[k] as u8;
                }
            }
            for k in 0..inst.nwr as usize {
                if inst.wr[k] < VREG_BASE {
                    wra[k] = inst.wr[k] as u8;
                }
            }
        }
        out.inst_rd.push(rda);
        out.inst_wr.push(wra);
    }

    let mut inst_has_edit = Vector::<bool>::new();
    inst_has_edit.resize_default(ni);

    for i in 0..pending_folds.len() {
        let pf = pending_folds[i];
        if pf.vspill == NO_REG {
            continue;
        }
        let slot = vspill_color[pf.vspill as usize];
        out.inst_rd[pf.inst as usize][pf.op_idx as usize] = PHYS_FOLDED;
        inst_has_edit[pf.inst as usize] = true;
        out.edits.push(
            RaEdit {
                inst: pf.inst,
                kind: EDIT_FOLD_MEM,
                op_idx: pf.op_idx,
                phys: PHYS_FOLDED,
                phys2: PHYS_NONE,
                is_fp: pf.is_fp,
                slot: slot,
                vreg: pf.orig_vreg,
            },
        );
    }

    for vid in 0..vregs.len() {
        let v = vregs[vid];
        if v.assigned_phys == PHYS_NONE {
            continue;
        }
        let p = v.assigned_phys;
        let mut cur_o = v.occ_head;
        while cur_o != NO_REG {
            let o = occs[cur_o as usize];
            if o.is_wr {
                out.inst_wr[o.inst as usize][o.op_idx as usize] = p;
            } else {
                out.inst_rd[o.inst as usize][o.op_idx as usize] = p;
            }
            cur_o = o.next;
        }
        if v.split_store_inst != NO_REG {
            let slot = vspill_color[v.vspill_id as usize];
            inst_has_edit[v.split_store_inst as usize] = true;
            out.edits.push(
                RaEdit {
                    inst: v.split_store_inst,
                    kind: EDIT_STORE,
                    op_idx: 0,
                    phys: p,
                    phys2: PHYS_NONE,
                    is_fp: v.is_fp,
                    slot: slot,
                    vreg: v.orig_vreg,
                },
            );
        }
        if v.split_reload_inst != NO_REG {
            let slot = vspill_color[v.vspill_id as usize];
            inst_has_edit[v.split_reload_inst as usize] = true;
            out.edits.push(
                RaEdit {
                    inst: v.split_reload_inst,
                    kind: EDIT_RELOAD,
                    op_idx: 0,
                    phys: p,
                    phys2: PHYS_NONE,
                    is_fp: v.is_fp,
                    slot: slot,
                    vreg: v.orig_vreg,
                },
            );
        }
        if v.extra_stores_lo < v.extra_stores_hi {
            let slot = vspill_color[v.vspill_id as usize];
            for sk in v.extra_stores_lo..v.extra_stores_hi {
                let raw_s = split_stores[sk as usize];
                let is_before = (raw_s & 0x80000000u32) != 0;
                let sinst = raw_s & 0x7FFFFFFFu32;
                inst_has_edit[sinst as usize] = true;
                out.edits.push(
                    RaEdit {
                        inst: sinst,
                        kind: if is_before {
                            EDIT_STORE_BEFORE
                        } else {
                            EDIT_STORE
                        },
                        op_idx: 0,
                        phys: p,
                        phys2: PHYS_NONE,
                        is_fp: v.is_fp,
                        slot: slot,
                        vreg: v.orig_vreg,
                    },
                );
            }
        }
        if v.extra_reloads_lo < v.extra_reloads_hi {
            let slot = vspill_color[v.vspill_id as usize];
            for rk in v.extra_reloads_lo..v.extra_reloads_hi {
                let rinst = split_reloads[rk as usize];
                inst_has_edit[rinst as usize] = true;
                out.edits.push(
                    RaEdit {
                        inst: rinst,
                        kind: EDIT_RELOAD,
                        op_idx: 0,
                        phys: p,
                        phys2: PHYS_NONE,
                        is_fp: v.is_fp,
                        slot: slot,
                        vreg: v.orig_vreg,
                    },
                );
            }
        }
        if v.local_edit_kind == EDIT_RELOAD {
            let slot = vspill_color[v.vspill_id as usize];
            inst_has_edit[v.local_edit_inst as usize] = true;
            out.edits.push(
                RaEdit {
                    inst: v.local_edit_inst,
                    kind: EDIT_RELOAD,
                    op_idx: v.local_edit_op_idx,
                    phys: p,
                    phys2: PHYS_NONE,
                    is_fp: v.is_fp,
                    slot: slot,
                    vreg: v.orig_vreg,
                },
            );
        } else if v.local_edit_kind == EDIT_STORE {
            let slot = vspill_color[v.vspill_id as usize];
            inst_has_edit[v.local_edit_inst as usize] = true;
            out.edits.push(
                RaEdit {
                    inst: v.local_edit_inst,
                    kind: EDIT_STORE,
                    op_idx: v.local_edit_op_idx,
                    phys: p,
                    phys2: PHYS_NONE,
                    is_fp: v.is_fp,
                    slot: slot,
                    vreg: v.orig_vreg,
                },
            );
        } else if v.local_edit_kind == LOCAL_RELOAD_AND_STORE {
            let slot = vspill_color[v.vspill_id as usize];
            inst_has_edit[v.local_edit_inst as usize] = true;
            out.edits.push(
                RaEdit {
                    inst: v.local_edit_inst,
                    kind: EDIT_RELOAD,
                    op_idx: 0,
                    phys: p,
                    phys2: PHYS_NONE,
                    is_fp: v.is_fp,
                    slot: slot,
                    vreg: v.orig_vreg,
                },
            );
            out.edits.push(
                RaEdit {
                    inst: v.local_edit_inst,
                    kind: EDIT_STORE,
                    op_idx: 0,
                    phys: p,
                    phys2: PHYS_NONE,
                    is_fp: v.is_fp,
                    slot: slot,
                    vreg: v.orig_vreg,
                },
            );
        } else if v.local_edit_kind == EDIT_REMAT {
            inst_has_edit[v.local_edit_inst as usize] = true;
            out.edits.push(
                RaEdit {
                    inst: v.local_edit_inst,
                    kind: EDIT_REMAT,
                    op_idx: v.local_edit_op_idx,
                    phys: p,
                    phys2: PHYS_NONE,
                    is_fp: v.is_fp,
                    slot: 0,
                    vreg: v.orig_vreg,
                },
            );
        }
    }

    // Delete physical-register-hinted `RAF_COPY` instructions whose src and dst landed in the same reg.
    for i in 0..ni {
        let inst = f.insts[i];
        if (inst.fl & RAF_DEAD) != 0 || is_deleted_copy[i] || inst_has_edit[i] {
            continue;
        }
        if (inst.fl & RAF_COPY) != 0 && inst.nwr == 1 && inst.nrd == 1 {
            let wp = out.inst_wr[i][0];
            let rp = out.inst_rd[i][0];
            if wp < 48 && wp == rp {
                is_deleted_copy[i] = true;
                out.coalesced += 1;
            }
        }
    }

    for i in 0..ni {
        if is_deleted_copy[i] {
            out.edits.push(
                RaEdit {
                    inst: i as u32,
                    kind: EDIT_DEL_COPY,
                    op_idx: 0,
                    phys: PHYS_NONE,
                    phys2: PHYS_NONE,
                    is_fp: (f.insts[i].fl & RAF_FP) != 0,
                    slot: 0,
                    vreg: NO_REG,
                },
            );
        }
    }

    // Stage 4: Two-Address Tied Operand Enforcement (`RAF_TIED`).
    if !enforce_tied_ops(f, cfg, out, &is_deleted_copy, &seg_pool, &reg_ranges, &phys_segs, &mut used_csr) {
        return false;
    }

    // Compute exact `used_regs` and `used_csr`.
    let mut all_used: u64 = 0;
    let mut written_regs: u64 = 0;
    for i in 0..ni {
        let inst = f.insts[i];
        if (inst.fl & RAF_DEAD) != 0 || is_deleted_copy[i] {
            continue;
        }
        for k in 0..inst.nrd as usize {
            let p = out.inst_rd[i][k];
            if p < 48 {
                all_used |= 1u64 << p;
            }
        }
        for k in 0..inst.nwr as usize {
            let p = out.inst_wr[i][k];
            if p < 48 {
                all_used |= 1u64 << p;
                written_regs |= 1u64 << p;
            }
        }
    }
    for i in 0..out.edits.len() {
        let e = out.edits[i];
        if e.phys < 48 {
            all_used |= 1u64 << e.phys;
            if e.kind == EDIT_RELOAD || e.kind == EDIT_REMAT || e.kind == EDIT_COPY {
                written_regs |= 1u64 << e.phys;
            }
        }
        if e.kind == EDIT_COPY && e.phys2 < 48 {
            all_used |= 1u64 << e.phys2;
        }
    }
    out.used_regs = all_used;
    out.used_csr = written_regs & (cfg.gp_callee | cfg.fp_callee);

    // Stage 6: Deterministic edit sorting & canonical operand rewrite on `f`.
    sort_edits(&mut out.edits);

    for i in 0..ni {
        if (f.insts[i].fl & RAF_DEAD) != 0 {
            continue;
        }
        for k in 0..f.insts[i].nrd as usize {
            let r = f.insts[i].rd[k];
            if r >= VREG_BASE && r != NO_REG {
                let c = uf_find(&mut uf_parent, r - VREG_BASE);
                f.insts[i].rd[k] = VREG_BASE + c;
            }
        }
        for k in 0..f.insts[i].nwr as usize {
            let r = f.insts[i].wr[k];
            if r >= VREG_BASE && r != NO_REG {
                let c = uf_find(&mut uf_parent, r - VREG_BASE);
                f.insts[i].wr[k] = VREG_BASE + c;
            }
        }
    }

    return true;
}

// Abstract value tag for forward CFG semantic verification.
const VAL_UNVISITED: u32 = 0xFFFFFFFD;
const VAL_EMPTY: u32 = 0xFFFFFFFE;
const VAL_CONFLICT: u32 = 0xFFFFFFFF;

const fn val_meet(a: u32, b: u32) u32 {
    if a == VAL_UNVISITED {
        return b;
    }
    if b == VAL_UNVISITED {
        return a;
    }
    if a == b {
        return a;
    }
    return VAL_CONFLICT;
}

pub(package) fn verify(f: &RaFunc, res: &RaResult, cfg: &RaConfig) bool {
    return verify_code(f, res, cfg) == 0;
}

pub(package) fn verify_code(f: &RaFunc, res: &RaResult, cfg: &RaConfig) u32 {
    let ni = f.insts.len();
    if ni == 0 {
        return if res.inst_rd.len() == 0 && res.inst_wr.len() == 0 && res.edits.len() == 0 {
            0u32
        } else {
            1u32
        };
    }
    if res.inst_rd.len() != ni || res.inst_wr.len() != ni {
        return 2;
    }
    let nv = f.nvregs as usize;
    if f.vreg_fp.len() < nv || f.vreg_remat.len() < nv {
        return 3;
    }

    // 1. Verify spill slot layout & non-overlap.
    let nslots = res.num_slots as usize;
    if res.slot_size.len() != nslots || res.slot_off.len() != nslots {
        return 4;
    }
    for s in 0..nslots {
        let sz = res.slot_size[s];
        let off = res.slot_off[s];
        if sz != 8 && sz != 16 && sz != 32 && sz != 64 {
            return 5;
        }
        if off % sz as u32 != 0 {
            return 6;
        }
        if off + sz as u32 > res.spill_bytes {
            return 7;
        }
        for s2 in s + 1..nslots {
            let off2 = res.slot_off[s2];
            let sz2 = res.slot_size[s2] as u32;
            if off < off2 + sz2 && off2 < off + sz as u32 {
                return 8;
            }
        }
    }

    // 2. Verify edit ordering, bounds, and index edits by instruction.
    let mut is_del = Vector::<bool>::new();
    is_del.resize_default(ni);
    let mut fold_slot = Vector::<[u32; 4]>::new();
    fold_slot.reserve(ni);
    for _i in 0..ni {
        fold_slot.push([NO_REG; 4]);
    }
    let mut edit_lo = Vector::<u32>::new();
    let mut edit_hi = Vector::<u32>::new();
    edit_lo.resize_default(ni);
    edit_hi.resize_default(ni);

    let ne = res.edits.len();
    for ei in 0..ne {
        let e = res.edits[ei];
        if ei > 0 && !edit_order_ok(res.edits[ei - 1], e) {
            return 10;
        }
        if e.inst as usize >= ni {
            return 11;
        }
        let ii = e.inst as usize;
        if edit_hi[ii] == 0 {
            edit_lo[ii] = ei as u32;
        }
        edit_hi[ii] = (ei + 1) as u32;

        if e.kind == EDIT_RELOAD || e.kind == EDIT_STORE || e.kind == EDIT_STORE_BEFORE {
            if e.phys >= 48 || e.phys >= 16 != e.is_fp || e.slot >= res.num_slots {
                return 12;
            }
            let ssz = res.slot_size[e.slot as usize];
            let ok_sz = if e.is_fp {
                ssz == 16 || ssz == 32 || ssz == 64
            } else {
                ssz == 8
            };
            if !ok_sz {
                return 13;
            }
        } else if e.kind == EDIT_REMAT {
            if e.phys >= 48 || e.phys >= 16 != e.is_fp {
                return 14;
            }
            if e.vreg as usize >= nv || !f.vreg_remat[e.vreg as usize] || f.vreg_fp[e.vreg as usize] != e.is_fp {
                return 15;
            }
        } else if e.kind == EDIT_COPY {
            if e.phys >= 48 || e.phys2 >= 48 || e.phys >= 16 != e.is_fp || e.phys2 >= 16 != e.is_fp {
                return 16;
            }
        } else if e.kind == EDIT_FOLD_MEM {
            let inst = f.insts[ii];
            if e.op_idx >= inst.nrd || e.slot >= res.num_slots {
                return 17;
            }
            if inst.fold_idx != e.op_idx as i8 || (inst.fl & RAF_TIED) != 0 && e.op_idx == 0 {
                return 18;
            }
            fold_slot[ii][e.op_idx as usize] = e.slot;
        } else if e.kind == EDIT_DEL_COPY {
            let inst = f.insts[ii];
            let ok_copy = (inst.fl & RAF_COPY) != 0;
            let ok_remat = (inst.fl & RAF_REMAT) != 0 || inst.nwr == 1 && inst.wr[0] >= VREG_BASE && inst.wr[0] != NO_REG && (inst.wr[0] - VREG_BASE) as usize < nv && f.vreg_remat[(inst.wr[0] - VREG_BASE) as usize];
            if !ok_copy && !ok_remat {
                return 19;
            }
            is_del[ii] = true;
        } else {
            return 20;
        }
    }

    // 3. Per-instruction operand validity, class/pool membership, and `RAF_TIED` check.
    let mut has_def = Vector::<bool>::new();
    has_def.resize_default(nv);
    for i in 0..ni {
        let inst = f.insts[i];
        if (inst.fl & RAF_DEAD) != 0 {
            continue;
        }
        if is_del[i] {
            if (inst.fl & RAF_COPY) != 0 && inst.nwr >= 1 && inst.wr[0] >= VREG_BASE && inst.wr[0] != NO_REG {
                let dv = (inst.wr[0] - VREG_BASE) as usize;
                if dv < nv {
                    has_def[dv] = true;
                }
            }
            continue;
        }
        for k in 0..inst.nrd as usize {
            let orig = inst.rd[k];
            if orig == NO_REG {
                continue;
            }
            let p = res.inst_rd[i][k];
            if p == PHYS_FOLDED {
                if fold_slot[i][k] == NO_REG || inst.fold_idx != k as i8 || (inst.fl & RAF_TIED) != 0 && k == 0 {
                    return 21;
                }
            } else {
                if p >= 48 {
                    return 22;
                }
                if orig >= VREG_BASE {
                    let v = (orig - VREG_BASE) as usize;
                    if v >= nv || p >= 16 != f.vreg_fp[v] {
                        return 23;
                    }
                    let pool = if f.vreg_fp[v] {
                        cfg.fp_alloc
                    } else {
                        cfg.gp_alloc
                    };
                    if (pool >> p & 1u64) == 0 {
                        return 24;
                    }
                    let tied_cold_dst = (inst.fl & RAF_TIED) != 0 && k == 0 && inst.wr[0] >= VREG_BASE && inst.wr[0] != NO_REG && f.vreg_no_csr.len() == nv && !f.vreg_no_csr[(inst.wr[0] - VREG_BASE) as usize];
                    if !tied_cold_dst && f.vreg_no_csr.len() == nv && f.vreg_no_csr[v] {
                        let callee_m = if f.vreg_fp[v] {
                            cfg.fp_callee
                        } else {
                            cfg.gp_callee
                        };
                        if (callee_m >> p & 1u64) != 0 {
                            return 41;
                        }
                    }
                    if f.vreg_no_upper.len() == nv && f.vreg_fp[v] && f.vreg_no_upper[v] && p >= 32 {
                        return 42;
                    }
                } else {
                    // Fixed physical read must match `orig` unless rewritten by a tied `EDIT_COPY` on `k == 0`.
                    if p != orig as u8 && !((inst.fl & RAF_TIED) != 0 && k == 0) {
                        return 25;
                    }
                }
            }
        }
        for k in 0..inst.nwr as usize {
            let orig = inst.wr[k];
            if orig == NO_REG {
                continue;
            }
            let p = res.inst_wr[i][k];
            if p >= 48 {
                return 26;
            }
            if orig >= VREG_BASE {
                let v = (orig - VREG_BASE) as usize;
                if v >= nv || p >= 16 != f.vreg_fp[v] {
                    return 27;
                }
                let pool = if f.vreg_fp[v] {
                    cfg.fp_alloc
                } else {
                    cfg.gp_alloc
                };
                if (pool >> p & 1u64) == 0 {
                    return 28;
                }
                if f.vreg_no_csr.len() == nv && f.vreg_no_csr[v] {
                    let callee_m = if f.vreg_fp[v] {
                        cfg.fp_callee
                    } else {
                        cfg.gp_callee
                    };
                    if (callee_m >> p & 1u64) != 0 {
                        return 41;
                    }
                }
                if f.vreg_no_upper.len() == nv && f.vreg_fp[v] && f.vreg_no_upper[v] && p >= 32 {
                    return 42;
                }
                has_def[v] = true;
            } else if p != orig as u8 {
                return 29;
            }
        }
        if (inst.fl & RAF_TIED) != 0 && inst.nwr >= 1 && inst.nrd >= 1 {
            if res.inst_wr[i][0] >= 48 || res.inst_wr[i][0] != res.inst_rd[i][0] {
                return 30;
            }
        }
        if (inst.fl & RAF_EARLY_CLOB) != 0 {
            let mut forbid: u64 = (inst.clob | inst.fix_wr) & PHYS_MASK;
            for kw in 0..inst.nwr as usize {
                let pw = res.inst_wr[i][kw];
                if pw < 48 {
                    forbid |= 1u64 << pw;
                }
            }
            for kr in 0..inst.nrd as usize {
                let pr = res.inst_rd[i][kr];
                if pr < 48 && (forbid >> pr & 1u64) != 0 {
                    return 33;
                }
            }
        }
        // Distinct operands read or written simultaneously must occupy distinct registers.
        for k1 in 0..inst.nwr as usize {
            for k2 in k1 + 1..inst.nwr as usize {
                if inst.wr[k1] != NO_REG && inst.wr[k2] != NO_REG && inst.wr[k1] != inst.wr[k2] {
                    if res.inst_wr[i][k1] == res.inst_wr[i][k2] {
                        return 31;
                    }
                }
            }
        }
        for k1 in 0..inst.nrd as usize {
            for k2 in k1 + 1..inst.nrd as usize {
                if inst.rd[k1] != NO_REG && inst.rd[k2] != NO_REG && inst.rd[k1] != inst.rd[k2] {
                    let p1 = res.inst_rd[i][k1];
                    let p2 = res.inst_rd[i][k2];
                    if p1 < 48 && p2 < 48 && p1 == p2 {
                        return 32;
                    }
                }
            }
        }
    }

    // 4. Build effective CFG blocks and run forward lattice-height-2 value-tracking verification.
    let mut blocks = Vector::<RaBlock>::new();
    if f.blocks.len() > 0 {
        blocks.reserve(f.blocks.len());
        for b in 0..f.blocks.len() {
            blocks.push(f.blocks[b]);
        }
    } else {
        blocks.push(RaBlock { lo: 0, hi: ni as u32, succ0: NO_REG, succ1: NO_REG, freq: 1, loop_depth: 0, flags: 0 });
    }
    let nb = blocks.len();
    let state_len = 48 + nslots;

    let mut blk_in = Vector::<u32>::new();
    blk_in.reserve(nb * state_len);
    for _i in 0..nb * state_len {
        blk_in.push(VAL_UNVISITED);
    }
    // Block 0 entry: physical regs 0..47 hold themselves; spill slots are empty.
    for p in 0usize..48usize {
        blk_in[p] = p as u32;
    }
    for s in 0..nslots {
        blk_in[48 + s] = VAL_EMPTY;
    }

    let mut cur = Vector::<u32>::new();
    cur.resize_default(state_len);
    let mut blk_visited = Vector::<bool>::new();
    blk_visited.resize_default(nb);
    blk_visited[0] = true;

    let max_passes = nb * 4 + 16;
    for _pass in 0..max_passes {
        let mut changed = false;
        for b in 0..nb {
            if !blk_visited[b] {
                continue;
            }
            let base = b * state_len;
            for k in 0..state_len {
                cur[k] = blk_in[base + k];
            }
            let blk = blocks[b];
            let lo = blk.lo as usize;
            let hi = if blk.hi as usize <= ni {
                blk.hi as usize
            } else {
                ni
            };
            for i in lo..hi {
                let inst = f.insts[i];
                if (inst.fl & RAF_DEAD) != 0 {
                    continue;
                }
                let elo = edit_lo[i] as usize;
                let ehi = edit_hi[i] as usize;

                // Apply phase-0/1 edits before instruction `i` (`EDIT_STORE_BEFORE` strictly before `RELOAD/REMAT/COPY`).
                for ei in elo..ehi {
                    let e = res.edits[ei];
                    if edit_phase(e.kind) > 1 {
                        continue;
                    }
                    if e.kind == EDIT_STORE_BEFORE {
                        cur[48 + e.slot as usize] = cur[e.phys as usize];
                    } else if e.kind == EDIT_RELOAD {
                        cur[e.phys as usize] = cur[48 + e.slot as usize];
                    } else if e.kind == EDIT_REMAT {
                        cur[e.phys as usize] = VREG_BASE + e.vreg;
                    } else if e.kind == EDIT_COPY {
                        cur[e.phys as usize] = cur[e.phys2 as usize];
                    }
                }

                if is_del[i] {
                    // Deleted physreg-hinted copy transfers value identity in-place.
                    if (inst.fl & RAF_COPY) != 0 && inst.nwr >= 1 && inst.nrd >= 1 {
                        let wp = res.inst_wr[i][0];
                        if wp < 48 && inst.wr[0] != inst.rd[0] {
                            cur[wp as usize] = inst.wr[0];
                        }
                    }
                    continue;
                }

                // Apply `clob` and `wr` (checking reads happens in the final pass once fixpoint stabilizes).
                let mut cm = inst.clob & PHYS_MASK;
                while cm != 0 {
                    let p = cm.trailing_zeros();
                    cur[p] = VAL_EMPTY;
                    cm &= cm - 1;
                }
                for k in 0..inst.nwr as usize {
                    let orig = inst.wr[k];
                    if orig != NO_REG {
                        cur[res.inst_wr[i][k] as usize] = orig;
                    }
                }
                let mut fwm = inst.fix_wr & PHYS_MASK;
                while fwm != 0 {
                    let p = fwm.trailing_zeros();
                    cur[p] = p as u32;
                    fwm &= fwm - 1;
                }

                // Apply phase-2 edits (`EDIT_STORE`) after instruction `i`.
                for ei in elo..ehi {
                    let e = res.edits[ei];
                    if e.kind == EDIT_STORE {
                        cur[48 + e.slot as usize] = cur[e.phys as usize];
                    }
                }
            }

            // Propagate to successors (including any jump-table `extra_succs`).
            let succs: [u32; 2] = [blk.succ0, blk.succ1];
            for si in 0..2 {
                let s = succs[si] as usize;
                if s >= nb {
                    continue;
                }
                if !blk_visited[s] {
                    blk_visited[s] = true;
                    changed = true;
                }
                let sbase = s * state_len;
                for k in 0..state_len {
                    let nw = val_meet(blk_in[sbase + k], cur[k]);
                    if nw != blk_in[sbase + k] {
                        blk_in[sbase + k] = nw;
                        changed = true;
                    }
                }
            }
            if f.extra_succ_len.len() == nb && f.extra_succ_len[b] != 0 {
                let ex_lo = f.extra_succ_off[b] as usize;
                let ex_hi = ex_lo + f.extra_succ_len[b] as usize;
                for ei in ex_lo..ex_hi {
                    let s = f.extra_succs[ei] as usize;
                    if s >= nb {
                        continue;
                    }
                    if !blk_visited[s] {
                        blk_visited[s] = true;
                        changed = true;
                    }
                    let sbase = s * state_len;
                    for k in 0..state_len {
                        let nw = val_meet(blk_in[sbase + k], cur[k]);
                        if nw != blk_in[sbase + k] {
                            blk_in[sbase + k] = nw;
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

    // Final verification pass at fixpoint: check every read operand and every deleted physreg copy.
    for b in 0..nb {
        if !blk_visited[b] {
            continue;
        }
        let base = b * state_len;
        for k in 0..state_len {
            cur[k] = blk_in[base + k];
        }
        let blk = blocks[b];
        let lo = blk.lo as usize;
        let hi = if blk.hi as usize <= ni {
            blk.hi as usize
        } else {
            ni
        };
        for i in lo..hi {
            let inst = f.insts[i];
            if (inst.fl & RAF_DEAD) != 0 {
                continue;
            }
            let elo = edit_lo[i] as usize;
            let ehi = edit_hi[i] as usize;

            for ei in elo..ehi {
                let e = res.edits[ei];
                if edit_phase(e.kind) > 1 {
                    continue;
                }
                if e.kind == EDIT_STORE_BEFORE {
                    let rv = cur[e.phys as usize];
                    if rv == VAL_EMPTY || rv == VAL_CONFLICT || rv == VAL_UNVISITED {
                        return 38;
                    }
                    cur[48 + e.slot as usize] = rv;
                } else if e.kind == EDIT_RELOAD {
                    let sv = cur[48 + e.slot as usize];
                    if sv == VAL_EMPTY || sv == VAL_CONFLICT || sv == VAL_UNVISITED {
                        return 33;
                    }
                    cur[e.phys as usize] = sv;
                } else if e.kind == EDIT_REMAT {
                    cur[e.phys as usize] = VREG_BASE + e.vreg;
                } else if e.kind == EDIT_COPY {
                    let cv = cur[e.phys2 as usize];
                    if cv == VAL_EMPTY || cv == VAL_CONFLICT || cv == VAL_UNVISITED {
                        return 43;
                    }
                    cur[e.phys as usize] = cv;
                }
            }

            if is_del[i] {
                if (inst.fl & RAF_COPY) != 0 && inst.nwr >= 1 && inst.nrd >= 1 {
                    let wp = res.inst_wr[i][0];
                    let rp = res.inst_rd[i][0];
                    if wp < 48 && rp < 48 && wp == rp && inst.wr[0] != inst.rd[0] {
                        let expected = inst.rd[0];
                        let check_src = expected < VREG_BASE || has_def[(expected - VREG_BASE) as usize];
                        if check_src && cur[rp as usize] != expected {
                            return 34;
                        }
                        cur[wp as usize] = inst.wr[0];
                    }
                }
                continue;
            }

            // Verify every read operand holds the exact expected value!
            for k in 0..inst.nrd as usize {
                let orig = inst.rd[k];
                if orig == NO_REG {
                    continue;
                }
                if orig >= VREG_BASE && !has_def[(orig - VREG_BASE) as usize] && !f.vreg_remat[(orig - VREG_BASE) as usize] {
                    return 39;
                }
                let p = res.inst_rd[i][k];
                if p == PHYS_FOLDED {
                    let slot = fold_slot[i][k];
                    if cur[48 + slot as usize] != orig {
                        return 35;
                    }
                } else if cur[p as usize] != orig {
                    return 36;
                }
            }
            let mut frm = inst.fix_rd & PHYS_MASK;
            while frm != 0 {
                let p = frm.trailing_zeros();
                if cur[p] != p as u32 {
                    return 37;
                }
                frm &= frm - 1;
            }

            let mut cm = inst.clob & PHYS_MASK;
            while cm != 0 {
                let p = cm.trailing_zeros();
                cur[p] = VAL_EMPTY;
                cm &= cm - 1;
            }
            for k in 0..inst.nwr as usize {
                let orig = inst.wr[k];
                if orig != NO_REG {
                    cur[res.inst_wr[i][k] as usize] = orig;
                }
            }
            let mut fwm = inst.fix_wr & PHYS_MASK;
            while fwm != 0 {
                let p = fwm.trailing_zeros();
                cur[p] = p as u32;
                fwm &= fwm - 1;
            }

            for ei in elo..ehi {
                let e = res.edits[ei];
                if e.kind == EDIT_STORE {
                    let rv = cur[e.phys as usize];
                    if rv == VAL_EMPTY || rv == VAL_CONFLICT || rv == VAL_UNVISITED {
                        return 38;
                    }
                    cur[48 + e.slot as usize] = rv;
                }
            }
        }
    }

    return 0;
}
