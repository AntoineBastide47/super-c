// Promotion of private memory to values (scalar replacement and mem2reg), run by `lir::opt` between
// two walks, once inlining has made an iterator's or an `Option`'s slot local and the first walk has
// forwarded the inlined entry's parameters: a slot whose address only feeds loads and stores at
// constant offsets, copies of constant size and fills becomes one value per field (an offset and a
// type no other access overlaps; accesses of one offset whose types convert, an integer and a pointer
// or a float of its size, share a field and convert). Each field's stores define it; a load reads the
// definition that reaches it, a block where definitions merge takes it as a new parameter, which each
// edge into the block passes. The parameters go at the iterated dominance frontier of the stores,
// where the field is live (Cytron et al.'s placement, pruned by liveness, then renaming in one walk of
// the dominator tree); a copy into the slot becomes loads of the source's fields, a copy out of it
// stores of its fields a store reaches, a copy between two promoted slots nothing. A field read where no store reaches
// reads the zero of its type (the slot's bytes are unspecified there). A load or store of a vector field's
// lane (of its lane type, at a lane's offset) reads it as `vextract` or sets it as `vinsert`. An integer
// load that other accesses overlap spans their fields (LLVM SROA's rewrite of a wide access over several
// partitions): its fields' values combined in their little-endian places, a byte no field holds reading
// 0. An integer load inside a wider integer field reads its bits there (`part_at`). A vector load
// whose lanes are each a field of its lane type or a lane of a vector field of it, across fields' edges,
// inserts them (a pair of 8-byte words over two vectors' halves). A store of an integer
// constant over narrower fields, each inside it, writes each its bits of the constant, when its bytes no
// field holds are 0 (a spanning load reads them as 0): an `Option`'s `None` as one word over its tag and
// payload. A store of another integer over narrower stores, each inside it, writes each field it holds
// its bits of the value, when no load reads its bytes no field holds: an `Option`'s `Some` written as its
// tag extended to a word, over the `None` tag's byte store. Any other access across a field's edge keeps the slot in memory. A wide store stays one: its fields would each take a
// store where a copy reads them, and the walk forwards its bytes to narrower loads.
//
// Before that, a copy between two slots of its size whose source no instruction reads after it and whose
// destination none uses before it (the copy in no cycle, the source's address passed nowhere it may stay
// and the destination's passed somewhere, else promotion takes it) merges the two slots: the
// destination's addresses name the source, and the copy goes (LLVM's memcpy optimization forwards
// copies the same way). A call writing its aggregate result into the source is a use, not an escape. A
// copy the inliner left between a callee's slot and its caller's is the common case.
//
// The body is rebuilt in the same block order with its instructions renumbered; the optimizer's walk
// then forwards the parameters and drops the address arithmetic nothing uses.
import lir::ir as *;
import lir::verify as lv;
import ast::ast as ast;

// A slot with more fields than this, or a body whose fields times blocks pass PROMOTE_WORK_MAX, keeps
// its memory: the placement is linear in the blocks per field.
const FIELDS_MAX: u32 = 128;
// A slot with more distinct accesses (offset, type and kind) than this keeps its memory: their sort is
// quadratic.
const ACCS_MAX: usize = 512;
// `bound_after` looks at most this many instructions past a copy.
const AFTER_MAX: u32 = 32;
// `stored_before` looks at most this many instructions before a call.
const BEFORE_MAX: u32 = 128;
// The copies a body tries to merge at most (`Promoter::merges`: one walk of its blocks each).
const MERGE_TRIES: u32 = 256;
const PROMOTE_WORK_MAX: u64 = 1 << 25;

// An access of a slot: bytes `off` to `off + size` as `ty` (T_NONE: a copied range of no type).
struct Acc {
    pub(package) slot: u32,
    pub(package) off: i64,
    pub(package) size: i64,
    pub(package) ty: u8,
    pub(package) kind: u8, // W_LOAD: an integer load that may span fields or read part of one (`wide_kind`);
    // W_CSTORE: a store of an integer constant, which may span fields; W_VSTORE: one of another integer,
    // which may span narrower stores
}

extend Acc as Copy {}

// A copy (`memcpy`) or a fill (`memset`, `src` NONE and `byte` its byte) of `size` bytes with a slot on
// one side at least: the destination's and the source's slot (NONE: none) and offsets.
struct Copy {
    pub(package) inst: u32,
    pub(package) dslot: u32,
    pub(package) doff: i64,
    pub(package) sslot: u32,
    pub(package) soff: i64,
    pub(package) size: i64,
    pub(package) byte: u64,
}

extend Copy as Copy {}

// A field: a slot's bytes `off` to `off + type_bytes(ty)` (or `off + sz` when `W_POISON` with `sz != 0`).
// In `build_fields`' scratch, an access, with its `Acc.kind` and W_SPANS when it overlaps another access it
// is not the same field as.
struct Fld {
    pub(package) off: i64,
    pub(package) sz: u32,
    pub(package) ty: u8,
    pub(package) w: u8,
}

// `Acc.kind` and `Fld.w`: an integer load; one that spans other fields; a store of an integer constant;
// a store of another integer; a poisoned (e.g., volatile) access whose byte range stays in memory.
const W_LOAD: u8 = 1;
const W_SPANS: u8 = 2;
const W_CSTORE: u8 = 4;
const W_VSTORE: u8 = 8;
const W_POISON: u8 = 16;

extend Fld as Copy {}

/// The promotion's scratch, reused from body to body.
pub(package) struct Promoter {
    ptr: u32, // the data model's pointer size
    // The largest aggregate the backend passes by value in registers (0: none): a call that takes a
    // slot as such an argument reads the slot's bytes, each 8-byte chunk as an integer (`by_value`).
    argreg: u32,
    cargs: Vector<u64>, // those arguments, in `collect`'s order: call << 32 | argument
    cfirst: Vector<u32>, // per instruction, its first entry of `cargs` (NONE: none)
    cblk: Vector<u32>, // per entry of `cargs`, the first instruction of the call's block
    cargs_cnt: Vector<u32>, // per slot, number of `by_value` call argument uses
    rret_slot: Vector<u32>, // per instruction, promoted aggregate return (`sret`) target slot (NONE: none)
    rret_calls: Vector<u32>, // call instructions writing a candidate slot via `sret`
    rret_cnt: Vector<u32>, // per slot, number of `rret` calls targeting it
    rret_useful: Vector<bool>, // per slot, whether anything besides canonical immediate chunk loads uses it
    sloads: Vector<u32>, // per slot, count of non-volatile O_LOADs
    scanon: Vector<u32>, // per slot, count of canonical whole-chunk O_LOADs immediately after an rret call
    partial: Vector<bool>, // per slot, true when partitioned partial SROA leaves conflicting byte ranges in memory
    sread: Vector<bool>, // per slot, whether a load or a copy touches it, or a call takes it not right after its chunks' stores
    dslot: Vector<u32>, // per instruction, the slot its address value points into (NONE: none)
    doff: Vector<i64>, // and the offset
    pslot: Vector<u32>, // per instruction, slot of a non-negative dynamic-offset pointer (NONE: none)
    plo: Vector<i64>, // guaranteed lower byte offset in `pslot`
    phi: Vector<i64>, // guaranteed upper byte offset in `pslot`
    cand: Vector<bool>, // per slot, whether it promotes
    accs: Vector<Acc>,
    poisons: Vector<Acc>, // W_POISON byte ranges for quick overlap checks
    copies: Vector<Copy>,
    // The fields: slot `s` has `flds[fat[s] .. fat[s + 1]]`, by offset.
    flds: Vector<Fld>,
    fat: Vector<u32>,
    fat_spare: Vector<u32>, // the buffer of the `fat` before (`build_fields`)
    tmp: Vector<Fld>,
    gap: Vector<Fld>, // `fill_gaps`'s fields
    reached: Vector<bool>, // per block, whether the entry reaches it
    zeros: Vector<u32>, // per machine type, its zero (`zero`; NONE: none yet)
    // The merges of copies (`merges`): their own slot tables, `collect`'s kept.
    rslot: Vector<u32>,
    mdslot: Vector<u32>,
    mdoff: Vector<i64>,
    iblk: Vector<u32>,
    muse: Vector<u64>,
    mat: Vector<u32>,
    mesc: Vector<bool>,
    mslot: Vector<u32>,
    cdrop: Vector<bool>,
    busy: Vector<bool>,
    typed: Vector<bool>, // `fields`' scratch: per slot, whether an access gives it a type
    pcand: Vector<bool>, // per slot, whether it promotes as the body stands, before any merge
    reach: Vector<u32>,
    xwords: Vector<u64>, // the words of the zeros of wide types
    // Per instruction: the field a promoted load reads or a promoted store writes (NONE: none), the lane
    // of a vector field it accesses (NONE: the whole field), and what replaced a promoted load.
    fid: Vector<u32>,
    lane: Vector<u32>,
    spanned: Vector<bool>, // per instruction, whether it is a load that spans fields (`spans`)
    part: Vector<u32>, // per instruction, a load's byte offset in the wider field it reads part of (`part_at`)
    repl: Vector<u32>,
    drop: Vector<bool>,
    // The dominance frontiers: block `k`'s are `df[df_at[k] .. df_at[k + 1]]`.
    df_at: Vector<u32>,
    df: Vector<u32>,
    pairs: Vector<u64>,
    mark: Vector<u32>,
    // Per field: the blocks that define it and the blocks that read it before any definition.
    dblk: Vector<u64>, // field << 32 | block
    ublk: Vector<u64>,
    livein: Vector<u32>, // per block, the field it is live into (NONE: none)
    hasphi: Vector<u32>, // per block, the field it has a parameter of
    isdef: Vector<u32>,
    work: Vector<u32>,
    // The new parameters: block << 32 | field, in block order after the sort; per block the range.
    phis: Vector<u64>,
    phi_at: Vector<u32>,
    // The renaming: per field its current value, the log that restores it, the edge arguments.
    cur: Vector<u32>,
    log: Vector<u64>,
    stack: Vector<u64>,
    eargs: Map<u64, u32>, // block << 32 | an edge's pool index, to its first new argument in `evals`
    evals: Vector<u32>,
    // New instructions: each placed before instruction `at`.
    xins: Vector<(u32, Inst)>,
    xat: Vector<u32>, // per instruction, the range of `xins` before it (by `xorder`)
    xorder: Vector<u32>,
    xslots: Vector<Slot>, // fresh relay slots added during renaming
    xpool: Vector<u64>, // call pool argument replacements: pool_idx << 32 | new_val
    // The emission.
    cmap: Vector<u32>,
    pmap: Vector<u32>,
    done: Vector<bool>,
    edges: Vector<u32>,
}

extend Promoter {
    pub(package) const fn new() Promoter {
        return Promoter { ptr: 8 };
    }

    /// Promote the private slots of `b`, whose graph is given: successors and predecessors as ranges,
    /// immediate dominators (NONE: unreached), the reverse postorder, the dominator tree's children as
    /// ranges, each instruction's block (NONE: none), each instruction's operands then its edges'
    /// arguments (`ops[ops_at[i]..ops_at[i + 1]]`, the arguments from `ops_arg[i]`); pointers of `ptr`
    /// bytes; `argreg`, the largest aggregate the backend passes by value in registers. The new body goes
    /// to `out`; false when no slot promotes (`out` untouched).
    pub(package) fn run(
        self: &mut Self,
        b: &Body,
        succ_at: []u32,
        succs: []u32,
        pred_at: []u32,
        preds: []u32,
        idom: []u32,
        order: []u32,
        kid_at: []u32,
        kids: []u32,
        blk: []u32,
        ops_at: []u32,
        ops_arg: []u32,
        ops: []Value,
        ptr: u32,
        argreg: u32,
        out: &mut Body,
    ) bool {
        self.ptr = ptr;
        self.argreg = argreg;
        let ns = b.slots.len();
        if ns == 0 || b.naked {
            return false;
        }
        self.reached.truncate(0);
        for k in 0..b.blocks.len() {
            self.reached.push(idom[k] != NONE);
        }
        fill(&mut self.busy, ns, false);
        let any = self.collect(b, pred_at, preds, idom, blk, ops_at, ops);
        self.pcand.truncate(0);
        for s in 0..ns {
            self.pcand.push(self.cand[s]);
        }
        // A merge makes its two slots `busy`: they leave the candidates `collect` found, its accesses and
        // copies stay.
        let merged = self.merges(b, succ_at, succs, blk, ops_at, ops_arg, ops);
        let mut left = any && !merged;
        if merged {
            for s in 0..ns {
                self.cand[s] = self.pcand[s] && !self.busy[s];
                left = left || self.cand[s];
            }
        }
        if !left {
            if !merged {
                return false;
            }
            self.plain(b);
            self.emit(b, out);
            return true;
        }
        self.frontiers(b, pred_at, preds, idom, order);
        // Each round drops at least one slot, or ends.
        for _ in 0..ns + 1 {
            if !self.fields(b) {
                return false;
            }
            let nf = self.flds.len() as u64;
            let nb = b.blocks.len() as u64;
            if nf * nb > PROMOTE_WORK_MAX {
                let cap = PROMOTE_WORK_MAX / nb;
                if cap == 0 {
                    return false;
                }
                let mut scnt = Vector::<u64>::with_capacity(ns);
                fill(&mut scnt, ns, 0u64);
                for a in 0..self.accs.len() {
                    let s = self.accs[a].slot as usize;
                    if s < ns && self.cand[s] {
                        scnt[s] += 1;
                    }
                }
                let mut keep = nf;
                let mut dropped_any = false;
                for _drop in 0..ns {
                    if keep <= cap {
                        break;
                    }
                    let mut worst = NONE;
                    let mut worst_c: u64 = 0;
                    let mut worst_f: u64 = 1;
                    for s in 0..ns {
                        if !self.cand[s] {
                            continue;
                        }
                        let fc = (self.fat[s + 1] - self.fat[s]) as u64;
                        if fc == 0 {
                            continue;
                        }
                        let c = scnt[s];
                        if worst == NONE || c * worst_f < worst_c * fc || c * worst_f == worst_c * fc && (fc > worst_f || fc == worst_f && s as u32 > worst) {
                            worst = s as u32;
                            worst_c = c;
                            worst_f = fc;
                        }
                    }
                    if worst == NONE {
                        break;
                    }
                    self.cand[worst as usize] = false;
                    keep -= worst_f;
                    dropped_any = true;
                }
                if dropped_any {
                    continue;
                }
                return false;
            }
            self.place(b, pred_at, preds, idom);
            let bad = self.rename(b, kid_at, kids);
            if bad != NONE {
                self.cand[bad as usize] = false;
                continue;
            }
            self.emit(b, out);
            return true;
        }
        if merged {
            self.plain(b);
            self.emit(b, out);
            return true;
        }
        return false;
    }

    // The emission's state for the copies merged alone: no field, no new parameter or instruction.
    fn plain(self: &mut Self, b: &Body) {
        self.flds.truncate(0);
        self.phis.truncate(0);
        fill(&mut self.phi_at, b.blocks.len() + 1, 0);
        fill(&mut self.repl, b.insts.len(), NONE);
        fill(&mut self.drop, b.insts.len(), false);
        self.xins.truncate(0);
        self.xwords.truncate(0);
        self.xslots.truncate(0);
        self.xpool.truncate(0);
        self.eargs.clear_keeping(KEEP_SLOTS);
        self.evals.truncate(0);
        for i in 0..b.insts.len() {
            self.drop[i] = self.cdrop[i];
        }
    }

    // Rewrite non-volatile loads and stores through `select(c, &s1, &s2)` of non-escaping local slots
    // into loads/stores on `s1` and `s2` with value `select`s so `run` immediately promotes both
    // slots to SSA registers (e.g. binary-search `if cond { lo = mid } else { hi = mid }` lowered to
    // `store mid, select(cond, &lo, &hi)`).
    pub(package) fn split_select_slots(
        self: &mut Self,
        b: &Body,
        idom: []u32,
        order: []u32,
        ops_at: []u32,
        ops_arg: []u32,
        ops: []Value,
        ptr: u32,
        out: &mut Body,
    ) bool {
        let ni = b.insts.len();
        let ns = b.slots.len();
        if ns == 0 || b.naked {
            return false;
        }
        let mut any_sel = false;
        for i in 0..ni {
            let t = b.insts[i];
            if t.op == O_SELECT && t.ty == T_PTR {
                any_sel = true;
                break;
            }
        }
        if !any_sel {
            return false;
        }
        self.ptr = ptr;
        self.reached.truncate(0);
        for k in 0..b.blocks.len() {
            self.reached.push(idom[k] != NONE);
        }
        fill(&mut self.dslot, ni, NONE);
        fill(&mut self.doff, ni, 0);
        for oi in 0..order.len() {
            let bk = b.blocks[order[oi] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_SLOTADDR {
                    self.dslot[i as usize] = t.a;
                    self.doff[i as usize] = 0;
                } else if t.op == O_PTRADD && t.b == VNONE && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 {
                    let s = self.dslot[t.a as usize];
                    if s != NONE {
                        self.dslot[i as usize] = s;
                        self.doff[i as usize] = self.doff[t.a as usize] + (t.c as i32) as i64;
                    }
                }
            }
        }
        let mut slot_priv = Vector::<bool>::with_capacity(ns);
        fill(&mut slot_priv, ns, true);
        for oi in 0..order.len() {
            let bk = b.blocks[order[oi] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                let lo = ops_at[i as usize];
                let arg0 = ops_arg[i as usize];
                let hi = ops_at[i as usize + 1];
                for q in lo..hi {
                    let v = ops[q as usize];
                    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
                        continue;
                    }
                    let s = self.dslot[v as usize];
                    if s == NONE {
                        continue;
                    }
                    let ok_use = q < arg0 && (t.op == O_PTRADD && t.a == v && t.b == VNONE || t.op == O_LOAD && t.a == v && (t.aux & (MEM_VOLATILE | MEM_BLOCK)) == 0 || t.op == O_STORE && t.a == v && t.b != v && (t.aux & MEM_VOLATILE) == 0 || t.op == O_SELECT && t.ty == T_PTR && t.a != v && (t.b == v || t.c == v));
                    if !ok_use {
                        slot_priv[s as usize] = false;
                    }
                }
            }
        }
        let mut sel_ok = Vector::<bool>::with_capacity(ni);
        let mut sel_used = Vector::<bool>::with_capacity(ni);
        fill(&mut sel_ok, ni, false);
        fill(&mut sel_used, ni, false);
        let mut cand_cnt: u32 = 0;
        for oi in 0..order.len() {
            let bk = b.blocks[order[oi] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_SELECT && t.ty == T_PTR && t.b != VNONE && t.c != VNONE && (t.b & (VPARAM | VFLAG)) == 0 && (t.c & (VPARAM | VFLAG)) == 0 {
                    let s1 = self.dslot[t.b as usize];
                    let s2 = self.dslot[t.c as usize];
                    if s1 != NONE && s2 != NONE && slot_priv[s1 as usize] && slot_priv[s2 as usize] {
                        sel_ok[i as usize] = true;
                        cand_cnt += 1;
                    }
                }
            }
        }
        if cand_cnt == 0 {
            return false;
        }
        for x in 0..b.scopes.len() {
            let r = b.scopes[x].root;
            if r != VNONE && (r & (VPARAM | VFLAG)) == 0 && r as usize < ni {
                sel_ok[r as usize] = false;
            }
        }
        for oi in 0..order.len() {
            let bk = b.blocks[order[oi] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                let lo = ops_at[i as usize];
                let arg0 = ops_arg[i as usize];
                let hi = ops_at[i as usize + 1];
                for q in lo..hi {
                    let v = ops[q as usize];
                    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || !sel_ok[v as usize] {
                        continue;
                    }
                    let st = b.insts[v as usize];
                    let s1 = self.dslot[st.b as usize] as usize;
                    let s2 = self.dslot[st.c as usize] as usize;
                    let extra = (t.c as i32) as i64;
                    let o1 = self.doff[st.b as usize] + extra;
                    let o2 = self.doff[st.c as usize] + extra;
                    let is_ld = q < arg0 && t.op == O_LOAD && t.a == v && (t.aux & (MEM_VOLATILE | MEM_BLOCK)) == 0 && t.ty != T_NONE;
                    let is_st = q < arg0 && t.op == O_STORE && t.a == v && t.b != v && (t.aux & MEM_VOLATILE) == 0;
                    let mut ok = false;
                    if is_ld {
                        let sz = type_bytes(t.ty, self.ptr) as i64;
                        ok = sz > 0 && o1 >= 0 && o1 + sz <= b.slots[s1].size as i64 && o2 >= 0 && o2 + sz <= b.slots[s2].size as i64;
                    } else if is_st {
                        let vty = b.type_of(t.b);
                        let sz = if vty == T_NONE {
                            0i64
                        } else {
                            type_bytes(vty, self.ptr) as i64
                        };
                        ok = sz > 0 && o1 >= 0 && o1 + sz <= b.slots[s1].size as i64 && o2 >= 0 && o2 + sz <= b.slots[s2].size as i64 && (s1 != s2 || o1 == o2 || o1 + sz <= o2 || o2 + sz <= o1);
                    }
                    if ok {
                        sel_used[v as usize] = true;
                    } else {
                        sel_ok[v as usize] = false;
                    }
                }
            }
        }
        let mut any_ok = false;
        for i in 0..ni {
            if sel_ok[i] && sel_used[i] {
                any_ok = true;
                break;
            }
        }
        if !any_ok {
            return false;
        }
        fill(&mut self.mslot, ns, NONE);
        fill(&mut self.cdrop, ni, false);
        self.plain(b);
        for i in 0..ni {
            if sel_ok[i] && sel_used[i] {
                self.drop[i] = true;
            }
        }
        for oi in 0..order.len() {
            let bk = b.blocks[order[oi] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_LOAD && t.op != O_STORE {
                    continue;
                }
                let v = t.a;
                if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || !sel_ok[v as usize] || !sel_used[v as usize] {
                    continue;
                }
                let st = b.insts[v as usize];
                let cond = st.a;
                let p1 = st.b;
                let p2 = st.c;
                let s1 = self.dslot[p1 as usize] as usize;
                let s2 = self.dslot[p2 as usize] as usize;
                let extra = (t.c as i32) as i64;
                let o1 = self.doff[p1 as usize] + extra;
                let o2 = self.doff[p2 as usize] + extra;
                let al1 = ptr_align(b.slots[s1].align_log2, o1);
                let al2 = ptr_align(b.slots[s2].align_log2, o2);
                if t.op == O_LOAD {
                    let v1 = (ni + self.xins.len()) as u32;
                    self.xins.push((i, Inst { op: O_LOAD, ty: t.ty, aux: al1, a: p1, b: VNONE, c: t.c }));
                    let v2 = (ni + self.xins.len()) as u32;
                    self.xins.push((i, Inst { op: O_LOAD, ty: t.ty, aux: al2, a: p2, b: VNONE, c: t.c }));
                    let vr = (ni + self.xins.len()) as u32;
                    self.xins.push((i, Inst { op: O_SELECT, ty: t.ty, aux: 0, a: cond, b: v1, c: v2 }));
                    self.drop[i as usize] = true;
                    self.repl[i as usize] = vr;
                } else {
                    let vty = b.type_of(t.b);
                    if s1 == s2 && o1 == o2 {
                        self.xins.push((i, Inst { op: O_STORE, ty: T_NONE, aux: al1, a: p1, b: t.b, c: t.c }));
                    } else {
                        let old1 = (ni + self.xins.len()) as u32;
                        self.xins.push((i, Inst { op: O_LOAD, ty: vty, aux: al1, a: p1, b: VNONE, c: t.c }));
                        let new1 = (ni + self.xins.len()) as u32;
                        self.xins.push((i, Inst { op: O_SELECT, ty: vty, aux: 0, a: cond, b: t.b, c: old1 }));
                        self.xins.push((i, Inst { op: O_STORE, ty: T_NONE, aux: al1, a: p1, b: new1, c: t.c }));
                        let old2 = (ni + self.xins.len()) as u32;
                        self.xins.push((i, Inst { op: O_LOAD, ty: vty, aux: al2, a: p2, b: VNONE, c: t.c }));
                        let new2 = (ni + self.xins.len()) as u32;
                        self.xins.push((i, Inst { op: O_SELECT, ty: vty, aux: 0, a: cond, b: old2, c: t.b }));
                        self.xins.push((i, Inst { op: O_STORE, ty: T_NONE, aux: al2, a: p2, b: new2, c: t.c }));
                    }
                    self.drop[i as usize] = true;
                }
            }
        }
        self.emit(b, out);
        return true;
    }

    // ---- Copies between slots ------------------------------------------------------------------------

    // Merge the slots of each copy between two slots of its size whose source no instruction reads after
    // it and whose destination none uses before it (`mslot`: per slot, the slot it merges into; `cdrop`:
    // the copies that go). A slot takes part in one merge at most. Whether any merged.
    fn merges(
        self: &mut Self,
        b: &Body,
        succ_at: []u32,
        succs: []u32,
        blk: []u32,
        ops_at: []u32,
        ops_arg: []u32,
        ops: []Value,
    ) bool {
        let ni = b.insts.len();
        let ns = b.slots.len();
        let nb = b.blocks.len();
        fill(&mut self.mslot, ns, NONE);
        fill(&mut self.cdrop, ni, false);
        fill(&mut self.busy, ns, false);
        // Per instruction its block (`blk`'s); its slots `collect` derived (`rslot`, `mdslot`, `mdoff`).
        self.iblk.truncate(0);
        self.iblk.extend_from_slice(blk);
        let mut copies: u32 = 0;
        for i in 0..ni {
            copies += (b.insts[i].op == O_MEMCPY && self.iblk[i] != NONE) as u32;
        }
        if copies == 0 {
            return false;
        }
        // Each slot's uses (slot << 32 | instruction), and whether its address may stay somewhere.
        self.muse.truncate(0);
        fill(&mut self.mesc, ns, false);
        for i in 0..ni {
            let t = b.insts[i];
            if self.iblk[i] == NONE || !self.reached[self.iblk[i] as usize] {
                for u in ops_at[i]..ops_arg[i] {
                    self.escape(ops[u as usize], i as u32);
                }
                continue;
            }
            self.note_uses(b, i as u32, t, ops_at, ops_arg, ops);
        }
        self.muse.sort();
        fill(&mut self.mat, ns + 1, 0);
        for q in 0..self.muse.len() {
            self.mat[(self.muse[q] >> 32) as usize + 1] += 1;
        }
        for s in 0..ns {
            self.mat[s + 1] += self.mat[s];
        }
        fill(&mut self.reach, nb, NONE);
        let mut any = false;
        let mut tries: u32 = 0;
        for i in 0..ni as u32 {
            let t = b.insts[i as usize];
            if t.op != O_MEMCPY || self.iblk[i as usize] == NONE || !self.reached[self.iblk[i as usize] as usize] {
                continue;
            }
            let n = const_int(b, t.c);
            let d = self.slot_at0(t.a);
            let sr = self.slot_at0(t.b);
            // A destination that promotes takes the source's fields without the merge.
            if n <= 0 || d == NONE || sr == NONE || d == sr || self.busy[d as usize] || self.busy[sr as usize] || self.mesc[sr as usize] || self.pcand[d as usize] {
                continue;
            }
            if b.slots[d as usize].size as i64 != n || b.slots[sr as usize].size as i64 != n {
                continue;
            }
            // At most MERGE_TRIES reachability walks per body: each is linear in the blocks.
            tries += 1;
            if tries > MERGE_TRIES {
                break;
            }
            let k = self.iblk[i as usize];
            if !self.walk_from(b, k, i, succ_at, succs) {
                continue;
            }
            // The source: no use after the copy; the destination: no use before it.
            let mut ok = true;
            for q in self.mat[sr as usize]..self.mat[sr as usize + 1] {
                let u = self.muse[q as usize] as u32;
                ok = ok && (u == i || !self.after(k, i, u));
            }
            for q in self.mat[d as usize]..self.mat[d as usize + 1] {
                let u = self.muse[q as usize] as u32;
                ok = ok && (u == i || self.after(k, i, u));
            }
            if ok {
                self.mslot[d as usize] = sr;
                self.busy[d as usize] = true;
                self.busy[sr as usize] = true;
                self.cdrop[i as usize] = true;
                any = true;
            }
        }
        return any;
    }

    // The slot address value `v` is with offset 0 (NONE: none).
    const fn slot_at0(self: &Self, v: Value) u32 {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || self.mdslot[v as usize] == NONE || self.mdoff[v as usize] != 0 {
            return NONE;
        }
        return self.mdslot[v as usize];
    }

    // Mark the blocks the copy at instruction `i` of block `k` reaches past it (`reach` = `i`); false when
    // it reaches itself (a cycle runs it again).
    fn walk_from(self: &mut Self, b: &Body, k: u32, i: u32, succ_at: []u32, succs: []u32) bool {
        self.work.truncate(0);
        for e in succ_at[k as usize]..succ_at[k as usize + 1] {
            let s = succs[e as usize];
            if self.reach[s as usize] != i {
                self.reach[s as usize] = i;
                self.work.push(s);
            }
        }
        // Each block enters the list once.
        while self.work.len() != 0 {
            let x = self.work.pop().unwrap();
            for e in succ_at[x as usize]..succ_at[x as usize + 1] {
                let s = succs[e as usize];
                if self.reach[s as usize] != i {
                    self.reach[s as usize] = i;
                    self.work.push(s);
                }
            }
        }
        let _ = b;
        return self.reach[k as usize] != i;
    }

    // Whether instruction `u` runs after the copy at instruction `i` of block `k` (`walk_from`'s marks).
    const fn after(self: &Self, k: u32, i: u32, u: u32) bool {
        let ub = self.iblk[u as usize];
        return self.reach[ub as usize] == i || ub == k && u > i;
    }

    // An escape of slot address `v` at instruction `i`: a use too, where the address goes.
    fn escape(self: &mut Self, v: Value, i: u32) {
        if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && self.rslot[v as usize] != NONE {
            self.mesc[self.rslot[v as usize] as usize] = true;
            self.use_of(v, i);
        }
    }

    // A use of slot address `v` by instruction `i` (NONE: `v` is none).
    fn use_of(self: &mut Self, v: Value, i: u32) {
        if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && self.rslot[v as usize] != NONE {
            self.muse.push(self.rslot[v as usize] as u64 << 32 | i as u64);
        }
    }

    // Note instruction `i`'s uses of slot addresses: an access through one (a load's or store's address, a copy's or
    // fill's side, an address computation, a vector operation's operand, an aggregate argument the callee owns, an
    // aggregate result's memory) is a use; any other (a stored value, an edge's argument, another argument) lets the
    // address stay where the slot's merges cannot see it.
    fn note_uses(self: &mut Self, b: &Body, i: u32, t: Inst, ops_at: []u32, ops_arg: []u32, ops: []Value) {
        let f = op_form(t.op);
        if f == F_LOAD {
            self.use_of(t.a, i);
        } else if f == F_STORE {
            self.use_of(t.a, i);
            self.escape(t.b, i);
        } else if f == F_PTRADD {
            self.use_of(t.a, i);
            self.escape(t.b, i);
        } else if t.op == O_MEMCPY || t.op == O_MEMSET {
            self.use_of(t.a, i);
            if t.op == O_MEMCPY {
                self.use_of(t.b, i);
            } else {
                self.escape(t.b, i);
            }
            self.escape(t.c, i);
        } else if f == F_VOP {
            for q in 0..t.b {
                self.use_of(b.pool[(t.a + q) as usize], i);
            }
        } else if f == F_CALL || f == F_CALLIND {
            if f == F_CALLIND {
                self.escape(t.a, i);
            }
            let np = b.pool[t.b as usize];
            let sret = (b.pool[t.b as usize + 2] & AGG) != 0;
            for q in 0..t.aux as u32 {
                let v = b.pool[(t.c + q) as usize];
                // An aggregate argument the callee owns, or the memory its aggregate result goes to.
                if q < np && (b.pool[(t.b + 3 + q) as usize] & AGG) != 0 || q == np && sret {
                    self.use_of(v, i);
                } else {
                    self.escape(v, i);
                }
            }
        } else {
            for u in ops_at[i as usize]..ops_arg[i as usize] {
                self.escape(ops[u as usize], i);
            }
        }
        for u in ops_arg[i as usize]..ops_at[i as usize + 1] {
            self.escape(ops[u as usize], i);
        }
    }

    // ---- Candidates ----------------------------------------------------------------------------------

    // The derived addresses, the accesses and copies of each slot, and which slots stay candidates:
    // every use of a derived address is a load's or a store's address, a constant `ptradd`'s base, or a
    // side of a copy or a fill of constant size. False when none is. Per instruction also the slot for
    // `merges`: through any address arithmetic (`rslot`), through constant offsets alone with the offset
    // (`mdslot`, `mdoff`).
    fn collect(
        self: &mut Self,
        b: &Body,
        pred_at: []u32,
        preds: []u32,
        idom: []u32,
        blk: []u32,
        ops_at: []u32,
        ops: []Value,
    ) bool {
        let ni = b.insts.len();
        let ns = b.slots.len();
        fill(&mut self.dslot, ni, NONE);
        self.doff.truncate(0);
        self.doff.resize_default(ni);
        fill(&mut self.pslot, ni, NONE);
        self.plo.truncate(0);
        self.plo.resize_default(ni);
        self.phi.truncate(0);
        self.phi.resize_default(ni);
        fill(&mut self.rslot, ni, NONE);
        fill(&mut self.mdslot, ni, NONE);
        self.mdoff.truncate(0);
        self.mdoff.resize_default(ni);
        fill(&mut self.cand, ns, true);
        for s in 0..ns {
            if self.busy[s] {
                self.cand[s] = false;
            }
        }
        self.accs.truncate(0);
        self.poisons.truncate(0);
        self.copies.truncate(0);
        self.cargs.truncate(0);
        self.cblk.truncate(0);
        fill(&mut self.cfirst, ni, NONE);
        fill(&mut self.cargs_cnt, ns, 0);
        fill(&mut self.rret_slot, ni, NONE);
        self.rret_calls.truncate(0);
        fill(&mut self.rret_cnt, ns, 0);
        fill(&mut self.rret_useful, ns, false);
        fill(&mut self.sloads, ns, 0);
        fill(&mut self.scanon, ns, 0);
        fill(&mut self.partial, ns, false);
        fill(&mut self.sread, ns, false);
        // The derived addresses: a base dominates its uses, so the blocks in array order may see a use
        // first; two passes settle a chain whose links come in that order, which the second checks.
        for _pass in 0..2 {
            for i in 0..ni {
                let t = b.insts[i];
                if t.op == O_SLOTADDR {
                    self.dslot[i] = t.a;
                    self.rslot[i] = t.a;
                    self.mdslot[i] = t.a;
                } else if t.op == O_PTRADD && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.rslot[t.a as usize] != NONE {
                    // A `dslot` base is an `rslot` one: both chains start at a slot address.
                    let a = t.a as usize;
                    self.rslot[i] = self.rslot[a];
                    if t.b == VNONE && self.mdslot[a] != NONE {
                        self.mdslot[i] = self.mdslot[a];
                        self.mdoff[i] = self.mdoff[a] + (t.c as i32) as i64;
                    }
                    // A constant index is a constant offset (the optimizer keeps a slot address's index).
                    let ix = if t.b == VNONE || self.dslot[a] == NONE {
                        0i64
                    } else {
                        const_int(b, t.b)
                    };
                    if self.dslot[a] != NONE && ix >= 0 {
                        self.dslot[i] = self.dslot[a];
                        self.doff[i] = self.doff[a] + (t.c as i32) as i64 + ix * scale_of(t) as i64;
                    } else if self.dslot[i] == NONE && (self.dslot[a] != NONE || self.pslot[a] != NONE) {
                        // A dynamic-index `ptradd` with a provably non-negative index stays within `[lo..hi)` of
                        // the slot, poisoning only that byte range so disjoint clean fields still promote.
                        let s = if self.dslot[a] != NONE {
                            self.dslot[a]
                        } else {
                            self.pslot[a]
                        };
                        let slot_sz = b.slots[s as usize].size as i64;
                        let base_lo = if self.dslot[a] != NONE {
                            self.doff[a]
                        } else {
                            self.plo[a]
                        };
                        let base_hi = if self.dslot[a] != NONE {
                            self.doff[a]
                        } else {
                            self.phi[a]
                        };
                        let off_d = (t.c as i32) as i64;
                        let lo = base_lo + off_d;
                        if lo >= 0 && lo < slot_sz {
                            if t.b == VNONE {
                                self.pslot[i] = s;
                                self.plo[i] = lo;
                                let bh = base_hi + off_d;
                                self.phi[i] = if bh < slot_sz {
                                    bh
                                } else {
                                    slot_sz
                                };
                            } else if (t.aux & PTR_INBOUNDS) != 0 && blk[i] != NONE {
                                let (nn, ub) = nonneg_bound(b, idom, pred_at, preds, blk[i], t.b);
                                if nn {
                                    self.pslot[i] = s;
                                    self.plo[i] = lo;
                                    let sc = scale_of(t) as i64;
                                    let bh = base_hi + off_d;
                                    if ub > 0 && sc > 0 && bh <= slot_sz && ub - 1 <= (slot_sz - bh) / sc {
                                        self.phi[i] = bh + (ub - 1) * sc;
                                    } else {
                                        self.phi[i] = slot_sz;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            let reached = idom[k] != NONE;
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                self.check_uses(b, i, t, bk.start, reached, ops_at, ops);
            }
        }
        // A slot only whole chunks' stores write, each call that takes it right after its chunks' stores,
        // is as the promotion leaves it: no candidate.
        for x in 0..self.cargs.len() {
            let i = (self.cargs[x] >> 32) as u32;
            let t = b.insts[i as usize];
            let v = b.pool[(t.c + self.cargs[x] as u32) as usize];
            let sl = self.slot_of(v);
            if self.cand[sl as usize] && !self.sread[sl as usize] && (self.rret_cnt[sl as usize] != 0 || b.insts[v as usize].op != O_SLOTADDR || self.doff[v as usize] != 0 || !self.stored_before(
                b,
                i,
                self.cblk[x],
                v,
            )) {
                self.sread[sl as usize] = true;
            }
        }
        for x in 0..self.cargs.len() {
            let t = b.insts[(self.cargs[x] >> 32) as usize];
            let sl = self.slot_of(b.pool[(t.c + self.cargs[x] as u32) as usize]);
            if !self.sread[sl as usize] {
                self.cand[sl as usize] = false;
            }
        }
        // Termination guard for aggregate-return (`rret`) slots: a slot whose only use is a single `rret`
        // call at `O_SLOTADDR` (offset 0) immediately followed by canonical whole-chunk loads is already in
        // optimal relay form.
        for x in 0..self.rret_calls.len() {
            let ci = self.rret_calls[x];
            let t = b.insts[ci as usize];
            let np = b.pool[t.b as usize];
            let rv = b.pool[(t.c + np) as usize];
            let sl = self.rret_slot[ci as usize] as usize;
            if !self.cand[sl] || self.rret_useful[sl] {
                continue;
            }
            if self.rret_cnt[sl] != 1 || self.cargs_cnt[sl] != 0 || b.insts[rv as usize].op != O_SLOTADDR || self.doff[rv as usize] != 0 {
                self.rret_useful[sl] = true;
                continue;
            }
            let n = Promoter::ret_size(b, t);
            let mut offs: [u32; 6] = [0; 6];
            let mut lens: [u32; 6] = [0; 6];
            let nc = chunk_plan(n, &mut offs, &mut lens);
            let mut k: u32 = 0;
            let mut mask: u32 = 0;
            while k < nc && ci + 1 + k < ni as u32 {
                let u = b.insts[(ci + 1 + k) as usize];
                if u.op != O_LOAD || u.a != rv || (u.aux & MEM_VOLATILE) != 0 {
                    break;
                }
                let off = (u.c as i32) as i64;
                let ch = find_chunk(&offs, &lens, nc, off, size_of(u.ty, self.ptr));
                if ch == NONE || (mask >> ch & 1) != 0 {
                    break;
                }
                mask |= 1u32 << ch;
                k += 1;
            }
            self.scanon[sl] += k;
        }
        for x in 0..self.rret_calls.len() {
            let sl = self.rret_slot[self.rret_calls[x] as usize] as usize;
            if self.cand[sl] && !self.rret_useful[sl] && self.sloads[sl] == self.scanon[sl] {
                self.cand[sl] = false;
            }
        }
        // Keep `sret` slots that are copied out via `O_MEMCPY` to a non-candidate external pointer so
        // `Opt::result_slots` / `Opt::results_in_place` can elide the slot directly into the destination.
        for x in 0..self.rret_calls.len() {
            let sl = self.rret_slot[self.rret_calls[x] as usize];
            if !self.cand[sl as usize] {
                continue;
            }
            for c in 0..self.copies.len() {
                let cp = self.copies[c];
                if cp.sslot == sl && cp.dslot == NONE {
                    self.cand[sl as usize] = false;
                    break;
                }
            }
        }
        // On 32-bit wasm, promoting a large staging slot (> 64 B) with no scalar reads that is bulk-copied
        // to an external pointer (e.g. `Box::new`) turns one `memory.copy` into many `v128` locals live
        // across the allocation call.
        if self.ptr == 4 {
            for c in 0..self.copies.len() {
                let cp = self.copies[c];
                if cp.size > 64 && cp.sslot != NONE && cp.dslot == NONE && self.cand[cp.sslot as usize] && self.sloads[cp.sslot as usize] == 0 {
                    self.cand[cp.sslot as usize] = false;
                }
            }
        }
        for s in 0..ns {
            if self.cand[s] {
                return true;
            }
        }
        return false;
    }

    // Whether call `t` of `b` returns an aggregate (`<= 32 B`, integer/pointer/float leaves, chunk sizes in
    // {1, 2, 4, 8}) directly into a candidate slot via `sret` (`b.pool[t.c + np]`).
    const fn ret_by_value(self: &Self, b: &Body, t: Inst) bool {
        let rt = b.pool[t.b as usize + 2];
        if (rt & AGG) == 0 {
            return false;
        }
        let np = b.pool[t.b as usize];
        if t.aux as u32 <= np {
            return false;
        }
        let rv = b.pool[(t.c + np) as usize];
        let sl = self.slot_of(rv);
        if sl == NONE {
            return false;
        }
        let lay = (rt & ~AGG) as usize;
        let size = b.pool[lay];
        let off = self.doff[rv as usize];
        if size == 0 || size > 32 || off < 0 || off + size as i64 > b.slots[sl as usize].size as i64 {
            return false;
        }
        for l in 0..b.pool[lay + 2] as usize {
            let ty = b.pool[lay + 4 + 2 * l] as u8;
            if ty != T_PTR && !is_int(ty) && !is_float(ty) || ty == T_I128 && b.pool[lay + 3 + 2 * l] % 8 != 0 {
                return false;
            }
        }
        return true;
    }

    const fn ret_size(b: &Body, t: Inst) i64 {
        return b.pool[(b.pool[t.b as usize + 2] & ~AGG) as usize];
    }

    // Whether argument `q` of call `t` of `b` is a slot's address the call takes by value, as an aggregate
    // the backend passes in registers (`argreg`, up to 32 B), chunked into power-of-two sub-chunks (`chunk_plan`),
    // every leaf an integer of at most 8 bytes, an i128 at a chunk's start, a pointer or a float, inside the
    // slot: the callee's is a copy, and the call reads each chunk.
    const fn by_value(self: &Self, b: &Body, t: Inst, q: u32) bool {
        let v = b.pool[(t.c + q) as usize];
        let sl = self.slot_of(v);
        let pt = b.pool[(t.b + 3 + q) as usize];
        if sl == NONE || (pt & AGG) == 0 {
            return false;
        }
        let lay = (pt & ~AGG) as usize;
        let size = b.pool[lay];
        let off = self.doff[v as usize];
        let lim = self.argreg.min(32);
        if size == 0 || size > lim || off < 0 || off + size as i64 > b.slots[sl as usize].size as i64 {
            return false;
        }
        for l in 0..b.pool[lay + 2] as usize {
            let ty = b.pool[lay + 4 + 2 * l] as u8;
            if ty != T_PTR && !is_int(ty) && !is_float(ty) || ty == T_I128 && b.pool[lay + 3 + 2 * l] % 8 != 0 {
                return false;
            }
        }
        return true;
    }

    // The bytes argument `q` of call `t` of `b` reads (`by_value`).
    const fn arg_size(b: &Body, t: Inst, q: u32) i64 {
        return b.pool[(b.pool[(t.b + 3 + q) as usize] & ~AGG) as usize];
    }

    // Whether the instructions before call `i` of `b` in its block (from instruction `first`, at most
    // BEFORE_MAX of them) store each chunk of the aggregate at `v` whole, with no other access of its slot
    // between: what `rename_call` leaves, and what the code generator passes in registers.
    const fn stored_before(self: &Self, b: &Body, i: u32, first: u32, v: Value) bool {
        let sl = self.slot_of(v);
        let base = self.doff[v as usize];
        let mut size: i64 = 0;
        let t = b.insts[i as usize];
        for q in 0..b.pool[t.b as usize].min(t.aux) {
            if b.pool[(t.c + q) as usize] == v {
                size = Promoter::arg_size(b, t, q);
            }
        }
        let mut offs: [u32; 6] = [0; 6];
        let mut lens: [u32; 6] = [0; 6];
        let need = chunk_plan(size, &mut offs, &mut lens);
        let mut seen: u32 = 0;
        let lo = if i - first > BEFORE_MAX {
            i - BEFORE_MAX
        } else {
            first
        };
        let mut j = i;
        // Each step goes back one instruction.
        while j > lo {
            j -= 1;
            let u = b.insts[j as usize];
            if u.op == O_STORE && self.slot_of(u.a) == sl {
                let c = self.doff[u.a as usize] + (u.c as i32) as i64 - base;
                let ch = find_chunk(&offs, &lens, need, c, size_of(b.type_of(u.b), self.ptr));
                // Not a whole chunk: the slot's fields are narrower.
                if ch == NONE {
                    break;
                }
                seen |= 1u32 << ch;
                continue;
            }
            // An access of the slot, or a call (which may take it): the run of stores ends.
            let f = op_form(u.op);
            if (f == F_LOAD || u.op == O_MEMCPY || u.op == O_MEMSET) && self.slot_of(u.a) == sl || u.op == O_MEMCPY && self.slot_of(
                u.b,
            ) == sl || f == F_CALL || f == F_CALLIND {
                break;
            }
        }
        return need != 0 && seen == (1u32 << need) - 1;
    }

    // The slot address value `v` points into at a constant offset (NONE: none).
    const fn slot_of(self: &Self, v: Value) u32 {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return NONE;
        }
        return self.dslot[v as usize];
    }

    // The slot a tracked dynamic-offset pointer `v` points into (NONE: none).
    const fn pslot_of(self: &Self, v: Value) u32 {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return NONE;
        }
        return self.pslot[v as usize];
    }

    const fn reject(self: &mut Self, v: Value) {
        let s = self.slot_of(v);
        if s != NONE {
            self.cand[s as usize] = false;
        }
        let ps = self.pslot_of(v);
        if ps != NONE {
            self.cand[ps as usize] = false;
        }
    }

    // Poison byte range `[off .. off + size)` of slot `s` so partial SROA keeps that range in memory
    // while still promoting disjoint clean fields.
    fn add_poison(self: &mut Self, b: &Body, s: u32, off: i64, size: i64) {
        let ssz = b.slots[s as usize].size as i64;
        if off < 0 || size <= 0 || off >= ssz {
            self.cand[s as usize] = false;
            return;
        }
        let n = if off + size > ssz {
            ssz - off
        } else {
            size
        };
        let ac = Acc { slot: s, off: off, size: n, ty: T_NONE, kind: W_POISON };
        self.accs.push(ac);
        self.poisons.push(ac);
    }

    // Whether any W_POISON range on slot `s` overlaps `[off .. off + n)`.
    const fn poison_overlaps(self: &Self, s: u32, off: i64, n: i64) bool {
        for p in 0..self.poisons.len() {
            let ac = self.poisons[p];
            if ac.slot == s && ac.off < off + n && off < ac.off + ac.size {
                return true;
            }
        }
        return false;
    }

    // Record the accesses of instruction `i`, of the block that starts at instruction `first`, and reject
    // the slots it lets escape (an unreached block's access too).
    fn check_uses(self: &mut Self, b: &Body, i: u32, t: Inst, first: u32, reached: bool, ops_at: []u32, ops: []Value) {
        let op = t.op;
        if op == O_LOAD && (self.slot_of(t.a) != NONE || self.pslot_of(t.a) != NONE) {
            let s = self.slot_of(t.a);
            if s != NONE {
                self.sread[s as usize] = true;
                self.cand[s as usize] = self.cand[s as usize] && reached;
                if (t.aux & MEM_VOLATILE) != 0 {
                    self.rret_useful[s as usize] = true;
                    let off = self.doff[t.a as usize] + (t.c as i32) as i64;
                    self.add_poison(b, s, off, size_of(t.ty, self.ptr));
                    return;
                }
                self.sloads[s as usize] += 1;
                self.accs.push(
                    Acc {
                        slot: s,
                        off: self.doff[t.a as usize] + (t.c as i32) as i64,
                        size: 0,
                        ty: t.ty,
                        kind: wide_kind(t.ty) | lanes_kind(t.ty),
                    },
                );
                return;
            }
            let ps = self.pslot_of(t.a);
            self.sread[ps as usize] = true;
            self.rret_useful[ps as usize] = true;
            self.cand[ps as usize] = self.cand[ps as usize] && reached;
            let d = (t.c as i32) as i64;
            let lo = self.plo[t.a as usize] + d;
            let hi = self.phi[t.a as usize] + d + size_of(t.ty, self.ptr);
            self.add_poison(b, ps, lo, hi - lo);
            return;
        }
        if op == O_STORE && (self.slot_of(t.a) != NONE || self.pslot_of(t.a) != NONE) {
            self.reject(t.b);
            let ty = b.type_of(t.b);
            let s = self.slot_of(t.a);
            if s != NONE {
                self.cand[s as usize] = self.cand[s as usize] && reached;
                self.rret_useful[s as usize] = true;
                if (t.aux & MEM_VOLATILE) != 0 {
                    let off = self.doff[t.a as usize] + (t.c as i32) as i64;
                    self.add_poison(b, s, off, size_of(ty, self.ptr));
                    return;
                }
                self.accs.push(
                    Acc {
                        slot: s,
                        off: self.doff[t.a as usize] + (t.c as i32) as i64,
                        size: 0,
                        ty: ty,
                        kind: if wide_kind(ty) == 0 {
                            0
                        } else if int_bits(b, t.b).is_some() {
                            W_CSTORE
                        } else {
                            W_VSTORE
                        },
                    },
                );
                return;
            }
            let ps = self.pslot_of(t.a);
            self.rret_useful[ps as usize] = true;
            self.cand[ps as usize] = self.cand[ps as usize] && reached;
            let d = (t.c as i32) as i64;
            let lo = self.plo[t.a as usize] + d;
            let hi = self.phi[t.a as usize] + d + size_of(ty, self.ptr);
            self.add_poison(b, ps, lo, hi - lo);
            return;
        }
        // Atomic memory operations only touch their field's byte range: poison that range rather than
        // rejecting disjoint clean fields of the same slot.
        if (op == O_ALOAD || op == O_ASTORE || op == O_ARMW || op == O_ACAS) && (self.slot_of(t.a) != NONE || self.pslot_of(
            t.a,
        ) != NONE) {
            if op != O_ALOAD {
                self.reject(t.b);
            }
            if op == O_ACAS {
                self.reject(t.c);
            }
            let vty = if op == O_ALOAD {
                t.ty
            } else {
                b.type_of(t.b)
            };
            let sz = size_of(vty, self.ptr);
            let d = if op == O_ACAS {
                0i64
            } else {
                (t.c as i32) as i64
            };
            let s = self.slot_of(t.a);
            if s != NONE {
                self.sread[s as usize] = true;
                self.rret_useful[s as usize] = true;
                self.cand[s as usize] = self.cand[s as usize] && reached;
                self.add_poison(b, s, self.doff[t.a as usize] + d, sz);
            } else {
                let ps = self.pslot_of(t.a);
                self.sread[ps as usize] = true;
                self.rret_useful[ps as usize] = true;
                self.cand[ps as usize] = self.cand[ps as usize] && reached;
                let lo = self.plo[t.a as usize] + d;
                let hi = self.phi[t.a as usize] + d + sz;
                self.add_poison(b, ps, lo, hi - lo);
            }
            return;
        }
        if op == O_PTRADD && (self.dslot[i as usize] != NONE || self.pslot[i as usize] != NONE || self.slot_of(t.a) == NONE && self.pslot_of(
            t.a,
        ) == NONE) {
            return; // a derived address, or none
        }
        if (op == O_MEMCPY || op == O_MEMSET) && (self.slot_of(t.a) != NONE || self.pslot_of(t.a) != NONE || op == O_MEMCPY && (self.slot_of(
            t.b,
        ) != NONE || self.pslot_of(t.b) != NONE)) {
            let n = const_int(b, t.c);
            let d = self.slot_of(t.a);
            let pd = self.pslot_of(t.a);
            let sv = if op == O_MEMCPY {
                self.slot_of(t.b)
            } else {
                NONE
            };
            let ps = if op == O_MEMCPY {
                self.pslot_of(t.b)
            } else {
                NONE
            };
            let byte = if op == O_MEMSET {
                if let Some(xb) = int_bits(b, t.b) {
                    (xb & 0xFF) as i64
                } else {
                    -1i64
                }
            } else {
                0i64
            };
            if op == O_MEMSET {
                self.reject(t.b);
            }
            self.reject(t.c);
            if n <= 0 || n > 4096 || !reached || d != NONE && d == sv || op == O_MEMSET && byte < 0 || pd != NONE || ps != NONE {
                if !reached {
                    self.reject(t.a);
                    if op == O_MEMCPY {
                        self.reject(t.b);
                    }
                    return;
                }
                if d != NONE {
                    self.sread[d as usize] = true;
                    self.rret_useful[d as usize] = true;
                    let off = self.doff[t.a as usize];
                    let sz = if n > 0 {
                        n
                    } else {
                        b.slots[d as usize].size as i64 - off
                    };
                    self.add_poison(b, d, off, sz);
                } else if pd != NONE {
                    self.sread[pd as usize] = true;
                    self.rret_useful[pd as usize] = true;
                    let lo = self.plo[t.a as usize];
                    let hi = if n > 0 {
                        self.phi[t.a as usize] + n
                    } else {
                        b.slots[pd as usize].size as i64
                    };
                    self.add_poison(b, pd, lo, hi - lo);
                }
                if sv != NONE {
                    self.sread[sv as usize] = true;
                    self.rret_useful[sv as usize] = true;
                    let off = self.doff[t.b as usize];
                    let sz = if n > 0 {
                        n
                    } else {
                        b.slots[sv as usize].size as i64 - off
                    };
                    self.add_poison(b, sv, off, sz);
                } else if ps != NONE {
                    self.sread[ps as usize] = true;
                    self.rret_useful[ps as usize] = true;
                    let lo = self.plo[t.b as usize];
                    let hi = if n > 0 {
                        self.phi[t.b as usize] + n
                    } else {
                        b.slots[ps as usize].size as i64
                    };
                    self.add_poison(b, ps, lo, hi - lo);
                }
                return;
            }
            if d != NONE {
                self.sread[d as usize] = true;
                self.rret_useful[d as usize] = true;
            }
            if sv != NONE {
                self.sread[sv as usize] = true;
                self.rret_useful[sv as usize] = true;
            }
            self.copies.push(
                Copy {
                    inst: i,
                    dslot: d,
                    doff: if d != NONE {
                        self.doff[t.a as usize]
                    } else {
                        0i64
                    },
                    sslot: sv,
                    soff: if sv != NONE {
                        self.doff[t.b as usize]
                    } else {
                        0i64
                    },
                    size: n,
                    byte: byte as u64,
                },
            );
            return;
        }
        // A call that takes a slot by value (`by_value`) or returns an aggregate into a slot (`ret_by_value`).
        if op == O_CALL || op == O_CALLIND {
            let np = b.pool[t.b as usize].min(t.aux);
            let mut any = false;
            if self.argreg != 0 {
                for q in 0..np {
                    any = any || self.by_value(b, t, q);
                }
            }
            let rret = self.ret_by_value(b, t);
            if any || rret {
                if op == O_CALLIND {
                    self.reject(t.a);
                }
                let rnp = b.pool[t.b as usize];
                for q in 0..t.aux as u32 {
                    let v = b.pool[(t.c + q) as usize];
                    if rret && q == rnp {
                        let s = self.slot_of(v);
                        self.cand[s as usize] = self.cand[s as usize] && reached;
                        self.rret_slot[i as usize] = s;
                        self.rret_calls.push(i);
                        self.rret_cnt[s as usize] += 1;
                        continue;
                    }
                    if self.argreg == 0 || q >= np || !self.by_value(b, t, q) {
                        self.reject(v);
                        continue;
                    }
                    let s = self.slot_of(v);
                    self.cand[s as usize] = self.cand[s as usize] && reached;
                    self.rret_useful[s as usize] = true;
                    self.cargs_cnt[s as usize] += 1;
                    let n = Promoter::arg_size(b, t, q);
                    let mut offs: [u32; 6] = [0; 6];
                    let mut lens: [u32; 6] = [0; 6];
                    let nc = (chunk_plan(n, &mut offs, &mut lens) as usize).min(6);
                    let base_off = self.doff[v as usize];
                    for c in 0..nc {
                        self.accs.push(
                            Acc {
                                slot: s,
                                off: base_off + offs[c] as i64,
                                size: 0,
                                ty: int_type(lens[c]),
                                kind: W_LOAD,
                            },
                        );
                    }
                    if self.cfirst[i as usize] == NONE {
                        self.cfirst[i as usize] = self.cargs.len() as u32;
                    }
                    self.cargs.push(i as u64 << 32 | q as u64);
                    self.cblk.push(first);
                }
                return;
            }
        }
        // Any other use of a derived address lets it escape: an operand or an edge's argument (`ops`).
        for u in ops_at[i as usize]..ops_at[i as usize + 1] {
            self.reject(ops[u as usize]);
        }
    }

    // ---- Fields --------------------------------------------------------------------------------------

    // The fields of every candidate slot, and per instruction the field it reads or writes; a slot whose
    // accesses overlap with another type, or have too many fields, stops being a candidate. Copies between
    // two candidates share their fields first (two rounds), then the bytes a copy covers but no access
    // names become integer fields. False when no candidate is left.
    fn fields(self: &mut Self, b: &Body) bool {
        let ns = b.slots.len();
        if self.copies.len() == 0 {
            self.build_fields(b, self.rret_calls.len() != 0);
        } else {
            // Multi-hop sharing across chained aggregate copies, on the accesses alone; then the gaps.
            let max_rounds = ns.min(16);
            for _round in 0..max_rounds {
                self.build_fields(b, false);
                // A copy between two non-partial candidates gives each side the other's fields.
                let n0 = self.accs.len();
                for c in 0..self.copies.len() {
                    let cp = self.copies[c];
                    if cp.dslot == NONE || cp.sslot == NONE || !self.cand[cp.dslot as usize] || !self.cand[cp.sslot as usize] || self.partial[cp.dslot as usize] || self.partial[cp.sslot as usize] {
                        continue;
                    }
                    self.share(cp.sslot, cp.soff, cp.dslot, cp.doff, cp.size);
                    self.share(cp.dslot, cp.doff, cp.sslot, cp.soff, cp.size);
                }
                if self.accs.len() == n0 {
                    break;
                }
            }
            // A slot only copies touch, copied to or from a slot that stays in memory, stays too: its fields
            // would be integer words, whose stores into the other slot keep that one in memory for good,
            // where a later promotion (once unrolling gives its accesses constant offsets) takes both with
            // the other's types.
            fill(&mut self.typed, ns, false);
            for a in 0..self.accs.len() {
                self.typed[self.accs[a].slot as usize] = true;
            }
            for c in 0..self.copies.len() {
                let cp = self.copies[c];
                if cp.dslot != NONE && cp.sslot != NONE {
                    if !self.typed[cp.dslot as usize] && !self.cand[cp.sslot as usize] {
                        self.cand[cp.dslot as usize] = false;
                    }
                    if !self.typed[cp.sslot as usize] && !self.cand[cp.dslot as usize] {
                        self.cand[cp.sslot as usize] = false;
                    }
                }
            }
            self.build_fields(b, true);
        }
        // Validate copies, loads/stores, `by_value` args, and `rret` calls together to a fixpoint:
        // poisoning a range or dropping a slot can turn a slot partial and require re-checking copies.
        for _ in 0..ns * 4 + 4 {
            fill(&mut self.fid, b.insts.len(), NONE);
            fill(&mut self.lane, b.insts.len(), NONE);
            fill(&mut self.spanned, b.insts.len(), false);
            fill(&mut self.part, b.insts.len(), NONE);
            let mut any = false;
            for s in 0..ns {
                any = any || self.cand[s];
            }
            if !any {
                return false;
            }
            let mut dropped = false;
            // A field a copy or a fill covers in part (or a copy reading a partial slot's promoted bytes,
            // or writing a partial slot's promoted bytes from a promoted source) poisons only the copy's
            // byte range so disjoint clean fields can still promote via partial SROA.
            for c in 0..self.copies.len() {
                let cp = self.copies[c];
                let op = b.insts[cp.inst as usize].op;
                for side in 0..2 {
                    let (cs, co) = if side == 0 {
                        (cp.dslot, cp.doff)
                    } else {
                        (cp.sslot, cp.soff)
                    };
                    if cs == NONE || !self.cand[cs as usize] {
                        continue;
                    }
                    let mut bad = false;
                    for f in self.fat[cs as usize]..self.fat[cs as usize + 1] {
                        let fl = self.flds[f as usize];
                        let fw = size_of(fl.ty, self.ptr);
                        let overlaps = fl.off < co + cp.size && co < fl.off + fw;
                        if !overlaps {
                            continue;
                        }
                        let partial_dst_ok = self.partial[cs as usize] && side == 0 && (op == O_MEMSET || cp.sslot == NONE || !self.cand[cp.sslot as usize]);
                        let memset_part_ok = op == O_MEMSET && side == 0 && !is_vec(fl.ty) && fl.ty != T_I128 && conv_op(
                            fl.ty,
                            int_type(fw as u32),
                            self.ptr,
                        ) != NO_CONV;
                        if !in_range(fl, co, cp.size, self.ptr) && !memset_part_ok || self.partial[cs as usize] && !partial_dst_ok {
                            bad = true;
                            break;
                        }
                    }
                    if bad {
                        self.add_poison(b, cs, co, cp.size);
                        dropped = true;
                    }
                }
            }
            // The two sides of a copy between non-partial candidates must have the same fields.
            for c in 0..self.copies.len() {
                let cp = self.copies[c];
                if cp.dslot == NONE || cp.sslot == NONE || !self.cand[cp.dslot as usize] || !self.cand[cp.sslot as usize] || self.partial[cp.dslot as usize] || self.partial[cp.sslot as usize] {
                    continue;
                }
                if !self.same_fields(cp.dslot, cp.doff, cp.sslot, cp.soff, cp.size) {
                    self.cand[cp.dslot as usize] = false;
                    self.cand[cp.sslot as usize] = false;
                    dropped = true;
                }
            }
            if dropped {
                self.build_fields(b, true);
                continue;
            }
            for i in 0..b.insts.len() {
                let t = b.insts[i];
                if (t.op == O_LOAD || t.op == O_STORE) && (t.aux & MEM_VOLATILE) == 0 && self.slot_of(t.a) != NONE {
                    let s = self.slot_of(t.a);
                    if self.cand[s as usize] {
                        let ty = if t.op == O_LOAD {
                            t.ty
                        } else {
                            b.type_of(t.b)
                        };
                        let off = self.doff[t.a as usize] + (t.c as i32) as i64;
                        let sz = size_of(ty, self.ptr);
                        if self.partial[s as usize] && !self.overlaps_any_field(s, off, sz) {
                            continue;
                        }
                        self.fid[i] = self.field_at(s, off, ty);
                        if self.fid[i] == NONE {
                            let (f, k) = self.lane_at(s, off, ty);
                            self.fid[i] = f;
                            self.lane[i] = k;
                        }
                        if self.fid[i] == NONE {
                            let pf = if wide_kind(ty) != 0 {
                                self.part_at(s, off, sz)
                            } else {
                                NONE
                            };
                            if t.op == O_LOAD && wide_kind(ty) != 0 && self.spannable_load(s, off, sz) || t.op == O_LOAD && self.lanes_held(
                                s,
                                off,
                                ty,
                            ) {
                                self.spanned[i] = true;
                            } else if pf != NONE {
                                self.fid[i] = pf;
                                self.part[i] = (off - self.flds[pf as usize].off) as u32;
                            } else if t.op == O_STORE && wide_kind(ty) != 0 && int_bits(b, t.b).is_some() && self.spannable(
                                s,
                                off,
                                sz,
                            ) && self.gaps_zero(s, off, sz, int_bits(b, t.b).unwrap()) {
                                self.spanned[i] = true;
                            } else if t.op == O_STORE && wide_kind(ty) != 0 && self.spannable(s, off, sz) && !self.gaps_read(
                                s,
                                off,
                                sz,
                            ) {
                                self.spanned[i] = true;
                            } else if self.fat[s as usize + 1] - self.fat[s as usize] > 1 {
                                self.add_poison(b, s, off, sz);
                                dropped = true;
                            } else {
                                self.cand[s as usize] = false;
                                dropped = true;
                            }
                        }
                    }
                }
            }
            // A call's chunk is a field, or spans the fields in it (for partial slots, only clean ranges promote).
            for x in 0..self.cargs.len() {
                let t = b.insts[(self.cargs[x] >> 32) as usize];
                let q = self.cargs[x] as u32;
                let v = b.pool[(t.c + q) as usize];
                let s = self.slot_of(v);
                if !self.cand[s as usize] {
                    continue;
                }
                let n = Promoter::arg_size(b, t, q);
                let doff = self.doff[v as usize];
                if self.partial[s as usize] && (self.poison_overlaps(s, doff, n) || !self.covered_by_fields(s, doff, n)) {
                    if self.overlaps_any_field(s, doff, n) {
                        self.add_poison(b, s, doff, n);
                        dropped = true;
                    }
                    continue;
                }
                let mut offs: [u32; 6] = [0; 6];
                let mut lens: [u32; 6] = [0; 6];
                let nc = chunk_plan(n, &mut offs, &mut lens);
                for c in 0..nc as usize {
                    let off = doff + offs[c] as i64;
                    let cn = lens[c] as i64;
                    if self.cand[s as usize] && self.field_at(s, off, int_type(lens[c])) == NONE && !self.spannable_load(
                        s,
                        off,
                        cn,
                    ) {
                        self.cand[s as usize] = false;
                        dropped = true;
                    }
                }
            }
            // Every promoted field overlapping an aggregate return (`rret`) must lie cleanly inside one chunk of it.
            for x in 0..self.rret_calls.len() {
                let ci = self.rret_calls[x];
                let s = self.rret_slot[ci as usize];
                if !self.cand[s as usize] {
                    continue;
                }
                let t = b.insts[ci as usize];
                let rv = b.pool[(t.c + b.pool[t.b as usize]) as usize];
                let doff = self.doff[rv as usize];
                let n = Promoter::ret_size(b, t);
                if self.partial[s as usize] && (self.poison_overlaps(s, doff, n) || !self.covered_by_fields(s, doff, n)) {
                    if self.overlaps_any_field(s, doff, n) {
                        self.add_poison(b, s, doff, n);
                        dropped = true;
                    }
                    continue;
                }
                let mut offs: [u32; 6] = [0; 6];
                let mut lens: [u32; 6] = [0; 6];
                let nc = chunk_plan(n, &mut offs, &mut lens);
                for f in self.fat[s as usize]..self.fat[s as usize + 1] {
                    let fl = self.flds[f as usize];
                    let fb = size_of(fl.ty, self.ptr);
                    if fl.off >= doff + n || doff >= fl.off + fb {
                        continue;
                    }
                    let rel = fl.off - doff;
                    if rel < 0 || rel + fb > n || chunk_containing(&offs, &lens, nc, rel, fb) == NONE || is_vec(fl.ty) {
                        self.cand[s as usize] = false;
                        dropped = true;
                        break;
                    }
                }
            }
            if !dropped {
                return true;
            }
            self.build_fields(b, true);
        }
        return false;
    }

    // Add to slot `d`'s accesses the fields of slot `s` in bytes `so` to `so + n`, at `do`.
    // An integer field spans the narrower fields of `d` there as a load and a store of another integer
    // do (`spans`): the copy moves their bytes in their places, and the next round gives `s` those fields,
    // so both sides end with the narrower ones (an array of 4-byte words one side copies as 8-byte words).
    fn share(self: &mut Self, s: u32, so: i64, d: u32, dof: i64, n: i64) {
        for f in self.fat[s as usize]..self.fat[s as usize + 1] {
            let fl = self.flds[f as usize];
            if fl.off >= so && fl.off + size_of(fl.ty, self.ptr) <= so + n {
                let kind = ast::pick(wide_kind(fl.ty) != 0, W_LOAD | W_VSTORE, 0u8);
                self.accs.push(Acc { slot: d, off: fl.off - so + dof, size: 0, ty: fl.ty, kind: kind });
            }
        }
    }

    // Whether slot `a`'s fields in bytes `ao` to `ao + n` are slot `c`'s in `co` to `co + n`.
    const fn same_fields(self: &Self, a: u32, ao: i64, c: u32, co: i64, n: i64) bool {
        let mut fa = self.fat[a as usize];
        let mut fc = self.fat[c as usize];
        // Each step passes one field of each: at most FIELDS_MAX + 1 steps.
        for _ in 0..FIELDS_MAX + 1 {
            while fa < self.fat[a as usize + 1] && !(self.flds[fa as usize].off >= ao && self.flds[fa as usize].off < ao + n) {
                fa += 1;
            }
            while fc < self.fat[c as usize + 1] && !(self.flds[fc as usize].off >= co && self.flds[fc as usize].off < co + n) {
                fc += 1;
            }
            let ea = fa >= self.fat[a as usize + 1];
            let ec = fc >= self.fat[c as usize + 1];
            if ea || ec {
                return ea && ec;
            }
            let x = self.flds[fa as usize];
            let y = self.flds[fc as usize];
            if x.off - ao != y.off - co || x.ty != y.ty {
                return false;
            }
            fa += 1;
            fc += 1;
        }
        return false;
    }

    // The fields of every candidate from its accesses (and the gaps of its copies when `gaps`).
    fn build_fields(self: &mut Self, b: &Body, gaps: bool) {
        let ns = b.slots.len();
        // The accesses by slot: a counting sort.
        fill(&mut self.fat, ns + 1, 0);
        for a in 0..self.accs.len() {
            self.fat[self.accs[a].slot as usize + 1] += 1;
        }
        for s in 0..ns {
            self.fat[s + 1] += self.fat[s];
        }
        self.mark.truncate(0);
        self.mark.extend_copy(&self.fat);
        self.tmp.truncate(0);
        for _ in 0..self.accs.len() {
            self.tmp.push(Fld { off: 0, sz: 0, ty: T_NONE, w: 0 });
        }
        // Each slot's distinct accesses: one equal to another adds no field. The scan for an equal one stops
        // past ACCS_MAX of them, where the slot stays in memory anyway.
        for a in 0..self.accs.len() {
            let ac = self.accs[a];
            let sl = ac.slot as usize;
            let f = Fld { off: ac.off, sz: ac.size as u32, ty: ac.ty, w: ac.kind };
            let lo = self.fat[sl] as usize;
            let mut q = lo;
            while q < self.mark[sl] as usize && q - lo <= ACCS_MAX && !(self.tmp[q].off == f.off && self.tmp[q].sz == f.sz && self.tmp[q].ty == f.ty && self.tmp[q].w == f.w) {
                q += 1;
            }
            if q == self.mark[sl] as usize || q - lo > ACCS_MAX {
                self.tmp[self.mark[sl] as usize] = f;
                self.mark[sl] += 1;
            }
        }
        self.flds.truncate(0);
        let mut at = replace(&mut self.fat_spare, Vector::<u32>::new());
        at.truncate(0);
        at.push(0);
        for s in 0..ns {
            let lo = self.fat[s] as usize;
            let hi = self.mark[s] as usize;
            let start = self.flds.len();
            if self.cand[s] {
                if hi - lo > ACCS_MAX {
                    self.cand[s] = false;
                } else {
                    self.partial[s] = false;
                    sort_fields(&mut self.tmp, lo, hi);
                    // Accesses that overlap otherwise span fields when they may (`spans`), else partition
                    // disjoint byte ranges and promote the clean partitions (partial SROA).
                    if !self.merge(lo, hi, start) {
                        self.flds.truncate(start);
                        if !(self.spans(lo, hi) && self.merge(lo, hi, start)) {
                            self.flds.truncate(start);
                            if self.merge_partial(s as u32, lo, hi, start) {
                                self.partial[s] = true;
                            } else {
                                self.cand[s] = false;
                            }
                        }
                    }
                }
                if self.cand[s] && gaps && !self.partial[s] {
                    self.fill_gaps(b, s as u32, start);
                }
                if !self.cand[s] || self.flds.len() - start > FIELDS_MAX as usize {
                    self.cand[s] = false;
                    self.flds.truncate(start);
                }
            }
            at.push(self.flds.len() as u32);
        }
        self.fat_spare = replace(&mut self.fat, at);
    }

    // The fields of the accesses `tmp[lo .. hi]` (one slot's, sorted) but those marked W_SPANS, pushed from
    // `flds[start]`: equal accesses merge. False at two that overlap otherwise.
    fn merge(self: &mut Self, lo: usize, hi: usize, start: usize) bool {
        // Whether an access took a lane of the last field's own lane type.
        let mut own_lane = false;
        for j in lo..hi {
            let mut f = self.tmp[j];
            if (f.w & W_POISON) != 0 {
                return false;
            }
            if (f.w & W_SPANS) != 0 {
                continue;
            }
            f.w = 0;
            let n = self.flds.len();
            // The same bytes as another type that converts to the field's: one field.
            if n > start && self.flds[n - 1].off == f.off && conv_op(f.ty, self.flds[n - 1].ty, self.ptr) != NO_CONV {
                continue;
            }
            // A lane of a vector field is part of it; a vector over lane 0 takes its place.
            if n > start && is_lane(self.flds[n - 1], f) {
                own_lane = true;
                continue;
            }
            if n > start && self.flds[n - 1].off == f.off && is_lane(f, self.flds[n - 1]) {
                self.flds[n - 1] = f;
                own_lane = true;
                continue;
            }
            // A vector whose bytes narrower integers take (x86-64's `__m128i` of 8-byte lanes over 4-byte
            // words): the vector of those lanes, which the vector's accesses convert to (`conv_op`), when
            // no access took one of its own lanes.
            if n > start && !own_lane && retyped(self.flds[n - 1], f) != T_NONE {
                self.flds.index_mut(n - 1).ty = retyped(self.flds[n - 1], f);
                own_lane = true;
                continue;
            }
            if n > start && self.flds[n - 1].off == f.off && retyped(f, self.flds[n - 1]) != T_NONE {
                self.flds[n - 1] = Fld { off: f.off, sz: 0, ty: retyped(f, self.flds[n - 1]), w: 0 };
                own_lane = true;
                continue;
            }
            if n > start && self.flds[n - 1].off + size_of(self.flds[n - 1].ty, self.ptr) > f.off {
                return false;
            }
            self.flds.push(f);
            own_lane = false;
        }
        return true;
    }

    // Partition sorted accesses `tmp[lo..hi]` of slot `s` into disjoint connected byte intervals and
    // promote every non-poisoned clean interval into `flds`, leaving conflicting/volatile/dynamic
    // intervals in memory (and recording unmerged intervals in `poisons`).
    fn merge_partial(self: &mut Self, s: u32, lo: usize, hi: usize, start: usize) bool {
        let mut j = lo;
        while j < hi {
            let c_lo = j;
            let mut max_end = self.tmp[j].off + fld_size(self.tmp[j], self.ptr);
            let mut poison = (self.tmp[j].w & W_POISON) != 0;
            j += 1;
            while j < hi && self.tmp[j].off < max_end {
                let end = self.tmp[j].off + fld_size(self.tmp[j], self.ptr);
                if end > max_end {
                    max_end = end;
                }
                if (self.tmp[j].w & W_POISON) != 0 {
                    poison = true;
                }
                j += 1;
            }
            if poison {
                let off0 = self.tmp[c_lo].off;
                if max_end > off0 {
                    self.poisons.push(Acc { slot: s, off: off0, size: max_end - off0, ty: T_NONE, kind: W_POISON });
                }
                continue;
            }
            for q in c_lo..j {
                self.tmp.index_mut(q).w &= ~W_SPANS;
            }
            let cur = self.flds.len();
            if !self.merge(c_lo, j, cur) {
                self.flds.truncate(cur);
                if !(self.spans(c_lo, j) && self.merge(c_lo, j, cur)) {
                    self.flds.truncate(cur);
                    let off0 = self.tmp[c_lo].off;
                    if max_end > off0 {
                        self.poisons.push(Acc { slot: s, off: off0, size: max_end - off0, ty: T_NONE, kind: W_POISON });
                    }
                }
            }
        }
        return self.flds.len() > start;
    }

    const fn overlaps_any_field(self: &Self, s: u32, off: i64, size: i64) bool {
        for f in self.fat[s as usize]..self.fat[s as usize + 1] {
            let fl = self.flds[f as usize];
            if fl.off < off + size && off < fl.off + size_of(fl.ty, self.ptr) {
                return true;
            }
        }
        return false;
    }

    // Whether every byte of `[off .. off + n)` lies inside promoted fields of slot `s` (sorted, disjoint).
    const fn covered_by_fields(self: &Self, s: u32, off: i64, n: i64) bool {
        let mut p = off;
        let end = off + n;
        for f in self.fat[s as usize]..self.fat[s as usize + 1] {
            let fl = self.flds[f as usize];
            let fe = fl.off + size_of(fl.ty, self.ptr);
            if fe <= p {
                continue;
            }
            if fl.off > p {
                return false;
            }
            p = fe;
            if p >= end {
                return true;
            }
        }
        return p >= end;
    }

    // Whether every byte of store `tmp[j]` read by any `W_LOAD` in `tmp[lo..hi]` is covered by narrower
    // stores strictly inside `tmp[j]` (so splitting `tmp[j]` into narrower fields leaves no read gap).
    const fn store_covers_reads(self: &Self, lo: usize, hi: usize, j: usize) bool {
        let a = self.tmp[j];
        let ae = a.off + size_of(a.ty, self.ptr);
        let cstore = (a.w & W_CSTORE) != 0;
        for r in lo..hi {
            let ld = self.tmp[r];
            if (ld.w & W_LOAD) == 0 || (ld.w & W_POISON) != 0 {
                continue;
            }
            let le = ld.off + size_of(ld.ty, self.ptr);
            let b_lo = ast::pick(ld.off > a.off, ld.off, a.off);
            let b_hi = if le < ae {
                le
            } else {
                ae
            };
            for p in b_lo..b_hi {
                let mut cov = false;
                for q in lo..hi {
                    if q == j {
                        continue;
                    }
                    let c = self.tmp[q];
                    if (c.w & W_POISON) != 0 || c.off >= ae {
                        continue;
                    }
                    let ce = c.off + size_of(c.ty, self.ptr);
                    let is_st = (c.w & (W_CSTORE | W_VSTORE)) != 0 || cstore && c.w == 0;
                    if is_st && a.off <= c.off && ce <= ae && ce - c.off < ae - a.off && c.off <= p && p < ce {
                        cov = true;
                        break;
                    }
                }
                if !cov {
                    return false;
                }
            }
        }
        return true;
    }

    // Mark W_SPANS each load of `tmp[lo .. hi]` (one slot's, sorted) that may span fields (`Acc.kind`)
    // and overlaps another access that is not the same field (the same offset in a type that converts, or a
    // lane of it), each wide store whose narrower stores cover every read byte, and each narrow store strictly
    // inside a wider non-split scalar field (`part_at` read-modify-write). Whether any.
    const fn spans(self: &mut Self, lo: usize, hi: usize) bool {
        let mut any = false;
        for j in lo..hi {
            let a = self.tmp[j];
            if a.w == 0 || (a.w & W_POISON) != 0 {
                continue;
            }
            let ae = a.off + size_of(a.ty, self.ptr);
            let is_st = (a.w & (W_CSTORE | W_VSTORE)) != 0;
            // The accesses are by offset: those from `ae` on overlap none of its bytes.
            for q in lo..hi {
                let c = self.tmp[q];
                if (c.w & W_POISON) != 0 {
                    continue;
                }
                if c.off >= ae {
                    break;
                }
                let ce = c.off + size_of(c.ty, self.ptr);
                let same = c.off == a.off && conv_op(c.ty, a.ty, self.ptr) != NO_CONV || is_lane(a, c) || is_lane(c, a);
                if q == j || same || a.off >= ce {
                    continue;
                }
                if !is_st {
                    // Load: spans overlapping accesses (for vectors, only across its edges).
                    let crosses = !is_vec(a.ty) || c.off < a.off || ce > ae;
                    if crosses {
                        self.tmp[j].w = a.w | W_SPANS;
                        any = true;
                        break;
                    }
                    continue;
                }
                // Wide store holding a narrower access: split only when narrower stores cover every read byte.
                let held = a.off <= c.off && ce <= ae && ce - c.off < ae - a.off;
                let kind_ok = (a.w & W_VSTORE) == 0 || (c.w & (W_CSTORE | W_VSTORE)) != 0;
                if held && kind_ok && self.store_covers_reads(lo, hi, j) {
                    self.tmp[j].w = a.w | W_SPANS;
                    any = true;
                    break;
                }
                // Narrow store strictly inside a wider non-vector scalar store that does NOT split:
                // mark the narrow store W_SPANS so `fields` binds it as a `part_at` read-modify-write.
                let inside = c.off <= a.off && ae <= ce && ae - a.off < ce - c.off;
                let wide_scalar = !is_vec(c.ty) && c.ty != T_I128 && conv_op(
                    c.ty,
                    int_type((ce - c.off) as u32),
                    self.ptr,
                ) != NO_CONV;
                let c_st = (c.w & (W_CSTORE | W_VSTORE)) != 0;
                if inside && wide_scalar && c_st && !self.store_covers_reads(lo, hi, q) {
                    self.tmp[j].w = a.w | W_SPANS;
                    any = true;
                    break;
                }
            }
        }
        return any;
    }

    // Fill uncovered bytes in `[lo .. lo + n)` of slot `s` into `self.gap` with aligned integer fields;
    // when `chunk8` is true (an `rret` aggregate return), keep every gap field inside one 8-byte chunk
    // relative to `lo`. Returns false if `FIELDS_MAX` is exceeded.
    fn fill_range(self: &mut Self, s: u32, lo: i64, n: i64, chunk8: bool) bool {
        let mut p = lo;
        while p < lo + n {
            let mut covered: i64 = -1;
            for f in 0..self.gap.len() {
                let fl = self.gap[f];
                if fl.off <= p && p < fl.off + size_of(fl.ty, self.ptr) {
                    covered = fl.off + size_of(fl.ty, self.ptr);
                }
            }
            if covered > p {
                p = covered;
                continue;
            }
            let mut ge = lo + n;
            if chunk8 {
                let ce = lo + ((p - lo) / 8 + 1) * 8;
                if ce < ge {
                    ge = ce;
                }
            }
            for f in 0..self.gap.len() {
                let fl = self.gap[f];
                if fl.off > p && fl.off < ge {
                    ge = fl.off;
                }
            }
            let al_off = if chunk8 {
                p - lo
            } else {
                p
            };
            let mut w: i64 = 8;
            while w > 1 && (al_off % w != 0 || p + w > ge) {
                w /= 2;
            }
            let ty = if w == 8 {
                T_I64
            } else if w == 4 {
                T_I32
            } else if w == 2 {
                T_I16
            } else {
                T_I8
            };
            self.gap.push(Fld { off: p, sz: 0, ty: ty, w: 0 });
            p += w;
            if self.gap.len() > FIELDS_MAX as usize {
                self.cand[s as usize] = false;
                return false;
            }
        }
        return true;
    }

    // The bytes of slot `s`'s aggregate returns and copies that no field (from `flds[start ..]`) covers:
    // integer fields, each the widest of 8, 4, 2 or 1 bytes its offset is aligned to that fits.
    fn fill_gaps(self: &mut Self, b: &Body, s: u32, start: usize) {
        let end = self.flds.len();
        self.gap.truncate(0);
        for f in start..end {
            self.gap.push(self.flds[f]);
        }
        for x in 0..self.rret_calls.len() {
            let ci = self.rret_calls[x];
            if self.rret_slot[ci as usize] != s {
                continue;
            }
            let t = b.insts[ci as usize];
            let rv = b.pool[(t.c + b.pool[t.b as usize]) as usize];
            if !self.fill_range(s, self.doff[rv as usize], Promoter::ret_size(b, t), true) {
                return;
            }
        }
        for c in 0..self.copies.len() {
            let cp = self.copies[c];
            for side in 0..2 {
                let (cs, co) = if side == 0 {
                    (cp.dslot, cp.doff)
                } else {
                    (cp.sslot, cp.soff)
                };
                if cs != s {
                    continue;
                }
                if !self.fill_range(s, co, cp.size, false) {
                    return;
                }
            }
        }
        let n = self.gap.len();
        sort_fields(&mut self.gap, 0, n);
        self.flds.truncate(start);
        for f in 0..n {
            self.flds.push(self.gap[f]);
        }
    }

    // Whether every field of slot `s` overlapping `[off .. off + n)` is a non-vector, non-i128 scalar
    // whose overlapping bytes can be extracted and combined (`span_value` for loads and `by_value` chunks).
    const fn spannable_load(self: &Self, s: u32, off: i64, n: i64) bool {
        if self.partial[s as usize] && (self.poison_overlaps(s, off, n) || !self.covered_by_fields(s, off, n)) {
            return false;
        }
        for f in self.fat[s as usize]..self.fat[s as usize + 1] {
            let fl = self.flds[f as usize];
            let fe = fl.off + size_of(fl.ty, self.ptr);
            if fl.off < off + n && off < fe && (is_vec(fl.ty) || fl.ty == T_I128 || conv_op(
                fl.ty,
                int_type(size_of(fl.ty, self.ptr) as u32),
                self.ptr,
            ) == NO_CONV) {
                return false;
            }
        }
        return true;
    }

    // Whether the fields of slot `s` that bytes `off` to `off + n` overlap all lie in them, each a scalar
    // whose bits an integer of its size holds (`spanned` stores).
    const fn spannable(self: &Self, s: u32, off: i64, n: i64) bool {
        if self.partial[s as usize] && (self.poison_overlaps(s, off, n) || !self.covered_by_fields(s, off, n)) {
            return false;
        }
        for f in self.fat[s as usize]..self.fat[s as usize + 1] {
            let fl = self.flds[f as usize];
            let fe = fl.off + size_of(fl.ty, self.ptr);
            if fl.off < off + n && off < fe && (fl.off < off || fe > off + n || is_vec(fl.ty) || fl.ty == T_I128 || conv_op(
                fl.ty,
                int_type(size_of(fl.ty, self.ptr) as u32),
                self.ptr,
            ) == NO_CONV) {
                return false;
            }
        }
        return true;
    }

    // Whether each lane of a vector of type `ty` at byte `off` of slot `s` is a field of its lane type or a
    // lane of a vector field of it, but for consecutive lanes of one wider vector field: one load reads
    // them, where lanes take two instructions each.
    const fn lanes_held(self: &Self, s: u32, off: i64, ty: u8) bool {
        if !is_vec(ty) {
            return false;
        }
        let lt = lane_type(ty);
        let eb = size_of(lt, self.ptr);
        let (f0, k0) = self.lane_at(s, off, lt);
        let mut part = f0 != NONE;
        for q in 0..lanes(ty) {
            let o = off + q as i64 * eb;
            let sf = self.field_at(s, o, lt);
            let (f, k) = self.lane_at(s, o, lt);
            if sf == NONE && f == NONE {
                return false;
            }
            part = part && sf == NONE && f == f0 && k == k0 + q;
        }
        return !part;
    }

    // Whether an integer load of slot `s` (which may span fields, reading 0 where none is) covers one of
    // bytes `off` to `off + n` that no field holds.
    const fn gaps_read(self: &Self, s: u32, off: i64, n: i64) bool {
        for a in 0..self.accs.len() {
            let ac = self.accs[a];
            if ac.slot != s || (ac.kind & W_LOAD) == 0 {
                continue;
            }
            let lo = ast::pick(ac.off > off, ac.off, off);
            let ae = ac.off + size_of(ac.ty, self.ptr);
            let hi = if ae < off + n {
                ae
            } else {
                off + n
            };
            for p in lo..hi {
                let mut held = false;
                for f in self.fat[s as usize]..self.fat[s as usize + 1] {
                    let fl = self.flds[f as usize];
                    held = held || fl.off <= p && p < fl.off + size_of(fl.ty, self.ptr);
                }
                if !held {
                    return true;
                }
            }
        }
        return false;
    }

    // Whether the bytes of constant `c` (`n` bytes at `off` of slot `s`) that no field holds are 0.
    const fn gaps_zero(self: &Self, s: u32, off: i64, n: i64, c: u64) bool {
        for p in 0..n {
            let mut held = false;
            for f in self.fat[s as usize]..self.fat[s as usize + 1] {
                let fl = self.flds[f as usize];
                held = held || fl.off <= off + p && off + p < fl.off + size_of(fl.ty, self.ptr);
            }
            if !held && (c >> (8 * p) as u64 & 0xFF) != 0 {
                return false;
            }
        }
        return true;
    }

    // The global index of slot `s`'s field wider than `n` bytes that holds bytes `off` to `off + n`, a
    // scalar whose bits an integer of its size holds (a load of them reads part of it); NONE when none.
    const fn part_at(self: &Self, s: u32, off: i64, n: i64) u32 {
        for f in self.fat[s as usize]..self.fat[s as usize + 1] {
            let fl = self.flds[f as usize];
            let fw = size_of(fl.ty, self.ptr);
            if fl.off <= off && off + n <= fl.off + fw && fw > n && !is_vec(fl.ty) && fl.ty != T_I128 && conv_op(
                fl.ty,
                int_type(fw as u32),
                self.ptr,
            ) != NO_CONV {
                return f;
            }
        }
        return NONE;
    }

    // The global index of slot `s`'s field at `off` whose type `ty` converts to (NONE: none).
    // The vector field of slot `s` that bytes `off` as `ty` are a lane of, and the lane; NONE twice when
    // none.
    const fn lane_at(self: &Self, s: u32, off: i64, ty: u8) (u32, u32) {
        for f in self.fat[s as usize]..self.fat[s as usize + 1] {
            let fl = self.flds[f as usize];
            if is_lane(fl, Fld { off: off, sz: 0, ty: ty, w: 0 }) {
                return (f, ((off - fl.off) / size_of(ty, self.ptr)) as u32);
            }
        }
        return (NONE, NONE);
    }

    const fn field_at(self: &Self, s: u32, off: i64, ty: u8) u32 {
        for f in self.fat[s as usize]..self.fat[s as usize + 1] {
            if self.flds[f as usize].off == off && conv_op(ty, self.flds[f as usize].ty, self.ptr) != NO_CONV {
                return f;
            }
        }
        return NONE;
    }

    // ---- Placement -----------------------------------------------------------------------------------

    // The dominance frontier of every reached block (Cooper, Harvey and Kennedy).
    fn frontiers(self: &mut Self, b: &Body, pred_at: []u32, preds: []u32, idom: []u32, order: []u32) {
        let nb = b.blocks.len();
        self.pairs.truncate(0);
        fill(&mut self.mark, nb, NONE);
        for o in 0..order.len() {
            let k = order[o];
            let mut np: u32 = 0;
            for p in pred_at[k as usize]..pred_at[k as usize + 1] {
                np += (idom[preds[p as usize] as usize] != NONE) as u32;
            }
            if np < 2 {
                continue;
            }
            for p in pred_at[k as usize]..pred_at[k as usize + 1] {
                let mut r = preds[p as usize];
                if idom[r as usize] == NONE {
                    continue;
                }
                // Each step climbs one dominator.
                while r != idom[k as usize] {
                    if self.mark[r as usize] != k {
                        self.mark[r as usize] = k;
                        self.pairs.push(r as u64 << 32 | k as u64);
                    }
                    if r == 0 {
                        break;
                    }
                    r = idom[r as usize];
                }
            }
        }
        fill(&mut self.df_at, nb + 1, 0);
        for q in 0..self.pairs.len() {
            self.df_at[(self.pairs[q] >> 32) as usize + 1] += 1;
        }
        for k in 0..nb {
            self.df_at[k + 1] += self.df_at[k];
        }
        fill(&mut self.df, self.pairs.len(), 0);
        fill(&mut self.work, nb, 0);
        for q in 0..self.pairs.len() {
            let r = (self.pairs[q] >> 32) as usize;
            self.df[(self.df_at[r] + self.work[r]) as usize] = self.pairs[q] as u32;
            self.work[r] += 1;
        }
    }

    // Per field the blocks that define it and that read it first, then its parameters: the iterated
    // frontier of its definitions where it is live.
    fn place(self: &mut Self, b: &Body, pred_at: []u32, preds: []u32, idom: []u32) {
        let nb = b.blocks.len();
        let nf = self.flds.len();
        self.dblk.truncate(0);
        self.ublk.truncate(0);
        // Per field, the last block that defined it in the scan (the first read before it is exposed).
        fill(&mut self.isdef, nf, NONE);
        for k in 0..nb {
            if idom[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                self.reads_writes(b, i, k as u32);
            }
        }
        // The definitions and first reads by field: sort the packed lists.
        self.dblk.sort();
        self.ublk.sort();
        fill(&mut self.livein, nb, NONE);
        fill(&mut self.hasphi, nb, NONE);
        fill(&mut self.mark, nb, NONE); // per block, the field it defines
        self.phis.truncate(0);
        let mut di: usize = 0;
        let mut ui: usize = 0;
        for f in 0..nf as u32 {
            let d0 = di;
            while di < self.dblk.len() && (self.dblk[di] >> 32) as u32 == f {
                self.mark[(self.dblk[di] as u32) as usize] = f;
                di += 1;
            }
            // Live-in: from each first read up the predecessors, through the blocks that do not define it.
            self.work.truncate(0);
            while ui < self.ublk.len() && (self.ublk[ui] >> 32) as u32 == f {
                let k = self.ublk[ui] as u32;
                if self.livein[k as usize] != f {
                    self.livein[k as usize] = f;
                    self.work.push(k);
                }
                ui += 1;
            }
            // Each block enters the list once per field.
            while self.work.len() != 0 {
                let k = self.work.pop().unwrap();
                for p in pred_at[k as usize]..pred_at[k as usize + 1] {
                    let q = preds[p as usize];
                    if idom[q as usize] != NONE && self.mark[q as usize] != f && self.livein[q as usize] != f {
                        self.livein[q as usize] = f;
                        self.work.push(q);
                    }
                }
            }
            // The iterated frontier of the definitions, where the field is live; a field live into the
            // entry block is defined there (by the zero of its type, `zero`).
            for d in d0..di {
                self.work.push(self.dblk[d] as u32);
            }
            if self.livein[0] == f && self.mark[0] != f {
                self.work.push(0);
            }
            // Each block takes one parameter per field and enters the list once more for it.
            while self.work.len() != 0 {
                let x = self.work.pop().unwrap();
                for j in self.df_at[x as usize]..self.df_at[x as usize + 1] {
                    let y = self.df[j as usize];
                    if self.hasphi[y as usize] != f && self.livein[y as usize] == f {
                        self.hasphi[y as usize] = f;
                        self.phis.push(y as u64 << 32 | f as u64);
                        if self.mark[y as usize] != f {
                            self.work.push(y);
                        }
                    }
                }
            }
        }
        self.phis.sort();
        fill(&mut self.phi_at, nb + 1, 0);
        for q in 0..self.phis.len() {
            self.phi_at[(self.phis[q] >> 32) as usize + 1] += 1;
        }
        for k in 0..nb {
            self.phi_at[k + 1] += self.phi_at[k];
        }
    }

    // Note instruction `i` of block `k`: the fields it defines (`dblk`) and reads before a definition in
    // the block (`ublk`, by `isdef` per field: the last block that defined it in this scan).
    fn reads_writes(self: &mut Self, b: &Body, i: u32, k: u32) {
        let t = b.insts[i as usize];
        let mut x = self.cfirst[i as usize] as usize;
        // A call reads every field overlapping the aggregates it takes by value.
        while x < self.cargs.len() && (self.cargs[x] >> 32) as u32 == i {
            let q = self.cargs[x] as u32;
            let v = b.pool[(t.c + q) as usize];
            let s = self.slot_of(v);
            let n = Promoter::arg_size(b, t, q);
            if self.cand[s as usize] && !(self.partial[s as usize] && self.poison_overlaps(s, self.doff[v as usize], n)) {
                for f2 in self.fat[s as usize]..self.fat[s as usize + 1] {
                    if overlaps(self.flds[f2 as usize], self.doff[v as usize], n, self.ptr) {
                        self.read(f2, k);
                    }
                }
            }
            x += 1;
        }
        let rs = self.rret_slot[i as usize];
        if rs != NONE && self.cand[rs as usize] {
            let rv = b.pool[(t.c + b.pool[t.b as usize]) as usize];
            let doff = self.doff[rv as usize];
            let n = Promoter::ret_size(b, t);
            if !(self.partial[rs as usize] && self.poison_overlaps(rs, doff, n)) {
                for f2 in self.fat[rs as usize]..self.fat[rs as usize + 1] {
                    if in_range(self.flds[f2 as usize], doff, n, self.ptr) {
                        self.write(f2, k);
                    }
                }
            }
        }
        if self.spanned[i as usize] {
            let s = self.slot_of(t.a);
            let off = self.doff[t.a as usize] + (t.c as i32) as i64;
            let n = if t.op == O_STORE {
                size_of(b.type_of(t.b), self.ptr)
            } else {
                size_of(t.ty, self.ptr)
            };
            // A vector load reads the fields its lanes are in, also those across its edges.
            for f2 in self.fat[s as usize]..self.fat[s as usize + 1] {
                let fl = self.flds[f2 as usize];
                if t.op == O_STORE && in_range(fl, off, n, self.ptr) {
                    self.write(f2, k);
                } else if t.op != O_STORE && overlaps(fl, off, n, self.ptr) {
                    self.read(f2, k);
                }
            }
            return;
        }
        let f = self.fid[i as usize];
        if f != NONE {
            // A lane's or narrow part's store keeps the other bytes: it reads the field too.
            if t.op == O_LOAD || self.lane[i as usize] != NONE || self.part[i as usize] != NONE {
                self.read(f, k);
            }
            if t.op == O_STORE {
                self.write(f, k);
            }
            return;
        }
        if t.op != O_MEMCPY && t.op != O_MEMSET {
            return;
        }
        let c = self.copy_of(i);
        if c == NONE {
            return;
        }
        let cp = self.copies[c as usize];
        if cp.sslot != NONE && self.cand[cp.sslot as usize] && !self.partial[cp.sslot as usize] {
            for f2 in self.fat[cp.sslot as usize]..self.fat[cp.sslot as usize + 1] {
                if in_range(self.flds[f2 as usize], cp.soff, cp.size, self.ptr) {
                    self.read(f2, k);
                }
            }
        }
        if cp.dslot != NONE && self.cand[cp.dslot as usize] {
            for f2 in self.fat[cp.dslot as usize]..self.fat[cp.dslot as usize + 1] {
                let fl = self.flds[f2 as usize];
                if in_range(fl, cp.doff, cp.size, self.ptr) {
                    self.write(f2, k);
                } else if t.op == O_MEMSET && fl.off < cp.doff + cp.size && cp.doff < fl.off + size_of(fl.ty, self.ptr) {
                    self.read(f2, k);
                    self.write(f2, k);
                }
            }
        }
    }

    fn read(self: &mut Self, f: u32, k: u32) {
        if self.isdef[f as usize] != k && self.isdef[f as usize] != (k | 0x80000000) {
            self.ublk.push(f as u64 << 32 | k as u64);
            // One first read per block suffices.
            self.isdef[f as usize] = k | 0x80000000;
        }
    }

    fn write(self: &mut Self, f: u32, k: u32) {
        if self.isdef[f as usize] != k {
            self.dblk.push(f as u64 << 32 | k as u64);
        }
        self.isdef[f as usize] = k;
    }

    // The copy record of instruction `i` (NONE: none): `copies` is in instruction order.
    const fn copy_of(self: &Self, i: u32) u32 {
        let mut lo: usize = 0;
        let mut hi = self.copies.len();
        while lo < hi {
            let mid = (lo + hi) / 2;
            if self.copies[mid].inst < i {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return if lo < self.copies.len() && self.copies[lo].inst == i {
            lo as u32
        } else {
            NONE
        };
    }

    // ---- Renaming ------------------------------------------------------------------------------------

    // One preorder walk of the dominator tree: each field's current value, set by its parameters and
    // definitions, read by its loads and by the edges into blocks with its parameters. A fill no
    // constant can stand for returns its slot (NONE: all renamed).
    fn rename(self: &mut Self, b: &Body, kid_at: []u32, kids: []u32) u32 {
        let ni = b.insts.len();
        let np0 = b.params.len() as u32;
        fill(&mut self.cur, self.flds.len(), NONE);
        fill(&mut self.zeros, 256, NONE);
        self.xwords.truncate(0);
        fill(&mut self.repl, ni, NONE);
        fill(&mut self.drop, ni, false);
        for i in 0..ni {
            self.drop[i] = self.cdrop[i];
        }
        self.xins.truncate(0);
        self.xslots.truncate(0);
        self.xpool.truncate(0);
        self.eargs.clear_keeping(KEEP_SLOTS);
        self.evals.truncate(0);
        self.log.truncate(0);
        self.stack.truncate(0);
        self.stack.push(0);
        // Each block is entered and left once.
        while self.stack.len() != 0 {
            let x = self.stack.pop().unwrap();
            if (x & 1) != 0 {
                let to = (x >> 1) as usize;
                // Each step restores one definition.
                while self.log.len() > to {
                    let e = self.log.pop().unwrap();
                    self.cur[(e >> 32) as usize] = e as u32;
                }
                continue;
            }
            let k = (x >> 1) as u32;
            self.stack.push(self.log.len() as u64 << 1 | 1);
            for q in self.phi_at[k as usize]..self.phi_at[k as usize + 1] {
                self.set(self.phis[q as usize] as u32, VPARAM | np0 + q);
            }
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let bad = self.rename_inst(b, i);
                if bad != NONE {
                    return bad;
                }
            }
            // The edges into blocks with parameters pass the current values.
            b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut self.edges);
            for e in 0..self.edges.len() {
                let ed = self.edges[e];
                let tk = b.edge_target(ed);
                let key = k as u64 << 32 | ed as u64;
                if self.phi_at[tk as usize] == self.phi_at[tk as usize + 1] || self.eargs.contains_key(&key) {
                    continue;
                }
                self.eargs.insert(key, self.evals.len() as u32);
                for q in self.phi_at[tk as usize]..self.phi_at[tk as usize + 1] {
                    let v = self.value(b, self.phis[q as usize] as u32);
                    self.evals.push(v);
                }
            }
            for c in kid_at[k as usize]..kid_at[k as usize + 1] {
                self.stack.push(kids[c as usize] as u64 << 1);
            }
        }
        return NONE;
    }

    // Value `v` of type `from` as type `to`: itself, or a conversion placed before instruction `i`.
    fn convert(self: &mut Self, b: &Body, i: u32, v: u32, from: u8, to: u8) u32 {
        if from == to {
            return v;
        }
        let x = (b.insts.len() + self.xins.len()) as u32;
        self.xins.push((i, Inst { op: conv_op(from, to, self.ptr), ty: to, aux: 0, a: v, b: VNONE, c: VNONE }));
        return x;
    }

    // Field `f`'s current value; where no store reaches, the zero of its type (the slot's bytes are
    // undefined there: any value is one).
    fn value(self: &mut Self, b: &Body, f: u32) u32 {
        let v = self.cur[f as usize];
        if v != NONE {
            return v;
        }
        return self.zero(b, self.flds[f as usize].ty);
    }

    // The zero of type `ty`, made once per type before the entry block's first instruction.
    fn zero(self: &mut Self, b: &Body, ty: u8) u32 {
        if self.zeros[ty as usize] != NONE {
            return self.zeros[ty as usize];
        }
        let k = if is_vec(ty) || ty == T_I128 {
            let at = b.words.len() + self.xwords.len();
            let nw = (type_bytes(ty, self.ptr) + 7) / 8;
            self.xwords.resize_default(self.xwords.len() + nw as usize);
            Inst { op: O_WCONST, ty: ty, aux: 0, a: at as u32, b: nw, c: VNONE }
        } else {
            fill_const(ty, 0, self.ptr)
        };
        let v = (b.insts.len() + self.xins.len()) as u32;
        self.xins.push((b.blocks[0].start, k));
        self.zeros[ty as usize] = v;
        return v;
    }

    fn set(self: &mut Self, f: u32, v: u32) {
        self.log.push(f as u64 << 32 | self.cur[f as usize] as u64);
        self.cur[f as usize] = v;
    }

    // Rename instruction `i`: a promoted load takes its field's value, a promoted store sets it, a copy
    // or a fill with a candidate side becomes new instructions or definitions. A fill no constant can
    // stand for returns its slot (NONE: none).
    fn rename_inst(self: &mut Self, b: &Body, i: u32) u32 {
        let t = b.insts[i as usize];
        if self.cfirst[i as usize] != NONE || self.rret_slot[i as usize] != NONE {
            if self.cfirst[i as usize] != NONE {
                self.rename_call(b, i, t);
            }
            let rs = self.rret_slot[i as usize];
            if rs != NONE && self.cand[rs as usize] {
                if !self.rename_rret(b, i, t, rs) {
                    return rs;
                }
            }
            return NONE;
        }
        if self.spanned[i as usize] && t.op == O_STORE {
            self.drop[i as usize] = true;
            if int_bits(b, t.b).is_some() {
                self.rename_cstore(b, i, t);
            } else {
                self.rename_vstore(b, i, t);
            }
            return NONE;
        }
        if self.spanned[i as usize] {
            self.drop[i as usize] = true;
            self.rename_span(b, i, t);
            return NONE;
        }
        let f = self.fid[i as usize];
        if f != NONE {
            self.drop[i as usize] = true;
            let fty = self.flds[f as usize].ty;
            let k = self.lane[i as usize];
            if self.part[i as usize] != NONE {
                // Part of a wider scalar field: load extracts shifted/truncated bits; store does a
                // masked read-modify-write into the wider field (little-endian).
                let it = int_type(size_of(fty, self.ptr) as u32);
                let fv = self.value(b, f);
                let mut v = self.convert(b, i, fv, fty, it);
                let sh = 8 * self.part[i as usize] as u64;
                if t.op == O_LOAD {
                    if sh != 0 {
                        let c = self.push(b, i, iconst(it, sh));
                        v = self.push(b, i, Inst { op: O_LSHR, ty: it, aux: 0, a: v, b: c, c: VNONE });
                    }
                    let nit = int_type(size_of(t.ty, self.ptr) as u32);
                    let tv = self.push(b, i, Inst { op: O_TRUNC, ty: nit, aux: 0, a: v, b: VNONE, c: VNONE });
                    self.repl[i as usize] = self.convert(b, i, tv, nit, t.ty);
                } else {
                    let sty = b.type_of(t.b);
                    let sb = size_of(sty, self.ptr);
                    let nit = int_type(sb as u32);
                    let sv = self.convert(b, i, t.b, sty, nit);
                    let mut ext = self.push(b, i, Inst { op: O_ZEXT, ty: it, aux: 0, a: sv, b: VNONE, c: VNONE });
                    let raw_mask = (1u64 << (8 * sb) as u64) - 1;
                    let clr = ~(raw_mask << sh) & mask_of(type_bits(it, self.ptr));
                    let mc = self.push(b, i, iconst(it, clr));
                    v = self.push(b, i, Inst { op: O_AND, ty: it, aux: 0, a: v, b: mc, c: VNONE });
                    if sh != 0 {
                        let sc = self.push(b, i, iconst(it, sh));
                        ext = self.push(b, i, Inst { op: O_SHL, ty: it, aux: 0, a: ext, b: sc, c: VNONE });
                    }
                    v = self.push(b, i, Inst { op: O_OR, ty: it, aux: 0, a: v, b: ext, c: VNONE });
                    self.set(f, self.convert(b, i, v, it, fty));
                }
            } else if k != NONE {
                let v = self.value(b, f);
                let x = (b.insts.len() + self.xins.len()) as u32;
                if t.op == O_LOAD {
                    self.xins.push((i, Inst { op: O_VEXTRACT, ty: t.ty, aux: k as u16, a: v, b: VNONE, c: VNONE }));
                    self.repl[i as usize] = x;
                } else {
                    self.xins.push((i, Inst { op: O_VINSERT, ty: fty, aux: k as u16, a: v, b: t.b, c: VNONE }));
                    self.set(f, x);
                }
            } else if t.op == O_LOAD {
                let v = self.value(b, f);
                self.repl[i as usize] = self.convert(b, i, v, fty, t.ty);
            } else {
                let v = self.convert(b, i, t.b, b.type_of(t.b), fty);
                self.set(f, v);
            }
            return NONE;
        }
        if t.op != O_MEMCPY && t.op != O_MEMSET {
            return NONE;
        }
        let c = self.copy_of(i);
        if c == NONE {
            return NONE;
        }
        let cp = self.copies[c as usize];
        let dc = cp.dslot != NONE && self.cand[cp.dslot as usize] && !self.partial[cp.dslot as usize];
        let sc = cp.sslot != NONE && self.cand[cp.sslot as usize] && !self.partial[cp.sslot as usize];
        let pdc = cp.dslot != NONE && self.cand[cp.dslot as usize] && self.partial[cp.dslot as usize];
        if !dc && !sc && !pdc {
            return NONE;
        }
        if pdc && !sc {
            // Fill or copy from memory into a partial slot: keep the memory op for poisoned bytes, and
            // mirror the write into every promoted field inside `[cp.doff .. cp.doff + cp.size)`.
            // When `sc` is true (`sslot` is fully promoted, so its memory was deleted), fall through to
            // `sc && !dc`, which drops the `memcpy` and stores `sslot`'s SSA fields directly into `t.a`
            // (by `fields`, no promoted field of `dslot` overlaps `[cp.doff .. cp.doff + cp.size)`).
            let base = self.fat[cp.dslot as usize];
            for f2 in base..self.fat[cp.dslot as usize + 1] {
                let fl = self.flds[f2 as usize];
                let fw = size_of(fl.ty, self.ptr);
                if !in_range(fl, cp.doff, cp.size, self.ptr) {
                    if t.op == O_MEMSET && fl.off < cp.doff + cp.size && cp.doff < fl.off + fw {
                        self.rename_memset_part(b, i, f2, fl, cp.doff, cp.size, cp.byte);
                    }
                    continue;
                }
                let rel = fl.off - cp.doff;
                let mut v = NONE;
                if t.op == O_MEMCPY {
                    v = (b.insts.len() + self.xins.len()) as u32;
                    let (fx, bd) = self.bound_after(b, i, cp.dslot, fl);
                    self.xins.push((i, Inst { op: O_LOAD, ty: fl.ty, aux: fx, a: t.b, b: bd, c: rel as u32 }));
                } else {
                    let k = fill_const(fl.ty, cp.byte, self.ptr);
                    if k.op != NO_CONST {
                        v = (b.insts.len() + self.xins.len()) as u32;
                        self.xins.push((i, k));
                    } else if (cp.byte & 0xFF) == 0 {
                        v = self.zero(b, fl.ty);
                    } else {
                        return cp.dslot;
                    }
                }
                self.set(f2, v);
            }
            return NONE;
        }
        self.drop[i as usize] = true;
        if sc && !dc {
            // Out of the promoted source: one store per field into the destination, but a field no store
            // reaches, whose bytes are undefined (the destination's are as good).
            for f2 in self.fat[cp.sslot as usize]..self.fat[cp.sslot as usize + 1] {
                let fl = self.flds[f2 as usize];
                if !in_range(fl, cp.soff, cp.size, self.ptr) || self.cur[f2 as usize] == NONE {
                    continue;
                }
                let off = (fl.off - cp.soff) as i32;
                let v = self.value(b, f2);
                self.xins.push((i, Inst { op: O_STORE, ty: T_NONE, aux: 0, a: t.a, b: v, c: off as u32 }));
            }
            return NONE;
        }
        // Into the promoted destination: from the promoted source's fields, plain memory's loads, or
        // the fill's constants.
        let base = self.fat[cp.dslot as usize];
        for f2 in base..self.fat[cp.dslot as usize + 1] {
            let fl = self.flds[f2 as usize];
            let fw = size_of(fl.ty, self.ptr);
            if !in_range(fl, cp.doff, cp.size, self.ptr) {
                if t.op == O_MEMSET && fl.off < cp.doff + cp.size && cp.doff < fl.off + fw {
                    self.rename_memset_part(b, i, f2, fl, cp.doff, cp.size, cp.byte);
                }
                continue;
            }
            let rel = fl.off - cp.doff;
            let mut v = NONE;
            if sc {
                let sf = self.field_at(cp.sslot, cp.soff + rel, fl.ty);
                v = self.value(b, sf);
            } else if t.op == O_MEMCPY {
                v = (b.insts.len() + self.xins.len()) as u32;
                let (fx, bd) = self.bound_after(b, i, cp.dslot, fl);
                self.xins.push((i, Inst { op: O_LOAD, ty: fl.ty, aux: fx, a: t.b, b: bd, c: rel as u32 }));
            } else {
                let k = fill_const(fl.ty, cp.byte, self.ptr);
                if k.op != NO_CONST {
                    v = (b.insts.len() + self.xins.len()) as u32;
                    self.xins.push((i, k));
                } else if (cp.byte & 0xFF) == 0 {
                    v = self.zero(b, fl.ty);
                } else {
                    return cp.dslot;
                }
            }
            self.set(f2, v);
        }
        return NONE;
    }

    // Read-modify-write a scalar field `f2` partially overlapped by `O_MEMSET` over `[doff .. doff + size)`.
    fn rename_memset_part(self: &mut Self, b: &Body, i: u32, f2: u32, fl: Fld, doff: i64, size: i64, byte: u64) {
        let fw = size_of(fl.ty, self.ptr);
        let lo = ast::pick(fl.off > doff, fl.off, doff);
        let hi = ast::pick(fl.off + fw < doff + size, fl.off + fw, doff + size);
        let it = int_type(fw as u32);
        let fv = self.value(b, f2);
        let mut v = self.convert(b, i, fv, fl.ty, it);
        let sh = 8 * (lo - fl.off) as u64;
        let nb = (hi - lo) as u64;
        let raw_mask = (1u64 << 8 * nb) - 1;
        let clr = ~(raw_mask << sh) & mask_of(type_bits(it, self.ptr));
        let mc = self.push(b, i, iconst(it, clr));
        v = self.push(b, i, Inst { op: O_AND, ty: it, aux: 0, a: v, b: mc, c: VNONE });
        let bx = byte & 0xFF;
        if bx != 0 {
            let fill_bits = (bx * 0x0101010101010101u64 & raw_mask) << sh;
            let fc = self.push(b, i, iconst(it, fill_bits));
            v = self.push(b, i, Inst { op: O_OR, ty: it, aux: 0, a: v, b: fc, c: VNONE });
        }
        self.set(f2, self.convert(b, i, v, it, fl.ty));
    }

    // The bound (`MEM_BOOL`, `MEM_RANGE`: flags and bound) of the load of slot `s`'s field `fl` right after
    // copy `i`, past constants, addresses and other loads only (at most AFTER_MAX): a read each run of the
    // copy reaches holds its type's values in the source's bytes too, which a read under a test of another
    // field does not (an `Ok` payload's, where the bytes may be an `Err`'s). (0, 0): none.
    const fn bound_after(self: &Self, b: &Body, i: u32, s: u32, fl: Fld) (u16, u32) {
        let mut end = i + 1 + AFTER_MAX;
        if end > b.insts.len() as u32 {
            end = b.insts.len() as u32;
        }
        for x in i + 1..end {
            let t = b.insts[x as usize];
            if t.op == O_LOAD && t.ty == fl.ty && self.slot_of(t.a) == s && self.doff[t.a as usize] + (t.c as i32) as i64 == fl.off {
                let fx = t.aux & (MEM_BOOL | MEM_RANGE);
                return (fx, ast::pick((fx & MEM_RANGE) != 0, t.b, 0));
            }
            if t.op != O_LOAD && t.op != O_ICONST && t.op != O_FCONST && t.op != O_SLOTADDR && t.op != O_PTRADD {
                break;
            }
        }
        return (0, 0);
    }

    // Spanning store `t` (instruction `i`) of an integer constant: each field it holds takes its bits.
    fn rename_cstore(self: &mut Self, b: &Body, i: u32, t: Inst) {
        let s = self.slot_of(t.a);
        let off = self.doff[t.a as usize] + (t.c as i32) as i64;
        let c = int_bits(b, t.b).unwrap();
        let n = size_of(b.type_of(t.b), self.ptr);
        for f2 in self.fat[s as usize]..self.fat[s as usize + 1] {
            let fl = self.flds[f2 as usize];
            if !in_range(fl, off, n, self.ptr) {
                continue;
            }
            let fb = size_of(fl.ty, self.ptr);
            let mut x = c >> (8 * (fl.off - off)) as u64;
            if fb < 8 {
                x &= (1u64 << (8 * fb) as u64) - 1;
            }
            let k = bits_const(fl.ty, x);
            let v = self.push(b, i, k);
            self.set(f2, v);
        }
    }

    // Spanning store `t` (instruction `i`) of a scalar value: each field it holds takes its bits, shifted
    // down and truncated (little-endian).
    fn rename_vstore(self: &mut Self, b: &Body, i: u32, t: Inst) {
        let s = self.slot_of(t.a);
        let off = self.doff[t.a as usize] + (t.c as i32) as i64;
        let ty = b.type_of(t.b);
        let n = size_of(ty, self.ptr);
        let wt = int_type(n as u32);
        let src = self.convert(b, i, t.b, ty, wt);
        for f2 in self.fat[s as usize]..self.fat[s as usize + 1] {
            let fl = self.flds[f2 as usize];
            if !in_range(fl, off, n, self.ptr) {
                continue;
            }
            let it = int_type(size_of(fl.ty, self.ptr) as u32);
            let sh = 8 * (fl.off - off) as u64;
            let mut v = src;
            if sh != 0 {
                let c = self.push(b, i, iconst(wt, sh));
                v = self.push(b, i, Inst { op: O_LSHR, ty: wt, aux: 0, a: v, b: c, c: VNONE });
            }
            if it != wt {
                v = self.push(b, i, Inst { op: O_TRUNC, ty: it, aux: 0, a: v, b: VNONE, c: VNONE });
            }
            let fv = self.convert(b, i, v, it, fl.ty);
            self.set(f2, fv);
        }
    }

    // Call `t` (instruction `i`), each promoted slot it takes by value: each chunk's value (its field's,
    // or its fields' combined, `span_value`) stored into the slot (or a dedicated relay slot when `v` is
    // not a sole-use `O_SLOTADDR`) right before the call so `place::arg_relays` passes it in registers.
    fn rename_call(self: &mut Self, b: &Body, i: u32, t: Inst) {
        let mut x = self.cfirst[i as usize] as usize;
        while x < self.cargs.len() && (self.cargs[x] >> 32) as u32 == i {
            let q = self.cargs[x] as u32;
            x += 1;
            let v = b.pool[(t.c + q) as usize];
            let s = self.slot_of(v);
            if !self.cand[s as usize] {
                continue;
            }
            let n = Promoter::arg_size(b, t, q);
            let doff = self.doff[v as usize];
            if self.partial[s as usize] && (self.poison_overlaps(s, doff, n) || !self.covered_by_fields(s, doff, n)) {
                continue;
            }
            let lay = (b.pool[(t.b + 3 + q) as usize] & ~AGG) as usize;
            let is_f64_hfa = hfa_f64(b, lay);
            // The values first, then the stores together (`by_value`: up to six power-of-two sub-chunks).
            let mut offs: [u32; 6] = [0; 6];
            let mut lens: [u32; 6] = [0; 6];
            let nc = chunk_plan(n, &mut offs, &mut lens) as usize;
            let mut vals: [u32; 6] = [NONE; 6];
            for c in 0..nc {
                let off = doff + offs[c] as i64;
                let ct = if is_f64_hfa {
                    T_F64
                } else {
                    int_type(lens[c])
                };
                let f = self.field_at(s, off, ct);
                vals[c] = if f != NONE {
                    let fv = self.value(b, f);
                    self.convert(b, i, fv, self.flds[f as usize].ty, ct)
                } else {
                    self.span_value(b, i, s, off, ct)
                };
            }
            let mut dst = v;
            if doff != 0 || b.insts[v as usize].op != O_SLOTADDR || self.rret_cnt[s as usize] != 0 || self.partial[s as usize] {
                let ns_id = (b.slots.len() + self.xslots.len()) as u32;
                let al = if b.pool[lay + 1] > 3 {
                    b.pool[lay + 1] as u8
                } else {
                    3u8
                };
                self.xslots.push(Slot { size: n as u32, align_log2: al, owned_mask: 0 });
                dst = self.push(b, i, Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: ns_id, b: VNONE, c: VNONE });
                self.xpool.push((t.c + q) as u64 << 32 | dst as u64);
            }
            for c in 0..nc {
                self.xins.push((i, Inst { op: O_STORE, ty: T_NONE, aux: 0, a: dst, b: vals[c], c: offs[c] }));
            }
        }
    }

    // Aggregate-returning call `t` (instruction `i`) writing promoted slot `s`: emit consecutive
    // whole-chunk loads right after the call (`at = i + 1`) from `rv` (or a dedicated fresh relay slot
    // when `s` has multiple calls, `by_value` uses, non-zero offset, or partial promotion) so backend
    // `place::result_loads` eliminates the stack slot completely, then extract each promoted field into SSA.
    fn rename_rret(self: &mut Self, b: &Body, i: u32, t: Inst, s: u32) bool {
        let np = b.pool[t.b as usize];
        let rv = b.pool[(t.c + np) as usize];
        let doff = self.doff[rv as usize];
        let n = Promoter::ret_size(b, t);
        if self.partial[s as usize] && (self.poison_overlaps(s, doff, n) || !self.covered_by_fields(s, doff, n)) {
            return true;
        }
        let mut offs: [u32; 6] = [0; 6];
        let mut lens: [u32; 6] = [0; 6];
        let nc = chunk_plan(n, &mut offs, &mut lens);
        let f_lo = self.fat[s as usize];
        let f_hi = self.fat[s as usize + 1];
        let mut need_chunk: [bool; 6] = [false; 6];
        let mut sole_fld: [u32; 6] = [NONE; 6];
        let mut multi_fld: [bool; 6] = [false; 6];
        for f2 in f_lo..f_hi {
            let fl = self.flds[f2 as usize];
            if !in_range(fl, doff, n, self.ptr) {
                continue;
            }
            // If a prior store or call already defined bytes in `[doff..doff+n)` reaching this `sret` call,
            // the callee could observe them through `rv` (e.g. a peeking sret callee): bail on slot `s`.
            if self.cur[f2 as usize] != NONE {
                return false;
            }
            let ch = chunk_containing(&offs, &lens, nc, fl.off - doff, size_of(fl.ty, self.ptr)) as usize;
            need_chunk[ch] = true;
            if sole_fld[ch] == NONE && !multi_fld[ch] {
                sole_fld[ch] = f2;
            } else {
                sole_fld[ch] = NONE;
                multi_fld[ch] = true;
            }
        }
        let lay = (b.pool[t.b as usize + 2] & ~AGG) as usize;
        let is_f64_hfa = hfa_f64(b, lay);
        let mut rdst = rv;
        if doff != 0 || b.insts[rv as usize].op != O_SLOTADDR || self.rret_cnt[s as usize] > 1 || self.cargs_cnt[s as usize] != 0 || self.partial[s as usize] {
            let ns_id = (b.slots.len() + self.xslots.len()) as u32;
            let al = if b.pool[lay + 1] > 3 {
                b.pool[lay + 1] as u8
            } else {
                3u8
            };
            self.xslots.push(Slot { size: n as u32, align_log2: al });
            rdst = self.push(b, i, Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: ns_id, b: VNONE, c: VNONE });
            self.xpool.push((t.c + np) as u64 << 32 | rdst as u64);
        }
        let at = i + 1;
        let mut chunk_v: [u32; 6] = [NONE; 6];
        let mut chunk_ty: [u8; 6] = [T_NONE; 6];
        // Emit all chunk loads consecutively first right after `i` so `place::result_loads` matches them.
        for c in 0..nc as usize {
            if !need_chunk[c] {
                continue;
            }
            let cs = lens[c];
            let mut lty = if is_f64_hfa {
                T_F64
            } else {
                int_type(cs)
            };
            let sf = sole_fld[c];
            if !is_f64_hfa && sf != NONE {
                let fl = self.flds[sf as usize];
                if fl.off - doff == offs[c] as i64 && size_of(fl.ty, self.ptr) == cs as i64 && (fl.ty == T_PTR || is_int(
                    fl.ty,
                )) {
                    lty = fl.ty;
                }
            }
            chunk_ty[c] = lty;
            chunk_v[c] = self.push(b, at, Inst { op: O_LOAD, ty: lty, aux: 0, a: rdst, b: VNONE, c: offs[c] });
        }
        // Extract each promoted field from its chunk load and bind it in SSA.
        for f2 in f_lo..f_hi {
            let fl = self.flds[f2 as usize];
            if !in_range(fl, doff, n, self.ptr) {
                continue;
            }
            let rel = fl.off - doff;
            let fb = size_of(fl.ty, self.ptr);
            let c = chunk_containing(&offs, &lens, nc, rel, fb) as usize;
            let cty = chunk_ty[c];
            let cv = chunk_v[c];
            let sub = rel - offs[c] as i64;
            let cs = lens[c] as i64;
            if sub == 0 && fb == cs {
                let v = self.convert(b, at, cv, cty, fl.ty);
                self.set(f2, v);
                continue;
            }
            let it = int_type(cs as u32);
            let mut v = self.convert(b, at, cv, cty, it);
            if sub != 0 {
                let sh = self.push(b, at, iconst(it, (8 * sub) as u64));
                v = self.push(b, at, Inst { op: O_LSHR, ty: it, aux: 0, a: v, b: sh, c: VNONE });
            }
            let fit = int_type(fb as u32);
            if fit != it {
                v = self.push(b, at, Inst { op: O_TRUNC, ty: fit, aux: 0, a: v, b: VNONE, c: VNONE });
            }
            let fv = self.convert(b, at, v, fit, fl.ty);
            self.set(f2, fv);
        }
        return true;
    }

    // Spanning load `t` (instruction `i`): its fields' bits, each zero-extended and shifted to its place,
    // combined.
    // The vector of type `ty` at byte `off` of slot `s` (`lanes_held`) before instruction `i`: each lane
    // its field or its vector field's lane, inserted in order.
    fn lanes_value(self: &mut Self, b: &Body, i: u32, s: u32, off: i64, ty: u8) u32 {
        let lt = lane_type(ty);
        let eb = size_of(lt, self.ptr);
        let mut v = self.zero(b, ty);
        for q in 0..lanes(ty) {
            let o = off + q as i64 * eb;
            let f = self.field_at(s, o, lt);
            let x = if f != NONE {
                let fv = self.value(b, f);
                self.convert(b, i, fv, self.flds[f as usize].ty, lt)
            } else {
                let (vf, k) = self.lane_at(s, o, lt);
                let fv = self.value(b, vf);
                self.push(b, i, Inst { op: O_VEXTRACT, ty: lt, aux: k as u16, a: fv, b: VNONE, c: VNONE })
            };
            v = self.push(b, i, Inst { op: O_VINSERT, ty: ty, aux: q as u16, a: v, b: x, c: VNONE });
        }
        return v;
    }

    fn rename_span(self: &mut Self, b: &Body, i: u32, t: Inst) {
        let s = self.slot_of(t.a);
        let off = self.doff[t.a as usize] + (t.c as i32) as i64;
        self.repl[i as usize] = self.span_value(b, i, s, off, t.ty);
    }

    // The scalar of type `ty` that the bytes of slot `s` from `off` hold, made before instruction `i`:
    // the bits of the fields in them, each zero-extended and shifted to its place, combined; 0 where no
    // field is.
    fn span_value(self: &mut Self, b: &Body, i: u32, s: u32, off: i64, ty: u8) u32 {
        if is_vec(ty) {
            return self.lanes_value(b, i, s, off, ty);
        }
        let n = size_of(ty, self.ptr);
        let wt = int_type(n as u32);
        let mut acc = NONE;
        for f2 in self.fat[s as usize]..self.fat[s as usize + 1] {
            let fl = self.flds[f2 as usize];
            let fb = size_of(fl.ty, self.ptr);
            let fe = fl.off + fb;
            if fl.off >= off + n || off >= fe {
                continue;
            }
            let ov_lo = ast::pick(fl.off > off, fl.off, off);
            let ov_hi = if fe < off + n {
                fe
            } else {
                off + n
            };
            let ov_len = ov_hi - ov_lo;
            let it = int_type(fb as u32);
            let fv = self.value(b, f2);
            let mut v = self.convert(b, i, fv, fl.ty, it);
            let src_sh = 8 * (ov_lo - fl.off) as u64;
            if src_sh != 0 {
                let c = self.push(b, i, iconst(it, src_sh));
                v = self.push(b, i, Inst { op: O_LSHR, ty: it, aux: 0, a: v, b: c, c: VNONE });
            }
            if ov_len < fb {
                let m = (1u64 << (8 * ov_len) as u64) - 1;
                let mc = self.push(b, i, iconst(it, m));
                v = self.push(b, i, Inst { op: O_AND, ty: it, aux: 0, a: v, b: mc, c: VNONE });
            }
            if fb < n {
                v = self.push(b, i, Inst { op: O_ZEXT, ty: wt, aux: 0, a: v, b: VNONE, c: VNONE });
            } else if fb > n {
                v = self.push(b, i, Inst { op: O_TRUNC, ty: wt, aux: 0, a: v, b: VNONE, c: VNONE });
            }
            let dst_sh = 8 * (ov_lo - off) as u64;
            if dst_sh != 0 {
                let c = self.push(b, i, iconst(wt, dst_sh));
                v = self.push(b, i, Inst { op: O_SHL, ty: wt, aux: 0, a: v, b: c, c: VNONE });
            }
            acc = if acc == NONE {
                v
            } else {
                self.push(b, i, Inst { op: O_OR, ty: wt, aux: 0, a: acc, b: v, c: VNONE })
            };
        }
        let res = if acc == NONE {
            self.zero(b, wt)
        } else {
            acc
        };
        return self.convert(b, i, res, wt, ty);
    }

    // New instruction `x` before instruction `i`: its value.
    fn push(self: &mut Self, b: &Body, i: u32, x: Inst) u32 {
        let v = (b.insts.len() + self.xins.len()) as u32;
        self.xins.push((i, x));
        return v;
    }

    // ---- Emission ------------------------------------------------------------------------------------

    // The new body: per block its parameters then its new ones, its instructions with the new ones before
    // the instruction they precede, the dropped ones left out; values, pool lists and edges renumbered;
    // the edges into blocks with new parameters rewritten with their arguments.
    fn emit(self: &mut Self, b: &Body, o: &mut Body) {
        let ni = b.insts.len();
        let nx = self.xins.len();
        let np0 = b.params.len();
        // The new instructions grouped by the instruction they precede, in their order.
        fill(&mut self.xat, ni + 1, 0);
        for q in 0..nx {
            self.xat[self.xins[q].0 as usize + 1] += 1;
        }
        for i in 0..ni {
            self.xat[i + 1] += self.xat[i];
        }
        fill(&mut self.xorder, nx, 0);
        fill(&mut self.work, ni, 0);
        for q in 0..nx {
            let at = self.xins[q].0 as usize;
            self.xorder[(self.xat[at] + self.work[at]) as usize] = q as u32;
            self.work[at] += 1;
        }
        // The numbering.
        fill(&mut self.cmap, ni + nx, NONE);
        fill(&mut self.pmap, np0 + self.phis.len(), NONE);
        let mut n: u32 = 0;
        let mut np: u32 = 0;
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for q in bk.param_start..bk.param_start + bk.param_len as u32 {
                self.pmap[q as usize] = np;
                np += 1;
            }
            for q in self.phi_at[k]..self.phi_at[k + 1] {
                self.pmap[np0 + q as usize] = np;
                np += 1;
            }
            if !self.reached[k] {
                n += 1; // its `unreachable`
                continue;
            }
            for i in bk.start..bk.start + bk.len {
                for x in self.xat[i as usize]..self.xat[i as usize + 1] {
                    self.cmap[ni + self.xorder[x as usize] as usize] = n;
                    n += 1;
                }
                if !self.drop[i as usize] {
                    self.cmap[i as usize] = n;
                    n += 1;
                }
            }
        }
        // Each table at the size the numbering gave (`grown`): the walk that follows adds constants and
        // hoisted copies.
        o.pool.reserve(grown(b.pool.len() as u32));
        b.copy_meta_into(o);
        o.insts.reserve(grown(n));
        o.locs.reserve(grown(n));
        if b.inl.len() != 0 {
            o.inl.reserve(grown(n));
        }
        o.params.reserve(grown(np));
        o.blocks.reserve(grown(b.blocks.len() as u32));
        o.words.extend_copy(&self.xwords);
        o.slots.extend_copy(&self.xslots);
        // A merged slot's alignment: the larger of the two; clear owned_mask since lifetimes are merged.
        for s in 0..b.slots.len() {
            let m = self.mslot[s];
            if m != NONE {
                if b.slots[s].align_log2 > o.slots[m as usize].align_log2 {
                    o.slots.index_mut(m as usize).align_log2 = b.slots[s].align_log2;
                }
                o.slots.index_mut(m as usize).owned_mask = 0;
            }
        }
        // A scope's root: its replacement, renumbered; one in no reached block goes.
        for x in 0..b.scopes.len() {
            let sc = b.scopes[x];
            let v = self.val(sc.root);
            if v != VNONE {
                o.scopes.push(Scope { site: sc.site, group: sc.group, root: v });
            }
        }
        fill(&mut self.done, b.pool.len(), false);
        for q in 0..self.xpool.len() {
            let at = (self.xpool[q] >> 32) as usize;
            let nv = self.xpool[q] as u32;
            o.pool[at] = self.val(nv);
            self.done[at] = true;
        }
        let inl = b.inl.len() != 0;
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            let start = o.insts.len() as u32;
            let ps = o.params.len() as u32;
            for q in bk.param_start..bk.param_start + bk.param_len as u32 {
                o.params.push(b.params[q as usize]);
            }
            for q in self.phi_at[k]..self.phi_at[k + 1] {
                o.params.push(self.flds[(self.phis[q as usize] as u32) as usize].ty);
            }
            if !self.reached[k] {
                // No edge of a reached block enters it; its own edges would lack the new arguments.
                o.insts.push(Inst { op: O_UNREACHABLE, ty: T_NONE, aux: 0, a: VNONE, b: VNONE, c: VNONE });
                o.locs.push(0);
                if inl {
                    o.inl.push(0);
                }
            }
            for i in bk.start..bk.start + bk.len {
                if !self.reached[k] {
                    break;
                }
                for x in self.xat[i as usize]..self.xat[i as usize + 1] {
                    let mut t = self.xins[self.xorder[x as usize] as usize].1;
                    let f = op_form(t.op);
                    if lv::operand_a(f) {
                        t.a = self.val(t.a);
                    }
                    if lv::operand_b(f) {
                        t.b = self.val(t.b);
                    }
                    if lv::operand_c(f) {
                        t.c = self.val(t.c);
                    }
                    o.insts.push(t);
                    o.locs.push(b.locs[i as usize]);
                    if inl {
                        o.inl.push(b.inl[i as usize]);
                    }
                }
                if self.drop[i as usize] {
                    continue;
                }
                let t = self.inst(b, k as u32, b.insts[i as usize], o);
                o.insts.push(t);
                o.locs.push(b.locs[i as usize]);
                if inl {
                    o.inl.push(b.inl[i as usize]);
                }
            }
            o.blocks.push(
                Block {
                    start: start,
                    len: o.insts.len() as u32 - start,
                    param_start: ps,
                    param_len: (o.params.len() as u32 - ps) as u16,
                    flags: bk.flags,
                },
            );
        }
    }

    // The new number of value `v` (a promoted load's: its replacement's, followed to the end).
    fn val(self: &mut Self, v0: Value) Value {
        let mut v = v0;
        // Each step follows one promoted load: at most every instruction.
        for _ in 0..self.repl.len() + 1 {
            if v == VNONE {
                return v;
            }
            if (v & VPARAM) != 0 {
                return VPARAM | self.pmap[(v & ~VPARAM) as usize];
            }
            let x = (v & ~VFLAG) as usize;
            if x < self.repl.len() && self.repl[x] != NONE {
                v = self.repl[x];
                continue;
            }
            return self.cmap[x] | v & VFLAG;
        }
        assert(false, "promote: a cycle of replaced loads");
        return VNONE;
    }

    // Instruction `t0` of `b` with its values, pool lists and edges renumbered.
    fn inst(self: &mut Self, b: &Body, k: u32, t0: Inst, o: &mut Body) Inst {
        let mut t = t0;
        let f = op_form(t.op);
        if t.op == O_SLOTADDR && self.mslot[t.a as usize] != NONE {
            t.a = self.mslot[t.a as usize];
        }
        if lv::operand_a(f) {
            t.a = self.val(t.a);
        }
        if lv::operand_b(f) {
            t.b = self.val(t.b);
        }
        if lv::operand_c(f) {
            t.c = self.val(t.c);
        }
        if f == F_CALL || f == F_CALLIND {
            for q in 0..t.aux as u32 {
                self.pval(o, t.c + q);
            }
        } else if f == F_VOP || f == F_ASM {
            for q in 0..t.b {
                self.pval(o, t.a + q);
            }
        }
        if f == F_JMP {
            t.a = self.edge(b, k, o, t.a);
        } else if f == F_BR {
            t.b = self.edge(b, k, o, t.b);
            t.c = self.edge(b, k, o, t.c);
        } else if f == F_SWITCH {
            for q in 0..t.aux as u32 + 1 {
                let at = (t.c + q) as usize;
                if !self.done[at] {
                    self.done[at] = true;
                    o.pool[at] = self.edge(b, k, o, b.pool[at]);
                }
            }
        }
        return t;
    }

    fn pval(self: &mut Self, o: &mut Body, at: u32) {
        if !self.done[at as usize] {
            self.done[at as usize] = true;
            o.pool[at as usize] = self.val(o.pool[at as usize]);
        }
    }

    // Edge `e` of block `k` of `b` in `o`: its arguments renumbered, and when its target takes new
    // parameters a new record with their arguments too.
    fn edge(self: &mut Self, b: &Body, k: u32, o: &mut Body, e: u32) u32 {
        let tk = b.edge_target(e);
        let na = b.edge_nargs(e);
        let extra = switch self.eargs.get(&(k as u64 << 32 | e as u64)) {
            Some(x) => *x,
            None => NONE,
        };
        if extra == NONE {
            if !self.done[e as usize] {
                self.done[e as usize] = true;
                for q in 0..na {
                    self.pval(o, e + 2 + q);
                }
            }
            return e;
        }
        let nphi = self.phi_at[tk as usize + 1] - self.phi_at[tk as usize];
        let at = o.pool.len() as u32;
        o.pool.push(tk);
        o.pool.push(na + nphi);
        for q in 0..na {
            o.pool.push(self.val(b.edge_arg(e, q)));
        }
        for q in 0..nphi {
            o.pool.push(self.val(self.evals[(extra + q) as usize]));
        }
        return at;
    }
}

// W_LOAD for a scalar load/store of type `ty` that may span fields or read/write part of a wider one
// (an integer of 1 to 8 bytes or a scalar float); else 0.
const fn wide_kind(ty: u8) u8 {
    return ast::pick(is_int(ty) && ty != T_PTR && ty != T_I128 || is_float(ty), W_LOAD, 0);
}

// Byte size of `Fld` `f` (using `f.sz` for `W_POISON` ranges).
const fn fld_size(f: Fld, ptr: u32) i64 {
    return if (f.w & W_POISON) != 0 && f.sz != 0 {
        f.sz
    } else {
        size_of(f.ty, ptr)
    };
}

// Whether aggregate layout `lay` in `b.pool` is a homogeneous `f64` aggregate of 1..4 `f64` leaves
// (passed/returned in `d0..d3` / `xmm0..xmm3` on both AAPCS64 and SysV).
const fn hfa_f64(b: &Body, lay: usize) bool {
    let sz = b.pool[lay];
    let nl = b.pool[lay + 2] as usize;
    if nl == 0 || nl > 4 || sz != (8 * nl) as u32 {
        return false;
    }
    for l in 0..nl {
        if b.pool[lay + 3 + 2 * l] != (8 * l) as u32 || b.pool[lay + 4 + 2 * l] as u8 != T_F64 {
            return false;
        }
    }
    return true;
}

// Whether value `v` in block `blk` is provably non-negative (`>= 0` as a signed index), and an optional
// strict upper bound `ub > 0` (`0 <= v < ub`; `ub == 0` when only `v >= 0` is known).
const fn nonneg_val(b: &Body, v: Value, depth: u32) (bool, i64) {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || depth > 4 {
        return (false, 0);
    }
    let c = const_int(b, v);
    if c >= 0 {
        return (
            true,
            if c < 0x7FFFFFFF {
                c + 1
            } else {
                0
            }
        );
    }
    let t = b.insts[v as usize];
    if t.op == O_ZEXT {
        let sb = type_bits(b.type_of(t.a), 8);
        let db = type_bits(t.ty, 8);
        if sb < db {
            if sb == 8 {
                return (true, 256);
            }
            if sb == 16 {
                return (true, 65536);
            }
            return (true, 0);
        }
    }
    if t.op == O_AND {
        let m1 = const_int(b, t.a);
        let m2 = const_int(b, t.b);
        let m = if m1 >= 0 {
            m1
        } else {
            m2
        };
        if m >= 0 {
            return (
                true,
                if m < 0x7FFFFFFF {
                    m + 1
                } else {
                    0
                }
            );
        }
    }
    if t.op == O_LSHR {
        let sh = const_int(b, t.b);
        if sh > 0 {
            return (true, 0);
        }
    }
    if t.op == O_UDIV {
        let d = const_int(b, t.b);
        if d >= 2 {
            return (true, 0);
        }
    }
    if t.op == O_UREM {
        let d = const_int(b, t.b);
        if d > 0 {
            return (
                true,
                if d <= 0x7FFFFFFF {
                    d
                } else {
                    0
                }
            );
        }
    }
    if t.op == O_ICMP {
        return (true, 2);
    }
    if t.op == O_LOAD && (t.aux & MEM_BOOL) != 0 {
        return (true, 2);
    }
    if t.op == O_MUL {
        let k = const_int(b, t.b);
        if k > 0 && k <= 1024 {
            let (nn, ub1) = nonneg_val(b, t.a, depth + 1);
            if nn && ub1 > 0 && ub1 <= 1048576 {
                return (true, (ub1 - 1) * k + 1);
            }
        }
    }
    return (false, 0);
}

const fn nonneg_bound(b: &Body, idom: []u32, pred_at: []u32, preds: []u32, blk: u32, v: Value) (bool, i64) {
    let (nn, ub) = nonneg_val(b, v, 0);
    if nn && ub > 0 {
        return (true, ub);
    }
    // Check up to 4 dominating sole-predecessor bounds branches (`br (icmp.uge v, K), panic, ok` etc.).
    let mut cur = blk;
    for _ in 0..4 {
        if cur == 0 || cur == NONE || pred_at[cur as usize + 1] - pred_at[cur as usize] != 1 {
            break;
        }
        let p = idom[cur as usize];
        if p == NONE || p == cur || preds[pred_at[cur as usize] as usize] != p {
            break;
        }
        let pbk = b.blocks[p as usize];
        if pbk.len == 0 {
            break;
        }
        let term = b.insts[(pbk.start + pbk.len - 1) as usize];
        if term.op == O_BR && term.a != VNONE && (term.a & (VPARAM | VFLAG)) == 0 {
            let cmp = b.insts[term.a as usize];
            if cmp.op == O_ICMP {
                let tb = b.edge_target(term.b);
                let fb = b.edge_target(term.c);
                let is_t = tb == cur && fb != cur;
                let is_f = fb == cur && tb != cur;
                if is_t || is_f {
                    let cc = cmp.aux;
                    if cmp.a == v {
                        let k = const_int(b, cmp.b);
                        if is_t && cc == C_ULT && k > 0 && k <= 0x7FFFFFFF {
                            return (true, k);
                        }
                        if is_t && cc == C_ULE && k >= 0 && k < 0x7FFFFFFF {
                            return (true, k + 1);
                        }
                        if is_f && cc == C_UGE && k > 0 && k <= 0x7FFFFFFF {
                            return (true, k);
                        }
                        if is_f && cc == C_UGT && k >= 0 && k < 0x7FFFFFFF {
                            return (true, k + 1);
                        }
                        if is_t && cc == C_SGE && k >= 0 || is_f && cc == C_SLT && k >= 0 {
                            return (true, 0);
                        }
                    } else if cmp.b == v {
                        let k = const_int(b, cmp.a);
                        if is_t && cc == C_UGT && k > 0 && k <= 0x7FFFFFFF {
                            return (true, k);
                        }
                        if is_t && cc == C_UGE && k >= 0 && k < 0x7FFFFFFF {
                            return (true, k + 1);
                        }
                        if is_f && cc == C_ULE && k > 0 && k <= 0x7FFFFFFF {
                            return (true, k);
                        }
                        if is_f && cc == C_ULT && k >= 0 && k < 0x7FFFFFFF {
                            return (true, k + 1);
                        }
                        if is_t && cc == C_SLE && k >= 0 || is_f && cc == C_SGT && k >= 0 {
                            return (true, 0);
                        }
                    }
                }
            }
        }
        cur = p;
    }
    return (nn, ub);
}

// W_LOAD for a load of vector type `ty`, which may take its lanes from fields across their edges
// (`lanes_held`); else 0.
const fn lanes_kind(ty: u8) u8 {
    return ast::pick(is_vec(ty), W_LOAD, 0);
}

// Whether field `f` and bytes `off` to `off + n` overlap.
const fn overlaps(f: Fld, off: i64, n: i64, ptr: u32) bool {
    return f.off < off + n && off < f.off + size_of(f.ty, ptr);
}

// `conv_op`'s answer when no conversion exists.
const NO_CONV: u8 = 0xFF;

// The conversion of a value of type `from` to type `to` of its size, pointers of `ptr` bytes: none (0),
// a bitcast, or a pointer conversion; NO_CONV when none is.
const fn conv_op(from: u8, to: u8, ptr: u32) u8 {
    if from == to {
        return 0;
    }
    if type_bytes(from, ptr) != type_bytes(to, ptr) {
        return NO_CONV;
    }
    if from == T_PTR && is_int(to) {
        return O_PTRTOINT;
    }
    if is_int(from) && to == T_PTR {
        return O_INTTOPTR;
    }
    return ast::pick(from == T_PTR || to == T_PTR, NO_CONV, O_BITCAST);
}

// Whether field `f` lies in bytes `off` to `off + n`, pointers of `ptr` bytes.
const fn in_range(f: Fld, off: i64, n: i64, ptr: u32) bool {
    return f.off >= off && f.off + size_of(f.ty, ptr) <= off + n;
}

const fn size_of(ty: u8, ptr: u32) i64 {
    return type_bytes(ty, ptr);
}

// The integer constant `v` is (sign-extended from its type), or -1 when it is none or negative.
const fn const_int(b: &Body, v: Value) i64 {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_ICONST {
        return -1;
    }
    let t = b.insts[v as usize];
    let bits = type_bits(t.ty, 8);
    if bits == 0 || bits > 64 {
        return -1;
    }
    let x = t.b as u64 << 32 | t.a as u64;
    let sign = 1u64 << (bits - 1) as u64;
    if (x & sign) != 0 {
        return -1i64;
    }
    return (x & sign - 1) as i64;
}

// `fill_const`'s answer when no constant has the type.
const NO_CONST: u8 = 0;

// The constant of type `ty` whose every byte is `byte` (a fill's), pointers of `ptr` bytes; NO_CONST when
// no constant has the type.
const fn fill_const(ty: u8, byte: u64, ptr: u32) Inst {
    let n = type_bytes(ty, ptr);
    let mut x: u64 = 0;
    for _ in 0..n {
        x = x << 8 | byte & 0xFF;
    }
    if is_int(ty) && ty != T_I128 || ty == T_PTR {
        return Inst { op: O_ICONST, ty: ty, aux: 0, a: x as u32, b: (x >> 32) as u32, c: VNONE };
    }
    if ty == T_F64 || ty == T_F32 {
        return Inst { op: O_FCONST, ty: ty, aux: 0, a: x as u32, b: (x >> 32) as u32, c: VNONE };
    }
    return Inst { op: NO_CONST, ty: T_NONE, aux: 0, a: 0, b: 0, c: 0 };
}

// Partition an aggregate of `n` bytes (1..=32) into power-of-two sub-chunks (full 8-byte chunks, then
// greedy 4/2/1 tail chunks). Returns the chunk count (at most 6).
const fn chunk_plan(n: i64, offs: &mut [u32; 6], lens: &mut [u32; 6]) u32 {
    if n <= 0 || n > 32 {
        return 0;
    }
    let mut off: u32 = 0;
    let mut rem = n as u32;
    let mut nc: u32 = 0;
    while rem >= 8 && nc < 6 {
        offs[nc as usize] = off;
        lens[nc as usize] = 8;
        off += 8;
        rem -= 8;
        nc += 1;
    }
    if rem >= 4 && nc < 6 {
        offs[nc as usize] = off;
        lens[nc as usize] = 4;
        off += 4;
        rem -= 4;
        nc += 1;
    }
    if rem >= 2 && nc < 6 {
        offs[nc as usize] = off;
        lens[nc as usize] = 2;
        off += 2;
        rem -= 2;
        nc += 1;
    }
    if rem >= 1 && nc < 6 {
        offs[nc as usize] = off;
        lens[nc as usize] = 1;
        nc += 1;
    }
    return nc;
}

// Index of the chunk in `chunk_plan` matching `(off, sz)` exactly, or NONE.
const fn find_chunk(offs: &[u32; 6], lens: &[u32; 6], nc: u32, off: i64, sz: i64) u32 {
    for c in 0..nc {
        if offs[c as usize] as i64 == off && lens[c as usize] as i64 == sz {
            return c;
        }
    }
    return NONE;
}

// Index of the chunk in `chunk_plan` that contains `[rel .. rel + fb)` completely, or NONE.
const fn chunk_containing(offs: &[u32; 6], lens: &[u32; 6], nc: u32, rel: i64, fb: i64) u32 {
    if rel < 0 || fb <= 0 {
        return NONE;
    }
    for c in 0..nc {
        let co = offs[c as usize] as i64;
        let cl = lens[c as usize] as i64;
        if rel >= co && rel + fb <= co + cl {
            return c;
        }
    }
    return NONE;
}

// A constant of scalar type `ty` (an integer, a pointer or a float) of bits `x`.
const fn bits_const(ty: u8, x: u64) Inst {
    return Inst {
        op: ast::pick(is_float(ty), O_FCONST, O_ICONST),
        ty: ty,
        aux: 0,
        a: x as u32,
        b: (x >> 32) as u32,
        c: VNONE,
    };
}

// `v[lo .. hi]` by offset (insertion sort: a slot has few accesses).
// Whether access `x` is a lane of vector field `v`: of its lane type, at a lane's offset within it.
// The vector of `x`'s type over vector field `v`'s bytes, when `x` is an integer of another size than
// `v`'s lanes at a multiple of its size inside it; T_NONE else.
const fn retyped(v: Fld, x: Fld) u8 {
    if !is_vec(v.ty) || is_vec(x.ty) || !is_int(x.ty) || x.ty == T_PTR || x.ty == T_I128 || !is_int(lane_type(v.ty)) || x.ty == lane_type(
        v.ty,
    ) {
        return T_NONE;
    }
    let eb = type_bytes(x.ty, 8) as i64;
    let vb = type_bytes(v.ty, 8) as i64;
    if x.off < v.off || x.off >= v.off + vb || (x.off - v.off) % eb != 0 || vb % eb != 0 {
        return T_NONE;
    }
    return vec_type(x.ty, (vb / eb) as u32);
}

const fn is_lane(v: Fld, x: Fld) bool {
    if !is_vec(v.ty) || is_vec(x.ty) || x.ty != lane_type(v.ty) {
        return false;
    }
    let eb = type_bytes(x.ty, 8) as i64;
    return x.off >= v.off && x.off < v.off + type_bytes(v.ty, 8) as i64 && (x.off - v.off) % eb == 0;
}

const fn ptr_align(slot_al: u8, off: i64) u16 {
    let oa: u16 = if off == 0 {
        15u16
    } else {
        (off as u64).trailing_zeros().min(15) as u16
    };
    return (slot_al as u16).min(oa);
}

const fn sort_fields(v: &mut Vector<Fld>, lo: usize, hi: usize) {
    for i in lo + 1..hi {
        let x = v[i];
        let mut j = i;
        while j > lo && (v[j - 1].off > x.off || v[j - 1].off == x.off && (v[j - 1].ty > x.ty || v[j - 1].ty == x.ty && v[j - 1].sz > x.sz)) {
            v[j] = v[j - 1];
            j -= 1;
        }
        v[j] = x;
    }
}
