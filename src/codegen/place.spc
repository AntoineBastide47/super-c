// Where a native generator keeps each value and how it moves values between those places: the homes, the
// locations and the parallel-move resolver the arm64 and x86-64 generators (`target::a64gen`,
// `target::x64gen`) share, the aggregate arguments a call takes from the stores before it, and the object
// symbols of a body's package symbols.
import lir::ir as *;
import codegen::live as lv;
import codegen::verify as cgv;
import lir::verify as lver;
import codegen::abi as ab;
import codegen::obj as ob;
import ir::core as core;
import std::float as fl;
import ast::ast as ast;

pub(package) const NOREG: u8 = 0xFF;
/// `Core.seg_reg`: no register of the segment's class was free where it opened; it holds none.
pub(package) const SEG_DEAD: u8 = 0xFE;

// Homes.
pub(package) const H_NONE: u8 = 0; // only a register
pub(package) const H_SLOT: u8 = 1; // a stack slot at the stack pointer + off
pub(package) const H_ARG: u8 = 2; // an incoming stack argument at the frame pointer + off (read-only)
pub(package) const H_FIXED: u8 = 3; // `reg` for its whole range
/// A copy or fill of a constant size up to this many bytes is inline (`mem_block` of each generator): 8
/// vector registers hold an overlapping copy's bytes before its first store.
pub(package) const MEM_INLINE: u64 = 128;

/// Whether copy or fill `t` of `b` is inline through the generators' own scratch registers alone (x16,
/// x17, q30 and q31 on arm64; r10, r11 and the vector scratch pair on x86-64), which no home takes: a
/// constant size up to `lim` for `memset` and non-overlapping `memcpy`, or an overlapping copy up to
/// 16 bytes of a power-of-two size (larger overlaps load every chunk into temporaries before storing).
/// Such an instruction calls nothing.
pub(package) const fn inline_mem(b: &Body, t: Inst, lim: u64) bool {
    let mut n: u64 = 0;
    if t.op != O_MEMCPY && t.op != O_MEMSET || !lv::const_of(b, t.c, &mut n) {
        return false;
    }
    if t.op == O_MEMSET || t.aux != MEM_OVERLAP {
        return n <= lim;
    }
    return n <= 16 && (n == 0 || (n & n - 1) == 0);
}
pub(package) const H_REMAT: u8 = 4; // a constant or an address, recomputed at each use
pub(package) const H_SPADDR: u8 = 5; // the address stack pointer + off
pub(package) const H_FPADDR: u8 = 6; // the address frame pointer + off
// An aggregate parameter's parts in the registers they arrive in, kept for the one call that reads it
// (`parts_passed`); `off` is the parameter's index.
pub(package) const H_PASSED: u8 = 7;
// A memory value at the address the stack slot at the stack pointer + off holds (read-only): a by-reference
// parameter in the caller's memory (`Core::stored_only`).
pub(package) const H_REF: u8 = 8;

/// Per value: where it is.
pub(package) struct Va {
    pub(package) reg: u8, // NOREG or the register holding it
    pub(package) home: u8,
    pub(package) dirty: bool, // the register holds it and the home does not
    pub(package) clean: bool, // its register's bits above its width are zero (an i8 compare result, say)
    pub(package) off: i32,
}

extend Va as Copy {}

// A relocation of the body's code: at code position `at` (a word on arm64, a byte on x86-64; before the
// prologue), of kind `kind` against object symbol `sym` plus `addend`.
pub(package) struct CRel {
    pub(package) at: u32,
    pub(package) kind: u8,
    pub(package) sym: u32,
    pub(package) addend: i64,
}

extend CRel as Copy {}

/// Function `from`'s calls into `out` (`ob::OCall`): each relocation of `rels` of kind `kind` (a call's or
/// a sibling call's) weighs the runs per entry of the block that holds it, found by its position among the
/// blocks' first positions `blk_at` (per block; NONE: no code) in layout order; one at `end` or past it (after the blocks: an
/// epilogue's sibling call) runs once. One record per callee, its calls' weights summed. `tmp`: scratch.
pub(package) fn calls_of(
    out: &mut Vector<ob::OCall>,
    lv: &lv::Live,
    blk_at: &Vector<u32>,
    rels: &Vector<CRel>,
    kind: u8,
    end: u32,
    from: u32,
    tmp: &mut Vector<u64>,
) {
    tmp.truncate(0);
    for q in 0..lv.order.len() {
        let k = lv.order[q] as usize;
        if blk_at[k] != NONE && blk_at[k] < end {
            tmp.push(blk_at[k] as u64 << 32 | q as u64);
        }
    }
    // By first position, then layout position: of blocks that start at one position (all but the last
    // empty), the last.
    tmp.sort();
    let nb = tmp.len();
    for q in 0..rels.len() {
        let r = rels[q];
        if r.kind != kind {
            continue;
        }
        let w = if r.at >= end {
            ob::CALL_UNIT
        } else {
            let mut lo: usize = 0;
            let mut hi = nb;
            while lo < hi {
                let mid = (lo + hi) / 2;
                if (tmp[mid] >> 32) as u32 <= r.at {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            if lo == 0 {
                continue;
            }
            lv.runs(lv.order[(tmp[lo - 1] as u32) as usize], ob::CALL_UNIT)
        };
        if w != 0 {
            tmp.push(r.sym as u64 << 32 | w as u64);
        }
    }
    let n = tmp.len();
    tmp[nb..n].sort();
    let mut q = nb;
    // Each step passes the calls of one callee.
    while q < n {
        let to = (tmp[q] >> 32) as u32;
        let mut w: u64 = 0;
        while q < n && (tmp[q] >> 32) as u32 == to {
            w += tmp[q] & 0xFFFFFFFF;
            q += 1;
        }
        out.push(ob::OCall { from: from, to: to, w: w.min(0xFFFFFFFF) as u32 });
    }
}

// A move of the parallel-move resolver: `src` to `dst` (locations), `bytes` wide in register file `v`.
pub(package) struct Mv {
    pub(package) src: Lc,
    pub(package) dst: Lc,
    pub(package) v: bool,
    pub(package) bytes: u32,
    pub(package) done: bool,
}

extend Mv as Copy {}

// A pending condition: the flags hold the result of the instruction before, which a branch or select
// right after reads instead of a value.
pub(package) struct Cond {
    pub(package) inst: u32,
    pub(package) cc: u32,
}

extend Cond as Copy {}

// A location: a register, memory at base + off, or a value to rematerialize.
pub(package) struct Lc {
    pub(package) kind: u8, // LC_REG, LC_MEM, LC_VAL
    pub(package) reg: u8, // the register, or the base register of memory
    pub(package) off: i32,
    pub(package) val: u32, // LC_VAL: the value index
}

extend Lc as Copy {}

pub(package) const LC_REG: u8 = 0;
pub(package) const LC_MEM: u8 = 1;
pub(package) const LC_VAL: u8 = 2;

/// The register file of type `t`: false for the general registers, true for the vector ones. Memory types
/// are neither (`in_mem`).
pub(package) const fn is_v(t: u8) bool {
    return is_float(t);
}

/// Whether values of type `t` live in memory.
pub(package) const fn in_mem(t: u8) bool {
    return t == T_I128 || is_vec(t);
}

/// Whether memory value type `t` may also be in a vector register: a vector of 8 or 16 bytes.
pub(package) const fn in_vreg(t: u8) bool {
    return is_vec(t) && (type_bytes(t, 8) == 8 || type_bytes(t, 8) == 16);
}

/// Whether instruction `v` of `b` (in block `bk`) is followed by a zero extension or a truncation of it
/// alone, which the block returns next (a narrow result widened for the return, a wide one cut to it):
/// either reads `v` in the return's register.
pub(package) const fn zext_returned(b: &Body, bk: Block, v: u32) bool {
    if v + 2 >= bk.start + bk.len {
        return false;
    }
    let z = b.insts[v as usize + 1];
    let r = b.insts[v as usize + 2];
    return (z.op == O_ZEXT || z.op == O_TRUNC && is_int(z.ty)) && z.a == v && r.op == O_RET && r.a == v + 1;
}

/// Whether instruction `v` of `b` (in block `bk`) is followed by a plain store of it, then a return of it
/// (a result also written through a pointer).
pub(package) const fn store_returned(b: &Body, bk: Block, v: u32) bool {
    if v + 2 >= bk.start + bk.len {
        return false;
    }
    let s = b.insts[v as usize + 1];
    let r = b.insts[v as usize + 2];
    return s.op == O_STORE && s.b == v && s.a != v && (s.aux & MEM_VOLATILE) == 0 && r.op == O_RET && r.a == v;
}

/// The location value index `x` is read from now (`va`): its register, its slot at stack pointer `sp` +
/// off, its incoming argument at frame pointer `fp` + off, else the value to rematerialize.
pub(package) const fn loc_of(va: &Vector<Va>, x: u32, sp: u8, fp: u8) Lc {
    let a = va[x as usize];
    if a.reg != NOREG {
        return Lc { kind: LC_REG, reg: a.reg, off: 0, val: x };
    }
    if a.home == H_SLOT {
        return Lc { kind: LC_MEM, reg: sp, off: a.off, val: x };
    }
    if a.home == H_ARG {
        return Lc { kind: LC_MEM, reg: fp, off: a.off, val: x };
    }
    return Lc { kind: LC_VAL, reg: 0, off: 0, val: x };
}

pub(package) const fn lc_reg(reg: u8) Lc {
    return Lc { kind: LC_REG, reg: reg, off: 0, val: NONE };
}

pub(package) const fn lc_mem(reg: u8, off: i32) Lc {
    return Lc { kind: LC_MEM, reg: reg, off: off, val: NONE };
}

pub(package) const fn mv(src: Lc, dst: Lc, v: bool, bytes: u32) Mv {
    return Mv { src: src, dst: dst, v: v, bytes: bytes, done: false };
}

pub(package) const fn mv_reg(src: Lc, reg: u8, v: bool, bytes: u32) Mv {
    return Mv { src: src, dst: lc_reg(reg), v: v, bytes: bytes, done: false };
}

/// A generator the parallel-move resolver (`resolve_moves`) drives.
pub(package) interface Mover {
    /// One move of `bytes` bytes (`v`: a float or memory value) from `src` to `dst`.
    fn do_move(self: &mut Self, src: Lc, dst: Lc, v: bool, bytes: u32);
    /// A location that breaks a cycle by holding move `m`'s source: a free register of its file, else a free
    /// stack location of 64 bytes, aligned 16.
    fn scratch(self: &mut Self, m: Mv) Lc;
}

/// The registers the pending moves of `mv` read or write, a bit each (a memory location's base too).
pub(package) const fn move_regs(mv: &Vector<Mv>) u64 {
    let mut r: u64 = 0;
    for i in 0..mv.len() {
        let m = mv[i];
        if m.done {
            continue;
        }
        if m.src.kind != LC_VAL {
            r |= 1u64 << m.src.reg as u64;
        }
        if m.dst.kind != LC_VAL {
            r |= 1u64 << m.dst.reg as u64;
        }
    }
    return r;
}

/// Perform the pending moves of `g` as one parallel move: a move waits while its destination is a pending
/// move's source; a cycle breaks through a scratch register or slot (`Mover::scratch`).
pub(package) fn resolve_moves<G: RegGen + Mover>(g: &mut G) {
    let n = g.cr_ref().mv.len();
    let mut left = n;
    // Each round performs a move or breaks a cycle (which frees one): at most 2n rounds.
    for _ in 0..2 * n + 1 {
        if left == 0 {
            return;
        }
        let mut progress = false;
        for i in 0..n {
            if g.cr_ref().mv[i].done || blocked(&g.cr_ref().mv, i) {
                continue;
            }
            let m = g.cr_ref().mv[i];
            g.do_move(m.src, m.dst, m.v, m.bytes);
            g.cr_mut().mv.index_mut(i).done = true;
            left -= 1;
            progress = true;
        }
        if !progress {
            for i in 0..n {
                if !g.cr_ref().mv[i].done {
                    let m = g.cr_ref().mv[i];
                    let tmp = g.scratch(m);
                    g.do_move(m.src, tmp, m.v, m.bytes);
                    g.cr_mut().mv.index_mut(i).src = tmp;
                    break;
                }
            }
        }
    }
    assert(left == 0, "a parallel move did not finish");
}

// Whether writing `dst` (`dst_bytes`) overwrites `src` (`src_bytes`): either `dst` is a register
// read by `src` (directly or as a memory base), or both are memory with the same base register and
// overlapping byte intervals.
pub(package) const fn moves_conflict(dst: Lc, dst_bytes: u32, src: Lc, src_bytes: u32) bool
    ensures |r| !(src.kind != LC_VAL && dst.kind == LC_REG && src.reg == dst.reg) || r
    ensures |r| !(src.kind == LC_MEM && dst.kind == LC_MEM && src.reg == dst.reg && dst.off as i64 < src.off as i64 + src_bytes as i64 && src.off as i64 < dst.off as i64 + dst_bytes as i64) || r
{
    if src.kind != LC_VAL && dst.kind == LC_REG && src.reg == dst.reg {
        return true;
    }
    if src.kind == LC_MEM && dst.kind == LC_MEM && src.reg == dst.reg {
        let a0 = dst.off as i64;
        let a1 = a0 + dst_bytes as i64;
        let b0 = src.off as i64;
        let b1 = b0 + src_bytes as i64;
        return a0 < b1 && b0 < a1;
    }
    return false;
}

// Whether move `i` of `mv` writes another pending move's source.
const fn blocked(mv: &Vector<Mv>, i: usize) bool
    ensures |r| !(i as int < mv.view().len()) || r == exists j in 0..mv.view().len() {
        j != i as int && !mv.view()[j].done && moves_conflict(
            mv.view()[i as int].dst,
            mv.view()[i as int].bytes,
            mv.view()[j].src,
            mv.view()[j].bytes,
        )
    }
{
    let n = mv.len();
    if i >= n {
        return false;
    }
    let d = mv[i].dst;
    let db = mv[i].bytes;
    for j in 0..n
        invariant !exists k in 0..j as int {
            k != i as int && !mv.view()[k].done && moves_conflict(d, db, mv.view()[k].src, mv.view()[k].bytes)
        }
    {
        if j == i || mv[j].done {
            continue;
        }
        if moves_conflict(d, db, mv[j].src, mv[j].bytes) {
            return true;
        }
    }
    return false;
}

// Non-overwrite soundness of `moves_conflict`: when two memory moves on the same base do not
// conflict, no stack byte offset `x` lies in both the written range and the read range.
lemma moves_conflict_mem_disjoint(dst: Lc, dst_bytes: u32, src: Lc, src_bytes: u32, x: i64)
    requires dst.kind == LC_MEM && src.kind == LC_MEM && dst.reg == src.reg
    requires !moves_conflict(dst, dst_bytes, src, src_bytes)
    ensures !(dst.off as i64 <= x && x < dst.off as i64 + dst_bytes as i64 && src.off as i64 <= x && x < src.off as i64 + src_bytes as i64)
{}

// Parallel-move termination bound (`resolve_moves`): `n` pending moves take at most `n` progress
// rounds and at most `n` cycle-breaking rounds, so `2 * n` rounds always drain `left` to 0.
lemma resolve_moves_rounds_bound(n: nat, done_rounds: nat, break_rounds: nat)
    requires done_rounds <= n && break_rounds <= n
    ensures done_rounds + break_rounds <= 2 * n
    ensures done_rounds + break_rounds < 2 * n + 1
{}

/// The header parameter whose home block parameter `x` (a value index of `b`, homes `va`) may share: the
/// one its block's jump back passes it to alone, of a home of its own of the same type, when nothing in
/// the block or the jump reads that parameter; else NONE. The block may end in a branch whose one edge
/// goes back and whose other leaves with that parameter dead (no argument of the edge, not live into
/// its target), when `x`'s range ends in the block: the parameter's home is `x`'s to the block's end.
pub(package) fn back_share(b: &Body, lv: &lv::Live, va: &Vector<Va>, x: u32) u32 {
    let ni = b.insts.len() as u32;
    let p = x - ni;
    let j = lv.def_blk[x as usize];
    let jb = b.blocks[j as usize];
    let t = b.insts[(jb.start + jb.len - 1) as usize];
    if t.op != O_JMP && t.op != O_BR {
        return NONE;
    }
    // The edge back (`be`) and, of a branch, the other (`oe`).
    let mut be = t.a;
    let mut oe = NONE;
    if t.op == O_BR {
        let pj = lv.pos[j as usize];
        let back_b = lv.pos[b.edge_target(t.b) as usize] != NONE && lv.pos[b.edge_target(t.b) as usize] <= pj;
        let back_c = lv.pos[b.edge_target(t.c) as usize] != NONE && lv.pos[b.edge_target(t.c) as usize] <= pj;
        if back_b == back_c || lv.end[x as usize] != pj {
            return NONE;
        }
        be = ast::pick(back_b, t.b, t.c);
        oe = ast::pick(back_b, t.c, t.b);
    }
    let h = b.edge_target(be);
    let hb = b.blocks[h as usize];
    if lv.pos[h as usize] == NONE || lv.pos[h as usize] > lv.pos[j as usize] {
        return NONE;
    }
    let mut px = NONE;
    for q in 0..b.edge_nargs(be) {
        if lv.arg(b, be, q) == (VPARAM | p) {
            if px != NONE {
                return NONE;
            }
            px = ni + hb.param_start + q;
        }
    }
    // A value with segments changes places: it shares no home.
    if px == NONE || va[px as usize].home != H_FIXED && va[px as usize].home != H_SLOT || lv::xty(b, px) != lv::xty(
        b,
        x,
    ) || lv.seg_val(px) || lv.seg_val(x) {
        return NONE;
    }
    // No instruction of the block, nor its jump, reads the header parameter.
    let pv = VPARAM | px - ni;
    let mut us = Vector::<Value>::new();
    for i in jb.start..jb.start + jb.len - 1 {
        lv::each_use(b, b.insts[i as usize], &mut us);
        for u in 0..us.len() {
            if lv.seen(us[u]) == pv {
                return NONE;
            }
        }
    }
    for q in 0..b.edge_nargs(be) {
        if lv.arg(b, be, q) == pv {
            return NONE;
        }
    }
    if oe != NONE {
        for q in 0..b.edge_nargs(oe) {
            if lv.arg(b, oe, q) == pv {
                return NONE;
            }
        }
        if lv.live_in(b, px, b.edge_target(oe)) {
            return NONE;
        }
    }
    return px;
}

/// Whether `b` has a call, copy or fill right before a return: the only place a sibling call may be (the
/// generators' `sib_shape`, `mem_tail_shape`), which `tail_ok`'s frame test (`lir::verify::frame_escapes`)
/// serves.
pub(package) const fn tail_candidate(b: &Body) bool {
    for i in 1..b.insts.len() {
        let op = b.insts[i - 1].op;
        if (op == O_CALL || op == O_CALLIND || op == O_MEMCPY || op == O_MEMSET) && b.insts[i].op == O_RET {
            return true;
        }
    }
    return false;
}

/// The block parameter whose stack slot instruction `x` of `b` (homes `va`), spilled without a home, may
/// take as its own (`lv::Live::slot_partner`): a parameter `x` reads, in a slot of its own, of `x`'s type,
/// a value in a register. NONE else.
pub(package) fn step_slot(b: &Body, lv: &lv::Live, va: &Vector<Va>, x: u32) u32 {
    let ni = b.insts.len() as u32;
    if x >= ni || lv.seg_val(x) {
        return NONE;
    }
    let us = lv.uses_of(x);
    for k in 0..us.len() {
        let v = us[k];
        if (v & (VPARAM | VFLAG)) != VPARAM || v == VNONE {
            continue;
        }
        let px = ni + (v & ~VPARAM);
        let ty = lv::xty(b, px);
        if va[px as usize].home != H_SLOT || lv.seg_val(px) || ty != lv::xty(b, x) || in_mem(ty) {
            continue;
        }
        if lv.slot_partner(b, x, px) {
            return px;
        }
    }
    return NONE;
}

/// A line row at code position `at` for location `loc` (a `lines` index) into `rows` when it differs from
/// the last: code position << 32 | location.
pub(package) fn row(rows: &mut Vector<u64>, at: u64, loc: u32) {
    let n = rows.len();
    if loc == 0 || n != 0 && (rows[n - 1] & 0xFFFFFFFF) as u32 == loc {
        return;
    }
    if n != 0 && rows[n - 1] >> 32 == at {
        rows[n - 1] = at << 32 | loc as u64;
        return;
    }
    rows.push(at << 32 | loc as u64);
}

/// A generator's object symbols (`osym_of`): per package symbol, its object symbol in the generator's
/// object (NONE until used), and the package symbols set. An object sets a few hundred of the entries, so
/// one table serves the objects a worker compiles in turn (`clear`).
pub(package) struct Osyms {
    pub(package) at: Vector<u32>,
    pub(package) set: Vector<u32>,
}

extend Osyms {
    pub(package) fn new() Osyms {
        return Osyms { at: Vector::<u32>::new(), set: Vector::<u32>::new() };
    }

    /// The table of a new object: every entry NONE.
    pub(package) fn clear(self: &mut Self) {
        for i in 0..self.set.len() {
            self.at[self.set[i] as usize] = NONE;
        }
        self.set.truncate(0);
    }
}

/// The object symbol of body symbol `s` of `b` (package `p`) in object `o`, through the per package
/// symbol cache `osym`.
pub(package) fn osym_of(p: &Package, b: &Body, o: &mut ob::Obj, osym: &mut Osyms, s: u32) u32 {
    if osym.at.len() < p.syms.len() {
        let old = osym.at.len();
        osym.at.reserve(p.syms.len() - old);
        for _ in old..p.syms.len() {
            osym.at.push(NONE);
        }
    }
    let g = b.syms[s as usize] as usize;
    if osym.at[g] == NONE {
        let ps = p.syms[g];
        let nm0 = p.spell(ps.name);
        // `__sc_x_<name>` is a C library name's alias (a macro of a scoped extern header).
        let nm = if !p.defines(g as u32) && nm0.starts_with("__sc_x_") {
            nm0.slice(7, nm0.len())
        } else {
            nm0
        };
        osym.at[g] = o.sym(nm);
        osym.set.push(g as u32);
    }
    return osym.at[g];
}

/// A safepoint tick's call of `__sc_preempt_check` that a register-keeping thunk takes (`tick_calls`): the
/// thunk saves every register a value may hold (or GP registers only when no vector register is live), makes
/// the call and returns its result in the generator's scratch register, so the call writes no home and needs
/// no save around it. It runs once in 2048 ticks.
pub(package) const TK_PRE: u8 = 1;
/// That call with the call of `__sc_cancel_tick` right after it (a combined safepoint's), which the thunk
/// makes too: the thunk returns the first call's result in the second scratch register (`IP1` / `r10d`) and
/// the second call's result in the primary scratch register (`IP0` / `r11d`).
pub(package) const TK_BOTH: u8 = 2;
/// The second call of a TK_BOTH pair: its thunk makes it, and it emits nothing.
pub(package) const TK_SKIP: u8 = 3;
/// The thunks' object symbols: global and hidden in the object that defines `__sc_preempt_check`
/// (`tick_syms`), which each object's tick calls name.
pub(package) const TK_PRE_SYM: str<'static> = "__sc_tk.pre";
pub(package) const TK_BOTH_SYM: str<'static> = "__sc_tk.both";
pub(package) const TK_PRE_GP_SYM: str<'static> = "__sc_tk.pre_gp";
pub(package) const TK_BOTH_GP_SYM: str<'static> = "__sc_tk.both_gp";

/// The package symbols of `__sc_preempt_check` and `__sc_cancel_tick` when package `p` defines both (the
/// object that defines the first makes the thunks), else NONE: the tick calls are then plain calls.
pub(package) const fn tick_syms(p: &Package) (u32, u32) {
    let pre = p.find_symbol("__sc_preempt_check");
    let can = p.find_symbol("__sc_cancel_tick");
    if pre == NONE || can == NONE || !p.defines(pre) || !p.defines(can) {
        return (NONE, NONE);
    }
    return (pre, can);
}

/// Per instruction of body `b` (`out`), how a tick thunk takes it (`TK_*`, 0 for none): a call of package
/// symbol `pre` with no argument, paired with a call of `can` with no argument right after it in its block
/// (`TK_BOTH` / `TK_SKIP`). Nothing when `pre` is NONE (`tick_syms`).
pub(package) fn tick_calls(b: &Body, lv: &lv::Live, pre: u32, can: u32, out: &mut Vector<u8>) {
    fill(out, b.insts.len(), 0);
    if pre == NONE {
        return;
    }
    let n = b.insts.len();
    for i in 0..n {
        let t = b.insts[i];
        if t.op != O_CALL || b.syms[t.a as usize] != pre || b.pool[t.b as usize] != 0 || out[i] != 0 {
            continue;
        }
        out[i] = TK_PRE;
        if i + 1 < n && lv.def_blk[i + 1] == lv.def_blk[i] {
            let u = b.insts[i + 1];
            if u.op == O_CALL && b.syms[u.a as usize] == can && b.pool[u.b as usize] == 0 {
                out[i] = TK_BOTH;
                out[i + 1] = TK_SKIP;
            }
        }
    }
}

/// `lv.relay`: the stores whose value a call takes in place of a register-passed aggregate argument's
/// memory. The argument is a slot's address; the stores into the slot before the call in its block (back
/// to another use of the slot's addresses) each write a whole part (its offset, size and register file),
/// and every part has one. When every use of the slot's addresses is such a store or such an argument,
/// no other access reads the bytes: the stores write nothing, and each call moves the last store's value
/// of each part into the part's register.
pub(package) fn arg_relays<G: RegGen>(g: &mut G) {
    arg_relays_with(g, arg_relays_ref::<G>, arg_relays_cr::<G>, arg_relays_lay::<G>);
}

fn arg_relays_ref<G: RegGen>(g: &G) &Core {
    return g.cr_ref();
}

fn arg_relays_cr<G: RegGen>(g: &mut G) &mut Core {
    return g.cr_mut();
}

fn arg_relays_lay<G: RegGen>(g: &mut G, t: Inst) bool {
    return g.lay_call(t);
}

pub(package) fn arg_relays_with<T>(
    g: &mut T,
    cr_ref: fn(&T) &Core,
    cr_of: fn(&mut T) &mut Core,
    lay_call: fn(&mut T, Inst) bool,
) {
    let bp = cr_ref(g).bp;
    let b = unsafe &*bp;
    let ni = b.insts.len();
    let l0 = &mut cr_of(g).lv;
    l0.relay.truncate(0);
    l0.relayed.truncate(0);
    l0.relay_lo.truncate(0);
    let mut us = replace(&mut cr_of(g).ar_us, Vector::<Value>::new());
    let mut stores = replace(&mut cr_of(g).ar_stores, Vector::<u32>::new());
    // The groups: per argument, its slot << 32 | its call; per store, its group << 32 | the store
    // (bit 31: a part's value). `covered`: per slot, the uses its groups account for.
    let mut groups = replace(&mut cr_of(g).ar_groups, Vector::<u64>::new());
    let mut gst = replace(&mut cr_of(g).ar_gst, Vector::<u64>::new());
    let mut covered = replace(&mut cr_of(g).ar_cov, Vector::<u32>::new());
    defer {
        let cr = cr_of(g);
        cr.ar_us = us;
        cr.ar_stores = stores;
        cr.ar_groups = groups;
        cr.ar_gst = gst;
        cr.ar_cov = covered;
    }
    us.truncate(0);
    stores.truncate(0);
    groups.truncate(0);
    gst.truncate(0);
    fill(&mut covered, b.slots.len(), 0);
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        for c in bk.start..bk.start + bk.len {
            let t = b.insts[c as usize];
            if t.op != O_CALL && t.op != O_CALLIND || !slot_agg_arg(b, t) || !lay_call(g, t) {
                continue;
            }
            let np = b.pool[t.b as usize];
            for q in 0..np {
                let v = b.pool[(t.c + q) as usize];
                let loc = cr_of(g).lay.locs[q as usize];
                if loc.kind != ab::L_REG || (b.pool[(t.b + 3 + q) as usize] & AGG) == 0 || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_SLOTADDR {
                    continue;
                }
                let s = b.insts[v as usize].a;
                // The stores into the slot before the call, nearest first; each part's first is its value.
                stores.truncate(0);
                let mut seen: u32 = 0;
                let mut whole = true;
                let mut j = c;
                while j > bk.start {
                    j -= 1;
                    let u = b.insts[j as usize];
                    if u.op != O_STORE || (u.a & (VPARAM | VFLAG)) != 0 || b.insts[u.a as usize].op != O_SLOTADDR || b.insts[u.a as usize].a != s {
                        // Another use of the slot's addresses (an earlier call's argument) ends the run.
                        if lv::reads_slot(b, u, s, &mut us) {
                            break;
                        }
                        continue;
                    }
                    let cr_p = cr_of(g);
                    let pq = arg_part(b, &cr_p.lay, cr_p.ptr, loc, u);
                    if pq == NONE {
                        whole = false;
                        break;
                    }
                    if (seen >> pq & 1) == 0 {
                        stores.push(j);
                    }
                    seen |= 1u32 << pq;
                    stores.push(j | 0x80000000);
                }
                if !whole || seen != (1u32 << loc.n as u32) - 1 {
                    continue;
                }
                let gr = groups.len() as u64;
                // The argument, and each store once: another argument of this call from the slot has
                // counted its stores.
                let mut h = groups.len();
                let mut again = false;
                while h > 0 && groups[h - 1] as u32 == c {
                    h -= 1;
                    again = again || (groups[h] >> 32) as u32 == s;
                }
                groups.push(s as u64 << 32 | c as u64);
                covered[s as usize] += 1;
                for z in 0..stores.len() {
                    gst.push(gr << 32 | stores[z] as u64);
                    covered[s as usize] += ((stores[z] & 0x80000000) != 0 && !again) as u32;
                }
            }
        }
    }
    if groups.len() == 0 {
        return;
    }
    // Each slot's address uses: operands, call arguments and edge arguments.
    let mut uses = replace(&mut cr_of(g).ar_uses, Vector::<u32>::new());
    defer {
        cr_of(g).ar_uses = uses;
    }
    fill(&mut uses, b.slots.len(), 0);
    for i in 0..ni {
        lv::each_use(b, b.insts[i], &mut us);
        for q in 0..us.len() {
            let v = us[q];
            if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_SLOTADDR {
                uses[b.insts[v as usize].a as usize] += 1;
            }
        }
    }
    // A slot whose every address use its groups account for: their stores relay.
    let l = &mut cr_of(g).lv;
    for z in 0..gst.len() {
        let gr = groups[(gst[z] >> 32) as usize];
        let s = (gr >> 32) as usize;
        if covered[s] != uses[s] {
            continue;
        }
        if l.relay.len() == 0 {
            fill(&mut l.relay, ni, NONE);
        }
        let c = gr as u32;
        let st = gst[z] as u32 & 0x7FFFFFFF;
        if (gst[z] & 0x80000000) != 0 {
            l.relay[st as usize] = c;
        } else {
            l.relayed.push(c as u64 << 32 | st as u64);
        }
    }
    if l.relayed.len() == 0 {
        return;
    }
    fill(&mut l.relay_lo, ni, NONE);
    for q in 0..l.relayed.len() {
        let c = (l.relayed[q] >> 32) as usize;
        if l.relay_lo[c] == NONE {
            l.relay_lo[c] = q as u32;
        } else {
            assert((l.relayed[q - 1] >> 32) as usize == c, "arg_relays: a call's relayed stores are adjacent");
        }
    }
}

// Whether call `t` of `b` passes an aggregate as a slot's address (`arg_relays`' arguments, before their
// layout).
const fn slot_agg_arg(b: &Body, t: Inst) bool {
    for q in 0..b.pool[t.b as usize] {
        let v = b.pool[(t.c + q) as usize];
        if (b.pool[(t.b + 3 + q) as usize] & AGG) != 0 && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_SLOTADDR {
            return true;
        }
    }
    return false;
}

/// Aggregate argument `v` (`loc`) of call `i` taken from its relayed stores' values (`arg_relays`): into
/// `cr.mv` for those in a register or a home, else into `vals` (part register << 32 | value) for after it;
/// whether it is.
pub(package) fn relay_parts<G: RegGen>(g: &mut G, i: u32, v: Value, loc: ab::ALoc, vals: &mut Vector<u64>) bool {
    let b = g.cr_ref().b();
    if g.cr_ref().lv.relay.len() == 0 || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_SLOTADDR {
        return false;
    }
    let s = b.insts[v as usize].a;
    let sp = g.sp_reg();
    let fp = g.fp_reg();
    let v0 = g.vreg0();
    let mut any = false;
    let (lo, hi) = g.cr_ref().lv.relayed_of(i);
    for q in lo..hi {
        let rq = g.cr_ref().lv.relayed[q as usize];
        let st = b.insts[(rq & 0xFFFFFFFF) as usize];
        if b.insts[st.a as usize].a != s {
            continue;
        }
        any = true;
        let cr = g.cr_ref();
        let pa = cr.lay.parts[(loc.p0 + arg_part(b, &cr.lay, cr.ptr, loc, st)) as usize];
        let r = pa.reg + ast::pick(pa.v, v0, 0);
        let x = cr.lv.vix(b, st.b);
        let src = loc_of(&cr.va, x, sp, fp);
        if src.kind == LC_VAL {
            vals.push(r as u64 << 32 | st.b as u64);
            continue;
        }
        g.cr_mut().push_mv_reg(src, r, pa.v, pa.size);
    }
    return any;
}

/// `parts_taken`'s mark of a 16-byte vector load of two 8-byte vector register parts, the first's number below.
pub(package) const SPAN: u32 = 0x80000000;

/// The 16-byte vector access `t` (pointers `ptr` bytes) spans, whole, vector register parts `q` and `q + 1` of
/// 8 bytes each of location `loc` of call layout `lay` (System V's two eightbytes of floats): `q | SPAN`, else
/// NONE.
pub(package) const fn span_part(lay: &ab::CallLayout, ptr: u32, loc: ab::ALoc, ty: u8, off: u32) u32 {
    if !is_vec(ty) || type_bytes(ty, ptr) != 16 {
        return NONE;
    }
    for q in 0..(loc.n as u32).max(1) - 1 {
        let p0 = lay.parts[(loc.p0 + q) as usize];
        let p1 = lay.parts[(loc.p0 + q + 1) as usize];
        if p0.v && p1.v && p0.size == 8 && p1.size == 8 && p0.off == off && p1.off == off + 8 {
            return q | SPAN;
        }
    }
    return NONE;
}

/// Whether every use of parameter value index `x` of `b` (an aggregate the body takes in registers, `loc`
/// of its own layout `lay`, pointers `ptr` bytes) is a load in the entry block, before any instruction
/// that `clobbers` registers, of one whole part of 4 bytes or more, or a 16-byte vector of two 8-byte vector
/// parts (`span_part`), no two of the same part: then each load takes its part's register, appended to
/// `taken` (part << 32 | load); else `taken` stays as it was. `uses` is scratch.
pub(package) fn parts_taken(
    b: &Body,
    lv: &lv::Live,
    lay: &ab::CallLayout,
    ptr: u32,
    clobbers: fn(&Body, Inst) bool,
    x: u32,
    loc: ab::ALoc,
    taken: &mut Vector<u64>,
    uses: &mut Vector<Value>,
) bool {
    let e = b.blocks[0];
    let v = VPARAM | x - b.insts.len() as u32;
    let mut n: u32 = 0;
    let mark = taken.len();
    for i in e.start..e.start + e.len {
        let t = b.insts[i as usize];
        lv.uses_at(b, i, uses);
        let mut reads: u32 = 0;
        for q in 0..uses.len() {
            reads += (uses[q] == v) as u32;
        }
        if reads == 0 {
            // A call before a load would take its register.
            if clobbers(b, t) {
                break;
            }
            continue;
        }
        if t.op != O_LOAD || reads != 1 || (t.aux & MEM_VOLATILE) != 0 || lv.fold[i as usize] || t.ty == T_I128 {
            taken.truncate(mark);
            return false;
        }
        let mut part = span_part(lay, ptr, loc, t.ty, t.c);
        for q in 0..loc.n as u32 {
            let pa = lay.parts[(loc.p0 + q) as usize];
            if pa.off == t.c && pa.size as u32 == type_bytes(t.ty, ptr) && pa.v == is_v(t.ty) && type_bytes(t.ty, ptr) >= 4 && !is_vec(
                t.ty,
            ) {
                part = q;
            }
        }
        // The parts a load takes: one, or two for a span.
        let lo = part & ~SPAN;
        let hi = lo + ((part & SPAN) != 0) as u32;
        for q in mark..taken.len() {
            let o = (taken[q] >> 32) as u32;
            let olo = o & ~SPAN;
            let ohi = olo + ((o & SPAN) != 0) as u32;
            if part != NONE && olo <= hi && lo <= ohi {
                part = NONE;
            }
        }
        if part == NONE {
            taken.truncate(mark);
            return false;
        }
        taken.push(part as u64 << 32 | i as u64);
        n += 1;
    }
    if n != lv.uses[x as usize] {
        taken.truncate(mark);
        return false;
    }
    return true;
}

/// The call of `b`'s entry block whose one argument is the only use of parameter value index `x` (an
/// aggregate the body takes in registers), when no instruction before it `clobbers` registers: that
/// call's instruction, whose registers may take the aggregate's parts from the registers they arrive in;
/// NONE else. `uses` is scratch.
pub(package) fn parts_passed(b: &Body, lv: &lv::Live, clobbers: fn(&Body, Inst) bool, x: u32, uses: &mut Vector<Value>) u32 {
    if lv.uses[x as usize] != 1 {
        return NONE;
    }
    let e = b.blocks[0];
    let v = VPARAM | x - b.insts.len() as u32;
    for i in e.start..e.start + e.len {
        let t = b.insts[i as usize];
        lv.uses_at(b, i, uses);
        let mut reads = false;
        for q in 0..uses.len() {
            reads = reads || uses[q] == v;
        }
        if reads {
            if t.op != O_CALL && t.op != O_CALLIND || lv.fold[i as usize] {
                return NONE;
            }
            let mut arg = false;
            for k in 0..b.pool[t.b as usize] {
                arg = arg || b.pool[(t.c + k) as usize] == v;
            }
            return ast::pick(arg, i, NONE);
        }
        if clobbers(b, t) {
            return NONE;
        }
    }
    return NONE;
}

/// Per entry parameter of `b` (signature layout `lay`), whether it is an aggregate that arrives in
/// registers, whose memory the frame holds, into `out`.
pub(package) fn held_params(b: &Body, lay: &ab::CallLayout, out: &mut Vector<bool>) {
    out.truncate(0);
    for k in 0..b.pool[b.sig as usize] {
        out.push((b.pool[(b.sig + 3 + k) as usize] & AGG) != 0 && lay.locs[k as usize].kind == ab::L_REG);
    }
}

/// Whether address `v` of `b` may point into the frame: a slot's address or that of an entry parameter
/// `held` marks (an aggregate whose memory the frame holds), through `ptradd` bases and `select`s, followed
/// FRAME_DEPTH steps; a block parameter or an integer made a pointer may, being followed no further.
pub(package) fn frame_based(b: &Body, held: &Vector<bool>, v: Value, depth: u32) bool {
    if v == VNONE || (v & VFLAG) != 0 {
        return false;
    }
    if depth == 0 {
        return true;
    }
    if (v & VPARAM) != 0 {
        let p = v & ~VPARAM;
        let e = b.blocks[0];
        if p < e.param_start || p >= e.param_start + e.param_len as u32 {
            return true;
        }
        let k = (p - e.param_start) as usize;
        return k < held.len() && held[k];
    }
    let t = b.insts[v as usize];
    if t.op == O_SLOTADDR || t.op == O_INTTOPTR {
        return true;
    }
    if t.op == O_PTRADD {
        return frame_based(b, held, t.a, depth - 1);
    }
    if t.op == O_SELECT {
        return frame_based(b, held, t.b, depth - 1) || frame_based(b, held, t.c, depth - 1);
    }
    return false;
}

/// `frame_based` follows at most FRAME_DEPTH steps.
pub(package) const FRAME_DEPTH: u32 = 8;

/// Per slot of `b`, the uses of its addresses (`lv.uses`, before the code generator consumes any), into
/// `out`.
pub(package) fn slot_uses(b: &Body, lv: &lv::Live, out: &mut Vector<u32>) {
    out.truncate(0);
    out.resize_default(b.slots.len());
    for k in 0..b.insts.len() {
        let t = b.insts[k];
        if t.op == O_SLOTADDR {
            out[t.a as usize] += lv.uses[k];
        }
    }
}

/// The count of the loads right after call `i` of `b` whose values its aggregate result's register parts
/// (`lay`'s result, pointers `ptr` bytes) give: each reads one whole part or half of one (`result_part`) at the
/// result's address, a slot's whose addresses nothing uses but the call and those loads (`suse`, from
/// `slot_uses`), and none folds into its user (`lv.pfold`: a memory operand reads the slot); then the
/// call stores nothing. 0 when not.
pub(package) const fn result_loads(b: &Body, lv: &lv::Live, lay: &ab::CallLayout, ptr: u32, suse: &Vector<u32>, i: u32) u32 {
    let t = b.insts[i as usize];
    let rl = lay.ret;
    let rv = b.pool[(t.c + b.pool[t.b as usize]) as usize];
    if rl.kind != ab::L_REG || (rv & (VPARAM | VFLAG)) != 0 || b.insts[rv as usize].op != O_SLOTADDR {
        return 0;
    }
    // A 16-byte vector part: two loads of its halves.
    let mut most = rl.n as u32;
    for q in 0..rl.n as u32 {
        let pa = lay.parts[(rl.p0 + q) as usize];
        most += (pa.v && pa.size == 16) as u32;
    }
    let mut n: u32 = 0;
    while n < most && i + 1 + n < b.insts.len() as u32 {
        let u = b.insts[(i + 1 + n) as usize];
        if u.op != O_LOAD || u.a != rv || (u.aux & MEM_VOLATILE) != 0 || result_part(lay, ptr, u) == NONE {
            break;
        }
        if lv.pfold[(i + 1 + n) as usize] {
            return 0;
        }
        n += 1;
    }
    return ast::pick(suse[b.insts[rv as usize].a as usize] == n + 1, n, 0);
}

/// The part (0 ..) of call layout `lay`'s register result that load `u` reads whole (pointers `ptr`
/// bytes), or an 8-byte integer half of (`half_part`), else NONE.
pub(package) const fn result_part(lay: &ab::CallLayout, ptr: u32, u: Inst) u32 {
    let rl = lay.ret;
    let sz = type_bytes(u.ty, ptr);
    for q in 0..rl.n as u32 {
        let pa = lay.parts[(rl.p0 + q) as usize];
        if pa.off == u.c && !is_vec(u.ty) && !in_mem(u.ty) && (pa.v == is_v(u.ty) && pa.size as u32 == sz || !pa.v && !is_v(
            u.ty,
        ) && sz < pa.size as u32) {
            return q;
        }
    }
    return half_part(lay, ptr, rl, u.ty, u.c);
}

/// `half_part`'s marks of the low and the high 8 bytes of a 16-byte vector register part, the part's number
/// below.
pub(package) const HALF_LO: u32 = 0x40000000;
pub(package) const HALF_HI: u32 = 0x20000000;

/// The 16-byte vector register part of location `loc` of call layout `lay` (Microsoft x64's xmm0 of a
/// 128-bit integer) whose low (`q | HALF_LO`) or high (`q | HALF_HI`) 8 bytes the 8-byte integer access of
/// type `ty` at `off` is (pointers `ptr` bytes), else NONE: a `movq` and a byte shift move such a half.
pub(package) const fn half_part(lay: &ab::CallLayout, ptr: u32, loc: ab::ALoc, ty: u8, off: u32) u32 {
    if loc.n != 1 || !is_int(ty) || type_bytes(ty, ptr) != 8 || ty == T_I128 {
        return NONE;
    }
    for q in 0..loc.n as u32 {
        let pa = lay.parts[(loc.p0 + q) as usize];
        if pa.v && pa.size == 16 && (off == pa.off || off == pa.off + 8) {
            return q | ast::pick(off == pa.off, HALF_LO, HALF_HI);
        }
    }
    return NONE;
}

/// The part (0 ..) of register-passed argument `loc` (of call layout `lay`, pointers `ptr` bytes) that
/// store `u` of `b` writes whole, else NONE.
pub(package) const fn arg_part(b: &Body, lay: &ab::CallLayout, ptr: u32, loc: ab::ALoc, u: Inst) u32 {
    if (u.aux & MEM_VOLATILE) != 0 || (u.b & VFLAG) != 0 {
        return NONE;
    }
    let ty = b.type_of(u.b);
    for q in 0..loc.n as u32 {
        let pa = lay.parts[(loc.p0 + q) as usize];
        if pa.off == u.c && pa.size as u32 == type_bytes(ty, ptr) && pa.v == is_v(ty) && !in_mem(ty) {
            return q;
        }
    }
    return NONE;
}

/// Sentinel in `Core.salias`: the slot's bytes live in the caller's sret memory.
pub(package) const SLOT_RET: u32 = NONE - 1;

/// The register and slot state both register code generators keep per body, and the methods they share
/// over it.
pub(package) struct Core {
    pub(package) err: String, // the first refusal, empty when every body compiled
    pub(package) o: *mut ob::Obj,
    pub(package) ptr: u32,
    // ---- per body ----
    pub(package) bp: *const Body,
    pub(package) lv: lv::Live,
    pub(package) va: Vector<Va>,
    pub(package) owner: Vector<u32>, // per register number, the value index it holds, NONE
    /// Per register number, the parameter of a block after a loop that shares it with the loop's parameter
    /// (`lv::Live::share`): it holds the register on when the value that holds it now (the loop's
    /// parameter, or the step `def_step` defines in its register) is released. NONE else.
    pub(package) held: u64, // a bit per register whose `owner` is a value
    pub(package) lock: u64, // registers the current instruction reads or writes
    pub(package) tmps: u64, // registers the current instruction took as temporaries
    pub(package) fixed_busy: u64,
    pub(package) rstore: Vector<u32>, // per instruction, 1 + the result part a store moves into its register (`ret_stores`), else 0
    pub(package) pos: u32, // the layout position of the block being compiled
    pub(package) shared: Vector<u32>, // the values that share another's slot, which that one frees (`back_share`, `step_slot`)
    pub(package) dying: Vector<u32>, // values whose register frees after the current instruction
    pub(package) pheld: Vector<bool>, // per entry parameter, an aggregate whose memory the frame holds (`frame_escapes`)
    pub(package) ends: Vector<u32>, // values by the position their range ends at (CSR, `ends_at`)
    pub(package) ends_at: Vector<u32>,
    pub(package) spill_base: u32,
    pub(package) spill_top: u32,
    pub(package) free_slots: Vector<u64>, // size << 32 | offset of a released spill slot
    pub(package) tail_ok: bool,
    // A block that does not keep the register state (`lv::Live::continues`) and whose predecessors are all before it in
    // the layout starts with the registers its branches into it agree on (`join_in`): per block, its
    // predecessors' count when they are all before it (`jneed`, NONE), the snapshot of its branches'
    // registers (`jat`, into `jpool`: per register the instruction value it holds, NONE), the predecessors
    // that branched into it so far (`jcnt`, the last one `jlast`), and whether a stub branched into it
    // (`jbad`); `stubbing` while the late stubs are emitted.
    pub(package) jneed: Vector<u32>,
    jat: Vector<u32>,
    jmask: Vector<u64>,
    jclean: Vector<u64>,
    jpool: Vector<u32>,
    jcnt: Vector<u32>,
    jlast: Vector<u32>,
    jbad: Vector<bool>,
    pub(package) stubbing: bool,
    // Register segments (`lv::Live::segments`): per segment, its register (NOREG until a block or an edge
    // opens it, `SEG_DEAD`); per value with segments, its stack home (`H_SLOT` or `H_ARG`; `H_NONE`: none
    // yet) and that home's offset.
    pub(package) seg_reg: Vector<u8>,
    pub(package) sv_home: Vector<u8>,
    pub(package) sv_off: Vector<i32>,
    pub(package) sv_written: Vector<bool>,
    // Calls.
    pub(package) lay: ab::CallLayout,
    pub(package) self_lay: ab::CallLayout,
    pub(package) uses: Vector<Value>,
    // Shared generator state.
    pub(package) pkg: *const Package,
    pub(package) vregs: u32,
    pub(package) stepping: bool,
    pub(package) nuse: Vector<Value>,
    pub(package) nuse2: Vector<Value>,
    pub(package) clob: u64,
    pub(package) arrm: Vector<u64>,
    pub(package) pin: u64,
    pub(package) csr: u64,
    pub(package) rows: Vector<u64>,
    pub(package) rload: Vector<u32>,
    pub(package) rslot: Vector<bool>,
    pub(package) suse: Vector<u32>,
    pub(package) cur: u32,
    pub(package) btest_x: u32,
    pub(package) btest_cc: u32,
    pub(package) taken: Vector<u64>,
    pub(package) rarec: Vector<bool>,
    pub(package) cret: Vector<bool>,
    pub(package) tick: Vector<u8>,
    pub(package) tks: (u32, u32),
    pub(package) wparams: Vector<u32>,
    pub(package) want: Vector<u8>,
    pub(package) lconst: Vector<bool>,
    pub(package) vmem: Vector<bool>,
    pub(package) cpre: Vector<u32>,
    pub(package) cpos: Vector<u32>,
    pub(package) cond: Cond,
    pub(package) pend: Cond,
    pub(package) slot_off: Vector<u32>,
    pub(package) salias: Vector<u32>,
    pub(package) sahome: Vector<u64>,
    pub(package) into_store: u32,
    pub(package) ret_load: u32,
    pub(package) ist: u32,
    pub(package) ctmp: Vector<u64>,
    pub(package) max_align: u32,
    pub(package) sret_off: i64,
    pub(package) arrived: Vector<u32>,
    pub(package) arr_at: u32,
    pub(package) arr_blk: u32,
    pub(package) left: Vector<(u32, u8, u32)>,
    pub(package) canary: i64,
    pub(package) late_va: Vector<(u32, Va)>,
    pub(package) stubs_out: bool,
    pub(package) blk_at: Vector<u32>,
    pub(package) fix: Vector<u64>,
    pub(package) shrink: bool,
    pub(package) shrink_bad: bool,
    pub(package) no_shrink: bool,
    pub(package) eat: Vector<u32>,
    pub(package) efix: Vector<u64>,
    pub(package) erels: Vector<CRel>,
    pub(package) framing: bool,
    pub(package) fat: u32,
    pub(package) again: bool,
    pub(package) prot: bool,
    pub(package) opf: u8,
    pub(package) epi: Vector<u32>,
    pub(package) tails: Vector<u64>,
    pub(package) cimm: Vector<i64>,
    pub(package) cknown: Vector<bool>,
    pub(package) cren: Vector<bool>,
    pub(package) cmoved: Vector<bool>,
    pub(package) cclean: Vector<bool>,
    pub(package) tail_ret: u32,
    pub(package) rels: Vector<CRel>,
    pub(package) osym: Osyms,
    pub(package) itpl: Vector<str<'static>>,
    pub(package) lays: Vector<ab::CallLayout>,
    pub(package) lay_at: Vector<u32>,
    pub(package) nlay: usize,
    pub(package) mv: Vector<Mv>,
    pub(package) local: bool,
    pub(package) clean_z: Vector<u8>,
    pub(package) copy_k: u32,
    pub(package) cs: ob::CStrs,
    pub(package) csave: Vector<u8>,
    pub(package) csown: Vector<u32>,
    pub(package) crel_r: Vector<u8>,
    pub(package) crel_x: Vector<u32>,
    pub(package) crelay: Vector<bool>,
    pub(package) cother: Vector<u32>,
    pub(package) remat: Vector<u64>,
    pub(package) kcon: Vector<(u32, u32, u32)>,
    pub(package) kwords: Vector<u64>,
    pub(package) cg_verify: bool,
    pub(package) vscratch: cgv::Scratch,
    // Reused per-body scratch for `arg_relays`.
    pub(package) ar_us: Vector<Value>,
    pub(package) ar_stores: Vector<u32>,
    pub(package) ar_groups: Vector<u64>,
    pub(package) ar_gst: Vector<u64>,
    pub(package) ar_cov: Vector<u32>,
    pub(package) ar_uses: Vector<u32>,
}

extend Core {
    /// The state of a generator for package `pkg` writing `o`, with `nregs` register numbers.
    pub(package) fn new(pkg: &Package, o: &mut ob::Obj, nregs: u32) Core {
        let mut owner = Vector::<u32>::with_capacity(nregs as usize);
        for _ in 0..nregs {
            owner.push(NONE);
        }
        return Core {
            o: o,
            ptr: pkg.ptr_bytes,
            lv: lv::Live::new(),
            owner: owner,
            lay: ab::CallLayout::new(),
            self_lay: ab::CallLayout::new(),
            pkg: pkg,
            vregs: pkg.vec_regs,
            clob: ~0u64,
            btest_x: NONE,
            tks: tick_syms(pkg),
            cond: Cond { inst: NONE, cc: 0 },
            pend: Cond { inst: NONE, cc: 0 },
            into_store: NONE,
            ret_load: NONE,
            max_align: 16,
            sret_off: -1,
            arr_at: NONE,
            canary: -1,
            fat: NONE,
            tail_ret: NONE,
            osym: Osyms::new(),
            cs: ob::CStrs::new(),
            cg_verify: cgv::enabled(),
            vscratch: cgv::Scratch::new(),
        };
    }

    /// Rebind this pooled generator core to a new package and object, clearing all object-scoped state
    /// while retaining per-body scratch vector capacities.
    pub(package) fn rebind(self: &mut Self, pkg: &Package, o: &mut ob::Obj) {
        self.err.clear();
        self.o = o;
        self.pkg = pkg;
        self.ptr = pkg.ptr_bytes;
        self.bp = null;
        for i in 0..self.owner.len() {
            self.owner[i] = NONE;
        }
        self.held = 0;
        self.lock = 0;
        self.tmps = 0;
        self.fixed_busy = 0;
        self.pos = 0;
        self.spill_base = 0;
        self.spill_top = 0;
        self.free_slots.truncate(0);
        self.tail_ok = false;
        self.stubbing = false;
        self.vregs = pkg.vec_regs;
        self.stepping = false;
        self.clob = ~0u64;
        self.pin = 0;
        self.csr = 0;
        self.cur = 0;
        self.btest_x = NONE;
        self.btest_cc = 0;
        self.tks = tick_syms(pkg);
        self.cond = Cond { inst: NONE, cc: 0 };
        self.pend = Cond { inst: NONE, cc: 0 };
        self.into_store = NONE;
        self.ret_load = NONE;
        self.ist = 0;
        self.max_align = 16;
        self.sret_off = -1;
        self.arr_at = NONE;
        self.arr_blk = 0;
        self.canary = -1;
        self.stubs_out = false;
        self.shrink = false;
        self.shrink_bad = false;
        self.no_shrink = false;
        self.framing = false;
        self.fat = NONE;
        self.again = false;
        self.prot = false;
        self.opf = 0;
        self.tail_ret = NONE;
        self.osym.clear();
        self.nlay = 0;
        self.local = false;
        self.copy_k = 0;
        self.cs.clear();
        self.kcon.truncate(0);
        self.kwords.truncate(0);
        self.cg_verify = cgv::enabled();
    }

    /// Clear transient pointers and object symbol maps before returning this core to a pool.
    pub(package) fn unbind(self: &mut Self) {
        self.o = null;
        self.pkg = null;
        self.bp = null;
        self.osym.clear();
        self.cs.clear();
    }

    pub(package) const fn p(self: &Self) &'static Package {
        return pref(self.pkg);
    }

    // The home register of the parameter jump `t` passes `v` to (once), when the jump is no back edge, so
    // nothing reads that parameter's earlier value here (`def_step` takes the back edges): `v` defined
    // there needs no move. NOREG else.
    pub(package) const fn jump_reg(self: &Self, b: &Body, t: Inst, v: Value) u8 {
        let tg = b.edge_target(t.a);
        let mut h = self.lv.inner[self.lv.def_blk[v as usize] as usize];
        // Each step leaves one loop: at most one per block.
        for _ in 0..b.blocks.len() {
            if h == NONE {
                break;
            }
            if h == tg {
                return NOREG;
            }
            h = self.lv.parent[h as usize];
        }
        let tb = b.blocks[tg as usize];
        let mut r = NOREG;
        for k in 0..b.edge_nargs(t.a) {
            if b.edge_arg(t.a, k) != v {
                continue;
            }
            let pva = self.pva(b.insts.len() as u32 + tb.param_start + k);
            if r != NOREG || pva.home != H_FIXED {
                return NOREG;
            }
            r = pva.reg;
        }
        return ast::pick(r == NOREG || ((self.lock | self.tmps) & bit(r)) != 0, NOREG, r);
    }

    // Free value index `x`'s register and slot.
    pub(package) fn release(self: &mut Self, x: u32) {
        let va = self.va[x as usize];
        // The plan's register stays a home to its block's end (`lv::Live::bmask`), but one no other value
        // of the plan takes there (`lv::Live::solo`): a temporary may then.
        if va.reg != NOREG && self.owner[va.reg as usize] == x {
            self.set_owner(va.reg, NONE);
            if va.home == H_FIXED && self.lv.seg_val(x) && self.lv.releases_reg(self.b(), self.pos, self.cur, x, va.reg) {
                self.fixed_busy &= ~(1u64 << va.reg as u64);
            }
        }
        if va.home == H_SLOT && !self.is_shared(x) {
            let n = if in_mem(self.xty(x)) {
                type_bytes(self.xty(x), self.ptr)
            } else {
                8
            };
            self.free_slots.push(n as u64 << 32 | (va.off as u32) as u64);
        }
        // A segment's value that ends in the segment's register: its stack home too.
        if va.home == H_FIXED && self.lv.seg_val(x) && self.sv_home[x as usize] == H_SLOT {
            let n = type_bytes(self.xty(x), self.ptr).max(8);
            self.free_slots.push(n as u64 << 32 | (self.sv_off[x as usize] as u32) as u64);
            self.sv_home[x as usize] = H_NONE;
        }
        let w = self.va.index_mut(x as usize);
        w.reg = NOREG;
        w.home = H_NONE;
        w.dirty = false;
    }

    // `same_moves` one way: each move of edge `e` is one of edge `o`'s.
    pub(package) const fn moves_within(self: &Self, e: u32, o: u32) bool {
        // An edge into a segment loads its value on that edge alone.
        if self.seg_enters(e) || self.seg_enters(o) {
            return false;
        }
        let b = self.b();
        let ni = b.insts.len() as u32;
        let tb = b.blocks[b.edge_target(e) as usize];
        let ob = b.blocks[b.edge_target(o) as usize];
        for q in 0..b.edge_nargs(e) {
            let px = ni + tb.param_start + q;
            let a = b.edge_arg(e, q);
            let ax = self.vx(a);
            let pva = self.pva(px);
            if ax == px && !self.seg_moved(px) || ax != px && pva.home == H_FIXED && self.va[ax as usize].reg == pva.reg {
                continue;
            }
            if pva.home != H_FIXED || ax == px {
                return false;
            }
            let mut found = false;
            for j in 0..b.edge_nargs(o) {
                let oy = self.pva(ni + ob.param_start + j);
                found = found || b.edge_arg(o, j) == a && oy.home == H_FIXED && oy.reg == pva.reg;
            }
            let y = self.owner[pva.reg as usize];
            let mine = y == NONE || y == px || self.lv.end[y as usize] <= self.pos;
            if !found || !mine {
                return false;
            }
        }
        return true;
    }

    // A stack slot of `size` bytes aligned to `al` (memory values and spills); its sp offset.
    pub(package) const fn slot_alloc(self: &mut Self, size0: u32, al0: u32) u32 {
        let size = ast::pick(size0 < 8, 8u32, size0);
        let al = ast::pick(al0 < 8, 8u32, al0);
        for k in 0..self.free_slots.len() {
            let e = self.free_slots[k];
            if (e >> 32) as u32 == size && e as u32 % al == 0 {
                let _ = self.free_slots.swap_remove(k);
                return e as u32;
            }
        }
        let at = self.spill_base + self.spill_top + al - 1 & ~(al - 1);
        self.spill_top = at + size - self.spill_base;
        return at;
    }

    // Whether call `t` (its layout in `lay`) reads vector `u` only as arguments it passes whole in one
    // register (`whole_vreg`), not in memory.
    pub(package) const fn whole_arg(self: &Self, t: Inst, u: Value) bool {
        let b = self.b();
        if !is_vec(self.vt(u)) || t.op == O_CALLIND && t.a == u {
            return false;
        }
        let np = b.pool[t.b as usize];
        let nops = np + ((b.pool[t.b as usize + 2] & AGG) != 0) as u32;
        let mut any = false;
        for k in 0..nops {
            if b.pool[(t.c + k) as usize] != u {
                continue;
            }
            if k == np || (b.pool[(t.b + 3 + k) as usize] & AGG) != 0 || !self.lay.whole_vreg(
                self.lay.locs[k as usize],
                self.vt(u),
            ) {
                return false;
            }
            any = true;
        }
        return any;
    }

    // `ends`: the values grouped by the position their range ends at.
    pub(package) fn bucket_ends(self: &mut Self) {
        let np = self.lv.order.len();
        fill(&mut self.ends_at, np + 1, 0);
        for x in 0..self.lv.end.len() {
            if self.lv.def_blk[x] != NONE && self.lv.pos[self.lv.def_blk[x] as usize] != NONE {
                self.ends_at[self.lv.end[x] as usize + 1] += 1;
            }
        }
        for q in 0..np {
            self.ends_at[q + 1] += self.ends_at[q];
        }
        fill(&mut self.ends, self.ends_at[np] as usize, 0);
        let mut fillp = Vector::<u32>::with_capacity(np + 1);
        fillp.extend_copy(&self.ends_at);
        for x in 0..self.lv.end.len() {
            if self.lv.def_blk[x] != NONE && self.lv.pos[self.lv.def_blk[x] as usize] != NONE {
                let e = self.lv.end[x] as usize;
                self.ends[fillp[e] as usize] = x as u32;
                fillp[e] += 1;
            }
        }
    }

    // Whether copy or fill `t`, instruction `i`, calls its C routine (no constant size it does inline) right
    // before the body returns nothing: a sibling call where `mem_tail` holds, which `shrinkable` reads before
    // `tail_ok` is known (when it fails, the warm code calls, and the body is compiled again unshrunk).
    pub(package) const fn mem_tail_shape(self: &Self, i: u32, t: Inst) bool {
        let b = self.b();
        if t.op != O_MEMCPY && t.op != O_MEMSET || b.pool[b.sig as usize + 2] != T_NONE as u32 {
            return false;
        }
        let mut n: u64 = 0;
        if self.const_of(t.c, &mut n) && n <= MEM_INLINE {
            return false;
        }
        let bk = b.blocks[self.lv.def_blk[i as usize] as usize];
        let r = b.insts[i as usize + 1];
        return i + 2 == bk.start + bk.len && r.op == O_RET && r.a == VNONE;
    }

    // Whether call `t`, instruction `i`, is right before the return of its result (or of nothing, for a call
    // of no result), not into memory: a sibling call's shape, which `shrinkable` reads with `tail_ok` (when
    // the call is no sibling call all the same, the warm code calls, and the body is compiled again
    // unshrunk).
    pub(package) const fn call_tail_shape(self: &Self, i: u32, t: Inst) bool {
        let b = self.b();
        if t.op != O_CALL && t.op != O_CALLIND {
            return false;
        }
        let bk = b.blocks[self.lv.def_blk[i as usize] as usize];
        if i + 2 != bk.start + bk.len {
            return false;
        }
        let r = b.insts[i as usize + 1];
        return r.op == O_RET && (r.a == i && t.ty != T_NONE || r.a == VNONE && t.ty == T_NONE) && (b.pool[t.b as usize + 2] & AGG) == 0;
    }

    /// Whether edge `e` of the current block's terminator runs less often than its other edge `o`: its
    /// target is a rare block and `o`'s is not, or it leaves the block's innermost loop and `o` stays in
    /// it. Such an edge's moves go on its own path, and the branch taken is `o`'s.
    pub(package) const fn colder(self: &Self, e: u32, o: u32) bool {
        let b = self.b();
        let te = b.edge_target(e);
        let to = b.edge_target(o);
        if self.lv.rare[te as usize] != self.lv.rare[to as usize] {
            return self.lv.rare[te as usize];
        }
        let h = self.lv.inner[self.lv.order[self.pos as usize] as usize];
        return h != NONE && self.lv.in_loop(h, to) && !self.lv.in_loop(h, te);
    }

    // Whether every return of the body takes the result from a run of part stores (`rstore`): then nothing
    // reads the result's memory, which needs no slot.
    pub(package) const fn ret_moved(self: &Self) bool {
        let b = self.b();
        let mut any = false;
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            let end = bk.start + bk.len - 1;
            if bk.len == 0 || b.insts[end as usize].op != O_RET {
                continue;
            }
            if end == bk.start || self.rstore[end as usize - 1] == 0 {
                return false;
            }
            any = true;
        }
        return any;
    }

    // Whether an argument of edge `e` is not in its parameter's home yet (the homes chosen), or the edge
    // enters a segment (`seg_enters`).
    pub(package) const fn moves_needed(self: &Self, e: u32) bool {
        if self.seg_enters(e) {
            return true;
        }
        let b = self.b();
        let tb = b.blocks[b.edge_target(e) as usize];
        let ni = b.insts.len() as u32;
        for q in 0..b.edge_nargs(e) {
            let px = ni + tb.param_start + q;
            let ax = self.vx(b.edge_arg(e, q));
            let pva = self.pva(px);
            if ax != px && !(pva.home == H_FIXED && self.va[ax as usize].reg == pva.reg) || ax == px && self.seg_moved(
                px,
            ) {
                return true;
            }
        }
        return false;
    }

    // Whether instruction `j` emits no flag-modifying machine code (and therefore leaves CPU flags untouched).
    pub(package) const fn zero_emit(self: &Self, j: u32) bool {
        let jj = j as usize;
        return !self.lv.seg_val(j) && (self.va[jj].home == H_REMAT || self.lv.pfold[jj] || self.lv.seen(j) != j);
    }

    // Whether the next emitting instruction of the block after `i` is a branch or a select on value `v`.
    pub(package) const fn next_reads(self: &Self, i: u32, v: Value) bool {
        let b = self.b();
        let k = self.lv.def_blk[i as usize];
        let bk = b.blocks[k as usize];
        let end = bk.start + bk.len;
        let mut j = i + 1;
        while j < end && self.zero_emit(j) {
            j += 1;
        }
        if j >= end {
            return false;
        }
        let n = b.insts[j as usize];
        return (n.op == O_BR || n.op == O_SELECT) && self.vx(n.a) == self.vx(v);
    }

    // Move trailing empty blocks and debug rows from `old_at` back to `new_at` after eliding a fallthrough jump.
    pub(package) fn shift_tail(self: &mut Self, q: u32, old_at: u32, new_at: u32) {
        let mut j = q;
        while j > 0 {
            j -= 1;
            let bk = self.lv.order[j as usize] as usize;
            if self.blk_at[bk] != old_at {
                break;
            }
            self.blk_at[bk] = new_at;
        }
        let n = self.rows.len();
        if n != 0 && self.rows[n - 1] >> 32 == old_at as u64 {
            let loc = self.rows[n - 1] & 0xFFFFFFFF;
            if n >= 2 && self.rows[n - 2] >> 32 == new_at as u64 {
                self.rows[n - 2] = new_at as u64 << 32 | loc;
                let _ = self.rows.pop();
            } else {
                self.rows[n - 1] = new_at as u64 << 32 | loc;
            }
        }
    }

    // Whether every late edge's target lies before layout position `q` (`lv::Live::late`).
    pub(package) const fn late_ready(self: &Self, q: u32) bool {
        let b = self.b();
        for j in 0..self.lv.late.len() {
            if self.lv.pos[b.edge_target(self.lv.late[j] as u32) as usize] >= q {
                return false;
            }
        }
        return true;
    }

    // Whether copy or fill `t`, instruction `i`, calls its C routine as a sibling call (`tail_ok`): of that
    // shape (`mem_tail_shape`), neither address may point into this frame (`frame_based`). Its return
    // is not emitted (`tail_ret`).
    pub(package) fn mem_tail(self: &Self, i: u32, t: Inst) bool {
        let b = self.b();
        return self.tail_ok && self.mem_tail_shape(i, t) && !frame_based(b, &self.pheld, t.a, FRAME_DEPTH) && (t.op == O_MEMSET || !frame_based(
            b,
            &self.pheld,
            t.b,
            FRAME_DEPTH,
        ));
    }

    // Register `r` holds value `x` from now on (NONE: no value).
    pub(package) const fn set_owner(self: &mut Self, r: u8, x: u32) {
        if self.cg_verify && x != NONE {
            let old = self.owner[r as usize];
            assert(
                old == NONE || old == x || old as usize >= self.va.len() || self.va[old as usize].home == H_FIXED || self.va[old as usize].reg != r,
                "place: register owner overwritten while prior non-fixed value still references it",
            );
        }
        self.owner[r as usize] = x;
        if x == NONE {
            self.held &= ~bit(r);
        } else {
            self.held |= bit(r);
        }
    }

    // Bind register `r` to value index `x` as its newest copy.
    pub(package) fn bind(self: &mut Self, x: u32, r: u8) {
        self.set_owner(r, x);
        self.lock |= bit(r);
        let va = self.va.index_mut(x as usize);
        va.reg = r;
        va.dirty = va.home != H_FIXED;
        va.clean = false;
    }

    // Whether value index `x` shares another value's slot, which that one frees (`back_share`,
    // `step_slot`).
    pub(package) const fn is_shared(self: &Self, x: u32) bool {
        for k in 0..self.shared.len() {
            if self.shared[k] == x {
                return true;
            }
        }
        return false;
    }

    // Whether value index `x` has its last use in the current instruction.
    pub(package) const fn dies(self: &Self, x: u32) bool {
        for k in 0..self.dying.len() {
            if self.dying[k] == x {
                return true;
            }
        }
        return false;
    }

    // Whether the current instruction reads value `x`.
    pub(package) const fn read_now(self: &Self, x: u32) bool {
        let us = self.lv.uses_of(self.cur);
        for k in 0..us.len() {
            if self.vx(us[k]) == x {
                return true;
            }
        }
        return false;
    }

    // The value whose low bits value `v` is: the source of a folded truncation (`lv::FOLD_TRUNC`), else `v`.
    pub(package) const fn narrow_src(self: &Self, v: Value) Value {
        return if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && self.lv.pfold[v as usize] && self.b().insts[v as usize].op == O_TRUNC {
            self.b().insts[v as usize].a
        } else {
            v
        };
    }

    // One use of value index `x` done: it frees after the current instruction when that was its last.
    pub(package) fn use_once(self: &mut Self, x: u32) {
        self.lv.uses[x as usize] -= 1;
        if self.lv.uses[x as usize] == 0 && self.lv.end[x as usize] == self.pos {
            self.dying.push(x);
        }
    }

    // The memory value instruction `i` defines: a slot; its sp offset.
    pub(package) fn mdef(self: &mut Self, i: u32) i64 {
        let x = self.vx(i);
        let t = self.xty(x);
        let off = self.slot_alloc(type_bytes(t, self.ptr), 16);
        self.va.index_mut(x as usize).home = H_SLOT;
        self.va.index_mut(x as usize).off = off as i32;
        return off;
    }

    // Whether memory value `i`, a load of the stack bytes at sp offset `off`, takes those bytes as its home
    // (no copy): its range ends in its block and no instruction up to its last read there writes memory but
    // into another slot, or as that last read, a call (the span of the slot it loads reaches that read, `lv::Live::place_slots`, so no
    // slot that shares its bytes is written while it lives). Bound when so.
    pub(package) fn load_in_place(self: &mut Self, i: u32, off: i64) bool {
        let b = self.b();
        let k = self.lv.def_blk[i as usize];
        if !lv::wide_vec(b.insts[i as usize].ty) || k == NONE || self.lv.pos[k as usize] == NONE || self.lv.end[i as usize] != self.lv.pos[k as usize] {
            return false;
        }
        let ta = b.insts[i as usize].a;
        let s = ast::pick(
            (ta & (VPARAM | VFLAG)) == 0 && b.insts[ta as usize].op == O_SLOTADDR,
            b.insts[ta as usize].a,
            NONE,
        );
        let bk = b.blocks[k as usize];
        for j in i + 1..bk.start + bk.len {
            let t = b.insts[j as usize];
            let other = (t.op == O_STORE || t.op == O_MEMSET || t.op == O_MEMCPY) && s != NONE && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_SLOTADDR && b.insts[t.a as usize].a != s;
            // A call that is the last read takes its arguments before it runs.
            let last_arg = (t.op == O_CALL || t.op == O_CALLIND) && !self.lv.reads_after(b, k, j, i);
            if lv::writes_mem(t) && !other && !last_arg && self.lv.reads_after(b, k, j - 1, i) {
                return false;
            }
        }
        let x = self.vx(i);
        self.va.index_mut(x as usize).home = H_SLOT;
        self.va.index_mut(x as usize).off = off as i32;
        self.shared.push(x);
        return true;
    }

    // Whether memory value index `x` (value `v`), an argument call `i` passes by reference, may pass its own
    // bytes rather than a copy: the call is its last use and reads it once, and the bytes are its alone (no
    // other value's, `is_shared`) or a slot it was loaded from in place (`load_in_place`, sp offsets
    // `slot_off`) whose last access is the call (`lv::Live::slot_end`), so what the callee writes there
    // nothing reads.
    pub(package) const fn lends_home(self: &Self, x: u32, v: Value, i: u32, slot_off: &Vector<u32>) bool {
        let va = self.va[x as usize];
        if va.home != H_SLOT || !self.dies(x) {
            return false;
        }
        if self.is_shared(x) {
            let b = self.b();
            if x as usize >= b.insts.len() || b.insts[x as usize].op != O_LOAD || b.insts[x as usize].c != 0 {
                return false;
            }
            let a = b.insts[x as usize].a;
            if (a & (VPARAM | VFLAG)) != 0 || b.insts[a as usize].op != O_SLOTADDR {
                return false;
            }
            let s = b.insts[a as usize].a as usize;
            if s >= self.lv.slot_end.len() || self.lv.slot_end[s] != i || slot_off[s] as i32 != va.off {
                return false;
            }
        }
        let us = self.lv.uses_of(i);
        let mut n: u32 = 0;
        for k in 0..us.len() {
            n += (us[k] == v) as u32;
        }
        return n == 1;
    }

    // The slot of `b` whose bytes are always those of entry parameter `x`, a memory value whose home holds it
    // for the whole call (`H_REF`, `H_ARG`): every write of the slot is a whole store of `x` at its start,
    // of its size, and every other use of its address a load, which may read `x`'s home in its place; the
    // stores then copy nothing. NONE for none.
    pub(package) fn slot_alias(self: &Self, x: u32) u32 {
        let b = self.b();
        let ni = b.insts.len() as u32;
        let v = VPARAM | x - ni;
        let n = type_bytes(self.xty(x), self.ptr);
        let mut us = Vector::<Value>::new();
        let mut s = NONE;
        for j in 0..ni {
            let t = b.insts[j as usize];
            if t.op == O_STORE && t.b == v && t.a != v && t.c == 0 && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_SLOTADDR {
                let a = b.insts[t.a as usize].a;
                if s != NONE && s != a {
                    return NONE;
                }
                s = a;
            }
        }
        if s == NONE || b.slots[s as usize].size != n {
            return NONE;
        }
        for j in 0..ni {
            let t = b.insts[j as usize];
            lver::uses_edges(b, t, &mut us);
            for u in 0..us.len() {
                let a = us[u];
                if a == VNONE || (a & (VPARAM | VFLAG)) != 0 || b.insts[a as usize].op != O_SLOTADDR || b.insts[a as usize].a != s {
                    continue;
                }
                if !(t.op == O_LOAD && t.a == a || t.op == O_STORE && t.a == a && t.b == v && t.c == 0) {
                    return NONE;
                }
            }
        }
        return s;
    }

    // The slot of `b` that a memory result goes through, and the load of it the returns read, when the
    // slot's bytes may be the caller's result memory itself: every return returns that one whole load of
    // the slot's start, which nothing else reads, and every other use of the slot's address is a store into
    // it. (NONE, NONE) for none.
    pub(package) fn result_slot(self: &Self) (u32, u32) {
        let b = self.b();
        let ni = b.insts.len() as u32;
        let mut l = NONE;
        for j in 0..ni {
            let t = b.insts[j as usize];
            if t.op != O_RET {
                continue;
            }
            if t.a == VNONE || (t.a & (VPARAM | VFLAG)) != 0 || l != NONE && l != t.a {
                return (NONE, NONE);
            }
            l = t.a;
        }
        if l == NONE {
            return (NONE, NONE);
        }
        let d = b.insts[l as usize];
        if d.op != O_LOAD || d.c != 0 || (d.a & (VPARAM | VFLAG)) != 0 || b.insts[d.a as usize].op != O_SLOTADDR {
            return (NONE, NONE);
        }
        let s = b.insts[d.a as usize].a;
        if b.slots[s as usize].size != type_bytes(d.ty, self.ptr) {
            return (NONE, NONE);
        }
        let mut us = Vector::<Value>::new();
        for j in 0..ni {
            let t = b.insts[j as usize];
            lver::uses_edges(b, t, &mut us);
            for u in 0..us.len() {
                let a = us[u];
                if a == l && t.op != O_RET {
                    return (NONE, NONE);
                }
                if a == VNONE || (a & (VPARAM | VFLAG)) != 0 || b.insts[a as usize].op != O_SLOTADDR || b.insts[a as usize].a != s {
                    continue;
                }
                if !(j == l || t.op == O_STORE && t.a == a && t.b != a) {
                    return (NONE, NONE);
                }
            }
        }
        return (s, l);
    }

    // The store call `i`'s result in memory goes to, and its slot, when the result memory may be that slot
    // in place of a slot of its own: the result's one use is a whole store into the slot's start, of the
    // slot's size, after it but for slot addresses (`into_store`), which then writes nothing (the slot's
    // span begins at the call, `lv::Live::place_slots`). (NONE, NONE) for none.
    pub(package) fn result_into(self: &Self, i: u32) (u32, u32) {
        let b = self.b();
        let ni = b.insts.len() as u32;
        let j = lv::into_store(b, i);
        if j == NONE {
            return (NONE, NONE);
        }
        let t = b.insts[j as usize];
        let s = b.insts[t.a as usize].a;
        if b.slots[s as usize].size != type_bytes(b.insts[i as usize].ty, self.ptr) {
            return (NONE, NONE);
        }
        let mut us = Vector::<Value>::new();
        for q in 0..ni {
            lver::uses_edges(b, b.insts[q as usize], &mut us);
            for u in 0..us.len() {
                if us[u] == i && q != j {
                    return (NONE, NONE);
                }
            }
        }
        return (j, s);
    }

    // Whether entry parameter `x`, a memory value the caller passes by reference, is only the value of
    // whole stores (a wide vector's split, `lir::wide`): it may then stay in the caller's memory (`H_REF`),
    // which only those stores read.
    pub(package) fn stored_only(self: &Self, x: u32) bool {
        let b = self.b();
        let ni = b.insts.len() as u32;
        let v = VPARAM | x - ni;
        let mut us = Vector::<Value>::new();
        for j in 0..ni {
            let t = b.insts[j as usize];
            lver::uses_edges(b, t, &mut us);
            for u in 0..us.len() {
                if us[u] == v && (t.op != O_STORE || t.b != v || t.a == v) {
                    return false;
                }
            }
        }
        return true;
    }

    pub(package) fn refuse(self: &mut Self, why: str) bool {
        if self.err.len() == 0 {
            self.err.push_str(why);
        }
        return false;
    }

    pub(package) fn clear_non_fixed(self: &mut Self, q: u32, k: u32) {
        let mut m = self.held;
        while m != 0 {
            let r = m.trailing_zeros() as u8;
            m &= m - 1;
            let x = self.owner[r as usize];
            if self.va[x as usize].home != H_FIXED {
                self.va.index_mut(x as usize).reg = NOREG;
                self.va.index_mut(x as usize).dirty = false;
                self.set_owner(r, NONE);
            }
        }
        self.join_in(q, k);
    }

    pub(package) fn save_late_va(self: &mut Self, k: u32) {
        let b = self.b();
        for j in 0..self.lv.late.len() {
            if b.edge_target(self.lv.late[j] as u32) == k {
                let bk = b.blocks[k as usize];
                for p in bk.param_start..bk.param_start + bk.param_len as u32 {
                    let x = b.insts.len() as u32 + p;
                    self.late_va.push((x, self.va[x as usize]));
                }
                break;
            }
        }
    }

    pub(package) fn release_ends(self: &mut Self, q: u32) {
        for j in self.ends_at[q as usize]..self.ends_at[q as usize + 1] {
            let x = self.ends[j as usize];
            let va = self.va[x as usize];
            if va.reg != NOREG || va.home == H_SLOT || va.home == H_FIXED {
                self.release(x);
            }
        }
    }

    pub(package) fn release_dying(self: &mut Self) {
        self.lock = 0;
        self.tmps = 0;
        for k in 0..self.dying.len() {
            self.release(self.dying[k]);
        }
        self.dying.truncate(0);
    }

    // The type of value index `x`.
    pub(package) const fn xty(self: &Self, x: u32) u8 {
        // A value a zero extension is a view of is stored with the zeros above its bits (`lv::Live::wide`).
        return ast::pick(self.lv.wide_at(x), T_I64, lv::xty(self.b(), x));
    }

    // The body being compiled and the object: both outlive the generator's borrows.
    pub(package) const fn b(self: &Self) &'static Body {
        return bref(self.bp);
    }

    pub(package) const fn obj(self: &Self) &'static mut ob::Obj {
        return oref(self.o);
    }

    // Whether `v` is an integer constant; its bits in `out`.
    pub(package) const fn const_of(self: &Self, v: Value, out: &mut u64) bool {
        return lv::const_of(self.b(), v, out);
    }

    // Whether value `x` is used after the current instruction.
    pub(package) const fn live_on(self: &Self, x: u32) bool {
        return self.lv.uses[x as usize] != 0 || self.lv.end[x as usize] > self.pos;
    }

    // Whether value `x` is live into any outgoing edge of the current block.
    pub(package) fn live_out_any(self: &mut Self, x: u32) bool {
        let pos = self.pos;
        if self.lv.end[x as usize] <= pos {
            return false;
        }
        let b = self.b();
        let k = self.lv.order[pos as usize];
        let bk = b.blocks[k as usize];
        let t = b.insts[(bk.start + bk.len - 1) as usize];
        for e in 0..edge_count(t) {
            let sp = self.lv.pos[b.edge_target(edge_of(b, t, e)) as usize];
            if sp != NONE && self.lv.live_in_pos(x, sp) {
                return true;
            }
        }
        return false;
    }

    // The type of value `v`.
    pub(package) const fn vt(self: &Self, v: Value) u8 {
        return self.b().type_of(v);
    }

    // The value index of `v`.
    pub(package) const fn vx(self: &Self, v: Value) u32 {
        return self.lv.vix(self.b(), v);
    }

    // Whether `v` is a view (`lv::FOLD_VIEW`) of a wider value: its register's bits above `v`'s are that
    // value's, which no reader of `v` may write.
    pub(package) const fn narrow(self: &Self, v: Value) bool {
        let r = self.lv.seen(v);
        return r != v && type_bits(self.vt(v), self.ptr) < type_bits(self.vt(r), self.ptr);
    }

    pub(package) fn data(self: &mut Self, p: &Package, s: u32, local: bool, coff: bool, abs64: u8) bool {
        let ps = p.syms[s as usize];
        let d = p.data[ps.def as usize];
        let tls = ps.kind == SK_TLS;
        let mut zero = d.nrelocs == 0;
        for j in 0..d.nbytes {
            zero = zero && p.bytes[(d.bytes + j) as usize] == 0;
        }
        // COFF has no zero-filled thread-local section: `.tls$` holds every byte.
        zero = zero && !(tls && coff);
        let sec = if ps.sect != NONE {
            // Its own section: every byte written.
            self.obj().named(p.spell(ps.sect), false)
        } else if tls && zero {
            ob::S_TBSS
        } else if tls {
            ob::S_TDATA
        } else if zero && !d.readonly {
            ob::S_BSS
        } else if d.readonly && d.nrelocs == 0 {
            ob::S_RODATA
        } else if d.readonly {
            ob::S_RELRO
        } else {
            ob::S_DATA
        };
        let o = self.obj();
        let k = o.sym(p.spell(ps.name));
        let mut fl = if local {
            ob::copy_flags(p.split)
        } else if ps.linkage == SL_GLOBAL {
            ob::SF_GLOBAL
        } else {
            0
        };
        if tls {
            fl |= ob::SF_TLS;
        }
        if ps.used && !ps.no_retain {
            fl |= ob::SF_USED;
        }
        if ps.temp && !local && ps.linkage != SL_GLOBAL {
            fl |= ob::SF_TEMP;
        }
        if sec == ob::NOSEC {
            self.err = String::from_str("too many sections");
            return false;
        }
        let at = o.define(k, sec, d.align_log2, d.size, fl);
        if sec == ob::S_BSS || sec == ob::S_TBSS {
            return true;
        }
        let bs = p.data_bytes(&d);
        o.put(sec, bs[0..bs.len()]);
        o.pad_to(sec, at + d.size as u64);
        for j in 0..d.nrelocs {
            let r = p.relocs[(d.relocs + j) as usize];
            let ks = o.sym(p.spell(p.syms[r.sym as usize].name));
            o.reloc(sec, abs64, (at + r.offset as u64) as u32, ks, r.addend);
        }
        return true;
    }

    pub(package) const fn stores(self: &Self, r: u8) bool {
        let x = self.owner[r as usize];
        return x != NONE && self.va[x as usize].home != H_FIXED && self.va[x as usize].dirty && (self.live_on(x) || self.read_now(
            x,
        ));
    }

    pub(package) const fn cheapest(self: &Self, set: u64) u8 {
        let mut best = NOREG;
        let mut score: u64 = 0;
        let mut left = set;
        while left != 0 {
            let r = left.trailing_zeros() as u8;
            left &= left - 1;
            let x = self.owner[r as usize];
            let cost = (!self.stores(r)) as u64 << 32 | self.lv.next[x as usize] as u64;
            if best == NOREG || cost > score {
                best = r;
                score = cost;
            }
        }
        return best;
    }

    pub(package) const fn homed(self: &Self, x: u32) bool {
        return self.lv.seg_val(x) && self.lv.seg_of(x, self.pos) != NONE;
    }

    pub(package) const fn xval(self: &Self, x: u32) Value {
        return self.lv.val_of(self.b(), x);
    }

    pub(package) const fn early(self: &Self, cur: u32, x: u32, r: u8) bool {
        let o = self.owner[r as usize];
        if o != NONE && o != x && (self.va[o as usize].home != H_FIXED || self.lv.uses[o as usize] != 0) {
            if !self.lv.seg_val(o) {
                return false;
            }
            let l = self.lv.read_last(o, self.pos);
            if l != NONE && l > cur {
                return false;
            }
        }
        if self.lv.wcount.len() > x as usize && self.lv.wcount[x as usize] != self.lv.wcount[cur as usize + 1] {
            return false;
        }
        let b = self.b();
        for j in cur..x {
            if j > cur {
                let op = b.insts[j as usize].op;
                if self.cret[j as usize] || op == O_CALL || op == O_CALLIND || op == O_ASM || op == O_MEMCPY || op == O_MEMSET {
                    return false;
                }
            }
            if !self.lv.seg_val(j) {
                continue;
            }
            let s = self.lv.seg_of(j, self.pos);
            if s != NONE && self.seg_reg[s as usize] == r {
                return false;
            }
        }
        return true;
    }

    pub(package) const fn parts_moved(
        self: &Self,
        v: Value,
        loc: ab::ALoc,
        late: &Vector<u32>,
        v0: u8,
        frame_based: bool,
    ) bool {
        let x = self.vx(v);
        if loc.kind != ab::L_REG || self.va[x as usize].reg == NOREG || self.va[x as usize].reg >= v0 || frame_based {
            return false;
        }
        for q in 0..late.len() {
            if late[q] == x {
                return false;
            }
        }
        for q in 0..loc.n as u32 {
            let n = self.lay.parts[(loc.p0 + q) as usize].size as u32;
            let ok = if self.lay.parts[(loc.p0 + q) as usize].v {
                n == 4 || n == 8 || n == 16
            } else {
                n == 1 || n == 2 || n == 4 || n == 8
            };
            if !ok {
                return false;
            }
        }
        return true;
    }

    pub(package) const fn homes_free(self: &Self, e: u32, o: u32, within: bool, sp: u8, fp: u8) bool {
        let b = self.b();
        let spos = self.lv.pos[b.edge_target(o) as usize];
        let kept = spos == self.pos + 1 && self.lv.continues(b, spos);
        let fwd = self.lv.pos[b.edge_target(e) as usize] > self.pos;
        let tb = b.blocks[b.edge_target(e) as usize];
        let ni = b.insts.len() as u32;
        for q in 0..b.edge_nargs(e) {
            let px = ni + tb.param_start + q;
            let ax = self.vx(b.edge_arg(e, q));
            let pva = self.pva(px);
            if ax == px && !self.seg_moved(px) || ax != px && pva.home == H_FIXED && self.va[ax as usize].reg == pva.reg {
                continue;
            }
            if pva.home != H_FIXED {
                return false;
            }
            let r = pva.reg;
            if (self.held & bit(r)) != 0 {
                let y = self.owner[r as usize];
                if !(fwd && y == px) && (self.lv.end[y as usize] > self.pos || spos <= self.pos && self.lv.end[y as usize] >= self.pos) && (kept || self.va[y as usize].home == H_FIXED) {
                    return false;
                }
            }
            for j in 0..b.edge_nargs(o) {
                let l = loc_of(&self.va, self.vx(b.edge_arg(o, j)), sp, fp);
                if !within && l.kind == LC_REG && l.reg == r {
                    return false;
                }
            }
        }
        return true;
    }

    pub(package) fn forget_regs(self: &mut Self, mut m: u64) {
        while m != 0 {
            let r = m.trailing_zeros() as u8;
            m &= m - 1;
            let x = self.owner[r as usize];
            if self.va[x as usize].home == H_FIXED {
                continue;
            }
            self.va.index_mut(x as usize).reg = NOREG;
            self.va.index_mut(x as usize).dirty = false;
            self.set_owner(r, NONE);
        }
    }

    pub(package) const fn part_store(self: &Self, t: Inst, pv: Value, span_and_half: bool) u32 {
        if t.op != O_STORE || t.a != pv || t.b == pv || (t.aux & MEM_VOLATILE) != 0 {
            return NONE;
        }
        let ty = self.vt(t.b);
        let rl = self.self_lay.ret;
        if span_and_half {
            let sp = span_part(&self.self_lay, self.ptr, rl, ty, t.c);
            if sp != NONE {
                return sp;
            }
        }
        let sz = type_bytes(ty, self.ptr);
        for q in 0..rl.n as u32 {
            let pa = self.self_lay.parts[(rl.p0 + q) as usize];
            if pa.off == t.c && !in_mem(ty) && (pa.v == is_v(ty) && pa.size as u32 == sz || !pa.v && !is_v(ty) && sz < pa.size as u32) {
                return q;
            }
        }
        if span_and_half {
            return half_part(&self.self_lay, self.ptr, rl, ty, t.c);
        }
        return NONE;
    }

    pub(package) fn ret_stores(self: &mut Self, span_and_half: bool) bool {
        let b = self.b();
        let ni = b.insts.len();
        fill(&mut self.rstore, ni, 0);
        let rt = b.pool[b.sig as usize + 2];
        if self.self_lay.ret.kind != ab::L_REG || (rt & AGG) == 0 {
            return false;
        }
        let pv = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            let end = bk.start + bk.len - 1;
            let mut run = end;
            if b.insts[end as usize].op == O_RET {
                while run > bk.start && self.part_store(b.insts[run as usize - 1], pv, span_and_half) != NONE {
                    run -= 1;
                }
            }
            for i in bk.start..end + 1 {
                let t = b.insts[i as usize];
                lv::each_use(b, t, &mut self.uses);
                let mut reads = false;
                for q in 0..self.uses.len() {
                    reads = reads || self.lv.seen(self.uses[q]) == pv;
                }
                if !reads {
                    continue;
                }
                if i == end && t.op == O_RET {
                    continue;
                }
                if i < run || i == end {
                    fill(&mut self.rstore, ni, 0);
                    return false;
                }
                self.rstore[i as usize] = self.part_store(t, pv, span_and_half) + 1;
            }
        }
        return true;
    }

    pub(package) const fn ret_part(self: &Self, v: Value, v0: u8) u8 {
        if (v & (VPARAM | VFLAG)) != 0 || self.rstore.len() == 0 || self.lv.uses[v as usize] != 1 {
            return NOREG;
        }
        let b = self.b();
        let bk = b.blocks[self.lv.def_blk[v as usize] as usize];
        let end = bk.start + bk.len - 1;
        if b.insts[end as usize].op != O_RET {
            return NOREG;
        }
        let mut j = end;
        while j > v + 1 && self.rstore[j as usize - 1] != 0 {
            j -= 1;
            if b.insts[j as usize].b == v {
                let sq = self.rstore[j as usize] - 1;
                if (sq & (HALF_LO | HALF_HI)) != 0 {
                    return NOREG;
                }
                let pa = self.self_lay.parts[(self.self_lay.ret.p0 + (sq & ~SPAN)) as usize];
                return pa.reg + ast::pick(pa.v, v0, 0);
            }
        }
        return NOREG;
    }

    pub(package) fn osym_of(self: &mut Self, s: u32) u32 {
        return osym_of(self.p(), self.b(), self.obj(), &mut self.osym, s);
    }

    pub(package) fn cstr(self: &mut Self, text: str) u32 {
        return self.cs.sym(self.obj(), text);
    }

    pub(package) const fn rare(self: &Self, i: u32) bool {
        return self.lv.rare[self.lv.def_blk[i as usize] as usize];
    }

    pub(package) const fn crosses(self: &Self, k: u32) bool {
        return self.shrink && self.lv.after[k as usize] != self.lv.after[self.lv.order[self.pos as usize] as usize];
    }

    pub(package) const fn frame_edge(self: &Self, e: u32) bool {
        let k = self.b().edge_target(e);
        return self.crosses(k) && self.lv.after[k as usize];
    }

    pub(package) const fn same_moves(self: &Self, e: u32, o: u32) bool {
        return self.moves_within(e, o) && self.moves_within(o, e);
    }

    pub(package) const fn intrinsic(self: &Self, s: u32) str<'static> {
        return self.itpl[s as usize];
    }

    pub(package) const fn ret_in_vreg(self: &Self, v: Value) bool {
        let va = self.va[self.vx(v) as usize];
        return (va.reg != NOREG || va.home == H_REMAT) && self.self_lay.whole_vreg(self.self_lay.ret, self.vt(v));
    }

    pub(package) const fn crosses_in(self: &Self, x: u32, pre: []u32, pos: []u32) bool {
        let b = self.b();
        let ni = b.insts.len() as u32;
        let nv = ni + b.params.len() as u32;
        let d = self.lv.def_blk[x as usize];
        let dp = self.lv.pos[d as usize];
        let e = self.lv.end[x as usize];
        let bk = b.blocks[d as usize];
        let from = if x < ni {
            x + 1
        } else if x >= nv && (x - nv) as usize < self.lv.flag_inst.len() {
            self.lv.flag_inst[(x - nv) as usize] + 1
        } else {
            bk.start
        };
        if e <= dp {
            return pre[self.lv.last[x as usize] as usize] > pre[from as usize];
        }
        let l = self.lv.last_read(b, x);
        let tail = if l != NONE {
            pre[l as usize] > pre[b.blocks[self.lv.order[e as usize] as usize].start as usize]
        } else {
            pos[e as usize + 1] > pos[e as usize]
        };
        return pre[(bk.start + bk.len) as usize] > pre[from as usize] || pos[e as usize] > pos[dp as usize + 1] || tail;
    }

    pub(package) const fn crosses_c(self: &Self, x: u32) bool {
        return self.crosses_in(x, &self.cpre, &self.cpos);
    }

    const fn home_dead_check(self: &Self, b: &Body, o: u32, k: u32, pk: u32, z: u32) bool {
        let d = self.lv.def_blk[z as usize];
        if d == NONE || self.lv.pos[d as usize] == NONE || self.lv.pos[d as usize] > self.pos || self.lv.end[z as usize] < self.pos {
            return true;
        }
        for j in 0..b.edge_nargs(o) {
            if self.vx(b.edge_arg(o, j)) == z {
                return false;
            }
        }
        if pk != NONE && self.lv.end[z as usize] >= pk && self.lv.live_in(b, z, k) {
            return false;
        }
        return true;
    }

    pub(package) fn home_dead_on(self: &Self, o: u32, px: u32) bool {
        let b = self.b();
        let k = b.edge_target(o);
        let pk = self.lv.pos[k as usize];
        if self.pva(px).home != H_FIXED {
            return false;
        }
        let r = self.pva(px).reg;
        if !self.home_dead_check(b, o, k, pk, px) {
            return false;
        }
        let y = ast::pick((self.held & bit(r)) != 0, self.owner[r as usize], NONE);
        if y != NONE && y != px && !self.home_dead_check(b, o, k, pk, y) {
            return false;
        }
        if r as usize < self.lv.rhead.len() {
            let mut s = self.lv.rhead[r as usize];
            while s != NONE {
                let z = self.lv.seg_x[s as usize];
                if z != px && z != y {
                    let vz = self.va[z as usize];
                    if vz.home == H_FIXED && vz.reg == r && !self.home_dead_check(b, o, k, pk, z) {
                        return false;
                    }
                }
                s = self.lv.rnext[s as usize];
            }
        }
        return true;
    }

    pub(package) const fn args_apart(self: &Self, e: u32, o: u32, sp: u8, fp: u8) bool {
        let b = self.b();
        let tb = b.blocks[b.edge_target(e) as usize];
        let ni = b.insts.len() as u32;
        for q in 0..b.edge_nargs(e) {
            let px = ni + tb.param_start + q;
            let ax = self.vx(b.edge_arg(e, q));
            let pva = self.pva(px);
            if ax == px && !self.seg_moved(px) || pva.home != H_FIXED || self.va[ax as usize].reg == pva.reg {
                continue;
            }
            for j in 0..b.edge_nargs(o) {
                let l = loc_of(&self.va, self.vx(b.edge_arg(o, j)), sp, fp);
                if l.kind == LC_REG && l.reg == pva.reg {
                    return false;
                }
            }
        }
        return true;
    }

    pub(package) fn reset_body(self: &mut Self, nregs: usize) {
        let b = self.b();
        let n = self.lv.end.len();
        self.va.truncate(0);
        self.va.reserve(n);
        for _ in 0..n {
            self.va.push(Va { reg: NOREG, home: H_NONE, dirty: false, clean: false, off: 0 });
        }
        fill(&mut self.owner, nregs, NONE);
        self.held = 0;
        fill(&mut self.blk_at, b.blocks.len() + self.lv.late.len(), NONE);
        self.join_tables();
        self.late_va.truncate(0);
        self.stubs_out = self.lv.late.len() == 0;
        self.fix.truncate(0);
        self.epi.truncate(0);
        self.tails.truncate(0);
        self.tail_ret = NONE;
        self.arr_at = NONE;
        self.arr_blk = 0;
        self.left.truncate(0);
        self.rels.truncate(0);
        self.free_slots.truncate(0);
        self.taken.truncate(0);
        self.shared.truncate(0);
        self.dying.truncate(0);
        self.lock = 0;
        self.tmps = 0;
        self.fixed_busy = 0;
        self.csr = 0;
        self.rows.truncate(0);
        self.cond = Cond { inst: NONE, cc: 0 };
        self.remat.truncate(0);
        self.kcon.truncate(0);
        self.kwords.truncate(0);
        self.csave.truncate(0);
        self.csown.truncate(0);
        self.crel_r.truncate(0);
        self.crel_x.truncate(0);
    }

    pub(package) fn call_prefix(self: &mut Self, pre2: &mut Vector<u32>, pos2: &mut Vector<u32>) {
        let b = self.b();
        let ni = b.insts.len();
        let nq = self.lv.order.len();
        fill(&mut self.cpos, nq + 1, 0);
        fill(pos2, nq + 1, 0);
        for q in 0..nq {
            let bk = b.blocks[self.lv.order[q] as usize];
            let mut c: u32 = 0;
            let mut h: u32 = 0;
            for i in bk.start..bk.start + bk.len {
                c |= self.cpre[i as usize + 1];
                h |= pre2[i as usize + 1];
            }
            self.cpos[q + 1] = self.cpos[q] + c;
            pos2[q + 1] = pos2[q] + h;
        }
        for i in 0..ni {
            self.cpre[i + 1] += self.cpre[i];
            pre2[i + 1] += pre2[i];
        }
    }

    pub(package) fn plan_want_edges(self: &mut Self, allow_v: bool, late: []bool) {
        let b = self.b();
        let ni = b.insts.len();
        for p in 0..self.lv.order.len() {
            let k = self.lv.order[p];
            let bk = b.blocks[k as usize];
            let t = b.insts[(bk.start + bk.len - 1) as usize];
            for e in 0..edge_count(t) {
                let ed = edge_of(b, t, e);
                for j in 0..b.edge_nargs(ed) {
                    let av = self.lv.arg(b, ed, j);
                    if av == VNONE {
                        continue;
                    }
                    let a = self.vx(av);
                    if a == NONE || self.want[a as usize] != 0 || self.lv.def_blk[a as usize] != k || late.len() != 0 && late[a as usize] {
                        continue;
                    }
                    if (av & VFLAG) != 0 {
                        self.want[a as usize] = lv::WANT_CALLEE | lv::WANT_SCRATCH | lv::WANT_WHOLE;
                        continue;
                    }
                    let ty = self.xty(a);
                    if in_mem(ty) || !allow_v && is_v(ty) || a as usize < ni && (self.lv.pfold[a as usize] || self.va[a as usize].home == H_REMAT) {
                        continue;
                    }
                    // A single-block loop back-edge ALU step reading its header parameter (when the
                    // target does not coalesce via `lv.two`): let `step_param`/`step_reg` write
                    // straight into the parameter's register instead of pinning a separate register.
                    if !self.lv.two && a as usize < ni && self.lv.end[a as usize] == p as u32 && !self.crosses_c(a) {
                        let ta = b.insts[a as usize];
                        let is_alu = ta.op >= O_ADD && ta.op <= O_NOT || ta.op == O_PTRADD || ta.op == O_SELECT;
                        if is_alu {
                            let px = self.lv.back_param(b, t, a, p as u32);
                            let pv = VPARAM | px - ni as u32;
                            if px != NONE && (ta.a == pv || ta.b == pv || ta.c == pv) && !self.lv.reads_after(
                                b,
                                k,
                                a,
                                pv,
                            ) {
                                continue;
                            }
                        }
                    }
                    let mut w = lv::WANT_CALLEE | lv::WANT_SCRATCH;
                    if is_v(ty) {
                        w |= lv::WANT_V;
                    }
                    self.want[a as usize] = w;
                }
            }
        }
    }

    pub(package) const fn plan_agg_params(self: &mut Self) {
        let b = self.b();
        let ni = b.insts.len();
        let e0 = b.blocks[0].param_start as usize;
        let sn = b.pool[b.sig as usize] as usize;
        for k in 0..sn {
            let kd = self.self_lay.locs[k].kind;
            if (b.pool[b.sig as usize + 3 + k] & AGG) != 0 && kd != ab::L_REF_REG && kd != ab::L_REF_STACK {
                self.want[ni + e0 + k] = 0;
            }
        }
        if (b.pool[b.sig as usize + 2] & AGG) != 0 && self.self_lay.ret.kind != ab::L_SRET {
            self.want[ni + e0 + sn] = 0;
        }
    }

    pub(package) fn plan_entry_partners(self: &mut Self, vlow: []bool, vpre: []u32, vpos: []u32) {
        let b = self.b();
        let ni = b.insts.len();
        let nv = ni + b.params.len();
        for x in ni..nv {
            if (self.want[x] & (lv::WANT_CALLEE | lv::WANT_SCRATCH)) == 0 {
                continue;
            }
            let y = self.lv.entry_partner(b, x as u32);
            if y == NONE || y as usize >= ni || self.lv.count[y as usize] != 1 || lv::free_conv(b.insts[y as usize].op) || self.want[y as usize] != 0 || self.vmem[y as usize] || self.va[y as usize].home == H_REMAT && !self.lconst[y as usize] {
                continue;
            }
            let cross = if vpre.len() != 0 && (self.want[x] & lv::WANT_V) != 0 {
                self.crosses_in(y, vpre, vpos)
            } else {
                self.crosses_c(y)
            };
            if cross {
                continue;
            }
            if vlow.len() != 0 {
                let up = ast::pick(vlow[y as usize], 0u8, self.want[x] & lv::WANT_UPPER);
                self.want[y as usize] = self.want[x] & ~lv::WANT_UPPER | up;
            } else {
                self.want[y as usize] = self.want[x];
            }
        }
    }

    pub(package) fn plan_rhint(self: &mut Self, v0: u8, arg_gp: []u8, arg_fp: []u8, win_args: bool) {
        let b = self.b();
        let n = self.lv.end.len();
        fill(&mut self.lv.rhint, n, lv::REG_NONE);
        let rl = self.self_lay.ret;
        if rl.kind == ab::L_REG && rl.n != 0 {
            let rt = b.pool[b.sig as usize + 2];
            if rl.n == 1 && (rt & AGG) == 0 {
                let pa = self.self_lay.parts[rl.p0 as usize];
                for k in 0..b.blocks.len() {
                    let t = term(b, k as u32);
                    if self.lv.pos[k] == NONE || t.op != O_RET || t.a == VNONE || (t.a & VFLAG) != 0 {
                        continue;
                    }
                    let ty = self.vt(t.a);
                    if !in_mem(ty) && is_v(ty) == pa.v {
                        self.lv.rhint[self.vx(t.a) as usize] = pa.reg + ast::pick(pa.v, v0, 0);
                    }
                }
            } else if (rt & AGG) != 0 {
                let pv = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
                for k in 0..b.blocks.len() {
                    let bk = b.blocks[k];
                    let end = bk.start + bk.len - 1;
                    if self.lv.pos[k] == NONE || b.insts[end as usize].op != O_RET {
                        continue;
                    }
                    let mut j = end;
                    while j > bk.start {
                        let t = b.insts[j as usize - 1];
                        let q = self.part_store(t, pv, false);
                        if q == NONE {
                            break;
                        }
                        j -= 1;
                        if t.b != VNONE && (t.b & VFLAG) == 0 {
                            let pa = self.self_lay.parts[(rl.p0 + q) as usize];
                            let vx = self.vx(t.b) as usize;
                            if self.lv.rhint[vx] == lv::REG_NONE {
                                self.lv.rhint[vx] = pa.reg + ast::pick(pa.v, v0, 0);
                            }
                        }
                    }
                }
            }
        }
        // Hint non-intrinsic scalar call results (not passed as block-param edge args) to the ABI
        // return register (`0` / `v0`), and single-use non-param scalar arguments of non-intrinsic
        // direct calls to their ABI argument register, without overriding return or coalescing hints.
        let ni = b.insts.len();
        let mut is_earg = Vector::<bool>::new();
        let mut any_call = false;
        for i in 0..ni {
            let op = b.insts[i].op;
            if op == O_CALL || op == O_CALLIND {
                any_call = true;
                break;
            }
        }
        if !any_call {
            return;
        }
        fill(&mut is_earg, ni, false);
        for k in 0..b.blocks.len() {
            if self.lv.pos[k] == NONE {
                continue;
            }
            let tm = term(b, k as u32);
            for e in 0..edge_count(tm) {
                let ed = edge_of(b, tm, e);
                for q in 0..b.edge_nargs(ed) {
                    let ax = self.vx(self.lv.arg(b, ed, q)) as usize;
                    if ax < ni {
                        is_earg[ax] = true;
                    }
                }
            }
        }
        for i in 0..ni {
            let db = self.lv.def_blk[i];
            if db == NONE || self.lv.pos[db as usize] == NONE {
                continue;
            }
            let t = b.insts[i];
            if t.op != O_CALL && t.op != O_CALLIND {
                continue;
            }
            if t.op == O_CALL && self.intrinsic(t.a).len() != 0 {
                continue;
            }
            if t.ty != T_NONE && t.ty != T_I128 && !in_mem(t.ty) && self.lv.rhint[i] == lv::REG_NONE && !is_earg[i] && self.lv.inner[db as usize] == NONE {
                self.lv.rhint[i] = ast::pick(is_v(t.ty), v0, 0);
            }
            if t.op != O_CALL {
                continue;
            }
            let sig = t.b as usize;
            let rt = b.pool[sig + 2];
            if (rt & AGG) != 0 {
                continue;
            }
            let np = b.pool[sig] as usize;
            let mut gi: usize = 0;
            let mut fi: usize = 0;
            for k in 0..np {
                let pt = b.pool[sig + 3 + k];
                if (pt & AGG) != 0 {
                    break;
                }
                let v = b.pool[t.c as usize + k];
                if v == VNONE || (v & VFLAG) != 0 {
                    break;
                }
                let ty = self.vt(v);
                if in_mem(ty) || ty == T_I128 {
                    break;
                }
                let vf = is_v(ty);
                let mut reg = lv::REG_NONE;
                if win_args {
                    let slot = k;
                    if vf && slot < arg_fp.len() {
                        reg = arg_fp[slot] + v0;
                    } else if !vf && slot < arg_gp.len() {
                        reg = arg_gp[slot];
                    }
                } else if vf {
                    if fi < arg_fp.len() {
                        reg = arg_fp[fi] + v0;
                    }
                    fi += 1;
                } else {
                    if gi < arg_gp.len() {
                        reg = arg_gp[gi];
                    }
                    gi += 1;
                }
                if reg != lv::REG_NONE {
                    let ax = self.vx(v) as usize;
                    if ax < ni && self.lv.rhint[ax] == lv::REG_NONE && self.lv.uses[ax] == 1 && !is_earg[ax] {
                        let adb = self.lv.def_blk[ax];
                        if adb != NONE && self.lv.inner[adb as usize] == NONE {
                            self.lv.rhint[ax] = reg;
                        }
                    }
                }
            }
        }
    }

    pub(package) fn plan_finish_assign(self: &mut Self, cs_mask: u64, msg: str) {
        let ni = self.b().insts.len();
        for s in 0..self.lv.seg_r.len() {
            let m = bit(self.lv.seg_r[s]) & cs_mask;
            self.csr |= m;
            assert(!self.shrink || m == 0 || self.lv.seg_framed(s as u32), msg);
        }
        for x in 0..ni {
            if self.lconst[x] && self.lv.seg_val(x as u32) {
                let d = self.lv.def_blk[x];
                if d != NONE && self.lv.seg_of(x as u32, self.lv.pos[d as usize]) != NONE {
                    self.va.index_mut(x).home = H_NONE;
                }
            }
        }
    }

    pub(package) fn entry_flush_meta(self: &mut Self, base: u32) {
        self.fat = base;
        let nb = self.blk_at.len() - self.eat.len();
        for j in 0..self.eat.len() {
            self.blk_at[nb + j] = base + self.eat[j];
        }
        for j in 0..self.efix.len() {
            self.fix.push(self.efix[j] + (base as u64 << 32));
        }
        for j in 0..self.erels.len() {
            let r = self.erels[j];
            self.rels.push(CRel { at: r.at + base, kind: r.kind, sym: r.sym, addend: r.addend });
        }
    }
}

/// Build the thunk symbol name for rare void call `i` (`t`) when all arguments are integer/pointer
/// constants or direct symbol addresses, and at most `max_regs` arguments are passed.
pub(package) fn const_call_key(cr: &mut Core, i: u32, t: Inst, max_regs: u32, got_pic: bool, out: &mut String) bool {
    let p = cr.p();
    let b = cr.b();
    let bk = b.blocks[cr.lv.def_blk[i as usize] as usize];
    let np = b.pool[t.b as usize];
    if t.op != O_CALL || cr.intrinsic(t.a).len() != 0 || b.pool[t.b as usize + 2] != T_NONE as u32 || (bk.flags & BLOCK_RARE) == 0 || np == 0 || np > max_regs || (b.pool[t.b as usize + 1] & SIG_VARIADIC) != 0 {
        return false;
    }
    let o = cr.obj();
    out.truncate(0);
    out.format_into("__sc_ct.{}", osym_of(p, b, o, &mut cr.osym, t.a));
    for k in 0..np {
        let pt = b.pool[(t.b + 3 + k) as usize];
        let v = b.pool[(t.c + k) as usize];
        let mut u: u64 = 0;
        if (pt & AGG) != 0 || pt as u8 != T_I32 && pt as u8 != T_I64 && pt as u8 != T_PTR {
            return false;
        }
        if cr.const_of(v, &mut u) {
            out.format_into(".k{}", u & mask_of(type_bits(pt as u8, 8)));
            continue;
        }
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_SYMADDR {
            return false;
        }
        let st = b.insts[v as usize];
        let ps = p.syms[b.syms[st.a as usize] as usize];
        if ps.kind == SK_TLS || ps.ext || got_pic && ps.linkage == SL_GLOBAL {
            return false;
        }
        out.format_into(".s{}+{}", osym_of(p, b, o, &mut cr.osym, st.a), (st.b as i32) as i64);
    }
    return true;
}

/// The mask of register `r`.
pub(package) const fn bit(r: u8) u64 {
    return 1u64 << r as u64;
}

const fn pref(p: *const Package) &'static Package {
    return unsafe &*p;
}

const fn bref(p: *const Body) &'static Body {
    return unsafe &*p;
}

const fn oref(p: *mut ob::Obj) &'static mut ob::Obj {
    return unsafe &mut *p;
}

/// The chunk of a copy with `left` bytes to go: the largest power of two up to both `left` and `max` (a
/// power of two), at least 1.
pub(package) const fn chunk(left: u32, max: u32) u32 {
    let mut s = max;
    // Each step halves `s`.
    while s > left && s > 1 {
        s /= 2;
    }
    return s;
}

/// The bits of integer `k` converted to a float of lane type `lt` (`T_F32` or `T_F64`).
pub(package) const fn float_bits(lt: u8, k: u32) u64 {
    if lt == T_F32 {
        return fl::f32_bits(k as f32);
    }
    return fl::f64_bits(k as f64);
}

/// Whether function symbol `y` named `nm` uses the internal preserve-most calling convention: either
/// marked `@cold`, an inferred package-internal rare-only callee (`Sym.rare_callee`), or an internal std
/// collection growth/rehash slow path (`__grow_for`, `__rehash_to`) which cannot be marked `@cold` without
/// `estimate` marking warm `Vector::new(); v.push()` blocks rare.
pub(package) const fn cold_abi(y: Sym, nm: str) bool {
    return y.cold || y.rare_callee || nm.ends_with("__grow_for") || nm.ends_with("__rehash_to");
}

/// Whether package function symbol `s` with signature flags `sig_flags` uses the internal preserve-most
/// calling convention: a `@cold` or growth slow-path function defined by the program, not C-reachable
/// (`used`, `ext`, named section), not variadic, and not `main`. Standard C-ABI callers remain valid
/// because preserve-most preserves a strict superset of the C ABI callee-saved registers.
pub(package) const fn preserve_most(p: &Package, s: u32, sig_flags: u32) bool {
    let y = p.syms[s as usize];
    let nm = p.spell(y.name);
    let tc = y.def != NONE && p.bodies[y.def as usize].tail_call;
    return !tc && y.kind == SK_FUNC && cold_abi(y, nm) && !y.ext && !y.used && y.sect == NONE && (sig_flags & SIG_VARIADIC) == 0 && p.defines(
        s,
    ) && nm != "main";
}

/// Whether package function symbol `s` takes Super-C's own calling convention (`sc`): a function of the
/// program no C code reaches by name (not an extern binding, not `@export` or `@used`, not in a custom
/// section). C reaches address-taken `sc` functions through `target::win64::thunks`.
pub(package) const fn sc_conv(p: &Package, s: u32) bool {
    let y = p.syms[s as usize];
    return y.kind == SK_FUNC && !y.ext && !y.used && y.sect == NONE;
}

/// Whether package function symbol `s` with signature flags `sig_flags` passes and returns aggregates of 17
/// to 32 bytes in registers under Super-C's own calling convention: excludes variadic and `preserve_most`
/// functions, whose caller-saved mask does not cover `x2..x3`, `rcx`, `r8`, or `xmm2..xmm3`.
pub(package) const fn sc_wide_ret(p: &Package, s: u32, sig_flags: u32) bool {
    return sc_conv(p, s) && (sig_flags & SIG_VARIADIC) == 0 && !preserve_most(p, s, sig_flags);
}

/// The text section of function symbol `ps` of `p`: its own section, `cold` for a cold function, else
/// `S_TEXT`.
pub(package) fn text_section(o: &mut ob::Obj, p: &Package, ps: Sym, cold: str) u8 {
    if ps.sect != NONE {
        return o.named(p.spell(ps.sect), true);
    }
    if cold_abi(ps, p.spell(ps.name)) {
        return o.named(cold, true);
    }
    if ps.hot {
        if cold == "__TEXT,__text_cold" {
            return o.named("__TEXT,__text_hot", true);
        }
        if cold == ".text.unlikely" {
            return o.named(".text.hot", true);
        }
        if cold == ".text$u" {
            return o.named(".text$h", true);
        }
    }
    return ob::S_TEXT;
}

/// The object flags of function symbol `ps`: global when its linkage is and `global`, used when it is
/// `@used` and `used`.
pub(package) const fn func_flags(ps: Sym, global: bool, used: bool) u8 {
    return ob::SF_FUNC | ast::pick(ps.linkage == SL_GLOBAL && global, ob::SF_GLOBAL, 0) | ast::pick(
        ps.used && !ps.no_retain && used,
        ob::SF_USED,
        0,
    );
}

// The register state a block takes from its predecessors' branches (`join_in`), for a block that does not
// keep its layout predecessor's (`lv::Live::continues`).
extend Core {
    // The join tables of the body (`jneed` ...): per block, its predecessors' count when the layout puts each
    // before it, else NONE.
    pub(package) fn join_tables(self: &mut Self) {
        let nb = self.b().blocks.len();
        fill(&mut self.jneed, nb, NONE);
        fill(&mut self.jat, nb, NONE);
        fill(&mut self.jmask, nb, 0);
        fill(&mut self.jclean, nb, 0);
        fill(&mut self.jcnt, nb, 0);
        fill(&mut self.jlast, nb, NONE);
        fill(&mut self.jbad, nb, false);
        self.jpool.truncate(0);
        let lv = &self.lv;
        for k in 0..nb {
            let pk = lv.pos[k];
            if pk == NONE || lv.pat.len() <= k + 1 {
                continue;
            }
            let mut n: u32 = 0;
            let mut ok = true;
            for j in lv.pat[k]..lv.pat[k + 1] {
                let p = lv.preds[j as usize];
                let pp = lv.pos[p as usize];
                ok = ok && pp != NONE && pp < pk;
                // A predecessor with two edges into the block counts once (`join_note`).
                let mut seen = false;
                for i in lv.pat[k]..j {
                    seen = seen || lv.preds[i as usize] == p;
                }
                n += (!seen) as u32;
            }
            if ok && n != 0 {
                self.jneed[k] = n;
            }
        }
    }

    // A branch into block `k` from the current block: the instruction values the registers hold, which the
    // edge's moves (into its parameters' homes alone) leave, join `k`'s snapshot.
    pub(package) fn join_note(self: &mut Self, k: u32) {
        if k as usize >= self.jneed.len() || self.jneed[k as usize] == NONE {
            return;
        }
        // From a late stub: the predecessor jumping to the stub already recorded its state (`join_note`)
        // and the stub only writes parameter homes using reserved scratch registers.
        if self.stubbing {
            return;
        }
        if self.pos as usize >= self.lv.order.len() {
            self.jbad[k as usize] = true;
            return;
        }
        let p = self.lv.order[self.pos as usize];
        let nv = self.b().insts.len() as u32 + self.b().params.len() as u32;
        if self.jat[k as usize] == NONE {
            let mut m: u64 = 0;
            let mut cm: u64 = 0;
            let mut h = self.held;
            while h != 0 {
                let r = h.trailing_zeros();
                h &= h - 1;
                let x = self.owner[r];
                if x != NONE && x < nv && self.va[x as usize].home != H_FIXED && self.va[x as usize].reg == r as u8 {
                    let b1 = 1u64 << r as u64;
                    m |= b1;
                    if self.va[x as usize].clean {
                        cm |= b1;
                    }
                }
            }
            if m == 0 {
                self.jat[k as usize] = NONE - 1;
                self.jmask[k as usize] = 0;
                self.jclean[k as usize] = 0;
            } else {
                let at = self.jpool.len();
                self.jat[k as usize] = at as u32;
                self.jmask[k as usize] = m;
                self.jclean[k as usize] = cm;
                let nregs = self.owner.len();
                self.jpool.resize_default(at + nregs);
                let mut cur = m;
                while cur != 0 {
                    let r = cur.trailing_zeros();
                    cur &= cur - 1;
                    self.jpool[at + r] = self.owner[r];
                }
            }
        } else {
            let mut cur = self.jmask[k as usize];
            if cur != 0 {
                let at = self.jat[k as usize] as usize;
                let mut keep: u64 = 0;
                let mut cm: u64 = 0;
                while cur != 0 {
                    let r = cur.trailing_zeros();
                    cur &= cur - 1;
                    let x = self.owner[r];
                    if (self.held & 1u64 << r as u64) != 0 && x != NONE && x < nv && self.va[x as usize].home != H_FIXED && self.va[x as usize].reg == r as u8 && self.jpool[at + r] == x {
                        let b1 = 1u64 << r as u64;
                        keep |= b1;
                        if self.va[x as usize].clean {
                            cm |= b1;
                        }
                    }
                }
                self.jmask[k as usize] = keep;
                self.jclean[k as usize] &= cm;
            }
        }
        if self.jlast[k as usize] != p {
            self.jlast[k as usize] = p;
            self.jcnt[k as usize] += 1;
        }
    }

    // At the start of block `k` (layout position `q`), which does not keep the register state: when every
    // predecessor branched into it (`jneed`, no stub), each value they all left in one register, live into
    // the block, stays there (keeping `clean` when every predecessor agreed).
    pub(package) fn join_in(self: &mut Self, q: u32, k: u32) {
        let mut m = self.jmask[k as usize];
        if m == 0 || self.jbad[k as usize] || self.jcnt[k as usize] != self.jneed[k as usize] {
            return;
        }
        let at = self.jat[k as usize] as usize;
        let cm = self.jclean[k as usize];
        while m != 0 {
            let r = m.trailing_zeros();
            m &= m - 1;
            let x = self.jpool[at + r];
            // A register a segment opened since holds no temporary.
            if x == NONE || self.owner[r] != NONE || self.va[x as usize].reg != NOREG || (self.fixed_busy & bit(r as u8)) != 0 {
                continue;
            }
            let d = self.lv.def_blk[x as usize];
            if d == NONE || self.lv.pos[d as usize] >= q || self.lv.end[x as usize] < q || !self.lv.live_in_pos(x, q) {
                continue;
            }
            self.set_owner(r as u8, x);
            let va = self.va.index_mut(x as usize);
            va.reg = r as u8;
            va.dirty = false;
            va.clean = (cm & bit(r as u8)) != 0;
        }
    }
}

// Register segments (`lv::Live::segments`): a value holds its segment's register through the blocks the
// plan lists it for (`lv::Live::sin`) and is in its stack home in the others. The plan's state per block is
// the generator's: a block's start binds and unbinds (`seg_leave`, `seg_in`), and an edge from a block
// that does not hold the value in the register into one that does moves it there (`seg_moves`).
extend Core {
    /// Before a body's code: no segment has a register, no segment's value a stack home.
    pub(package) fn seg_reset(self: &mut Self) {
        // A segment's register is the plan's (`lv::Live::assign`).
        self.seg_reg.truncate(0);
        self.seg_reg.extend_copy(&self.lv.seg_r);
        fill(&mut self.sv_home, self.lv.segd.len(), H_NONE);
        fill(&mut self.sv_off, self.lv.segd.len(), 0);
        fill(&mut self.sv_written, self.lv.segd.len(), false);
        let ni = self.lconst.len().min(self.sv_home.len());
        for x in 0..ni {
            if self.lconst[x] && self.lv.seg_val(x as u32) {
                self.sv_home[x] = H_REMAT;
            }
        }
    }

    /// The home of block parameter `px` as its own block holds it, which an edge into that block writes: its
    /// home now, but for a parameter with segments, whose place in the current block may be another (the
    /// segment's register when its block holds it there, opened at the first edge into it; else its stack
    /// home).
    pub(package) const fn pva(self: &Self, px: u32) Va {
        let va = self.va[px as usize];
        if !self.lv.seg_val(px) {
            return va;
        }
        let s = self.lv.seg_of(px, self.lv.pos[self.lv.def_blk[px as usize] as usize]);
        if s != NONE && self.seg_reg[s as usize] < SEG_DEAD {
            return Va { reg: self.seg_reg[s as usize], home: H_FIXED, dirty: false, clean: false, off: va.off };
        }
        if va.home == H_FIXED {
            return Va {
                reg: NOREG,
                home: self.sv_home[px as usize],
                dirty: false,
                clean: false,
                off: self.sv_off[px as usize],
            };
        }
        return va;
    }

    /// Whether parameter `px`, passed to itself by an edge into its block, moves: it has segments and is
    /// not where its block holds it (`pva`).
    pub(package) const fn seg_moved(self: &Self, px: u32) bool {
        if !self.lv.seg_val(px) {
            return false;
        }
        let va = self.va[px as usize];
        let pva = self.pva(px);
        return if pva.home == H_FIXED {
            va.reg != pva.reg
        } else {
            va.home == H_FIXED
        };
    }

    /// Whether segment `s`'s value is in the segment's register now.
    pub(package) const fn seg_holds(self: &Self, s: u32) bool {
        let r = self.seg_reg[s as usize];
        let x = self.lv.seg_x[s as usize];
        let va = self.va[x as usize];
        // A register holds several values in turn: the one that owns it now.
        return va.home == H_FIXED && va.reg == r && self.owner[r as usize] == x;
    }

    // Segment value `x`, which no longer holds its segment's register (another value took it, or its
    // block does not hold it there), is in its stack home, when it has one.
    fn seg_out(self: &mut Self, x: u32) {
        let home = self.sv_home[x as usize];
        let off = self.sv_off[x as usize];
        let w = self.va.index_mut(x as usize);
        w.reg = NOREG;
        w.home = home;
        w.off = off;
        w.dirty = false;
    }

    // Whether edge `e`, into a block that segment `s` holds its value through, moves that value into the
    // segment's register: the value is not there, and the target does not define it (an instruction of
    // its own, or a parameter the edge's argument moves into).
    const fn seg_entry(self: &Self, s: u32, e: u32) bool {
        let x = self.lv.seg_x[s as usize];
        let r = self.seg_reg[s as usize];
        let own = self.lv.def_blk[x as usize] == self.b().edge_target(e);
        let in_reg = r != SEG_DEAD && self.va[x as usize].reg == r && self.owner[r as usize] == x;
        return r != SEG_DEAD && !own && !self.seg_holds(s) && !in_reg;
    }

    /// Whether edge `e` of the current block's terminator enters a segment: its target holds a value in a
    /// segment's register that is not there now. Not from a stub, which no block's state enters.
    pub(package) const fn seg_enters(self: &Self, e: u32) bool {
        if self.lv.segd.len() == 0 || self.stubbing {
            return false;
        }
        let q = self.lv.pos[self.b().edge_target(e) as usize] as usize;
        for j in self.lv.sin_at[q]..self.lv.sin_at[q + 1] {
            if self.seg_entry(self.lv.sin[j as usize], e) {
                return true;
            }
        }
        if self.lv.sunk_at.len() > self.pos as usize + 1 {
            for j in self.lv.sunk_at[self.pos as usize]..self.lv.sunk_at[self.pos as usize + 1] {
                if self.lv.sunk_ed[j as usize] != e {
                    continue;
                }
                let s = self.lv.sunk_s[j as usize];
                let x = self.lv.seg_x[s as usize];
                if self.seg_holds(s) && self.sv_home[x as usize] == H_SLOT {
                    return true;
                }
            }
        }
        return false;
    }

    /// The moves of edge `e` into the segments it enters (`seg_enters`), onto `out`: each value from where
    /// it is now (a temporary register, or its stack home at `sp` or `fp`) into its segment's register,
    /// which the terminator's `edge_homes` opened.
    pub(package) fn seg_moves(self: &Self, e: u32, sp: u8, fp: u8, out: &mut Vector<Mv>) {
        if self.lv.segd.len() == 0 || self.stubbing {
            return;
        }
        let q = self.lv.pos[self.b().edge_target(e) as usize] as usize;
        for j in self.lv.sin_at[q]..self.lv.sin_at[q + 1] {
            let s = self.lv.sin[j as usize];
            if !self.seg_entry(s, e) {
                continue;
            }
            let x = self.lv.seg_x[s as usize];
            let r = self.seg_reg[s as usize];
            let src = loc_of(&self.va, x, sp, fp);
            assert(
                r != NOREG && (src.kind != LC_VAL || self.va[x as usize].home == H_REMAT),
                "place: an edge enters a segment with no register or no value",
            );
            let t = self.xty(x);
            out.push(
                mv(src, Lc { kind: LC_REG, reg: r, off: 0, val: x }, is_v(t) || in_mem(t), type_bytes(t, self.ptr)),
            );
        }
        if self.lv.sunk_at.len() > self.pos as usize + 1 {
            for j in self.lv.sunk_at[self.pos as usize]..self.lv.sunk_at[self.pos as usize + 1] {
                if self.lv.sunk_ed[j as usize] != e {
                    continue;
                }
                let s = self.lv.sunk_s[j as usize];
                if !self.seg_holds(s) {
                    continue;
                }
                let x = self.lv.seg_x[s as usize];
                if self.sv_home[x as usize] != H_SLOT {
                    continue;
                }
                let r = self.seg_reg[s as usize];
                let t = self.xty(x);
                out.push(
                    mv(lc_reg(r), lc_mem(sp, self.sv_off[x as usize]), is_v(t) || in_mem(t), type_bytes(t, self.ptr)),
                );
            }
        }
    }

    /// At the start of the block at layout position `q`: each segment that held its value in the block
    /// before and does not hold it in this one gives the value back to its stack home.
    pub(package) fn seg_leave(self: &mut Self, q: u32) {
        // Each value the block before held in its register (bound there, or left bound by a value that
        // took the register since) and this block does not.
        if q != 0 {
            for j in self.lv.sin_at[q as usize - 1]..self.lv.sin_at[q as usize] {
                let s = self.lv.sin[j as usize];
                let x = self.lv.seg_x[s as usize];
                let va = self.va[x as usize];
                if self.lv.holds_at(s, q) || va.home != H_FIXED || va.reg != self.seg_reg[s as usize] {
                    continue;
                }
                if self.owner[va.reg as usize] == x {
                    self.set_owner(va.reg, NONE);
                }
                self.seg_out(x);
            }
        }
    }

    /// Segment `s`'s value is in the segment's register from here: its stack home, when it had one, stays
    /// the segment value's (`sv_home`), and a temporary register that held it holds nothing.
    pub(package) fn seg_in(self: &mut Self, s: u32) {
        if self.seg_holds(s) {
            return;
        }
        let x = self.lv.seg_x[s as usize];
        let r = self.seg_reg[s as usize];
        let va = self.va[x as usize];
        // The plan's value that held the register before: it is dead here, or `x` takes its place.
        let o = self.owner[r as usize];
        if o != NONE && o != x && self.va[o as usize].home == H_FIXED && self.va[o as usize].reg == r {
            self.seg_out(o);
        }
        if (va.home == H_SLOT || va.home == H_ARG) && self.sv_home[x as usize] == H_NONE {
            self.sv_home[x as usize] = va.home;
            self.sv_off[x as usize] = va.off;
        }
        if va.reg != NOREG && va.reg != r && self.owner[va.reg as usize] == x {
            self.set_owner(va.reg, NONE);
        }
        self.set_owner(r, x);
        // A value made before (in a temporary, in its stack home, in a block the layout put earlier) is the
        // same bits where it goes: it stays zero-extended (`clean`) when it was. One made here is not yet.
        let made = va.reg != NOREG || va.home != H_NONE || self.lv.pos[self.lv.def_blk[x as usize] as usize] < self.pos;
        let w = self.va.index_mut(x as usize);
        w.reg = r;
        w.home = H_FIXED;
        w.dirty = false;
        w.clean = made && va.clean;
    }

    /// Whether segment value `x`, in its register over all of its live blocks (`lv::Live::seg_past`), lives
    /// past instruction `i` of the current block: a later instruction of the block reads it, or a block the
    /// block's edges enter holds it from its start.
    pub(package) const fn seg_lives_past(self: &Self, x: u32, i: u32) bool {
        let l = self.lv.read_last(x, self.pos);
        if l != NONE && l > i {
            return true;
        }
        let b = self.b();
        let bk = b.blocks[self.lv.order[self.pos as usize] as usize];
        let t = b.insts[(bk.start + bk.len - 1) as usize];
        for e in 0..edge_count(t) {
            let k = b.edge_target(edge_of(b, t, e));
            if self.lv.def_blk[x as usize] != k && self.lv.seg_of(x, self.lv.pos[k as usize]) != NONE {
                return true;
            }
        }
        if self.lv.sunk_at.len() > self.pos as usize + 1 {
            for j in self.lv.sunk_at[self.pos as usize]..self.lv.sunk_at[self.pos as usize + 1] {
                if self.lv.seg_x[self.lv.sunk_s[j as usize] as usize] == x {
                    return true;
                }
            }
        }
        return false;
    }

    /// The stack slot of segment value `x`, made when it has no stack home yet: its offset.
    pub(package) const fn seg_slot(self: &mut Self, x: u32) i32 {
        if self.sv_home[x as usize] == H_NONE {
            let n = type_bytes(self.xty(x), self.ptr);
            self.sv_off[x as usize] = self.slot_alloc(n, n) as i32;
            self.sv_home[x as usize] = H_SLOT;
        }
        return self.sv_off[x as usize];
    }

    /// Whether caller-saved segment value `x` can reload after a call without a pre-call save store
    /// (it is rematerializable, an immutable stack argument, or already written to its dedicated slot).
    pub(package) const fn can_reload_scratch(self: &Self, x: u32) bool {
        if x as usize >= self.sv_home.len() {
            return false;
        }
        let h = self.sv_home[x as usize];
        return h == H_REMAT || h == H_ARG || h == H_SLOT && self.sv_written[x as usize];
    }
}

/// A body of at most this many instructions counts as one loop (`copy_levels`).
pub(package) const COPY_SMALL: usize = 64;

/// Bodies larger than this are not cloned into `.base`/`.l<k>` scalar feature copies (`copy_levels`):
/// duplicating multi-kilobyte functions for a few scalar bit-ops bloats `.text` and I-cache.
pub(package) const COPY_MAX: usize = 384;

/// A body gets a run-time copy for a level when the level's flags save at least one instruction in this
/// many of one of its loops (`copy_levels`): the copy's size against the time it saves.
pub(package) const COPY_GAIN: usize = 8;

/// The levels (1-based, `Package.copy_flags`) body `b` of `p` gets a run-time copy for, lowest first, into
/// `out`: each level whose flags beyond the last copy's (the body's own at first) save instructions
/// (`differs` of an instruction and those flags: the instructions it saves) where it pays: one in
/// COPY_GAIN of the body, when it has at most COPY_SMALL instructions, or of one of its loops (`loops_of`;
/// a copy of a large body for a change outside its loops, or rare in them, costs its size for little
/// time). None for a naked body, or one that reads the level byte `__sc_simd_lv` itself (a
/// function with copies of its vector code picks one in its prologue).
pub(package) fn copy_levels(p: &Package, b: &Body, differs: fn(&Body, Inst, u32) u32, out: &mut Vector<u32>) {
    out.truncate(0);
    if p.copy_flags.len() == 0 || b.naked || b.insts.len() > COPY_MAX {
        return;
    }
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op == O_SYMADDR && p.spell(p.syms[b.syms[t.a as usize] as usize].name) == "__sc_simd_lv" {
            return;
        }
    }
    let small = b.insts.len() <= COPY_SMALL;
    // The loops' blocks, or one set of every block in a small body; per block the instructions the level
    // saves.
    let mut blocks = Vector::<u32>::new();
    let mut ends = Vector::<u32>::new();
    if small {
        for q in 0..b.blocks.len() {
            blocks.push(q as u32);
        }
        ends.push(blocks.len() as u32);
    } else {
        loops_of(b, &mut blocks, &mut ends);
    }
    let mut hits = Vector::<usize>::new();
    let mut have = p.cpu_of(b).flags();
    for k in 0..p.copy_flags.len() {
        let add = p.copy_flags[k] & ~have;
        if add == 0 || ends.len() == 0 {
            continue;
        }
        fill(&mut hits, b.blocks.len(), 0usize);
        for q in 0..b.blocks.len() {
            let bk = b.blocks[q];
            for i in bk.start..bk.start + bk.len {
                hits[q] += differs(b, b.insts[i as usize], add) as usize;
            }
        }
        let mut pays = false;
        let mut from: usize = 0;
        for l in 0..ends.len() {
            let mut size: usize = 0;
            let mut h: usize = 0;
            for x in from..ends[l] as usize {
                size += b.blocks[blocks[x] as usize].len as usize;
                h += hits[blocks[x] as usize];
            }
            pays = pays || h != 0 && size <= COPY_GAIN * h;
            from = ends[l] as usize;
        }
        if pays {
            out.push(k as u32 + 1);
            have |= p.copy_flags[k];
        }
    }
}

/// The loops of `b`, nested ones each on its own, into `blocks` and `ends`: loop `l` is the blocks
/// `blocks[ends[l - 1]..ends[l]]` (from 0 for the first). A loop is a strongly connected set of blocks
/// with more than one block or an edge to itself; the loops inside it are those of the set without its
/// header, the block the search entered it by (Tarjan's algorithm without recursion, then again on each
/// loop without its header: each pass takes each block and edge of the sets it searches once, and a block
/// is in at most as many sets as loops hold it).
pub(package) fn loops_of(b: &Body, blocks: &mut Vector<u32>, ends: &mut Vector<u32>) {
    blocks.truncate(0);
    ends.truncate(0);
    let n = b.blocks.len();
    let mut succ = Vector::<Vector<u32>>::new();
    let mut eds = Vector::<u32>::new();
    for k in 0..n {
        succ.push(Vector::<u32>::new());
        let bk = b.blocks[k];
        if bk.len == 0 {
            continue;
        }
        b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut eds);
        for e in 0..eds.len() {
            succ[k].push(b.edge_target(eds[e]));
        }
    }
    // The set each block is searched in (NONE: in none), the sets to search as ranges of `members`.
    let mut set = Vector::<u32>::new();
    let mut members = Vector::<u32>::new();
    let mut todo = Vector::<(u32, u32, u32)>::new();
    fill(&mut set, n, 0u32);
    for k in 0..n {
        members.push(k as u32);
    }
    todo.push((0u32, 0u32, n as u32));
    let mut sets: u32 = 1;
    let mut index = Vector::<u32>::new();
    let mut low = Vector::<u32>::new();
    let mut on = Vector::<bool>::new();
    let mut next = Vector::<u32>::new();
    fill(&mut index, n, NONE);
    fill(&mut low, n, 0u32);
    fill(&mut on, n, false);
    fill(&mut next, n, 0u32);
    let mut stack = Vector::<u32>::new();
    let mut walk = Vector::<u32>::new();
    let mut comp = Vector::<u32>::new();
    let mut t: usize = 0;
    // Each set is a loop's blocks but its header, or all blocks: at most one set per block and one more.
    while t < todo.len() {
        assert(t <= n + 1, "loops_of: a set per header");
        let (sid, lo, hi) = todo[t];
        t += 1;
        for m in lo..hi {
            let k = members[m as usize] as usize;
            index[k] = NONE;
            next[k] = 0;
        }
        let mut counter: u32 = 0;
        for m in lo..hi {
            let r = members[m as usize] as usize;
            if index[r] != NONE || set[r] != sid {
                continue;
            }
            index[r] = counter;
            low[r] = counter;
            counter += 1;
            stack.push(r as u32);
            on[r] = true;
            walk.push(r as u32);
            while walk.len() != 0 {
                let v = walk[walk.len() - 1] as usize;
                if next[v] as usize < succ[v].len() {
                    let w = succ[v][next[v] as usize] as usize;
                    next[v] += 1;
                    if set[w] != sid {
                        continue;
                    }
                    if index[w] == NONE {
                        index[w] = counter;
                        low[w] = counter;
                        counter += 1;
                        stack.push(w as u32);
                        on[w] = true;
                        walk.push(w as u32);
                    } else if on[w] && index[w] < low[v] {
                        low[v] = index[w];
                    }
                    continue;
                }
                let _ = walk.pop();
                if walk.len() != 0 {
                    let u = walk[walk.len() - 1] as usize;
                    if low[v] < low[u] {
                        low[u] = low[v];
                    }
                }
                if low[v] != index[v] {
                    continue;
                }
                // A component, the stack's blocks down to `v`, its header.
                comp.truncate(0);
                loop {
                    let x = stack.pop().unwrap();
                    on[x as usize] = false;
                    comp.push(x);
                    if x as usize == v {
                        break;
                    }
                }
                let mut cyc = comp.len() > 1;
                for e in 0..succ[v].len() {
                    cyc = cyc || succ[v][e] as usize == v;
                }
                if !cyc {
                    continue;
                }
                for q in 0..comp.len() {
                    blocks.push(comp[q]);
                }
                ends.push(blocks.len() as u32);
                if comp.len() > 1 {
                    // In block order: a search of the set enters each inner loop by its first block, its
                    // header in a layout whose loops start at their headers.
                    comp.sort();
                    let start = members.len() as u32;
                    for q in 0..comp.len() {
                        if comp[q] as usize != v {
                            members.push(comp[q]);
                        }
                    }
                    todo.push((sets, start, members.len() as u32));
                    for q in 0..comp.len() {
                        set[comp[q] as usize] = ast::pick(comp[q] as usize == v, NONE, sets);
                    }
                    sets += 1;
                }
            }
        }
    }
}

pub(package) const OVER_ALL: u32 = NONE - 1;

/// Target primitives shared by `a64gen` and `x64gen` register-home and edge-move helpers.
pub(package) interface RegGen {
    fn cr_ref(self: &Self) &Core;
    fn cr_mut(self: &mut Self) &mut Core;
    fn move_reg(self: &mut Self, ty: u8, dst: u8, src: u8);
    fn materialize(self: &mut Self, x: u32, r: u8);
    fn ld_frame_x(self: &mut Self, ty: u8, r: u8, is_arg: bool, off: i32);
    fn st_sp_x(self: &mut Self, ty: u8, r: u8, off: i32);
    fn sp_reg(self: &Self) u8;
    fn fp_reg(self: &Self) u8;
    fn vreg0(self: &Self) u8;
    fn code_pos(self: &Self) u32;
    fn lay_call(self: &mut Self, t: Inst) bool;
    fn edge_moves(self: &mut Self, e: u32);
    fn goto(self: &mut Self, k: u32, force: bool);
    fn free_temp_reg(self: &mut Self, vreg: bool, forbid: u64) u8;
}

pub(package) fn spill<G: RegGen>(g: &mut G, x: u32) {
    let va = g.cr_ref().va[x as usize];
    if va.reg == NOREG || !va.dirty {
        return;
    }
    let t = g.cr_ref().xty(x);
    let n = type_bytes(t, g.cr_ref().ptr);
    if va.home == H_NONE {
        let px = step_slot(g.cr_ref().b(), &g.cr_ref().lv, &g.cr_ref().va, x);
        let cr = g.cr_mut();
        let off = if px != NONE {
            cr.shared.push(ast::pick(cr.lv.end[x as usize] >= cr.lv.end[px as usize], px, x));
            cr.va[px as usize].off as u32
        } else {
            cr.slot_alloc(n, type_align(t, cr.ptr))
        };
        cr.va.index_mut(x as usize).home = H_SLOT;
        cr.va.index_mut(x as usize).off = off as i32;
    }
    let off = g.cr_ref().va[x as usize].off;
    g.st_sp_x(t, va.reg, off);
    g.cr_mut().va.index_mut(x as usize).dirty = false;
}

pub(package) fn evict<G: RegGen>(g: &mut G, r: u8) {
    let x = g.cr_ref().owner[r as usize];
    if x == NONE {
        return;
    }
    let va = g.cr_ref().va[x as usize];
    if va.home == H_FIXED {
        return;
    }
    if va.dirty && (g.cr_ref().live_on(x) || g.cr_ref().read_now(x)) {
        spill(g, x);
    }
    let cr = g.cr_mut();
    cr.va.index_mut(x as usize).reg = NOREG;
    cr.va.index_mut(x as usize).dirty = false;
    cr.set_owner(r, NONE);
}

pub(package) fn vacate_temp<G: RegGen>(g: &mut G, r: u8) {
    let o = g.cr_ref().owner[r as usize];
    if o == NONE || g.cr_ref().va[o as usize].home == H_FIXED {
        return;
    }
    if !g.cr_ref().live_on(o) && (g.cr_ref().stepping || !g.cr_ref().read_now(o)) {
        let cr = g.cr_mut();
        cr.va.index_mut(o as usize).reg = NOREG;
        cr.va.index_mut(o as usize).dirty = false;
        cr.set_owner(r, NONE);
        return;
    }
    evict(g, r);
}

pub(package) fn relocate_temp<G: RegGen>(g: &mut G, r: u8, forbid: u64) bool {
    let o = g.cr_ref().owner[r as usize];
    if o == NONE || g.cr_ref().va[o as usize].home == H_FIXED || g.cr_ref().va[o as usize].reg != r {
        return false;
    }
    let vreg = r >= g.vreg0();
    let r2 = g.free_temp_reg(vreg, forbid | bit(r));
    if r2 == NOREG {
        return false;
    }
    let ty = g.cr_ref().xty(o);
    g.move_reg(ty, r2, r);
    let cr = g.cr_mut();
    cr.set_owner(r, NONE);
    cr.set_owner(r2, o);
    cr.va.index_mut(o as usize).reg = r2;
    return true;
}

pub(package) fn vacate_live<G: RegGen>(g: &mut G, r: u8, forbid: u64) {
    let o = g.cr_ref().owner[r as usize];
    if o == NONE || g.cr_ref().va[o as usize].home == H_FIXED || !g.cr_ref().live_on(o) {
        return;
    }
    let b = g.cr_ref().b();
    let bk = b.blocks[g.cr_ref().lv.order[g.cr_ref().pos as usize] as usize];
    let at_term = g.cr_ref().cur == bk.start + bk.len - 1;
    if at_term && !g.cr_ref().read_now(o) && !g.cr_mut().live_out_any(o) {
        let cr = g.cr_mut();
        cr.va.index_mut(o as usize).reg = NOREG;
        cr.va.index_mut(o as usize).dirty = false;
        cr.set_owner(r, NONE);
        return;
    }
    if g.cr_ref().va[o as usize].dirty && relocate_temp(g, r, forbid) {
        return;
    }
    evict(g, r);
}

pub(package) fn seg_bind<G: RegGen>(g: &mut G, s: u32) {
    let r = g.cr_ref().seg_reg[s as usize];
    let x = g.cr_ref().lv.seg_x[s as usize];
    if g.cr_ref().owner[r as usize] != x {
        vacate_temp(g, r);
    } else if g.cr_ref().va[x as usize].dirty && g.cr_ref().lv.seg_mem[x as usize] {
        spill(g, x);
    }
    g.cr_mut().seg_in(s);
}

pub(package) fn seg_take<G: RegGen>(g: &mut G, x: u32, entering: bool, over_x: u32, check_over: bool) u8 {
    if !g.cr_ref().lv.seg_val(x) {
        return NOREG;
    }
    let s = g.cr_ref().lv.seg_of(x, g.cr_ref().lv.pos[g.cr_ref().lv.def_blk[x as usize] as usize]);
    if s == NONE {
        return NOREG;
    }
    let r = g.cr_ref().seg_reg[s as usize];
    let b = g.cr_ref().b();
    let ni = b.insts.len();
    if x as usize >= ni && x as usize < ni + b.params.len() {
        if entering {
            seg_bind(g, s);
        }
        return r;
    }
    if x as usize >= ni {
        seg_bind(g, s);
        return r;
    }
    let o = g.cr_ref().owner[r as usize];
    if o != NONE && o != x && g.cr_ref().read_now(o) {
        if check_over {
            let it = b.insts[x as usize];
            if o != over_x && over_x != OVER_ALL && !(lv::over_inst(b, it) && it.a != VNONE && g.cr_ref().vx(it.a) == o) {
                return NOREG;
            }
            g.cr_mut().stepping = true;
        } else if !g.cr_ref().stepping {
            return NOREG;
        }
    }
    let cur = g.cr_ref().cur;
    if x > cur && !g.cr_ref().early(cur, x, r) {
        return NOREG;
    }
    seg_bind(g, s);
    return r;
}

pub(package) fn settle<G: RegGen>(g: &mut G, i: u32) {
    if !g.cr_ref().lv.seg_val(i) || g.cr_ref().lv.uses[i as usize] == 0 {
        return;
    }
    let s = g.cr_ref().lv.seg_of(i, g.cr_ref().pos);
    if s == NONE || g.cr_ref().seg_holds(s) {
        return;
    }
    let r = g.cr_ref().seg_reg[s as usize];
    let va = g.cr_ref().va[i as usize];
    if va.reg != r || g.cr_ref().owner[r as usize] != i {
        g.cr_mut().stepping = true;
        let o = g.cr_ref().owner[r as usize];
        if o != NONE && o != i && va.reg != r && g.cr_ref().va[o as usize].home != H_FIXED && g.cr_ref().va[o as usize].dirty && g.cr_ref().live_on(
            o,
        ) {
            let avoid = if va.reg != NOREG {
                bit(va.reg)
            } else {
                0u64
            };
            let _ = relocate_temp(g, r, avoid);
        }
        vacate_temp(g, r);
        if va.reg != NOREG {
            let ty = g.cr_ref().xty(i);
            g.move_reg(ty, r, va.reg);
        } else {
            g.materialize(i, r);
        }
    }
    g.cr_mut().seg_in(s);
}

pub(package) fn seg_block<G: RegGen>(g: &mut G, q: u32, k: u32) {
    g.cr_mut().seg_leave(q);
    let ni = g.cr_ref().b().insts.len() as u32;
    let nv = ni + g.cr_ref().b().params.len() as u32;
    let a = g.cr_ref().lv.sin_at[q as usize];
    let e = g.cr_ref().lv.sin_at[q as usize + 1];
    for j in a..e {
        let s = g.cr_ref().lv.sin[j as usize];
        let x = g.cr_ref().lv.seg_x[s as usize];
        let r = g.cr_ref().seg_reg[s as usize];
        let was = g.cr_ref().va[x as usize];
        let is_param = x >= ni && x < nv;
        let own = is_param && g.cr_ref().lv.def_blk[x as usize] == k;
        let t = g.cr_ref().xty(x);
        if !g.cr_ref().seg_holds(s) && (is_param || g.cr_ref().lv.def_blk[x as usize] != k) {
            seg_bind(g, s);
            if own && was.home == H_ARG && was.reg == NOREG {
                g.ld_frame_x(t, r, true, was.off);
            }
            if own && was.home == H_SLOT && was.reg == NOREG {
                g.ld_frame_x(t, r, false, was.off);
                continue;
            }
        }
        if own && g.cr_ref().lv.seg_mem[x as usize] && g.cr_ref().sv_home[x as usize] != H_ARG {
            let off = g.cr_mut().seg_slot(x);
            if !g.cr_ref().lv.seg_sink_at(x) {
                g.st_sp_x(t, r, off);
                g.cr_mut().sv_written[x as usize] = true;
            }
        }
    }
}

pub(package) fn seg_store<G: RegGen>(g: &mut G) {
    let i = g.cr_ref().cur;
    if !g.cr_ref().lv.seg_val(i) || !g.cr_ref().lv.seg_mem[i as usize] || g.cr_ref().sv_home[i as usize] == H_REMAT {
        return;
    }
    let va = g.cr_ref().va[i as usize];
    if va.home != H_FIXED || va.reg == NOREG {
        return;
    }
    let off = g.cr_mut().seg_slot(i);
    if !g.cr_ref().lv.seg_sink_at(i) {
        let ty = g.cr_ref().xty(i);
        g.st_sp_x(ty, va.reg, off);
        g.cr_mut().sv_written[i as usize] = true;
    }
}

pub(package) fn seg_edge<G: RegGen>(g: &mut G, e: u32, forbid: u64) {
    if g.cr_ref().lv.segd.len() == 0 {
        return;
    }
    let b = g.cr_ref().b();
    let k = b.edge_target(e);
    let q = g.cr_ref().lv.pos[k as usize] as usize;
    let a = g.cr_ref().lv.sin_at[q];
    let z = g.cr_ref().lv.sin_at[q + 1];
    for j in a..z {
        let s = g.cr_ref().lv.sin[j as usize];
        let x = g.cr_ref().lv.seg_x[s as usize];
        if g.cr_ref().lv.def_blk[x as usize] == k || g.cr_ref().seg_holds(s) {
            continue;
        }
        if g.cr_ref().va[x as usize].dirty && g.cr_ref().lv.seg_mem[x as usize] {
            spill(g, x);
        }
        let r = g.cr_ref().seg_reg[s as usize];
        if g.cr_ref().owner[r as usize] != x {
            vacate_live(g, r, forbid);
        }
    }
}

pub(package) fn spill_live_out<G: RegGen>(g: &mut G) {
    let b = g.cr_ref().b();
    let pos = g.cr_ref().pos;
    let k = g.cr_ref().lv.order[pos as usize];
    let t = b.insts[(b.blocks[k as usize].start + b.blocks[k as usize].len - 1) as usize];
    let ne = edge_count(t);
    let mut m = g.cr_ref().held;
    while m != 0 {
        let r = m.trailing_zeros() as u8;
        m &= m - 1;
        let x = g.cr_ref().owner[r as usize];
        if !g.cr_ref().va[x as usize].dirty || g.cr_ref().lv.end[x as usize] <= pos {
            continue;
        }
        let dp = g.cr_ref().lv.pos[g.cr_ref().lv.def_blk[x as usize] as usize];
        let end = g.cr_ref().lv.end[x as usize];
        let mut need = false;
        for e in 0..ne {
            let sb = b.edge_target(edge_of(b, t, e));
            let sp = g.cr_ref().lv.pos[sb as usize];
            if sp == pos + 1 && g.cr_ref().lv.continues(b, sp) {
                continue;
            }
            need = need || dp < sp && sp <= end && g.cr_mut().lv.live_in_pos(x, sp);
        }
        if need {
            spill(g, x);
        }
    }
}

pub(package) fn param_home<G: RegGen>(g: &mut G, x: u32) {
    param_home_forbid(g, x, 0);
}

fn param_home_forbid<G: RegGen>(g: &mut G, x: u32, forbid: u64) {
    if g.cr_ref().lv.seg_val(x) {
        let s = g.cr_ref().lv.seg_of(x, g.cr_ref().lv.pos[g.cr_ref().lv.def_blk[x as usize] as usize]);
        if s != NONE {
            if !g.cr_ref().stubbing {
                vacate_live(g, g.cr_ref().seg_reg[s as usize], forbid);
            }
            return;
        }
    }
    if g.cr_ref().va[x as usize].home != H_NONE {
        return;
    }
    let t = g.cr_ref().xty(x);
    let px = back_share(g.cr_ref().b(), &g.cr_ref().lv, &g.cr_ref().va, x);
    let cr = g.cr_mut();
    if px != NONE {
        let pva = cr.va[px as usize];
        let va = cr.va.index_mut(x as usize);
        va.home = pva.home;
        va.dirty = false;
        va.off = pva.off;
        cr.shared.push(x);
        return;
    }
    let n = type_bytes(t, cr.ptr);
    let off = cr.slot_alloc(n, type_align(t, cr.ptr));
    cr.va.index_mut(x as usize).home = H_SLOT;
    cr.va.index_mut(x as usize).off = off as i32;
}

pub(package) fn edge_homes<G: RegGen>(g: &mut G, t: Inst) {
    let b = g.cr_ref().b();
    let ni = b.insts.len() as u32;
    let ne = edge_count(t);
    let mut forbid: u64 = 0;
    if g.cr_ref().lv.segd.len() != 0 {
        for e in 0..ne {
            let ed = edge_of(b, t, e);
            if g.cr_ref().lv.late_index(g.cr_ref().lv.order[g.cr_ref().pos as usize], ed) != NONE {
                continue;
            }
            let k = b.edge_target(ed);
            let q = g.cr_ref().lv.pos[k as usize] as usize;
            for j in g.cr_ref().lv.sin_at[q]..g.cr_ref().lv.sin_at[q + 1] {
                let s = g.cr_ref().lv.sin[j as usize];
                let r = g.cr_ref().seg_reg[s as usize];
                if r != SEG_DEAD {
                    forbid |= bit(r);
                }
            }
        }
    }
    for e in 0..ne {
        let ed = edge_of(b, t, e);
        if g.cr_ref().lv.late_index(g.cr_ref().lv.order[g.cr_ref().pos as usize], ed) != NONE {
            continue;
        }
        seg_edge(g, ed, forbid);
        let tb = b.blocks[b.edge_target(ed) as usize];
        for q in 0..tb.param_len as u32 {
            param_home_forbid(g, ni + tb.param_start + q, forbid);
        }
    }
}

pub(package) fn edge_list<G: RegGen>(g: &mut G, e: u32) bool {
    let b = g.cr_ref().b();
    let n = b.edge_nargs(e);
    if n == 0 && !g.cr_ref().seg_enters(e) {
        return false;
    }
    let tb = b.blocks[b.edge_target(e) as usize];
    let ni = b.insts.len() as u32;
    let sp = g.sp_reg();
    let fp = g.fp_reg();
    g.cr_mut().mv.truncate(0);
    for q in 0..n {
        let px = ni + tb.param_start + q;
        param_home(g, px);
        let av = b.edge_arg(e, q);
        let ax = g.cr_ref().vx(av);
        if ax == px && !g.cr_ref().seg_moved(px) {
            continue;
        }
        let t = g.cr_ref().xty(px);
        let pva = g.cr_ref().pva(px);
        let dst = if pva.home == H_FIXED {
            Lc { kind: LC_REG, reg: pva.reg, off: 0, val: px }
        } else {
            Lc { kind: LC_MEM, reg: sp, off: pva.off, val: px }
        };
        let src = loc_of(&g.cr_ref().va, ax, sp, fp);
        let ava = g.cr_ref().va[ax as usize];
        if src.kind == dst.kind && src.reg == dst.reg && src.off == dst.off && src.kind != LC_VAL || dst.kind == LC_MEM && ava.home == H_SLOT && ava.off == dst.off && !ava.dirty {
            continue;
        }
        let bytes = type_bytes(t, g.cr_ref().ptr);
        g.cr_mut().mv.push(mv(src, dst, is_v(t) || in_mem(t), bytes));
    }
    let cr = g.cr_mut();
    let mut mv = replace(&mut cr.mv, Vector::<Mv>::new());
    cr.seg_moves(e, sp, fp, &mut mv);
    cr.mv = mv;
    return true;
}

pub(package) fn spill_around_call<G: RegGen>(g: &mut G, mut m: u64, keep: &Vector<u32>, back: bool) {
    while m != 0 {
        let r = m.trailing_zeros() as u8;
        m &= m - 1;
        let x = g.cr_ref().owner[r as usize];
        if g.cr_ref().va[x as usize].home == H_FIXED {
            continue;
        }
        let mut kept = false;
        for k in 0..keep.len() {
            kept = kept || keep[k] == x;
        }
        if back && g.cr_ref().live_on(x) || !kept && g.cr_ref().read_now(x) {
            spill(g, x);
        }
        if !kept {
            let cr = g.cr_mut();
            cr.va.index_mut(x as usize).reg = NOREG;
            cr.va.index_mut(x as usize).dirty = false;
            cr.set_owner(r, NONE);
        }
    }
    let cr = g.cr_mut();
    cr.lock = 0;
    cr.tmps = 0;
}

pub(package) fn late_stubs<G: RegGen>(g: &mut G) {
    let cr = g.cr_mut();
    cr.stubs_out = true;
    cr.stubbing = true;
    let nb = cr.b().blocks.len();
    let nlv = cr.late_va.len();
    let mut cur = Vector::<Va>::with_capacity(nlv);
    for j in 0..nlv {
        let (x, va) = cr.late_va[j];
        cur.push(cr.va[x as usize]);
        let w = cr.va.index_mut(x as usize);
        *w = va;
        w.dirty = false;
        if va.home != H_FIXED {
            w.reg = NOREG;
        }
    }
    let mut arg_cur = Vector::<(u32, Va)>::new();
    let nl = cr.lv.late.len();
    for q in 0..nl {
        let e = cr.lv.late[q] as u32;
        let b = cr.b();
        for a in 0..b.edge_nargs(e) {
            let ax = cr.vx(b.edge_arg(e, a));
            let va = cr.va[ax as usize];
            if va.home != H_REMAT || va.reg != NOREG {
                arg_cur.push((ax, va));
                cr.va.set(ax as usize, Va { reg: NOREG, home: H_REMAT, dirty: false, clean: false, off: 0 });
            }
        }
    }
    for q in 0..nl {
        let e = g.cr_ref().lv.late[q] as u32;
        let mut same = NONE;
        for p in 0..q {
            if same == NONE && same_edge(g.cr_ref().b(), g.cr_ref().lv.late[p] as u32, e) {
                same = p as u32;
            }
        }
        if same != NONE {
            let v = g.cr_ref().blk_at[nb + same as usize];
            g.cr_mut().blk_at[nb + q] = v;
            continue;
        }
        let at = g.code_pos();
        g.cr_mut().blk_at[nb + q] = at;
        g.edge_moves(e);
        let tg = g.cr_ref().b().edge_target(e);
        g.goto(tg, true);
    }
    let cr2 = g.cr_mut();
    for j in 0..arg_cur.len() {
        cr2.va.set(arg_cur[j].0 as usize, arg_cur[j].1);
    }
    for j in 0..nlv {
        cr2.va.set(cr2.late_va[j].0 as usize, cur[j]);
    }
    cr2.stubbing = false;
}

/// Compiler-rt helper name for an i128 float conversion (`O_SITOFP`, `O_UITOFP`, `O_FPTOSI`, `O_FPTOUI`).
pub(package) const fn rt128_conv(op: u8, from: u8, to: u8) str<'static> {
    let d = to == T_F64;
    let fd = from == T_F64;
    if op == O_SITOFP {
        return ast::pick(d, "__floattidf", "__floattisf");
    }
    if op == O_UITOFP {
        return ast::pick(d, "__floatuntidf", "__floatuntisf");
    }
    if op == O_FPTOSI {
        return ast::pick(fd, "__fixdfti", "__fixsfti");
    }
    return ast::pick(fd, "__fixunsdfti", "__fixunssfti");
}

/// Compiler-rt helper name for i128 multiply/divide/remainder (`O_MUL`, `O_SDIV`..`O_UREM`).
pub(package) const fn rt128_arith(op: u8) str<'static> {
    if op == O_MUL {
        return "__multi3";
    }
    if op == O_SDIV {
        return "__divti3";
    }
    if op == O_UDIV {
        return "__udivti3";
    }
    return ast::pick(op == O_SREM, "__modti3", "__umodti3");
}

/// Sign- or zero-extend the low `bits` bits of constant `k` to 32 bits.
pub(package) const fn extend_const(k: u64, signed: bool, bits: u32) u64 {
    let lo = k & (1u64 << bits as u64) - 1;
    let neg = signed && (lo >> (bits - 1) as u64 & 1) != 0;
    return ast::pick(neg, lo | 0xFFFFFFFF << bits as u64 & 0xFFFFFFFF, lo);
}

/// Whether call `t` (whose layout is in `cr.lay`) passes entry parameter `k` (`e0` = entry `param_start`)
/// by value in registers with the exact same aggregate parts as `pl` in `cr.self_lay`.
pub(package) const fn same_agg_parts(cr: &Core, t: Inst, k: u32, e0: u32, pl: ab::ALoc) bool {
    let b = cr.b();
    let mut same = false;
    for j in 0..b.pool[t.b as usize] {
        let cl = cr.lay.locs[j as usize];
        if b.pool[(t.c + j) as usize] != (VPARAM | e0 + k) || (b.pool[(t.b + 3 + j) as usize] & AGG) == 0 || cl.kind != ab::L_REG || cl.n != pl.n {
            continue;
        }
        same = true;
        for p in 0..pl.n as u32 {
            let pa = cr.lay.parts[(cl.p0 + p) as usize];
            let ps = cr.self_lay.parts[(pl.p0 + p) as usize];
            same = same && pa.off == ps.off && pa.size == ps.size && pa.v == ps.v;
        }
    }
    return same;
}

/// The argument index of intrinsic call `t` (whose layout is in `cr.lay`) that arrives in the same whole
/// vector register `pr` as its result, or `(NONE, 0)`.
pub(package) const fn call_over_arg(cr: &Core, t: Inst) (u32, u32) {
    let b = cr.b();
    let rl = cr.lay.ret;
    if !cr.lay.whole_vreg(rl, t.ty) {
        return (NONE, 0);
    }
    let pr = cr.lay.parts[rl.p0 as usize].reg as u32;
    let np = b.pool[t.b as usize];
    for k in 0..np {
        let loc = cr.lay.locs[k as usize];
        let v = b.pool[(t.c + k) as usize];
        if cr.lay.whole_vreg(loc, cr.vt(v)) && cr.lay.parts[loc.p0 as usize].reg as u32 == pr {
            return (k, pr);
        }
    }
    return (NONE, pr);
}

/// Mark relay-eliminated slots, compute per-slot alignment (`a16` optional extra 16-byte alignment),
/// update `cr.max_align`, and place all live slots starting at `out`.
pub(package) fn slot_layout(cr: &mut Core, out: u32, a16: []bool) u32 {
    let b = cr.b();
    fill(&mut cr.rslot, b.slots.len(), false);
    for i in 0..b.insts.len() {
        if cr.rload[i] != 0 {
            let t = b.insts[i];
            cr.rslot[b.insts[b.pool[(t.c + b.pool[t.b as usize]) as usize] as usize].a as usize] = true;
        }
    }
    fill(&mut cr.lv.slot_al, b.slots.len(), 0);
    for k in 0..b.slots.len() {
        if cr.rslot[k] || cr.lv.relays_slot(b, k as u32) {
            continue;
        }
        let mut al = 1u32 << b.slots[k].align_log2 as u32;
        if k < a16.len() && a16[k] && al < 16 {
            al = 16;
        }
        if al > cr.max_align {
            cr.max_align = al;
        }
        cr.lv.slot_al.set(k, al);
    }
    if b.sig != NONE {
        let np = b.pool[b.sig as usize];
        for k in 0..np {
            let pt = b.pool[(b.sig + 3 + k) as usize];
            if (pt & AGG) != 0 && k < cr.self_lay.locs.len() as u32 && cr.self_lay.locs[k as usize].kind == ab::L_REG {
                let (_, al) = ab::size_align(b, pt, cr.ptr);
                if al > cr.max_align {
                    cr.max_align = al;
                }
            }
        }
        let rt = b.pool[b.sig as usize + 2];
        if (rt & AGG) != 0 && cr.self_lay.ret.kind != ab::L_SRET {
            let (_, al) = ab::size_align(b, rt, cr.ptr);
            if al > cr.max_align {
                cr.max_align = al;
            }
        }
    }
    let top = cr.lv.place_slots(cr.p(), cr.b(), out, &mut cr.slot_off);
    if cr.cg_verify {
        let err = cgv::verify_slot_layout_with(cr.b(), &cr.lv, out, top, &cr.slot_off, &mut cr.vscratch);
        assert(err.len() == 0, err);
    }
    return top;
}

/// Record uses of instruction `i` and (for terminators) its edge parameters on `cr`.
pub(package) fn begin_uses(cr: &mut Core, i: u32) {
    let a = cr.lv.ua[i as usize];
    let end = a + cr.lv.un[i as usize];
    for k in a..end {
        let x = cr.vx(cr.lv.uv[k as usize]);
        cr.use_once(x);
    }
    let t = cr.b().insts[i as usize];
    if is_terminator(t.op) {
        lv::each_edge_param(cr.b(), t, &mut cr.wparams);
        for k in 0..cr.wparams.len() {
            let x = cr.wparams[k];
            cr.use_once(x);
        }
    }
}

/// Expand `%`-substitutions in inline assembly template `tpl` into `text` using `fmt_op`.
/// Returns an empty string on success, or the refusal reason on failure.
pub(package) fn format_asm_tpl(
    i: u32,
    tpl: str,
    no: u32,
    n: u32,
    allow_p: bool,
    cls: &Vector<u8>,
    reg: &Vector<u8>,
    tys: &Vector<u8>,
    imm: &Vector<i64>,
    fmt_op: fn(&mut String, u8, u8, u8, i64, u8, bool) bool,
    text: &mut String,
) str<'static> {
    let mut j: usize = 0;
    while j < tpl.len() {
        let ch = tpl.byte_at(j);
        j += 1;
        if ch != b'%' || j >= tpl.len() {
            text.push_byte(ch);
            continue;
        }
        let c2 = tpl.byte_at(j);
        if c2 == b'%' {
            text.push_byte(b'%');
            j += 1;
            continue;
        }
        if c2 == b'=' {
            text.push_u64(i);
            j += 1;
            continue;
        }
        let mut md: u8 = 0;
        if c2 >= b'a' && c2 <= b'z' || allow_p && c2 == b'P' {
            md = c2;
            j += 1;
        }
        let st = j;
        let mut k: u32 = 0;
        while j < tpl.len() && tpl.byte_at(j) >= b'0' && tpl.byte_at(j) <= b'9' {
            k = k * 10 + (tpl.byte_at(j) - b'0') as u32;
            j += 1;
        }
        if j == st || k >= n {
            return "an asm template names an operand it does not have";
        }
        if !fmt_op(text, cls[k as usize], reg[k as usize], tys[k as usize], imm[k as usize], md, k < no) {
            return "an asm operand modifier this generator does not take";
        }
    }
    return "";
}

pub(package) fn seed_left(cr: &mut Core, k: u32, at: u32, n_arr: usize) {
    if at != cr.blk_at[k as usize] {
        return;
    }
    let mut any = false;
    for j in 0..cr.left.len() {
        let (lk, r, x) = cr.left[j];
        if lk != k {
            continue;
        }
        if !any {
            fill(&mut cr.arrived, n_arr, NONE);
            any = true;
        }
        cr.arrived[r as usize] = x;
    }
    if any {
        cr.arr_at = at;
        cr.arr_blk = k;
    }
}

pub(package) fn record_left(cr: &mut Core, k: u32, max_reg: u8) {
    if cr.lv.npred[k as usize] != 1 {
        return;
    }
    for i in 0..cr.mv.len() {
        let m = cr.mv[i];
        let mut kept = m.src.kind == LC_REG && m.src.reg <= max_reg && m.dst.kind == LC_REG && m.dst.val != NONE;
        for j in 0..cr.mv.len() {
            kept = kept && !(cr.mv[j].dst.kind == LC_REG && cr.mv[j].dst.reg == m.src.reg);
        }
        if kept {
            cr.left.push((k, m.src.reg, m.dst.val));
        }
    }
}

pub(package) const fn frame_moves(mv: &Vector<Mv>, cs: u64) bool {
    for i in 0..mv.len() {
        let m = mv[i];
        if m.src.kind == LC_MEM || m.dst.kind == LC_MEM || m.dst.kind == LC_REG && (bit(m.dst.reg) & cs) != 0 {
            return true;
        }
    }
    return false;
}

// Pull into `cr.lv.after` every non-entry warm block that can reach `after` and cannot reach any warm
// function exit (`O_RET`/`O_TRAP`/`O_UNREACHABLE`) without entering `after`. Never moves entry block 0
// or any block inside a loop headed by block 0.
pub(package) fn shrink_close_after(cr: &mut Core) {
    let b = cr.b();
    let nb = b.blocks.len();
    if cr.lv.after.len() != nb || nb == 0 || cr.lv.after[0] {
        return;
    }
    let mut can_exit = Vector::<bool>::new();
    let mut can_after = Vector::<bool>::new();
    let mut w_exit = Vector::<u32>::new();
    let mut w_after = Vector::<u32>::new();
    let mut es = Vector::<u32>::new();
    can_exit.resize_default(nb);
    can_after.resize_default(nb);
    for k in 0..nb {
        if cr.lv.rpo[k] == NONE || cr.lv.after[k] {
            continue;
        }
        let bk = b.blocks[k];
        b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut es);
        if es.len() == 0 {
            can_exit.set(k, true);
            w_exit.push(k as u32);
        } else {
            for e in 0..es.len() {
                if cr.lv.after[b.edge_target(es[e]) as usize] {
                    can_after.set(k, true);
                    w_after.push(k as u32);
                    break;
                }
            }
        }
    }
    while let Some(k) = w_exit.pop() {
        let p0 = cr.lv.pat[k as usize] as usize;
        let p1 = cr.lv.pat[k as usize + 1] as usize;
        for pi in p0..p1 {
            let p = cr.lv.preds[pi] as usize;
            if cr.lv.rpo[p] != NONE && !cr.lv.after[p] && !can_exit[p] {
                can_exit.set(p, true);
                w_exit.push(p as u32);
            }
        }
    }
    if !can_exit[0] {
        return;
    }
    while let Some(k) = w_after.pop() {
        let p0 = cr.lv.pat[k as usize] as usize;
        let p1 = cr.lv.pat[k as usize + 1] as usize;
        for pi in p0..p1 {
            let p = cr.lv.preds[pi] as usize;
            if cr.lv.rpo[p] != NONE && !cr.lv.after[p] && !can_after[p] {
                can_after.set(p, true);
                w_after.push(p as u32);
            }
        }
    }
    for k in 1..nb {
        if cr.lv.rpo[k] != NONE && !cr.lv.after[k] && !can_exit[k] && can_after[k] && (cr.lv.inner[k] == NONE || !cr.lv.in_loop(
            0,
            k as u32,
        )) {
            cr.lv.after.set(k, true);
        }
    }
}

// When shrink-wrapping's register plan fails with `homeless` values in warm blocks (e.g., an inlined
// loop or high-pressure block after a chain of early-return checks), expand `after` to absorb those
// non-entry warm blocks and re-check profitability (`frame_pays` and `frame_half`).
pub(package) fn shrink_expand_homeless(cr: &mut Core, xscr: u64, xcap: u32) bool {
    let b = cr.b();
    let nb = b.blocks.len();
    if cr.lv.after.len() != nb || nb == 0 || cr.lv.after[0] {
        return false;
    }
    let mut framed = Vector::<bool>::new();
    framed.extend_copy(&cr.lv.after);
    let ni = b.insts.len();
    let mut added = false;
    let mut entry_homeless = false;
    let mut entry_max_end: u32 = 0;
    for x in 0..cr.lv.end.len() {
        let d = cr.lv.def_blk[x];
        let held = x < cr.lv.segd.len() && cr.lv.segd[x] && !cr.lv.seg_mem[x];
        let active = cr.lv.uses[x] != 0 && !(x < ni && cr.lv.pfold[x]);
        if (cr.want[x] & (lv::WANT_CALLEE | lv::WANT_SCRATCH)) != 0 && !held && active && d != NONE && cr.lv.pos[d as usize] != NONE && !cr.lv.after[d as usize] {
            if d != 0 {
                if !framed[d as usize] {
                    framed.set(d as usize, true);
                    added = true;
                }
            } else {
                entry_homeless = true;
                if cr.lv.end[x] > entry_max_end {
                    entry_max_end = cr.lv.end[x];
                }
            }
        }
    }
    if entry_homeless {
        for k in 1..nb {
            let q = cr.lv.pos[k];
            if q == NONE || framed[k] || q > entry_max_end {
                continue;
            }
            let in_non_entry_loop = cr.lv.inner[k] != NONE && !cr.lv.in_loop(0, k as u32);
            let pressure = q as usize < cr.lv.bmask.len() && (cr.lv.bmask[q as usize] & xscr).count_ones() as u32 + 1 >= xcap;
            if in_non_entry_loop || pressure {
                framed.set(k, true);
                added = true;
            }
        }
    }
    if !added {
        return false;
    }
    cr.lv.set_after(b, &framed);
    shrink_close_after(cr);
    if cr.lv.after[0] {
        cr.lv.after.truncate(0);
        return false;
    }
    let into = cr.lv.after_into(b);
    let out = cr.lv.after_out(b);
    if !cr.lv.frame_pays(into, 0) || !cr.lv.frame_half(into, out) {
        cr.lv.after.truncate(0);
        return false;
    }
    return true;
}

pub(package) fn shrink_eval(
    cr: &mut Core,
    framed: &Vector<bool>,
    warm: &Vector<u32>,
    more: bool,
    width: u32,
    relayout: bool,
) (bool, bool) {
    let b = cr.b();
    let pkg = cr.p();
    cr.lv.set_after(b, framed);
    shrink_close_after(cr);
    if warm.len() == 0 {
        return (true, false);
    }
    let into = cr.lv.after_into(b);
    let out = cr.lv.after_out_for(b, width);
    if cr.lv.frame_half_for(into, out, width) {
        return (true, false);
    }
    if !cr.lv.frame_pays(into, 0) {
        cr.lv.after.truncate(0);
        return (false, false);
    }
    if more {
        cr.lv.after.truncate(0);
        return (false, false);
    }
    if relayout {
        cr.lv.after.truncate(0);
        cr.lv.relayout(b);
    } else if cr.lv.end.len() == 0 {
        cr.lv.ranges(b);
    }
    let mut around: u64 = 0;
    let mut most: u32 = 0;
    for q in 0..warm.len() {
        let d = cr.lv.def_blk[warm[q] as usize];
        let n = cr.lv.lives_across(pkg, b, d, warm[q]);
        around += cr.lv.around_cost(d, n, width);
        most = most.max(n);
    }
    if !cr.lv.frame_pays(into, around) && !cr.lv.frame_keeps(into, out, most, width) {
        if !relayout {
            cr.lv.after.truncate(0);
        }
        return (false, relayout);
    }
    if relayout {
        cr.lv.set_after(b, framed);
        shrink_close_after(cr);
    }
    return (true, false);
}

pub(package) const fn next_ret_reg(cr: &Core, v: Value, fv: bool, vv: bool, v0: u8) u8 {
    let rl = cr.self_lay.ret;
    if rl.kind == ab::L_REG && rl.n == 1 && cr.self_lay.parts[rl.p0 as usize].v == fv && (!vv || cr.self_lay.whole_vreg(
        rl,
        cr.vt(v),
    )) {
        return cr.self_lay.parts[rl.p0 as usize].reg + ast::pick(fv, v0, 0);
    }
    return NOREG;
}

pub(package) const fn next_call_reg(cr: &Core, lay: &ab::CallLayout, t: Inst, v: Value, fv: bool, vv: bool, v0: u8) u8 {
    let b = cr.b();
    let np = b.pool[t.b as usize];
    let nops = np + ((b.pool[t.b as usize + 2] & AGG) != 0) as u32;
    let mut r = NOREG;
    for k in 0..nops {
        if b.pool[(t.c + k) as usize] != v {
            continue;
        }
        if r != NOREG || k == np || lay.locs[k as usize].kind != ab::L_REG || lay.locs[k as usize].n != 1 || (b.pool[(t.b + 3 + k) as usize] & AGG) != 0 {
            return NOREG;
        }
        let pa = lay.parts[lay.locs[k as usize].p0 as usize];
        if pa.v != fv || vv && !lay.whole_vreg(lay.locs[k as usize], cr.vt(v)) {
            return NOREG;
        }
        r = pa.reg + ast::pick(fv, v0, 0);
    }
    return r;
}

pub(package) fn vec_use_mem(cr: &mut Core, t: Inst, call: bool) bool {
    lv::each_use(cr.b(), t, &mut cr.uses);
    let mut whole = true;
    for k in 0..cr.uses.len() {
        let u = cr.uses[k];
        if t.op == O_STORE && u == t.b || call && cr.whole_arg(t, u) {
            continue;
        }
        let x = cr.vx(u);
        if x != NONE && is_vec(cr.xty(x)) {
            cr.vmem[x as usize] = true;
            whole = false;
        }
    }
    return whole;
}

/// Reset per-body call-table arrays and compute `cr.tick` for `(pre, can)`.
pub(package) fn call_tables_init(cr: &mut Core, aux: &mut Vector<u32>, pre: u32, can: u32) {
    let b = cr.b();
    let ni = b.insts.len();
    fill(&mut cr.cpre, ni + 1, 0);
    fill(aux, ni + 1, 0);
    cr.rarec.truncate(0);
    cr.rarec.resize_default(ni);
    fill(&mut cr.cret, ni, false);
    tick_calls(b, &cr.lv, pre, can, &mut cr.tick);
}

/// Reserve stack canary (if protected) and return updated stack offset `at`.
pub(package) const fn frame_canary(cr: &mut Core, at0: u32) u32 {
    let mut at = at0;
    cr.canary = -1;
    if cr.prot {
        at = at + 7 & ~7u32;
        cr.canary = at;
        at += 8;
    }
    return at;
}

extend Core {
    /// Whether `v` is proven zero-extended in its physical register (`need64`: bits `bits..63`, else `bits..31`).
    pub(package) const fn is_clean_z(self: &Self, v: Value, need64: bool) bool {
        if v == VNONE {
            return false;
        }
        if (v & VFLAG) != 0 {
            return true;
        }
        if self.clean_z.len() == 0 {
            return false;
        }
        let x = if (v & VPARAM) != 0 {
            self.b().insts.len() + (v & ~VPARAM) as usize
        } else {
            v as usize
        };
        if x >= self.clean_z.len() {
            return false;
        }
        return self.clean_z[x] >= ast::pick(need64, 2u8, 1u8);
    }

    /// Forward CFG fixpoint over SSA values `0..nv`: `clean_z[x]` is `2` when bits `bits..63` are
    /// guaranteed zero in every physical register holding `x`, `1` when bits `bits..31` are guaranteed
    /// zero, else `0`. Sound for ARM64 (`a64 = true`) and x86-64 (`a64 = false`, where same-block
    /// `bytes_only` `O_ICMP` uses raw `setcc` and `O_SELECT` uses 64-bit `cmovq`).
    pub(package) fn plan_clean_z(self: &mut Self, a64: bool) {
        let b = self.b();
        let ni = b.insts.len();
        let nv = ni + b.params.len();
        fill(&mut self.clean_z, nv, 0u8);
        if nv == 0 {
            return;
        }
        let nb = b.blocks.len();
        // 1. Entry parameters (`arrived_ext`) and optimistic init for reachable non-entry narrow VPARAMs.
        let e0 = b.blocks[0];
        for q in 0..e0.param_len as usize {
            let p = e0.param_start as usize + q;
            let v = VPARAM | p as u32;
            if self.arrived_ext(v, false) {
                self.clean_z[ni + p] = 1;
            }
        }
        for k in 1..nb {
            if self.lv.pos[k] == NONE || self.lv.pat[k] == self.lv.pat[k + 1] {
                continue;
            }
            let bk = b.blocks[k];
            for q in 0..bk.param_len as usize {
                let p = bk.param_start as usize + q;
                let ty = b.params[p];
                if ty == T_I8 || ty == T_I16 {
                    self.clean_z[ni + p] = 2;
                }
            }
        }
        // 2. Base instructions whose ARM64 emission unconditionally produces zero-extended narrow results.
        let mut is_taken = Vector::<bool>::new();
        is_taken.resize_default(ni);
        for q in 0..self.taken.len() {
            let ti = (self.taken[q] as u32) as usize;
            if ti < ni {
                is_taken[ti] = true;
            }
        }
        // Aggregate call results relayed in registers (`relay_result`) push their following `O_LOAD`s
        // onto `taken` at codegen time and skip `ldrb`/`ldrh`, leaving upper register bits populated
        // with adjacent fields/lanes.
        let rlim = ni.min(self.rload.len());
        for c in 0..rlim {
            let rl = self.rload[c] as usize;
            for k in 1..rl + 1 {
                if c + k < ni {
                    is_taken[c + k] = true;
                }
            }
        }
        let pk = self.p();
        let ext_args = self.lv.ext_args;
        for i in 0..ni {
            let db = self.lv.def_blk[i];
            if db == NONE || self.lv.pos[db as usize] == NONE || self.lv.pfold[i] {
                continue;
            }
            let t = b.insts[i];
            if t.ty != T_I8 && t.ty != T_I16 {
                continue;
            }
            let bits = type_bits(t.ty, self.ptr);
            let mask = (1u64 << bits as u64) - 1;
            let op = t.op;
            if op == O_LOAD {
                let is_part = i < self.lv.part_in.len() && self.lv.part_in[i] != lv::REG_NONE;
                if i as u32 != self.ret_load && !is_taken[i] && !is_part {
                    self.clean_z[i] = 2;
                }
            } else if op == O_FCMP || op == O_UDIV || op == O_UREM || op == O_LSHR {
                self.clean_z[i] = 2;
            } else if op == O_ICMP {
                // On x86-64, same-block `bytes_only` `O_ICMP` emits raw `setcc` without zero-extension.
                if a64 || self.lv.end[i] != self.lv.pos[db as usize] {
                    self.clean_z[i] = 2;
                }
            } else if op == O_ICONST {
                let k = t.b as u64 << 32 | t.a as u64;
                if (k & 0xFFFFFFFFu64 & ~mask) == 0 {
                    self.clean_z[i] = 2;
                }
            } else if op == O_CALL || op == O_CALLIND {
                if ext_args && !(op == O_CALL && self.intrinsic(t.a).len() != 0) {
                    let rt = b.pool[t.b as usize + 2];
                    if (rt & AGG) == 0 && (rt & SIG_SEXT) == 0 {
                        let mut ok = true;
                        if op == O_CALL {
                            let sy = pk.syms[b.syms[t.a as usize] as usize];
                            if sy.def != NONE && pk.bodies[sy.def as usize].naked {
                                ok = false;
                            }
                        }
                        if ok {
                            self.clean_z[i] = 1;
                        }
                    }
                }
            } else if op == O_TRUNC {
                if self.lv.xtrunc[i] {
                    self.clean_z[i] = 2;
                } else if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && !self.lv.pfold[t.a as usize] {
                    let s = b.insts[t.a as usize];
                    let sbits = type_bits(s.ty, self.ptr);
                    if s.op == O_AND && (sbits == 32 || sbits == 64) {
                        let mut k: u64 = 0;
                        let sm = ast::pick(sbits == 64, ~0u64, 0xFFFFFFFFu64);
                        let pf_a = (s.a & (VPARAM | VFLAG)) == 0 && s.a != VNONE && self.lv.pfold[s.a as usize];
                        let pf_b = (s.b & (VPARAM | VFLAG)) == 0 && s.b != VNONE && self.lv.pfold[s.b as usize];
                        if !pf_a && !pf_b && (self.const_of(s.b, &mut k) && (k & sm & ~mask) == 0 || self.const_of(
                            s.a,
                            &mut k,
                        ) && (k & sm & ~mask) == 0) {
                            self.clean_z[i] = 2;
                        }
                    } else if s.op == O_LSHR && (sbits == 32 || sbits == 64) {
                        let mut k: u64 = 0;
                        if self.const_of(s.b, &mut k) && k < sbits as u64 && k >= (sbits - bits) as u64 {
                            self.clean_z[i] = 2;
                        }
                    } else if s.op == O_ZEXT && type_bits(self.vt(s.a), self.ptr) <= bits {
                        self.clean_z[i] = 1;
                    }
                }
            } else if op == O_ZEXT {
                // O_ZEXT from T_I8 -> T_I16 emits uxtb (clean64) or reuses a clean input (downgraded to 1 if input is level 1).
                self.clean_z[i] = 2;
            }
        }
        // 3. Optimistic propagation through O_SELECT, O_AND, O_OR, O_XOR, O_ZEXT, and block parameters.
        for i in 0..ni {
            if self.clean_z[i] != 0 || self.lv.pfold[i] {
                continue;
            }
            let db = self.lv.def_blk[i];
            if db == NONE || self.lv.pos[db as usize] == NONE {
                continue;
            }
            let t = b.insts[i];
            if t.ty != T_I8 && t.ty != T_I16 {
                continue;
            }
            let bits = type_bits(t.ty, self.ptr);
            let mask = (1u64 << bits as u64) - 1;
            let op = t.op;
            if op == O_SELECT {
                let pf_b = (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.lv.pfold[t.b as usize];
                let pf_c = (t.c & (VPARAM | VFLAG)) == 0 && t.c != VNONE && self.lv.pfold[t.c as usize];
                if pf_b || pf_c {
                    continue;
                }
                let mut kb: u64 = 0;
                let mut kc: u64 = 0;
                if self.const_of(t.b, &mut kb) && (kb & mask) == mask || self.const_of(t.c, &mut kc) && (kc & mask) == mask {
                    continue;
                }
                if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                    let ci = b.insts[t.a as usize];
                    if ci.op == O_ICMP && ci.aux >= C_SLT && ci.aux <= C_SGE {
                        continue;
                    }
                }
                self.clean_z[i] = 2;
            } else if op == O_AND || op == O_OR || op == O_XOR {
                let pf_a = (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.lv.pfold[t.a as usize];
                let pf_b = (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.lv.pfold[t.b as usize];
                if !pf_a && !pf_b {
                    self.clean_z[i] = 2;
                }
            }
        }
        let mut converged = false;
        for _ in 0..16u32 {
            let mut changed = false;
            for i in 0..ni {
                let cur = self.clean_z[i];
                if cur == 0 {
                    continue;
                }
                let t = b.insts[i];
                let op = t.op;
                if op != O_SELECT && op != O_AND && op != O_OR && op != O_XOR && op != O_ZEXT {
                    continue;
                }
                let bits = type_bits(t.ty, self.ptr);
                let mask = (1u64 << bits as u64) - 1;
                let mut nxt: u8 = cur;
                if op == O_SELECT {
                    let cb = self.val_clean_level(t.b, mask);
                    let cc = self.val_clean_level(t.c, mask);
                    // ARM64 32-bit `csel wD, wB, wC` zeroes bits 32..63 when both inputs have clean `bits..31`;
                    // x86-64 64-bit `cmovq` preserves the minimum clean level of its two inputs.
                    nxt = if a64 {
                        ast::pick(cb != 0 && cc != 0, 2u8, 0u8)
                    } else {
                        cb.min(cc)
                    };
                } else if op == O_AND {
                    let ca = self.val_clean_level(t.a, mask);
                    let mut cb = self.val_clean_level(t.b, mask);
                    let mut ck: u64 = 0;
                    // On x86-64, `int_op` sign-extends narrow `i8`/`i16` constant `t.b` to `i32` via `imm32_of`,
                    // so constants with the narrow sign bit set have 1s in bits `bits..31` and do not mask them.
                    if !a64 && self.const_of(t.b, &mut ck) && (ck & 1u64 << (bits - 1) as u64) != 0 {
                        cb = 0;
                    }
                    nxt = ast::pick(ca != 0 || cb != 0, 2u8, 0u8);
                } else if op == O_OR || op == O_XOR {
                    let ca = self.val_clean_level(t.a, mask);
                    let mut cb = self.val_clean_level(t.b, mask);
                    let mut ck: u64 = 0;
                    if !a64 && self.const_of(t.b, &mut ck) && (ck & 1u64 << (bits - 1) as u64) != 0 {
                        cb = 0;
                    }
                    nxt = ast::pick(ca != 0 && cb != 0, 2u8, 0u8);
                } else if op == O_ZEXT {
                    let ca = self.val_clean_level(t.a, 0xFF);
                    if ca == 1 {
                        nxt = 1;
                    }
                }
                if nxt < cur {
                    self.clean_z[i] = nxt;
                    changed = true;
                }
            }
            for k in 1..nb {
                if self.lv.pos[k] == NONE || self.lv.pat[k] == self.lv.pat[k + 1] {
                    continue;
                }
                let bk = b.blocks[k];
                if bk.param_len == 0 {
                    continue;
                }
                for q in 0..bk.param_len as usize {
                    let p = bk.param_start as usize + q;
                    let cur = self.clean_z[ni + p];
                    if cur == 0 {
                        continue;
                    }
                    let bits = type_bits(b.params[p], self.ptr);
                    let mask = (1u64 << bits as u64) - 1;
                    let mut mn = cur;
                    for pi in self.lv.pat[k]..self.lv.pat[k + 1] {
                        let pr = self.lv.preds[pi as usize];
                        if self.lv.pos[pr as usize] == NONE {
                            continue;
                        }
                        let pt = term(b, pr);
                        for e in 0..edge_count(pt) {
                            let ed = edge_of(b, pt, e);
                            if b.edge_target(ed) != k as u32 || q >= b.edge_nargs(ed) as usize {
                                continue;
                            }
                            let a = self.lv.arg(b, ed, q as u32);
                            let ca = self.val_clean_level(a, mask);
                            if ca < mn {
                                mn = ca;
                            }
                            if mn == 0 {
                                break;
                            }
                        }
                        if mn == 0 {
                            break;
                        }
                    }
                    if mn < cur {
                        self.clean_z[ni + p] = mn;
                        changed = true;
                    }
                }
            }
            if !changed {
                converged = true;
                break;
            }
        }
        if !converged {
            for k in 1..nb {
                let bk = b.blocks[k];
                for q in 0..bk.param_len as usize {
                    self.clean_z[ni + bk.param_start as usize + q] = 0;
                }
            }
            for i in 0..ni {
                let op = b.insts[i].op;
                if op == O_SELECT || op == O_AND || op == O_OR || op == O_XOR {
                    self.clean_z[i] = 0;
                } else if op == O_ZEXT && self.clean_z[i] > 1 {
                    self.clean_z[i] = 1;
                }
            }
        }
    }

    const fn val_clean_level(self: &Self, v: Value, mask: u64) u8 {
        if v == VNONE {
            return 0;
        }
        if (v & VFLAG) != 0 {
            return 2;
        }
        let mut k: u64 = 0;
        if self.const_of(v, &mut k) {
            return ast::pick((k & 0xFFFFFFFFu64 & ~mask) == 0, 2u8, 0u8);
        }
        let x = if (v & VPARAM) != 0 {
            self.b().insts.len() + (v & ~VPARAM) as usize
        } else {
            v as usize
        };
        if x >= self.clean_z.len() {
            return 0;
        }
        return self.clean_z[x];
    }

    /// Whether `v` is an entry parameter of 8 or 16 bits in a register that the caller extended to 32 bits
    /// as `signed` asks (`lv.ext_args`: Apple arm64).
    pub(package) const fn arrived_ext(self: &Self, v: Value, signed: bool) bool {
        if !self.lv.ext_args || (v & (VPARAM | VFLAG)) != VPARAM {
            return false;
        }
        let b = self.b();
        let k = (v & ~VPARAM) as usize;
        let np = b.pool[b.sig as usize] as usize;
        if k >= np || b.blocks[0].param_start != 0 || k >= b.blocks[0].param_len as usize || self.self_lay.locs[k].kind != ab::L_REG {
            return false;
        }
        let f = b.pool[b.sig as usize + 3 + k];
        let ty = self.vt(v);
        return (ty == T_I8 || ty == T_I16) && (f & AGG) == 0 && (f & SIG_SEXT) != 0 == signed;
    }

    /// Whether address `v` is a slot or frame address no register holds, with its base register and offset.
    pub(package) const fn frame_addr(self: &Self, v: Value, sp: u8, fp: u8, fallback: u8) (bool, u8, i64) {
        let va = self.va[self.vx(v) as usize];
        if va.home == H_SPADDR {
            return (true, sp, va.off);
        }
        if va.home == H_FPADDR {
            return (true, fp, va.off);
        }
        if va.home == H_REMAT && va.reg == NOREG && (v & (VPARAM | VFLAG)) == 0 {
            let it = self.b().insts[v as usize];
            if it.op == O_SLOTADDR && self.salias[it.a as usize] == NONE {
                return (true, sp, self.slot_off[it.a as usize]);
            }
        }
        return (false, fallback, 0);
    }

    /// Populate `salias`, `sahome`, `into_store`, and `ret_load` once entry parameters have homes.
    pub(package) fn init_slot_aliases(self: &mut Self, sret: bool, vreg_max: u32) {
        let b = self.b();
        let ni = b.insts.len() as u32;
        fill(&mut self.salias, b.slots.len(), NONE);
        fill(&mut self.sahome, b.slots.len(), 0);
        self.into_store = NONE;
        self.ret_load = NONE;
        let e0 = b.blocks[0];
        for q in e0.param_start..e0.param_start + e0.param_len as u32 {
            let x = ni + q;
            let h = self.va[x as usize].home;
            let ty = self.xty(x);
            if in_mem(ty) && !(is_vec(ty) && type_bytes(ty, self.ptr) <= vreg_max) && (h == H_REF || h == H_ARG) {
                let s = self.slot_alias(x);
                if s != NONE && self.salias[s as usize] == NONE {
                    self.salias.set(s as usize, x);
                    self.sahome.set(s as usize, h as u64 << 32 | (self.va[x as usize].off as u32) as u64);
                }
            }
        }
        if sret {
            let (s, l) = self.result_slot();
            if s != NONE && self.salias[s as usize] == NONE {
                let lty = b.insts[l as usize].ty;
                if !(is_vec(lty) && type_bytes(lty, self.ptr) <= vreg_max) {
                    self.salias.set(s as usize, SLOT_RET);
                    self.ret_load = l;
                }
            }
        }
    }

    /// Whether store `t` at instruction `i` writes into a slot already holding the value (`into_store` or `salias`).
    pub(package) const fn is_alias_store(self: &Self, i: u32, t: Inst) bool {
        if i == self.into_store {
            return true;
        }
        if (t.a & (VPARAM | VFLAG)) == 0 && self.b().insts[t.a as usize].op == O_SLOTADDR {
            let x = self.salias[self.b().insts[t.a as usize].a as usize];
            if x != NONE && x != SLOT_RET && x == self.vx(t.b) {
                return true;
            }
        }
        return false;
    }

    /// Stack offset for a non-aggregate `L_SRET` call result, targeting the following store's slot when possible.
    pub(package) fn call_result_into(self: &mut Self, i: u32) i64 {
        let (j, s) = self.result_into(i);
        if s != NONE {
            self.into_store = j;
            let x = self.vx(i);
            self.va.index_mut(x as usize).home = H_SLOT;
            self.va.index_mut(x as usize).off = self.slot_off[s as usize] as i32;
            self.shared.push(x);
            return self.slot_off[s as usize];
        }
        return self.mdef(i);
    }

    pub(package) const fn next_is(self: &Self, k: u32) bool {
        let q = self.pos as usize + 1;
        return q < self.lv.order.len() && self.lv.order[q] == k && !self.crosses(k);
    }

    pub(package) const fn rare_at(self: &Self, len: u32) u32 {
        return ast::pick(self.fat != NONE, self.fat, len);
    }

    pub(package) const fn tls_sym(self: &Self, s: u32) bool {
        return lv::tls_sym(unsafe &*self.pkg, self.b(), s);
    }

    pub(package) const fn drop_reg(self: &mut Self, x: u32) {
        let va = self.va.index_mut(x as usize);
        va.reg = NOREG;
        va.dirty = false;
    }

    pub(package) fn cold_sec(self: &mut Self, cold: str) u8 {
        let named = self.obj().named(cold, true);
        return ast::pick(named == ob::NOSEC, ob::S_TEXT, named);
    }

    pub(package) fn push_call_flags(self: &mut Self, moved: bool, clean: bool, relay: bool) {
        self.cmoved.push(moved);
        self.cclean.push(clean);
        self.crelay.push(relay);
    }

    pub(package) fn push_mv_reg(self: &mut Self, src: Lc, reg: u8, v: bool, bytes: u32) {
        self.mv.push(mv_reg(src, reg, v, bytes));
    }

    /// Define a local read-only symbol in `self.obj()` holding `bytes`, aligned to `1 << align_log2`.
    pub(package) fn rodata_sym(self: &mut Self, prefix: str, bytes: []u8, align_log2: u8) u32 {
        let o = self.obj();
        let nm = format("{}{}", prefix, o.syms.len());
        let k = o.sym(&nm);
        let n = bytes.len() as u64;
        let at = o.define(k, ob::S_RODATA, align_log2, n, 0);
        o.put(ob::S_RODATA, bytes);
        o.pad_to(ob::S_RODATA, at + n);
        return k;
    }

    /// Deduplicated read-only symbol holding little-endian words `ws`, aligned to their size up to 64 bytes.
    pub(package) fn const_sym(self: &mut Self, prefix: str, ws: []u64) u32 {
        for q in 0..self.kcon.len() {
            let (at, n, ks) = self.kcon[q];
            if n as usize == ws.len() && self.kwords[at as usize..(at + n) as usize] == ws {
                return ks;
            }
        }
        let mut bs = Vector::<u8>::with_capacity(8 * ws.len());
        for q in 0..ws.len() {
            for k in 0..8u64 {
                bs.push((ws[q] >> 8 * k) as u8);
            }
        }
        let k = self.rodata_sym(prefix, &bs, (8 * ws.len() as u32).min(64).trailing_zeros() as u8);
        self.kcon.push((self.kwords.len() as u32, ws.len() as u32, k));
        self.kwords.extend_from_slice(ws);
        return k;
    }

    /// Whether the next instruction of the block reads value `v` (its only use) as a condition (`br` or `select`).
    pub(package) const fn fusable(self: &Self, i: u32, v: Value) bool {
        return self.lv.uses[self.vx(v) as usize] == 1 && self.next_reads(i, v);
    }

    /// Whether `v` is the callee of an indirect call right after it in its block (optionally non-variadic).
    pub(package) const fn callee_next(self: &Self, v: Value, no_variadic: bool) bool {
        if (v & (VPARAM | VFLAG)) != 0 || self.lv.uses[v as usize] != 1 {
            return false;
        }
        let b = self.b();
        let bk = b.blocks[self.lv.def_blk[v as usize] as usize];
        if v + 1 >= bk.start + bk.len {
            return false;
        }
        let t = b.insts[v as usize + 1];
        return t.op == O_CALLIND && t.a == v && (!no_variadic || (b.pool[t.b as usize + 1] & SIG_VARIADIC) == 0);
    }

    /// Whether `ptradd` `t` folds its constant offset directly into a non-TLS local `O_SYMADDR` base.
    pub(package) const fn ptradd_sym(self: &Self, t: Inst) (bool, u32, i64) {
        if t.b == VNONE && (t.a & (VPARAM | VFLAG)) == 0 && self.va[t.a as usize].home == H_REMAT && self.va[t.a as usize].reg == NOREG {
            let it = self.b().insts[t.a as usize];
            let p = unsafe &*self.pkg;
            if it.op == O_SYMADDR && !self.tls_sym(it.a) && !p.syms[self.b().syms[it.a as usize] as usize].ext {
                return (true, it.a, (it.b as i32) as i64 + (t.c as i32) as i64);
            }
        }
        return (false, 0, 0);
    }
}
