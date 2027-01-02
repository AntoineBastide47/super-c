// Shared native codegen value-placement state (`Core`), parallel-move resolver (`resolve_moves`),
// calling-convention selectors (`preserve_most`/`sc_conv`), aggregate relay analysis, and narrow
// zero-extension fixpoint (`plan_clean_z`). Consumed by both `target::a64gen` and `target::x64gen`;
// callers keep `Core.pkg`, `Core.bp`, and `Core.o` valid for the duration of body emission.

import lir::ir as *;
import lir::inline as inl;
import codegen::live as lv;
import codegen::verify as cgv;
import lir::verify as lver;
import codegen::abi as ab;
import codegen::obj as ob;
import ir::core as core;
import std::float as fl;
import ast::ast as ast;

pub(package) const NOREG: u8 = 0xFF;
pub(package) const SEG_DEAD: u8 = 0xFE; /// `Core.seg_reg` sentinel: no register free where segment opened

pub(package) const H_NONE: u8 = 0; /// register-only value (no memory home)
pub(package) const H_SLOT: u8 = 1; /// stack slot at `sp + off`
pub(package) const H_ARG: u8 = 2; /// read-only incoming stack argument at `fp + off`
pub(package) const H_FIXED: u8 = 3; /// pinned to `Va.reg` for its whole live range
pub(package) const MEM_INLINE: u64 = 128; /// max byte length of inline `memcpy`/`memset` (8 vector regs hold overlap)

/// Return true when `memcpy`/`memset` `t` lowers inline using only reserved scratch registers (no call).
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
pub(package) const H_REMAT: u8 = 4; /// constant or address recomputed at each use
pub(package) const H_SPADDR: u8 = 5; /// address `sp + off`
pub(package) const H_FPADDR: u8 = 6; /// address `fp + off`
pub(package) const H_PASSED: u8 = 7; /// entry aggregate parts held in arrival regs for one forwarding call (`off` = param index)
pub(package) const H_REF: u8 = 8; /// read-only memory value behind pointer stored at `sp + off`

/// Per-SSA-value live location during sequential code emission.
/// `reg == NOREG` when value lives only in its memory `home` (`H_*`) or is rematerialized.
pub(package) struct Va {
    pub(package) reg: u8, /// current physical register, or `NOREG`
    pub(package) home: u8, /// backing storage class (`H_*`)
    pub(package) dirty: bool, /// register holds newer value than memory home
    pub(package) clean: bool, /// upper register bits above value width are zero
    pub(package) off: i32, /// stack/frame offset (`H_SLOT`/`H_ARG`/`H_SPADDR`/`H_FPADDR`/`H_REF`) or param index (`H_PASSED`)
}

extend Va as Copy {}

/// Pending per-function code relocation buffered before committing into `Obj.rels`
/// so block reordering and tail-merging can remap `at` offsets before object finalization.
pub(package) struct CRel {
    pub(package) at: u32, /// byte offset from function start
    pub(package) kind: u8, /// target-native relocation kind
    pub(package) sym: u32, /// `Obj.syms` index
    pub(package) addend: i64,
}

extend CRel as Copy {}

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

/// One pending element of a parallel copy resolved in-place by `resolve_moves`.
/// `done` marks moves already emitted while breaking register cycles with a scratch register.
pub(package) struct Mv {
    pub(package) src: Lc,
    pub(package) dst: Lc,
    pub(package) v: bool, /// true for vector/FP register file, false for GP
    pub(package) bytes: u32,
    pub(package) done: bool,
}

extend Mv as Copy {}

/// Cached live CPU condition flags produced by `inst` with target condition code `cc`.
/// Invalidated (`inst == NONE`) whenever a subsequent instruction clobbers flags.
pub(package) struct Cond {
    pub(package) inst: u32, /// LIR instruction id that set flags, or `NONE`
    pub(package) cc: u32, /// target-specific condition code
}

extend Cond as Copy {}

/// Endpoint location for `Mv` parallel-move resolution (`LC_REG`, `LC_MEM`, or `LC_VAL`).
pub(package) struct Lc {
    pub(package) kind: u8, /// `LC_REG`, `LC_MEM`, or `LC_VAL`
    pub(package) reg: u8, /// physical register (`LC_REG`) or base register (`LC_MEM`)
    pub(package) off: i32, /// byte displacement from `reg` for `LC_MEM`
    pub(package) val: u32, /// LIR `Value` id for `LC_VAL`
}

extend Lc as Copy {}

pub(package) const LC_REG: u8 = 0;
pub(package) const LC_MEM: u8 = 1;
pub(package) const LC_VAL: u8 = 2;

pub(package) const fn is_v(t: u8) bool {
    return is_float(t);
}

pub(package) const fn in_mem(t: u8) bool {
    return t == T_I128 || is_vec(t);
}

pub(package) const fn in_vreg(t: u8) bool {
    return is_vec(t) && (type_bytes(t, 8) == 8 || type_bytes(t, 8) == 16);
}

pub(package) const fn zext_returned(b: &Body, bk: Block, v: u32) bool {
    if v + 2 >= bk.start + bk.len {
        return false;
    }
    let z = b.insts[v as usize + 1];
    let r = b.insts[v as usize + 2];
    return (z.op == O_ZEXT || z.op == O_TRUNC && is_int(z.ty)) && z.a == v && r.op == O_RET && r.a == v + 1;
}

pub(package) const fn store_returned(b: &Body, bk: Block, v: u32) bool {
    if v + 2 >= bk.start + bk.len {
        return false;
    }
    let s = b.insts[v as usize + 1];
    let r = b.insts[v as usize + 2];
    return s.op == O_STORE && s.b == v && s.a != v && (s.aux & MEM_VOLATILE) == 0 && r.op == O_RET && r.a == v;
}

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

pub(package) interface Mover {
    fn do_move(self: &mut Self, src: Lc, dst: Lc, v: bool, bytes: u32);
    fn scratch(self: &mut Self, m: Mv) Lc;
}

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

/// Execute `g`'s pending moves as a simultaneous parallel move, breaking cycles via `Mover::scratch`.
/// Terminates in at most `2 * n` rounds (each round retires a move or breaks one cycle).
pub(package) fn resolve_moves<G: RegGen + Mover>(g: &mut G) {
    let n = g.cr_ref().mv.len();
    let mut left = n;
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

lemma moves_conflict_mem_disjoint(dst: Lc, dst_bytes: u32, src: Lc, src_bytes: u32, x: i64)
    requires dst.kind == LC_MEM && src.kind == LC_MEM && dst.reg == src.reg
    requires !moves_conflict(dst, dst_bytes, src, src_bytes)
    ensures !(dst.off as i64 <= x && x < dst.off as i64 + dst_bytes as i64 && src.off as i64 <= x && x < src.off as i64 + src_bytes as i64)
{}

lemma resolve_moves_rounds_bound(n: nat, done_rounds: nat, break_rounds: nat)
    requires done_rounds <= n && break_rounds <= n
    ensures done_rounds + break_rounds <= 2 * n
    ensures done_rounds + break_rounds < 2 * n + 1
{}

pub(package) fn back_share(b: &Body, lv: &lv::Live, va: &Vector<Va>, x: u32) u32 {
    let ni = b.insts.len() as u32;
    let p = x - ni;
    let j = lv.def_blk[x as usize];
    let jb = b.blocks[j as usize];
    let t = b.insts[(jb.start + jb.len - 1) as usize];
    if t.op != O_JMP && t.op != O_BR {
        return NONE;
    }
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
    if px == NONE || va[px as usize].home != H_FIXED && va[px as usize].home != H_SLOT || lv::xty(b, px) != lv::xty(
        b,
        x,
    ) || lv.seg_val(px) || lv.seg_val(x) {
        return NONE;
    }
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

pub(package) const fn tail_candidate(b: &Body) bool {
    for i in 1..b.insts.len() {
        let op = b.insts[i - 1].op;
        if (op == O_CALL || op == O_CALLIND || op == O_MEMCPY || op == O_MEMSET) && b.insts[i].op == O_RET {
            return true;
        }
    }
    return false;
}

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

/// Sparse cache mapping LIR global symbol indices (`Package.syms`) to `Obj.syms` indices.
/// `set` records populated slots so `clear` resets in O(touched) between functions.
pub(package) struct Osyms {
    pub(package) at: Vector<u32>, /// `pkg_sym -> obj_sym` (`NONE` if unmapped)
    pub(package) set: Vector<u32>, /// indices written in `at` since last `clear`
}

extend Osyms {
    pub(package) fn new() Osyms {
        return Osyms { at: Vector::<u32>::new(), set: Vector::<u32>::new() };
    }

    pub(package) fn clear(self: &mut Self) {
        for i in 0..self.set.len() {
            self.at[self.set[i] as usize] = NONE;
        }
        self.set.truncate(0);
    }
}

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

/// Safepoint tick-thunk tags (`Core.tick`): `TK_PRE` wraps `__sc_preempt_check` in a register-saving
/// thunk returning in the primary scratch reg; `TK_BOTH` combines `__sc_preempt_check` + `__sc_cancel_tick`
/// (results in secondary and primary scratch regs); `TK_SKIP` elides the paired second call.
pub(package) const TK_PRE: u8 = 1;
pub(package) const TK_BOTH: u8 = 2;
pub(package) const TK_SKIP: u8 = 3;
pub(package) const TK_PRE_SYM: str<'static> = "__sc_tk.pre";
pub(package) const TK_BOTH_SYM: str<'static> = "__sc_tk.both";
pub(package) const TK_PRE_GP_SYM: str<'static> = "__sc_tk.pre_gp";
pub(package) const TK_BOTH_GP_SYM: str<'static> = "__sc_tk.both_gp";

pub(package) const fn tick_syms(p: &Package) (u32, u32) {
    let pre = p.find_symbol("__sc_preempt_check");
    let can = p.find_symbol("__sc_cancel_tick");
    if pre == NONE || can == NONE || !p.defines(pre) || !p.defines(can) {
        return (NONE, NONE);
    }
    return (pre, can);
}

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

pub(package) fn arg_relays_with<T>(
    g: &mut T,
    cr_ref: fn(&T) &Core,
    cr_of: fn(&mut T) &mut Core,
    lay_call: fn(&mut T, Inst) bool,
) {
    let bp = cr_ref(g).bp;
    // Safety: `Core.bp` points to the immutable `Body` currently being compiled and outlives this call.
    let b = unsafe &*bp;
    let ni = b.insts.len();
    let l0 = &mut cr_of(g).lv;
    l0.relay.truncate(0);
    l0.relayed.truncate(0);
    l0.relay_lo.truncate(0);
    let mut us = replace(&mut cr_of(g).ar_us, Vector::<Value>::new());
    let mut stores = replace(&mut cr_of(g).ar_stores, Vector::<u32>::new());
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
                stores.truncate(0);
                let mut seen: u32 = 0;
                let mut whole = true;
                let mut j = c;
                while j > bk.start {
                    j -= 1;
                    let u = b.insts[j as usize];
                    if u.op != O_STORE || (u.a & (VPARAM | VFLAG)) != 0 || b.insts[u.a as usize].op != O_SLOTADDR || b.insts[u.a as usize].a != s {
                        if lv::reads_slot(b, u, s, &mut us) {
                            break;
                        }
                        continue;
                    }
                    let cr_p = cr_of(g);
                    let allow_sp = !cr_p.p().hfa_regs && cr_p.p().cpu.vector >= 16;
                    let allow_sp4 = allow_sp;
                    let pq = arg_part_ex(b, &cr_p.lay, cr_p.ptr, loc, u, allow_sp, allow_sp4);
                    if pq == NONE {
                        whole = false;
                        break;
                    }
                    let (q0, pmask) = if (pq & SPAN4) != 0 {
                        let q0 = pq & ~SPAN4;
                        (q0, 15u32 << q0)
                    } else if (pq & SPAN) != 0 {
                        let q0 = pq & ~SPAN;
                        (q0, 3u32 << q0)
                    } else {
                        (pq, 1u32 << pq)
                    };
                    let _ = q0;
                    if (seen & pmask) == 0 {
                        stores.push(j);
                    } else if (seen & pmask) != pmask {
                        whole = false;
                        break;
                    }
                    seen |= pmask;
                    stores.push(j | 0x80000000);
                }
                if !whole || seen != (1u32 << loc.n as u32) - 1 {
                    continue;
                }
                let gr = groups.len() as u64;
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

const fn slot_agg_arg(b: &Body, t: Inst) bool {
    for q in 0..b.pool[t.b as usize] {
        let v = b.pool[(t.c + q) as usize];
        if (b.pool[(t.b + 3 + q) as usize] & AGG) != 0 && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_SLOTADDR {
            return true;
        }
    }
    return false;
}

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

pub(package) const SPAN: u32 = 0x80000000;
pub(package) const SPAN4: u32 = 0x10000000;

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

pub(package) const fn span4_part(lay: &ab::CallLayout, ptr: u32, loc: ab::ALoc, ty: u8, off: u32) u32 {
    if !is_vec(ty) || type_bytes(ty, ptr) != 32 || loc.n < 4 {
        return NONE;
    }
    for q in 0..loc.n as u32 - 3 {
        let p0 = lay.parts[(loc.p0 + q) as usize];
        let p1 = lay.parts[(loc.p0 + q + 1) as usize];
        let p2 = lay.parts[(loc.p0 + q + 2) as usize];
        let p3 = lay.parts[(loc.p0 + q + 3) as usize];
        if p0.v && p1.v && p2.v && p3.v && p0.size == 8 && p1.size == 8 && p2.size == 8 && p3.size == 8 && p0.off == off && p1.off == off + 8 && p2.off == off + 16 && p3.off == off + 24 {
            return q | SPAN4;
        }
    }
    return NONE;
}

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
            if clobbers(b, t) {
                break;
            }
            continue;
        }
        if t.op != O_LOAD || reads != 1 || (t.aux & MEM_VOLATILE) != 0 || lv.fold[i as usize] || t.ty == T_I128 {
            taken.truncate(mark);
            return false;
        }
        let sz = type_bytes(t.ty, ptr);
        let mut part = span_part(lay, ptr, loc, t.ty, t.c);
        for q in 0..loc.n as u32 {
            let pa = lay.parts[(loc.p0 + q) as usize];
            if pa.off == t.c && !is_vec(t.ty) && (pa.v == is_v(t.ty) && sz <= pa.size as u32 || sz == pa.size as u32 && (sz == 4 || sz == 8)) {
                part = q;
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

/// Per entry parameter of `b` (signature layout `lay`), whether it is an aggregate that arrives in
/// registers, whose memory the frame holds, into `out`.
pub(package) fn held_params(b: &Body, lay: &ab::CallLayout, out: &mut Vector<bool>) {
    out.truncate(0);
    for k in 0..b.pool[b.sig as usize] {
        out.push((b.pool[(b.sig + 3 + k) as usize] & AGG) != 0 && lay.locs[k as usize].kind == ab::L_REG);
    }
}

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

pub(package) const FRAME_DEPTH: u32 = 8;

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

pub(package) const fn result_loads(b: &Body, lv: &lv::Live, lay: &ab::CallLayout, ptr: u32, suse: &Vector<u32>, i: u32) u32 {
    let t = b.insts[i as usize];
    let rl = lay.ret;
    let rv = b.pool[(t.c + b.pool[t.b as usize]) as usize];
    if rl.kind != ab::L_REG || (rv & (VPARAM | VFLAG)) != 0 || b.insts[rv as usize].op != O_SLOTADDR {
        return 0;
    }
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

pub(package) const fn result_part(lay: &ab::CallLayout, ptr: u32, u: Inst) u32 {
    let rl = lay.ret;
    let sz = type_bytes(u.ty, ptr);
    for q in 0..rl.n as u32 {
        let pa = lay.parts[(rl.p0 + q) as usize];
        if pa.off == u.c && !is_vec(u.ty) && !in_mem(u.ty) && (pa.size as u32 == sz && (pa.v == is_v(u.ty) || sz == 4 || sz == 8) || !pa.v && !is_v(
            u.ty,
        ) && sz < pa.size as u32) {
            return q;
        }
    }
    return half_part(lay, ptr, rl, u.ty, u.c);
}

pub(package) const HALF_LO: u32 = 0x40000000;
pub(package) const HALF_HI: u32 = 0x20000000;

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

pub(package) const fn arg_part_ex(
    b: &Body,
    lay: &ab::CallLayout,
    ptr: u32,
    loc: ab::ALoc,
    u: Inst,
    allow_span: bool,
    allow_span4: bool,
) u32 {
    if (u.aux & MEM_VOLATILE) != 0 || (u.b & VFLAG) != 0 {
        return NONE;
    }
    let ty = b.type_of(u.b);
    if allow_span {
        let sp = span_part(lay, ptr, loc, ty, u.c);
        if sp != NONE {
            return sp;
        }
    }
    if allow_span4 {
        let sp4 = span4_part(lay, ptr, loc, ty, u.c);
        if sp4 != NONE {
            return sp4;
        }
    }
    let sz = type_bytes(ty, ptr);
    for q in 0..loc.n as u32 {
        let pa = lay.parts[(loc.p0 + q) as usize];
        if pa.off == u.c && pa.size as u32 == sz && !in_mem(ty) && (pa.v == is_v(ty) || !is_vec(ty) && (sz == 4 || sz == 8)) {
            return q;
        }
    }
    return NONE;
}

pub(package) const fn arg_part(b: &Body, lay: &ab::CallLayout, ptr: u32, loc: ab::ALoc, u: Inst) u32 {
    return arg_part_ex(b, lay, ptr, loc, u, false, false);
}

pub(package) struct AsmOutElide {
    pub(package) asm_i: u32,
    pub(package) out_k: u32,
    pub(package) init_v: Value,
    pub(package) load_i: u32,
}

pub(package) const SLOT_RET: u32 = NONE - 1; /// `Core.salias` sentinel: slot aliases caller's sret memory

/// Shared per-body register, stack-slot, join-snapshot, and segment state for `a64gen` and `x64gen`.
/// `pkg`, `bp`, and `o` are borrowed raw pointers valid between `rebind` and `detach`.
pub(package) struct Core {
    pub(package) err: String,
    pub(package) o: *mut ob::Obj,
    pub(package) ptr: u32,
    pub(package) bp: *const Body,
    pub(package) lv: lv::Live,
    pub(package) va: Vector<Va>,
    pub(package) owner: Vector<u32>,
    pub(package) held: u64,
    pub(package) lock: u64,
    pub(package) tmps: u64,
    pub(package) fixed_busy: u64,
    pub(package) rstore: Vector<u32>,
    pub(package) pos: u32,
    pub(package) shared: Vector<u32>,
    pub(package) dying: Vector<u32>,
    pub(package) pheld: Vector<bool>,
    pub(package) ends: Vector<u32>,
    pub(package) ends_at: Vector<u32>,
    pub(package) spill_base: u32,
    pub(package) spill_top: u32,
    pub(package) free_slots: Vector<u64>,
    pub(package) tail_ok: bool,
    pub(package) jneed: Vector<u32>,
    jat: Vector<u32>,
    jmask: Vector<u64>,
    jclean: Vector<u64>,
    jpool: Vector<u32>,
    jcnt: Vector<u32>,
    jlast: Vector<u32>,
    jbad: Vector<bool>,
    pub(package) stubbing: bool,
    pub(package) seg_reg: Vector<u8>,
    pub(package) sv_home: Vector<u8>,
    pub(package) sv_off: Vector<i32>,
    pub(package) sv_written: Vector<bool>,
    pub(package) lay: ab::CallLayout,
    pub(package) self_lay: ab::CallLayout,
    pub(package) uses: Vector<Value>,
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
    pub(package) ar_us: Vector<Value>,
    pub(package) ar_stores: Vector<u32>,
    pub(package) ar_groups: Vector<u64>,
    pub(package) ar_gst: Vector<u64>,
    pub(package) ar_cov: Vector<u32>,
    pub(package) ar_uses: Vector<u32>,
    pub(package) asm_elide_slot: Vector<bool>,
    pub(package) asm_skip_inst: Vector<bool>,
    pub(package) asm_outs: Vector<AsmOutElide>,
}

extend Core {
    pub(package) fn empty() Core {
        return Core {
            o: null,
            ptr: 8,
            lv: lv::Live::new(),
            lay: ab::CallLayout::new(),
            self_lay: ab::CallLayout::new(),
            pkg: null,
            clob: ~0u64,
            btest_x: NONE,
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
            vscratch: cgv::Scratch::new(),
        };
    }

    pub(package) const fn is_large(self: &Self) bool {
        return self.va.capacity() > 8192 || self.lv.pos.capacity() > 8192 || self.lv.sin.capacity() > 16384 || self.rels.capacity() > 8192 || self.rows.capacity() > 8192;
    }

    /// Release bloated liveness/placement buffers after an outlier large function while preserving `owner` and `tks`.
    pub(package) fn shrink_if_large(self: &mut Self) {
        if !self.is_large() {
            return;
        }
        let o = self.o;
        let ptr = self.ptr;
        let pkg = self.pkg;
        let vregs = self.vregs;
        let tks = self.tks;
        let cg_verify = self.cg_verify;
        let owner = replace(&mut self.owner, Vector::<u32>::new());
        *self = Core::empty();
        self.o = o;
        self.ptr = ptr;
        self.pkg = pkg;
        self.vregs = vregs;
        self.tks = tks;
        self.cg_verify = cg_verify;
        self.owner = owner;
    }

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
        self.asm_elide_slot.truncate(0);
        self.asm_skip_inst.truncate(0);
        self.asm_outs.truncate(0);
        self.cg_verify = cgv::enabled();
    }

    pub(package) fn unbind(self: &mut Self) {
        self.o = null;
        self.pkg = null;
        self.bp = null;
        self.osym.clear();
        self.cs.clear();
    }

    pub(package) const fn asm_out_info(self: &Self, asm_i: u32, out_k: u32) (bool, Value, u32) {
        for q in 0..self.asm_outs.len() {
            let e = self.asm_outs[q];
            if e.asm_i == asm_i && e.out_k == out_k {
                return (true, e.init_v, e.load_i);
            }
        }
        return (false, VNONE, NONE);
    }

    pub(package) const fn p(self: &Self) &'static Package {
        return pref(self.pkg);
    }

    pub(package) const fn jump_reg(self: &Self, b: &Body, t: Inst, v: Value) u8 {
        let tg = b.edge_target(t.a);
        let mut h = self.lv.inner[self.lv.def_blk[v as usize] as usize];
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

    pub(package) fn release(self: &mut Self, x: u32) {
        let va = self.va[x as usize];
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

    pub(package) const fn moves_within(self: &Self, e: u32, o: u32) bool {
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

    pub(package) const fn zero_emit(self: &Self, j: u32) bool {
        let jj = j as usize;
        return !self.lv.seg_val(j) && (self.va[jj].home == H_REMAT || self.lv.pfold[jj] || self.lv.seen(j) != j);
    }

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

    pub(package) fn bind(self: &mut Self, x: u32, r: u8) {
        self.set_owner(r, x);
        self.lock |= bit(r);
        let va = self.va.index_mut(x as usize);
        va.reg = r;
        va.dirty = va.home != H_FIXED;
        va.clean = false;
    }

    pub(package) const fn is_shared(self: &Self, x: u32) bool {
        for k in 0..self.shared.len() {
            if self.shared[k] == x {
                return true;
            }
        }
        return false;
    }

    pub(package) const fn dies(self: &Self, x: u32) bool {
        for k in 0..self.dying.len() {
            if self.dying[k] == x {
                return true;
            }
        }
        return false;
    }

    pub(package) const fn read_now(self: &Self, x: u32) bool {
        let us = self.lv.uses_of(self.cur);
        for k in 0..us.len() {
            if self.vx(us[k]) == x {
                return true;
            }
        }
        return false;
    }

    pub(package) const fn narrow_src(self: &Self, v: Value) Value {
        return if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && self.lv.pfold[v as usize] && self.b().insts[v as usize].op == O_TRUNC {
            self.b().insts[v as usize].a
        } else {
            v
        };
    }

    pub(package) fn use_once(self: &mut Self, x: u32) {
        self.lv.uses[x as usize] -= 1;
        if self.lv.uses[x as usize] == 0 && self.lv.end[x as usize] == self.pos {
            self.dying.push(x);
        }
    }

    pub(package) fn mdef(self: &mut Self, i: u32) i64 {
        let x = self.vx(i);
        let t = self.xty(x);
        let off = self.slot_alloc(type_bytes(t, self.ptr), 16);
        self.va.index_mut(x as usize).home = H_SLOT;
        self.va.index_mut(x as usize).off = off as i32;
        return off;
    }

    pub(package) fn load_in_place(self: &mut Self, i: u32, off: i64) bool {
        let b = self.b();
        let k = self.lv.def_blk[i as usize];
        if !lv::wide_vec(b.insts[i as usize].ty) || k == NONE || self.lv.pos[k as usize] == NONE {
            return false;
        }
        if self.lv.end.len() != 0 {
            if self.lv.end[i as usize] != self.lv.pos[k as usize] {
                return false;
            }
        } else {
            // `layout_only` mode: verify every use of `i` lies in defining block `k`.
            let bk = b.blocks[k as usize];
            let mut in_blk: u32 = 0;
            let mut out = replace(&mut self.uses, Vector::<Value>::new());
            for j in i + 1..bk.start + bk.len {
                self.lv.uses_at(b, j, &mut out);
                for u in 0..out.len() {
                    in_blk += (out[u] == i) as u32;
                }
            }
            self.uses = out;
            if in_blk != self.lv.uses[i as usize] {
                return false;
            }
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
            let last_arg = (t.op == O_CALL || t.op == O_CALLIND) && !self.lv.reads_after(b, k, j, i);
            if lv::writes_mem(t) && !other && !last_arg && self.lv.reads_after(b, k, j - 1, i) {
                return false;
            }
        }
        let x = self.vx(i);
        if x as usize < self.va.len() {
            self.va.index_mut(x as usize).home = H_SLOT;
            self.va.index_mut(x as usize).off = off as i32;
        }
        self.shared.push(x);
        return true;
    }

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

    pub(package) fn release_dying(self: &mut Self) {
        self.lock = 0;
        self.tmps = 0;
        for k in 0..self.dying.len() {
            self.release(self.dying[k]);
        }
        self.dying.truncate(0);
    }

    pub(package) const fn xty(self: &Self, x: u32) u8 {
        return ast::pick(self.lv.wide_at(x), T_I64, lv::xty(self.b(), x));
    }

    pub(package) const fn b(self: &Self) &'static Body {
        return bref(self.bp);
    }

    pub(package) const fn obj(self: &Self) &'static mut ob::Obj {
        return oref(self.o);
    }

    pub(package) const fn const_of(self: &Self, v: Value, out: &mut u64) bool {
        return lv::const_of(self.b(), v, out);
    }

    pub(package) const fn live_on(self: &Self, x: u32) bool {
        return self.lv.uses[x as usize] != 0 || self.lv.end[x as usize] > self.pos;
    }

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

    pub(package) const fn vt(self: &Self, v: Value) u8 {
        return self.b().type_of(v);
    }

    pub(package) const fn vx(self: &Self, v: Value) u32 {
        return self.lv.vix(self.b(), v);
    }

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
        zero = zero && !(tls && coff);
        let sec = if ps.sect != NONE {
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
        let cur_ord = if self.pos as usize < self.lv.order.len() && self.pos as usize < self.lv.base.len() {
            let bk = self.b().blocks[self.lv.order[self.pos as usize] as usize];
            self.lv.base[self.pos as usize] + ast::pick(
                self.cur >= bk.start && self.cur < bk.start + bk.len,
                self.cur - bk.start,
                0u32,
            )
        } else {
            0u32
        };
        let mut best = NOREG;
        let mut score: u64 = 0;
        let mut left = set;
        while left != 0 {
            let r = left.trailing_zeros() as u8;
            left &= left - 1;
            let x = self.owner[r as usize];
            let dirty = self.stores(r);
            if x == NONE || !dirty && !self.live_on(x) && !self.read_now(x) {
                return r;
            }
            let nx = self.lv.next[x as usize];
            let dist: u64 = if nx == NONE || nx < cur_ord {
                0x10000u64
            } else {
                nx - cur_ord
            };
            let eff = if !dirty {
                dist * 2 + 2
            } else {
                dist
            };
            let cost = eff << 1 | (!dirty) as u64;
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
            if pa.off == t.c && !in_mem(ty) && (pa.size as u32 == sz && (pa.v == is_v(ty) || !is_vec(ty) && (sz == 4 || sz == 8)) || !pa.v && !is_v(
                ty,
            ) && sz < pa.size as u32) {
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

pub(package) fn const_call_key(cr: &mut Core, i: u32, t: Inst, max_regs: u32, got_pic: bool, out: &mut String) bool {
    let p = cr.p();
    let b = cr.b();
    let bk = b.blocks[cr.lv.def_blk[i as usize] as usize];
    let np = b.pool[t.b as usize];
    if !p.tail || t.op != O_CALL || cr.intrinsic(t.a).len() != 0 || b.pool[t.b as usize + 2] != T_NONE as u32 || (bk.flags & BLOCK_RARE) == 0 || np == 0 || np > max_regs || (b.pool[t.b as usize + 1] & SIG_VARIADIC) != 0 {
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

pub(package) const fn bit(r: u8) u64 {
    return 1u64 << r as u64;
}

// Safety: `Core.pkg`, `Core.bp`, and `Core.o` are installed by `rebind`/body setup and remain valid
// and non-aliased (for `o`) until `detach` clears them before pooling.
const fn pref(p: *const Package) &'static Package {
    return unsafe &*p;
}

const fn bref(p: *const Body) &'static Body {
    return unsafe &*p;
}

const fn oref(p: *mut ob::Obj) &'static mut ob::Obj {
    return unsafe &mut *p;
}

pub(package) const fn chunk(left: u32, max: u32) u32 {
    let mut s = max;
    while s > left && s > 1 {
        s /= 2;
    }
    return s;
}

pub(package) const fn float_bits(lt: u8, k: u32) u64 {
    if lt == T_F32 {
        return fl::f32_bits(k as f32);
    }
    return fl::f64_bits(k as f64);
}

pub(package) fn panic_thunk_name(prefix: str, text: str) String {
    let mut h: u64 = 0xCBF29CE484222325;
    for i in 0..text.len() {
        h = (h ^ text.byte_at(i) as u64).wrapping_mul(0x100000001B3);
    }
    let hex: [u8; 16] = [b'0', b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9', b'a', b'b', b'c', b'd', b'e', b'f'];
    let mut out = String::with_capacity(prefix.len() + 24);
    out.push_str(prefix);
    let mut sh: i32 = 60;
    while sh >= 0 {
        out.push_byte(hex[(h >> sh as u64 & 15) as usize]);
        sh -= 4;
    }
    out.push_byte(b'.');
    out.push_u64(text.len() as u64);
    return out;
}

/// Return true when `y` uses the cold/preserve-most path: `@cold`, inferred rare-only callee, or
/// internal `std` growth/rehash slow paths (which avoid `@cold` so warm `Vector::new(); push()` stays warm).
pub(package) const fn cold_abi(y: Sym, nm: str) bool {
    return y.cold || y.rare_callee || nm.ends_with("__grow_for") || nm.ends_with("__rehash_to");
}

/// Return true when package-defined symbol `s` uses the internal preserve-most ABI (strict superset
/// of C callee-saved regs; excludes C-reachable, variadic, tail-calling, and `main` functions).
pub(package) const fn preserve_most(p: &Package, s: u32, sig_flags: u32) bool {
    let y = p.syms[s as usize];
    let nm = p.spell(y.name);
    let tc = y.def != NONE && p.bodies[y.def as usize].tail_call;
    return !tc && y.kind == SK_FUNC && cold_abi(y, nm) && !y.no_pm && !y.ext && !y.used && y.sect == NONE && (sig_flags & SIG_VARIADIC) == 0 && p.defines(
        s,
    ) && nm != "main";
}

pub(package) const fn sc_conv(p: &Package, s: u32) bool {
    let y = p.syms[s as usize];
    return y.kind == SK_FUNC && !y.ext && !y.used && y.sect == NONE;
}

/// Return true when `s` passes/returns 17..=32 byte aggregates in registers under Super-C's internal ABI
/// (excludes variadic and `preserve_most`, whose caller-saved sets omit the extra aggregate regs).
pub(package) const fn sc_wide_ret(p: &Package, s: u32, sig_flags: u32) bool {
    return sc_conv(p, s) && (sig_flags & SIG_VARIADIC) == 0 && !preserve_most(p, s, sig_flags);
}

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

pub(package) const fn func_flags(ps: Sym, global: bool, used: bool) u8 {
    return ob::SF_FUNC | ast::pick(ps.linkage == SL_GLOBAL && global, ob::SF_GLOBAL, 0) | ast::pick(
        ps.used && !ps.no_retain && used,
        ob::SF_USED,
        0,
    );
}

extend Core {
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

    pub(package) fn join_note(self: &mut Self, k: u32) {
        if k as usize >= self.jneed.len() || self.jneed[k as usize] == NONE {
            return;
        }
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
}

extend Core {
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

    pub(package) const fn seg_holds(self: &Self, s: u32) bool {
        let r = self.seg_reg[s as usize];
        let x = self.lv.seg_x[s as usize];
        let va = self.va[x as usize];
        return va.home == H_FIXED && va.reg == r && self.owner[r as usize] == x;
    }

    fn seg_out(self: &mut Self, x: u32) {
        let home = self.sv_home[x as usize];
        let off = self.sv_off[x as usize];
        let w = self.va.index_mut(x as usize);
        w.reg = NOREG;
        w.home = home;
        w.off = off;
        w.dirty = false;
    }

    const fn seg_entry(self: &Self, s: u32, e: u32) bool {
        let x = self.lv.seg_x[s as usize];
        let r = self.seg_reg[s as usize];
        let own = self.lv.def_blk[x as usize] == self.b().edge_target(e);
        let in_reg = r != SEG_DEAD && self.va[x as usize].reg == r && self.owner[r as usize] == x;
        return r != SEG_DEAD && !own && !self.seg_holds(s) && !in_reg;
    }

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

    /// Segment `s`'s value is in the segment's register from here: its stack home, when it had one, stays
    /// the segment value's (`sv_home`), and a temporary register that held it holds nothing.
    pub(package) fn seg_in(self: &mut Self, s: u32) {
        if self.seg_holds(s) {
            return;
        }
        let x = self.lv.seg_x[s as usize];
        let r = self.seg_reg[s as usize];
        let va = self.va[x as usize];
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
        let made = va.reg != NOREG || va.home != H_NONE || self.lv.pos[self.lv.def_blk[x as usize] as usize] < self.pos;
        let w = self.va.index_mut(x as usize);
        w.reg = r;
        w.home = H_FIXED;
        w.dirty = false;
        w.clean = made && va.clean;
    }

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

    pub(package) const fn seg_slot(self: &mut Self, x: u32) i32 {
        if self.sv_home[x as usize] == H_NONE {
            let n = type_bytes(self.xty(x), self.ptr);
            self.sv_off[x as usize] = self.slot_alloc(n, n) as i32;
            self.sv_home[x as usize] = H_SLOT;
        }
        return self.sv_off[x as usize];
    }

    pub(package) const fn can_reload_scratch(self: &Self, x: u32) bool {
        if x as usize >= self.sv_home.len() {
            return false;
        }
        let h = self.sv_home[x as usize];
        return h == H_REMAT || h == H_ARG || h == H_SLOT && self.sv_written[x as usize];
    }
}

pub(package) const COPY_SMALL: usize = 64;

pub(package) const COPY_MAX: usize = 384;

pub(package) const COPY_GAIN: usize = 8;

pub(package) fn strip_dispatch(b: &mut Body, n: usize) {
    let k = inl::strip_checks(b, 0, n);
    let e = b.blocks[0];
    let tj = b.insts[(e.start + e.len - 1) as usize];
    if k == 0 || tj.op != O_JMP || b.edge_nargs(tj.a) != 0 || b.edge_target(tj.a) != k {
        return;
    }
    let bk = b.blocks[k as usize];
    if bk.param_len != 0 || bk.start != e.start + e.len {
        return;
    }
    let mut es = Vector::<u32>::new();
    for j in 0..b.blocks.len() {
        let bj = b.blocks[j];
        b.succ_edges(b.insts[(bj.start + bj.len - 1) as usize], &mut es);
        for q in 0..es.len() {
            if b.edge_target(es[q]) == k && j != 0 {
                return;
            }
        }
    }
    b.insts[(e.start + e.len - 1) as usize] = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: 0 };
    b.blocks.index_mut(0).len = e.len + bk.len;
    b.blocks.index_mut(0).flags = bk.flags;
    let u = b.insts.len() as u32;
    b.insts.push(Inst { op: O_UNREACHABLE, ty: T_NONE, aux: 0, a: VNONE, b: VNONE, c: VNONE });
    b.locs.push(b.locs[(e.start + e.len - 1) as usize]);
    if b.inl.len() != 0 {
        b.inl.push(b.inl[(e.start + e.len - 1) as usize]);
    }
    b.blocks.index_mut(k as usize).start = u;
    b.blocks.index_mut(k as usize).len = 1;
}

pub(package) fn copy_levels(p: &Package, b: &Body, differs: fn(&Body, Inst, u32) u32, out: &mut Vector<u32>) {
    out.truncate(0);
    if p.copy_flags.len() == 0 || b.naked || b.cpu.own || b.insts.len() > COPY_MAX {
        return;
    }
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op == O_SYMADDR && p.spell(p.syms[b.syms[t.a as usize] as usize].name) == "__sc_simd_lv" {
            return;
        }
    }
    let small = b.insts.len() <= COPY_SMALL;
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

pub(package) const fn extend_const(k: u64, signed: bool, bits: u32) u64 {
    let lo = k & (1u64 << bits as u64) - 1;
    let neg = signed && (lo >> (bits - 1) as u64 & 1) != 0;
    return ast::pick(neg, lo | 0xFFFFFFFF << bits as u64 & 0xFFFFFFFF, lo);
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
        if cr.rslot[k] || cr.lv.relays_slot(b, k as u32) || k < cr.asm_elide_slot.len() && cr.asm_elide_slot[k] {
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
    let out = cr.lv.after_out_for(b);
    if cr.lv.frame_half_for(into, out) {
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

/// Stable-partition `cr.lv.order` so `!after` blocks precede `after` blocks when shrink-wrapping
/// changes block placement, updating `pos`/`lend` and clearing `late`/`end` without re-running `layout`.
pub(package) fn partition_after(cr: &mut Core) {
    let b = cr.b();
    let nb = b.blocks.len();
    let n = cr.lv.order.len();
    if cr.lv.after.len() != nb || n <= 1 {
        return;
    }
    let mut seen_after = false;
    let mut need = false;
    for i in 0..n {
        if cr.lv.after[cr.lv.order[i] as usize] {
            seen_after = true;
        } else if seen_after {
            need = true;
            break;
        }
    }
    if !need {
        return;
    }
    let mut out = Vector::<u32>::with_capacity(n);
    for i in 0..n {
        let k = cr.lv.order[i];
        if !cr.lv.after[k as usize] {
            out.push(k);
        }
    }
    for i in 0..n {
        let k = cr.lv.order[i];
        if cr.lv.after[k as usize] {
            out.push(k);
        }
    }
    cr.lv.order = out;
    fill(&mut cr.lv.pos, nb, NONE);
    for i in 0..n {
        cr.lv.pos[cr.lv.order[i] as usize] = i as u32;
    }
    fill(&mut cr.lv.lend, nb, 0);
    for i in 0..n {
        let k = cr.lv.order[i];
        let mut h = cr.lv.inner[k as usize];
        while h != NONE {
            if cr.lv.lend[h as usize] < i as u32 {
                cr.lv.lend[h as usize] = i as u32;
            }
            h = cr.lv.parent[h as usize];
        }
    }
    cr.lv.late.truncate(0);
    cr.lv.end.truncate(0);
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

    /// Compute forward CFG fixpoint `clean_z[x]` for narrow `i8`/`i16` values: `2` = bits `bits..63`
    /// zero in every register holding `x`, `1` = bits `bits..31` zero, `0` = unknown.
    pub(package) fn plan_clean_z(self: &mut Self, a64: bool) {
        let b = self.b();
        let ni = b.insts.len();
        let nv = ni + b.params.len();
        fill(&mut self.clean_z, nv, 0u8);
        if nv == 0 {
            return;
        }
        // Stage 1: seed entry parameters (via ABI ext guarantee) and non-entry block params optimistically at level 2.
        let nb = b.blocks.len();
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
        let mut is_taken = Vector::<bool>::new();
        is_taken.resize_default(ni);
        for q in 0..self.taken.len() {
            let ti = (self.taken[q] as u32) as usize;
            if ti < ni {
                is_taken[ti] = true;
            }
        }
        let rlim = ni.min(self.rload.len());
        for c in 0..rlim {
            let rl = self.rload[c] as usize;
            for k in 1..rl + 1 {
                if c + k < ni {
                    is_taken[c + k] = true;
                }
            }
        }
        // Stage 2: classify direct value-producing instructions whose emission guarantees zeroed upper bits.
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
                // Relayed aggregate-part loads skip `ldrb`/`ldrh` and leave upper bits from adjacent fields.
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
                self.clean_z[i] = 2;
            } else if a64 && (op == O_ADDO || op == O_SUBO) && (t.aux & OV_SIGNED) == 0 {
                // On ARM64, unsigned narrow `addo`/`subo` computes in 32-bit and checks `cmp w, w, uxtb/uxth`.
                // When its overflow flag traps immediately and the result is never read before or inside the
                // trap block, every reachable use observes zeroed upper bits (`bits..63`).
                let bk = b.blocks[db as usize];
                let bt = b.insts[(bk.start + bk.len - 1) as usize];
                if bt.op == O_BR && bt.a == (VFLAG | i as u32) {
                    let tb = b.edge_target(bt.b);
                    let tbk = b.blocks[tb as usize];
                    let ttop = b.insts[(tbk.start + tbk.len - 1) as usize].op;
                    if (ttop == O_PANIC || ttop == O_UNREACHABLE) && tb != b.edge_target(bt.c) {
                        let mut safe = true;
                        let mut uvec = Vector::<Value>::new();
                        for j in i as u32 + 1..bk.start + bk.len {
                            uvec.truncate(0);
                            lv::each_use(b, b.insts[j as usize], &mut uvec);
                            for ui in 0..uvec.len() {
                                if uvec[ui] == i as u32 {
                                    safe = false;
                                    break;
                                }
                            }
                            if !safe {
                                break;
                            }
                        }
                        if safe {
                            for j in tbk.start..tbk.start + tbk.len {
                                uvec.truncate(0);
                                lv::each_use(b, b.insts[j as usize], &mut uvec);
                                for ui in 0..uvec.len() {
                                    if uvec[ui] == i as u32 {
                                        safe = false;
                                        break;
                                    }
                                }
                                if !safe {
                                    break;
                                }
                            }
                        }
                        if safe {
                            self.clean_z[i] = 2;
                        }
                    }
                }
            }
        }
        // Stage 3: optimistically seed bit-preserving ops (`select`, `and`/`or`/`xor`) before fixpoint narrowing.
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
        // Stage 4: bounded greatest-fixpoint refinement over bit-preserving ops and CFG edge arguments.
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
                    nxt = if a64 {
                        ast::pick(cb != 0 && cc != 0, 2u8, 0u8)
                    } else {
                        cb.min(cc)
                    };
                } else if op == O_AND {
                    let ca = self.val_clean_level(t.a, mask);
                    let mut cb = self.val_clean_level(t.b, mask);
                    let mut ck: u64 = 0;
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
        // On non-convergence within 16 rounds, conservatively clear all optimistic entries.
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
        // Safety: `self.pkg` outlives `Core` while bound to a compilation unit.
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

    pub(package) const fn fusable(self: &Self, i: u32, v: Value) bool {
        return self.lv.uses[self.vx(v) as usize] == 1 && self.next_reads(i, v);
    }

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

    pub(package) const fn ptradd_sym(self: &Self, t: Inst) (bool, u32, i64) {
        if t.b == VNONE && (t.a & (VPARAM | VFLAG)) == 0 && self.va[t.a as usize].home == H_REMAT && self.va[t.a as usize].reg == NOREG {
            let it = self.b().insts[t.a as usize];
            // Safety: `self.pkg` outlives `Core` while bound to a compilation unit.
            let p = unsafe &*self.pkg;
            if it.op == O_SYMADDR && !self.tls_sym(it.a) && !p.syms[self.b().syms[it.a as usize] as usize].ext {
                return (true, it.a, (it.b as i32) as i64 + (t.c as i32) as i64);
            }
        }
        return (false, 0, 0);
    }
}

const fn asm_out_is_reg(con: str, ty: u8, x64: bool) (bool, bool) {
    let mut pl = false;
    let mut can_gp = false;
    let mut can_fp = false;
    let mut can_mem = false;
    for j in 0..con.len() {
        let ch = con.byte_at(j);
        if ch == b'+' {
            pl = true;
        } else if x64 {
            if ch == b'a' || ch == b'b' || ch == b'c' || ch == b'd' || ch == b'S' || ch == b'D' || ch == b'r' || ch == b'q' || ch == b'Q' || ch == b'R' {
                can_gp = true;
            } else if ch == b'g' {
                can_gp = true;
                can_mem = true;
            } else if ch == b'x' || ch == b'v' {
                can_fp = true;
            } else if ch == b'm' || ch == b'o' {
                can_mem = true;
            }
        } else if ch == b'r' || ch == b'g' {
            can_gp = true;
        } else if ch == b'w' || ch == b'x' || ch == b'v' {
            can_fp = true;
        } else if ch == b'm' || ch == b'Q' || ch == b'o' {
            can_mem = true;
        }
    }
    let fp = is_float(ty);
    let is_reg = if x64 {
        fp && can_fp || !fp && can_gp
    } else {
        !can_mem && (fp && can_fp || !fp && can_gp)
    };
    return (is_reg, pl);
}

/// Analyze `O_ASM` register outputs backed by private non-escaping stack slots:
/// when slot `s` is used solely by an optional same-block pre-`O_ASM` `O_STORE` (for `+` inout),
/// output `k` of `O_ASM`, and an optional single same-block post-`O_ASM` `O_LOAD` of matching type,
/// elide `s`, skip the `O_SLOTADDR`/`O_STORE`/`O_LOAD`, and bind `init_v`/`load_i` directly to registers.
pub(package) fn plan_asm_outs(cr: &mut Core, x64: bool) {
    cr.asm_elide_slot.truncate(0);
    cr.asm_skip_inst.truncate(0);
    cr.asm_outs.truncate(0);
    if (cr.opf & lv::OP_ASM) == 0 {
        return;
    }
    let b = cr.b();
    let p = cr.p();
    let ns = b.slots.len();
    let ni = b.insts.len();
    if ns == 0 || ni == 0 {
        return;
    }
    fill(&mut cr.asm_elide_slot, ns, false);
    fill(&mut cr.asm_skip_inst, ni, false);
    let mut us = Vector::<Value>::new();
    for bi in 0..b.blocks.len() {
        let bk = b.blocks[bi];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op != O_ASM {
                continue;
            }
            let r = t.c;
            let no = asm_nout(b, r);
            for k in 0..no {
                let con = p.spell(p.msgs[b.msgs[asm_out_con(b, r, k) as usize] as usize]);
                let ty = asm_out_ty(b, r, k);
                if is_vec(ty) || in_mem(ty) || ty == T_I128 || ty == T_NONE {
                    continue;
                }
                let (is_reg, is_plus) = asm_out_is_reg(con, ty, x64);
                if !is_reg {
                    continue;
                }
                let av = b.pool[(t.a + k) as usize];
                if av == VNONE || (av & (VPARAM | VFLAG)) != 0 || b.insts[av as usize].op != O_SLOTADDR {
                    continue;
                }
                let s = b.insts[av as usize].a;
                if cr.asm_elide_slot[s as usize] {
                    continue;
                }
                // Inspect every use of any `O_SLOTADDR(s)` across the entire body.
                let mut ok = true;
                let mut st_i = NONE;
                let mut init_v = VNONE;
                let mut ld_i = NONE;
                let mut asm_hits: u32 = 0;
                for j in 0..ni as u32 {
                    let u = b.insts[j as usize];
                    if u.op == O_SLOTADDR {
                        continue;
                    }
                    lv::each_use(b, u, &mut us);
                    let mut n_ref: u32 = 0;
                    for ui in 0..us.len() {
                        let uv = us[ui];
                        if uv != VNONE && (uv & (VPARAM | VFLAG)) == 0 && b.insts[uv as usize].op == O_SLOTADDR && b.insts[uv as usize].a == s {
                            n_ref += 1;
                        }
                    }
                    if n_ref == 0 {
                        continue;
                    }
                    if j == i {
                        if n_ref != 1 {
                            ok = false;
                            break;
                        }
                        asm_hits += 1;
                        continue;
                    }
                    let in_bk = j >= bk.start && j < bk.start + bk.len;
                    if !in_bk || n_ref != 1 {
                        ok = false;
                        break;
                    }
                    if u.op == O_STORE && is_plus && j < i && st_i == NONE && (u.aux & MEM_VOLATILE) == 0 && u.c == 0 && u.a != VNONE && (u.a & (VPARAM | VFLAG)) == 0 && b.insts[u.a as usize].op == O_SLOTADDR && b.insts[u.a as usize].a == s && u.b != u.a && b.type_of(
                        u.b,
                    ) == ty {
                        st_i = j;
                        init_v = u.b;
                        continue;
                    }
                    if u.op == O_LOAD && j > i && ld_i == NONE && (u.aux & MEM_VOLATILE) == 0 && u.c == 0 && u.ty == ty && u.a != VNONE && (u.a & (VPARAM | VFLAG)) == 0 && b.insts[u.a as usize].op == O_SLOTADDR && b.insts[u.a as usize].a == s {
                        ld_i = j;
                        continue;
                    }
                    ok = false;
                    break;
                }
                if !ok || asm_hits != 1 || is_plus && st_i == NONE {
                    continue;
                }
                cr.asm_elide_slot[s as usize] = true;
                if st_i != NONE {
                    cr.asm_skip_inst[st_i as usize] = true;
                }
                if ld_i != NONE {
                    cr.asm_skip_inst[ld_i as usize] = true;
                }
                for j in 0..ni {
                    if b.insts[j].op == O_SLOTADDR && b.insts[j].a == s {
                        cr.asm_skip_inst[j] = true;
                    }
                }
                cr.asm_outs.push(AsmOutElide { asm_i: i, out_k: k, init_v: init_v, load_i: ld_i });
            }
        }
    }
}

const fn is_ident_byte(ch: u8) bool {
    return ch >= b'a' && ch <= b'z' || ch >= b'A' && ch <= b'Z' || ch >= b'0' && ch <= b'9' || ch == b'_' || ch == b'.';
}

const fn tok_eq_ci(s: str, lo: usize, hi: usize, pat: str) bool {
    if hi - lo != pat.len() {
        return false;
    }
    for k in 0..pat.len() {
        let mut a = s.byte_at(lo + k);
        if a >= b'A' && a <= b'Z' {
            a += 32;
        }
        if a != pat.byte_at(k) {
            return false;
        }
    }
    return true;
}

/// Return true when any `O_ASM` in `b` may read/write the frame pointer, stack pointer, or link
/// register (or invoke calls/syscalls), requiring a standard frame pointer prologue.
pub(package) const fn asm_needs_fp(p: &Package, b: &Body, x64: bool) bool {
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op != O_ASM {
            continue;
        }
        let r = t.c;
        for k in 0..asm_nclob(b, r) {
            let cl = p.spell(p.msgs[b.msgs[asm_clob(b, r, k) as usize] as usize]);
            if x64 {
                if tok_eq_ci(cl, 0, cl.len(), "rbp") || tok_eq_ci(cl, 0, cl.len(), "ebp") || tok_eq_ci(
                    cl,
                    0,
                    cl.len(),
                    "rsp",
                ) || tok_eq_ci(cl, 0, cl.len(), "esp") {
                    return true;
                }
            } else if tok_eq_ci(cl, 0, cl.len(), "x29") || tok_eq_ci(cl, 0, cl.len(), "fp") || tok_eq_ci(
                cl,
                0,
                cl.len(),
                "x30",
            ) || tok_eq_ci(cl, 0, cl.len(), "lr") || tok_eq_ci(cl, 0, cl.len(), "sp") {
                return true;
            }
        }
        let tpl = p.spell(p.msgs[b.msgs[asm_template(b, r) as usize] as usize]);
        let mut j: usize = 0;
        while j < tpl.len() {
            if !is_ident_byte(tpl.byte_at(j)) {
                j += 1;
                continue;
            }
            let st = j;
            while j < tpl.len() && is_ident_byte(tpl.byte_at(j)) {
                j += 1;
            }
            if x64 {
                if tok_eq_ci(tpl, st, j, "rbp") || tok_eq_ci(tpl, st, j, "ebp") || tok_eq_ci(tpl, st, j, "bp") || tok_eq_ci(
                    tpl,
                    st,
                    j,
                    "bpl",
                ) || tok_eq_ci(tpl, st, j, "rsp") || tok_eq_ci(tpl, st, j, "esp") || tok_eq_ci(tpl, st, j, "call") || tok_eq_ci(
                    tpl,
                    st,
                    j,
                    "callq",
                ) || tok_eq_ci(tpl, st, j, "push") || tok_eq_ci(tpl, st, j, "pushq") || tok_eq_ci(tpl, st, j, "pop") || tok_eq_ci(
                    tpl,
                    st,
                    j,
                    "popq",
                ) {
                    return true;
                }
            } else if tok_eq_ci(tpl, st, j, "x29") || tok_eq_ci(tpl, st, j, "w29") || tok_eq_ci(tpl, st, j, "fp") || tok_eq_ci(
                tpl,
                st,
                j,
                "x30",
            ) || tok_eq_ci(tpl, st, j, "w30") || tok_eq_ci(tpl, st, j, "lr") || tok_eq_ci(tpl, st, j, "sp") || tok_eq_ci(
                tpl,
                st,
                j,
                "wsp",
            ) || tok_eq_ci(tpl, st, j, "bl") || tok_eq_ci(tpl, st, j, "blr") || tok_eq_ci(tpl, st, j, "svc") {
                return true;
            }
        }
    }
    return false;
}
