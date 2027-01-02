// LIR package-level devirtualization, cold outlining, specialization, pruning, and merging.
import std::parallel::atomics as atm;
import lir::opt::core as *;
import lir::opt::dce_dedup as *;
import lir::opt::promote as *;
import lir::opt::analysis as *;
import lir::opt::ranges as *;
import lir::opt::thread as *;
import lir::opt::combines as *;
import lir::opt::mem_hoist as *;
import lir::opt::const_fold as *;
import lir::opt::pkg_fx as *;
import lir::ir as *;
import lir::inline as il;
import ir::core as core;
import lir::verify as lv;
import utils::par as par;
import ast::ast as ast;

pub(module) const fn self_call(pk: &Package, b: &Body, j: u32, c: Inst) bool {
    return c.op == O_CALL && pk.syms[b.syms[c.a as usize] as usize].def == j && pk.syms[b.syms[c.a as usize] as usize].kind == SK_FUNC;
}

const fn merge_syms_compat(o: Sym, a: Sym, c: usize, s: usize, called_by_own: &Vector<bool>) bool {
    if o.cold != a.cold || o.rare_callee != a.rare_callee || o.hot != a.hot {
        return false;
    }
    let same_local = o.linkage == SL_LOCAL && a.linkage == SL_LOCAL && o.unit == a.unit && o.own == a.own;
    let cross_ok = !o.own && !a.own && !called_by_own[c] && !called_by_own[s] && (o.unit == a.unit && o.linkage == a.linkage || o.linkage == SL_GLOBAL);
    return same_local || cross_ok;
}

const fn find_acc_self_call(pk: &Package, b: &Body, j: u32, start: u32, oi: u32, o: Inst) u32 {
    for side in 0..2 {
        let c = ast::pick(side == 0, o.a, o.b);
        if (c & (VPARAM | VFLAG)) != 0 || c < start || c >= oi || !self_call(pk, b, j, b.insts[c as usize]) || b.insts[c as usize].ty != o.ty {
            continue;
        }
        let mut ok = true;
        for i in c + 1..oi {
            let t = b.insts[i as usize];
            let traps = t.op >= O_SDIV && t.op <= O_UREM || t.op >= O_ADDO && t.op <= O_MULO || t.op == O_FPTOSI || t.op == O_FPTOUI;
            ok = ok && pure_op(t.op) && !traps && t.a != c && t.b != c && t.c != c;
        }
        if ok {
            return c;
        }
    }
    return NONE;
}

pub(module) const fn acc_call(pk: &Package, b: &Body, j: u32, start: u32, ri: u32) u32 {
    let oi = ri - 1;
    let o = b.insts[oi as usize];
    let ops = o.op == O_ADD || o.op == O_MUL || o.op == O_AND || o.op == O_OR || o.op == O_XOR;
    if oi < start || b.insts[ri as usize].a != oi || !ops || !is_int(o.ty) || o.ty == T_I128 || o.a == o.b {
        return NONE;
    }
    return find_acc_self_call(pk, b, j, start, oi, o);
}

pub(module) const fn acc_checked_call(pk: &Package, b: &Body, j: u32, k: u32, start: u32, ri: u32) (u32, u32, u32) {
    let oi = ri - 1;
    let o = b.insts[oi as usize];
    let r = b.insts[ri as usize];
    if oi <= start || o.op != O_ADDO || (o.aux & OV_SIGNED) != 0 || !is_int(o.ty) || o.ty == T_I128 || o.a == o.b {
        return (NONE, NONE, NONE);
    }
    if r.op != O_BR || r.a != (oi | VFLAG) || b.edge_nargs(r.b) != 0 || b.edge_nargs(r.c) != 0 {
        return (NONE, NONE, NONE);
    }
    let tb = b.edge_target(r.b);
    let okb = b.edge_target(r.c);
    if tb == k || okb == k || tb == okb {
        return (NONE, NONE, NONE);
    }
    let tbk = b.blocks[tb as usize];
    let obk = b.blocks[okb as usize];
    if tbk.len != 1 || tbk.param_len != 0 || b.insts[tbk.start as usize].op != O_PANIC {
        return (NONE, NONE, NONE);
    }
    if obk.len != 1 || obk.param_len != 0 || b.insts[obk.start as usize].op != O_RET || b.insts[obk.start as usize].a != oi {
        return (NONE, NONE, NONE);
    }
    let c = find_acc_self_call(pk, b, j, start, oi, o);
    if c != NONE {
        return (c, tb, okb);
    }
    return (NONE, NONE, NONE);
}

pub(module) const fn body_pure_for_checked_acc(pk: &Package, b: &Body, j: u32, trap_msg: u32) bool {
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op == O_CALL {
                if !self_call(pk, b, j, t) {
                    return false;
                }
            } else if t.op == O_PANIC {
                if t.a != trap_msg {
                    return false;
                }
            } else if t.op == O_STORE || t.op == O_MEMCPY || t.op == O_MEMSET || t.op == O_CALLIND || t.op == O_ASM || t.op == O_SYS && !sys_is_prefetch(
                t.aux,
            ) || t.op >= O_ALOAD && t.op <= O_FENCE || t.op >= O_VASTART && t.op <= O_VAEND || t.op == O_VOP && !droppable(
                t,
            ) {
                return false;
            }
        }
    }
    return true;
}

struct DcChunk {
    lo: usize,
    hi: usize,
    fix: Vector<(u32, u32, u32)>,
}

struct DcCtx {
    pk: *const Package,
    chunks: *mut DcChunk,
}

fn dc_chunk(raw: *mut void, c: usize) {
    // Safety: `raw` outlives `par::chunks`, `pk` is read-only, and chunk `c` owns `cx.chunks + c`.
    let cx = unsafe &*(raw as *const DcCtx);
    let pk = unsafe &*cx.pk;
    let ch = unsafe &mut *(cx.chunks + c);
    for k in ch.lo..ch.hi {
        let b = &pk.bodies[k];
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op != O_CALLIND || (t.a & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            let f = b.insts[t.a as usize];
            if f.op != O_SYMADDR || f.b != 0 {
                continue;
            }
            let sy = pk.syms[b.syms[f.a as usize] as usize];
            if sy.kind == SK_FUNC && sy.def != NONE && lv::call_fits(&pk.bodies[sy.def as usize], b, t.b) {
                ch.fix.push((k as u32, i as u32, f.a));
            }
        }
    }
}

/// Rewrite indirect calls through known function addresses into direct calls before level ordering and inlining,
/// scanning bodies across `jobs` workers and applying in deterministic body order.
pub(package) fn direct_calls_jobs(pk: &mut Package, jobs: u32) {
    let nb = pk.bodies.len();
    if nb == 0 {
        return;
    }
    let nc = (nb + CS_CHUNK - 1) / CS_CHUNK;
    let mut chunks = Vector::<DcChunk>::with_capacity(nc);
    for c in 0..nc {
        let lo = c * CS_CHUNK;
        let hi = (lo + CS_CHUNK).min(nb);
        chunks.push(DcChunk { lo: lo, hi: hi, fix: Vector::<(u32, u32, u32)>::new() });
    }
    let mut cx = DcCtx { pk: pk, chunks: chunks.as_mut_ptr() };
    par::chunks(nc, jobs, dc_chunk, &mut cx);
    for c in 0..nc {
        let fix = &chunks[c].fix;
        for q in 0..fix.len() {
            let (k, i, s) = (*fix)[q];
            let t = pk.bodies.index_mut(k as usize).insts.index_mut(i as usize);
            t.op = O_CALL;
            t.a = s;
        }
    }
}

const OUTLINE_MIN: u32 = 12;
const OUTLINE_ARGS: usize = 6;
const OUTLINE_MAX: u32 = 16;

const OC_PLACEHOLDER: u32 = 0x80000000u32;

// One cold helper extracted in parallel for body `body` (iteration `k`).
struct OcItem {
    body: u32,
    k: u32,
    no_pm: bool,
    cold: Body,
}

// Dynamic work-stealing outlining context: `nw` workers pull descending-size bodies one at a time
// (reusing one `Opt` + `ColdRegion` per worker, eliminating straggler bundling).
struct OcWorkCtx {
    pk: *const Package,
    bodies: *mut Body,
    fn_of: *const u32,
    todo: *const u32,
    ntodo: usize,
    next: atm::Atomic<usize>,
    out: *mut Vector<OcItem>,
}

fn oc_work_chunk(raw: *mut void, wid: usize) {
    // Safety: `raw` outlives `par::chunks`, `pk`/`fn_of`/`todo` are read-only, atomic `next` hands each
    // body index `j` to at most one worker, and worker `wid` exclusively owns `out[wid]`.
    let cx = unsafe &*(raw as *const OcWorkCtx);
    let pk = unsafe &*cx.pk;
    let bucket = unsafe &mut *(cx.out + wid);
    let mut o = Opt::new();
    let mut rg = ColdRegion::new();
    loop {
        let ti = cx.next.fetch_add(1, atm::MemoryOrder::Relaxed);
        if ti >= cx.ntodo {
            return;
        }
        let j = (unsafe *(cx.todo + ti)) as usize;
        let s = unsafe *(cx.fn_of + j);
        let bp = unsafe &mut *(cx.bodies + j);
        for k in 0..OUTLINE_MAX {
            if !o.cold_region(bp, &mut rg) {
                break;
            }
            let name = format("{}.cold{}", pk.spell(pk.syms[s as usize].name), k);
            if pk.find_symbol(&name) != NONE {
                break;
            }
            let mut cb = o.cold_body(pk, bp, &rg);
            o.cold_call(pk, bp, &rg, OC_PLACEHOLDER | k);
            bucket.push(OcItem { body: j as u32, k: k, no_pm: rg.no_pm, cold: cb.take_compact() });
        }
    }
}

pub(package) fn outline_cold(pk: &mut Package) {
    outline_cold_jobs(pk, 1);
}

/// Outline cold single-entry regions into dedicated `SL_LOCAL` cold helpers across `jobs` workers.
pub(package) fn outline_cold_jobs(pk: &mut Package, jobs: u32) {
    let nb = pk.bodies.len();
    if nb == 0 {
        return;
    }
    let mut fn_of = Vector::<u32>::new();
    fill(&mut fn_of, nb, NONE);
    for s in 0..pk.syms.len() {
        let y = pk.syms[s];
        if y.kind == SK_FUNC && y.def != NONE && y.def as usize < nb {
            fn_of[y.def as usize] = s as u32;
        }
    }
    let mut keys = Vector::<u64>::new();
    for j in 0..nb {
        let s = fn_of[j];
        let b = &pk.bodies[j];
        if s == NONE || pk.syms[s as usize].cold || b.naked || b.ct || b.tail_call || b.blocks.len() < 2 {
            continue;
        }
        let sz = b.blocks.len() as u64;
        keys.push(~sz << 32 | j as u64);
    }
    if keys.len() == 0 {
        return;
    }
    keys.sort();
    let mut todo = Vector::<u32>::with_capacity(keys.len());
    for i in 0..keys.len() {
        todo.push((keys[i] & 0xFFFFFFFFu64) as u32);
    }
    let nc = (jobs.max(1) as usize).min(todo.len());
    let mut chunks = Vector::<Vector<OcItem>>::with_capacity(nc);
    for _ in 0..nc {
        chunks.push(Vector::<OcItem>::new());
    }
    let bodies_ptr = pk.bodies.as_mut_ptr();
    let mut cx = OcWorkCtx {
        pk: pk,
        bodies: bodies_ptr,
        fn_of: fn_of.as_ptr(),
        todo: todo.as_ptr(),
        ntodo: todo.len(),
        next: atm::Atomic::<usize>::new(0usize),
        out: chunks.as_mut_ptr(),
    };
    par::chunks(nc, jobs, oc_work_chunk, &mut cx);
    let mut total: usize = 0;
    for c in 0..nc {
        total += chunks.at(c).len();
    }
    if total == 0 {
        return;
    }
    // Sort extracted items deterministically by ascending `(body, k)` before creating symbols.
    let mut order = Vector::<u64>::with_capacity(total);
    for c in 0..nc {
        let ch = chunks.at(c);
        for idx in 0..ch.len() {
            let it = ch.at(idx);
            order.push(it.body as u64 << 40 | it.k as u64 << 32 | c as u64 << 16 | idx as u64);
        }
    }
    order.sort();
    pk.bodies.reserve_exact(total);
    let mut mapped: [u32; 16] = [NONE; 16];
    let mut oi: usize = 0;
    while oi < order.len() {
        let j = (order[oi] >> 40) as usize;
        let s = fn_of[j];
        let first_added = pk.bodies.len();
        let mut end_oi = oi;
        while end_oi < order.len() && (order[end_oi] >> 40) as usize == j {
            let c = (order[end_oi] >> 16 & 0xFFFFu64) as usize;
            let idx = (order[end_oi] & 0xFFFFu64) as usize;
            let it = chunks.index_mut(c).index_mut(idx);
            let k = it.k as usize;
            let name = format("{}.cold{}", pk.spell(pk.syms[s as usize].name), k);
            let cs = pk.add_symbol(&name, SK_FUNC, SL_LOCAL);
            let cold_b = replace(&mut it.cold, Body::empty());
            pk.syms.index_mut(cs as usize).def = pk.bodies.len() as u32;
            let y = pk.syms[s as usize];
            let z = pk.syms.index_mut(cs as usize);
            z.unit = y.unit;
            z.own = y.own;
            z.cold = true;
            z.no_pm = it.no_pm;
            z.noinline = true;
            z.internal = true;
            mapped[k] = cs;
            pk.bodies.push(cold_b);
            end_oi += 1;
        }
        let bp = pk.bodies.index_mut(j);
        for q in 0..bp.syms.len() {
            let sv = bp.syms[q];
            if sv >= OC_PLACEHOLDER {
                bp.syms.set(q, mapped[(sv & 0x7FFFFFFFu32) as usize]);
            }
        }
        for ab in first_added..pk.bodies.len() {
            let cp = pk.bodies.index_mut(ab);
            for q in 0..cp.syms.len() {
                let sv = cp.syms[q];
                if sv >= OC_PLACEHOLDER {
                    cp.syms.set(q, mapped[(sv & 0x7FFFFFFFu32) as usize]);
                }
            }
        }
        oi = end_oi;
    }
}

// Single-entry cold CFG region descriptor and live-in/live-out scratch collected by `region_at`.
pub(module) struct ColdRegion {
    pub(module) entry: u32, // unique entry block of the cold region
    pub(module) nentry: usize,
    pub(module) ends: bool, // true if every exit terminates in panic/unreachable (noreturn)
    pub(module) rets: bool, // true if region returns directly from the enclosing function
    pub(module) no_pm: bool,
    pub(module) exit: u32, // unique rejoin block outside the region when `!ends && !rets`, else `NONE`
    pub(module) rty: u32, // return type of the outlined helper when rejoining with a single live-out value
    pub(module) blocks: Vector<u32>,
    pub(module) ins: Vector<Value>, // live-in values passed as parameters to the outlined helper
    pub(module) tys: Vector<u32>,
    pub(module) in_r: Vector<bool>,
    pub(module) noret: Vector<bool>,
    pub(module) npred: Vector<u32>,
    pub(module) inner: Vector<u32>,
    pub(module) touched: Vector<u32>,
    pub(module) iblk: Vector<u32>,
    pub(module) pblk: Vector<u32>,
    pub(module) uout: Vector<bool>,
    pub(module) sout: Vector<bool>,
    pub(module) loc: Vector<Value>,
    pub(module) vals: Vector<Value>,
}

extend ColdRegion {
    pub(module) const fn new() ColdRegion {
        return ColdRegion { entry: NONE, ends: true, exit: NONE, rty: T_NONE };
    }
}

const fn cold_value(rg: &ColdRegion, np0: u32, at: u32, v: Value) Value {
    for q in rg.nentry..rg.ins.len() {
        if rg.ins[q] == v {
            return VPARAM | np0 + q as u32;
        }
    }
    for q in 0..rg.loc.len() {
        if rg.loc[q] == v {
            return at + q as u32;
        }
    }
    return v;
}

const fn maybe_slot_ptr(b: &Body, root: Value) bool {
    let mut stk: [Value; 16] = [VNONE; 16];
    stk[0] = root;
    let mut sp: usize = 1;
    for _ in 0..32 {
        if sp == 0 {
            return false;
        }
        sp -= 1;
        let v = stk[sp];
        if v == VNONE || (v & VFLAG) != 0 {
            continue;
        }
        if (v & VPARAM) != 0 {
            let p = v & ~VPARAM;
            let e0 = b.blocks[0];
            if p < e0.param_start || p >= e0.param_start + e0.param_len as u32 {
                return true;
            }
            continue;
        }
        let t = b.insts[v as usize];
        if op_form(t.op) == F_SLOT {
            return true;
        }
        if t.op == O_PTRADD && sp < 16 {
            stk[sp] = t.a;
            sp += 1;
        } else if t.op == O_SELECT && sp + 2 <= 16 {
            stk[sp] = t.b;
            stk[sp + 1] = t.c;
            sp += 2;
        } else if t.op == O_PTRADD || t.op == O_SELECT {
            return true;
        }
    }
    return true;
}

const fn scalar_type(t: u32) bool {
    return t == T_I8 as u32 || t == T_I16 as u32 || t == T_I32 as u32 || t == T_I64 as u32 || t == T_F32 as u32 || t == T_F64 as u32 || t == T_PTR as u32;
}

const fn shared_dead(b: &Body, rg: &ColdRegion, k: u32) bool {
    let bk = b.blocks[k as usize];
    if !rg.noret[k as usize] || bk.param_len != 0 || bk.len == 0 || bk.len > 4 {
        return false;
    }
    let op = b.insts[(bk.start + bk.len - 1) as usize].op;
    return op == O_PANIC || op == O_UNREACHABLE;
}

// Whether block `exit` returns immediately without reading any value defined outside `exit` (at most 4
// instructions of pure constants/addresses ending in `O_RET`). When true, nothing in the caller is live
// across an outlined cold call jumping to `exit`.
const fn exit_trivially_returns(b: &Body, exit: u32) bool {
    if exit == NONE {
        return false;
    }
    let xb = b.blocks[exit as usize];
    if xb.len == 0 || xb.len > 4 {
        return false;
    }
    let t = b.insts[(xb.start + xb.len - 1) as usize];
    if t.op != O_RET {
        return false;
    }
    for i in xb.start..xb.start + xb.len - 1 {
        let f = op_form(b.insts[i as usize].op);
        if f != F_IMM && f != F_WIDE && f != F_SYM {
            return false;
        }
    }
    if t.a == VNONE {
        return true;
    }
    if (t.a & VPARAM) != 0 {
        let p = t.a & ~VPARAM;
        return p >= xb.param_start && p < xb.param_start + xb.param_len as u32;
    }
    if (t.a & VFLAG) != 0 {
        return false;
    }
    return t.a >= xb.start && t.a < xb.start + xb.len - 1;
}

extend Opt {
    fn cold_region(self: &mut Self, b: &Body, rg: &mut ColdRegion) bool {
        let nb = b.blocks.len();
        if nb < 2 || b.sig == NONE {
            return false;
        }
        fill(&mut rg.iblk, b.insts.len(), NONE);
        fill(&mut rg.pblk, b.params.len(), NONE);
        fill(&mut rg.npred, nb, 0);
        fill(&mut rg.noret, nb, false);
        for k in 0..nb {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                rg.iblk[i as usize] = k as u32;
            }
            for q in bk.param_start..bk.param_start + bk.param_len as u32 {
                rg.pblk[q as usize] = k as u32;
            }
            let t = term(b, k as u32);
            rg.noret[k] = t.op == O_UNREACHABLE || t.op == O_PANIC;
            b.succ_edges(t, &mut self.edges);
            for e in 0..self.edges.len() {
                rg.npred[b.edge_target(self.edges[e]) as usize] += 1;
            }
        }
        // The blocks whose every path ends the program: reverse order converges in 1-2 passes for acyclic tails.
        for _ in 0..nb {
            let mut more = false;
            for i in 0..nb {
                let k = nb - 1 - i;
                let t = term(b, k as u32);
                if rg.noret[k] || t.op == O_RET {
                    continue;
                }
                b.succ_edges(t, &mut self.edges);
                let mut all = self.edges.len() != 0;
                for e in 0..self.edges.len() {
                    all = all && rg.noret[b.edge_target(self.edges[e]) as usize];
                }
                if all {
                    rg.noret[k] = true;
                    more = true;
                }
            }
            if !more {
                break;
            }
        }
        // A region's entry: such a block entered from one that may return (`region_at` takes `edges`).
        fill(&mut rg.in_r, nb, false);
        fill(&mut rg.inner, nb, 0);
        let mut tg = Vector::<u32>::new();
        for k in 0..nb {
            if !rg.noret[k] {
                b.succ_edges(term(b, k as u32), &mut self.edges);
                for x in 0..self.edges.len() {
                    let e = b.edge_target(self.edges[x]);
                    if e != 0 && rg.noret[e as usize] && !rg.in_r[e as usize] {
                        rg.in_r[e as usize] = true;
                        tg.push(e);
                    }
                }
            }
        }
        for x in 0..tg.len() {
            rg.in_r[tg[x] as usize] = false;
        }
        for x in 0..tg.len() {
            if self.region_at(b, tg[x], rg, true) {
                return true;
            }
            Opt::clear_region_marks(rg);
        }
        // A rare non-returning-free block entered from a warm one.
        tg.truncate(0);
        for k in 0..nb {
            if (b.blocks[k].flags & BLOCK_RARE) != 0 {
                continue;
            }
            b.succ_edges(term(b, k as u32), &mut self.edges);
            for x in 0..self.edges.len() {
                let e = b.edge_target(self.edges[x]);
                if e != 0 && !rg.noret[e as usize] && (b.blocks[e as usize].flags & BLOCK_RARE) != 0 && !rg.in_r[e as usize] {
                    rg.in_r[e as usize] = true;
                    tg.push(e);
                }
            }
        }
        for x in 0..tg.len() {
            rg.in_r[tg[x] as usize] = false;
        }
        for x in 0..tg.len() {
            if self.region_at(b, tg[x], rg, false) {
                return true;
            }
            Opt::clear_region_marks(rg);
        }
        return false;
    }

    // Clear per-candidate `in_r` and `inner` entries touched by `region_at` in O(|region|).
    fn clear_region_marks(rg: &mut ColdRegion) {
        for r in 0..rg.blocks.len() {
            rg.in_r[rg.blocks[r] as usize] = false;
        }
        for r in 0..rg.touched.len() {
            rg.inner[rg.touched[r] as usize] = 0;
        }
        rg.touched.truncate(0);
    }

    // From region `rg`'s first block, grow the rare blocks and those that end the program whose every
    // predecessor is in the region (`region_at`), plus small shared terminal dead-end blocks (`shared_dead`)
    // reached from the region, in O(|region|) using a worklist over `rg.blocks`.
    fn grow_unlikely(self: &mut Self, b: &Body, rg: &mut ColdRegion) {
        let mut q: usize = 0;
        while q < rg.blocks.len() {
            let k = rg.blocks[q];
            q += 1;
            b.succ_edges(term(b, k), &mut self.edges);
            for x in 0..self.edges.len() {
                let s = b.edge_target(self.edges[x]);
                if rg.inner[s as usize] == 0 {
                    rg.touched.push(s);
                }
                rg.inner[s as usize] += 1;
                if s != 0 && !rg.in_r[s as usize] && (rg.inner[s as usize] == rg.npred[s as usize] && ((b.blocks[s as usize].flags & BLOCK_RARE) != 0 || rg.noret[s as usize]) || shared_dead(
                    b,
                    rg,
                    s,
                )) {
                    rg.in_r[s as usize] = true;
                    rg.blocks.push(s);
                }
            }
        }
    }

    // Collects a single-entry, acyclic cold region rooted at block `e` into `rg` for cold-code
    // outlining. For `ends == true`, captures a no-return cold tail (panic/unreachable); otherwise
    // grows an `BLOCK_RARE` region with at most one scalar-valued exit or return. Verifies size
    // `>= OUTLINE_MIN`, no escaping values/slots/params, and topological acyclicity before recording
    // live-in inputs in `rg.ins`.
    fn region_at(self: &mut Self, b: &Body, e: u32, rg: &mut ColdRegion, ends: bool) bool {
        let nb = b.blocks.len();
        rg.blocks.truncate(0);
        rg.touched.truncate(0);
        rg.blocks.push(e);
        rg.in_r[e as usize] = true;
        rg.ends = ends;
        rg.rets = false;
        rg.exit = NONE;
        rg.rty = T_NONE;
        let mut size: u32 = 0;
        if ends {
            let mut q: usize = 0;
            while q < rg.blocks.len() {
                let k = rg.blocks[q];
                q += 1;
                let t = term(b, k);
                if t.op == O_RET {
                    return false;
                }
                b.succ_edges(t, &mut self.edges);
                for x in 0..self.edges.len() {
                    let s = b.edge_target(self.edges[x]);
                    if s == 0 {
                        return false;
                    }
                    if rg.inner[s as usize] == 0 {
                        rg.touched.push(s);
                    }
                    rg.inner[s as usize] += 1;
                    if !rg.in_r[s as usize] {
                        rg.in_r[s as usize] = true;
                        rg.blocks.push(s);
                    }
                }
            }
            for r in 0..rg.blocks.len() {
                let k = rg.blocks[r];
                if k == e || rg.inner[k as usize] == rg.npred[k as usize] {
                    size += b.blocks[k as usize].len;
                }
            }
        } else {
            self.grow_unlikely(b, rg);
            for r in 0..rg.blocks.len() {
                let k = rg.blocks[r];
                let t = term(b, k);
                rg.rets = rg.rets || t.op == O_RET;
                b.succ_edges(t, &mut self.edges);
                for x in 0..self.edges.len() {
                    let s = b.edge_target(self.edges[x]);
                    if !rg.in_r[s as usize] {
                        if s == 0 || rg.exit != NONE && rg.exit != s {
                            return false;
                        }
                        rg.exit = s;
                    }
                }
                if k == e || rg.inner[k as usize] == rg.npred[k as usize] {
                    size += b.blocks[k as usize].len;
                }
            }
            let rw = b.pool[b.sig as usize + 2];
            if rg.exit != NONE {
                let xb = b.blocks[rg.exit as usize];
                if rg.rets || xb.param_len > 1 || xb.param_len == 1 && !scalar_type(b.params[xb.param_start as usize]) {
                    return false;
                }
                rg.rty = if xb.param_len == 1 {
                    b.params[xb.param_start as usize]
                } else {
                    T_NONE
                };
            } else if rg.rets {
                if (rw & AGG) != 0 {
                    rg.rty = T_NONE;
                } else if rw != T_NONE && !scalar_type(rw & ~(SIG_BOOL | SIG_NONNULL)) {
                    return false;
                } else {
                    rg.rty = rw;
                }
            } else {
                return false;
            }
        }
        if size < OUTLINE_MIN {
            return false;
        }
        let exits_to_ret = rg.rets || exit_trivially_returns(b, rg.exit);
        // Keep single-call returning slow paths inline in tiny warm wrappers: shrink-wrapping already makes
        // the fast path frameless while avoiding argument shuffles and a cross-section jump into cold text.
        if !ends && exits_to_ret && b.insts.len() as u32 <= size + 24 {
            let mut calls: u32 = 0;
            for r in 0..rg.blocks.len() {
                let bk = b.blocks[rg.blocks[r] as usize];
                for i in bk.start..bk.start + bk.len {
                    let op = b.insts[i as usize].op;
                    if op == O_CALL || op == O_CALLIND {
                        calls += 1;
                    }
                }
            }
            if calls <= 1 {
                return false;
            }
        }
        // When the caller never resumes after the outlined call (noreturn or immediate return), nothing is
        // live across the call, so `preserve_most` only bloats the outlined helper with dead saves.
        rg.no_pm = ends || exits_to_ret;
        // One way in & entry not looped: cheap O(|region|) checks before scanning the whole body.
        for r in 1..rg.blocks.len() {
            let k = rg.blocks[r] as usize;
            if rg.inner[k] != rg.npred[k] && !shared_dead(b, rg, k as u32) {
                return false;
            }
        }
        if rg.inner[e as usize] != 0 {
            return false;
        }
        fill(&mut rg.uout, b.insts.len(), false);
        fill(&mut rg.sout, b.slots.len(), false);
        for k in 0..nb {
            let excl = rg.in_r[k] && (k as u32 == e || rg.inner[k] == rg.npred[k]);
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                if !excl {
                    lv::uses_edges(b, b.insts[i as usize], &mut rg.vals);
                    for u in 0..rg.vals.len() {
                        let v = rg.vals[u];
                        if (v & (VPARAM | VFLAG)) == 0 {
                            rg.uout[v as usize] = true;
                        }
                    }
                }
            }
        }
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if op_form(t.op) == F_SLOT && rg.uout[i] {
                rg.sout[t.a as usize] = true;
            }
        }
        if !ends {
            for k in 0..nb {
                let excl = rg.in_r[k] && (k as u32 == e || rg.inner[k] == rg.npred[k]);
                let bk = b.blocks[k];
                if excl {
                    for i in bk.start..bk.start + bk.len {
                        if rg.uout[i as usize] {
                            return false;
                        }
                    }
                    continue;
                }
                for i in bk.start..bk.start + bk.len {
                    lv::uses_edges(b, b.insts[i as usize], &mut rg.vals);
                    for u in 0..rg.vals.len() {
                        let v = rg.vals[u];
                        if v != VNONE && (v & VPARAM) != 0 && (v & VFLAG) == 0 && rg.pblk[(v & ~VPARAM) as usize] != NONE {
                            let pb = rg.pblk[(v & ~VPARAM) as usize];
                            if rg.in_r[pb as usize] && (pb == e || rg.inner[pb as usize] == rg.npred[pb as usize]) {
                                return false;
                            }
                        }
                    }
                }
            }
        }
        // No loop: the region's blocks in an order where each comes after the region's edges into it.
        rg.vals.truncate(0);
        rg.vals.push(e);
        let mut q2: usize = 0;
        while q2 < rg.vals.len() {
            let k = rg.vals[q2];
            q2 += 1;
            b.succ_edges(term(b, k), &mut self.edges);
            for x in 0..self.edges.len() {
                let s = b.edge_target(self.edges[x]);
                if !rg.in_r[s as usize] {
                    continue;
                }
                rg.inner[s as usize] -= 1;
                if rg.inner[s as usize] == 0 {
                    rg.vals.push(s);
                }
            }
        }
        if rg.vals.len() != rg.blocks.len() {
            return false;
        }
        rg.ins.truncate(0);
        rg.tys.truncate(0);
        rg.loc.truncate(0);
        let eb = b.blocks[e as usize];
        rg.nentry = eb.param_len as usize;
        for p in eb.param_start..eb.param_start + eb.param_len as u32 {
            rg.ins.push(VPARAM | p);
            rg.tys.push(b.params[p as usize]);
        }
        let agg_ret = rg.rets && (b.pool[b.sig as usize + 2] & AGG) != 0;
        let allow_shared_slot = ends || rg.exit != NONE || agg_ret;
        for r in 0..rg.blocks.len() {
            let bk = b.blocks[rg.blocks[r] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                let f = op_form(t.op);
                if f == F_SLOT && rg.sout[t.a as usize] || f == F_ASM {
                    return false;
                }
                lv::uses_edges(b, t, &mut rg.vals);
                for u in 0..rg.vals.len() {
                    let v = rg.vals[u];
                    if v == VNONE || (v & VPARAM) == 0 && (v & VFLAG) != 0 {
                        return false;
                    }
                    let param = (v & VPARAM) != 0;
                    let at = if param {
                        rg.pblk[(v & ~VPARAM) as usize]
                    } else {
                        rg.iblk[v as usize]
                    };
                    if at != NONE && rg.in_r[at as usize] {
                        continue;
                    }
                    let vf = if param {
                        F_NONE
                    } else {
                        op_form(b.insts[v as usize].op)
                    };
                    if vf == F_IMM || vf == F_WIDE || vf == F_SYM || vf == F_SLOT && !rg.sout[b.insts[v as usize].a as usize] {
                        let mut seen = false;
                        for w in 0..rg.loc.len() {
                            seen = seen || rg.loc[w] == v;
                        }
                        if !seen {
                            rg.loc.push(v);
                        }
                        continue;
                    }
                    if !allow_shared_slot && vf == F_SLOT && rg.sout[b.insts[v as usize].a as usize] {
                        return false;
                    }
                    let ty = if param {
                        b.params[(v & ~VPARAM) as usize] as u32
                    } else {
                        b.insts[v as usize].ty as u32
                    };
                    if at == NONE || !scalar_type(ty) {
                        return false;
                    }
                    let mut have = false;
                    for w in 0..rg.ins.len() {
                        have = have || rg.ins[w] == v;
                    }
                    if !have {
                        if rg.ins.len() == OUTLINE_ARGS {
                            return false;
                        }
                        rg.ins.push(v);
                        rg.tys.push(ty);
                    }
                }
            }
        }
        if rg.rets && !agg_ret && b.slots.len() != 0 {
            for w in 0..rg.ins.len() {
                if rg.tys[w] == T_PTR as u32 && maybe_slot_ptr(b, rg.ins[w]) {
                    return false;
                }
            }
        }
        for x in rg.nentry + 1..rg.ins.len() {
            let mut y = x;
            while y > rg.nentry && rg.ins[y - 1] > rg.ins[y] {
                rg.ins.swap(y - 1, y);
                rg.tys.swap(y - 1, y);
                y -= 1;
            }
        }
        rg.entry = e;
        return true;
    }

    fn cold_body(self: &mut Self, pk: &Package, b: &Body, rg: &ColdRegion) Body {
        let mut c = Body::empty();
        b.copy_into(&mut c);
        let np0 = c.params.len() as u32;
        let n = rg.ins.len() as u32;
        for q in 0..rg.tys.len() {
            c.params.push(rg.tys[q] as u8);
        }
        let eb = b.blocks[rg.entry as usize];
        let ne = eb.param_len as u32;
        let mut args = Vector::<Value>::with_capacity(ne as usize);
        for q in 0..ne {
            args.push(VPARAM | np0 + q);
        }
        let ed = c.edge(rg.entry, args[0..args.len()]);
        let at = c.insts.len() as u32;
        for q in 0..rg.loc.len() {
            c.insts.push(b.insts[rg.loc[q] as usize]);
        }
        c.insts.push(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: ed, b: 0, c: 0 });
        for _ in 0..rg.loc.len() + 1 {
            c.locs.push(b.locs[eb.start as usize]);
            if c.inl.len() != 0 {
                c.inl.push(b.inl[eb.start as usize]);
            }
        }
        let have_counts = c.counts.len() == c.blocks.len() && c.counts.len() != 0;
        let last = c.blocks.len() as u32;
        c.blocks.push(c.blocks[0]);
        c.blocks.set(
            0,
            Block { start: at, len: rg.loc.len() as u32 + 1, param_start: np0, param_len: n as u16, flags: 0 },
        );
        if have_counts {
            let old0 = c.counts[0];
            c.counts.push(old0);
            c.counts[0] = b.counts[rg.entry as usize];
        }
        for k in 1..c.blocks.len() as u32 {
            c.succ_edges(term(&c, k), &mut self.edges);
            for x in 0..self.edges.len() {
                if c.edge_target(self.edges[x]) == 0 {
                    c.pool.set(self.edges[x] as usize, last);
                }
            }
        }
        if rg.exit != NONE {
            let xb = b.blocks[rg.exit as usize];
            let rp = c.params.len() as u32;
            if xb.param_len == 1 {
                c.params.push(rg.rty as u8);
            }
            let ra = c.insts.len() as u32;
            c.insts.push(
                Inst {
                    op: O_RET,
                    ty: T_NONE,
                    aux: 0,
                    a: ast::pick(xb.param_len == 1, VPARAM | rp, VNONE),
                    b: VNONE,
                    c: VNONE,
                },
            );
            c.locs.push(b.locs[eb.start as usize]);
            if c.inl.len() != 0 {
                c.inl.push(b.inl[eb.start as usize]);
            }
            let rb = c.blocks.len() as u32;
            c.blocks.push(Block { start: ra, len: 1, param_start: rp, param_len: xb.param_len, flags: 0 });
            if have_counts {
                c.counts.push(b.counts[rg.entry as usize]);
            }
            for r in 0..rg.blocks.len() {
                c.succ_edges(term(&c, rg.blocks[r]), &mut self.edges);
                for x in 0..self.edges.len() {
                    if c.edge_target(self.edges[x]) == rg.exit {
                        c.pool.set(self.edges[x] as usize, rb);
                    }
                }
            }
        }
        c.sig = c.signature(rg.tys[0..rg.tys.len()], n, false, rg.rty);
        c.refs.truncate(0);
        c.owned.truncate(0);
        c.ranges.truncate(0);
        c.rels.truncate(0);
        c.field_ranges.truncate(0);
        c.field_rels.truncate(0);
        c.bools = 0;
        for r in 0..rg.blocks.len() {
            let bk = c.blocks[rg.blocks[r] as usize];
            for i in bk.start..bk.start + bk.len {
                let mut t = c.insts[i as usize];
                let f = op_form(t.op);
                if lv::operand_a(f) {
                    t.a = cold_value(rg, np0, at, t.a);
                }
                if lv::operand_b(f) {
                    t.b = cold_value(rg, np0, at, t.b);
                }
                if lv::operand_c(f) {
                    t.c = cold_value(rg, np0, at, t.c);
                }
                c.insts.set(i as usize, t);
                if f == F_CALL || f == F_CALLIND {
                    for q in t.c..t.c + t.aux as u32 {
                        c.pool.set(q as usize, cold_value(rg, np0, at, c.pool[q as usize]));
                    }
                } else if f == F_VOP {
                    for q in t.a..t.a + t.b {
                        c.pool.set(q as usize, cold_value(rg, np0, at, c.pool[q as usize]));
                    }
                }
                c.succ_edges(t, &mut self.edges);
                for x in 0..self.edges.len() {
                    let e = self.edges[x];
                    for q in 0..c.edge_nargs(e) {
                        let w = e + 2 + q;
                        c.pool.set(w as usize, cold_value(rg, np0, at, c.pool[w as usize]));
                    }
                }
            }
        }
        self.forget();
        self.tables(pk, &c, K_GRAPH);
        self.fresh(&c);
        self.rebuild(pk, &mut c);
        self.forget();
        return c;
    }

    fn cold_call(self: &mut Self, pk: &Package, b: &mut Body, rg: &ColdRegion, cs: u32) {
        let eb = b.blocks[rg.entry as usize];
        let n = rg.ins.len() as u32;
        let sig = b.signature(rg.tys[0..rg.tys.len()], n, false, rg.rty);
        let args = b.pool.len() as u32;
        for q in 0..rg.ins.len() {
            b.pool.push(rg.ins[q]);
        }
        b.syms.push(cs);
        let at = b.insts.len() as u32;
        let loc = b.locs[eb.start as usize];
        let inl = b.inl.len() != 0;
        let il = if inl {
            b.inl[eb.start as usize]
        } else {
            0
        };
        let rt = (rg.rty & ~(SIG_BOOL | SIG_NONNULL)) as u8;
        b.insts.push(Inst { op: O_CALL, ty: rt, aux: n as u16, a: b.syms.len() as u32 - 1, b: sig, c: args });
        let v = ast::pick(rt == T_NONE, VNONE, at);
        let end = if rg.ends {
            Inst { op: O_UNREACHABLE, ty: T_NONE, aux: 0, a: 0, b: 0, c: 0 }
        } else if rg.rets {
            Inst { op: O_RET, ty: T_NONE, aux: 0, a: v, b: VNONE, c: VNONE }
        } else {
            let one: [Value; 1] = [v];
            let e = b.edge(rg.exit, one[0..ast::pick(v == VNONE, 0usize, 1usize)]);
            Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 }
        };
        b.insts.push(end);
        for _ in 0..2 {
            b.locs.push(loc);
            if inl {
                b.inl.push(il);
            }
        }
        b.blocks.set(
            rg.entry as usize,
            Block {
                start: at,
                len: 2,
                param_start: eb.param_start,
                param_len: eb.param_len,
                flags: eb.flags | ast::pick(rg.ends, BLOCK_COLD, BLOCK_UNLIKELY),
            },
        );
        self.renumber(pk, b);
    }
}

/// Clone `Sym.internal` functions whose unit-local direct calls all pass identical constants to a scalar parameter (IPA-CP).
pub(package) fn specialize(pk: &mut Package) {
    let n = pk.bodies.len();
    let held = pk.held_bodies();
    let ns = pk.syms.len();
    let owner = pk.body_owners();
    let mut mask = Vector::<u64>::new();
    fill(&mut mask, ns, 0);
    let mut seen = Vector::<bool>::new();
    fill(&mut seen, ns, false);
    let mut ext = Vector::<u32>::new();
    fill(&mut ext, ns, 0);
    let mut vals = Map::<u64, Inst>::new();
    for k in 0..held {
        if owner[k] == NONE {
            continue;
        }
        let caller_sy = pk.syms[owner[k] as usize];
        let b = &pk.bodies[k];
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op != O_CALL {
                continue;
            }
            let s = b.syms[t.a as usize];
            let f = pk.syms[s as usize];
            if !f.internal && !f.pkg_internal || f.own != caller_sy.own || f.def == NONE || f.def as usize >= held || f.unit != caller_sy.unit {
                continue;
            }
            let e = &pk.bodies[f.def as usize];
            if !f.noinline && e.insts.len() <= 24 {
                continue;
            }
            if !seen[s as usize] {
                seen[s as usize] = true;
                let np = e.blocks[0].param_len as u32;
                if e.sig != NONE && !e.naked && e.pool[e.sig as usize] == np && (e.pool[(e.sig + 1) as usize] & SIG_VARIADIC) == 0 {
                    mask[s as usize] = if np >= 64 {
                        ~0u64
                    } else {
                        (1u64 << np as u64) - 1
                    };
                }
            }
            if t.aux as u32 != e.blocks[0].param_len as u32 {
                mask[s as usize] = 0;
            }
            if k as u32 != f.def {
                ext[s as usize] += 1;
            }
            for q in 0..(t.aux as u32).min(64) {
                if (mask[s as usize] >> q as u64 & 1) == 0 {
                    continue;
                }
                let v = b.pool[(t.c + q) as usize];
                if k as u32 == f.def && v == b.param(0, q) {
                    continue;
                }
                let key = s as u64 << 6 | q as u64;
                let mut c = iconst(T_I8, 0);
                let fits = const_inst(b, v, &mut c) && c.ty == e.params[(e.blocks[0].param_start + q) as usize] && (e.pool[(e.sig + 3 + q) as usize] & AGG) == 0;
                let same = switch vals.get(&key) {
                    Some(w) => same_const(*w, c),
                    None => true,
                };
                if fits && same {
                    vals.insert(key, c);
                } else {
                    mask[s as usize] &= ~(1u64 << q as u64);
                }
            }
        }
    }
    // Phase 2: Clone surviving candidates, retarget unit-local callers, and splice into `pk.bodies`.
    let mut copy = Vector::<u32>::new();
    fill(&mut copy, ns, NONE);
    let mut made = Vector::<Body>::new();
    let mut made_sym = Vector::<u32>::new();
    let mut made_of = Vector::<u32>::new();
    for s in 0..ns {
        let m = mask[s];
        if m == 0 || ext[s] == 0 {
            continue;
        }
        let mut all = true;
        for q in 0..64u32 {
            all = all && ((m >> q as u64 & 1) == 0 || vals.get(&(s as u64 << 6 | q as u64)).is_some());
        }
        if !all {
            continue;
        }
        let f = pk.syms[s];
        let name = format("{}.cp{}", pk.spell(f.name), m);
        let mut c = pk.find_symbol(&name);
        if c == NONE {
            c = pk.add_symbol(&name, SK_FUNC, SL_GLOBAL);
        } else if pk.syms[c as usize].kind != SK_FUNC || pk.syms[c as usize].def != NONE {
            continue;
        }
        let y = pk.syms.index_mut(c as usize);
        y.unit = f.unit;
        y.own = f.own;
        y.internal = true;
        y.pkg_internal = true;
        y.synth = true;
        y.cold = f.cold;
        y.hot = f.hot;
        y.noinline = f.noinline;
        y.always = f.always;
        y.sec = f.sec;
        copy[s] = c;
        made.push(pk.bodies[f.def as usize].compact());
        made_sym.push(c);
        made_of.push(s as u32);
    }
    if made.len() == 0 {
        return;
    }
    for k in 0..held + made.len() {
        let caller = if k < held {
            owner[k]
        } else {
            made_sym[k - held]
        };
        if caller == NONE {
            continue;
        }
        let cown = pk.syms[caller as usize].own;
        let unit = pk.syms[caller as usize].unit;
        let b = if k < held {
            pk.bodies.index_mut(k)
        } else {
            made.index_mut(k - held)
        };
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op != O_CALL {
                continue;
            }
            let s = b.syms[t.a as usize];
            if copy[s as usize] == NONE || pk.syms[s as usize].own != cown || pk.syms[s as usize].unit != unit {
                continue;
            }
            let m = mask[s as usize];
            let mut ok = true;
            for q in 0..(t.aux as u32).min(64) {
                if (m >> q as u64 & 1) == 0 {
                    continue;
                }
                let v = b.pool[(t.c + q) as usize];
                let mut c = iconst(T_I8, 0);
                let own = k >= held && made_of[k - held] == s && v == b.param(0, q);
                ok = ok && (own || const_inst(b, v, &mut c) && (switch vals.get(&(s as u64 << 6 | q as u64)) {
                    Some(w) => same_const(*w, c),
                    None => false,
                }));
            }
            if ok {
                retarget(b, i as u32, copy[s as usize], m);
            }
        }
    }
    for j in 0..made.len() {
        let s = made_of[j];
        let mut cs = Vector::<Inst>::with_capacity(64);
        for q in 0..64u32 {
            cs.push(
                switch vals.get(&(s as u64 << 6 | q as u64)) {
                    Some(w) => *w,
                    None => iconst(T_I8, 0),
                },
            );
        }
        drop_params(made.index_mut(j), mask[s as usize], &cs);
    }
    let k0 = made.len() as u32;
    if pk.held.body != NONE {
        for s in 0..pk.syms.len() {
            let y = pk.syms.index_mut(s);
            if y.kind == SK_FUNC && y.def != NONE && y.def >= pk.held.body {
                y.def += k0;
            }
        }
        pk.held.body += k0;
    }
    let mut hb = Vector::<Body>::with_capacity(n - held);
    while pk.bodies.len() > held {
        hb.push(pk.bodies.pop().unwrap());
    }
    pk.bodies.reserve_exact(made.len());
    for j in 0..made.len() {
        pk.syms.index_mut(made_sym[j] as usize).def = pk.bodies.len() as u32;
        pk.bodies.push(made.index_mut(j).take_compact());
    }
    while let Some(b) = hb.pop() {
        pk.bodies.push(b);
    }
}

pub(module) const fn entry_of(e: Block, fwd: &Vector<Value>, v: Value) u32 {
    if v == VNONE || (v & VPARAM) == 0 {
        return NONE;
    }
    if (v & ~VPARAM) >= e.param_start && (v & ~VPARAM) < e.param_start + fwd.len() as u32 {
        return (v & ~VPARAM) - e.param_start;
    }
    for k in 0..fwd.len() {
        if fwd[k] == v {
            return k as u32;
        }
    }
    return NONE;
}

const fn const_inst(b: &Body, v: Value, out: &mut Inst) bool {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op != O_ICONST && t.op != O_FCONST || t.ty == T_I128 || is_vec(t.ty) {
        return false;
    }
    *out = Inst { op: t.op, ty: t.ty, aux: 0, a: t.a, b: t.b, c: VNONE };
    return true;
}

const fn same_const(x: Inst, y: Inst) bool {
    return x.op == y.op && x.ty == y.ty && x.a == y.a && x.b == y.b;
}

fn retarget(b: &mut Body, i: u32, sym: u32, mask: u64) {
    let t = b.insts[i as usize];
    let mut ls = NONE;
    for x in 0..b.syms.len() {
        if b.syms[x] == sym {
            ls = x as u32;
        }
    }
    if ls == NONE {
        b.syms.push(sym);
        ls = b.syms.len() as u32 - 1;
    }
    let mut args = Vector::<Value>::with_capacity(t.aux as usize);
    let mut ps = Vector::<u32>::with_capacity(t.aux as usize);
    for q in 0..t.aux as u32 {
        if q >= 64 || (mask >> q as u64 & 1) == 0 {
            args.push(b.pool[(t.c + q) as usize]);
            ps.push(b.pool[(t.b + 3 + q) as usize]);
        }
    }
    let gone = t.aux as u32 - args.len() as u32;
    let fl = b.pool[(t.b + 1) as usize];
    let ret = b.pool[(t.b + 2) as usize];
    let sg = b.signature(&ps, (fl & ~SIG_FLAGS) - gone, false, ret);
    b.pool[sg as usize + 1] |= fl & SIG_NOINLINE;
    let c = b.pool_list(&args);
    let u = b.insts.index_mut(i as usize);
    u.a = ls;
    u.aux = args.len() as u8;
    u.b = sg;
    u.c = c;
}

fn drop_params(b: &mut Body, mask: u64, cs: &Vector<Inst>) {
    let e = b.blocks[0];
    let np = e.param_len as u32;
    let nb = b.blocks.len() as u32;
    let mut types = Vector::<u8>::with_capacity(np as usize);
    let mut ps = Vector::<u32>::with_capacity(np as usize);
    for q in 0..np {
        if q >= 64 || (mask >> q as u64 & 1) == 0 {
            types.push(b.params[(e.param_start + q) as usize]);
            ps.push(b.pool[(b.sig + 3 + q) as usize]);
        }
    }
    let gone = np - types.len() as u32;
    let ne = b.add_block(&types);
    if b.counts.len() + 1 == b.blocks.len() {
        b.counts.push(b.counts[0]);
    }
    let at = b.locs[e.start as usize];
    b.begin(ne);
    let mut args = Vector::<Value>::with_capacity(np as usize);
    let mut kept: u32 = 0;
    for q in 0..np {
        if q < 64 && (mask >> q as u64 & 1) != 0 {
            args.push(b.emit(cs[q as usize], at));
        } else {
            args.push(b.param(ne, kept));
            kept += 1;
        }
    }
    let _ = b.emit(jump(b.edge(ne, &args)), at);
    if b.inl.len() != 0 {
        for _ in 0..gone + 1 {
            b.inl.push(0);
        }
    }
    let mut es = Vector::<u32>::new();
    for k in 0..nb {
        let bk = b.blocks[k as usize];
        if bk.len == 0 {
            continue;
        }
        b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut es);
        for x in 0..es.len() {
            if b.pool[es[x] as usize] == 0 {
                b.pool[es[x] as usize] = ne;
            }
        }
    }
    let old = b.blocks[0];
    b.blocks.set(0, b.blocks[ne as usize]);
    b.blocks.set(ne as usize, old);
    let fl = b.pool[(b.sig + 1) as usize];
    let ret = b.pool[(b.sig + 2) as usize];
    b.sig = b.signature(&ps, (fl & ~SIG_VARIADIC) - gone, false, ret);
    remap_param_meta(b, mask);
}

fn remap_param_meta(b: &mut Body, mask: u64) {
    let below = |q: u64| q - if q >= 64 {
        mask.count_ones() as u64
    } else {
        (mask & (1u64 << q) - 1).count_ones() as u64
    };
    if b.refs.len() != 0 {
        let mut rs = Vector::<u32>::with_capacity(b.refs.len());
        for q in 0..b.refs.len() {
            if q >= 64 || (mask >> q as u64 & 1) == 0 {
                rs.push(b.refs[q]);
            }
        }
        b.refs = rs;
    }
    let mut os = Vector::<u64>::with_capacity(b.owned.len());
    for x in 0..b.owned.len() {
        let p = b.owned[x] >> 32;
        if p >= 64 || (mask >> p & 1) == 0 {
            os.push(below(p) << 32 | b.owned[x] & 0xFFFFFFFF);
        }
    }
    b.owned = os;
    let mut bs: u64 = 0;
    let mut sp: u64 = 0;
    for q in 0..64u64 {
        if (mask >> q & 1) == 0 {
            if (b.bools >> q & 1) != 0 {
                bs |= 1u64 << below(q);
            }
            if (b.sec_params >> q & 1) != 0 {
                sp |= 1u64 << below(q);
            }
        }
    }
    b.bools = bs;
    b.sec_params = sp;
    let mut rs = Vector::<u64>::with_capacity(b.ranges.len());
    for x in 0..b.ranges.len() / 3 {
        let q = b.ranges[3 * x] >> 1;
        if q == RET_RANGE_PARAM {
            rs.push(b.ranges[3 * x]);
            rs.push(b.ranges[3 * x + 1]);
            rs.push(b.ranges[3 * x + 2]);
        } else if q >= 64 || (mask >> q & 1) == 0 {
            rs.push(below(q) << 1 | b.ranges[3 * x] & 1);
            rs.push(b.ranges[3 * x + 1]);
            rs.push(b.ranges[3 * x + 2]);
        }
    }
    b.ranges = rs;
    if b.rels.len() != 0 {
        let mut rls = Vector::<u64>::with_capacity(b.rels.len());
        for x in 0..b.rels.len() {
            let rec = b.rels[x];
            let q1 = rec >> 36 & 0xFFFFFF;
            let q2 = rec >> 12 & 0xFFFFFF;
            let r1 = q1 == REL_RET_PARAM;
            let r2 = q2 == REL_RET_PARAM;
            if (r1 || q1 >= 64 || (mask >> q1 & 1) == 0) && (r2 || q2 >= 64 || (mask >> q2 & 1) == 0) {
                let nq1 = ast::pick(r1, REL_RET_PARAM, below(q1));
                let nq2 = ast::pick(r2, REL_RET_PARAM, below(q2));
                rls.push(nq1 << 36 | nq2 << 12 | rec & 0xFFF);
            }
        }
        b.rels = rls;
    }
    if b.field_ranges.len() != 0 {
        let mut w: usize = 0;
        for x in 0..b.field_ranges.len() / 3 {
            let head = b.field_ranges[3 * x];
            let q = head >> 40;
            if q >= 64 || (mask >> q & 1) == 0 {
                b.field_ranges[w] = below(q) << 40 | head & 0xFFFFFFFFFFu64;
                b.field_ranges[w + 1] = b.field_ranges[3 * x + 1];
                b.field_ranges[w + 2] = b.field_ranges[3 * x + 2];
                w += 3;
            }
        }
        b.field_ranges.truncate(w);
    }
    if b.field_rels.len() != 0 {
        let mut w: usize = 0;
        for x in 0..b.field_rels.len() / 2 {
            let w0 = b.field_rels[2 * x];
            let w1 = b.field_rels[2 * x + 1];
            let f1 = (w0 & FREL_IS_FIELD) != 0;
            let f2 = (w1 & FREL_IS_FIELD) != 0;
            let q1 = w0 >> FREL_K_SHIFT & FREL_K_MASK;
            let q2 = w1 >> FREL_K_SHIFT & FREL_K_MASK;
            let r1 = !f1 && q1 == FREL_RET as u64;
            let r2 = !f2 && q2 == FREL_RET as u64;
            if (r1 || q1 >= 64 || (mask >> q1 & 1) == 0) && (r2 || q2 >= 64 || (mask >> q2 & 1) == 0) {
                let nq1 = ast::pick(r1, FREL_RET, below(q1));
                let nq2 = ast::pick(r2, FREL_RET, below(q2));
                b.field_rels[w] = w0 & ~(FREL_K_MASK << FREL_K_SHIFT) | nq1 << FREL_K_SHIFT;
                b.field_rels[w + 1] = w1 & ~(FREL_K_MASK << FREL_K_SHIFT) | nq2 << FREL_K_SHIFT;
                w += 2;
            }
        }
        b.field_rels.truncate(w);
    }
}

fn has_entry_pred(b: &Body) bool {
    let mut es = Vector::<u32>::new();
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        if bk.len == 0 {
            continue;
        }
        b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut es);
        for x in 0..es.len() {
            if b.pool[es[x] as usize] == 0 {
                return true;
            }
        }
    }
    return false;
}

fn used_params(b: &Body, self_sym: u32, sig_np: u32) u64 {
    let e = b.blocks[0];
    let p0 = e.param_start;
    let lim = sig_np.min(64);
    let mut used: u64 = 0;
    let mark = |v: Value, u: &mut u64| {
        if v != VNONE && (v & VPARAM) != 0 {
            let pid = v & ~VPARAM;
            if pid >= p0 && pid < p0 + lim {
                *u |= 1u64 << (pid - p0) as u64;
            }
        }
    };
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        let m = lv::op_use_mask(t.op);
        if (m & lv::U_A) != 0 {
            mark(t.a, &mut used);
        }
        if (m & lv::U_B) != 0 {
            mark(t.b, &mut used);
        }
        if (m & lv::U_C) != 0 {
            mark(t.c, &mut used);
        }
        if (m & lv::U_POOL) != 0 {
            if t.op == O_CALL || t.op == O_CALLIND {
                let is_self = t.op == O_CALL && b.syms[t.a as usize] == self_sym;
                for q in 0..t.aux as u32 {
                    let v = b.pool[(t.c + q) as usize];
                    if is_self && q < lim && v == (VPARAM | p0 + q) {
                        continue;
                    }
                    mark(v, &mut used);
                }
            } else {
                for q in 0..t.b {
                    mark(b.pool[(t.a + q) as usize], &mut used);
                }
            }
        }
        if (m & lv::U_EDGE) != 0 {
            let nec = edge_count(t);
            for ei in 0..nec {
                let ed = edge_of(b, t, ei);
                for q in 0..b.edge_nargs(ed) {
                    mark(b.edge_arg(ed, q), &mut used);
                }
            }
        }
    }
    return used;
}

fn retarget_dae(b: &mut Body, i: u32, mask: u64) {
    let t = b.insts[i as usize];
    let sig_np = b.pool[t.b as usize];
    let fl = b.pool[(t.b + 1) as usize];
    let ret = b.pool[(t.b + 2) as usize];
    let mut ps = Vector::<u32>::with_capacity(sig_np as usize);
    for q in 0..sig_np {
        if q >= 64 || (mask >> q as u64 & 1) == 0 {
            ps.push(b.pool[(t.b + 3 + q) as usize]);
        }
    }
    let mut args = Vector::<Value>::with_capacity(t.aux as usize);
    for q in 0..t.aux as u32 {
        if q >= 64 || (mask >> q as u64 & 1) == 0 {
            args.push(b.pool[(t.c + q) as usize]);
        }
    }
    let gone = sig_np - ps.len() as u32;
    let sg = b.signature(&ps, (fl & ~SIG_FLAGS) - gone, false, ret);
    b.pool[sg as usize + 1] |= fl & SIG_NOINLINE;
    let c = b.pool_list(&args);
    let u = b.insts.index_mut(i as usize);
    u.aux = args.len() as u16;
    u.b = sg;
    u.c = c;
}

fn strip_dead_params(b: &mut Body, mask: u64) {
    let e = b.blocks[0];
    let p0 = e.param_start;
    let total_np = e.param_len as u32;
    let sig_np = b.pool[b.sig as usize];
    let fl = b.pool[(b.sig + 1) as usize];
    let ret = b.pool[(b.sig + 2) as usize];
    let below = |q: u64| q - if q >= 64 {
        mask.count_ones() as u64
    } else {
        (mask & (1u64 << q) - 1).count_ones() as u64
    };
    let mut ps = Vector::<u32>::with_capacity(sig_np as usize);
    for q in 0..sig_np {
        if q >= 64 || (mask >> q as u64 & 1) == 0 {
            ps.push(b.pool[(b.sig + 3 + q) as usize]);
        }
    }
    let old_end = p0 + total_np;
    let mut kept: u32 = 0;
    for q in 0..total_np {
        if q >= 64 || (mask >> q as u64 & 1) == 0 {
            b.params[(p0 + kept) as usize] = b.params[(p0 + q) as usize];
            kept += 1;
        }
    }
    let gone_p = total_np - kept;
    let old_plen = b.params.len() as u32;
    for q in old_end..old_plen {
        b.params[(q - gone_p) as usize] = b.params[q as usize];
    }
    b.params.truncate((old_plen - gone_p) as usize);
    b.blocks.index_mut(0).param_len = kept as u16;
    for k in 1..b.blocks.len() {
        if b.blocks[k].param_start >= old_end {
            b.blocks.index_mut(k).param_start -= gone_p;
        }
    }
    let remap = |v: Value| {
        if v != VNONE && (v & VPARAM) != 0 {
            let pid = v & ~VPARAM;
            if pid >= p0 && pid < old_end {
                let q = pid - p0;
                return VPARAM | p0 + below(q) as u32;
            }
            if pid >= old_end {
                return VPARAM | pid - gone_p;
            }
        }
        return v;
    };
    let mut pool_done = Vector::<bool>::new();
    pool_done.resize_default(b.pool.len());
    for i in 0..b.insts.len() {
        let mut t = b.insts[i];
        let m = lv::op_use_mask(t.op);
        if (m & lv::U_A) != 0 {
            t.a = remap(t.a);
        }
        if (m & lv::U_B) != 0 {
            t.b = remap(t.b);
        }
        if (m & lv::U_C) != 0 {
            t.c = remap(t.c);
        }
        b.insts[i] = t;
        if (m & lv::U_POOL) != 0 {
            let (base, cnt) = if t.op == O_CALL || t.op == O_CALLIND {
                (t.c as usize, t.aux as usize)
            } else {
                (t.a as usize, t.b as usize)
            };
            for q in 0..cnt {
                let pi = base + q;
                if !pool_done[pi] {
                    pool_done[pi] = true;
                    b.pool[pi] = remap(b.pool[pi]);
                }
            }
        }
        if (m & lv::U_EDGE) != 0 {
            let nec = edge_count(t);
            for ei in 0..nec {
                let ed = edge_of(b, t, ei);
                let na = b.edge_nargs(ed) as usize;
                for q in 0..na {
                    let pi = ed as usize + 2 + q;
                    if !pool_done[pi] {
                        pool_done[pi] = true;
                        b.pool[pi] = remap(b.pool[pi]);
                    }
                }
            }
        }
    }
    let gone = sig_np - ps.len() as u32;
    b.sig = b.signature(&ps, (fl & ~SIG_VARIADIC) - gone, false, ret);
    remap_param_meta(b, mask);
}

const fn dae_scan_body(
    pk: &Package,
    b: &Body,
    caller_sym: u32,
    sig_nps: &Vector<u32>,
    agg_rets: &Vector<bool>,
    inelig: &mut Vector<bool>,
    ncalls: &mut Vector<u32>,
) {
    let mut has_asm = false;
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op == O_ASM {
            has_asm = true;
        } else if t.op == O_SYMADDR {
            inelig[b.syms[t.a as usize] as usize] = true;
        } else if t.op == O_CALL {
            let s = b.syms[t.a as usize] as usize;
            if inelig[s] {
                continue;
            }
            let expected_aux = sig_nps[s] + agg_rets[s] as u32;
            if t.aux as u32 != expected_aux || b.pool[t.b as usize] != sig_nps[s] || (b.pool[t.b as usize + 1] & SIG_VARIADIC) != 0 {
                inelig[s] = true;
                continue;
            }
            if caller_sym != NONE && pk.syms[caller_sym as usize].own {
                inelig[s] = true;
                continue;
            }
            ncalls[s] += 1;
        }
    }
    if has_asm {
        for x in 0..b.syms.len() {
            inelig[b.syms[x] as usize] = true;
        }
    }
}

struct DaeScanOut {
    inelig: Vector<u32>,
    called: Vector<u32>,
}

struct DaeScanCtx {
    pk: *const Package,
    finals: *const Option<Box<Body>>,
    nfin: usize,
    owner: *const u32,
    sig_nps: *const u32,
    agg_rets: *const bool,
    inelig_in: *const bool,
    held: usize,
    out: *mut DaeScanOut,
}

fn dae_scan_body_par(
    pk: &Package,
    b: &Body,
    owner: u32,
    sig_nps: *const u32,
    agg_rets: *const bool,
    inelig_in: *const bool,
    out: &mut DaeScanOut,
) {
    let mut has_asm = false;
    let caller_own = owner != NONE && pk.syms[owner as usize].own;
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op == O_SYMADDR {
            let s = b.syms[t.a as usize];
            if !unsafe *(inelig_in + s as usize) {
                out.inelig.push(s);
            }
        } else if t.op == O_CALL {
            let s = b.syms[t.a as usize];
            if unsafe *(inelig_in + s as usize) {
                continue;
            }
            let snp = unsafe *(sig_nps + s as usize);
            let want_aux = snp + (unsafe *(agg_rets + s as usize)) as u32;
            if caller_own || (b.pool[t.b as usize + 1] & SIG_VARIADIC) != 0 || b.pool[t.b as usize] != snp || t.aux as u32 != want_aux {
                out.inelig.push(s);
            } else {
                out.called.push(s);
            }
        } else if t.op == O_ASM {
            has_asm = true;
        }
    }
    if has_asm {
        for x in 0..b.syms.len() {
            let s = b.syms[x];
            if !unsafe *(inelig_in + s as usize) {
                out.inelig.push(s);
            }
        }
    }
}

fn dae_scan_chunk(raw: *mut void, c: usize) {
    // Safety: `raw` outlives `par::chunks`, inputs are read-only, chunk `c` owns `out[c]`.
    let cx = unsafe &*(raw as *const DaeScanCtx);
    let pk = unsafe &*cx.pk;
    let lo = c * CS_CHUNK;
    let hi = (lo + CS_CHUNK).min(cx.held);
    let out = unsafe &mut *(cx.out + c);
    for k in lo..hi {
        let ow = unsafe *(cx.owner + k);
        dae_scan_body_par(pk, &pk.bodies[k], ow, cx.sig_nps, cx.agg_rets, cx.inelig_in, out);
        if k < cx.nfin {
            if let Some(fb) = unsafe &*(cx.finals + k) {
                dae_scan_body_par(pk, fb.deref(), ow, cx.sig_nps, cx.agg_rets, cx.inelig_in, out);
            }
        }
    }
}

struct DaeRetargetCtx {
    bodies: *mut Body,
    finals: *mut Option<Box<Body>>,
    nfin: usize,
    drops: *const u64,
    hit: *mut u8,
    held: usize,
}

fn dae_retarget_chunk(raw: *mut void, c: usize) {
    // Safety: `raw` outlives `par::chunks`, `drops` is read-only, chunk `c` owns `lo..hi`.
    let cx = unsafe &*(raw as *const DaeRetargetCtx);
    let lo = c * CS_CHUNK;
    let hi = (lo + CS_CHUNK).min(cx.held);
    for k in lo..hi {
        let mut mask: u8 = 0;
        let b = unsafe &mut *(cx.bodies + k);
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op == O_CALL {
                let m = unsafe *(cx.drops + b.syms[t.a as usize] as usize);
                if m != 0 {
                    retarget_dae(b, i as u32, m);
                    mask |= 1;
                }
            }
        }
        if k < cx.nfin {
            if let Some(fb) = unsafe &mut *(cx.finals + k) {
                let f = fb.deref_mut();
                for i in 0..f.insts.len() {
                    let t = f.insts[i];
                    if t.op == O_CALL {
                        let m = unsafe *(cx.drops + f.syms[t.a as usize] as usize);
                        if m != 0 {
                            retarget_dae(f, i as u32, m);
                            mask |= 2;
                        }
                    }
                }
            }
        }
        if mask != 0 {
            unsafe *(cx.hit + k) = mask;
        }
    }
}

/// Eliminate unused parameters from non-address-taken internal functions and rewrite all direct
/// call sites across `jobs` workers.
///
/// Must run post-inlining (`Run::finish`) so clean builds and TUC-replayed builds see identical `own` references.
pub(package) fn dead_args_jobs_with_owners(
    pk: &mut Package,
    finals: &mut Vector<Option<Box<Body>>>,
    held: usize,
    touched: &mut Vector<u32>,
    jobs: u32,
    owner: &Vector<u32>,
) {
    let ns = pk.syms.len();
    if ns == 0 || held == 0 {
        return;
    }
    let mut inelig = Vector::<bool>::new();
    fill(&mut inelig, ns, false);
    let mut sig_nps = Vector::<u32>::new();
    fill(&mut sig_nps, ns, 0);
    let mut agg_rets = Vector::<bool>::new();
    fill(&mut agg_rets, ns, false);
    let mut ncalls = Vector::<u32>::new();
    fill(&mut ncalls, ns, 0);
    let mut disp = Vector::<u64>::new();
    for s in 0..ns {
        let sy = pk.syms[s];
        if sy.kind != SK_FUNC || sy.def == NONE || sy.def as usize >= held || sy.own || !sy.pkg_internal && !sy.internal && sy.linkage != SL_LOCAL || sy.used || sy.sect != NONE || sy.ext {
            inelig[s] = true;
            continue;
        }
        let b = &pk.bodies[sy.def as usize];
        disp.truncate(0);
        let _ = il::dispatch_of(pk, b, true, &mut disp);
        if disp.len() != 0 {
            inelig[s] = true;
            for q in 0..disp.len() {
                let cs = b.syms[(disp[q] as u32) as usize] as usize;
                if cs < ns {
                    inelig[cs] = true;
                }
            }
            continue;
        }
        if b.naked || b.sig == NONE || (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 {
            inelig[s] = true;
            continue;
        }
        let sig_np = b.pool[b.sig as usize];
        let agg_ret = (b.pool[b.sig as usize + 2] & AGG) != 0;
        if sig_np == 0 || b.blocks[0].param_len as u32 != sig_np + agg_ret as u32 || has_entry_pred(b) {
            inelig[s] = true;
            continue;
        }
        if sy.def as usize < finals.len() {
            if let Some(fb) = &finals[sy.def as usize] {
                let f = fb.deref();
                if f.sig == NONE || f.pool[f.sig as usize] != sig_np || f.blocks[0].param_len as u32 != sig_np + agg_ret as u32 || has_entry_pred(
                    f,
                ) {
                    inelig[s] = true;
                    continue;
                }
            }
        }
        sig_nps[s] = sig_np;
        agg_rets[s] = agg_ret;
    }
    for d in 0..pk.data.len() {
        let dd = pk.data[d];
        for r in dd.relocs..dd.relocs + dd.nrelocs {
            inelig[pk.relocs[r as usize].sym as usize] = true;
        }
    }
    for k in held..pk.bodies.len() {
        let b = &pk.bodies[k];
        let mut has_asm = false;
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op == O_CALL || t.op == O_SYMADDR {
                inelig[b.syms[t.a as usize] as usize] = true;
            } else if t.op == O_ASM {
                has_asm = true;
            }
        }
        if has_asm {
            for x in 0..b.syms.len() {
                inelig[b.syms[x] as usize] = true;
            }
        }
    }
    for q in 0..pk.held.emit_refs.len() {
        inelig[pk.held.emit_refs[q] as usize] = true;
    }
    for q in 0..pk.held.pm_calls.len() {
        inelig[pk.held.pm_calls[q] as usize] = true;
    }
    for k in 0..held {
        // Also pin dispatch targets of `y.own` dispatchers so DAE never breaks dispatcher signature equality.
        if owner[k] != NONE && pk.syms[owner[k] as usize].own {
            let b = &pk.bodies[k];
            disp.truncate(0);
            let _ = il::dispatch_of(pk, b, true, &mut disp);
            for q in 0..disp.len() {
                let cs = b.syms[(disp[q] as u32) as usize] as usize;
                if cs < ns {
                    inelig[cs] = true;
                }
            }
        }
    }
    if jobs <= 1 || held < CS_CHUNK * 2 {
        for k in 0..held {
            dae_scan_body(pk, &pk.bodies[k], owner[k], &sig_nps, &agg_rets, &mut inelig, &mut ncalls);
            if k < finals.len() {
                if let Some(fb) = &finals[k] {
                    dae_scan_body(pk, fb.deref(), owner[k], &sig_nps, &agg_rets, &mut inelig, &mut ncalls);
                }
            }
        }
    } else {
        let nc = (held + CS_CHUNK - 1) / CS_CHUNK;
        let mut outs = Vector::<DaeScanOut>::with_capacity(nc);
        for _ in 0..nc {
            outs.push(DaeScanOut { inelig: Vector::<u32>::new(), called: Vector::<u32>::new() });
        }
        let mut scx = DaeScanCtx {
            pk: pk,
            finals: finals.as_ptr(),
            nfin: finals.len(),
            owner: owner.as_ptr(),
            sig_nps: sig_nps.as_ptr(),
            agg_rets: agg_rets.as_ptr(),
            inelig_in: inelig.as_ptr(),
            held: held,
            out: outs.as_mut_ptr(),
        };
        par::chunks(nc, jobs, dae_scan_chunk, &mut scx);
        for c in 0..nc {
            let o = outs.at(c);
            for q in 0..o.inelig.len() {
                inelig[o.inelig[q] as usize] = true;
            }
            for q in 0..o.called.len() {
                ncalls[o.called[q] as usize] = 1;
            }
        }
    }
    let mut drops = Vector::<u64>::new();
    fill(&mut drops, ns, 0);
    let mut any = false;
    for s in 0..ns {
        if inelig[s] || ncalls[s] == 0 {
            continue;
        }
        let d = pk.syms[s].def as usize;
        let sig_np = sig_nps[s];
        let mut u = used_params(&pk.bodies[d], s as u32, sig_np);
        if d < finals.len() {
            if let Some(fb) = &finals[d] {
                u |= used_params(fb.deref(), s as u32, sig_np);
            }
        }
        let lim = sig_np.min(64);
        let all_m = if lim >= 64 {
            ~0u64
        } else {
            (1u64 << lim as u64) - 1
        };
        let drop = all_m & ~u;
        if drop != 0 {
            drops[s] = drop;
            any = true;
        }
    }
    if !any {
        return;
    }
    // Phase 2: Retarget callers, strip dead params from bodies/finals, and remap `wargs`/`esc`/`span`.
    if jobs <= 1 || held < CS_CHUNK * 2 {
        for k in 0..held {
            let mut hit_main = false;
            let b = pk.bodies.index_mut(k);
            for i in 0..b.insts.len() {
                let t = b.insts[i];
                if t.op == O_CALL {
                    let m = drops[b.syms[t.a as usize] as usize];
                    if m != 0 {
                        retarget_dae(b, i as u32, m);
                        hit_main = true;
                    }
                }
            }
            let mut hit_fin = false;
            if k < finals.len() {
                if let Some(fb) = finals.index_mut(k) {
                    let f = fb.deref_mut();
                    for i in 0..f.insts.len() {
                        let t = f.insts[i];
                        if t.op == O_CALL {
                            let m = drops[f.syms[t.a as usize] as usize];
                            if m != 0 {
                                retarget_dae(f, i as u32, m);
                                hit_fin = true;
                            }
                        }
                    }
                }
            }
            if hit_main || hit_fin {
                touched.push(k as u32 | ast::pick(hit_fin, 0x80000000u32, 0u32));
            }
        }
    } else {
        let nc = (held + CS_CHUNK - 1) / CS_CHUNK;
        let mut hit = Vector::<u8>::new();
        fill(&mut hit, held, 0u8);
        let mut rcx = DaeRetargetCtx {
            bodies: pk.bodies.as_mut_ptr(),
            finals: finals.as_mut_ptr(),
            nfin: finals.len(),
            drops: drops.as_ptr(),
            hit: hit.as_mut_ptr(),
            held: held,
        };
        par::chunks(nc, jobs, dae_retarget_chunk, &mut rcx);
        for k in 0..held {
            let m = hit[k];
            if m != 0 {
                touched.push(k as u32 | ast::pick((m & 2) != 0, 0x80000000u32, 0u32));
            }
        }
    }
    for s in 0..ns {
        let m = drops[s];
        if m == 0 {
            continue;
        }
        let d = pk.syms[s].def as usize;
        strip_dead_params(pk.bodies.index_mut(d), m);
        if d < finals.len() {
            if let Some(fb) = finals.index_mut(d) {
                strip_dead_params(fb.deref_mut(), m);
            }
        }
        let below = |q: u64| q - if q >= 64 {
            m.count_ones() as u64
        } else {
            (m & (1u64 << q) - 1).count_ones() as u64
        };
        let old_w = pk.syms[s].wargs;
        let old_e = pk.syms[s].esc;
        let mut nw: u64 = 0;
        let mut ne: u64 = 0;
        for q in 0..64u64 {
            if (m >> q & 1) == 0 {
                let nq = below(q);
                if (old_w >> q & 1) != 0 {
                    nw |= 1u64 << nq;
                }
                if (old_e >> q & 1) != 0 {
                    ne |= 1u64 << nq;
                }
            }
        }
        let nnp = (pk.bodies[d].blocks[0].param_len as u64).min(64);
        if nnp < 64 {
            ne |= ~0u64 << nnp;
        }
        pk.syms.index_mut(s).wargs = nw;
        pk.syms.index_mut(s).esc = ne;
        let old_sp = pk.syms[s].span;
        if old_sp != NONE {
            let cnt = pk.spans[old_sp as usize] as usize;
            let mut nsp = Vector::<u64>::with_capacity(cnt);
            for q in 0..cnt {
                if q >= 64 || (m >> q as u64 & 1) == 0 {
                    nsp.push(pk.spans[old_sp as usize + 1 + q]);
                }
            }
            pk.syms.index_mut(s).span = pk.spans.len() as u32;
            pk.spans.push(nsp.len() as u64);
            pk.spans.extend_copy(&nsp);
        }
    }
}

/// Detach unreachable non-`own` `pkg_internal` bodies and internalize unit-local functions to `SL_LOCAL`.
/// Identify unreachable module-private (`y.own && y.internal`) functions in closed units across
/// `pk.bodies`, pre-final inlinable `finals` (saved into `.tu_cache`), held refs, and data relocs.
/// Call before `lhold::records`, then apply [`detach_own_internal`] after held records are written
/// so cached builds preserve inlinable bodies for re-lowered `!y.own` shards while omitting dead
/// private functions from emitted `.o` files.
pub(package) fn find_dead_own_internal(pk: &Package, finals: &Vector<Option<Box<Body>>>, keep_dead_units: bool) Vector<
    bool
> {
    let ns = pk.syms.len();
    let mut dead = Vector::<bool>::new();
    if keep_dead_units || ns == 0 {
        return dead;
    }
    let held = if pk.held.body != NONE {
        pk.held.body
    } else {
        pk.bodies.len() as u32
    };
    let mut live = Vector::<bool>::new();
    fill(&mut live, ns, false);
    let mut work = Vector::<u32>::new();
    let push_root = |s: usize, lv: &mut Vector<bool>, wk: &mut Vector<u32>| {
        if s < lv.len() && !lv[s] {
            lv[s] = true;
            wk.push(s as u32);
        }
    };
    let mut data_prunable = Vector::<bool>::new();
    fill(&mut data_prunable, pk.data.len(), false);
    for s in 0..ns {
        let y = pk.syms[s];
        if y.def == NONE {
            continue;
        }
        if y.kind == SK_FUNC {
            let nm = pk.spell(y.name);
            let prunable = y.own && y.def < held && y.internal && !y.used && y.sect == NONE && !y.ext && nm != "main" && nm != "__sc_user_main" && (pk.unit_closed(
                y.unit,
            ) || y.synth);
            if !prunable {
                push_root(s, &mut live, &mut work);
            }
        } else if y.kind == SK_DATA && !y.own && y.pkg_internal && !y.used && y.sect == NONE && !y.ext {
            data_prunable[y.def as usize] = true;
        } else {
            push_root(s, &mut live, &mut work);
        }
    }
    for q in 0..pk.held.calls.len() {
        push_root(pk.held.calls[q] as usize, &mut live, &mut work);
    }
    for q in 0..pk.held.emit_refs.len() {
        push_root(pk.held.emit_refs[q] as usize, &mut live, &mut work);
    }
    for q in 0..pk.held.emit_data_refs.len() {
        push_root(pk.held.emit_data_refs[q] as usize, &mut live, &mut work);
    }
    for q in 0..pk.held.pm_calls.len() {
        push_root(pk.held.pm_calls[q] as usize, &mut live, &mut work);
    }
    for d in 0..pk.data.len() {
        if data_prunable[d] {
            continue;
        }
        let dd = pk.data[d];
        for r in dd.relocs..dd.relocs + dd.nrelocs {
            push_root(pk.relocs[r as usize].sym as usize, &mut live, &mut work);
        }
    }
    let scan_body = |b: &Body, lv: &mut Vector<bool>, wk: &mut Vector<u32>| {
        let mut has_asm = false;
        for bk_i in 0..b.blocks.len() {
            let bk = b.blocks[bk_i];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_CALL || t.op == O_SYMADDR {
                    let cs = b.syms[t.a as usize] as usize;
                    if cs < lv.len() && !lv[cs] {
                        lv[cs] = true;
                        wk.push(cs as u32);
                    }
                } else if t.op == O_ASM {
                    has_asm = true;
                }
            }
        }
        if has_asm {
            for x in 0..b.syms.len() {
                let cs = b.syms[x] as usize;
                if cs < lv.len() && !lv[cs] {
                    lv[cs] = true;
                    wk.push(cs as u32);
                }
            }
        }
    };
    for _ in 0..ns + 1 {
        if work.len() == 0 {
            break;
        }
        let s = work.pop().unwrap() as usize;
        let y = pk.syms[s];
        if y.def == NONE {
            continue;
        }
        if y.kind == SK_FUNC {
            scan_body(&pk.bodies[y.def as usize], &mut live, &mut work);
            if y.def as usize < finals.len() {
                if let Some(fb) = finals.at(y.def as usize) {
                    scan_body(fb.deref(), &mut live, &mut work);
                }
            }
        } else if y.kind == SK_DATA {
            let dd = pk.data[y.def as usize];
            for r in dd.relocs..dd.relocs + dd.nrelocs {
                push_root(pk.relocs[r as usize].sym as usize, &mut live, &mut work);
            }
        }
    }
    fill(&mut dead, ns, false);
    for s in 0..ns {
        let y = pk.syms[s];
        if y.kind != SK_FUNC || y.def == NONE || y.def >= held || !y.own || !y.internal || y.used || y.sect != NONE || y.ext || !(pk.unit_closed(
            y.unit,
        ) || y.synth) {
            continue;
        }
        if !live[s] {
            dead[s] = true;
        }
    }
    return dead;
}

fn detach_func(pk: &mut Package, s: usize) {
    let d = pk.syms[s].def;
    if d != NONE {
        pk.bodies.set(d as usize, Body::empty());
        pk.syms.index_mut(s).def = NONE;
    }
    pk.syms.index_mut(s).linkage = SL_LOCAL;
    pk.syms.index_mut(s).unit = NONE;
}

fn detach_data(pk: &mut Package, s: usize) {
    let d = pk.syms[s].def;
    if d != NONE {
        pk.data.index_mut(d as usize).nrelocs = 0;
        pk.syms.index_mut(s).def = NONE;
    }
    pk.syms.index_mut(s).linkage = SL_LOCAL;
    pk.syms.index_mut(s).unit = NONE;
}

/// Detach module-private (`y.own && y.internal`) functions flagged in `dead` so native codegen
/// and downstream whole-program passes ignore them identically across cold and cached builds.
pub(package) fn detach_own_internal(pk: &mut Package, dead: &Vector<bool>) {
    let lim = dead.len().min(pk.syms.len());
    for s in 0..lim {
        if dead[s] {
            detach_func(pk, s);
        }
    }
}

/// Combined find+detach helper for single-shot pipelines (`super-c lir`, `super-c inspect`, tests)
/// that do not serialize `.tu_cache` held records.
pub(package) fn prune_own_internal(pk: &mut Package, finals: &Vector<Option<Box<Body>>>, keep_dead_units: bool) {
    let dead = find_dead_own_internal(pk, finals, keep_dead_units);
    detach_own_internal(pk, &dead);
}

///
/// Note: decisions are TUC-invariant so clean and cached builds emit byte-identical objects.
pub(package) fn internalize_and_prune(pk: &mut Package, held_ref: &Vector<bool>, keep_dead_units: bool) {
    let ns = pk.syms.len();
    if ns == 0 {
        return;
    }
    let mut live = Vector::<bool>::new();
    fill(&mut live, ns, false);
    let mut work = Vector::<u32>::new();
    let push_root = |s: usize, lv: &mut Vector<bool>, wk: &mut Vector<u32>| {
        if s < lv.len() && !lv[s] {
            lv[s] = true;
            wk.push(s as u32);
        }
    };
    let mut data_prunable = Vector::<bool>::new();
    fill(&mut data_prunable, pk.data.len(), false);
    for s in 0..ns {
        let y = pk.syms[s];
        if y.def == NONE {
            continue;
        }
        let h = s < held_ref.len() && held_ref[s];
        if y.kind == SK_FUNC {
            if !y.pkg_internal || y.used || y.sect != NONE || y.ext || y.own || h {
                push_root(s, &mut live, &mut work);
            }
        } else if y.kind == SK_DATA && !y.own && y.pkg_internal && !y.used && y.sect == NONE && !y.ext && !h {
            data_prunable[y.def as usize] = true;
        } else {
            push_root(s, &mut live, &mut work);
        }
    }
    for d in 0..pk.data.len() {
        if data_prunable[d] {
            continue;
        }
        let dd = pk.data[d];
        for r in dd.relocs..dd.relocs + dd.nrelocs {
            push_root(pk.relocs[r as usize].sym as usize, &mut live, &mut work);
        }
    }
    for _ in 0..ns + 1 {
        if work.len() == 0 {
            break;
        }
        let s = work.pop().unwrap() as usize;
        let y = pk.syms[s];
        if y.def == NONE {
            continue;
        }
        if y.kind == SK_FUNC {
            let b = &pk.bodies[y.def as usize];
            let mut has_asm = false;
            for bk_i in 0..b.blocks.len() {
                let bk = b.blocks[bk_i];
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    if t.op == O_CALL || t.op == O_SYMADDR {
                        push_root(b.syms[t.a as usize] as usize, &mut live, &mut work);
                    } else if t.op == O_ASM {
                        has_asm = true;
                    }
                }
            }
            if has_asm {
                for x in 0..b.syms.len() {
                    push_root(b.syms[x] as usize, &mut live, &mut work);
                }
            }
        } else if y.kind == SK_DATA {
            let dd = pk.data[y.def as usize];
            for r in dd.relocs..dd.relocs + dd.nrelocs {
                push_root(pk.relocs[r as usize].sym as usize, &mut live, &mut work);
            }
        }
    }
    let mut max_u: usize = 0;
    for s in 0..ns {
        let y = pk.syms[s];
        if y.kind == SK_FUNC && y.def != NONE && (live[s] || keep_dead_units) && y.unit != NONE && y.unit as usize + 1 > max_u {
            max_u = y.unit as usize + 1;
        }
    }
    let mut part_insts = Vector::<u64>::new();
    fill(&mut part_insts, 2 * max_u, 0);
    for s in 0..ns {
        let y = pk.syms[s];
        if y.kind == SK_FUNC && y.def != NONE && (live[s] || keep_dead_units) && y.unit != NONE {
            let part = 2 * y.unit as usize + (!y.own) as usize;
            part_insts[part] += pk.bodies[y.def as usize].insts.len() as u64;
        }
    }
    let mut cross = Vector::<bool>::new();
    fill(&mut cross, ns, false);
    for s in 0..ns {
        let y = pk.syms[s];
        if y.kind != SK_FUNC || y.def == NONE || !live[s] && !keep_dead_units {
            continue;
        }
        let b = &pk.bodies[y.def as usize];
        let mut has_asm = false;
        for bk_i in 0..b.blocks.len() {
            let bk = b.blocks[bk_i];
            for i in bk.start..bk.start + bk.len {
                let u = b.insts[i as usize];
                if u.op == O_CALL || u.op == O_SYMADDR {
                    let t = b.syms[u.a as usize] as usize;
                    let ty = pk.syms[t];
                    if ty.kind == SK_FUNC && (ty.unit != y.unit || ty.own != y.own) {
                        cross[t] = true;
                    }
                } else if u.op == O_ASM {
                    has_asm = true;
                }
            }
        }
        if has_asm {
            for x in 0..b.syms.len() {
                let t = b.syms[x] as usize;
                let ty = pk.syms[t];
                if ty.kind == SK_FUNC && (ty.unit != y.unit || ty.own != y.own) {
                    cross[t] = true;
                }
            }
        }
    }
    for s in 0..ns {
        let y = pk.syms[s];
        if y.kind == SK_FUNC || y.def == NONE || !live[s] && !keep_dead_units {
            continue;
        }
        let dd = pk.data[y.def as usize];
        for r in dd.relocs..dd.relocs + dd.nrelocs {
            let t = pk.relocs[r as usize].sym as usize;
            let ty = pk.syms[t];
            if ty.kind == SK_FUNC && (ty.unit != y.unit || ty.own != y.own) {
                cross[t] = true;
            }
        }
    }
    for s in 0..ns {
        let y = pk.syms[s];
        if y.def == NONE || !y.pkg_internal || y.used || y.sect != NONE || y.ext {
            continue;
        }
        if y.kind == SK_DATA {
            if !live[s] && !y.own && !keep_dead_units {
                detach_data(pk, s);
            }
            continue;
        }
        if y.kind != SK_FUNC {
            continue;
        }
        if !live[s] {
            if !y.own && !keep_dead_units {
                detach_func(pk, s);
            }
        } else if !y.own {
            let h = s < held_ref.len() && held_ref[s];
            if !h && !cross[s] && y.unit != NONE {
                let part = 2 * y.unit as usize + (!y.own) as usize;
                if part < part_insts.len() && part_insts[part] <= 60000 {
                    pk.syms.index_mut(s).linkage = SL_LOCAL;
                }
            }
        }
    }
}

pub(module) const fn args_among(b: &Body, e: u32, o: u32) bool {
    for q in 0..b.edge_nargs(e) {
        let mut found = false;
        for j in 0..b.edge_nargs(o) {
            found = found || b.edge_arg(o, j) == b.edge_arg(e, q);
        }
        if !found {
            return false;
        }
    }
    return true;
}

// Parallel hashing context for structural duplicate-body detection (`dedup_bodies`).
struct DupHashCtx {
    p: *const Package,
    bodies: *const Vector<Body>,
    owner: *const u32,
    out: *mut u128,
    unit_indep: *mut bool,
    held: usize,
}

const fn dup_sym_pub(y: Sym) bool {
    return !y.internal && y.linkage != SL_LOCAL || y.used || y.ext || y.sect != NONE;
}

const fn dup_hash_chunk(raw: *mut void, c: usize) {
    // Safety: `raw` outlives `par::chunks`, `p`/`bodies`/`owner` are read-only, and chunk `c` writes disjoint indices `lo..hi` of `out` and `unit_indep`.
    let cx = unsafe &*(raw as *const DupHashCtx);
    let p = unsafe &*cx.p;
    let bodies = unsafe &*cx.bodies;
    let lo = c * CS_CHUNK;
    let hi = (lo + CS_CHUNK).min(cx.held);
    for k in lo..hi {
        let ow = unsafe *(cx.owner + k);
        if ow == NONE {
            continue;
        }
        let y = p.syms[ow as usize];
        let b = &bodies[k];
        if y.own || b.naked || b.tail_call || b.insts.len() == 0 {
            continue;
        }
        let nm = p.spell(y.name);
        if nm == "__sc_preempt_check" || nm == "__sc_cancel_tick" {
            continue;
        }
        let mut has_inl_or_ro_local = false;
        let mut h = mix(mix(b.insts.len() as u64, b.blocks.len() as u64), b.sig);
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if !has_inl_or_ro_local && (t.op == O_CALLIND || t.op == O_CALL && p.syms[b.syms[t.a as usize] as usize].def != NONE) {
                has_inl_or_ro_local = true;
            }
            h = mix(
                mix(h, t.op as u64 | t.ty as u64 << 8 | t.aux as u64 << 16 | t.a as u64 << 32),
                t.b as u64 | t.c as u64 << 32,
            );
        }
        for i in 0..b.syms.len() {
            let s = b.syms[i];
            h = mix(h, s);
            if !has_inl_or_ro_local {
                let sy = p.syms[s as usize];
                if sy.kind == SK_DATA && sy.def != NONE && p.data[sy.def as usize].readonly {
                    let d = p.data[sy.def as usize];
                    for r in d.relocs..d.relocs + d.nrelocs {
                        if p.syms[p.relocs[r as usize].sym as usize].linkage != SL_GLOBAL {
                            has_inl_or_ro_local = true;
                            break;
                        }
                    }
                }
            }
        }
        unsafe *(cx.unit_indep + k) = !has_inl_or_ro_local;
        // Store `k + 1` in the low 32 bits so `0` unambiguously marks skipped bodies.
        unsafe *(cx.out + k) = h as u128 << 32 | k as u64 + 1;
    }
}

pub(package) fn duplicates(
    p: &Package,
    bodies: &Vector<Body>,
    held: u32,
    owner: &Vector<u32>,
    shape: &Vector<bool>,
    always: &Vector<bool>,
    sole: &Vector<bool>,
    has_caller: &Vector<bool>,
    bunit: &Vector<u32>,
    unit: &Vector<u32>,
    level: &Vector<u32>,
    jobs: u32,
) Vector<u32> {
    let mut dup = Vector::<u32>::new();
    fill(&mut dup, bodies.len(), NONE);
    let mut keys = Vector::<u128>::new();
    let nh = held as usize;
    let mut unit_indep = Vector::<bool>::new();
    if nh != 0 {
        let mut hashes = Vector::<u128>::new();
        hashes.resize_default(nh);
        unit_indep.resize_default(nh);
        let nc = (nh + CS_CHUNK - 1) / CS_CHUNK;
        let mut cx = DupHashCtx {
            p: p,
            bodies: bodies,
            owner: owner.as_ptr(),
            out: hashes.as_mut_ptr(),
            unit_indep: unit_indep.as_mut_ptr(),
            held: nh,
        };
        par::chunks(nc, jobs, dup_hash_chunk, &mut cx);
        keys.reserve(nh);
        for k in 0..nh {
            let v = hashes[k];
            if v != 0 {
                keys.push(v - 1);
            }
        }
    }
    keys.sort();
    let mut firsts = Vector::<u32>::new();
    for i in 0..keys.len() {
        if i == 0 || keys[i] >> 32 != keys[i - 1] >> 32 {
            firsts.truncate(0);
        }
        let k = (keys[i] & 0xFFFFFFFF) as usize;
        let a = p.syms[owner[k] as usize];
        let mut d = NONE;
        for f in firsts.iter() {
            let c = (*f) as usize;
            let o = p.syms[owner[c] as usize];
            // Unsealed bodies only read `bunit` inside `fold_ptr`; drop `bunit` equality when `fold_ptr` cannot depend on `unit`.
            // Owner attributes not read on the caller during `Run::job` (`cold`, `no_pm`, `sec`, `no_retain`, `inline_hint`, `pkg_internal`,
            // and `noinline` once `shape` matches) or only read via `sym_pub` are relaxed via `dup_sym_pub(o) == dup_sym_pub(a)`.
            let same_bunit = bunit[c] == bunit[k] || unit[c] == NONE && unit[k] == NONE && unit_indep[c];
            let same_snap_vis = (o.internal || o.linkage == SL_LOCAL) == (a.internal || a.linkage == SL_LOCAL);
            if level[c] == level[k] && shape[c] == shape[k] && always[c] == always[k] && sole[c] == sole[k] && has_caller[c] == has_caller[k] && unit[c] == unit[k] && same_bunit && same_snap_vis && dup_sym_pub(
                o,
            ) == dup_sym_pub(a) && bodies[c].same(&bodies[k]) {
                d = c as u32;
                break;
            }
        }
        if d == NONE {
            firsts.push(k as u32);
        } else {
            dup[k] = d;
        }
    }
    return dup;
}

struct DispTier {
    check_blk: u32,
    next_blk: u32,
    cmp: u16,
    clone_sym: u32,
    drop: bool,
}

const fn same_pool_sig(a: &Body, sa: u32, b: &Body, sb: u32) bool {
    if sa == NONE || sb == NONE {
        return sa == sb;
    }
    let na = a.pool[sa as usize];
    if na != b.pool[sb as usize] || a.pool[(sa + 1) as usize] != b.pool[(sb + 1) as usize] {
        return false;
    }
    for q in 2..na + 3 {
        let wa = a.pool[(sa + q) as usize];
        let wb = b.pool[(sb + q) as usize];
        if (wa & AGG) != 0 && (wb & AGG) != 0 {
            let la = (wa & ~AGG) as usize;
            let lb = (wb & ~AGG) as usize;
            let nla = a.pool[la + 2];
            if a.pool[la] != b.pool[lb] || a.pool[la + 1] != b.pool[lb + 1] || nla != b.pool[lb + 2] {
                return false;
            }
            for r in 0..2 * nla as usize {
                if a.pool[la + 3 + r] != b.pool[lb + 3 + r] {
                    return false;
                }
            }
        } else if wa != wb {
            return false;
        }
    }
    return true;
}

const fn same_edge(a: &Body, ea: u32, b: &Body, eb: u32) bool {
    if a.edge_target(ea) != b.edge_target(eb) {
        return false;
    }
    let n = a.edge_nargs(ea);
    if n != b.edge_nargs(eb) {
        return false;
    }
    for q in 0..n {
        if a.edge_arg(ea, q) != b.edge_arg(eb, q) {
            return false;
        }
    }
    return true;
}

pub(package) const fn same_body_dispatch(a: &Body, b: &Body, sym_a: u32, sym_b: u32) bool {
    if a.insts.len() != b.insts.len() || a.blocks.len() != b.blocks.len() || a.params.len() != b.params.len() || a.slots.len() != b.slots.len() || a.fmath != b.fmath || a.ct != b.ct || a.naked != b.naked || a.tail_call != b.tail_call || a.sec_params != b.sec_params {
        return false;
    }
    if !same_pool_sig(a, a.sig, b, b.sig) {
        return false;
    }
    for k in 0..a.blocks.len() {
        let ba = a.blocks[k];
        let bb = b.blocks[k];
        if ba.start != bb.start || ba.len != bb.len || ba.param_start != bb.param_start || ba.param_len != bb.param_len || ba.flags != bb.flags {
            return false;
        }
    }
    for k in 0..a.params.len() {
        if a.params[k] != b.params[k] {
            return false;
        }
    }
    for k in 0..a.slots.len() {
        if a.slots[k] != b.slots[k] {
            return false;
        }
    }
    for i in 0..a.insts.len() {
        let ta = a.insts[i];
        let tb = b.insts[i];
        if ta.op != tb.op || ta.ty != tb.ty || ta.aux != tb.aux {
            return false;
        }
        let op = ta.op;
        if op == O_CALL || op == O_SYMADDR {
            let sa = a.syms[ta.a as usize];
            let sb = b.syms[tb.a as usize];
            if sa != sb && !(sa == sym_a && sb == sym_b) {
                return false;
            }
            if op == O_SYMADDR {
                if ta.b != tb.b {
                    return false;
                }
            } else {
                if !same_pool_sig(a, ta.b, b, tb.b) {
                    return false;
                }
                for q in 0..ta.aux as u32 {
                    if a.pool[(ta.c + q) as usize] != b.pool[(tb.c + q) as usize] {
                        return false;
                    }
                }
            }
        } else if op == O_CALLIND {
            if ta.a != tb.a || !same_pool_sig(a, ta.b, b, tb.b) {
                return false;
            }
            for q in 0..ta.aux as u32 {
                if a.pool[(ta.c + q) as usize] != b.pool[(tb.c + q) as usize] {
                    return false;
                }
            }
        } else if op == O_JMP {
            if !same_edge(a, ta.a, b, tb.a) {
                return false;
            }
        } else if op == O_BR {
            if ta.a != tb.a || !same_edge(a, ta.b, b, tb.b) || !same_edge(a, ta.c, b, tb.c) {
                return false;
            }
        } else if op == O_SWITCH {
            if ta.a != tb.a {
                return false;
            }
            for q in 0..ta.aux as u32 {
                if a.words[(ta.b + q) as usize] != b.words[(tb.b + q) as usize] {
                    return false;
                }
                if !same_edge(a, a.switch_edge(ta, q), b, b.switch_edge(tb, q)) {
                    return false;
                }
            }
            if !same_edge(a, a.switch_edge(ta, ta.aux), b, b.switch_edge(tb, tb.aux)) {
                return false;
            }
        } else if op == O_VOP {
            if ta.b != tb.b || ta.c == VNONE != (tb.c == VNONE) {
                return false;
            }
            for q in 0..ta.b {
                if a.pool[(ta.a + q) as usize] != b.pool[(tb.a + q) as usize] {
                    return false;
                }
            }
            if ta.c != VNONE {
                let na = a.pool[ta.c as usize];
                let nb = b.pool[tb.c as usize];
                if na != nb {
                    return false;
                }
                for q in 0..na {
                    if a.pool[(ta.c + 1 + q) as usize] != b.pool[(tb.c + 1 + q) as usize] {
                        return false;
                    }
                }
            }
        } else if op == O_ASM {
            return false;
        } else if op == O_WCONST {
            if ta.b != tb.b {
                return false;
            }
            for q in 0..ta.b as usize {
                if a.words[ta.a as usize + q] != b.words[tb.a as usize + q] {
                    return false;
                }
            }
        } else if op == O_PANIC {
            if a.msgs[ta.a as usize] != b.msgs[tb.a as usize] || ta.b != tb.b || ta.c != tb.c {
                return false;
            }
        } else if ta.a != tb.a || ta.b != tb.b || ta.c != tb.c {
            return false;
        }
    }
    return true;
}

fn parse_dispatch_chain(pk: &Package, b: &Body, out: &mut Vector<DispTier>, lvl_out: &mut Value) u32 {
    out.truncate(0);
    *lvl_out = VNONE;
    if b.blocks.len() < 3 || b.sig == NONE {
        return NONE;
    }
    let b0 = b.blocks[0];
    let mut lvl = VNONE;
    for i in b0.start..b0.start + b0.len {
        let t = b.insts[i as usize];
        if t.op == O_ALOAD && t.ty == T_I8 && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_SYMADDR && b.insts[t.a as usize].b == 0 {
            let a = b.insts[t.a as usize].a;
            if pk.spell(pk.syms[b.syms[a as usize] as usize].name) == "__sc_simd_lv" {
                lvl = i;
                break;
            }
        }
    }
    if lvl == VNONE {
        return NONE;
    }
    let np = b0.param_len as u32;
    let mut k: u32 = 0;
    for _ in 0..b.blocks.len() {
        let bk = b.blocks[k as usize];
        if bk.len == 0 {
            break;
        }
        if k != 0 {
            let mut pure_chk = true;
            for i in bk.start..bk.start + bk.len - 1 {
                let op = b.insts[i as usize].op;
                if op != O_ICONST && op != O_ICMP {
                    pure_chk = false;
                    break;
                }
            }
            if !pure_chk {
                break;
            }
        }
        let tm = b.insts[(bk.start + bk.len - 1) as usize];
        if tm.op != O_BR || (tm.a & (VPARAM | VFLAG)) != 0 || b.edge_nargs(tm.b) != 0 || b.edge_nargs(tm.c) != 0 {
            break;
        }
        let c = b.insts[tm.a as usize];
        if c.op != O_ICMP || c.aux != C_UGE && c.aux != C_EQ || c.a != lvl {
            break;
        }
        let lev = int_bits(b, c.b).unwrap_or(0);
        if lev == 0 || lev > 255 {
            break;
        }
        let tb = b.blocks[b.edge_target(tm.b) as usize];
        if tb.len != 2 {
            break;
        }
        let ci = tb.start;
        let call = b.insts[ci as usize];
        let r = b.insts[(ci + 1) as usize];
        if call.op != O_CALL || r.op != O_RET && r.op != O_UNREACHABLE {
            break;
        }
        if r.op == O_RET && !(r.a == ci && call.ty != T_NONE || r.a == VNONE && call.ty == T_NONE) {
            break;
        }
        let mut same = same_pool_sig(b, call.b, b, b.sig);
        let nops = b.pool[call.b as usize] + ((b.pool[call.b as usize + 2] & AGG) != 0) as u32;
        same = same && nops == np;
        if same {
            for q in 0..np {
                same = same && b.pool[(call.c + q) as usize] == (VPARAM | b0.param_start + q);
            }
        }
        if !same {
            break;
        }
        let next = b.edge_target(tm.c);
        out.push(DispTier { check_blk: k, next_blk: next, cmp: c.aux, clone_sym: b.syms[call.a as usize], drop: false });
        k = next;
    }
    if out.len() != 0 {
        *lvl_out = lvl;
        return k;
    }
    return NONE;
}

/// Deduplicate identical `--simd-dispatch` tier clones after per-function LIR optimization:
/// bypass redundant tier checks to their matching fallback tier (or collapse the dispatch stub
/// entirely into the baseline body when all tiers match), and redirect intra-package calls.
pub(package) fn dedup_dispatch(pk: &mut Package, finals: &mut Vector<Option<Box<Body>>>, held: u32, o: &mut Opt) {
    let ns = pk.syms.len();
    let mut tiers = Vector::<DispTier>::new();
    let mut alias = Vector::<u32>::new();
    fill(&mut alias, ns, NONE);
    for _pass in 0..4 {
        let mut changed = false;
        for s in 0..ns {
            let y = pk.syms[s];
            if y.kind != SK_FUNC || y.def == NONE || y.def >= held {
                continue;
            }
            let mut lvl_v = VNONE;
            let base_blk = parse_dispatch_chain(pk, &pk.bodies[y.def as usize], &mut tiers, &mut lvl_v);
            if base_blk == NONE {
                continue;
            }
            let mut base_b = Body::empty();
            pk.bodies[y.def as usize].copy_into(&mut base_b);
            base_b.insts.set(lvl_v as usize, Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: 0 });
            for ti in 0..tiers.len() {
                let cbk = base_b.blocks[tiers[ti].check_blk as usize];
                let je = base_b.edge(tiers[ti].next_blk, []);
                base_b.insts.set(
                    (cbk.start + cbk.len - 1) as usize,
                    Inst { op: O_JMP, ty: T_NONE, aux: 0, a: je, b: 0, c: 0 },
                );
            }
            o.forget();
            let _ = o.run(pk, &mut base_b, true);
            o.forget();
            let base_cpu = pk.cpu_of(&pk.bodies[y.def as usize]);
            let mut fall_sym = s as u32;
            let mut fall_def = NONE;
            let mut fall_cpu = base_cpu;
            let mut fall_cmp = C_UGE;
            let mut any_drop = false;
            let mut any_kept = false;
            let mut i = tiers.len();
            while i > 0 {
                i -= 1;
                let cs = tiers[i].clone_sym;
                let cd = pk.syms[cs as usize].def;
                let can_match = cd != NONE && cd < held && (fall_cmp == C_UGE || !any_kept);
                let mut matched = false;
                if can_match {
                    let cb = &pk.bodies[cd as usize];
                    let c_cpu = pk.cpu_of(cb);
                    let fb = if fall_def == NONE {
                        &base_b
                    } else {
                        &pk.bodies[fall_def as usize]
                    };
                    if !cpu_differs_for_body(cb, fall_cpu, c_cpu) && same_body_dispatch(cb, fb, cs, fall_sym) {
                        matched = true;
                    }
                }
                if matched {
                    tiers.index_mut(i).drop = true;
                    any_drop = true;
                    if alias[cs as usize] == NONE {
                        alias[cs as usize] = fall_sym;
                    }
                } else {
                    any_kept = true;
                    fall_sym = cs;
                    fall_def = cd;
                    fall_cmp = tiers[i].cmp;
                    fall_cpu = if cd != NONE {
                        pk.cpu_of(&pk.bodies[cd as usize])
                    } else {
                        base_cpu
                    };
                }
            }
            if !any_drop {
                continue;
            }
            changed = true;
            if !any_kept {
                *pk.bodies.index_mut(y.def as usize) = base_b;
            } else {
                let mut nb = replace(pk.bodies.index_mut(y.def as usize), Body::empty());
                for ti in 0..tiers.len() {
                    if !tiers[ti].drop {
                        continue;
                    }
                    let cbk = nb.blocks[tiers[ti].check_blk as usize];
                    let je2 = nb.edge(tiers[ti].next_blk, []);
                    nb.insts.set(
                        (cbk.start + cbk.len - 1) as usize,
                        Inst { op: O_JMP, ty: T_NONE, aux: 0, a: je2, b: 0, c: 0 },
                    );
                }
                o.forget();
                let _ = o.run(pk, &mut nb, true);
                o.forget();
                *pk.bodies.index_mut(y.def as usize) = nb;
            }
        }
        if !changed {
            break;
        }
        // Rewrite calls/references to deduplicated clones across all bodies so higher callers can also collapse.
        for s in 0..ns {
            let mut cur = alias[s];
            for _ in 0..8 {
                if cur == NONE || alias[cur as usize] == NONE {
                    break;
                }
                cur = alias[cur as usize];
            }
            alias[s] = cur;
        }
        for k in 0..held as usize {
            let b = pk.bodies.index_mut(k);
            let mut mod_b = false;
            for q in 0..b.syms.len() {
                let to = alias[b.syms[q] as usize];
                if to != NONE {
                    b.syms.set(q, to);
                    mod_b = true;
                }
            }
            if mod_b && k < finals.len() {
                if let Some(fb) = finals.index_mut(k) {
                    let f = fb.deref_mut();
                    for q in 0..f.syms.len() {
                        let to = alias[f.syms[q] as usize];
                        if to != NONE {
                            f.syms.set(q, to);
                        }
                    }
                }
            }
        }
    }
}

/// Mark callees whose post-opt body/facts/summary can never be read or differ from `seed_sums`,
/// allowing callers to omit DAG wait edges without races or codegen changes.
pub(package) fn compute_skip_waits(
    bodies: &Vector<Body>,
    held: u32,
    call_at: &Vector<u32>,
    calls: &Vector<u32>,
    live: &Vector<bool>,
    shape: &Vector<bool>,
    fx: &Vector<u8>,
    wargs: &Vector<u64>,
    esc: &Vector<u64>,
    out: &mut Vector<bool>,
) {
    let n = bodies.len();
    fill(out, n, false);
    let nh = (held as usize).min(n);
    let mut addr_taken = Vector::<bool>::new();
    fill(&mut addr_taken, nh, false);
    for k in 0..nh {
        for q in call_at[k]..call_at[k + 1] {
            let c = calls[q as usize] as usize;
            if !live[q as usize] && c < nh {
                addr_taken[c] = true;
            }
        }
    }
    for c in 0..nh {
        if shape[c] || addr_taken[c] {
            continue;
        }
        let b = &bodies[c];
        if b.blocks.len() == 0 {
            continue;
        }
        let rty_void = b.sig == NONE || (b.pool[b.sig as usize + 2] & 0xFF) == T_NONE as u32 && (b.pool[b.sig as usize + 2] & AGG) == 0;
        if b.naked {
            let mut has_live_call = false;
            for q in call_at[c]..call_at[c + 1] {
                if live[q as usize] {
                    has_live_call = true;
                    break;
                }
            }
            if !has_live_call && rty_void {
                out[c] = true;
            }
            continue;
        }
        let np = (b.blocks[0].param_len as u64).min(64);
        let pmask = if np == 64 {
            ~0u64
        } else {
            (1u64 << np) - 1
        };
        if !(np == 0 || wargs[c] == 0 && (esc[c] & pmask) == 0) {
            continue;
        }
        let b0 = b.blocks[0];
        if b0.len != 0 {
            let end_op = b.insts[(b0.start + b0.len - 1) as usize].op;
            if (end_op == O_PANIC || end_op == O_UNREACHABLE) && (b.pflags & PF_TOTAL) == 0 && b0.len <= 160 && (fx[c] & FX_SLOW) != 0 && (fx[c] & ~(FX_STALL | FX_SLOW)) == 0 {
                out[c] = true;
                continue;
            }
        }
        if !rty_void {
            continue;
        }
        let mut has_b0_asm = false;
        if b0.len != 0 {
            for i in b0.start..b0.start + b0.len {
                if b.insts[i as usize].op == O_ASM {
                    has_b0_asm = true;
                    break;
                }
            }
        }
        let f = fx[c];
        let is_pure = f == 0;
        let is_asm_all = has_b0_asm && (f & (FX_READ | FX_WRITE | FX_STALL | FX_PREEMPT | FX_SLOW)) == (FX_READ | FX_WRITE | FX_STALL | FX_PREEMPT);
        if !is_pure && !is_asm_all {
            continue;
        }
        let mut risk = false;
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            if bk.len == 0 {
                continue;
            }
            let end_op = b.insts[(bk.start + bk.len - 1) as usize].op;
            if end_op == O_PANIC || end_op == O_UNREACHABLE {
                risk = true;
                break;
            }
            for i in bk.start..bk.start + bk.len {
                let op = b.insts[i as usize].op;
                if op == O_CALL || op == O_CALLIND || is_pure && op == O_LOAD || op >= O_SDIV && op <= O_UREM {
                    risk = true;
                    break;
                }
            }
            if risk {
                break;
            }
        }
        if !risk {
            out[c] = true;
        }
    }
}

pub(package) fn waits(
    p: &Package,
    bodies: &Vector<Body>,
    n: usize,
    held: usize,
    call_at: &Vector<u32>,
    calls: &Vector<u32>,
    level: &Vector<u32>,
    skip_wait: &Vector<bool>,
    seen: &mut Vector<u32>,
    edges: &mut Vector<u64>,
    list: bool,
) usize {
    fill(seen, n, NONE);
    let mut ne: usize = 0;
    for k in 0..held {
        let lk = level[k];
        for q in call_at[k]..call_at[k + 1] {
            let c = calls[q as usize];
            if !skip_wait[c as usize] && level[c as usize] < lk && seen[c as usize] != k as u32 {
                seen[c as usize] = k as u32;
                ne += 1;
                if list {
                    edges.push(c as u64 << 32 | k as u64);
                }
            }
        }
        let b = &bodies[k];
        for ls in 0..b.syms.len() {
            let sy = p.syms[b.syms[ls] as usize];
            if sy.kind == SK_FUNC && sy.def != NONE {
                let c = sy.def;
                if !skip_wait[c as usize] && level[c as usize] < lk && seen[c as usize] != k as u32 {
                    seen[c as usize] = k as u32;
                    ne += 1;
                    if list {
                        edges.push(c as u64 << 32 | k as u64);
                    }
                }
            }
        }
    }
    return ne;
}

const RET_EDGES: u32 = 8;

pub(package) fn ret_edges(b: &mut Body, into: &mut Vector<u32>, es: &mut Vector<u32>) bool {
    let nb = b.blocks.len();
    fill(into, nb, 0);
    for k in 0..nb {
        let bk = b.blocks[k];
        if bk.len != 0 {
            b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], es);
            for q in 0..es.len() {
                into[b.edge_target(es[q]) as usize] += 1;
            }
        }
    }
    let mut n: u32 = 0;
    for k in 0..nb {
        let bk = b.blocks[k];
        if bk.len == 0 {
            continue;
        }
        let at = bk.start + bk.len - 1;
        let mut t = b.insts[at as usize];
        if t.op != O_BR {
            continue;
        }
        for side in 0..2 {
            let e = ast::pick(side == 0, t.b, t.c);
            let (ok, v) = ret_through(b, e);
            let j = b.edge_target(e);
            if !ok || b.edge_nargs(e) == 0 || n == RET_EDGES || into[j as usize] < 2 {
                continue;
            }
            into[j as usize] -= 1;
            let rb = b.blocks[j as usize];
            let r = b.add_block([]);
            b.blocks.index_mut(r as usize).flags = rb.flags;
            if b.counts.len() + 1 == b.blocks.len() {
                b.counts.push(b.counts[k].min(b.counts[j as usize]));
            }
            b.begin(r);
            let _ = b.emit(Inst { op: O_RET, ty: T_NONE, aux: 0, a: v, b: VNONE, c: VNONE }, b.locs[rb.start as usize]);
            if b.inl.len() != 0 {
                b.inl.push(b.inl[rb.start as usize]);
            }
            let ne = b.edge(r, []);
            if side == 0 {
                t.b = ne;
            } else {
                t.c = ne;
            }
            n += 1;
        }
        b.insts[at as usize] = t;
    }
    return n != 0;
}
const fn same_code_body_nocpu(a: &Body, b: &Body, keep_debug: bool) bool {
    if keep_debug && (a.locs != b.locs || a.lines != b.lines) {
        return false;
    }
    if a.insts.len() != b.insts.len() || a.blocks != b.blocks || a.params != b.params || a.pool != b.pool || a.words != b.words || a.slots != b.slots || a.msgs != b.msgs || a.sig != b.sig || a.fmath != b.fmath || a.ct != b.ct || a.sec_params != b.sec_params || a.naked != b.naked || a.tail_call != b.tail_call {
        return false;
    }
    let mut has_asm = false;
    for i in 0..a.insts.len() {
        let ta = a.insts[i];
        let tb = b.insts[i];
        if ta.op == O_CALL || ta.op == O_SYMADDR {
            if ta.op != tb.op || ta.ty != tb.ty || ta.aux != tb.aux || ta.b != tb.b || ta.c != tb.c || a.syms[ta.a as usize] != b.syms[tb.a as usize] {
                return false;
            }
            continue;
        }
        if ta != tb {
            return false;
        }
        if ta.op == O_ASM {
            has_asm = true;
        }
    }
    return !has_asm || a.syms == b.syms;
}

const fn cpu_rank(c: Cpu) u32 {
    return c.vector + c.flags().count_ones() as u32 * 4 + c.half as u32 * 2 + c.vec_bits.count_ones() as u32 + c.vec_mulw.count_ones() as u32 + c.vec_dot.count_ones() as u32 + (c.vec_perm3 != 0) as u32;
}

// Returns false when redirecting `hi -> lo` preserves target safety and code quality.
pub(package) const fn cpu_differs_for_body(b: &Body, lo: Cpu, hi: Cpu) bool {
    if lo == hi {
        return false;
    }
    if !lo.within(hi) {
        return true;
    }
    let df = hi.flags() & ~lo.flags();
    let vbits_diff = (hi.vec_bits & ~lo.vec_bits) != 0;
    let vpred_diff = (df & CPU_VPRED) != 0;
    let vnni_diff = (df & (CPU_VNNI | CPU_DOT_SUM)) != 0 || (hi.vec_dot & ~lo.vec_dot) != 0;
    let avx512_only = lo.vector >= 32 && hi.vector == 64 && df == (df & (CPU_VPRED | CPU_VNNI | CPU_DOT_SUM)) && hi.vec_perm3 == lo.vec_perm3 && (hi.vec_mulw & ~lo.vec_mulw) == 0 && hi.half == lo.half;
    let same_width = lo.vector == hi.vector;
    let vec_diff = !avx512_only && !same_width && (hi.vector > lo.vector || vbits_diff || (hi.vec_mulw & ~lo.vec_mulw) != 0 || (hi.vec_dot & ~lo.vec_dot) != 0 || hi.vec_perm3 != lo.vec_perm3 || (df & (CPU_VROUND | CPU_SSE41 | CPU_VTBL | CPU_ADDSUB | CPU_VPRED | CPU_VNNI | CPU_DOT_SUM | CPU_RELAXED)) != 0);
    let sw_sse_diff = same_width && ((hi.vec_mulw & ~lo.vec_mulw) != 0 || hi.vec_perm3 != lo.vec_perm3 || (df & (CPU_VROUND | CPU_SSE41 | CPU_VTBL | CPU_ADDSUB | CPU_RELAXED)) != 0);
    if vec_diff {
        for p in 0..b.params.len() {
            let pt = b.params[p];
            if is_vec(pt) || is_float(pt) {
                return true;
            }
        }
    } else if avx512_only {
        for p in 0..b.params.len() {
            let pt = b.params[p];
            if is_vec(pt) && type_bytes(pt, 8) > lo.vector {
                return true;
            }
        }
    }
    let pop_diff = (df & CPU_POPCNT) != 0;
    let lzc_diff = (df & CPU_LZCNT) != 0;
    let bmi_diff = (df & (CPU_BMI1 | CPU_BMI2)) != 0;
    let movbe_diff = (df & CPU_MOVBE) != 0;
    let fma_diff = (df & CPU_FMA) != 0;
    let atom_diff = (df & (CPU_LSE | CPU_RCPC)) != 0;
    let cssc_diff = (df & CPU_CSSC) != 0;
    let half_diff = hi.half != lo.half;
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        let op = t.op;
        if op == O_ASM {
            return true;
        }
        if (vec_diff || avx512_only || sw_sse_diff) && op == O_SYS && t.aux == SYS_PREFETCH_W0 {
            return true;
        }
        if vec_diff {
            if is_vec(t.ty) || is_float(t.ty) || op == O_VOP || op == O_VCMP || op == O_VSEL || op == O_VEXTRACT || op == O_VINSERT || op == O_VUNZIP || op == O_VZIPLO || op == O_VZIPHI || op == O_SPLAT || op == O_WCONST || op == O_FCONST || op == O_VMULW || op == O_VDOT || op == O_VSUMW || op == O_FCMP {
                return true;
            }
            if op == O_STORE && t.b != VNONE {
                let st = b.type_of(t.b);
                if is_vec(st) || is_float(st) {
                    return true;
                }
            }
        } else if same_width {
            if vnni_diff && (op == O_VDOT || op == O_VSUMW) {
                return true;
            }
            if op == O_VOP {
                if sw_sse_diff {
                    return true;
                }
                if vpred_diff && (t.aux & VOP_PRED) != 0 {
                    return true;
                }
                let code = (t.aux & VOP_CODE) as u32;
                if code >= core::OP_SIMD && code < core::OP_CMP_LANES {
                    let c = (code - core::OP_SIMD) as u8;
                    if vbits_diff && c == core::SIMD_CLZ {
                        return true;
                    }
                    if vpred_diff && (c == core::SIMD_LOAD_MASKED_PTR || c == core::SIMD_STORE_MASKED_PTR || c == core::SIMD_LOAD_MASKED || c == core::SIMD_STORE_MASKED || c == core::SIMD_COMPRESS || c == core::SIMD_COMPRESS_STORE || c == core::SIMD_EXPAND) {
                        return true;
                    }
                }
            } else if sw_sse_diff {
                if op == O_VCMP || op == O_VSEL || op == O_VEXTRACT || op == O_VINSERT || op == O_VUNZIP || op == O_VZIPLO || op == O_VZIPHI || op == O_VMULW || op == O_VDOT || op == O_VSUMW {
                    return true;
                }
                if is_vec(t.ty) && (op == O_MUL || op == O_SEXT || op == O_ZEXT || op == O_TRUNC || op == O_SPLAT) {
                    return true;
                }
            }
        } else if avx512_only {
            if is_vec(t.ty) && type_bytes(t.ty, 8) > lo.vector {
                return true;
            }
            if op == O_STORE && t.b != VNONE {
                let st = b.type_of(t.b);
                if is_vec(st) && type_bytes(st, 8) > lo.vector {
                    return true;
                }
            }
            if vnni_diff && (op == O_VDOT || op == O_VSUMW) {
                return true;
            }
            if op == O_VOP {
                if vpred_diff && (t.aux & VOP_PRED) != 0 {
                    return true;
                }
                let code = (t.aux & VOP_CODE) as u32;
                if code >= core::OP_SIMD && code < core::OP_CMP_LANES {
                    let c = (code - core::OP_SIMD) as u8;
                    if vbits_diff && c == core::SIMD_CLZ {
                        return true;
                    }
                    if vpred_diff && (c == core::SIMD_LOAD_MASKED_PTR || c == core::SIMD_STORE_MASKED_PTR || c == core::SIMD_LOAD_MASKED || c == core::SIMD_STORE_MASKED || c == core::SIMD_COMPRESS || c == core::SIMD_COMPRESS_STORE || c == core::SIMD_EXPAND) {
                        return true;
                    }
                    if (c == core::SIMD_MIN || c == core::SIMD_MAX || c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX) && is_vec(
                        t.ty,
                    ) && is_int(lane_type(t.ty)) && type_bytes(lane_type(t.ty), 8) == 8 {
                        return true;
                    }
                    if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE && t.b >= 1 {
                        let vt = b.type_of(b.pool[t.a as usize]);
                        if is_vec(vt) && (type_bytes(vt, 8) > lo.vector || is_int(lane_type(vt)) && type_bytes(
                            lane_type(vt),
                            8,
                        ) == 8) {
                            return true;
                        }
                    }
                }
            } else if op == O_VCMP && is_vec(t.ty) && is_int(lane_type(t.ty)) && type_bytes(lane_type(t.ty), 8) == 8 {
                return true;
            }
        }
        if pop_diff && op == O_POPCNT || lzc_diff && op == O_CLZ || movbe_diff && op == O_BSWAP || fma_diff && op == O_FMA {
            return true;
        }
        if bmi_diff && (op == O_CTZ || op == O_SHL || op == O_LSHR || op == O_ASHR || op == O_MUL || op == O_AND || op == O_XOR) {
            return true;
        }
        if atom_diff && (op == O_ALOAD || op == O_ASTORE || op == O_ARMW || op == O_ACAS) {
            return true;
        }
        if cssc_diff && (op == O_POPCNT || op == O_CTZ || op == O_CLZ || op == O_SELECT) {
            return true;
        }
        if half_diff && (op == O_HTOF || op == O_FTOH) {
            return true;
        }
    }
    return false;
}

const fn is_merge_const_inst(t: Inst) bool {
    if t.op == O_ICONST {
        return is_int(t.ty) && t.ty != T_I128;
    }
    return t.op == O_SYMADDR && t.ty == T_PTR;
}

const fn merge_body_hash(b: &Body, mask_entry_consts: bool) u64 {
    let mut h = mix(mix(b.insts.len() as u64, b.blocks.len() as u64), b.sig);
    h = mix(h, b.params.len() as u64 | b.slots.len() as u64 << 32);
    let e_end = if b.blocks.len() != 0 {
        b.blocks[0].start + b.blocks[0].len
    } else {
        0u32
    };
    let mut has_asm = false;
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if mask_entry_consts && i as u32 < e_end && is_merge_const_inst(t) {
            h = mix(h, t.op as u64 | t.ty as u64 << 8 | t.aux as u64 << 16);
        } else if t.op == O_CALL || t.op == O_SYMADDR {
            let ps = b.syms[t.a as usize];
            h = mix(
                mix(h, t.op as u64 | t.ty as u64 << 8 | t.aux as u64 << 16 | ps as u64 << 32),
                t.b as u64 | t.c as u64 << 32,
            );
        } else {
            if t.op == O_ASM {
                has_asm = true;
            }
            h = mix(
                mix(h, t.op as u64 | t.ty as u64 << 8 | t.aux as u64 << 16 | t.a as u64 << 32),
                t.b as u64 | t.c as u64 << 32,
            );
        }
    }
    if !mask_entry_consts && has_asm {
        for i in 0..b.syms.len() {
            h = mix(h, b.syms[i]);
        }
    }
    return h;
}

const fn one_const_diff_idx(a: &Body, b: &Body) u32 {
    if a.insts.len() != b.insts.len() || a.blocks != b.blocks || a.params != b.params || a.pool != b.pool || a.words != b.words || a.slots != b.slots || a.msgs != b.msgs || a.sig != b.sig || a.fmath != b.fmath || a.ct != b.ct || a.cpu != b.cpu || a.naked != b.naked || a.tail_call != b.tail_call {
        return NONE;
    }
    if a.blocks.len() == 0 {
        return NONE;
    }
    let e_end = a.blocks[0].start + a.blocks[0].len;
    let mut diff = NONE;
    for i in 0..a.insts.len() {
        let ta = a.insts[i];
        let tb = b.insts[i];
        if ta.op != tb.op || ta.ty != tb.ty || ta.aux != tb.aux {
            return NONE;
        }
        if ta.op == O_CALL {
            if a.syms[ta.a as usize] != b.syms[tb.a as usize] || ta.b != tb.b || ta.c != tb.c {
                return NONE;
            }
            continue;
        }
        if ta.op == O_SYMADDR {
            if a.syms[ta.a as usize] == b.syms[tb.a as usize] && ta.b == tb.b && ta.c == tb.c {
                continue;
            }
            if i as u32 >= e_end || diff != NONE {
                return NONE;
            }
            diff = i as u32;
            continue;
        }
        if ta.a == tb.a && ta.b == tb.b && ta.c == tb.c {
            continue;
        }
        if i as u32 < e_end && ta.op == O_ICONST && is_int(ta.ty) && ta.ty != T_I128 && diff == NONE {
            diff = i as u32;
            continue;
        }
        return NONE;
    }
    return diff;
}

fn append_param_for_const(b: &mut Body, diff_i: u32, dty: u8) {
    let e = b.blocks[0];
    let p0 = e.param_start;
    let total_np = e.param_len as u32;
    let sig_np = b.pool[b.sig as usize];
    let fl = b.pool[(b.sig + 1) as usize];
    let ret = b.pool[(b.sig + 2) as usize];
    let new_pid = p0 + sig_np;
    let old_end = p0 + total_np;
    let old_plen = b.params.len();
    b.params.push(0);
    let mut k = old_plen;
    while k > new_pid as usize {
        b.params[k] = b.params[k - 1];
        k -= 1;
    }
    b.params[new_pid as usize] = dty;
    b.blocks.index_mut(0).param_len = (total_np + 1) as u16;
    for bk in 1..b.blocks.len() {
        if b.blocks[bk].param_start >= old_end {
            b.blocks.index_mut(bk).param_start += 1;
        }
    }
    let new_val = VPARAM | new_pid;
    let remap = |v: Value| {
        if v == diff_i {
            return new_val;
        }
        if v != VNONE && (v & VPARAM) != 0 {
            let pid = v & ~VPARAM;
            if pid >= new_pid {
                return VPARAM | pid + 1;
            }
        }
        return v;
    };
    let mut pool_done = Vector::<bool>::new();
    pool_done.resize_default(b.pool.len());
    for i in 0..b.insts.len() {
        let mut t = b.insts[i];
        let m = lv::op_use_mask(t.op);
        if (m & lv::U_A) != 0 {
            t.a = remap(t.a);
        }
        if (m & lv::U_B) != 0 {
            t.b = remap(t.b);
        }
        if (m & lv::U_C) != 0 {
            t.c = remap(t.c);
        }
        b.insts[i] = t;
        if (m & lv::U_POOL) != 0 {
            let (base, cnt) = if t.op == O_CALL || t.op == O_CALLIND {
                (t.c as usize, t.aux as usize)
            } else {
                (t.a as usize, t.b as usize)
            };
            for q in 0..cnt {
                let pi = base + q;
                if !pool_done[pi] {
                    pool_done[pi] = true;
                    b.pool[pi] = remap(b.pool[pi]);
                }
            }
        }
        if (m & lv::U_EDGE) != 0 {
            let nec = edge_count(t);
            for ei in 0..nec {
                let ed = edge_of(b, t, ei);
                let na = b.edge_nargs(ed) as usize;
                for q in 0..na {
                    let pi = ed as usize + 2 + q;
                    if !pool_done[pi] {
                        pool_done[pi] = true;
                        b.pool[pi] = remap(b.pool[pi]);
                    }
                }
            }
        }
    }
    b.insts[diff_i as usize] = iconst(T_I8, 0);
    let mut ps = Vector::<u32>::with_capacity(sig_np as usize + 1);
    for q in 0..sig_np {
        ps.push(b.pool[(b.sig + 3 + q) as usize]);
    }
    ps.push(dty);
    b.sig = b.signature(&ps, (fl & ~SIG_VARIADIC) + 1, false, ret);
}

// Parallel hashing context for `merge_funcs_jobs` (exact and single-constant-masked body hashes).
struct MfHashCtx {
    pk: *const Package,
    elig: *const bool,
    mask_const: bool, // true on pass 2 to ignore constant payloads when clustering single-const-diff functions
    out: *mut u128,
    ns: usize,
}

const fn mf_hash_chunk(raw: *mut void, c: usize) {
    // Safety: `raw` outlives `par::chunks`, `pk`/`elig` are read-only, and chunk `c` writes disjoint indices `lo..hi` of `out`.
    let cx = unsafe &*(raw as *const MfHashCtx);
    let pk = unsafe &*cx.pk;
    let lo = c * CS_CHUNK;
    let hi = (lo + CS_CHUNK).min(cx.ns);
    for s in lo..hi {
        if !unsafe *(cx.elig + s) {
            continue;
        }
        let b = &pk.bodies[pk.syms[s].def as usize];
        let h = merge_body_hash(b, cx.mask_const);
        // Store `s + 1` in the low 32 bits so `0` unambiguously marks skipped symbols.
        unsafe *(cx.out + s) = h as u128 << 32 | s as u64 + 1;
    }
}

/// Merge identical and single-constant-diff non-address-taken bodies to the lowest-index canonical symbol.
///
/// Note: decisions are TUC-invariant so clean and cached builds emit byte-identical objects.
pub(package) fn merge_funcs_jobs(pk: &mut Package, held_ref: &Vector<bool>, keep_dead_units: bool, jobs: u32) {
    if pk.syms.len() < 2 {
        return;
    }
    let owner = pk.body_owners();
    merge_funcs_jobs_with_owners(pk, held_ref, keep_dead_units, jobs, &owner);
}

/// Variant of [`merge_funcs_jobs`] reusing a precomputed `pk.body_owners()` map.
pub(package) fn merge_funcs_jobs_with_owners(
    pk: &mut Package,
    held_ref: &Vector<bool>,
    keep_dead_units: bool,
    jobs: u32,
    owner: &Vector<u32>,
) {
    let ns = pk.syms.len();
    if ns < 2 {
        return;
    }
    let mut addr_taken = Vector::<bool>::new();
    let mut vtbl_ref = Vector::<bool>::new();
    let mut vtbl_data = Vector::<bool>::new();
    let mut called_by_own = Vector::<bool>::new();
    let mut has_self_call = Vector::<bool>::new();
    let mut bad_callsite = Vector::<bool>::new();
    fill(&mut addr_taken, ns, false);
    fill(&mut vtbl_ref, ns, false);
    fill(&mut vtbl_data, pk.data.len(), false);
    fill(&mut called_by_own, ns, false);
    fill(&mut has_self_call, ns, false);
    fill(&mut bad_callsite, ns, false);
    for s in 0..ns {
        let y = pk.syms[s];
        if y.kind == SK_DATA && y.def != NONE && !y.own && y.pkg_internal && !y.used && y.sect == NONE && !y.ext && pk.data[y.def as usize].readonly {
            vtbl_data[y.def as usize] = true;
        }
    }
    for d in 0..pk.data.len() {
        let dd = pk.data[d];
        for r in dd.relocs..dd.relocs + dd.nrelocs {
            let ts = pk.relocs[r as usize].sym as usize;
            if vtbl_data[d] {
                let ty = pk.syms[ts];
                if ty.kind == SK_FUNC && !ty.own && ty.pkg_internal && !ty.used && ty.sect == NONE && !ty.ext {
                    vtbl_ref[ts] = true;
                } else {
                    addr_taken[ts] = true;
                }
            } else {
                addr_taken[ts] = true;
            }
        }
    }
    for s in 0..held_ref.len().min(ns) {
        if held_ref[s] {
            addr_taken[s] = true;
        }
    }
    let nb = pk.bodies.len();
    for bi in 0..nb {
        let b = &pk.bodies[bi];
        let cs = if bi < owner.len() {
            owner[bi]
        } else {
            NONE
        };
        let cs_own = cs != NONE && pk.syms[cs as usize].own;
        let mut has_asm = false;
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op == O_SYMADDR {
                addr_taken[b.syms[t.a as usize] as usize] = true;
            } else if t.op == O_CALL {
                let ts = b.syms[t.a as usize] as usize;
                if cs_own {
                    called_by_own[ts] = true;
                }
                if cs != NONE && ts == cs as usize {
                    has_self_call[ts] = true;
                }
                let ty = pk.syms[ts];
                if ty.def != NONE {
                    let tb = &pk.bodies[ty.def as usize];
                    if tb.sig == NONE || b.pool[t.b as usize] != tb.pool[tb.sig as usize] || (b.pool[t.b as usize + 1] & SIG_VARIADIC) != 0 || t.aux as u32 != tb.pool[tb.sig as usize] + ((tb.pool[tb.sig as usize + 2] & AGG) != 0) as u32 {
                        bad_callsite[ts] = true;
                    }
                }
            } else if t.op == O_ASM {
                has_asm = true;
            }
        }
        if has_asm {
            if cs != NONE {
                bad_callsite[cs as usize] = true;
            }
            for x in 0..b.syms.len() {
                addr_taken[b.syms[x] as usize] = true;
            }
        }
    }
    let mut elig = Vector::<bool>::new();
    fill(&mut elig, ns, false);
    let mut nelig: usize = 0;
    for s in 0..ns {
        let y = pk.syms[s];
        if y.kind != SK_FUNC || y.def == NONE || y.ext || y.used || y.sect != NONE || addr_taken[s] || vtbl_ref[s] && called_by_own[s] {
            continue;
        }
        if y.own && y.linkage != SL_LOCAL || !y.own && !y.pkg_internal && y.linkage != SL_LOCAL {
            continue;
        }
        let b = &pk.bodies[y.def as usize];
        if b.naked || b.tail_call || b.insts.len() == 0 || b.sig == NONE {
            continue;
        }
        elig[s] = true;
        nelig += 1;
    }
    // Phase 1: Iterative exact-body merging (up to 4 rounds) by parallel structural hash.
    let mut redirect = Vector::<u32>::new();
    let mut hashes = Vector::<u128>::new();
    let mut keys = Vector::<u128>::with_capacity(nelig);
    let mut bucket = Vector::<u32>::new();
    let mut firsts = Vector::<u32>::new();
    for _round in 0..4usize {
        if nelig < 2 {
            break;
        }
        fill(&mut redirect, ns, NONE);
        let mut any_exact = false;
        hashes.truncate(0);
        hashes.resize_default(ns);
        let nc = (ns + CS_CHUNK - 1) / CS_CHUNK;
        let mut cx = MfHashCtx { pk: pk, elig: elig.as_ptr(), mask_const: false, out: hashes.as_mut_ptr(), ns: ns };
        par::chunks(nc, jobs, mf_hash_chunk, &mut cx);
        keys.truncate(0);
        for s in 0..ns {
            if hashes[s] != 0 {
                keys.push(hashes[s] - 1);
            }
        }
        keys.sort();
        let mut g_start: usize = 0;
        while g_start < keys.len() {
            let h = keys[g_start] >> 32;
            let mut g_end = g_start + 1;
            while g_end < keys.len() && keys[g_end] >> 32 == h {
                g_end += 1;
            }
            if g_end - g_start >= 2 {
                bucket.truncate(0);
                for ki in g_start..g_end {
                    bucket.push((keys[ki] & 0xFFFFFFFF) as u32);
                }
                bucket.sort_by(
                    |a: &u32, b: &u32| {
                        let ra = cpu_rank(pk.cpu_of(&pk.bodies[pk.syms[(*a) as usize].def as usize]));
                        let rb = cpu_rank(pk.cpu_of(&pk.bodies[pk.syms[(*b) as usize].def as usize]));
                        if ra != rb {
                            return ra.cmp(&rb);
                        }
                        let na = pk.spell(pk.syms[(*a) as usize].name);
                        let nb = pk.spell(pk.syms[(*b) as usize].name);
                        return na.cmp(&nb);
                    },
                );
                firsts.truncate(0);
                for bi in 0..bucket.len() {
                    let s = bucket[bi] as usize;
                    let a = pk.syms[s];
                    let ba = &pk.bodies[a.def as usize];
                    let ca = pk.cpu_of(ba);
                    let mut match_c = NONE;
                    for fi in 0..firsts.len() {
                        let c = firsts[fi] as usize;
                        let o = pk.syms[c];
                        if !merge_syms_compat(o, a, c, s, &called_by_own) {
                            continue;
                        }
                        let bo = &pk.bodies[o.def as usize];
                        let co = pk.cpu_of(bo);
                        if same_code_body_nocpu(bo, ba, false) && (co == ca || co.within(ca) && !cpu_differs_for_body(
                            ba,
                            co,
                            ca,
                        )) {
                            match_c = c as u32;
                            break;
                        }
                    }
                    if match_c == NONE {
                        firsts.push(s as u32);
                    } else {
                        redirect[s] = match_c;
                        any_exact = true;
                    }
                }
            }
            g_start = g_end;
        }
        if !any_exact {
            break;
        }
        for bi in 0..pk.bodies.len() {
            let b = pk.bodies.index_mut(bi);
            for q in 0..b.syms.len() {
                let ts = b.syms[q] as usize;
                if redirect[ts] != NONE {
                    b.syms[q] = redirect[ts];
                }
            }
        }
        for d in 0..pk.data.len() {
            if !vtbl_data[d] {
                continue;
            }
            let dd = pk.data[d];
            for r in dd.relocs..dd.relocs + dd.nrelocs {
                let ts = pk.relocs[r as usize].sym as usize;
                if redirect[ts] != NONE {
                    pk.relocs.index_mut(r as usize).sym = redirect[ts];
                }
            }
        }
        for s in 0..ns {
            if redirect[s] != NONE {
                elig[s] = false;
                nelig -= 1;
                if !keep_dead_units {
                    detach_func(pk, s);
                }
            }
        }
    }
    // Phase 2: Parametric merging of non-`b.ct` bodies differing in a single constant instruction.
    let mut pel = Vector::<bool>::new();
    fill(&mut pel, ns, false);
    let mut npel: usize = 0;
    for s in 0..ns {
        if !elig[s] || vtbl_ref[s] || has_self_call[s] || bad_callsite[s] {
            continue;
        }
        let y = pk.syms[s];
        let b = &pk.bodies[y.def as usize];
        let ilen = b.insts.len();
        if ilen < 18 || ilen > 512 || b.sig == NONE || b.ct {
            continue;
        }
        let sig_np = b.pool[b.sig as usize];
        let fl = b.pool[(b.sig + 1) as usize];
        let ret = b.pool[(b.sig + 2) as usize];
        if (fl & SIG_VARIADIC) != 0 || (ret & AGG) != 0 || sig_np > 6 || b.blocks[0].param_len as u32 != sig_np || has_entry_pred(
            b,
        ) {
            continue;
        }
        pel[s] = true;
        npel += 1;
    }
    if npel < 2 {
        return;
    }
    let mut phashes = Vector::<u128>::new();
    phashes.resize_default(ns);
    let nc = (ns + CS_CHUNK - 1) / CS_CHUNK;
    let mut pcx = MfHashCtx { pk: pk, elig: pel.as_ptr(), mask_const: true, out: phashes.as_mut_ptr(), ns: ns };
    par::chunks(nc, jobs, mf_hash_chunk, &mut pcx);
    let mut pkeys = Vector::<u128>::with_capacity(npel);
    for s in 0..ns {
        if phashes[s] != 0 {
            pkeys.push(phashes[s] - 1);
        }
    }
    pkeys.sort();
    let mut p_canon = Vector::<u32>::new();
    let mut p_inst = Vector::<Inst>::new();
    let mut p_psym = Vector::<u32>::new();
    fill(&mut p_canon, ns, NONE);
    fill(&mut p_inst, ns, iconst(T_I8, 0));
    fill(&mut p_psym, ns, NONE);
    let mut used_in_p = Vector::<bool>::new();
    fill(&mut used_in_p, ns, false);
    let mut any_param = false;
    let mut pbucket = Vector::<u32>::new();
    let mut g_start: usize = 0;
    while g_start < pkeys.len() {
        let h = pkeys[g_start] >> 32;
        let mut g_end = g_start + 1;
        while g_end < pkeys.len() && pkeys[g_end] >> 32 == h {
            g_end += 1;
        }
        if g_end - g_start >= 2 {
            pbucket.truncate(0);
            for ki in g_start..g_end {
                pbucket.push((pkeys[ki] & 0xFFFFFFFF) as u32);
            }
            pbucket.sort_by(
                |a: &u32, b: &u32| {
                    let na = pk.spell(pk.syms[(*a) as usize].name);
                    let nb = pk.spell(pk.syms[(*b) as usize].name);
                    return na.cmp(&nb);
                },
            );
            for ai in 0..pbucket.len() {
                let c = pbucket[ai] as usize;
                if used_in_p[c] {
                    continue;
                }
                let oc = pk.syms[c];
                let bc = &pk.bodies[oc.def as usize];
                let min_grp = ast::pick(bc.insts.len() >= 40, 2usize, 3usize);
                if pbucket.len() - ai < min_grp {
                    continue;
                }
                let mut group = Vector::<u32>::new();
                let mut chosen_diff = NONE;
                for bi in ai + 1..pbucket.len() {
                    let s = pbucket[bi] as usize;
                    if used_in_p[s] {
                        continue;
                    }
                    let a = pk.syms[s];
                    if !merge_syms_compat(oc, a, c, s, &called_by_own) {
                        continue;
                    }
                    let di = one_const_diff_idx(bc, &pk.bodies[a.def as usize]);
                    if di == NONE {
                        continue;
                    }
                    if chosen_diff == NONE {
                        chosen_diff = di;
                        group.push(c as u32);
                        group.push(s as u32);
                    } else if di == chosen_diff {
                        group.push(s as u32);
                    }
                }
                if group.len() < min_grp || chosen_diff == NONE {
                    continue;
                }
                let mut internal_call = false;
                for gi in 0..group.len() {
                    let gb = &pk.bodies[pk.syms[group[gi] as usize].def as usize];
                    for ii in 0..gb.insts.len() {
                        if gb.insts[ii].op == O_CALL {
                            let ts = gb.syms[gb.insts[ii].a as usize];
                            for gj in 0..group.len() {
                                if ts == group[gj] {
                                    internal_call = true;
                                    break;
                                }
                            }
                        }
                        if internal_call {
                            break;
                        }
                    }
                    if internal_call {
                        break;
                    }
                }
                if internal_call {
                    continue;
                }
                let dty = bc.insts[chosen_diff as usize].ty;
                for gi in 0..group.len() {
                    let s = group[gi] as usize;
                    let sb = &pk.bodies[pk.syms[s].def as usize];
                    let ci = sb.insts[chosen_diff as usize];
                    used_in_p[s] = true;
                    p_canon[s] = c as u32;
                    p_inst[s] = ci;
                    if ci.op == O_SYMADDR {
                        p_psym[s] = sb.syms[ci.a as usize];
                    }
                }
                append_param_for_const(pk.bodies.index_mut(oc.def as usize), chosen_diff, dty);
                any_param = true;
            }
        }
        g_start = g_end;
    }
    if !any_param {
        return;
    }
    let mut o = Opt::new();
    for bi in 0..pk.bodies.len() {
        let mut needs = false;
        {
            let b = &pk.bodies[bi];
            for i in 0..b.insts.len() {
                let t = b.insts[i];
                if t.op == O_CALL && p_canon[b.syms[t.a as usize] as usize] != NONE {
                    needs = true;
                    break;
                }
            }
        }
        if !needs {
            continue;
        }
        let mut b = replace(pk.bodies.index_mut(bi), Body::empty());
        o.forget();
        o.tables(pk, &b, K_GRAPH);
        o.fresh(&b);
        let ni = b.insts.len();
        for i in 0..ni {
            let t = b.insts[i];
            if t.op != O_CALL {
                continue;
            }
            let ts = b.syms[t.a as usize] as usize;
            let cn = p_canon[ts];
            if cn == NONE {
                continue;
            }
            let k = o.blk_of[i];
            let mut ci = p_inst[ts];
            if ci.op == O_SYMADDR {
                ci.a = b.ref_sym(p_psym[ts]);
            }
            let cv = o.before(&mut b, k, i as u32, ci);
            let sig_np = b.pool[t.b as usize];
            let fl = b.pool[(t.b + 1) as usize];
            let ret = b.pool[(t.b + 2) as usize];
            let mut ps = Vector::<u32>::with_capacity(sig_np as usize + 1);
            for q in 0..sig_np {
                ps.push(b.pool[(t.b + 3 + q) as usize]);
            }
            ps.push(ci.ty);
            let mut args = Vector::<Value>::with_capacity(t.aux as usize + 1);
            for q in 0..t.aux as u32 {
                args.push(b.pool[(t.c + q) as usize]);
            }
            args.push(cv);
            let nsig = b.signature(&ps, (fl & ~SIG_FLAGS) + 1, false, ret);
            b.pool[nsig as usize + 1] |= fl & SIG_NOINLINE;
            let nargs = b.pool_list(&args);
            let nsym = b.ref_sym(cn);
            let u = b.insts.index_mut(i);
            u.a = nsym;
            u.aux = args.len() as u16;
            u.b = nsig;
            u.c = nargs;
        }
        o.rebuild(pk, &mut b);
        pk.bodies.set(bi, b);
    }
    for s in 0..ns {
        if p_canon[s] != NONE && p_canon[s] != s as u32 && !keep_dead_units {
            detach_func(pk, s);
        }
    }
}

const fn mix_str(h0: u64, s: str) u64 {
    let mut h = mix(h0, s.len() as u64);
    for i in 0..s.len() {
        h = mix(h, s.byte_at(i));
    }
    return h;
}

// Candidate `BLOCK_RARE` direct call site passing `>= 2` constant arguments, clustered by `outline_cold_args`.
struct ColdArgSite {
    hash: u64,
    unit: u32,
    own: bool,
    callee: u32,
    caller: u32,
    body: u32,
    inst: u32,
    cmask: u8, // bitmask of argument positions (0..8) that are compile-time constants
    nargs: u8,
    ret: u32,
    cty: [u8; 8],
    ckind: [u8; 8], // 0 = dynamic, 1 = iconst, 2 = symaddr, 3 = fconst
    cval: [u64; 8],
    psig: [u32; 8],
}

extend ColdArgSite as Copy {}

const fn same_cold_arg_key(a: &ColdArgSite, b: &ColdArgSite) bool {
    if a.hash != b.hash || a.unit != b.unit || a.own != b.own || a.callee != b.callee || a.cmask != b.cmask || a.nargs != b.nargs || a.ret != b.ret {
        return false;
    }
    for q in 0..a.nargs as usize {
        if a.psig[q] != b.psig[q] || a.ckind[q] != b.ckind[q] {
            return false;
        }
        if a.ckind[q] != 0 && (a.cty[q] != b.cty[q] || a.cval[q] != b.cval[q]) {
            return false;
        }
    }
    return true;
}

struct OcArgChunk {
    lo: usize,
    hi: usize,
    sites: Vector<ColdArgSite>,
}

struct OcArgCtx {
    pk: *const Package,
    owner: *const Vector<u32>,
    chunks: *mut OcArgChunk,
}

fn oc_arg_scan_chunk(raw: *mut void, c: usize) {
    // Safety: `raw` outlives `par::chunks`, `pk`/`owner` are read-only, and chunk `c` owns `cx.chunks + c`.
    let cx = unsafe &*(raw as *const OcArgCtx);
    let pk = unsafe &*cx.pk;
    let owner = unsafe &*cx.owner;
    let ch = unsafe &mut *(cx.chunks + c);
    for bi in ch.lo..ch.hi {
        let cs = if bi < owner.len() {
            owner[bi]
        } else {
            NONE
        };
        if cs == NONE {
            continue;
        }
        let cy = pk.syms[cs as usize];
        let b = &pk.bodies[bi];
        if b.naked || b.ct || b.tail_call {
            continue;
        }
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            if (bk.flags & BLOCK_RARE) == 0 {
                continue;
            }
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_CALL || t.aux < 2 || t.aux > 8 {
                    continue;
                }
                let sig_np = b.pool[t.b as usize];
                let fl = b.pool[(t.b + 1) as usize];
                let ret = b.pool[(t.b + 2) as usize];
                if (fl & SIG_VARIADIC) != 0 || (ret & AGG) != 0 || sig_np != t.aux as u32 {
                    continue;
                }
                let callee = b.syms[t.a as usize];
                let mut cmask: u8 = 0;
                let mut nconst: u32 = 0;
                let mut cty: [u8; 8] = [0; 8];
                let mut ckind: [u8; 8] = [0; 8];
                let mut cval: [u64; 8] = [0; 8];
                let mut psig: [u32; 8] = [0; 8];
                let mut ok = true;
                for q in 0..sig_np as usize {
                    let pw = b.pool[(t.b + 3 + q as u32) as usize];
                    psig[q] = pw;
                    if (pw & AGG) != 0 {
                        ok = false;
                        break;
                    }
                    let v = b.pool[(t.c + q as u32) as usize];
                    if v != VNONE && (v & (VPARAM | VFLAG)) == 0 {
                        let vt = b.insts[v as usize];
                        if vt.op == O_ICONST && is_int(vt.ty) && vt.ty != T_I128 {
                            cmask |= 1u8 << q as u8;
                            ckind[q] = 1;
                            cty[q] = vt.ty;
                            cval[q] = vt.a as u64 | vt.b as u64 << 32;
                            nconst += 1;
                        } else if vt.op == O_SYMADDR && vt.ty == T_PTR {
                            cmask |= 1u8 << q as u8;
                            ckind[q] = 2;
                            cty[q] = T_PTR;
                            cval[q] = b.syms[vt.a as usize] as u64 | vt.b as u64 << 32;
                            nconst += 1;
                        }
                    }
                }
                if !ok || nconst < 2 {
                    continue;
                }
                let mut h = mix_str(
                    mix(ret as u64 | cmask as u64 << 32 | sig_np as u64 << 40, 0xC01DA265u64),
                    pk.spell(pk.syms[callee as usize].name),
                );
                for q in 0..sig_np as usize {
                    h = mix(h, psig[q] as u64 | ckind[q] as u64 << 32 | cty[q] as u64 << 40);
                    if ckind[q] == 1 {
                        h = mix(h, cval[q]);
                    } else if ckind[q] == 2 {
                        h = mix_str(mix(h, cval[q] >> 32), pk.spell(pk.syms[(cval[q] & 0xFFFFFFFF) as usize].name));
                    }
                }
                ch.sites.push(
                    ColdArgSite {
                        hash: h,
                        unit: cy.unit,
                        own: cy.own,
                        callee: callee,
                        caller: cs,
                        body: bi as u32,
                        inst: i,
                        cmask: cmask,
                        nargs: sig_np as u8,
                        ret: ret,
                        cty: cty,
                        ckind: ckind,
                        cval: cval,
                        psig: psig,
                    },
                );
            }
        }
    }
}

/// Share one `SL_LOCAL` cold wrapper when `>= 3` `BLOCK_RARE` direct calls in a piece pass the same `>= 2` constants.
pub(package) fn outline_cold_args(pk: &mut Package) {
    outline_cold_args_jobs(pk, 1);
}

/// Parallel scan variant of [`outline_cold_args`] scanning candidate sites across `jobs` workers before deterministic wrapper creation.
pub(package) fn outline_cold_args_jobs(pk: &mut Package, jobs: u32) {
    if pk.bodies.len() == 0 {
        return;
    }
    let owner = pk.body_owners();
    outline_cold_args_jobs_with_owners(pk, jobs, &owner);
}

/// Variant of [`outline_cold_args_jobs`] reusing a precomputed `pk.body_owners()` map.
pub(package) fn outline_cold_args_jobs_with_owners(pk: &mut Package, jobs: u32, owner: &Vector<u32>) {
    let nb = pk.bodies.len();
    if nb == 0 {
        return;
    }
    let nc = (nb + CS_CHUNK - 1) / CS_CHUNK;
    let mut chunks = Vector::<OcArgChunk>::with_capacity(nc);
    for c in 0..nc {
        let lo = c * CS_CHUNK;
        let hi = (lo + CS_CHUNK).min(nb);
        chunks.push(OcArgChunk { lo: lo, hi: hi, sites: Vector::<ColdArgSite>::new() });
    }
    let mut cx = OcArgCtx { pk: pk, owner: owner, chunks: chunks.as_mut_ptr() };
    par::chunks(nc, jobs, oc_arg_scan_chunk, &mut cx);
    let mut total_sites: usize = 0;
    for c in 0..nc {
        total_sites += chunks[c].sites.len();
    }
    if total_sites < 3 {
        return;
    }
    let mut sites = Vector::<ColdArgSite>::with_capacity(total_sites);
    for c in 0..nc {
        sites.extend_copy(&chunks[c].sites);
    }
    sites.sort_by(
        |a: &ColdArgSite, b: &ColdArgSite| {
            if a.unit != b.unit {
                return a.unit.cmp(&b.unit);
            }
            if a.own != b.own {
                return (a.own as u8).cmp(&(b.own as u8));
            }
            if a.hash != b.hash {
                return a.hash.cmp(&b.hash);
            }
            if a.callee != b.callee {
                let ca = pk.spell(pk.syms[a.callee as usize].name);
                let cb = pk.spell(pk.syms[b.callee as usize].name);
                let c = ca.cmp(&cb);
                if c != 0 {
                    return c;
                }
            }
            if a.caller != b.caller {
                let oa = pk.spell(pk.syms[a.caller as usize].name);
                let ob = pk.spell(pk.syms[b.caller as usize].name);
                let c = oa.cmp(&ob);
                if c != 0 {
                    return c;
                }
            }
            if a.body != b.body {
                return a.body.cmp(&b.body);
            }
            return a.inst.cmp(&b.inst);
        },
    );
    // Phase 2: Group identical `(unit, own, hash, key)` sites (`>= 3`) and emit shared cold wrappers.
    let mut done = Vector::<bool>::new();
    fill(&mut done, sites.len(), false);
    let mut added = Vector::<Body>::new();
    let mut grp = Vector::<usize>::new();
    let mut wps = Vector::<u32>::new();
    let mut wptys = Vector::<u8>::new();
    let mut cargs = Vector::<Value>::with_capacity(8);
    let mut cps = Vector::<u32>::with_capacity(8);
    let mut nargs = Vector::<Value>::with_capacity(8);
    let base_nb = pk.bodies.len();
    let mut gs: usize = 0;
    while gs < sites.len() {
        let u0 = sites[gs].unit;
        let o0 = sites[gs].own;
        let h = sites[gs].hash;
        let mut ge = gs + 1;
        while ge < sites.len() && sites[ge].unit == u0 && sites[ge].own == o0 && sites[ge].hash == h {
            ge += 1;
        }
        if ge - gs >= 3 {
            for si in gs..ge {
                if done[si] {
                    continue;
                }
                let rep = sites[si];
                grp.truncate(0);
                grp.push(si);
                for sj in si + 1..ge {
                    if !done[sj] && same_cold_arg_key(&rep, &sites[sj]) {
                        grp.push(sj);
                    }
                }
                if grp.len() < 3 {
                    continue;
                }
                for gi in 0..grp.len() {
                    done[grp[gi]] = true;
                }
                let base_name = format("{}.ca.{:016x}", pk.spell(pk.syms[rep.caller as usize].name), rep.hash);
                let mut wname = base_name.clone();
                let mut dup: u32 = 1;
                while pk.find_symbol(&wname) != NONE {
                    wname = format("{}.{}", base_name.as_str(), dup);
                    dup += 1;
                }
                let ws = pk.add_symbol(&wname, SK_FUNC, SL_LOCAL);
                let mut wb = Body::empty();
                wb.lines.push(Loc { file: 0, line: 0, col: 0 });
                wb.cpu = pk.cpu;
                wps.truncate(0);
                wptys.truncate(0);
                for q in 0..rep.nargs as usize {
                    if rep.ckind[q] == 0 {
                        wps.push(rep.psig[q]);
                        wptys.push((rep.psig[q] & 0xFF) as u8);
                    }
                }
                let wsig = wb.signature(&wps, wps.len() as u32, false, rep.ret);
                wb.sig = wsig;
                let b0 = wb.add_block(&wptys);
                wb.begin(b0);
                cargs.truncate(0);
                cps.truncate(0);
                let mut vpi: u32 = 0;
                for q in 0..rep.nargs as usize {
                    cps.push(rep.psig[q]);
                    if rep.ckind[q] == 0 {
                        cargs.push(VPARAM | vpi);
                        vpi += 1;
                    } else if rep.ckind[q] == 1 {
                        let cv = wb.emit(iconst(rep.cty[q], rep.cval[q]), 0);
                        cargs.push(cv);
                    } else {
                        let ls = wb.ref_sym(rep.cval[q] as u32);
                        let off = (rep.cval[q] >> 32) as u32;
                        let cv = wb.emit(Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: ls, b: off, c: VNONE }, 0);
                        cargs.push(cv);
                    }
                }
                let csig = wb.signature(&cps, cps.len() as u32, false, rep.ret);
                let cpool = wb.pool_list(&cargs);
                let csym = wb.ref_sym(rep.callee);
                let rty = (rep.ret & 0xFF) as u8;
                let call_v = wb.emit(
                    Inst { op: O_CALL, ty: rty, aux: cargs.len() as u16, a: csym, b: csig, c: cpool },
                    0,
                );
                let _ = wb.emit(
                    Inst {
                        op: O_RET,
                        ty: T_NONE,
                        aux: 0,
                        a: ast::pick(rty == T_NONE, VNONE, call_v),
                        b: VNONE,
                        c: VNONE,
                    },
                    0,
                );
                pk.syms.index_mut(ws as usize).def = (base_nb + added.len()) as u32;
                added.push(wb.take_compact());
                let z = pk.syms.index_mut(ws as usize);
                z.unit = rep.unit;
                z.own = rep.own;
                z.cold = true;
                z.noinline = true;
                z.internal = true;
                z.rare_callee = true;
                for gi in 0..grp.len() {
                    let st = sites[grp[gi]];
                    let cb = pk.bodies.index_mut(st.body as usize);
                    let ct = cb.insts[st.inst as usize];
                    nargs.truncate(0);
                    for q in 0..st.nargs as usize {
                        if st.ckind[q] == 0 {
                            nargs.push(cb.pool[(ct.c + q as u32) as usize]);
                        }
                    }
                    let nsig = cb.signature(&wps, wps.len() as u32, false, st.ret);
                    let npool = cb.pool_list(&nargs);
                    let nsym = cb.ref_sym(ws);
                    let u = cb.insts.index_mut(st.inst as usize);
                    u.a = nsym;
                    u.aux = nargs.len() as u16;
                    u.b = nsig;
                    u.c = npool;
                }
            }
        }
        gs = ge;
    }
    if added.len() != 0 {
        pk.bodies.reserve_exact(added.len());
        added.reverse();
        while let Some(wb) = added.pop() {
            pk.bodies.push(wb);
        }
    }
}
