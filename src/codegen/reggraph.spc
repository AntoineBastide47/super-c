// Top-down interprocedural call-register graph (`reggraph::compute`):
// Computes lightweight per-function register pressure across calls in parallel, then propagates
// caller pressure top-down across reverse piece/module SCC order to produce a per-callee soft
// `avoid_mask: u64` (`Package.ipra_avoid`). Leaf and low-pressure callees pick caller-saved
// registers outside `avoid_mask` first, keeping hot callers' values live across calls via
// bottom-up IPRA without forcing extra spills or callee-saved registers.
import lir::ir as *;
import lir::verify as lver;
import codegen::place as pl;
import utils::par as par;

struct CallEdge {
    callee: u32,
    w: u16,
}

extend CallEdge as Copy {}

struct ScanCtx {
    pk: *const Package,
    own_gp: *mut u16,
    own_fp: *mut u16,
    cross_gp: *mut u16,
    cross_fp: *mut u16,
    has_calls: *mut bool,
    edges: *mut Vector<CallEdge>,
    nchunks: usize,
}

unsafe extend ScanCtx as Send {}
unsafe extend ScanCtx as Sync {}

// Take the lowest `k` set bits of `mask`.
pub(package) const fn low_bits(mut mask: u64, k: u32) u64 {
    let mut out: u64 = 0;
    for _ in 0..k {
        if mask == 0 {
            break;
        }
        let b = mask & ~mask + 1;
        out |= b;
        mask &= ~b;
    }
    return out;
}

// Lightweight O(ni) pressure and call-edge scan for one function body `b`.
fn scan_body(
    b: &Body,
    out_edges: &mut Vector<CallEdge>,
    in_loop: &mut Vector<bool>,
    blk_of: &mut Vector<u32>,
    first_c: &mut Vector<u32>,
    last_c: &mut Vector<u32>,
    def_i: &mut Vector<u32>,
    last_i: &mut Vector<u32>,
    uses: &mut Vector<Value>,
) (u16, u16, u16, u16, bool) {
    let nb = b.blocks.len();
    let ni = b.insts.len();
    let nv = ni + b.params.len();
    out_edges.truncate(0);
    if nb == 0 || ni == 0 {
        return (0, 0, 0, 0, false);
    }
    in_loop.truncate(0);
    in_loop.resize_default(nb);
    first_c.truncate(0);
    last_c.truncate(0);
    first_c.reserve(nb);
    last_c.reserve(nb);
    blk_of.truncate(0);
    blk_of.resize_default(ni);
    let mut any_call = false;
    let mut g_first_c = NONE;
    let mut g_last_c: u32 = 0;
    for k in 0..nb {
        let bk = b.blocks[k];
        let mut fc = NONE;
        let mut lc: u32 = 0;
        for i in bk.start..bk.start + bk.len {
            blk_of.set(i as usize, k as u32);
            let op = b.insts[i as usize].op;
            if op == O_CALL || op == O_CALLIND {
                any_call = true;
                if fc == NONE {
                    fc = i;
                }
                lc = i;
                if g_first_c == NONE {
                    g_first_c = i;
                }
                g_last_c = i;
            }
        }
        first_c.push(fc);
        last_c.push(lc);
        if bk.len != 0 {
            let term = b.insts[(bk.start + bk.len - 1) as usize];
            let ne = edge_count(term);
            for e in 0..ne {
                let tk = b.edge_target(edge_of(b, term, e)) as usize;
                if tk <= k && tk < nb {
                    for j in tk..k + 1 {
                        in_loop.set(j, true);
                    }
                }
            }
        }
    }
    def_i.truncate(0);
    last_i.truncate(0);
    def_i.reserve(nv);
    last_i.reserve(nv);
    let mut own_gp: u32 = 0;
    let mut own_fp: u32 = 0;
    for i in 0..ni {
        let t = b.insts[i];
        def_i.push(i as u32);
        last_i.push(0);
        if t.ty != T_NONE && !pl::in_mem(t.ty) && t.op != O_ICONST && t.op != O_FCONST && t.op != O_SYMADDR && t.op != O_SLOTADDR {
            if is_float(t.ty) {
                own_fp += 1;
            } else {
                own_gp += 1;
            }
        }
    }
    for k in 0..nb {
        let bk = b.blocks[k];
        for j in 0..bk.param_len as u32 {
            def_i.push(bk.start);
            last_i.push(0);
            let pty = b.params[(bk.param_start + j) as usize];
            if pty != T_NONE && !pl::in_mem(pty) {
                if is_float(pty) {
                    own_fp += 1;
                } else {
                    own_gp += 1;
                }
            }
        }
    }
    if !any_call {
        return (own_gp.min(255) as u16, own_fp.min(255) as u16, 0, 0, false);
    }
    for i in 0..ni {
        let t = b.insts[i];
        let k = blk_of[i] as usize;
        if t.op == O_CALL && t.a as usize < b.syms.len() {
            let rare = (b.blocks[k].flags & BLOCK_RARE) != 0;
            if !rare {
                let w: u16 = if in_loop[k] {
                    8
                } else {
                    2
                };
                let cs = b.syms[t.a as usize];
                let mut found = false;
                for q in 0..out_edges.len() {
                    if out_edges[q].callee == cs {
                        let nw = out_edges[q].w + w;
                        out_edges.index_mut(q).w = nw.min(64);
                        found = true;
                        break;
                    }
                }
                if !found && out_edges.len() < 32 {
                    out_edges.push(CallEdge { callee: cs, w: w });
                }
            }
        }
        uses.truncate(0);
        lver::uses(b, t, uses);
        for q in 0..uses.len() {
            let v = uses[q];
            if v == VNONE || (v & VFLAG) != 0 {
                continue;
            }
            let x = if (v & VPARAM) != 0 {
                ni + (v & ~VPARAM) as usize
            } else {
                v as usize
            };
            if x < nv {
                let ui = i as u32;
                if ui > last_i[x] {
                    last_i.set(x, ui);
                }
            }
        }
        // Edge arguments on terminators keep values live at the block's end.
        if i + 1 == (b.blocks[k].start + b.blocks[k].len) as usize {
            let ne = edge_count(t);
            for e in 0..ne {
                let ed = edge_of(b, t, e);
                for j in 0..b.edge_nargs(ed) {
                    let v = b.edge_arg(ed, j);
                    if v == VNONE || (v & VFLAG) != 0 {
                        continue;
                    }
                    let x = if (v & VPARAM) != 0 {
                        ni + (v & ~VPARAM) as usize
                    } else {
                        v as usize
                    };
                    if x < nv {
                        let ui = i as u32;
                        if ui > last_i[x] {
                            last_i.set(x, ui);
                        }
                    }
                }
            }
        }
    }
    // Count non-rematerializable values that span across at least one call.
    let mut cross_gp: u32 = 0;
    let mut cross_fp: u32 = 0;
    for x in 0..nv {
        let di = def_i[x];
        let li = last_i[x];
        if li <= di || li <= g_first_c || di >= g_last_c {
            continue;
        }
        let ty = if x < ni {
            let t = b.insts[x];
            if t.op == O_ICONST || t.op == O_FCONST || t.op == O_SYMADDR || t.op == O_SLOTADDR {
                T_NONE
            } else {
                t.ty
            }
        } else {
            b.params[x - ni]
        };
        if ty == T_NONE || pl::in_mem(ty) {
            continue;
        }
        // Check whether a call lies strictly between `di` and `li` (fast block check).
        let db = blk_of[di as usize] as usize;
        let lb = blk_of[li as usize] as usize;
        let mut crosses = false;
        if db == lb {
            let fc = first_c[db];
            let lc = last_c[db];
            crosses = fc != NONE && (fc > di && fc < li || lc > di && lc < li);
        } else {
            for kb in db..lb + 1 {
                let fc = first_c[kb];
                if fc == NONE {
                    continue;
                }
                let lc = last_c[kb];
                if kb == db {
                    if lc > di {
                        crosses = true;
                        break;
                    }
                } else if kb == lb {
                    if fc < li {
                        crosses = true;
                        break;
                    }
                } else {
                    crosses = true;
                    break;
                }
            }
        }
        if crosses {
            if is_float(ty) {
                cross_fp += 1;
            } else {
                cross_gp += 1;
            }
        }
    }
    return (own_gp.min(255) as u16, own_fp.min(255) as u16, cross_gp.min(64) as u16, cross_fp.min(64) as u16, true);
}

fn scan_chunk(raw: *mut void, cid: usize) {
    let ctx = unsafe &*(raw as *const ScanCtx);
    let pk = unsafe &*ctx.pk;
    let ns = pk.syms.len();
    let nc = ctx.nchunks;
    let lo = ns * cid / nc;
    let hi = ns * (cid + 1) / nc;
    let mut in_loop = Vector::<bool>::new();
    let mut blk_of = Vector::<u32>::new();
    let mut first_c = Vector::<u32>::new();
    let mut last_c = Vector::<u32>::new();
    let mut def_i = Vector::<u32>::new();
    let mut last_i = Vector::<u32>::new();
    let mut uses = Vector::<Value>::new();
    for s in lo..hi {
        let y = pk.syms[s];
        if y.kind != SK_FUNC || y.def == NONE || pk.ipra_owner[s] == NONE {
            continue;
        }
        let b = &pk.bodies[y.def as usize];
        let ed = unsafe &mut *(ctx.edges + s);
        let (og, of, cg, cf, hc) = scan_body(
            b,
            ed,
            &mut in_loop,
            &mut blk_of,
            &mut first_c,
            &mut last_c,
            &mut def_i,
            &mut last_i,
            &mut uses,
        );
        unsafe *(ctx.own_gp + s) = og;
        unsafe *(ctx.own_fp + s) = of;
        unsafe *(ctx.cross_gp + s) = cg;
        unsafe *(ctx.cross_fp + s) = cf;
        unsafe *(ctx.has_calls + s) = hc;
    }
}

/// Compute per-symbol soft register avoidance masks (`pk.ipra_avoid`) by scanning function
/// pressure in parallel and propagating hot caller demand top-down across reverse SCC order.
/// `gp_pool` and `fp_pool`: caller-saved register pools eligible for top-down avoidance.
/// `min_free_gp`: minimum registers of `gp_pool` left un-avoided so callees keep a free scratch tier.
/// `share_piece`: per-piece flag; shared cross-project `std` pieces never receive caller-dependent masks.
pub(package) fn compute(
    pk: &mut Package,
    gp_pool: u64,
    fp_pool: u64,
    min_free_gp: u32,
    share_piece: &Vector<bool>,
    jobs: u32,
) {
    let ns = pk.syms.len();
    pk.ipra_avoid.truncate(0);
    pk.ipra_avoid.resize_default(ns);
    if ns == 0 || gp_pool == 0 && fp_pool == 0 || pk.ipra_scc.len() == 0 || pk.ipra_owner.len() != ns {
        return;
    }
    let mut own_gp = Vector::<u16>::with_capacity(ns);
    own_gp.resize_default(ns);
    let mut own_fp = Vector::<u16>::with_capacity(ns);
    own_fp.resize_default(ns);
    let mut cross_gp = Vector::<u16>::with_capacity(ns);
    cross_gp.resize_default(ns);
    let mut cross_fp = Vector::<u16>::with_capacity(ns);
    cross_fp.resize_default(ns);
    let mut has_calls = Vector::<bool>::with_capacity(ns);
    has_calls.resize_default(ns);
    let mut edges = Vector::<Vector<CallEdge>>::with_capacity(ns);
    for _ in 0..ns {
        edges.push(Vector::<CallEdge>::new());
    }
    let nchunks = (jobs.max(1) as usize * 4).min(ns).max(1);
    let mut ctx = ScanCtx {
        pk: pk,
        own_gp: own_gp.as_mut_ptr(),
        own_fp: own_fp.as_mut_ptr(),
        cross_gp: cross_gp.as_mut_ptr(),
        cross_fp: cross_fp.as_mut_ptr(),
        has_calls: has_calls.as_mut_ptr(),
        edges: edges.as_mut_ptr(),
        nchunks: nchunks,
    };
    par::chunks(nchunks, jobs, scan_chunk, (&mut ctx) as *mut ScanCtx);

    // Order all defined functions in descending `(scc, sym_id)` order (top-down: callers before callees).
    let nmods = pk.ipra_scc[pk.ipra_scc.len() - 1] as usize;
    let mut ord = Vector::<u64>::new();
    for s in 0..ns {
        let y = pk.syms[s];
        if y.kind != SK_FUNC || y.def == NONE || pk.ipra_owner[s] == NONE {
            continue;
        }
        let ow = pk.ipra_owner[s];
        let sc = if ow != NONE && nmods + ow as usize + 1 < pk.ipra_scc.len() {
            pk.ipra_scc[nmods + ow as usize]
        } else if y.unit != NONE && y.unit as usize < nmods {
            pk.ipra_scc[y.unit as usize]
        } else {
            0u32
        };
        // Sort ascending by `(~sc << 32) | s` => descending SCC, ascending SymId (deterministic).
        ord.push((~sc) as u64 << 32 | s as u64);
    }
    ord.sort();

    let mut want_gp = Vector::<u32>::with_capacity(ns);
    want_gp.resize_default(ns);
    let mut want_fp = Vector::<u32>::with_capacity(ns);
    want_fp.resize_default(ns);
    for idx in 0..ord.len() {
        let s = (ord[idx] & 0xFFFFFFFF) as usize;
        let es = &edges[s];
        if es.len() == 0 {
            continue;
        }
        let eff_gp = (cross_gp[s] as u32).max(want_gp[s]);
        let eff_fp = (cross_fp[s] as u32).max(want_fp[s]);
        if eff_gp == 0 && eff_fp == 0 {
            continue;
        }
        let s_own = pk.syms[s].own;
        let s_unit = pk.syms[s].unit;
        for q in 0..es.len() {
            let e = es[q];
            let cs = e.callee as usize;
            if cs >= ns || cs == s || !pk.syms[cs].pkg_internal || pk.syms[cs].def == NONE {
                continue;
            }
            if s_own && (!pk.syms[cs].own || pk.syms[cs].unit != s_unit) {
                continue;
            }
            let ow = pk.ipra_owner[cs];
            if ow == NONE || ow as usize >= share_piece.len() || share_piece[ow as usize] {
                continue;
            }
            // Hot loop call sites propagate full demand; non-loop warm sites propagate half.
            let pg = if e.w >= 8 {
                eff_gp
            } else {
                (eff_gp + 1) / 2
            };
            let pf = if e.w >= 8 {
                eff_fp
            } else {
                (eff_fp + 1) / 2
            };
            if pg > want_gp[cs] {
                want_gp.set(cs, pg);
            }
            if pf > want_fp[cs] {
                want_fp.set(cs, pf);
            }
        }
    }

    let gp_total = gp_pool.count_ones() as u32;
    let fp_total = fp_pool.count_ones() as u32;
    let gp_cap = if gp_total > min_free_gp {
        gp_total - min_free_gp
    } else {
        0u32
    };
    let fp_cap = if fp_total > 1 {
        fp_total - 1
    } else {
        fp_total
    };
    for s in 0..ns {
        if !pk.syms[s].pkg_internal || pk.syms[s].def == NONE {
            continue;
        }
        let ow = pk.ipra_owner[s];
        if ow == NONE || ow as usize >= share_piece.len() || share_piece[ow as usize] {
            continue;
        }
        let wg = want_gp[s];
        let wf = want_fp[s];
        if wg == 0 && wf == 0 {
            continue;
        }
        let mut mask: u64 = 0;
        if wg != 0 && gp_cap != 0 {
            // Focus on leaf and compact callees where avoiding registers leaves them genuinely untouched.
            let og = own_gp[s] as u32;
            if !has_calls[s] || og <= gp_total * 2 {
                let kg = wg.min(gp_cap);
                mask |= low_bits(gp_pool, kg);
            }
        }
        if wf != 0 && fp_cap != 0 {
            let of = own_fp[s] as u32;
            if !has_calls[s] || of <= fp_total * 2 {
                let kf = wf.min(fp_cap);
                mask |= low_bits(fp_pool, kf);
            }
        }
        pk.ipra_avoid.set(s, mask);
    }
}
