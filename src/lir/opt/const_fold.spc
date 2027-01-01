// LIR package-level constant-slot, loop, print-buffer, and string-builder folding.
import lir::opt::core as *;
import lir::opt::dce_dedup as *;
import lir::opt::analysis as *;
import lir::opt::walk_ifconv as *;
import lir::opt::mem_hoist as *;
import lir::opt::simplify as *;
import lir::opt::pkg_fx as *;
import lir::opt::pkg_xform as *;
import lir::ir as *;
import ir::core as core;
import lir::eval as le;
import lir::verify as lv;
import std::float as fl;
import utils::par as par;
import lir::switches as sws;
import ast::ast as ast;

pub(package) fn symbol_tables(pk: &mut Package, pre: &mut Vector<Option<Box<Body>>>) {
    let held = pk.held_bodies();
    let owner = pk.body_owners();
    let ptr = pk.ptr_bytes;
    let mut st = sws::SymTable::new();
    let mut o = Opt::new();
    for j in 0..held {
        if owner[j] == NONE {
            continue;
        }
        let mut took = false;
        let nb = pk.bodies[j].blocks.len();
        for k in 0..nb {
            let b = &pk.bodies[j];
            let bk = b.blocks[k];
            if bk.len == 0 {
                continue;
            }
            let t = b.insts[(bk.start + bk.len - 1) as usize];
            if t.op != O_SWITCH || !is_int(b.type_of(t.a)) || b.type_of(t.a) == T_I128 || !sws::symbol_table(
                b,
                t,
                type_bits(b.type_of(t.a), ptr),
                &mut st,
            ) {
                continue;
            }
            let o = pk.syms[owner[j] as usize];
            let name = format("{}.tab{}", pk.spell(o.name), k);
            let d = pk.add_symbol(&name, SK_DATA, SL_LOCAL);
            if d == NONE {
                continue;
            }
            pk.syms.index_mut(d as usize).unit = o.unit;
            pk.syms.index_mut(d as usize).own = o.own;
            let mut rs = Vector::<Reloc>::with_capacity(st.syms.len());
            for x in 0..st.syms.len() {
                rs.push(Reloc { offset: x as u32 * ptr, sym: st.syms[x], addend: st.adds[x] });
            }
            let none: []u8 = [];
            if !pk.add_data(d, st.span * ptr, ptr.trailing_zeros() as u8, true, none, rs[0..rs.len()]) {
                continue;
            }
            if !took && pre.at(j).is_none() {
                pre.set(j, Some(Box::new(pk.bodies[j].compact())));
            }
            sws::use_symbol_table(pk.bodies.index_mut(j), k as u32, &st, d, ptr);
            took = true;
        }
        if took {
            let mut b = replace(pk.bodies.index_mut(j), Body::empty());
            o.forget();
            o.unit = pk.syms[owner[j] as usize].unit;
            let _ = o.run(pk, &mut b, true);
            let _ = ret_edges(&mut b, &mut o.mark, &mut o.edges);
            o.estimate(pk, &mut b);
            pk.bodies[j] = b;
        }
    }
}

// Parallel chunk context for scanning bodies eligible for `Opt::zero_fills`.
struct ZfCtx {
    pk: *const Package,
    owner: *const u32,
    cand: *mut bool,
    held: usize,
}

fn zf_chunk(raw: *mut void, c: usize) {
    // Safety: `raw` outlives `par::chunks`, `pk`/`owner` are read-only, and chunk `c` writes disjoint indices `lo..hi` of `cand`.
    let cx = unsafe &*(raw as *const ZfCtx);
    let pk = unsafe &*cx.pk;
    let lo = c * CS_CHUNK;
    let hi = (lo + CS_CHUNK).min(cx.held);
    let mut zrun = Vector::<(u32, i64, i64, bool)>::new();
    let mut zsort = Vector::<u64>::new();
    let mut zfill = Vector::<(i64, i64, u32)>::new();
    for j in lo..hi {
        if unsafe *(cx.owner + j) != NONE && has_zero_fill(pk, &pk.bodies[j], &mut zrun, &mut zsort, &mut zfill) {
            unsafe *(cx.cand + j) = true;
        }
    }
}

/// Apply `Opt::zero_fills` across eligible bodies, saving pre-transform inlineable forms in `pre`; must run after `const_slots`.
pub(package) fn zero_fill_bodies(pk: &mut Package, pre: &mut Vector<Option<Box<Body>>>, o: &mut Opt, jobs: u32) {
    let held = pk.held_bodies();
    let owner = pk.body_owners();
    let mut cand = Vector::<bool>::new();
    fill(&mut cand, held, false);
    if held != 0 {
        let nc = (held + CS_CHUNK - 1) / CS_CHUNK;
        let mut cx = ZfCtx { pk: pk, owner: owner.as_ptr(), cand: cand.as_mut_ptr(), held: held };
        par::chunks(nc, jobs, zf_chunk, &mut cx);
    }
    o.has_csum.truncate(0);
    o.csums.truncate(0);
    for j in 0..held {
        if !cand[j] {
            continue;
        }
        if pre.at(j).is_none() {
            pre.set(j, Some(Box::new(pk.bodies[j].compact())));
        }
        let mut b = replace(pk.bodies.index_mut(j), Body::empty());
        o.forget();
        o.unit = pk.syms[owner[j] as usize].unit;
        let _ = o.zero_fills(pk, &mut b);
        o.estimate(pk, &mut b);
        pk.bodies[j] = b;
    }
}

pub(module) const CONST_SLOT_BYTES: u32 = 4096;
pub(module) const OFF_VAR: u64 = 0xFFFFFFFFFFFFFFFE;

fn ecl_has_backedge(b: &Body) bool {
    let nb = b.blocks.len();
    if nb < 2 {
        return false;
    }
    let mut es = Vector::<u32>::new();
    for k in 0..nb as u32 {
        let bk = b.blocks[k as usize];
        if bk.len == 0 {
            continue;
        }
        let t = b.insts[(bk.start + bk.len - 1) as usize];
        b.succ_edges(t, &mut es);
        for q in 0..es.len() {
            if b.edge_target(es[q]) <= k {
                return true;
            }
        }
    }
    return false;
}

const fn ecl_loop_op_ok(pk: &Package, b: &Body, t: Inst) bool {
    let op = t.op;
    if op == O_CALL || op == O_CALLIND || op == O_ASM || op >= O_ALOAD && op <= O_FENCE || op == O_SYS || op == O_VASTART || op == O_VAARG || op == O_VAEND || op == O_PANIC || op == O_RET || op == O_UNREACHABLE || op == O_SECRET || op == O_PUBLIC || op == O_RETADDR {
        return false;
    }
    if (op == O_LOAD || op == O_STORE || op == O_MEMCPY || op == O_MEMSET) && (t.aux & MEM_VOLATILE) != 0 {
        return false;
    }
    if op == O_SYMADDR {
        let sym = b.syms[t.a as usize];
        if sym as usize >= pk.syms.len() {
            return false;
        }
        let sy = pk.syms[sym as usize];
        if sy.kind != SK_DATA || sy.def == NONE || !pk.data[sy.def as usize].readonly {
            return false;
        }
    }
    return true;
}

fn ecl_const_bytes(b: &Body, v: Value, ptr: u32, out: &mut Vector<u8>) bool {
    out.truncate(0);
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || v as usize >= b.insts.len() {
        return false;
    }
    let t = b.insts[v as usize];
    let n = type_bytes(t.ty, ptr) as usize;
    if n == 0 {
        return false;
    }
    if t.op == O_ICONST || t.op == O_FCONST {
        let w = t.b as u64 << 32 | t.a as u64;
        for j in 0..n {
            out.push((w >> (j * 8) as u64 & 0xFF) as u8);
        }
        return true;
    }
    if t.op == O_WCONST {
        for j in 0..n {
            let wi = j / 8;
            let w = if wi < t.b as usize {
                b.words[t.a as usize + wi]
            } else {
                0u64
            };
            out.push((w >> (j % 8 * 8) as u64 & 0xFF) as u8);
        }
        return true;
    }
    return false;
}

fn ecl_ext_ok(pk: &Package, b: &Body, v: Value, track_slot: &mut Vector<bool>, depth: u32) bool {
    if depth > 4 || v == VNONE || (v & (VPARAM | VFLAG)) != 0 || v as usize >= b.insts.len() {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_ICONST || t.op == O_FCONST || t.op == O_WCONST {
        return true;
    }
    if t.op == O_SLOTADDR {
        let s = t.a as usize;
        if s >= b.slots.len() || b.slots[s].size > CONST_SLOT_BYTES {
            return false;
        }
        track_slot[s] = true;
        return true;
    }
    if t.op == O_SYMADDR {
        let sym = b.syms[t.a as usize];
        if sym as usize >= pk.syms.len() {
            return false;
        }
        let sy = pk.syms[sym as usize];
        return sy.kind == SK_DATA && sy.def != NONE && pk.data[sy.def as usize].readonly;
    }
    if t.op == O_PTRADD {
        if t.b != VNONE && int_bits(b, t.b).is_none() {
            return false;
        }
        return ecl_ext_ok(pk, b, t.a, track_slot, depth + 1);
    }
    return false;
}

fn ecl_eval_ext_ptr(ev: &mut le::Eval, pk: &Package, b: &Body, v: Value, ptr: u32, out: &mut u64, depth: u32) bool {
    if depth > 4 || v == VNONE || (v & (VPARAM | VFLAG)) != 0 || v as usize >= b.insts.len() {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_SLOTADDR {
        *out = ev.region_slot_ptr(t.a);
        return true;
    }
    if t.op == O_SYMADDR {
        let p = ev.region_sym_ptr(pk, b.syms[t.a as usize], t.b as i32);
        if p == 0 {
            return false;
        }
        *out = p;
        return true;
    }
    if t.op == O_PTRADD {
        let mut p: u64 = 0;
        if !ecl_eval_ext_ptr(ev, pk, b, t.a, ptr, &mut p, depth + 1) {
            return false;
        }
        if t.b != VNONE {
            if let Some(ic) = int_bits(b, t.b) {
                let ix = le::sign_extend(ic, type_bits(b.type_of(t.b), ptr));
                p = p.wrapping_add((ix as u64).wrapping_mul(scale_of(t)));
            } else {
                return false;
            }
        }
        *out = p.wrapping_add(((t.c as i32) as i64) as u64);
        return true;
    }
    return false;
}

fn ecl_seed_ext(ev: &mut le::Eval, pk: &Package, bi: u32, b: &Body, v: Value, ptr: u32, wtmp: &mut Vector<u64>) bool {
    let t = b.insts[v as usize];
    wtmp.truncate(0);
    if t.op == O_ICONST || t.op == O_FCONST {
        wtmp.push(t.b as u64 << 32 | t.a as u64);
        ev.region_seed_val(pk, bi, v, wtmp[0..1]);
        return true;
    }
    if t.op == O_WCONST {
        for q in 0..t.b as usize {
            wtmp.push(b.words[t.a as usize + q]);
        }
        ev.region_seed_val(pk, bi, v, wtmp[0..wtmp.len()]);
        return true;
    }
    let mut p: u64 = 0;
    if ecl_eval_ext_ptr(ev, pk, b, v, ptr, &mut p, 0) {
        wtmp.push(p);
        ev.region_seed_val(pk, bi, v, wtmp[0..1]);
        return true;
    }
    return false;
}

const fn ecl_const_ty_ok(ty: u8) bool {
    return is_int(ty) || is_float(ty) || is_vec(ty) || ty == T_I128;
}

fn opt_apply_repl(b: &mut Body, repl: &Vector<Value>) {
    let nr = repl.len();
    let mut es = Vector::<u32>::new();
    for i in 0..b.insts.len() {
        if i < nr && repl[i] != VNONE {
            continue;
        }
        let mut t = b.insts[i];
        let m = lv::op_use_mask(t.op);
        let mut ch = false;
        if (m & lv::U_A) != 0 && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && t.a as usize < nr {
            let r = repl[t.a as usize];
            if r != VNONE && r != DROPPED {
                t.a = r;
                ch = true;
            }
        }
        if (m & lv::U_B) != 0 && t.b != VNONE && (t.b & (VPARAM | VFLAG)) == 0 && t.b as usize < nr {
            let r = repl[t.b as usize];
            if r != VNONE && r != DROPPED {
                t.b = r;
                ch = true;
            }
        }
        if (m & lv::U_C) != 0 && t.c != VNONE && (t.c & (VPARAM | VFLAG)) == 0 && t.c as usize < nr {
            let r = repl[t.c as usize];
            if r != VNONE && r != DROPPED {
                t.c = r;
                ch = true;
            }
        }
        if ch {
            b.insts[i] = t;
        }
        if (m & lv::U_POOL) != 0 {
            let (s, n) = if t.op == O_CALL || t.op == O_CALLIND {
                (t.c as usize, t.aux as usize)
            } else {
                (t.a as usize, t.b as usize)
            };
            for q in s..s + n {
                let v = b.pool[q];
                if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && v as usize < nr {
                    let r = repl[v as usize];
                    if r != VNONE && r != DROPPED {
                        b.pool[q] = r;
                    }
                }
            }
        }
        if t.op >= O_JMP && t.op <= O_SWITCH {
            b.succ_edges(t, &mut es);
            for q in 0..es.len() {
                let e = es[q] as usize;
                let na = b.pool[e + 1] as usize;
                for x in 0..na {
                    let v = b.pool[e + 2 + x];
                    if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && v as usize < nr {
                        let r = repl[v as usize];
                        if r != VNONE && r != DROPPED {
                            b.pool[e + 2 + x] = r;
                        }
                    }
                }
            }
        }
    }
}

fn ecl_emit_const(o: &mut Opt, b: &mut Body, k: u32, ty: u8, words: []u64) Value {
    if is_vec(ty) || ty == T_I128 {
        let w0 = b.words.len() as u32;
        for q in 0..words.len() {
            b.words.push(words[q]);
        }
        return o.at_end(b, k, Inst { op: O_WCONST, ty: ty, aux: 0, a: w0, b: words.len() as u32, c: VNONE });
    }
    let w = words[0];
    if is_float(ty) {
        return o.at_end(b, k, Inst { op: O_FCONST, ty: ty, aux: 0, a: w as u32, b: (w >> 32) as u32, c: VNONE });
    }
    return o.at_end(b, k, iconst(ty, w));
}

/// Constant-fold a `SIMD_IOTA` vector op into `O_WCONST` for integer or float lane types.
pub(module) fn fold_iota_wconst(b: &mut Body, i: u32) bool {
    let t = b.insts[i as usize];
    if t.op != O_VOP || !is_vec(t.ty) || t.b != 0 || t.c != VNONE || (t.aux & VOP_CODE) as u32 != core::OP_SIMD + core::SIMD_IOTA as u32 {
        return false;
    }
    let lt = lane_type(t.ty);
    let fl = is_float(lt);
    if !(fl && (lt == T_F32 || lt == T_F64) || is_int(lt) && lt != T_I128) {
        return false;
    }
    let lb = type_bits(lt, 8);
    let n = lanes(t.ty);
    let nw = (type_bytes(t.ty, 8) + 7) / 8;
    let w0 = b.words.len() as u32;
    b.words.resize_default(w0 as usize + nw as usize);
    let lm = if lb == 64 {
        ~0u64
    } else {
        (1u64 << lb as u64) - 1
    };
    for q in 0..n {
        let lv = if fl {
            if lt == T_F32 {
                fl::f32_bits(q as f32) as u64
            } else {
                fl::f64_bits(q as f64)
            }
        } else {
            q as u64 & lm
        };
        let bit = (q * lb) as u64;
        let at = (w0 as u64 + bit / 64) as usize;
        b.words[at] = b.words[at] | lv << bit % 64;
    }
    b.insts[i as usize] = Inst { op: O_WCONST, ty: t.ty, aux: 0, a: w0, b: nw, c: VNONE };
    return true;
}

struct EclDirtySpan {
    slot: u32,
    off: u32,
    bytes: Vector<u8>,
}

/// Evaluate finite pure natural loops (including nested loops mutating private stack slots with
/// known initial bytes) at compile time using `lir::eval`'s bounded region evaluator, replacing
/// each folded loop with constant stores and constant exit values.
pub(package) fn eval_const_loops(pk: &mut Package, pre: &mut Vector<Option<Box<Body>>>, o: &mut Opt) {
    let held = pk.held_bodies();
    let owner = pk.body_owners();
    let ptr = pk.ptr_bytes;
    let mut ev_opt = Option::<le::Eval>::None;
    let mut in_loop = Vector::<bool>::new();
    let mut blk_of_pc = Vector::<u32>::new();
    let mut exec_blk = Vector::<bool>::new();
    let mut track_slot = Vector::<bool>::new();
    let mut ext_seen = Vector::<bool>::new();
    let mut ext_vals = Vector::<Value>::new();
    let mut us = Vector::<Value>::new();
    let mut prefix = Vector::<u32>::new();
    let mut ptr_slot = Vector::<u32>::new();
    let mut ptr_off = Vector::<u64>::new();
    let mut slot_esc = Vector::<bool>::new();
    let mut cbytes = Vector::<u8>::new();
    let mut wtmp = Vector::<u64>::new();
    let mut es = Vector::<u32>::new();
    o.has_csum.truncate(0);
    o.csums.truncate(0);

    for j in 0..held {
        if owner[j] == NONE || pk.bodies[j].naked || pk.bodies[j].ct || !ecl_has_backedge(&pk.bodies[j]) {
            continue;
        }
        let ow = pk.syms[owner[j] as usize];
        let mut body_changed = false;
        let mut snap = Option::<Box<Body>>::None;
        for _round in 0..4 {
            let mut folded_one = false;
            let mut rw_pre: u32 = NONE;
            let mut rw_ein: u32 = NONE;
            let mut rw_exit: u32 = NONE;
            let mut rw_exit_words = Vector::<Vector<u64>>::new();
            let mut rw_live_v = Vector::<Value>::new();
            let mut rw_live_words = Vector::<Vector<u64>>::new();
            let mut rw_dirty = Vector::<EclDirtySpan>::new();

            {
                let b = &pk.bodies[j];
                if !ecl_has_backedge(b) {
                    break;
                }
                let nb = b.blocks.len();
                let ni = b.insts.len();
                let ns = b.slots.len();
                o.forget();
                o.unit = ow.unit;
                o.tables(pk, b, K_NEST);
                fill(&mut blk_of_pc, ni, NONE);
                for k in 0..nb as u32 {
                    let bk = b.blocks[k as usize];
                    for ii in bk.start..bk.start + bk.len {
                        blk_of_pc[ii as usize] = k;
                    }
                }

                for h in 1..nb as u32 {
                    if o.inner[h as usize] != h || o.lparent[h as usize] != NONE {
                        continue;
                    }
                    fill(&mut in_loop, nb, false);
                    for k in 0..nb as u32 {
                        if o.in_loop(h, k) {
                            in_loop[k as usize] = true;
                        }
                    }
                    // Require a unique entry edge `e_in` from outside `L` into `h`, and no outside
                    // entry into any non-header block of `L`.
                    let mut pre_blk: u32 = NONE;
                    let mut e_in: u32 = NONE;
                    let mut n_out_in: u32 = 0;
                    let mut pe = PredEdges::new(o, h);
                    while pe.next(o, b, h) {
                        if !in_loop[pe.pb as usize] {
                            n_out_in += 1;
                            pre_blk = pe.pb;
                            e_in = pe.ed;
                        }
                    }
                    if n_out_in != 1 || pre_blk == NONE {
                        continue;
                    }
                    let mut bad_entry = false;
                    for k in 0..nb as u32 {
                        if !in_loop[k as usize] || k == h {
                            continue;
                        }
                        let mut pe2 = PredEdges::new(o, k);
                        while pe2.next(o, b, k) {
                            if !in_loop[pe2.pb as usize] {
                                bad_entry = true;
                                break;
                            }
                        }
                        if bad_entry {
                            break;
                        }
                    }
                    if bad_entry {
                        continue;
                    }
                    // Require a unique straight-line dominating chain `b0 -> ... -> pre_blk`.
                    prefix.truncate(0);
                    let mut cur = pre_blk;
                    let mut chain_ok = true;
                    for _ in 0..64 {
                        prefix.push(cur);
                        if cur == 0 {
                            break;
                        }
                        let mut pcnt: u32 = 0;
                        let mut psrc: u32 = NONE;
                        let mut pe3 = PredEdges::new(o, cur);
                        while pe3.next(o, b, cur) {
                            pcnt += 1;
                            psrc = pe3.pb;
                        }
                        if pcnt != 1 || psrc == NONE || in_loop[psrc as usize] {
                            chain_ok = false;
                            break;
                        }
                        cur = psrc;
                    }
                    if !chain_ok || prefix[prefix.len() - 1] != 0 {
                        continue;
                    }
                    // Reverse `prefix` so it runs `b0 -> ... -> pre_blk`.
                    let mut pl: usize = 0;
                    let mut pr: usize = prefix.len() - 1;
                    while pl < pr {
                        let tmp = prefix[pl];
                        prefix[pl] = prefix[pr];
                        prefix[pr] = tmp;
                        pl += 1;
                        pr -= 1;
                    }

                    // Validate all instructions inside `L` and gather external operands & tracked slots.
                    fill(&mut track_slot, ns, false);
                    fill(&mut ext_seen, ni, false);
                    ext_vals.truncate(0);
                    let mut ops_ok = true;
                    for q in 0..b.edge_nargs(e_in) {
                        let v = b.edge_arg(e_in, q);
                        if (v & (VPARAM | VFLAG)) != 0 {
                            ops_ok = false;
                            break;
                        }
                        if !in_loop[blk_of_pc[v as usize] as usize] {
                            if !ecl_ext_ok(pk, b, v, &mut track_slot, 0) {
                                ops_ok = false;
                                break;
                            }
                            if !ext_seen[v as usize] {
                                ext_seen[v as usize] = true;
                                ext_vals.push(v);
                            }
                        }
                    }
                    if !ops_ok {
                        continue;
                    }
                    for k in 0..nb as u32 {
                        if !in_loop[k as usize] {
                            continue;
                        }
                        let bk = b.blocks[k as usize];
                        for ii in bk.start..bk.start + bk.len {
                            let t = b.insts[ii as usize];
                            if !ecl_loop_op_ok(pk, b, t) {
                                ops_ok = false;
                                break;
                            }
                            if t.op == O_SLOTADDR {
                                let s = t.a as usize;
                                if s >= ns || b.slots[s].size > CONST_SLOT_BYTES {
                                    ops_ok = false;
                                    break;
                                }
                                track_slot[s] = true;
                            }
                            lv::uses_edges(b, t, &mut us);
                            for q in 0..us.len() {
                                let v = us[q];
                                if v == VNONE {
                                    continue;
                                }
                                if (v & VPARAM) != 0 {
                                    let pb = o.pblock[(v & ~VPARAM) as usize];
                                    if pb == NONE || !in_loop[pb as usize] {
                                        ops_ok = false;
                                        break;
                                    }
                                    continue;
                                }
                                if (v & VFLAG) != 0 {
                                    let base_i = (v & ~VFLAG) as usize;
                                    if base_i >= ni || !in_loop[blk_of_pc[base_i] as usize] {
                                        ops_ok = false;
                                        break;
                                    }
                                    continue;
                                }
                                if !in_loop[blk_of_pc[v as usize] as usize] {
                                    if !ecl_ext_ok(pk, b, v, &mut track_slot, 0) {
                                        ops_ok = false;
                                        break;
                                    }
                                    if !ext_seen[v as usize] {
                                        ext_seen[v as usize] = true;
                                        ext_vals.push(v);
                                    }
                                }
                            }
                            if !ops_ok {
                                break;
                            }
                        }
                        if !ops_ok {
                            break;
                        }
                    }
                    if !ops_ok {
                        continue;
                    }
                    let mut total_slot_bytes: u64 = 0;
                    for s in 0..ns {
                        if track_slot[s] {
                            total_slot_bytes += b.slots[s].size;
                        }
                    }
                    if total_slot_bytes > CONST_SLOT_BYTES as u64 {
                        continue;
                    }

                    // Collect known initial bytes of tracked slots along `b0 -> ... -> pre_blk`.
                    let mut slot_bytes = Vector::<Vector<u8>>::new();
                    let mut slot_known = Vector::<Vector<bool>>::new();
                    slot_bytes.reserve(ns);
                    slot_known.reserve(ns);
                    for s in 0..ns {
                        if track_slot[s] {
                            let mut sb = Vector::<u8>::new();
                            let mut sk = Vector::<bool>::new();
                            sb.resize_default(b.slots[s].size as usize);
                            sk.resize_default(b.slots[s].size as usize);
                            slot_bytes.push(sb);
                            slot_known.push(sk);
                        } else {
                            slot_bytes.push(Vector::<u8>::new());
                            slot_known.push(Vector::<bool>::new());
                        }
                    }
                    fill(&mut ptr_slot, ni, NONE);
                    fill(&mut ptr_off, ni, OFF_VAR);
                    fill(&mut slot_esc, ns, false);

                    for pi in 0..prefix.len() {
                        let pk_blk = prefix[pi];
                        let bk = b.blocks[pk_blk as usize];
                        let end_i = if bk.len != 0 {
                            bk.start + bk.len - 1
                        } else {
                            bk.start
                        };
                        for ii in bk.start..end_i {
                            let t = b.insts[ii as usize];
                            if t.op == O_SLOTADDR {
                                ptr_slot[ii as usize] = t.a;
                                ptr_off[ii as usize] = 0;
                                continue;
                            }
                            if t.op == O_PTRADD {
                                if (t.a & (VPARAM | VFLAG)) == 0 && t.a as usize < ni && ptr_slot[t.a as usize] != NONE {
                                    let s = ptr_slot[t.a as usize];
                                    ptr_slot[ii as usize] = s;
                                    let base_off = ptr_off[t.a as usize];
                                    if base_off != OFF_VAR {
                                        let mut off = base_off as i64 + (t.c as i32) as i64;
                                        let mut ok_off = true;
                                        if t.b != VNONE {
                                            if let Some(ic) = int_bits(b, t.b) {
                                                let ix = le::sign_extend(ic, type_bits(b.type_of(t.b), ptr));
                                                off = off.wrapping_add(ix.wrapping_mul(scale_of(t)));
                                            } else {
                                                ok_off = false;
                                            }
                                        }
                                        if ok_off && off >= 0 {
                                            ptr_off[ii as usize] = off as u64;
                                        }
                                    }
                                }
                                continue;
                            }
                            if t.op == O_STORE {
                                if (t.b & (VPARAM | VFLAG)) == 0 && t.b as usize < ni && ptr_slot[t.b as usize] != NONE {
                                    slot_esc[ptr_slot[t.b as usize] as usize] = true;
                                }
                                let mut ds: u32 = NONE;
                                let mut doff: u64 = OFF_VAR;
                                if (t.a & (VPARAM | VFLAG)) == 0 && t.a as usize < ni && ptr_slot[t.a as usize] != NONE {
                                    ds = ptr_slot[t.a as usize];
                                    if ptr_off[t.a as usize] != OFF_VAR {
                                        let o2 = ptr_off[t.a as usize] as i64 + (t.c as i32) as i64;
                                        if o2 >= 0 {
                                            doff = o2 as u64;
                                        }
                                    }
                                }
                                if ds != NONE {
                                    if track_slot[ds as usize] {
                                        let n = type_bytes(b.type_of(t.b), ptr) as usize;
                                        let ssz = b.slots[ds as usize].size as usize;
                                        if (t.aux & MEM_VOLATILE) == 0 && doff != OFF_VAR && doff as usize + n <= ssz && ecl_const_bytes(
                                            b,
                                            t.b,
                                            ptr,
                                            &mut cbytes,
                                        ) {
                                            for q in 0..n {
                                                slot_bytes[ds as usize][doff as usize + q] = cbytes[q];
                                                slot_known[ds as usize][doff as usize + q] = true;
                                            }
                                        } else if doff != OFF_VAR && doff as usize + n <= ssz {
                                            for q in 0..n {
                                                slot_known[ds as usize][doff as usize + q] = false;
                                            }
                                        } else {
                                            for q in 0..ssz {
                                                slot_known[ds as usize][q] = false;
                                            }
                                        }
                                    }
                                } else {
                                    for s in 0..ns {
                                        if track_slot[s] && slot_esc[s] {
                                            for q in 0..b.slots[s].size as usize {
                                                slot_known[s][q] = false;
                                            }
                                        }
                                    }
                                }
                                continue;
                            }
                            if t.op == O_MEMSET {
                                let mut ds: u32 = NONE;
                                let mut doff: u64 = OFF_VAR;
                                if (t.a & (VPARAM | VFLAG)) == 0 && t.a as usize < ni && ptr_slot[t.a as usize] != NONE {
                                    ds = ptr_slot[t.a as usize];
                                    doff = ptr_off[t.a as usize];
                                }
                                if ds != NONE {
                                    if track_slot[ds as usize] {
                                        let ssz = b.slots[ds as usize].size as usize;
                                        let cb = int_bits(b, t.b);
                                        let cn = int_bits(b, t.c);
                                        if (t.aux & MEM_VOLATILE) == 0 && doff != OFF_VAR && cb.is_some() && cn.is_some() && doff as usize + cn.unwrap() as usize <= ssz {
                                            let bv = (cb.unwrap() & 0xFF) as u8;
                                            for q in 0..cn.unwrap() as usize {
                                                slot_bytes[ds as usize][doff as usize + q] = bv;
                                                slot_known[ds as usize][doff as usize + q] = true;
                                            }
                                        } else {
                                            for q in 0..ssz {
                                                slot_known[ds as usize][q] = false;
                                            }
                                        }
                                    }
                                } else {
                                    for s in 0..ns {
                                        if track_slot[s] && slot_esc[s] {
                                            for q in 0..b.slots[s].size as usize {
                                                slot_known[s][q] = false;
                                            }
                                        }
                                    }
                                }
                                continue;
                            }
                            if t.op == O_MEMCPY {
                                let mut ds: u32 = NONE;
                                let mut doff: u64 = OFF_VAR;
                                if (t.a & (VPARAM | VFLAG)) == 0 && t.a as usize < ni && ptr_slot[t.a as usize] != NONE {
                                    ds = ptr_slot[t.a as usize];
                                    doff = ptr_off[t.a as usize];
                                }
                                if ds != NONE {
                                    if track_slot[ds as usize] {
                                        let ssz = b.slots[ds as usize].size as usize;
                                        let cn = int_bits(b, t.c);
                                        let mut copied = false;
                                        if (t.aux & MEM_VOLATILE) == 0 && doff != OFF_VAR && cn.is_some() && doff as usize + cn.unwrap() as usize <= ssz && (t.b & (VPARAM | VFLAG)) == 0 && t.b as usize < ni {
                                            let st = b.insts[t.b as usize];
                                            let clen = cn.unwrap() as usize;
                                            if st.op == O_SYMADDR {
                                                let sym = b.syms[st.a as usize];
                                                if sym as usize < pk.syms.len() {
                                                    let sy = pk.syms[sym as usize];
                                                    if sy.kind == SK_DATA && sy.def != NONE && pk.data[sy.def as usize].readonly && pk.data[sy.def as usize].nrelocs == 0 {
                                                        let d = pk.data[sy.def as usize];
                                                        let so = (st.b as i32) as i64;
                                                        if so >= 0 && so as u64 + clen as u64 <= d.size {
                                                            for q in 0..clen {
                                                                let at = so as usize + q;
                                                                slot_bytes[ds as usize][doff as usize + q] = if at < d.nbytes as usize {
                                                                    pk.bytes[d.bytes as usize + at]
                                                                } else {
                                                                    0u8
                                                                };
                                                                slot_known[ds as usize][doff as usize + q] = true;
                                                            }
                                                            copied = true;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        if !copied {
                                            for q in 0..ssz {
                                                slot_known[ds as usize][q] = false;
                                            }
                                        }
                                    }
                                } else {
                                    for s in 0..ns {
                                        if track_slot[s] && slot_esc[s] {
                                            for q in 0..b.slots[s].size as usize {
                                                slot_known[s][q] = false;
                                            }
                                        }
                                    }
                                }
                                continue;
                            }
                            if t.op == O_LOAD || t.op == O_ICMP {
                                continue;
                            }
                            lv::uses_edges(b, t, &mut us);
                            for q in 0..us.len() {
                                let v = us[q];
                                if (v & (VPARAM | VFLAG)) == 0 && v as usize < ni && ptr_slot[v as usize] != NONE {
                                    slot_esc[ptr_slot[v as usize] as usize] = true;
                                }
                            }
                            if (op_flags(t.op) & OF_MEM_WRITE) != 0 || t.op == O_CALL || t.op == O_CALLIND || t.op == O_ASM || t.op >= O_ALOAD && t.op <= O_FENCE || t.op == O_SYS {
                                for s in 0..ns {
                                    if track_slot[s] && slot_esc[s] {
                                        for q in 0..b.slots[s].size as usize {
                                            slot_known[s][q] = false;
                                        }
                                    }
                                }
                            }
                        }
                        if pi + 1 < prefix.len() && bk.len != 0 {
                            lv::uses_edges(b, b.insts[end_i as usize], &mut us);
                            for q in 0..us.len() {
                                let v = us[q];
                                if (v & (VPARAM | VFLAG)) == 0 && v as usize < ni && ptr_slot[v as usize] != NONE {
                                    slot_esc[ptr_slot[v as usize] as usize] = true;
                                }
                            }
                        }
                    }

                    // Initialize lazy region `Eval`, seed slots & external values, and run the loop!
                    if ev_opt.is_none() {
                        ev_opt = Some(le::Eval::new_region(pk));
                    }
                    let ev = ev_opt.as_mut().unwrap();
                    if !ev.region_begin(pk, j as u32, &track_slot) {
                        continue;
                    }
                    for s in 0..ns {
                        if track_slot[s] {
                            let sb = &slot_bytes[s];
                            let sk = &slot_known[s];
                            ev.region_seed_slot(s as u32, sb[0..sb.len()], sk[0..sk.len()]);
                        }
                    }
                    let mut seed_ok = true;
                    for q in 0..ext_vals.len() {
                        if !ecl_seed_ext(ev, pk, j as u32, b, ext_vals[q], ptr, &mut wtmp) {
                            seed_ok = false;
                            break;
                        }
                    }
                    if !seed_ok {
                        continue;
                    }
                    fill(&mut exec_blk, nb, false);
                    let exit_blk = ev.region_run_loop(pk, j as u32, e_in, &in_loop, &blk_of_pc, &mut exec_blk);
                    if exit_blk == NONE || exit_blk as usize >= nb {
                        continue;
                    }

                    // Validate exit block params and any outside uses of `L`-defined instructions.
                    let ebk = b.blocks[exit_blk as usize];
                    let mut out_ok = true;
                    rw_exit_words.truncate(0);
                    for q in 0..ebk.param_len as u32 {
                        let pv = VPARAM | ebk.param_start + q;
                        let pty = b.params[(ebk.param_start + q) as usize];
                        if !ecl_const_ty_ok(pty) {
                            out_ok = false;
                            break;
                        }
                        ev.region_read_val(pk, j as u32, pv, &mut wtmp);
                        let mut cp = Vector::<u64>::new();
                        cp.extend_copy(&wtmp);
                        rw_exit_words.push(cp);
                    }
                    if !out_ok {
                        continue;
                    }

                    rw_live_v.truncate(0);
                    rw_live_words.truncate(0);
                    let mut live_seen = Vector::<bool>::new();
                    fill(&mut live_seen, ni, false);
                    for k in 0..nb as u32 {
                        if in_loop[k as usize] {
                            continue;
                        }
                        let bk = b.blocks[k as usize];
                        for ii in bk.start..bk.start + bk.len {
                            lv::uses_edges(b, b.insts[ii as usize], &mut us);
                            for q in 0..us.len() {
                                let v = us[q];
                                if v == VNONE {
                                    continue;
                                }
                                if (v & VPARAM) != 0 {
                                    let pb = o.pblock[(v & ~VPARAM) as usize];
                                    if pb != NONE && in_loop[pb as usize] {
                                        out_ok = false;
                                        break;
                                    }
                                    continue;
                                }
                                if (v & VFLAG) != 0 {
                                    let base_i = (v & ~VFLAG) as usize;
                                    if base_i < ni && in_loop[blk_of_pc[base_i] as usize] {
                                        out_ok = false;
                                        break;
                                    }
                                    continue;
                                }
                                if in_loop[blk_of_pc[v as usize] as usize] {
                                    if !exec_blk[blk_of_pc[v as usize] as usize] || !ecl_const_ty_ok(b.type_of(v)) {
                                        out_ok = false;
                                        break;
                                    }
                                    if !live_seen[v as usize] {
                                        live_seen[v as usize] = true;
                                        ev.region_read_val(pk, j as u32, v, &mut wtmp);
                                        let mut cp = Vector::<u64>::new();
                                        cp.extend_copy(&wtmp);
                                        rw_live_v.push(v);
                                        rw_live_words.push(cp);
                                    }
                                }
                            }
                            if !out_ok {
                                break;
                            }
                        }
                        if !out_ok {
                            break;
                        }
                    }
                    if !out_ok {
                        continue;
                    }

                    // Extract all dirty slot byte spans (`known == 2`) before mutating `pk.bodies[j]`.
                    rw_dirty.truncate(0);
                    for s in 0..ns {
                        if !track_slot[s] {
                            continue;
                        }
                        let base = ev.region_slot_base(s as u32) as usize;
                        let ssz = b.slots[s].size as usize;
                        let mut p: usize = 0;
                        while p < ssz {
                            if ev.region_stack_known(base + p) != 2 {
                                p += 1;
                                continue;
                            }
                            let lo = p;
                            let mut bytes = Vector::<u8>::new();
                            while p < ssz && ev.region_stack_known(base + p) == 2 {
                                bytes.push(ev.region_stack_byte(base + p));
                                p += 1;
                            }
                            rw_dirty.push(EclDirtySpan { slot: s as u32, off: lo as u32, bytes: bytes });
                        }
                    }

                    if rw_dirty.len() != 0 && term(b, pre_blk).op != O_JMP {
                        continue;
                    }

                    rw_pre = pre_blk;
                    rw_ein = e_in;
                    rw_exit = exit_blk;
                    folded_one = true;
                    break;
                }
            }

            if !folded_one {
                break;
            }
            if snap.is_none() && pre.at(j).is_none() {
                snap = Some(Box::new(pk.bodies[j].compact()));
            }
            let mut b = replace(pk.bodies.index_mut(j), Body::empty());
            o.forget();
            o.unit = ow.unit;
            o.tables(pk, &b, K_GRAPH);
            o.fresh(&b);
            let pt = b.blocks[rw_pre as usize].start + b.blocks[rw_pre as usize].len - 1;

            // Emit final constant stores for every dirty byte span in tracked slots.
            for di in 0..rw_dirty.len() {
                let sp = &rw_dirty[di];
                let sa = o.at_end(
                    &mut b,
                    rw_pre,
                    Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: sp.slot, b: 0, c: VNONE },
                );
                let al_max = b.slots[sp.slot as usize].align_log2;
                let mut pos: usize = 0;
                let len = sp.bytes.len();
                while pos < len {
                    let off = sp.off as usize + pos;
                    let rem = len - pos;
                    let (w_sz, w_ty, al_want): (usize, u8, u8) = if rem >= 8 {
                        (8, T_I64, 3)
                    } else if rem >= 4 {
                        (4, T_I32, 2)
                    } else if rem >= 2 {
                        (2, T_I16, 1)
                    } else {
                        (1, T_I8, 0)
                    };
                    let mut w: u64 = 0;
                    for q in 0..w_sz {
                        w |= sp.bytes[pos + q] as u64 << (q * 8) as u64;
                    }
                    let al = if (off & w_sz - 1) == 0 {
                        al_want.min(al_max)
                    } else {
                        0u8
                    };
                    let vc = o.at_end(&mut b, rw_pre, iconst(w_ty, w));
                    let _ = o.at_end(
                        &mut b,
                        rw_pre,
                        Inst { op: O_STORE, ty: T_NONE, aux: al, a: sa, b: vc, c: off as u32 },
                    );
                    pos += w_sz;
                }
            }

            // Materialize exit block parameter constants and redirect `rw_ein` to `rw_exit`.
            let ebk = b.blocks[rw_exit as usize];
            let mut exit_args = Vector::<Value>::with_capacity(ebk.param_len as usize);
            for q in 0..ebk.param_len as usize {
                let pty = b.params[ebk.param_start as usize + q];
                let ws = &rw_exit_words[q];
                exit_args.push(ecl_emit_const(o, &mut b, rw_pre, pty, ws[0..ws.len()]));
            }
            for q in 0..rw_live_v.len() {
                let lv_i = rw_live_v[q];
                let ws = &rw_live_words[q];
                let vc = ecl_emit_const(o, &mut b, rw_pre, b.type_of(lv_i), ws[0..ws.len()]);
                o.repl[lv_i as usize] = vc;
            }
            let new_e = b.edge(rw_exit, exit_args[0..exit_args.len()]);
            let term_i = b.insts[pt as usize];
            if term_i.op == O_JMP {
                b.insts.index_mut(pt as usize).a = new_e;
            } else if term_i.op == O_BR {
                if term_i.b == rw_ein {
                    b.insts.index_mut(pt as usize).b = new_e;
                } else {
                    b.insts.index_mut(pt as usize).c = new_e;
                }
            } else if term_i.op == O_SWITCH {
                let ne = term_i.aux as usize + 1;
                for q in 0..ne {
                    if b.pool[term_i.c as usize + q] == rw_ein {
                        b.pool[term_i.c as usize + q] = new_e;
                    }
                }
            }

            if rw_live_v.len() != 0 {
                opt_apply_repl(&mut b, &o.repl);
            }
            o.rebuild(pk, &mut b);
            let _ = o.run(pk, &mut b, true);
            o.estimate(pk, &mut b);
            o.forget();
            pk.bodies[j] = b;
            if let Some(ev) = ev_opt.as_mut() {
                ev.region_invalidate_body(j as u32);
            }
            body_changed = true;
            es.truncate(0);
        }
        if body_changed && snap.is_some() {
            pre.set(j, snap);
        }
    }
}

/// Promote constant-initialized read-only stack slots into local `.rodata` globals, preserving pre-transform forms in `pre`.
pub(package) fn const_slots(pk: &mut Package, pre: &mut Vector<Option<Box<Body>>>, jobs: u32) {
    let held = pk.held_bodies();
    let owner = pk.body_owners();
    let mut cand = Vector::<bool>::new();
    fill(&mut cand, held, false);
    let nc = (held + CS_CHUNK - 1) / CS_CHUNK;
    let mut cx = CsCtx { pk: pk, owner: owner.as_ptr(), cand: cand.as_mut_ptr(), held: held };
    par::chunks(nc, jobs, cs_chunk, (&mut cx) as *mut CsCtx);
    let mut cs = ConstSlot::new();
    let mut opt_opt: Option<Opt> = None;
    for k in 0..held {
        if !cand[k] || !cs.scan(pk, &pk.bodies[k]) {
            continue;
        }
        cs.work.truncate(0);
        let mut body_folded = false;
        for s in 0..pk.bodies[k].slots.len() {
            if !cs.fill_bytes(&pk.bodies[k], s as u32, pk.ptr_bytes) {
                continue;
            }
            let o = pk.syms[owner[k] as usize];
            let sl = pk.bodies[k].slots[s];
            let ptr = pk.ptr_bytes;
            // Fold direct constant-offset loads from slot `s` before deciding whether a `.rodata` global is needed.
            let mut folded_any = false;
            let mut need_global = false;
            {
                let b = &pk.bodies[k];
                for i in 0..b.insts.len() {
                    let t = b.insts[i];
                    if t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 && cs.gives(t.a) && cs.slot[t.a as usize] == s as u32 && cs.off[t.a as usize] != OFF_VAR {
                        let off = cs.off[t.a as usize].wrapping_add(((t.c as i32) as i64) as u64) as i64;
                        let w = type_bytes(t.ty, ptr) as i64;
                        if off >= 0 && off + w <= sl.size as i64 && cs.can_fold_load(pk, t.ty, off, w, o.unit) {
                            folded_any = true;
                            continue;
                        }
                    }
                    if t.op == O_SLOTADDR && t.a == s as u32 || t.op == O_PTRADD && cs.slot[i] == s as u32 || t.op == O_STORE && cs.slot[i] == s as u32 {
                        continue;
                    }
                    if t.op >= O_JMP && t.op <= O_SWITCH {
                        b.succ_edges(t, &mut cs.es);
                        for q in 0..cs.es.len() {
                            for x in 0..b.edge_nargs(cs.es[q]) {
                                let v = b.edge_arg(cs.es[q], x);
                                if cs.gives(v) && cs.slot[v as usize] == s as u32 {
                                    need_global = true;
                                }
                            }
                        }
                    }
                    lv::uses(b, t, &mut cs.us);
                    for q in 0..cs.us.len() {
                        let v = cs.us[q];
                        if cs.gives(v) && cs.slot[v as usize] == s as u32 {
                            need_global = true;
                        }
                    }
                }
            }
            let mut d = NONE;
            if need_global {
                let name = format("{}.const{}", pk.spell(o.name), s);
                d = pk.add_symbol(&name, SK_DATA, SL_LOCAL);
                if d == NONE {
                    continue;
                }
                pk.syms.index_mut(d as usize).unit = o.unit;
                pk.syms.index_mut(d as usize).own = o.own;
                if !pk.add_data(d, sl.size, sl.align_log2, true, &cs.bytes, &cs.relocs) {
                    continue;
                }
            }
            if pre.at(k).is_none() {
                pre.set(k, Some(Box::new(pk.bodies[k].compact())));
            }
            if folded_any {
                body_folded = true;
                for i in 0..pk.bodies[k].insts.len() {
                    let t = pk.bodies[k].insts[i];
                    if t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 && cs.gives(t.a) && cs.slot[t.a as usize] == s as u32 && cs.off[t.a as usize] != OFF_VAR {
                        let off = cs.off[t.a as usize].wrapping_add(((t.c as i32) as i64) as u64) as i64;
                        let w = type_bytes(t.ty, ptr) as i64;
                        if off >= 0 && off + w <= sl.size as i64 && cs.can_fold_load(pk, t.ty, off, w, o.unit) {
                            cs.apply_fold_load(pk.bodies.index_mut(k), i, t.ty, off, w);
                        }
                    }
                }
            }
            let b = pk.bodies.index_mut(k);
            let r = if need_global {
                b.ref_sym(d)
            } else {
                NONE
            };
            for i in 0..b.insts.len() {
                let t = b.insts[i];
                if t.op == O_SLOTADDR && t.a == s as u32 {
                    b.insts[i] = if need_global {
                        Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: r, b: 0, c: VNONE }
                    } else {
                        iconst(T_I8, 0)
                    };
                } else if !need_global && t.op == O_PTRADD && cs.slot[i] == s as u32 {
                    b.insts[i] = iconst(T_I8, 0);
                } else if t.op == O_STORE && cs.slot[i] == s as u32 {
                    b.insts[i] = iconst(T_I8, 0);
                    cs.work.push(t.b);
                }
            }
            b.slots.index_mut(s).size = 0;
            b.slots.index_mut(s).align_log2 = 0;
            b.slots.index_mut(s).owned_mask = 0;
        }
        if cs.work.len() != 0 {
            cs.drop_unused(pk.bodies.index_mut(k));
        }
        if body_folded && owner[k] != NONE {
            if opt_opt.is_none() {
                opt_opt = Some(Opt::new());
            }
            let o = opt_opt.as_mut().unwrap();
            let mut b = replace(pk.bodies.index_mut(k), Body::empty());
            o.forget();
            o.unit = pk.syms[owner[k] as usize].unit;
            let _ = o.run(pk, &mut b, true);
            o.estimate(pk, &mut b);
            o.forget();
            pk.bodies[k] = b;
        }
    }
}

const MAX_PB_FOLD_BYTES: usize = 4096;
const MAX_PB_COALESCE_SHARED: usize = 256;
const PW_STREAM_NONE: u8 = 0;
const PW_STREAM_OUT: u8 = 1;
const PW_STREAM_ERR: u8 = 2;

pub(module) struct PrintSyms {
    pub(module) push_bytes: u32,
    pub(module) push_byte: u32,
    pub(module) push_repeat: u32,
    pub(module) push_i64: u32,
    pub(module) push_u64: u32,
    pub(module) push_f64: u32,
    pub(module) push_f64_prec: u32,
    pub(module) push_hex: u32,
    pub(module) push_hex_i64: u32,
    pub(module) push_bin: u32,
    pub(module) pw_new_out: u32,
    pub(module) pw_new_err: u32,
    pub(module) pw_finish: u32,
    pub(module) pw_finish_ln: u32,
    pub(module) write_out: u32,
    pub(module) write_err: u32,
    pub(module) write_out_ln: u32,
    pub(module) write_err_ln: u32,
    pub(module) puts: u32,
    pub(module) pw_i64: u32,
    pub(module) pw_u64: u32,
    pub(module) pw_isize: u32,
    pub(module) pw_usize: u32,
    pub(module) pw_f64: u32,
    pub(module) pw_f64_prec: u32,
    pub(module) pw_bool: u32,
    pub(module) pw_char: u32,
    pub(module) pw_hex_i: u32,
    pub(module) pw_hex_i_up: u32,
    pub(module) pw_hex_u: u32,
    pub(module) pw_hex_u_up: u32,
    pub(module) pw_hex_c: u32,
    pub(module) pw_hex_c_up: u32,
    pub(module) pw_hex_is: u32,
    pub(module) pw_hex_is_up: u32,
    pub(module) pw_hex_us: u32,
    pub(module) pw_hex_us_up: u32,
    pub(module) pw_bin8: u32,
    pub(module) pw_bin16: u32,
    pub(module) pw_bin32: u32,
    pub(module) pw_bin64i: u32,
    pub(module) pw_bin64u: u32,
    pub(module) pw_bin_c: u32,
    pub(module) pw_bin_is: u32,
    pub(module) pw_bin_us: u32,
}

extend PrintSyms {
    pub(module) const fn empty() PrintSyms {
        return PrintSyms {
            push_bytes: NONE,
            push_byte: NONE,
            push_repeat: NONE,
            push_i64: NONE,
            push_u64: NONE,
            push_f64: NONE,
            push_f64_prec: NONE,
            push_hex: NONE,
            push_hex_i64: NONE,
            push_bin: NONE,
            pw_new_out: NONE,
            pw_new_err: NONE,
            pw_finish: NONE,
            pw_finish_ln: NONE,
            write_out: NONE,
            write_err: NONE,
            write_out_ln: NONE,
            write_err_ln: NONE,
            puts: NONE,
            pw_i64: NONE,
            pw_u64: NONE,
            pw_isize: NONE,
            pw_usize: NONE,
            pw_f64: NONE,
            pw_f64_prec: NONE,
            pw_bool: NONE,
            pw_char: NONE,
            pw_hex_i: NONE,
            pw_hex_i_up: NONE,
            pw_hex_u: NONE,
            pw_hex_u_up: NONE,
            pw_hex_c: NONE,
            pw_hex_c_up: NONE,
            pw_hex_is: NONE,
            pw_hex_is_up: NONE,
            pw_hex_us: NONE,
            pw_hex_us_up: NONE,
            pw_bin8: NONE,
            pw_bin16: NONE,
            pw_bin32: NONE,
            pw_bin64i: NONE,
            pw_bin64u: NONE,
            pw_bin_c: NONE,
            pw_bin_is: NONE,
            pw_bin_us: NONE,
        };
    }

    const fn collect(pk: &Package) PrintSyms {
        let mut ps = PrintSyms::empty();
        for s in 0..pk.syms.len() as u32 {
            let y = pk.syms[s as usize];
            if y.kind != SK_FUNC {
                continue;
            }
            let nm = pk.spell(y.name);
            if nm == "SugarPrintBuf__push_bytes" {
                ps.push_bytes = s;
            } else if nm == "SugarPrintBuf__push_byte" {
                ps.push_byte = s;
            } else if nm == "SugarPrintBuf__push_repeat" {
                ps.push_repeat = s;
            } else if nm == "SugarPrintBuf__push_i64" {
                ps.push_i64 = s;
            } else if nm == "SugarPrintBuf__push_u64" {
                ps.push_u64 = s;
            } else if nm == "SugarPrintBuf__push_f64" {
                ps.push_f64 = s;
            } else if nm == "SugarPrintBuf__push_f64_prec" {
                ps.push_f64_prec = s;
            } else if nm == "SugarPrintBuf__push_hex" {
                ps.push_hex = s;
            } else if nm == "SugarPrintBuf__push_hex_i64" {
                ps.push_hex_i64 = s;
            } else if nm == "SugarPrintBuf__push_bin" {
                ps.push_bin = s;
            } else if nm == "sugar_pw_new_out" {
                ps.pw_new_out = s;
            } else if nm == "sugar_pw_new_err" {
                ps.pw_new_err = s;
            } else if nm == "sugar_pw_finish" {
                ps.pw_finish = s;
            } else if nm == "sugar_pw_finish_ln" {
                ps.pw_finish_ln = s;
            } else if nm == "sugar_write_out" {
                ps.write_out = s;
            } else if nm == "sugar_write_err" {
                ps.write_err = s;
            } else if nm == "sugar_write_out_ln" {
                ps.write_out_ln = s;
            } else if nm == "sugar_write_err_ln" {
                ps.write_err_ln = s;
            } else if nm == "puts" && y.def == NONE {
                ps.puts = s;
            } else if nm == "sugar_pw_i64" {
                ps.pw_i64 = s;
            } else if nm == "sugar_pw_u64" {
                ps.pw_u64 = s;
            } else if nm == "sugar_pw_isize" {
                ps.pw_isize = s;
            } else if nm == "sugar_pw_usize" {
                ps.pw_usize = s;
            } else if nm == "sugar_pw_f64" {
                ps.pw_f64 = s;
            } else if nm == "sugar_pw_f64_prec" {
                ps.pw_f64_prec = s;
            } else if nm == "sugar_pw_bool" {
                ps.pw_bool = s;
            } else if nm == "sugar_pw_char" {
                ps.pw_char = s;
            } else if nm == "sugar_pw_hex_i" {
                ps.pw_hex_i = s;
            } else if nm == "sugar_pw_hex_i_up" {
                ps.pw_hex_i_up = s;
            } else if nm == "sugar_pw_hex_u" {
                ps.pw_hex_u = s;
            } else if nm == "sugar_pw_hex_u_up" {
                ps.pw_hex_u_up = s;
            } else if nm == "sugar_pw_hex_c" {
                ps.pw_hex_c = s;
            } else if nm == "sugar_pw_hex_c_up" {
                ps.pw_hex_c_up = s;
            } else if nm == "sugar_pw_hex_is" {
                ps.pw_hex_is = s;
            } else if nm == "sugar_pw_hex_is_up" {
                ps.pw_hex_is_up = s;
            } else if nm == "sugar_pw_hex_us" {
                ps.pw_hex_us = s;
            } else if nm == "sugar_pw_hex_us_up" {
                ps.pw_hex_us_up = s;
            } else if nm == "sugar_pw_bin8" {
                ps.pw_bin8 = s;
            } else if nm == "sugar_pw_bin16" {
                ps.pw_bin16 = s;
            } else if nm == "sugar_pw_bin32" {
                ps.pw_bin32 = s;
            } else if nm == "sugar_pw_bin64i" {
                ps.pw_bin64i = s;
            } else if nm == "sugar_pw_bin64u" {
                ps.pw_bin64u = s;
            } else if nm == "sugar_pw_bin_c" {
                ps.pw_bin_c = s;
            } else if nm == "sugar_pw_bin_is" {
                ps.pw_bin_is = s;
            } else if nm == "sugar_pw_bin_us" {
                ps.pw_bin_us = s;
            }
        }
        return ps;
    }

    pub(module) const fn any(self: &Self) bool {
        return self.push_bytes != NONE || self.push_byte != NONE || self.pw_finish != NONE || self.pw_finish_ln != NONE || self.write_out != NONE || self.write_err != NONE || self.write_out_ln != NONE || self.write_err_ln != NONE || self.puts != NONE;
    }

    const fn is_known(self: &Self, sym: u32) bool {
        if sym == NONE {
            return false;
        }
        return sym == self.push_bytes || sym == self.push_byte || sym == self.push_repeat || sym == self.push_i64 || sym == self.push_u64 || sym == self.push_f64 || sym == self.push_f64_prec || sym == self.push_hex || sym == self.push_hex_i64 || sym == self.push_bin || sym == self.pw_new_out || sym == self.pw_new_err || sym == self.pw_finish || sym == self.pw_finish_ln || sym == self.pw_i64 || sym == self.pw_u64 || sym == self.pw_isize || sym == self.pw_usize || sym == self.pw_f64 || sym == self.pw_f64_prec || sym == self.pw_bool || sym == self.pw_char || sym == self.pw_hex_i || sym == self.pw_hex_i_up || sym == self.pw_hex_u || sym == self.pw_hex_u_up || sym == self.pw_hex_c || sym == self.pw_hex_c_up || sym == self.pw_hex_is || sym == self.pw_hex_is_up || sym == self.pw_hex_us || sym == self.pw_hex_us_up || sym == self.pw_bin8 || sym == self.pw_bin16 || sym == self.pw_bin32 || sym == self.pw_bin64i || sym == self.pw_bin64u || sym == self.pw_bin_c || sym == self.pw_bin_is || sym == self.pw_bin_us;
    }
}

const fn pb_f64_const(b: &Body, v: Value, out_bits: &mut u64) bool {
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op != O_FCONST || t.ty != T_F64 {
        return false;
    }
    *out_bits = t.b as u64 << 32 | t.a as u64;
    return true;
}

fn pb_slot_bytes(b: &Body, ptr: u32, ps: &PrintSyms, k_start: u32, at_inst: u32, pa: Value, n: i64, out: &mut String) bool {
    if n <= 0 || n > 64 || !is_op(b, pa, O_SLOTADDR) {
        return false;
    }
    let s = b.insts[pa as usize].a;
    if s as usize >= b.slots.len() || b.slots[s as usize].size > 64 || n > b.slots[s as usize].size as i64 {
        return false;
    }
    let mut sbytes: [u8; 64] = [0; 64];
    let mut sgot: [u8; 64] = [0; 64];
    let mut rem: i64 = n;
    let mut j2 = at_inst;
    let mut stp: u32 = 0;
    while j2 > k_start && stp < 64 && rem > 0 {
        j2 -= 1;
        stp += 1;
        let u = b.insts[j2 as usize];
        if u.op == O_STORE {
            if (u.aux & MEM_VOLATILE) != 0 {
                return false;
            }
            if is_op(b, u.a, O_SLOTADDR) {
                if b.insts[u.a as usize].a != s {
                    continue;
                }
                let so = (u.c as i32) as i64;
                let ssz = type_bytes(b.type_of(u.b), ptr) as i64;
                if so + ssz <= 0 || so >= n {
                    continue;
                }
                let cv = int_bits(b, u.b);
                if cv.is_none() || ssz <= 0 || ssz > 8 {
                    return false;
                }
                let v = cv.unwrap();
                for bi in 0..n {
                    if bi >= so && bi < so + ssz && sgot[bi as usize] == 0 {
                        sbytes[bi as usize] = (v >> ((bi - so) * 8) as u64 & 0xFF) as u8;
                        sgot[bi as usize] = 1;
                        rem -= 1;
                    }
                }
                continue;
            }
            return false;
        }
        if u.op == O_MEMSET {
            if (u.aux & MEM_VOLATILE) != 0 {
                return false;
            }
            if is_op(b, u.a, O_SLOTADDR) {
                if b.insts[u.a as usize].a != s {
                    continue;
                }
                let cn = int_bits(b, u.c);
                let cb = int_bits(b, u.b);
                if cn.is_none() || cb.is_none() {
                    return false;
                }
                let mn = cn.unwrap() as i64;
                let bv = (cb.unwrap() & 0xFF) as u8;
                for bi in 0..n {
                    if bi < mn && sgot[bi as usize] == 0 {
                        sbytes[bi as usize] = bv;
                        sgot[bi as usize] = 1;
                        rem -= 1;
                    }
                }
                continue;
            }
            return false;
        }
        if u.op == O_CALL {
            let sym = b.syms[u.a as usize];
            if ps.is_known(sym) && u.aux >= 1 && is_op(b, b.pool[u.c as usize], O_SLOTADDR) && b.insts[b.pool[u.c as usize] as usize].a != s {
                continue;
            }
            return false;
        }
        if (op_flags(u.op) & OF_MEM_WRITE) != 0 && !(u.op == O_SYS && sys_is_prefetch(u.aux)) {
            return false;
        }
    }
    if rem != 0 {
        return false;
    }
    for q in 0..n as usize {
        out.push_byte(sbytes[q]);
    }
    return true;
}

fn pb_try_fold_push(pk: &Package, b: &Body, k_start: u32, at_inst: u32, t: Inst, ps: &PrintSyms, out: &mut String) bool {
    out.clear();
    if t.op != O_CALL || t.aux < 2 {
        return false;
    }
    let sym = b.syms[t.a as usize];
    let a1 = b.pool[(t.c + 1) as usize];
    if sym == ps.push_bytes {
        if t.aux != 3 {
            return false;
        }
        let nopt = int_bits(b, b.pool[(t.c + 2) as usize]);
        if nopt.is_none() || nopt.unwrap() > MAX_PB_FOLD_BYTES as u64 {
            return false;
        }
        let n = nopt.unwrap() as i64;
        if n == 0 {
            return true;
        }
        let (di, off) = ro_span(pk, b, a1, 0, n);
        if di == NONE {
            return pb_slot_bytes(b, pk.ptr_bytes, ps, k_start, at_inst, a1, n, out);
        }
        let d = pk.data[di as usize];
        for q in 0..n {
            let at = off + q;
            let bv: u8 = if at < d.nbytes as i64 {
                pk.bytes[(d.bytes as i64 + at) as usize]
            } else {
                0
            };
            out.push_byte(bv);
        }
        return true;
    }
    if sym == ps.push_byte || sym == ps.pw_char {
        if t.aux != 2 {
            return false;
        }
        let c = int_bits(b, a1);
        if c.is_none() {
            return false;
        }
        out.push_byte((c.unwrap() & 0xFF) as u8);
        return true;
    }
    if sym == ps.push_repeat {
        if t.aux != 3 {
            return false;
        }
        let cb = int_bits(b, a1);
        let cn = int_bits(b, b.pool[(t.c + 2) as usize]);
        if cb.is_none() || cn.is_none() || cn.unwrap() > 256 {
            return false;
        }
        let bv = (cb.unwrap() & 0xFF) as u8;
        for _ in 0..cn.unwrap() as usize {
            out.push_byte(bv);
        }
        return true;
    }
    if sym == ps.push_i64 || sym == ps.pw_i64 || sym == ps.pw_isize {
        if t.aux != 2 {
            return false;
        }
        let c = int_bits(b, a1);
        if c.is_none() {
            return false;
        }
        let v: i64 = if sym == ps.pw_isize && pk.ptr_bytes == 4 {
            c.unwrap() as i32
        } else {
            c.unwrap() as i64
        };
        out.push_i64(v);
        return true;
    }
    if sym == ps.push_u64 || sym == ps.pw_u64 || sym == ps.pw_usize {
        if t.aux != 2 {
            return false;
        }
        let c = int_bits(b, a1);
        if c.is_none() {
            return false;
        }
        let v: u64 = if sym == ps.pw_usize && pk.ptr_bytes == 4 {
            c.unwrap() & 0xFFFFFFFFu64
        } else {
            c.unwrap()
        };
        out.push_u64(v);
        return true;
    }
    if sym == ps.push_f64 || sym == ps.pw_f64 {
        if t.aux != 2 {
            return false;
        }
        let mut bits: u64 = 0;
        if !pb_f64_const(b, a1, &mut bits) {
            return false;
        }
        let exp = bits >> 52 & 0x7FF;
        let frac = bits & 0x000F_FFFF_FFFF_FFFFu64;
        if exp == 0x7FF {
            if frac != 0 {
                out.push_str("nan");
                return true;
            }
            return false;
        }
        out.push_f64(f64::from_bits(bits));
        return true;
    }
    if sym == ps.push_f64_prec || sym == ps.pw_f64_prec {
        if t.aux != 3 {
            return false;
        }
        let mut bits: u64 = 0;
        let po = int_bits(b, b.pool[(t.c + 2) as usize]);
        if !pb_f64_const(b, a1, &mut bits) || po.is_none() || po.unwrap() > 64 {
            return false;
        }
        let exp = bits >> 52 & 0x7FF;
        let frac = bits & 0x000F_FFFF_FFFF_FFFFu64;
        if exp == 0x7FF {
            if frac != 0 {
                out.push_str("nan");
                return true;
            }
            return false;
        }
        out.push_f64_prec(f64::from_bits(bits), po.unwrap() as u32);
        return true;
    }
    if sym == ps.pw_bool {
        if t.aux != 2 {
            return false;
        }
        let c = int_bits(b, a1);
        if c.is_none() {
            return false;
        }
        if c.unwrap() != 0 {
            out.push_str("true");
        } else {
            out.push_str("false");
        }
        return true;
    }
    if sym == ps.push_hex {
        if t.aux != 3 {
            return false;
        }
        let c = int_bits(b, a1);
        let u = int_bits(b, b.pool[(t.c + 2) as usize]);
        if c.is_none() || u.is_none() {
            return false;
        }
        out.push_hex(c.unwrap(), u.unwrap() != 0);
        return true;
    }
    if sym == ps.push_hex_i64 {
        if t.aux != 3 {
            return false;
        }
        let c = int_bits(b, a1);
        let u = int_bits(b, b.pool[(t.c + 2) as usize]);
        if c.is_none() || u.is_none() {
            return false;
        }
        out.push_hex_i64(c.unwrap() as i64, u.unwrap() != 0);
        return true;
    }
    if sym == ps.pw_hex_i || sym == ps.pw_hex_i_up || sym == ps.pw_hex_is || sym == ps.pw_hex_is_up {
        if t.aux != 2 {
            return false;
        }
        let c = int_bits(b, a1);
        if c.is_none() {
            return false;
        }
        let isz = sym == ps.pw_hex_is || sym == ps.pw_hex_is_up;
        let v: i64 = if isz && pk.ptr_bytes == 4 {
            c.unwrap() as i32
        } else {
            c.unwrap() as i64
        };
        out.push_hex_i64(v, sym == ps.pw_hex_i_up || sym == ps.pw_hex_is_up);
        return true;
    }
    if sym == ps.pw_hex_u || sym == ps.pw_hex_u_up || sym == ps.pw_hex_c || sym == ps.pw_hex_c_up || sym == ps.pw_hex_us || sym == ps.pw_hex_us_up {
        if t.aux != 2 {
            return false;
        }
        let c = int_bits(b, a1);
        if c.is_none() {
            return false;
        }
        let is_c = sym == ps.pw_hex_c || sym == ps.pw_hex_c_up;
        let is_us = sym == ps.pw_hex_us || sym == ps.pw_hex_us_up;
        let v: u64 = if is_c || is_us && pk.ptr_bytes == 4 {
            c.unwrap() & 0xFFFFFFFFu64
        } else {
            c.unwrap()
        };
        out.push_hex(v, sym == ps.pw_hex_u_up || sym == ps.pw_hex_c_up || sym == ps.pw_hex_us_up);
        return true;
    }
    if sym == ps.push_bin || sym == ps.pw_bin8 || sym == ps.pw_bin16 || sym == ps.pw_bin32 || sym == ps.pw_bin64i || sym == ps.pw_bin64u || sym == ps.pw_bin_c || sym == ps.pw_bin_is || sym == ps.pw_bin_us {
        if t.aux != 2 {
            return false;
        }
        let c = int_bits(b, a1);
        if c.is_none() {
            return false;
        }
        let v: u64 = if sym == ps.pw_bin8 {
            c.unwrap() & 0xFFu64
        } else if sym == ps.pw_bin16 {
            c.unwrap() & 0xFFFFu64
        } else if sym == ps.pw_bin32 || sym == ps.pw_bin_c || sym == ps.pw_bin_us && pk.ptr_bytes == 4 {
            c.unwrap() & 0xFFFFFFFFu64
        } else if sym == ps.pw_bin_is && pk.ptr_bytes == 4 {
            ((c.unwrap() as i32) as i64) as u64
        } else {
            c.unwrap()
        };
        out.push_bin(v);
        return true;
    }
    return false;
}

fn pb_rodata_bytes(pk: &mut Package, bs: str) u32 {
    let mut bytes = Vector::<u8>::with_capacity(bs.len() + 1);
    let mut h: u64 = 0xcbf29ce484222325u64;
    for q in 0..bs.len() {
        let bv = bs.byte_at(q);
        bytes.push(bv);
        h = (h ^ bv as u64).wrapping_mul(0x100000001b3u64);
    }
    bytes.push(0);
    h = h.wrapping_mul(0x100000001b3u64);
    let name = format(".str.{:x}.{}", h, bytes.len());
    let d = pk.symbol(&name, SK_DATA);
    if d == NONE {
        return NONE;
    }
    if pk.syms[d as usize].def == NONE {
        let nr: []Reloc = [];
        if !pk.add_data(d, bytes.len() as u32, 0, true, &bytes, nr) {
            return NONE;
        }
    }
    return d;
}

fn pb_rodata(pk: &mut Package, buf: &String) u32 {
    return pb_rodata_bytes(pk, buf.as_str());
}

fn pb_flush_run(
    pk: &mut Package,
    o: &mut Opt,
    b: &mut Body,
    k: u32,
    ps: &PrintSyms,
    ptr_ty: u8,
    run_w: &mut Value,
    run_calls: &mut Vector<u32>,
    run_buf: &mut String,
    run_pure_bytes: &mut bool,
    any: &mut bool,
) {
    let nc = run_calls.len();
    if nc == 0 {
        *run_w = VNONE;
        run_buf.clear();
        *run_pure_bytes = false;
        return;
    }
    if !*run_pure_bytes {
        let n = run_buf.len();
        let last_i = run_calls[nc - 1];
        if n == 0 {
            for q in 0..nc {
                o.repl[run_calls[q] as usize] = DROPPED;
            }
            *any = true;
        } else if n == 1 && ps.push_byte != NONE {
            for q in 0..nc - 1 {
                o.repl[run_calls[q] as usize] = DROPPED;
            }
            let vb = o.before(b, k, last_i, iconst(T_I8, run_buf.as_str().byte_at(0)));
            let parms: [u32; 2] = [T_PTR as u32, T_I8 as u32];
            let sig = b.signature(parms, 2, false, T_NONE);
            let args = b.pool.len() as u32;
            b.pool.push(*run_w);
            b.pool.push(vb);
            let sr = b.ref_sym(ps.push_byte);
            b.insts[last_i as usize] = Inst { op: O_CALL, ty: T_NONE, aux: 2, a: sr, b: sig, c: args };
            *any = true;
        } else if ps.push_bytes != NONE {
            let d = pb_rodata(pk, run_buf);
            if d != NONE {
                for q in 0..nc - 1 {
                    o.repl[run_calls[q] as usize] = DROPPED;
                }
                let dr = b.ref_sym(d);
                let vp = o.before(b, k, last_i, Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: dr, b: 0, c: VNONE });
                let vn = o.before(b, k, last_i, iconst(ptr_ty, n as u64));
                let parms: [u32; 3] = [T_PTR as u32, T_PTR as u32, ptr_ty as u32];
                let sig = b.signature(parms, 3, false, T_NONE);
                let args = b.pool.len() as u32;
                b.pool.push(*run_w);
                b.pool.push(vp);
                b.pool.push(vn);
                let sr = b.ref_sym(ps.push_bytes);
                b.insts[last_i as usize] = Inst { op: O_CALL, ty: T_NONE, aux: 3, a: sr, b: sig, c: args };
                *any = true;
            }
        }
    }
    *run_w = VNONE;
    run_calls.truncate(0);
    run_buf.clear();
    *run_pure_bytes = false;
}

const fn pb_rodata_shared(pk: &Package, b: &Body, o: &Opt, pa: Value) bool {
    let ds = b.syms[b.insts[pa as usize].a as usize];
    let y = pk.syms[ds as usize];
    if y.own || y.ext || y.used {
        return true;
    }
    let mut uses: u32 = 0;
    for idx in 0..b.insts.len() {
        let t = b.insts[idx];
        if t.op == O_SYMADDR && b.syms[t.a as usize] == ds {
            let u = if idx < o.icount.len() {
                o.icount[idx] as u32
            } else {
                1u32
            };
            uses += u;
            if uses > 1 {
                return true;
            }
        }
    }
    return false;
}

fn pb_const_write(
    pk: &Package,
    b: &Body,
    o: &Opt,
    i: u32,
    t: Inst,
    ps: &PrintSyms,
    out: &mut String,
    is_puts: &mut bool,
) u8 {
    out.clear();
    *is_puts = false;
    if t.op != O_CALL {
        return PW_STREAM_NONE;
    }
    let sym = b.syms[t.a as usize];
    if (sym == ps.write_out || sym == ps.write_err) && t.aux == 2 && t.ty == T_NONE {
        let nopt = int_bits(b, b.pool[(t.c + 1) as usize]);
        if nopt.is_none() || nopt.unwrap() > MAX_PB_FOLD_BYTES as u64 {
            return PW_STREAM_NONE;
        }
        let n = nopt.unwrap() as i64;
        if n > 0 {
            let pa = b.pool[t.c as usize];
            let (di, off) = ro_span(pk, b, pa, 0, n);
            if di == NONE {
                return PW_STREAM_NONE;
            }
            if n > MAX_PB_COALESCE_SHARED as i64 && pb_rodata_shared(pk, b, o, pa) {
                return PW_STREAM_NONE;
            }
            let d = pk.data[di as usize];
            for q in 0..n {
                let at = off + q;
                let bv: u8 = if at < d.nbytes as i64 {
                    pk.bytes[(d.bytes as i64 + at) as usize]
                } else {
                    0
                };
                out.push_byte(bv);
            }
        }
        return ast::pick(sym == ps.write_err, PW_STREAM_ERR, PW_STREAM_OUT);
    }
    if sym == ps.puts && t.aux == 1 && t.ty == T_I32 && i as usize < o.icount.len() && o.icount[i as usize] == 0 {
        let pa = b.pool[t.c as usize];
        let (di, off) = ro_span(pk, b, pa, 0, 1);
        if di == NONE {
            return PW_STREAM_NONE;
        }
        let d = pk.data[di as usize];
        let mut found_nul = false;
        let mut at = off;
        while at < d.size as i64 {
            let bv: u8 = if at < d.nbytes as i64 {
                pk.bytes[(d.bytes as i64 + at) as usize]
            } else {
                0
            };
            if bv == 0 {
                found_nul = true;
                break;
            }
            if out.len() >= MAX_PB_FOLD_BYTES - 1 {
                return PW_STREAM_NONE;
            }
            out.push_byte(bv);
            at += 1;
        }
        if !found_nul {
            return PW_STREAM_NONE;
        }
        let slen = at - off;
        let (di2, _) = ro_span(pk, b, pa, 0, slen + 1);
        if di2 == NONE {
            return PW_STREAM_NONE;
        }
        if slen > MAX_PB_COALESCE_SHARED as i64 && pb_rodata_shared(pk, b, o, pa) {
            return PW_STREAM_NONE;
        }
        out.push_byte(10u8);
        *is_puts = true;
        return PW_STREAM_OUT;
    }
    return PW_STREAM_NONE;
}

fn pb_flush_coalesce(
    pk: &mut Package,
    o: &mut Opt,
    b: &mut Body,
    k: u32,
    ps: &PrintSyms,
    ptr_ty: u8,
    c_stream: &mut u8,
    c_calls: &mut Vector<u32>,
    c_buf: &mut String,
    c_all_puts: &mut bool,
    any: &mut bool,
) {
    let nc = c_calls.len();
    if nc >= 2 {
        let first_i = c_calls[0];
        if c_buf.len() == 0 {
            for q in 0..nc {
                o.repl[c_calls[q] as usize] = DROPPED;
            }
            *any = true;
        } else if *c_stream == PW_STREAM_OUT && *c_all_puts && ps.puts != NONE && c_buf.as_str().byte_at(
            c_buf.len() - 1,
        ) == 10u8 {
            let mut has_nul = false;
            let bs = c_buf.as_str();
            for q in 0..bs.len() - 1 {
                if bs.byte_at(q) == 0 {
                    has_nul = true;
                    break;
                }
            }
            if !has_nul {
                let d = pb_rodata_bytes(pk, bs.slice(0, bs.len() - 1));
                if d != NONE {
                    for q in 1..nc {
                        o.repl[c_calls[q] as usize] = DROPPED;
                    }
                    let dr = b.ref_sym(d);
                    let vp = o.before(b, k, first_i, Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: dr, b: 0, c: VNONE });
                    let parms: [u32; 1] = [T_PTR as u32];
                    let sig = b.signature(parms, 1, false, T_I32);
                    let args = b.pool.len() as u32;
                    b.pool.push(vp);
                    let sr = b.ref_sym(ps.puts);
                    b.insts[first_i as usize] = Inst { op: O_CALL, ty: T_I32, aux: 1, a: sr, b: sig, c: args };
                    *any = true;
                }
            }
        } else {
            let wsym = ast::pick(*c_stream == PW_STREAM_ERR, ps.write_err, ps.write_out);
            if wsym != NONE {
                let d = pb_rodata(pk, c_buf);
                if d != NONE {
                    for q in 1..nc {
                        o.repl[c_calls[q] as usize] = DROPPED;
                    }
                    let dr = b.ref_sym(d);
                    let vp = o.before(b, k, first_i, Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: dr, b: 0, c: VNONE });
                    let vn = o.before(b, k, first_i, iconst(ptr_ty, c_buf.len() as u64));
                    let parms: [u32; 2] = [T_PTR as u32, ptr_ty as u32];
                    let sig = b.signature(parms, 2, false, T_NONE);
                    let args = b.pool.len() as u32;
                    b.pool.push(vp);
                    b.pool.push(vn);
                    let sr = b.ref_sym(wsym);
                    b.insts[first_i as usize] = Inst { op: O_CALL, ty: T_NONE, aux: 2, a: sr, b: sig, c: args };
                    *any = true;
                }
            }
        }
    }
    *c_stream = PW_STREAM_NONE;
    c_calls.truncate(0);
    c_buf.clear();
    *c_all_puts = true;
}

fn pb_coalesce_writes(
    pk: &mut Package,
    o: &mut Opt,
    b: &mut Body,
    unit: u32,
    ps: &PrintSyms,
    ptr_ty: u8,
    c_calls: &mut Vector<u32>,
    c_buf: &mut String,
    tmp_buf: &mut String,
) bool {
    let mut n_out: u32 = 0;
    let mut n_err: u32 = 0;
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op == O_CALL {
            let sym = b.syms[t.a as usize];
            if sym == ps.write_out || sym == ps.puts {
                n_out += 1;
            } else if sym == ps.write_err {
                n_err += 1;
            }
        }
    }
    if n_out < 2 && n_err < 2 {
        return false;
    }

    o.forget();
    o.unit = unit;
    o.tables(pk, b, K_GRAPH);
    o.readers(b);
    o.fresh(b);
    let mut any = false;

    for k in 0..b.blocks.len() as u32 {
        let bk = b.blocks[k as usize];
        let mut c_stream = PW_STREAM_NONE;
        let mut c_all_puts = true;
        c_calls.truncate(0);
        c_buf.clear();

        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op == O_ICONST || t.op == O_FCONST || t.op == O_WCONST || t.op == O_SLOTADDR || t.op == O_SYMADDR && !tls_addr(
                pk,
                b,
                t,
            ) || pure_op(t.op) && speculable(pk, b, t) && t.op != O_LOAD {
                continue;
            }
            if t.op == O_CALL {
                let mut is_puts = false;
                let stream = pb_const_write(pk, b, o, i, t, ps, tmp_buf, &mut is_puts);
                if stream != PW_STREAM_NONE {
                    if c_stream != stream || c_buf.len() + tmp_buf.len() > MAX_PB_FOLD_BYTES {
                        pb_flush_coalesce(
                            pk,
                            o,
                            b,
                            k,
                            ps,
                            ptr_ty,
                            &mut c_stream,
                            c_calls,
                            c_buf,
                            &mut c_all_puts,
                            &mut any,
                        );
                        c_stream = stream;
                        c_all_puts = is_puts;
                    } else if !is_puts {
                        c_all_puts = false;
                    }
                    c_buf.push_str(tmp_buf.as_str());
                    c_calls.push(i);
                    continue;
                }
            }
            pb_flush_coalesce(pk, o, b, k, ps, ptr_ty, &mut c_stream, c_calls, c_buf, &mut c_all_puts, &mut any);
        }
        pb_flush_coalesce(pk, o, b, k, ps, ptr_ty, &mut c_stream, c_calls, c_buf, &mut c_all_puts, &mut any);
    }
    return any;
}

/// Fold constant `SugarPrintBuf` push sequences, merge trailing `\n` into `sugar_pw_finish`,
/// lower 1-byte literal pushes to `push_byte`, collapse fully-constant print lifecycles
/// directly into `sugar_write_out` / `sugar_write_err` with zero stack buffer, and coalesce
/// adjacent same-stream constant prints within a basic block.
pub(package) fn fold_print_bufs(pk: &mut Package, pre: &mut Vector<Option<Box<Body>>>, o: &mut Opt) {
    let ps = PrintSyms::collect(pk);
    if !ps.any() {
        return;
    }
    let held = pk.held_bodies();
    let owner = pk.body_owners();
    let ptr = pk.ptr_bytes;
    let ptr_ty = ast::pick(ptr == 8, T_I64, T_I32);
    let err_off = (ptr + 256) as i64;
    let want_sz = 2 * ptr + 256;
    let mut slot_ok = Vector::<bool>::new();
    let mut us = Vector::<Value>::new();
    let mut es = Vector::<u32>::new();
    let mut run_calls = Vector::<u32>::new();
    let mut init_insts = Vector::<u32>::new();
    let mut run_buf = String::new();
    let mut tmp_buf = String::new();
    o.has_csum.truncate(0);
    o.csums.truncate(0);

    for j in 0..held {
        if owner[j] == NONE || pk.bodies[j].naked || pk.bodies[j].ct || pk.bodies[j].insts.len() == 0 {
            continue;
        }
        // Quick filter: skip bodies with no print-buffer calls and < 2 same-stream constant print calls.
        let mut has_buf_call = false;
        let mut out_writes: u32 = 0;
        let mut err_writes: u32 = 0;
        {
            let b = &pk.bodies[j];
            for i in 0..b.insts.len() {
                let t = b.insts[i];
                if t.op == O_CALL {
                    let sym = b.syms[t.a as usize];
                    if ps.is_known(sym) || sym == ps.write_out_ln || sym == ps.write_err_ln {
                        has_buf_call = true;
                    } else if sym == ps.write_out || sym == ps.puts {
                        out_writes += 1;
                    } else if sym == ps.write_err {
                        err_writes += 1;
                    }
                }
            }
        }
        if !has_buf_call && out_writes < 2 && err_writes < 2 {
            continue;
        }

        let ow = pk.syms[owner[j] as usize];
        let mut b = replace(pk.bodies.index_mut(j), Body::empty());
        let snap: Option<Box<Body>> = if pre.at(j).is_none() {
            Some(Box::new(b.compact()))
        } else {
            None
        };
        let mut any = false;

        if has_buf_call {
            // Check which local slots are non-escaping SugarPrintBuf candidates.
            let ns = b.slots.len();
            fill(&mut slot_ok, ns, false);
            for s in 0..ns {
                slot_ok[s] = b.slots[s].size == want_sz;
            }
            if ns != 0 {
                for i in 0..b.insts.len() {
                    let t = b.insts[i];
                    if t.op == O_SLOTADDR {
                        continue;
                    }
                    if t.op >= O_JMP && t.op <= O_SWITCH {
                        b.succ_edges(t, &mut es);
                        for q in 0..es.len() {
                            for x in 0..b.edge_nargs(es[q]) {
                                let v = b.edge_arg(es[q], x);
                                if is_op(&b, v, O_SLOTADDR) {
                                    slot_ok[b.insts[v as usize].a as usize] = false;
                                }
                            }
                        }
                        continue;
                    }
                    if t.op == O_STORE {
                        if is_op(&b, t.b, O_SLOTADDR) {
                            slot_ok[b.insts[t.b as usize].a as usize] = false;
                        }
                        if is_op(&b, t.a, O_SLOTADDR) {
                            let s = b.insts[t.a as usize].a as usize;
                            let off = (t.c as i32) as i64;
                            let ok_off = (t.aux & MEM_VOLATILE) == 0 && (off == 0 || off == err_off || off == ptr as i64);
                            if !ok_off {
                                slot_ok[s] = false;
                            }
                        }
                        continue;
                    }
                    if t.op == O_CALL {
                        let sym = b.syms[t.a as usize];
                        for q in 0..t.aux {
                            let v = b.pool[(t.c + q) as usize];
                            if is_op(&b, v, O_SLOTADDR) {
                                let s = b.insts[v as usize].a as usize;
                                if !(q == 0 && ps.is_known(sym)) {
                                    slot_ok[s] = false;
                                }
                            }
                        }
                        continue;
                    }
                    lv::uses(&b, t, &mut us);
                    for q in 0..us.len() {
                        let v = us[q];
                        if is_op(&b, v, O_SLOTADDR) {
                            slot_ok[b.insts[v as usize].a as usize] = false;
                        }
                    }
                }
            }

            o.forget();
            o.unit = ow.unit;
            o.tables(pk, &b, K_GRAPH);
            o.fresh(&b);

            for k in 0..b.blocks.len() as u32 {
                let bk = b.blocks[k as usize];
                let mut run_w = VNONE;
                let mut run_pure_bytes = false;
                run_calls.truncate(0);
                run_buf.clear();
                let mut init_slot = NONE;
                let mut init_has_len = false;
                let mut init_has_err = false;
                let mut init_err: u8 = 0;
                let mut init_clean = false;
                let mut dyn_call = NONE;
                let mut dyn_ptr = VNONE;
                let mut dyn_len = VNONE;
                init_insts.truncate(0);

                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    if t.op == O_ICONST || t.op == O_FCONST || t.op == O_WCONST || t.op == O_SLOTADDR || t.op == O_SYMADDR && !tls_addr(
                        pk,
                        &b,
                        t,
                    ) || pure_op(t.op) && speculable(pk, &b, t) && t.op != O_LOAD {
                        continue;
                    }
                    if t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 && dyn_call == NONE && run_calls.len() == 0 {
                        continue;
                    }
                    if t.op == O_STORE && is_op(&b, t.a, O_SLOTADDR) {
                        let s = b.insts[t.a as usize].a;
                        if s as usize < ns && slot_ok[s as usize] {
                            pb_flush_run(
                                pk,
                                o,
                                &mut b,
                                k,
                                &ps,
                                ptr_ty,
                                &mut run_w,
                                &mut run_calls,
                                &mut run_buf,
                                &mut run_pure_bytes,
                                &mut any,
                            );
                            let off = (t.c as i32) as i64;
                            let val = int_bits(&b, t.b);
                            if s != init_slot || !init_clean || dyn_call != NONE || off == 0 && init_has_len || off == err_off && init_has_err {
                                init_slot = s;
                                init_has_len = false;
                                init_has_err = false;
                                init_err = 0;
                                init_clean = true;
                                dyn_call = NONE;
                                init_insts.truncate(0);
                            }
                            if off == 0 && val == Some(0u64) {
                                init_has_len = true;
                                init_insts.push(i);
                            } else if off == err_off && val.is_some() && val.unwrap() <= 1 {
                                init_has_err = true;
                                init_err = val.unwrap() as u8;
                                init_insts.push(i);
                            } else if off == ptr as i64 && val == Some(0u64) {
                                init_insts.push(i);
                            } else {
                                init_slot = NONE;
                                init_clean = false;
                                dyn_call = NONE;
                                init_insts.truncate(0);
                            }
                            continue;
                        }
                    }
                    if t.op == O_CALL {
                        let sym = b.syms[t.a as usize];
                        if (sym == ps.pw_new_out || sym == ps.pw_new_err) && t.aux == 1 {
                            let w = b.pool[t.c as usize];
                            if is_op(&b, w, O_SLOTADDR) {
                                let s = b.insts[w as usize].a;
                                if s as usize < ns && slot_ok[s as usize] {
                                    pb_flush_run(
                                        pk,
                                        o,
                                        &mut b,
                                        k,
                                        &ps,
                                        ptr_ty,
                                        &mut run_w,
                                        &mut run_calls,
                                        &mut run_buf,
                                        &mut run_pure_bytes,
                                        &mut any,
                                    );
                                    init_slot = s;
                                    init_has_len = true;
                                    init_has_err = true;
                                    init_err = (sym == ps.pw_new_err) as u8;
                                    init_clean = true;
                                    dyn_call = NONE;
                                    init_insts.truncate(0);
                                    init_insts.push(i);
                                    continue;
                                }
                            }
                        }
                        if pb_try_fold_push(pk, &b, bk.start, i, t, &ps, &mut tmp_buf) {
                            let w = b.pool[t.c as usize];
                            if dyn_call != NONE {
                                init_clean = false;
                                dyn_call = NONE;
                            }
                            if run_w != w || run_buf.len() + tmp_buf.len() > MAX_PB_FOLD_BYTES {
                                let overflow_same = run_w == w && run_calls.len() != 0;
                                pb_flush_run(
                                    pk,
                                    o,
                                    &mut b,
                                    k,
                                    &ps,
                                    ptr_ty,
                                    &mut run_w,
                                    &mut run_calls,
                                    &mut run_buf,
                                    &mut run_pure_bytes,
                                    &mut any,
                                );
                                if overflow_same && init_slot != NONE && is_op(&b, w, O_SLOTADDR) && b.insts[w as usize].a == init_slot {
                                    init_clean = false;
                                }
                                run_w = w;
                            }
                            if init_slot != NONE && (!is_op(&b, w, O_SLOTADDR) || b.insts[w as usize].a != init_slot) {
                                init_clean = false;
                            }
                            if run_calls.len() == 0 {
                                run_pure_bytes = sym == ps.push_bytes && (tmp_buf.len() > 1 || tmp_buf.len() == 1 && ps.push_byte == NONE);
                            } else {
                                run_pure_bytes = false;
                            }
                            run_buf.push_str(&tmp_buf);
                            run_calls.push(i);
                            continue;
                        }
                        if (sym == ps.pw_finish || sym == ps.pw_finish_ln) && t.aux == 1 {
                            let w = b.pool[t.c as usize];
                            let same_init = init_slot != NONE && init_clean && init_has_len && init_has_err && is_op(
                                &b,
                                w,
                                O_SLOTADDR,
                            ) && b.insts[w as usize].a == init_slot;
                            let full_const = same_init && dyn_call == NONE && (run_w == VNONE || run_w == w);
                            let write_sym = ast::pick(init_err != 0, ps.write_err, ps.write_out);
                            if full_const && write_sym != NONE {
                                if sym == ps.pw_finish_ln {
                                    run_buf.push_byte(10u8);
                                }
                                if run_buf.len() == 0 {
                                    for q in 0..init_insts.len() {
                                        o.repl[init_insts[q] as usize] = DROPPED;
                                    }
                                    for q in 0..run_calls.len() {
                                        o.repl[run_calls[q] as usize] = DROPPED;
                                    }
                                    o.repl[i as usize] = DROPPED;
                                    any = true;
                                } else {
                                    let d = pb_rodata(pk, &run_buf);
                                    if d != NONE {
                                        for q in 0..init_insts.len() {
                                            o.repl[init_insts[q] as usize] = DROPPED;
                                        }
                                        for q in 0..run_calls.len() {
                                            o.repl[run_calls[q] as usize] = DROPPED;
                                        }
                                        let dr = b.ref_sym(d);
                                        let vp = o.before(
                                            &mut b,
                                            k,
                                            i,
                                            Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: dr, b: 0, c: VNONE },
                                        );
                                        let vn = o.before(&mut b, k, i, iconst(ptr_ty, run_buf.len() as u64));
                                        let parms: [u32; 2] = [T_PTR as u32, ptr_ty as u32];
                                        let sig = b.signature(parms, 2, false, T_NONE);
                                        let args = b.pool.len() as u32;
                                        b.pool.push(vp);
                                        b.pool.push(vn);
                                        let sr = b.ref_sym(write_sym);
                                        b.insts[i as usize] = Inst {
                                            op: O_CALL,
                                            ty: T_NONE,
                                            aux: 2,
                                            a: sr,
                                            b: sig,
                                            c: args,
                                        };
                                        any = true;
                                    }
                                }
                                run_w = VNONE;
                                run_calls.truncate(0);
                                run_buf.clear();
                                run_pure_bytes = false;
                                init_slot = NONE;
                                init_clean = false;
                                dyn_call = NONE;
                                init_insts.truncate(0);
                                continue;
                            }
                            let dyn_write = if sym == ps.pw_finish_ln {
                                ast::pick(init_err != 0, ps.write_err_ln, ps.write_out_ln)
                            } else {
                                write_sym
                            };
                            if same_init && dyn_call != NONE && run_calls.len() == 0 && dyn_write != NONE {
                                for q in 0..init_insts.len() {
                                    o.repl[init_insts[q] as usize] = DROPPED;
                                }
                                o.repl[dyn_call as usize] = DROPPED;
                                let parms: [u32; 2] = [T_PTR as u32, ptr_ty as u32];
                                let sig = b.signature(parms, 2, false, T_NONE);
                                let args = b.pool.len() as u32;
                                b.pool.push(dyn_ptr);
                                b.pool.push(dyn_len);
                                let sr = b.ref_sym(dyn_write);
                                b.insts[i as usize] = Inst { op: O_CALL, ty: T_NONE, aux: 2, a: sr, b: sig, c: args };
                                any = true;
                                run_w = VNONE;
                                run_calls.truncate(0);
                                run_buf.clear();
                                run_pure_bytes = false;
                                init_slot = NONE;
                                init_clean = false;
                                dyn_call = NONE;
                                init_insts.truncate(0);
                                continue;
                            }
                            if sym == ps.pw_finish_ln && ps.pw_finish != NONE && run_w == w && run_calls.len() != 0 && run_buf.len() < MAX_PB_FOLD_BYTES && ps.push_bytes != NONE {
                                run_buf.push_byte(10u8);
                                run_pure_bytes = false;
                                pb_flush_run(
                                    pk,
                                    o,
                                    &mut b,
                                    k,
                                    &ps,
                                    ptr_ty,
                                    &mut run_w,
                                    &mut run_calls,
                                    &mut run_buf,
                                    &mut run_pure_bytes,
                                    &mut any,
                                );
                                b.insts.index_mut(i as usize).a = b.ref_sym(ps.pw_finish);
                                any = true;
                            } else {
                                pb_flush_run(
                                    pk,
                                    o,
                                    &mut b,
                                    k,
                                    &ps,
                                    ptr_ty,
                                    &mut run_w,
                                    &mut run_calls,
                                    &mut run_buf,
                                    &mut run_pure_bytes,
                                    &mut any,
                                );
                            }
                            init_slot = NONE;
                            init_clean = false;
                            dyn_call = NONE;
                            init_insts.truncate(0);
                            continue;
                        }
                        // Dynamic single `push_bytes(w, p, n)` on a fresh buffer: hold for `finish`/`finish_ln`.
                        if sym == ps.push_bytes && t.aux == 3 && init_slot != NONE && init_clean && init_has_len && init_has_err && dyn_call == NONE && run_calls.len() == 0 {
                            let w = b.pool[t.c as usize];
                            if is_op(&b, w, O_SLOTADDR) && b.insts[w as usize].a == init_slot {
                                dyn_call = i;
                                dyn_ptr = b.pool[(t.c + 1) as usize];
                                dyn_len = b.pool[(t.c + 2) as usize];
                                continue;
                            }
                        }
                        // Direct `sugar_write_out_ln`/`sugar_write_err_ln` on constant rodata -> `sugar_write_out`/`sugar_write_err` with embedded `\n`.
                        if (sym == ps.write_out_ln || sym == ps.write_err_ln) && t.aux == 2 {
                            let wsym = ast::pick(sym == ps.write_err_ln, ps.write_err, ps.write_out);
                            if wsym != NONE {
                                let nopt = int_bits(&b, b.pool[(t.c + 1) as usize]);
                                if nopt.is_some() && nopt.unwrap() < MAX_PB_FOLD_BYTES as u64 {
                                    let n = nopt.unwrap() as i64;
                                    let mut ok_ro = n == 0;
                                    tmp_buf.clear();
                                    if n > 0 {
                                        let pa = b.pool[t.c as usize];
                                        let (di, off) = ro_span(pk, &b, pa, 0, n);
                                        if di != NONE {
                                            let d = pk.data[di as usize];
                                            for q in 0..n {
                                                let at = off + q;
                                                let bv: u8 = if at < d.nbytes as i64 {
                                                    pk.bytes[(d.bytes as i64 + at) as usize]
                                                } else {
                                                    0
                                                };
                                                tmp_buf.push_byte(bv);
                                            }
                                            ok_ro = true;
                                        } else if pb_slot_bytes(&b, ptr, &ps, bk.start, i, pa, n, &mut tmp_buf) {
                                            ok_ro = true;
                                        }
                                    }
                                    if ok_ro {
                                        pb_flush_run(
                                            pk,
                                            o,
                                            &mut b,
                                            k,
                                            &ps,
                                            ptr_ty,
                                            &mut run_w,
                                            &mut run_calls,
                                            &mut run_buf,
                                            &mut run_pure_bytes,
                                            &mut any,
                                        );
                                        tmp_buf.push_byte(10u8);
                                        let d = pb_rodata(pk, &tmp_buf);
                                        if d != NONE {
                                            let dr = b.ref_sym(d);
                                            let vp = o.before(
                                                &mut b,
                                                k,
                                                i,
                                                Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: dr, b: 0, c: VNONE },
                                            );
                                            let vn = o.before(&mut b, k, i, iconst(ptr_ty, tmp_buf.len() as u64));
                                            let parms: [u32; 2] = [T_PTR as u32, ptr_ty as u32];
                                            let sig = b.signature(parms, 2, false, T_NONE);
                                            let args = b.pool.len() as u32;
                                            b.pool.push(vp);
                                            b.pool.push(vn);
                                            let sr = b.ref_sym(wsym);
                                            b.insts[i as usize] = Inst {
                                                op: O_CALL,
                                                ty: T_NONE,
                                                aux: 2,
                                                a: sr,
                                                b: sig,
                                                c: args,
                                            };
                                            any = true;
                                        }
                                        init_clean = false;
                                        dyn_call = NONE;
                                        continue;
                                    }
                                }
                            }
                        }
                        // Dynamic print call or unrelated side-effecting call.
                        pb_flush_run(
                            pk,
                            o,
                            &mut b,
                            k,
                            &ps,
                            ptr_ty,
                            &mut run_w,
                            &mut run_calls,
                            &mut run_buf,
                            &mut run_pure_bytes,
                            &mut any,
                        );
                        init_clean = false;
                        dyn_call = NONE;
                        continue;
                    }
                    // Any other memory / control / potentially trapping instruction.
                    pb_flush_run(
                        pk,
                        o,
                        &mut b,
                        k,
                        &ps,
                        ptr_ty,
                        &mut run_w,
                        &mut run_calls,
                        &mut run_buf,
                        &mut run_pure_bytes,
                        &mut any,
                    );
                    init_slot = NONE;
                    init_clean = false;
                    dyn_call = NONE;
                    init_insts.truncate(0);
                }
                pb_flush_run(
                    pk,
                    o,
                    &mut b,
                    k,
                    &ps,
                    ptr_ty,
                    &mut run_w,
                    &mut run_calls,
                    &mut run_buf,
                    &mut run_pure_bytes,
                    &mut any,
                );
            }
            if any {
                o.rebuild(pk, &mut b);
                let _ = o.run(pk, &mut b, true);
            }
        }

        let any_coal = if any || out_writes >= 2 || err_writes >= 2 {
            pb_coalesce_writes(pk, o, &mut b, ow.unit, &ps, ptr_ty, &mut run_calls, &mut run_buf, &mut tmp_buf)
        } else {
            false
        };
        if any_coal {
            o.rebuild(pk, &mut b);
            let _ = o.run(pk, &mut b, true);
        }
        if any || any_coal {
            if snap.is_some() {
                pre.set(j, snap);
            }
            o.estimate(pk, &mut b);
        }
        o.forget();
        pk.bodies[j] = b;
    }
}

const MAX_STR_FOLD_BYTES: usize = 4096;

pub(module) struct StringSyms {
    pub(module) push_bytes: u32,
    pub(module) push_str: u32,
    pub(module) push_byte: u32,
    pub(module) push_i64: u32,
    pub(module) push_u64: u32,
    pub(module) push_f64: u32,
    pub(module) push_f64_prec: u32,
    pub(module) push_hex: u32,
    pub(module) push_hex_i64: u32,
    pub(module) push_bin: u32,
    pub(module) fmt_byte_in: u32,
    pub(module) fmt_lit_in: u32,
    pub(module) fmt_str_in: u32,
    pub(module) fmt_i64_in: u32,
    pub(module) fmt_u64_in: u32,
    pub(module) fmt_isize_in: u32,
    pub(module) fmt_usize_in: u32,
    pub(module) fmt_f64_in: u32,
    pub(module) fmt_f64_prec_in: u32,
    pub(module) fmt_bool_in: u32,
    pub(module) fmt_char_in: u32,
    pub(module) from_global: u32,
    pub(module) from_str: u32,
    pub(module) free_sized: u32,
}

extend StringSyms {
    pub(module) const fn empty() StringSyms {
        return StringSyms {
            push_bytes: NONE,
            push_str: NONE,
            push_byte: NONE,
            push_i64: NONE,
            push_u64: NONE,
            push_f64: NONE,
            push_f64_prec: NONE,
            push_hex: NONE,
            push_hex_i64: NONE,
            push_bin: NONE,
            fmt_byte_in: NONE,
            fmt_lit_in: NONE,
            fmt_str_in: NONE,
            fmt_i64_in: NONE,
            fmt_u64_in: NONE,
            fmt_isize_in: NONE,
            fmt_usize_in: NONE,
            fmt_f64_in: NONE,
            fmt_f64_prec_in: NONE,
            fmt_bool_in: NONE,
            fmt_char_in: NONE,
            from_global: NONE,
            from_str: NONE,
            free_sized: NONE,
        };
    }

    const fn collect(pk: &Package) StringSyms {
        let mut ss = StringSyms::empty();
        for s in 0..pk.syms.len() as u32 {
            let y = pk.syms[s as usize];
            if y.kind != SK_FUNC {
                continue;
            }
            let nm = pk.spell(y.name);
            if nm == "String__push_bytes" {
                ss.push_bytes = s;
            } else if nm == "String__push_str" {
                ss.push_str = s;
            } else if nm == "String__push_byte" {
                ss.push_byte = s;
            } else if nm == "String__push_i64" {
                ss.push_i64 = s;
            } else if nm == "String__push_u64" {
                ss.push_u64 = s;
            } else if nm == "String__push_f64" {
                ss.push_f64 = s;
            } else if nm == "String__push_f64_prec" {
                ss.push_f64_prec = s;
            } else if nm == "String__push_hex" {
                ss.push_hex = s;
            } else if nm == "String__push_hex_i64" {
                ss.push_hex_i64 = s;
            } else if nm == "String__push_bin" {
                ss.push_bin = s;
            } else if nm == "sugar_fmt_byte_in" {
                ss.fmt_byte_in = s;
            } else if nm == "sugar_fmt_lit_in" {
                ss.fmt_lit_in = s;
            } else if nm == "sugar_fmt_str_in" {
                ss.fmt_str_in = s;
            } else if nm == "sugar_fmt_i64_in" {
                ss.fmt_i64_in = s;
            } else if nm == "sugar_fmt_u64_in" {
                ss.fmt_u64_in = s;
            } else if nm == "sugar_fmt_isize_in" {
                ss.fmt_isize_in = s;
            } else if nm == "sugar_fmt_usize_in" {
                ss.fmt_usize_in = s;
            } else if nm == "sugar_fmt_f64_in" {
                ss.fmt_f64_in = s;
            } else if nm == "sugar_fmt_f64_prec_in" {
                ss.fmt_f64_prec_in = s;
            } else if nm == "sugar_fmt_bool_in" {
                ss.fmt_bool_in = s;
            } else if nm == "sugar_fmt_char_in" {
                ss.fmt_char_in = s;
            } else if nm == "String__from__Global" || nm == "String__from" {
                ss.from_global = s;
            } else if nm == "String__from_str" {
                ss.from_str = s;
            } else if nm == "sc_lk_free_sized" {
                ss.free_sized = s;
            }
        }
        return ss;
    }

    const fn any_push(self: &Self) bool {
        return self.push_bytes != NONE || self.push_str != NONE || self.push_byte != NONE || self.push_i64 != NONE || self.push_u64 != NONE || self.push_f64 != NONE || self.push_f64_prec != NONE || self.push_hex != NONE || self.push_hex_i64 != NONE || self.push_bin != NONE || self.fmt_byte_in != NONE || self.fmt_lit_in != NONE || self.fmt_str_in != NONE || self.fmt_i64_in != NONE || self.fmt_u64_in != NONE || self.fmt_isize_in != NONE || self.fmt_usize_in != NONE || self.fmt_f64_in != NONE || self.fmt_f64_prec_in != NONE || self.fmt_bool_in != NONE || self.fmt_char_in != NONE || self.from_global != NONE || self.from_str != NONE || self.free_sized != NONE;
    }

    const fn is_from(self: &Self, sym: u32) bool {
        return sym != NONE && (sym == self.from_global || sym == self.from_str);
    }

    const fn is_push(self: &Self, sym: u32) bool {
        if sym == NONE {
            return false;
        }
        return sym == self.push_bytes || sym == self.push_str || sym == self.push_byte || sym == self.push_i64 || sym == self.push_u64 || sym == self.push_f64 || sym == self.push_f64_prec || sym == self.push_hex || sym == self.push_hex_i64 || sym == self.push_bin || sym == self.fmt_byte_in || sym == self.fmt_lit_in || sym == self.fmt_str_in || sym == self.fmt_i64_in || sym == self.fmt_u64_in || sym == self.fmt_isize_in || sym == self.fmt_usize_in || sym == self.fmt_f64_in || sym == self.fmt_f64_prec_in || sym == self.fmt_bool_in || sym == self.fmt_char_in;
    }
}

const fn sb_is_slot(b: &Body, v: Value, s: u32) bool {
    return is_op(b, v, O_SLOTADDR) && b.insts[v as usize].a == s;
}

fn sb_ro_slice(pk: &Package, b: &Body, k_start: u32, at_inst: u32, sp: Value, out: &mut String) bool {
    let ptr = pk.ptr_bytes;
    if is_op(b, sp, O_SLOTADDR) {
        let sl = b.insts[sp as usize].a;
        let mut p_v = VNONE;
        let mut l_v = VNONE;
        let mut j = at_inst;
        let mut stp: u32 = 0;
        while j > k_start && stp < 32 && (p_v == VNONE || l_v == VNONE) {
            j -= 1;
            stp += 1;
            let u = b.insts[j as usize];
            if u.op == O_STORE && (u.aux & MEM_VOLATILE) == 0 && is_op(b, u.a, O_SLOTADDR) {
                if b.insts[u.a as usize].a != sl {
                    continue;
                }
                let so = (u.c as i32) as i64;
                if so == 0 && p_v == VNONE {
                    p_v = u.b;
                } else if so == ptr as i64 && l_v == VNONE {
                    l_v = u.b;
                } else {
                    return false;
                }
                continue;
            }
            if (op_flags(u.op) & OF_MEM_WRITE) != 0 && !(u.op == O_SYS && sys_is_prefetch(u.aux)) {
                return false;
            }
        }
        if p_v == VNONE || l_v == VNONE {
            return false;
        }
        let nopt = int_bits(b, l_v);
        if nopt.is_none() || nopt.unwrap() > MAX_STR_FOLD_BYTES as u64 {
            return false;
        }
        let n = nopt.unwrap() as i64;
        if n == 0 {
            return true;
        }
        let (di, off) = ro_span(pk, b, p_v, 0, n);
        if di == NONE {
            return false;
        }
        let d = pk.data[di as usize];
        for q in 0..n {
            let at = off + q;
            let bv: u8 = if at < d.nbytes as i64 {
                pk.bytes[(d.bytes as i64 + at) as usize]
            } else {
                0
            };
            out.push_byte(bv);
        }
        return true;
    }
    if !is_op(b, sp, O_SYMADDR) {
        return false;
    }
    let sym = b.syms[b.insts[sp as usize].a as usize];
    let y = pk.syms[sym as usize];
    if y.kind != SK_DATA || y.def == NONE {
        return false;
    }
    let d = pk.data[y.def as usize];
    if !d.readonly || d.size < 2 * ptr {
        return false;
    }
    let mut len: u64 = 0;
    for q in 0..ptr as usize {
        let at = ptr as usize + q;
        let bv: u8 = if at < d.nbytes as usize {
            pk.bytes[d.bytes as usize + at]
        } else {
            0
        };
        len |= bv as u64 << (q * 8) as u64;
    }
    if len > MAX_STR_FOLD_BYTES as u64 {
        return false;
    }
    if len == 0 {
        return true;
    }
    let mut found = false;
    let mut target_sym = NONE;
    let mut addend: i64 = 0;
    for q in 0..d.nrelocs as usize {
        let r = pk.relocs[d.relocs as usize + q];
        if r.offset == 0 {
            found = true;
            target_sym = r.sym;
            addend = r.addend;
            break;
        }
    }
    if !found || target_sym == NONE {
        return false;
    }
    let y2 = pk.syms[target_sym as usize];
    if y2.kind != SK_DATA || y2.def == NONE {
        return false;
    }
    let d2 = pk.data[y2.def as usize];
    if !d2.readonly || addend < 0 || addend + len as i64 > d2.size as i64 {
        return false;
    }
    for q in 0..len as i64 {
        let at = addend + q;
        let bv: u8 = if at < d2.nbytes as i64 {
            pk.bytes[(d2.bytes as i64 + at) as usize]
        } else {
            0
        };
        out.push_byte(bv);
    }
    return true;
}

fn sb_format_scalar(ss: &StringSyms, sym: u32, ptr_bytes: u32, a1: u64, has_a2: bool, a2: u64, out: &mut String) bool {
    if sym == ss.push_byte || sym == ss.fmt_byte_in || sym == ss.fmt_char_in {
        if has_a2 {
            return false;
        }
        out.push_byte((a1 & 0xFF) as u8);
        return true;
    }
    if sym == ss.push_i64 || sym == ss.fmt_i64_in || sym == ss.fmt_isize_in {
        if has_a2 {
            return false;
        }
        let v: i64 = if sym == ss.fmt_isize_in && ptr_bytes == 4 {
            a1 as i32
        } else {
            a1 as i64
        };
        out.push_i64(v);
        return true;
    }
    if sym == ss.push_u64 || sym == ss.fmt_u64_in || sym == ss.fmt_usize_in {
        if has_a2 {
            return false;
        }
        let v: u64 = if sym == ss.fmt_usize_in && ptr_bytes == 4 {
            a1 & 0xFFFFFFFFu64
        } else {
            a1
        };
        out.push_u64(v);
        return true;
    }
    if sym == ss.push_f64 || sym == ss.fmt_f64_in {
        if has_a2 {
            return false;
        }
        let exp = a1 >> 52 & 0x7FF;
        let frac = a1 & 0x000F_FFFF_FFFF_FFFFu64;
        if exp == 0x7FF {
            if frac != 0 {
                out.push_str("nan");
                return true;
            }
            return false;
        }
        out.push_f64(f64::from_bits(a1));
        return true;
    }
    if sym == ss.push_f64_prec || sym == ss.fmt_f64_prec_in {
        if !has_a2 || a2 > 64 {
            return false;
        }
        let exp = a1 >> 52 & 0x7FF;
        let frac = a1 & 0x000F_FFFF_FFFF_FFFFu64;
        if exp == 0x7FF {
            if frac != 0 {
                out.push_str("nan");
                return true;
            }
            return false;
        }
        out.push_f64_prec(f64::from_bits(a1), a2 as u32);
        return true;
    }
    if sym == ss.fmt_bool_in {
        if has_a2 {
            return false;
        }
        if a1 != 0 {
            out.push_str("true");
        } else {
            out.push_str("false");
        }
        return true;
    }
    if sym == ss.push_hex {
        if !has_a2 {
            return false;
        }
        out.push_hex(a1, a2 != 0);
        return true;
    }
    if sym == ss.push_hex_i64 {
        if !has_a2 {
            return false;
        }
        out.push_hex_i64(a1 as i64, a2 != 0);
        return true;
    }
    if sym == ss.push_bin {
        if has_a2 {
            return false;
        }
        out.push_bin(a1);
        return true;
    }
    return false;
}

fn sb_try_static_push(pk: &Package, b: &Body, k_start: u32, at_inst: u32, t: Inst, ss: &StringSyms, out: &mut String) bool {
    out.clear();
    if t.op != O_CALL || t.aux < 2 || t.aux > 3 {
        return false;
    }
    let sym = b.syms[t.a as usize];
    let v1 = b.pool[(t.c + 1) as usize];
    if sym == ss.push_bytes || sym == ss.push_str || sym == ss.fmt_lit_in || sym == ss.fmt_str_in {
        if t.aux == 2 {
            return sb_ro_slice(pk, b, k_start, at_inst, v1, out);
        }
        let nopt = int_bits(b, b.pool[(t.c + 2) as usize]);
        if nopt.is_none() || nopt.unwrap() > MAX_STR_FOLD_BYTES as u64 {
            return false;
        }
        let n = nopt.unwrap() as i64;
        if n == 0 {
            return true;
        }
        let (di, off) = ro_span(pk, b, v1, 0, n);
        if di == NONE {
            return false;
        }
        let d = pk.data[di as usize];
        for q in 0..n {
            let at = off + q;
            let bv: u8 = if at < d.nbytes as i64 {
                pk.bytes[(d.bytes as i64 + at) as usize]
            } else {
                0
            };
            out.push_byte(bv);
        }
        return true;
    }
    let is_f64 = sym == ss.push_f64 || sym == ss.fmt_f64_in || sym == ss.push_f64_prec || sym == ss.fmt_f64_prec_in;
    let mut a1: u64 = 0;
    if is_f64 {
        if !pb_f64_const(b, v1, &mut a1) {
            return false;
        }
    } else {
        let c1 = int_bits(b, v1);
        if c1.is_none() {
            return false;
        }
        a1 = c1.unwrap();
    }
    let mut a2: u64 = 0;
    if t.aux == 3 {
        let c2 = int_bits(b, b.pool[(t.c + 2) as usize]);
        if c2.is_none() {
            return false;
        }
        a2 = c2.unwrap();
    }
    return sb_format_scalar(ss, sym, pk.ptr_bytes, a1, t.aux == 3, a2, out);
}

fn sb_try_eval_push(
    ev: &mut le::Eval,
    pk: &Package,
    bi: u32,
    b: &Body,
    t: Inst,
    ss: &StringSyms,
    max_len: usize,
    ws1: &mut Vector<u64>,
    ws2: &mut Vector<u64>,
    out: &mut String,
) bool {
    out.clear();
    if t.op != O_CALL || t.aux < 2 || t.aux > 3 {
        return false;
    }
    let sym = b.syms[t.a as usize];
    let v1 = b.pool[(t.c + 1) as usize];
    ev.region_read_val(pk, bi, v1, ws1);
    if ws1.len() != 1 {
        return false;
    }
    if sym == ss.push_bytes || sym == ss.push_str || sym == ss.fmt_lit_in || sym == ss.fmt_str_in {
        if t.aux == 2 {
            return ev.region_read_slice_struct(ws1[0], max_len as u64, out);
        }
        ev.region_read_val(pk, bi, b.pool[(t.c + 2) as usize], ws2);
        if ws2.len() != 1 || ws2[0] > max_len as u64 {
            return false;
        }
        return ev.region_read_bytes(ws1[0], ws2[0], out);
    }
    let mut a2: u64 = 0;
    if t.aux == 3 {
        ev.region_read_val(pk, bi, b.pool[(t.c + 2) as usize], ws2);
        if ws2.len() != 1 {
            return false;
        }
        a2 = ws2[0];
    }
    return sb_format_scalar(ss, sym, pk.ptr_bytes, ws1[0], t.aux == 3, a2, out);
}

/// Classify `O_ICMP` on `tag_load` (`load.i8 s + tag_off`): returns `1` for `is_heap` (`tag >= 128`),
/// `2` for `is_inline` (`tag < 128`), or `0` otherwise.
const fn sb_tag_cmp_kind(b: &Body, t: Inst, is_tag_load: &Vector<bool>) u8 {
    if t.op != O_ICMP {
        return 0;
    }
    let la = (t.a & (VPARAM | VFLAG)) == 0 && t.a as usize < is_tag_load.len() && is_tag_load[t.a as usize];
    let lb = (t.b & (VPARAM | VFLAG)) == 0 && t.b as usize < is_tag_load.len() && is_tag_load[t.b as usize];
    if la == lb {
        return 0;
    }
    let cv = int_bits(b, ast::pick(la, t.b, t.a));
    if cv.is_none() {
        return 0;
    }
    let c = (cv.unwrap() & 0xFF) as u8;
    let cc = t.aux;
    if la {
        if cc == C_UGE && c == 128 || cc == C_UGT && c == 127 || cc == C_SLT && c == 0 {
            return 1;
        }
        if cc == C_ULT && c == 128 || cc == C_ULE && c == 127 || cc == C_SGE && c == 0 {
            return 2;
        }
    } else {
        if cc == C_ULE && c == 128 || cc == C_ULT && c == 127 || cc == C_SGT && c == 0 {
            return 1;
        }
        if cc == C_UGT && c == 128 || cc == C_UGE && c == 127 || cc == C_SLE && c == 0 {
            return 2;
        }
    }
    return 0;
}

/// Check that `free_blk` is a pure `String::drop` heap-free block for slot `s` jumping to `cont_blk`.
const fn sb_check_free_blk(
    b: &Body,
    free_blk: u32,
    cont_blk: u32,
    s: u32,
    ptr: u32,
    ptr_ty: u8,
    free_sized: u32,
    o: &Opt,
    pred_blk: u32,
    tag_off: i64,
) bool {
    let fbk = b.blocks[free_blk as usize];
    if fbk.param_len != 0 || fbk.len == 0 {
        return false;
    }
    // Single predecessor: only the recognized drop branch enters `free_blk`.
    let fp0 = o.pred_at[free_blk as usize];
    let fp1 = o.pred_at[free_blk as usize + 1];
    if fp1 - fp0 != 1 || o.preds[fp0 as usize] != pred_blk {
        return false;
    }
    let end = fbk.start + fbk.len;
    let term = b.insts[(end - 1) as usize];
    let term_ok = if term.op == O_JMP && b.edge_target(term.a) == cont_blk && b.edge_nargs(term.a) == 0 {
        true
    } else if term.op == O_RET {
        let cbk = b.blocks[cont_blk as usize];
        if cbk.len == 1 {
            let ct = b.insts[cbk.start as usize];
            ct.op == O_RET && ct.a == term.a
        } else {
            false
        }
    } else {
        false
    };
    if !term_ok {
        return false;
    }
    for i in fbk.start..end - 1 {
        let t = b.insts[i as usize];
        if t.op == O_ICONST || t.op == O_SLOTADDR {
            continue;
        }
        if t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 && sb_is_slot(b, t.a, s) {
            let off = (t.c as i32) as i64;
            if off == 0 && t.ty == T_PTR || off == (2 * ptr) as i64 && t.ty == ptr_ty {
                continue;
            }
            return false;
        }
        if t.op == O_XOR || t.op == O_AND {
            continue;
        }
        if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 && sb_is_slot(b, t.a, s) {
            let off = (t.c as i32) as i64;
            if off == tag_off && int_bits(b, t.b) == Some(0u64) {
                continue;
            }
            return false;
        }
        if t.op == O_CALL && free_sized != NONE && b.syms[t.a as usize] == free_sized && t.aux == 2 {
            let a0 = b.pool[t.c as usize];
            if !is_op(b, a0, O_LOAD) || !sb_is_slot(b, b.insts[a0 as usize].a, s) || b.insts[a0 as usize].c as i32 != 0 {
                return false;
            }
            continue;
        }
        return false;
    }
    return true;
}

/// Fold constant-built local `String` slots (straight-line and counted/multi-block push loops).
/// Mode A replaces read-only `as_str()`/`len()`/`drop()` uses directly with `.rodata` + length
/// (eliminating the stack slot, all pushes, and heap drop for any length up to 4 KB).
/// Mode B materializes SSO constant bytes in place when `s` is later mutated or escapes and fits inline.
pub(package) fn fold_string_builders(pk: &mut Package, pre: &mut Vector<Option<Box<Body>>>, o: &mut Opt) {
    let ss = StringSyms::collect(pk);
    if !ss.any_push() {
        return;
    }
    let held = pk.held_bodies();
    let owner = pk.body_owners();
    let ptr = pk.ptr_bytes;
    let ptr_ty = ast::pick(ptr == 8, T_I64, T_I32);
    let ptr_al: u8 = ast::pick(ptr == 8, 3u8, 2u8);
    let slot_sz = 3 * ptr;
    let tag_off = (slot_sz - 1) as i64;

    let mut ev_opt: Option<le::Eval> = None;
    let mut es = Vector::<u32>::new();
    let mut us = Vector::<Value>::new();
    let mut chain = Vector::<u32>::new();
    let mut slot_bytes = Vector::<u8>::new();
    let mut slot_known = Vector::<bool>::new();
    let mut slot_off = Vector::<usize>::new();
    let mut track_slot = Vector::<bool>::new();
    let mut cbytes = Vector::<u8>::new();
    let mut wtmp = Vector::<u64>::new();
    let mut in_loop = Vector::<bool>::new();
    let mut blk_of_pc = Vector::<u32>::new();
    let mut ext_vals = Vector::<Value>::new();
    let mut ext_seen = Vector::<bool>::new();
    let mut slot_used_out = Vector::<bool>::new();
    let mut ws1 = Vector::<u64>::new();
    let mut ws2 = Vector::<u64>::new();
    let mut tmp_buf = String::new();
    let mut buf = String::new();

    o.has_csum.truncate(0);
    o.csums.truncate(0);

    for j in 0..held {
        if owner[j] == NONE || pk.bodies[j].naked || pk.bodies[j].ct || pk.bodies[j].insts.len() == 0 {
            continue;
        }
        let ow = pk.syms[owner[j] as usize];
        let mut has_from = false;
        if ss.from_global != NONE || ss.from_str != NONE {
            let b0 = &pk.bodies[j];
            for i in 0..b0.insts.len() {
                let t = b0.insts[i];
                if t.op == O_CALL && t.aux == 2 && t.ty == T_NONE && ss.is_from(b0.syms[t.a as usize]) {
                    has_from = true;
                    break;
                }
            }
        }
        let mut snap: Option<Box<Body>> = None;
        let mut body_changed = false;
        if has_from {
            let mut b = replace(pk.bodies.index_mut(j), Body::empty());
            o.forget();
            o.unit = ow.unit;
            o.tables(pk, &b, K_GRAPH);
            o.fresh(&b);
            let mut folded_from = false;
            for k in 0..b.blocks.len() as u32 {
                let bk = b.blocks[k as usize];
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    if t.op != O_CALL || t.aux != 2 || t.ty != T_NONE || !ss.is_from(b.syms[t.a as usize]) {
                        continue;
                    }
                    let ret = b.pool[t.b as usize + 2];
                    if (ret & AGG) == 0 || b.pool[(ret & ~AGG) as usize] != slot_sz {
                        continue;
                    }
                    let lit = b.pool[t.c as usize];
                    let dst = b.pool[(t.c + 1) as usize];
                    if b.type_of(lit) != T_PTR || b.type_of(dst) != T_PTR {
                        continue;
                    }
                    tmp_buf.clear();
                    if !sb_ro_slice(pk, &b, bk.start, i, lit, &mut tmp_buf) || tmp_buf.len() > (slot_sz - 1) as usize {
                        continue;
                    }
                    if !folded_from && pre.at(j).is_none() && snap.is_none() {
                        snap = Some(Box::new(b.compact()));
                    }
                    let mut raw: [u8; 24] = [0; 24];
                    let bs = tmp_buf.as_str();
                    for q in 0..bs.len() {
                        raw[q] = bs.byte_at(q);
                    }
                    raw[tag_off as usize] = bs.len() as u8;
                    for wi in 0..3usize {
                        let mut w: u64 = 0;
                        for q in 0..ptr as usize {
                            w |= raw[wi * ptr as usize + q] as u64 << (q * 8) as u64;
                        }
                        let vc = o.before(&mut b, k, i, iconst(ptr_ty, w));
                        let _ = o.before(
                            &mut b,
                            k,
                            i,
                            Inst { op: O_STORE, ty: T_NONE, aux: ptr_al, a: dst, b: vc, c: wi as u32 * ptr },
                        );
                    }
                    o.repl[i as usize] = DROPPED;
                    folded_from = true;
                }
            }
            if folded_from {
                o.rebuild(pk, &mut b);
                let _ = o.run(pk, &mut b, true);
                o.estimate(pk, &mut b);
                body_changed = true;
            }
            o.forget();
            pk.bodies[j] = b;
        }
        // Quick filter: body must have a `3*ptr`-byte slot and a `StringSyms` push call.
        let mut cand = false;
        {
            let b = &pk.bodies[j];
            let mut has_sz = false;
            for s in 0..b.slots.len() {
                if b.slots[s].size == slot_sz {
                    has_sz = true;
                    break;
                }
            }
            if has_sz {
                for i in 0..b.insts.len() {
                    let t = b.insts[i];
                    if t.op == O_CALL {
                        let sym = b.syms[t.a as usize];
                        if ss.is_push(sym) || ss.is_from(sym) || sym == ss.free_sized {
                            cand = true;
                            break;
                        }
                    }
                }
            }
        }
        if !cand {
            if body_changed && snap.is_some() {
                pre.set(j, snap);
            }
            continue;
        }
        if pre.at(j).is_none() && snap.is_none() {
            snap = Some(Box::new(pk.bodies[j].compact()));
        }

        for _round in 0..4usize {
            let mut rw_mode: u8 = 0; // 1 = Mode A (rodata), 2 = Mode B (SSO)
            let mut rw_slot: u32 = NONE;
            let mut rw_k_init: u32 = NONE;
            let mut rw_emit_i: u32 = NONE;
            let mut rw_ein: u32 = NONE;
            let mut rw_exit: u32 = NONE;
            let mut rw_exit_words = Vector::<Vector<u64>>::new();
            let mut rw_dead_inst = Vector::<bool>::new();
            let mut rw_ptr_sels = Vector::<u32>::new();
            let mut rw_len_sels = Vector::<u32>::new();
            let mut rw_drop_brs = Vector::<u32>::new();
            let mut rw_drop_edges = Vector::<u32>::new();
            let mut rw_tag_zstores = Vector::<u32>::new();
            let mut rw_buf = String::new();

            {
                let b = &pk.bodies[j];
                let nb = b.blocks.len();
                let ni = b.insts.len();
                let ns = b.slots.len();
                if nb == 0 || ni == 0 || ns == 0 {
                    break;
                }
                o.forget();
                o.unit = ow.unit;
                o.tables(pk, b, K_DOM);

                fill(&mut blk_of_pc, ni, NONE);
                for k in 0..nb {
                    let bk = b.blocks[k];
                    for i in bk.start..bk.start + bk.len {
                        blk_of_pc[i as usize] = k as u32;
                    }
                }

                // Try each `3*ptr`-byte slot `s`.
                for s in 0..ns as u32 {
                    if b.slots[s as usize].size != slot_sz {
                        continue;
                    }
                    // Find a unique block `k_init` where `s` is initialized via constant stores/memset/memcpy.
                    let mut init_blk = NONE;
                    let mut init_first: u32 = NONE;
                    let mut init_last: u32 = NONE;
                    let mut init_ok = true;
                    let mut s_bytes: [u8; 24] = [0; 24];
                    let mut s_known: [u8; 24] = [0; 24];
                    let mut dead_inst = Vector::<bool>::new();
                    let mut dead_blk = Vector::<bool>::new();
                    fill(&mut dead_inst, ni, false);
                    fill(&mut dead_blk, nb, false);
                    buf.clear();
                    let mut n_pushes: u32 = 0;
                    let mut has_init_val = false;
                    let mut folded_loop = false;
                    let mut loop_ein: u32 = NONE;
                    let mut loop_exit: u32 = NONE;
                    let mut loop_exit_words = Vector::<Vector<u64>>::new();
                    let mut after_blk: u32 = NONE;
                    let mut after_inst: u32 = NONE;

                    // Locate the first block containing a constant write to `s` (must dominate all other writes/pushes).
                    for k in 0..nb as u32 {
                        let bk = b.blocks[k as usize];
                        let mut saw_w = false;
                        for i in bk.start..bk.start + bk.len {
                            let t = b.insts[i as usize];
                            if t.op == O_CALL && t.aux == 2 && ss.is_from(b.syms[t.a as usize]) && sb_is_slot(
                                b,
                                b.pool[(t.c + 1) as usize],
                                s,
                            ) {
                                saw_w = true;
                                break;
                            }
                            if (t.op == O_STORE || t.op == O_MEMSET || t.op == O_MEMCPY) && (t.aux & MEM_VOLATILE) == 0 && sb_is_slot(
                                b,
                                t.a,
                                s,
                            ) {
                                // Ignore pure `store.i8 0, s + tag_off` when no other byte of `s` is written in `k`
                                // (that is a drop tag clear, not init).
                                if t.op == O_STORE && (t.c as i32) as i64 == tag_off && int_bits(b, t.b) == Some(0u64) {
                                    continue;
                                }
                                saw_w = true;
                                break;
                            }
                        }
                        if saw_w {
                            if init_blk == NONE {
                                init_blk = k;
                            } else {
                                init_ok = false;
                                break;
                            }
                        }
                    }
                    if !init_ok || init_blk == NONE {
                        continue;
                    }

                    // Scan `init_blk`: accumulate constant init writes to `s`, then consecutive constant pushes on `s`.
                    let bk = b.blocks[init_blk as usize];
                    let end_i = bk.start + bk.len;
                    let mut stopped_at: u32 = end_i;
                    let mut last_build_i: u32 = NONE;
                    let mut scan_ok = true;
                    for i in bk.start..end_i {
                        let t = b.insts[i as usize];
                        if i == end_i - 1 {
                            break;
                        }
                        if !has_init_val && init_first == NONE && t.op == O_CALL && t.aux == 2 && ss.is_from(
                            b.syms[t.a as usize],
                        ) && sb_is_slot(b, b.pool[(t.c + 1) as usize], s) {
                            tmp_buf.clear();
                            if !sb_ro_slice(pk, b, bk.start, i, b.pool[t.c as usize], &mut tmp_buf) || tmp_buf.len() > MAX_STR_FOLD_BYTES {
                                scan_ok = false;
                                break;
                            }
                            buf.push_str(&tmp_buf);
                            has_init_val = true;
                            init_first = i;
                            init_last = i;
                            last_build_i = i;
                            dead_inst[i as usize] = true;
                            n_pushes += 1;
                            continue;
                        }
                        if !has_init_val && (t.op == O_STORE || t.op == O_MEMSET || t.op == O_MEMCPY) && (t.aux & MEM_VOLATILE) == 0 && sb_is_slot(
                            b,
                            t.a,
                            s,
                        ) {
                            let mut wb_ok = false;
                            if t.op == O_STORE {
                                let off = (t.c as i32) as i64;
                                let sz = type_bytes(b.type_of(t.b), ptr) as i64;
                                if sz > 0 && off >= 0 && off + sz <= slot_sz as i64 {
                                    let c = int_bits(b, t.b);
                                    if c.is_some() {
                                        let v = c.unwrap();
                                        for q in 0..sz as usize {
                                            s_bytes[off as usize + q] = (v >> (q * 8) as u64 & 0xFF) as u8;
                                            s_known[off as usize + q] = 1;
                                        }
                                        wb_ok = true;
                                    }
                                }
                            } else if t.op == O_MEMSET {
                                let cb = int_bits(b, t.b);
                                let cn = int_bits(b, t.c);
                                if cb.is_some() && cn.is_some() && cn.unwrap() <= slot_sz as u64 {
                                    let bv = (cb.unwrap() & 0xFF) as u8;
                                    for q in 0..cn.unwrap() as usize {
                                        s_bytes[q] = bv;
                                        s_known[q] = 1;
                                    }
                                    wb_ok = true;
                                }
                            } else if t.op == O_MEMCPY {
                                let cn = int_bits(b, t.c);
                                if cn.is_some() && cn.unwrap() <= slot_sz as u64 {
                                    let n = cn.unwrap() as i64;
                                    let (di, roff) = ro_span(pk, b, t.b, 0, n);
                                    if di != NONE {
                                        let d = pk.data[di as usize];
                                        for q in 0..n as usize {
                                            let at = roff + q as i64;
                                            s_bytes[q] = if at < d.nbytes as i64 {
                                                pk.bytes[(d.bytes as i64 + at) as usize]
                                            } else {
                                                0
                                            };
                                            s_known[q] = 1;
                                        }
                                        wb_ok = true;
                                    }
                                }
                            }
                            if !wb_ok {
                                scan_ok = false;
                                break;
                            }
                            if init_first == NONE {
                                init_first = i;
                            }
                            init_last = i;
                            last_build_i = i;
                            dead_inst[i as usize] = true;
                            continue;
                        }
                        if init_first == NONE {
                            continue;
                        }
                        // Check if `t` touches `s`.
                        if t.op == O_CALL && t.aux >= 1 && sb_is_slot(b, b.pool[t.c as usize], s) {
                            // Finalize initial SSO bytes before first push.
                            if !has_init_val {
                                if s_known[tag_off as usize] == 0 {
                                    scan_ok = false;
                                    break;
                                }
                                let tag = s_bytes[tag_off as usize];
                                if tag >= 128 || tag as u32 > slot_sz - 1 {
                                    scan_ok = false;
                                    break;
                                }
                                for q in 0..tag as usize {
                                    if s_known[q] == 0 {
                                        scan_ok = false;
                                        break;
                                    }
                                    buf.push_byte(s_bytes[q]);
                                }
                                if !scan_ok {
                                    break;
                                }
                                has_init_val = true;
                            }
                            let sym = b.syms[t.a as usize];
                            if ss.is_push(sym) && sb_try_static_push(pk, b, bk.start, i, t, &ss, &mut tmp_buf) && buf.len() + tmp_buf.len() <= MAX_STR_FOLD_BYTES {
                                buf.push_str(&tmp_buf);
                                dead_inst[i as usize] = true;
                                last_build_i = i;
                                n_pushes += 1;
                                continue;
                            }
                            stopped_at = i;
                            break;
                        }
                        // Any other use of `s` ends the straight-line build sequence.
                        lv::uses(b, t, &mut us);
                        let mut uses_s = false;
                        for q in 0..us.len() {
                            if sb_is_slot(b, us[q], s) {
                                uses_s = true;
                                break;
                            }
                        }
                        if uses_s {
                            stopped_at = i;
                            break;
                        }
                    }
                    if !scan_ok || init_first == NONE {
                        continue;
                    }
                    if !has_init_val {
                        if s_known[tag_off as usize] == 0 {
                            continue;
                        }
                        let tag = s_bytes[tag_off as usize];
                        if tag >= 128 || tag as u32 > slot_sz - 1 {
                            continue;
                        }
                        let mut ok_init = true;
                        for q in 0..tag as usize {
                            if s_known[q] == 0 {
                                ok_init = false;
                                break;
                            }
                            buf.push_byte(s_bytes[q]);
                        }
                        if !ok_init {
                            continue;
                        }
                        has_init_val = true;
                    }

                    // If the build ran cleanly to the terminator of `init_blk`, check for a following pure String-push loop `L`.
                    if stopped_at == end_i {
                        let term = b.insts[(end_i - 1) as usize];
                        if term.op == O_JMP {
                            let e_in = term.a;
                            let h = b.edge_target(e_in);
                            let mut has_be = false;
                            if h != init_blk && o.dominates(init_blk, h) {
                                for q in o.pred_at[h as usize]..o.pred_at[h as usize + 1] {
                                    let p = o.preds[q as usize];
                                    if o.dominates(h, p) {
                                        has_be = true;
                                        break;
                                    }
                                }
                            }
                            if has_be {
                                // Collect natural loop `L` headed by `h`.
                                fill(&mut in_loop, nb, false);
                                in_loop[h as usize] = true;
                                let mut stack = Vector::<u32>::new();
                                for q in o.pred_at[h as usize]..o.pred_at[h as usize + 1] {
                                    let p = o.preds[q as usize];
                                    if o.dominates(h, p) && !in_loop[p as usize] {
                                        in_loop[p as usize] = true;
                                        stack.push(p);
                                    }
                                }
                                while stack.len() != 0 {
                                    let x = stack.pop().unwrap();
                                    for q in o.pred_at[x as usize]..o.pred_at[x as usize + 1] {
                                        let p = o.preds[q as usize];
                                        if !in_loop[p as usize] {
                                            in_loop[p as usize] = true;
                                            stack.push(p);
                                        }
                                    }
                                }
                                // Verify single entry `init_blk -> h` and only pure ops + StringSyms pushes to `s` inside `L`.
                                let mut loop_ok = true;
                                let mut has_push_in_loop = false;
                                for k in 0..nb as u32 {
                                    if !in_loop[k as usize] {
                                        continue;
                                    }
                                    for q in o.pred_at[k as usize]..o.pred_at[k as usize + 1] {
                                        let p = o.preds[q as usize];
                                        if !in_loop[p as usize] && (k != h || p != init_blk) {
                                            loop_ok = false;
                                            break;
                                        }
                                    }
                                    if !loop_ok {
                                        break;
                                    }
                                }
                                ext_vals.truncate(0);
                                fill(&mut ext_seen, ni, false);
                                fill(&mut track_slot, ns, false);
                                if loop_ok {
                                    let n_ext = b.edge_nargs(e_in);
                                    for x in 0..n_ext {
                                        let v = b.edge_arg(e_in, x);
                                        if (v & (VPARAM | VFLAG)) != 0 || sb_is_slot(b, v, s) {
                                            loop_ok = false;
                                            break;
                                        }
                                        if !ecl_ext_ok(pk, b, v, &mut track_slot, 0) {
                                            loop_ok = false;
                                            break;
                                        }
                                        if !ext_seen[v as usize] {
                                            ext_seen[v as usize] = true;
                                            ext_vals.push(v);
                                        }
                                    }
                                }
                                if loop_ok {
                                    for k in 0..nb as u32 {
                                        if !in_loop[k as usize] {
                                            continue;
                                        }
                                        let lbk = b.blocks[k as usize];
                                        for i in lbk.start..lbk.start + lbk.len {
                                            let t = b.insts[i as usize];
                                            if t.op == O_CALL {
                                                if t.aux < 2 || !sb_is_slot(b, b.pool[t.c as usize], s) || !ss.is_push(
                                                    b.syms[t.a as usize],
                                                ) {
                                                    loop_ok = false;
                                                    break;
                                                }
                                                has_push_in_loop = true;
                                                for q in 1..t.aux {
                                                    let v = b.pool[(t.c + q) as usize];
                                                    if sb_is_slot(b, v, s) {
                                                        loop_ok = false;
                                                        break;
                                                    }
                                                    if (v & VPARAM) != 0 {
                                                        let pb = o.pblock[(v & ~VPARAM) as usize];
                                                        if pb == NONE || !in_loop[pb as usize] {
                                                            loop_ok = false;
                                                            break;
                                                        }
                                                        continue;
                                                    }
                                                    if (v & VFLAG) != 0 {
                                                        let fi = (v & ~VFLAG) as usize;
                                                        if fi >= ni || !in_loop[blk_of_pc[fi] as usize] {
                                                            loop_ok = false;
                                                            break;
                                                        }
                                                        continue;
                                                    }
                                                    if !in_loop[blk_of_pc[v as usize] as usize] {
                                                        if !ecl_ext_ok(pk, b, v, &mut track_slot, 0) {
                                                            loop_ok = false;
                                                            break;
                                                        }
                                                        if !ext_seen[v as usize] {
                                                            ext_seen[v as usize] = true;
                                                            ext_vals.push(v);
                                                        }
                                                    }
                                                }
                                                if !loop_ok {
                                                    break;
                                                }
                                                continue;
                                            }
                                            if !ecl_loop_op_ok(pk, b, t) {
                                                loop_ok = false;
                                                break;
                                            }
                                            lv::uses_edges(b, t, &mut us);
                                            for q in 0..us.len() {
                                                let v = us[q];
                                                if sb_is_slot(b, v, s) {
                                                    loop_ok = false;
                                                    break;
                                                }
                                                if (v & VPARAM) != 0 {
                                                    let pb = o.pblock[(v & ~VPARAM) as usize];
                                                    if pb == NONE || !in_loop[pb as usize] {
                                                        loop_ok = false;
                                                        break;
                                                    }
                                                    continue;
                                                }
                                                if (v & VFLAG) != 0 {
                                                    let fi = (v & ~VFLAG) as usize;
                                                    if fi >= ni || !in_loop[blk_of_pc[fi] as usize] {
                                                        loop_ok = false;
                                                        break;
                                                    }
                                                    continue;
                                                }
                                                if !in_loop[blk_of_pc[v as usize] as usize] {
                                                    if !ecl_ext_ok(pk, b, v, &mut track_slot, 0) {
                                                        loop_ok = false;
                                                        break;
                                                    }
                                                    if !ext_seen[v as usize] {
                                                        ext_seen[v as usize] = true;
                                                        ext_vals.push(v);
                                                    }
                                                }
                                            }
                                            if !loop_ok {
                                                break;
                                            }
                                        }
                                        if !loop_ok {
                                            break;
                                        }
                                    }
                                }
                                // Check no loop-defined value is used outside `L` (and track which other slots are used outside `L`).
                                fill(&mut slot_used_out, ns, false);
                                if loop_ok && has_push_in_loop {
                                    for k in 0..nb as u32 {
                                        if in_loop[k as usize] {
                                            continue;
                                        }
                                        let obk = b.blocks[k as usize];
                                        for i in obk.start..obk.start + obk.len {
                                            let t = b.insts[i as usize];
                                            lv::uses_edges(b, t, &mut us);
                                            for q in 0..us.len() {
                                                let v = us[q];
                                                if (v & VPARAM) != 0 {
                                                    let pb = o.pblock[(v & ~VPARAM) as usize];
                                                    if pb != NONE && in_loop[pb as usize] {
                                                        loop_ok = false;
                                                        break;
                                                    }
                                                    continue;
                                                }
                                                if (v & VFLAG) != 0 {
                                                    let fi = (v & ~VFLAG) as usize;
                                                    if fi < ni && in_loop[blk_of_pc[fi] as usize] {
                                                        loop_ok = false;
                                                        break;
                                                    }
                                                    continue;
                                                }
                                                if in_loop[blk_of_pc[v as usize] as usize] {
                                                    loop_ok = false;
                                                    break;
                                                }
                                                if is_op(b, v, O_SLOTADDR) {
                                                    slot_used_out[b.insts[v as usize].a as usize] = true;
                                                }
                                            }
                                            if !loop_ok {
                                                break;
                                            }
                                        }
                                        if !loop_ok {
                                            break;
                                        }
                                    }
                                }

                                // Step `Eval` through `L`, intercepting `StringSyms` push calls on `s`.
                                if loop_ok && has_push_in_loop {
                                    if ev_opt.is_none() {
                                        ev_opt = Some(le::Eval::new_region(pk));
                                    }
                                    let ev = ev_opt.as_mut().unwrap();
                                    let mut eval_ok = ev.region_begin(pk, j as u32, &track_slot);
                                    // If `init_blk` is reachable via a straight-line chain from `b0`, seed constant bytes of other tracked stack slots.
                                    if eval_ok {
                                        let mut any_track = false;
                                        for os in 0..ns {
                                            if os as u32 != s && track_slot[os] {
                                                any_track = true;
                                                break;
                                            }
                                        }
                                        if any_track {
                                            chain.truncate(0);
                                            let mut cur = init_blk;
                                            let mut ch_ok = true;
                                            while cur != 0 {
                                                let cp0 = o.pred_at[cur as usize];
                                                let cp1 = o.pred_at[cur as usize + 1];
                                                if cp1 - cp0 != 1 {
                                                    ch_ok = false;
                                                    break;
                                                }
                                                let p = o.preds[cp0 as usize];
                                                let pbk = b.blocks[p as usize];
                                                if pbk.len == 0 || b.insts[(pbk.start + pbk.len - 1) as usize].op != O_JMP {
                                                    ch_ok = false;
                                                    break;
                                                }
                                                chain.push(cur);
                                                cur = p;
                                                if chain.len() > nb {
                                                    ch_ok = false;
                                                    break;
                                                }
                                            }
                                            if ch_ok {
                                                chain.push(0);
                                                let mut ci: usize = 0;
                                                let mut cj: usize = chain.len() - 1;
                                                while ci < cj {
                                                    let tmp = chain[ci];
                                                    chain[ci] = chain[cj];
                                                    chain[cj] = tmp;
                                                    ci += 1;
                                                    cj -= 1;
                                                }
                                                let mut tot_sz: usize = 0;
                                                fill(&mut slot_off, ns, usize::MAX);
                                                for os in 0..ns {
                                                    if os as u32 == s || !track_slot[os] {
                                                        continue;
                                                    }
                                                    let sz = b.slots[os].size as usize;
                                                    if sz <= CONST_SLOT_BYTES as usize {
                                                        slot_off[os] = tot_sz;
                                                        tot_sz += sz;
                                                    }
                                                }
                                                fill(&mut slot_bytes, tot_sz, 0u8);
                                                fill(&mut slot_known, tot_sz, false);
                                                for cix in 0..chain.len() {
                                                    let cbk = b.blocks[chain[cix] as usize];
                                                    for ii in cbk.start..cbk.start + cbk.len {
                                                        let ct = b.insts[ii as usize];
                                                        if ct.op == O_STORE && (ct.aux & MEM_VOLATILE) == 0 && is_op(
                                                            b,
                                                            ct.a,
                                                            O_SLOTADDR,
                                                        ) {
                                                            let os = b.insts[ct.a as usize].a as usize;
                                                            if os < ns && slot_off[os] != usize::MAX {
                                                                let base = slot_off[os];
                                                                let sz = b.slots[os].size as i64;
                                                                let off = (ct.c as i32) as i64;
                                                                if ecl_const_bytes(b, ct.b, ptr, &mut cbytes) && off >= 0 && off + cbytes.len() as i64 <= sz {
                                                                    for q in 0..cbytes.len() {
                                                                        slot_bytes[base + off as usize + q] = cbytes[q];
                                                                        slot_known[base + off as usize + q] = true;
                                                                    }
                                                                } else {
                                                                    for q in 0..sz as usize {
                                                                        slot_known[base + q] = false;
                                                                    }
                                                                }
                                                            }
                                                        } else if (op_flags(ct.op) & OF_MEM_WRITE) != 0 || ct.op == O_CALL || ct.op == O_CALLIND {
                                                            if ct.op == O_CALL && ct.aux >= 1 && sb_is_slot(
                                                                b,
                                                                b.pool[ct.c as usize],
                                                                s,
                                                            ) && ss.is_push(b.syms[ct.a as usize]) {
                                                                continue;
                                                            }
                                                            for os in 0..ns {
                                                                if slot_off[os] != usize::MAX {
                                                                    let base = slot_off[os];
                                                                    for q in 0..b.slots[os].size as usize {
                                                                        slot_known[base + q] = false;
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                                for os in 0..ns {
                                                    if slot_off[os] == usize::MAX {
                                                        continue;
                                                    }
                                                    let sz = b.slots[os].size as usize;
                                                    let base = slot_off[os];
                                                    ev.region_seed_slot(
                                                        os as u32,
                                                        slot_bytes[base..base + sz],
                                                        slot_known[base..base + sz],
                                                    );
                                                }
                                            }
                                        }
                                    }
                                    if eval_ok {
                                        for q in 0..ext_vals.len() {
                                            if !ecl_seed_ext(ev, pk, j as u32, b, ext_vals[q], ptr, &mut wtmp) {
                                                eval_ok = false;
                                                break;
                                            }
                                        }
                                    }
                                    if eval_ok {
                                        eval_ok = ev.region_take_edge(pk, j as u32, e_in);
                                    }
                                    let saved_buf_len = buf.len();
                                    let mut ex = NONE;
                                    while eval_ok && ev.region_ok() {
                                        let pc = ev.region_pc() as usize;
                                        if pc >= blk_of_pc.len() {
                                            eval_ok = false;
                                            break;
                                        }
                                        let cur_blk = blk_of_pc[pc];
                                        if cur_blk == NONE || cur_blk as usize >= nb {
                                            eval_ok = false;
                                            break;
                                        }
                                        if !in_loop[cur_blk as usize] {
                                            ex = cur_blk;
                                            break;
                                        }
                                        let t = b.insts[pc];
                                        if t.op == O_CALL {
                                            if !sb_try_eval_push(
                                                ev,
                                                pk,
                                                j as u32,
                                                b,
                                                t,
                                                &ss,
                                                MAX_STR_FOLD_BYTES - buf.len(),
                                                &mut ws1,
                                                &mut ws2,
                                                &mut tmp_buf,
                                            ) {
                                                eval_ok = false;
                                                break;
                                            }
                                            if buf.len() + tmp_buf.len() > MAX_STR_FOLD_BYTES {
                                                eval_ok = false;
                                                break;
                                            }
                                            buf.push_str(&tmp_buf);
                                            if !ev.region_skip_inst() {
                                                eval_ok = false;
                                                break;
                                            }
                                        } else {
                                            if !ev.region_step_one(pk) {
                                                eval_ok = false;
                                                break;
                                            }
                                        }
                                    }
                                    if eval_ok && ex != NONE {
                                        // Ensure no other tracked slot live outside `L` was mutated during `L`.
                                        for os in 0..ns {
                                            if os as u32 == s || !track_slot[os] || !slot_used_out[os] {
                                                continue;
                                            }
                                            let base = ev.region_slot_base(os as u32) as usize;
                                            let sz = b.slots[os].size as usize;
                                            for q in 0..sz {
                                                if ev.region_stack_known(base + q) == 2 {
                                                    eval_ok = false;
                                                    break;
                                                }
                                            }
                                            if !eval_ok {
                                                break;
                                            }
                                        }
                                    }
                                    if eval_ok && ex != NONE {
                                        let ebk = b.blocks[ex as usize];
                                        loop_exit_words.truncate(0);
                                        for q in 0..ebk.param_len as usize {
                                            let pty = b.params[ebk.param_start as usize + q];
                                            if !ecl_const_ty_ok(pty) {
                                                eval_ok = false;
                                                break;
                                            }
                                            let mut pws = Vector::<u64>::new();
                                            ev.region_read_val(pk, j as u32, VPARAM | q as u32, &mut pws);
                                            loop_exit_words.push(pws);
                                        }
                                    }
                                    if eval_ok && ex != NONE {
                                        folded_loop = true;
                                        loop_ein = e_in;
                                        loop_exit = ex;
                                        for k in 0..nb {
                                            dead_blk[k] = in_loop[k];
                                        }
                                    } else {
                                        // Restore `buf` to pre-loop prefix if loop evaluation bailed.
                                        let mut prefix = String::new();
                                        let bs = buf.as_str();
                                        for q in 0..saved_buf_len {
                                            prefix.push_byte(bs.byte_at(q));
                                        }
                                        buf = prefix;
                                    }
                                }
                            }
                        }
                    }

                    if folded_loop {
                        after_blk = loop_exit;
                        after_inst = b.blocks[loop_exit as usize].start;
                    } else {
                        after_blk = init_blk;
                        after_inst = last_build_i + 1;
                    }

                    // --- Try Mode A: read-only `as_str()`/`len()`/`drop()` elimination (any length <= 4096) ---
                    let mut mode_a = true;
                    let mut is_tag_load = Vector::<bool>::new();
                    let mut is_hptr_load = Vector::<bool>::new();
                    let mut is_hlen_load = Vector::<bool>::new();
                    let mut is_hcap_load = Vector::<bool>::new();
                    let mut is_tag_zext = Vector::<bool>::new();
                    let mut cmp_kind = Vector::<u8>::new();
                    let mut is_free_blk = Vector::<bool>::new();
                    let mut ptr_sels = Vector::<u32>::new();
                    let mut len_sels = Vector::<u32>::new();
                    let mut drop_brs = Vector::<u32>::new();
                    let mut drop_edges = Vector::<u32>::new();
                    let mut tag_zstores = Vector::<u32>::new();
                    fill(&mut is_tag_load, ni, false);
                    fill(&mut is_hptr_load, ni, false);
                    fill(&mut is_hlen_load, ni, false);
                    fill(&mut is_hcap_load, ni, false);
                    fill(&mut is_tag_zext, ni, false);
                    fill(&mut cmp_kind, ni, 0u8);
                    fill(&mut is_free_blk, nb, false);

                    // Pass 1: classify direct loads/stores/uses of `slotaddr s` outside dead builder code.
                    for k in 0..nb as u32 {
                        if dead_blk[k as usize] {
                            continue;
                        }
                        let kbk = b.blocks[k as usize];
                        for i in kbk.start..kbk.start + kbk.len {
                            if dead_inst[i as usize] {
                                continue;
                            }
                            let t = b.insts[i as usize];
                            if t.op == O_SLOTADDR {
                                continue;
                            }
                            if t.op >= O_JMP && t.op <= O_SWITCH {
                                b.succ_edges(t, &mut es);
                                for q in 0..es.len() {
                                    for x in 0..b.edge_nargs(es[q]) {
                                        if sb_is_slot(b, b.edge_arg(es[q], x), s) {
                                            mode_a = false;
                                            break;
                                        }
                                    }
                                    if !mode_a {
                                        break;
                                    }
                                }
                                if !mode_a {
                                    break;
                                }
                                continue;
                            }
                            lv::uses(b, t, &mut us);
                            let mut touches_s = false;
                            for q in 0..us.len() {
                                if sb_is_slot(b, us[q], s) {
                                    touches_s = true;
                                    break;
                                }
                            }
                            if !touches_s {
                                continue;
                            }
                            // Must be dominated by the completed build point.
                            if !o.dominates(after_blk, k) || k == after_blk && i < after_inst {
                                mode_a = false;
                                break;
                            }
                            if t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 && sb_is_slot(b, t.a, s) {
                                let off = (t.c as i32) as i64;
                                if off == tag_off && t.ty == T_I8 {
                                    is_tag_load[i as usize] = true;
                                } else if off == 0 && t.ty == T_PTR {
                                    is_hptr_load[i as usize] = true;
                                } else if off == ptr as i64 && t.ty == ptr_ty {
                                    is_hlen_load[i as usize] = true;
                                } else if off == (2 * ptr) as i64 && t.ty == ptr_ty {
                                    is_hcap_load[i as usize] = true;
                                } else {
                                    mode_a = false;
                                    break;
                                }
                                continue;
                            }
                            if t.op == O_SELECT && t.ty == T_PTR && (sb_is_slot(b, t.b, s) || sb_is_slot(b, t.c, s)) {
                                continue;
                            }
                            if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 && sb_is_slot(b, t.a, s) && (t.c as i32) as i64 == tag_off && int_bits(
                                b,
                                t.b,
                            ) == Some(0u64) {
                                tag_zstores.push(i);
                                continue;
                            }
                            mode_a = false;
                            break;
                        }
                        if !mode_a {
                            break;
                        }
                    }

                    // Pass 2: classify tag comparisons and zexts.
                    if mode_a {
                        for k in 0..nb as u32 {
                            if dead_blk[k as usize] {
                                continue;
                            }
                            let kbk = b.blocks[k as usize];
                            for i in kbk.start..kbk.start + kbk.len {
                                if dead_inst[i as usize] {
                                    continue;
                                }
                                let t = b.insts[i as usize];
                                let ck = sb_tag_cmp_kind(b, t, &is_tag_load);
                                if ck != 0 {
                                    cmp_kind[i as usize] = ck;
                                } else if t.op == O_ZEXT && t.ty == ptr_ty && (t.a & (VPARAM | VFLAG)) == 0 && is_tag_load[t.a as usize] {
                                    is_tag_zext[i as usize] = true;
                                }
                            }
                        }
                    }

                    // Pass 3: classify drop branches (`br is_heap/is_inline, free_blk, cont_blk`) and verify `free_blk`.
                    if mode_a {
                        for k in 0..nb as u32 {
                            if dead_blk[k as usize] {
                                continue;
                            }
                            let kbk = b.blocks[k as usize];
                            if kbk.len == 0 {
                                continue;
                            }
                            let ti = kbk.start + kbk.len - 1;
                            let t = b.insts[ti as usize];
                            if t.op == O_BR && (t.a & (VPARAM | VFLAG)) == 0 && cmp_kind[t.a as usize] != 0 {
                                let ck = cmp_kind[t.a as usize];
                                let free_e = ast::pick(ck == 1, t.b, t.c);
                                let cont_e = ast::pick(ck == 1, t.c, t.b);
                                let fblk = b.edge_target(free_e);
                                let cblk = b.edge_target(cont_e);
                                if b.edge_nargs(free_e) != 0 || fblk == after_blk || dead_blk[fblk as usize] || !sb_check_free_blk(
                                    b,
                                    fblk,
                                    cblk,
                                    s,
                                    ptr,
                                    ptr_ty,
                                    ss.free_sized,
                                    o,
                                    k,
                                    tag_off,
                                ) {
                                    mode_a = false;
                                    break;
                                }
                                is_free_blk[fblk as usize] = true;
                                drop_brs.push(ti);
                                drop_edges.push(cont_e);
                            }
                        }
                    }

                    // Pass 4: verify every use of `is_tag_load`, `is_hptr_load`, `is_hlen_load`, `is_hcap_load`,
                    // `is_tag_zext`, and `cmp_kind` outside `dead_blk` / `is_free_blk`.
                    if mode_a {
                        for k in 0..nb as u32 {
                            if dead_blk[k as usize] || is_free_blk[k as usize] {
                                continue;
                            }
                            let kbk = b.blocks[k as usize];
                            for i in kbk.start..kbk.start + kbk.len {
                                if dead_inst[i as usize] {
                                    continue;
                                }
                                let t = b.insts[i as usize];
                                // Reject any derived value passed on a block edge.
                                if t.op >= O_JMP && t.op <= O_SWITCH {
                                    b.succ_edges(t, &mut es);
                                    for q in 0..es.len() {
                                        for x in 0..b.edge_nargs(es[q]) {
                                            let v = b.edge_arg(es[q], x);
                                            if (v & (VPARAM | VFLAG)) == 0 && (is_tag_load[v as usize] || is_hptr_load[v as usize] || is_hlen_load[v as usize] || is_hcap_load[v as usize] || is_tag_zext[v as usize] || cmp_kind[v as usize] != 0) {
                                                mode_a = false;
                                                break;
                                            }
                                        }
                                        if !mode_a {
                                            break;
                                        }
                                    }
                                    if !mode_a {
                                        break;
                                    }
                                    if t.op == O_BR && (t.a & (VPARAM | VFLAG)) == 0 {
                                        let a = t.a as usize;
                                        if is_tag_load[a] || is_hptr_load[a] || is_hlen_load[a] || is_hcap_load[a] || is_tag_zext[a] {
                                            mode_a = false;
                                            break;
                                        }
                                    }
                                    continue;
                                }
                                // Recognize `PTR SELECT` and `LEN SELECT`.
                                if t.op == O_SELECT && (t.a & (VPARAM | VFLAG)) == 0 && cmp_kind[t.a as usize] != 0 {
                                    let ck = cmp_kind[t.a as usize];
                                    let hv = ast::pick(ck == 1, t.b, t.c);
                                    let iv = ast::pick(ck == 1, t.c, t.b);
                                    if t.ty == T_PTR && (hv & (VPARAM | VFLAG)) == 0 && is_hptr_load[hv as usize] && sb_is_slot(
                                        b,
                                        iv,
                                        s,
                                    ) {
                                        ptr_sels.push(i);
                                        continue;
                                    }
                                    if t.ty == ptr_ty && (hv & (VPARAM | VFLAG)) == 0 && is_hlen_load[hv as usize] && (iv & (VPARAM | VFLAG)) == 0 && is_tag_zext[iv as usize] {
                                        len_sels.push(i);
                                        continue;
                                    }
                                    mode_a = false;
                                    break;
                                }
                                if cmp_kind[i as usize] != 0 || is_tag_zext[i as usize] {
                                    continue;
                                }
                                lv::uses(b, t, &mut us);
                                for q in 0..us.len() {
                                    let v = us[q];
                                    if (v & (VPARAM | VFLAG)) == 0 {
                                        let vi = v as usize;
                                        if is_tag_load[vi] || is_hptr_load[vi] || is_hlen_load[vi] || is_hcap_load[vi] || is_tag_zext[vi] || cmp_kind[vi] != 0 {
                                            mode_a = false;
                                            break;
                                        }
                                    }
                                }
                                if !mode_a {
                                    break;
                                }
                            }
                            if !mode_a {
                                break;
                            }
                        }
                    }

                    // Pass 5: ensure no `tag_zstores` can reach any read/drop of `s` (rules out `s.clear(); s.len()`).
                    if mode_a && tag_zstores.len() != 0 {
                        let mut has_read_blk = Vector::<bool>::new();
                        fill(&mut has_read_blk, nb, false);
                        for q in 0..ptr_sels.len() {
                            has_read_blk[blk_of_pc[ptr_sels[q] as usize] as usize] = true;
                        }
                        for q in 0..len_sels.len() {
                            has_read_blk[blk_of_pc[len_sels[q] as usize] as usize] = true;
                        }
                        for q in 0..drop_brs.len() {
                            has_read_blk[blk_of_pc[drop_brs[q] as usize] as usize] = true;
                        }
                        let mut vis = Vector::<bool>::new();
                        let mut qstk = Vector::<u32>::new();
                        for zq in 0..tag_zstores.len() {
                            let zi = tag_zstores[zq];
                            let zk = blk_of_pc[zi as usize];
                            if is_free_blk[zk as usize] {
                                continue;
                            }
                            for q in 0..ptr_sels.len() {
                                if blk_of_pc[ptr_sels[q] as usize] == zk && ptr_sels[q] > zi {
                                    mode_a = false;
                                    break;
                                }
                            }
                            for q in 0..len_sels.len() {
                                if blk_of_pc[len_sels[q] as usize] == zk && len_sels[q] > zi {
                                    mode_a = false;
                                    break;
                                }
                            }
                            for q in 0..drop_brs.len() {
                                if blk_of_pc[drop_brs[q] as usize] == zk && drop_brs[q] > zi {
                                    mode_a = false;
                                    break;
                                }
                            }
                            if !mode_a {
                                break;
                            }
                            fill(&mut vis, nb, false);
                            qstk.truncate(0);
                            let zbk = b.blocks[zk as usize];
                            if zbk.len != 0 {
                                b.succ_edges(b.insts[(zbk.start + zbk.len - 1) as usize], &mut es);
                                for q in 0..es.len() {
                                    let to = b.edge_target(es[q]);
                                    if !vis[to as usize] {
                                        vis[to as usize] = true;
                                        qstk.push(to);
                                    }
                                }
                            }
                            while qstk.len() != 0 {
                                let x = qstk.pop().unwrap();
                                if has_read_blk[x as usize] {
                                    mode_a = false;
                                    break;
                                }
                                let xbk = b.blocks[x as usize];
                                if xbk.len != 0 {
                                    b.succ_edges(b.insts[(xbk.start + xbk.len - 1) as usize], &mut es);
                                    for q in 0..es.len() {
                                        let to = b.edge_target(es[q]);
                                        if !vis[to as usize] {
                                            vis[to as usize] = true;
                                            qstk.push(to);
                                        }
                                    }
                                }
                            }
                            if !mode_a {
                                break;
                            }
                        }
                    }

                    // Require actual profit for Mode A (at least one select, drop branch, push, or folded loop).
                    if mode_a && (ptr_sels.len() != 0 || len_sels.len() != 0 || drop_brs.len() != 0 || n_pushes != 0 || folded_loop) {
                        rw_mode = 1;
                        rw_slot = s;
                        rw_k_init = init_blk;
                        rw_emit_i = ast::pick(folded_loop, end_i - 1, last_build_i);
                        rw_ein = loop_ein;
                        rw_exit = loop_exit;
                        rw_exit_words = loop_exit_words;
                        rw_dead_inst = dead_inst;
                        rw_ptr_sels = ptr_sels;
                        rw_len_sels = len_sels;
                        rw_drop_brs = drop_brs;
                        rw_drop_edges = drop_edges;
                        rw_tag_zstores = tag_zstores;
                        rw_buf = buf.clone();
                        break;
                    }

                    // --- Fallback Mode B: materialize inline SSO bytes when `s` escapes / is mutated later ---
                    if (folded_loop || n_pushes != 0) && buf.len() <= (slot_sz - 1) as usize {
                        rw_mode = 2;
                        rw_slot = s;
                        rw_k_init = init_blk;
                        rw_emit_i = ast::pick(folded_loop, end_i - 1, last_build_i);
                        rw_ein = loop_ein;
                        rw_exit = loop_exit;
                        rw_exit_words = loop_exit_words;
                        rw_dead_inst = dead_inst;
                        rw_buf = buf.clone();
                        break;
                    }
                }
            }

            if rw_mode == 0 {
                break;
            }

            // Apply rewrite to `pk.bodies[j]`.
            let ro_sym = if rw_mode == 1 {
                let d = pb_rodata(pk, &rw_buf);
                if d == NONE {
                    break;
                }
                d
            } else {
                NONE
            };

            let mut b = replace(pk.bodies.index_mut(j), Body::empty());
            o.forget();
            o.unit = ow.unit;
            o.tables(pk, &b, K_GRAPH);
            o.fresh(&b);

            if rw_mode == 1 {
                for q in 0..rw_ptr_sels.len() {
                    let si = rw_ptr_sels[q];
                    let sk = blk_of_pc[si as usize];
                    let dr = b.ref_sym(ro_sym);
                    let vp = o.before(&mut b, sk, si, Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: dr, b: 0, c: VNONE });
                    o.repl[si as usize] = vp;
                }
                for q in 0..rw_len_sels.len() {
                    let si = rw_len_sels[q];
                    let sk = blk_of_pc[si as usize];
                    let vl = o.before(&mut b, sk, si, iconst(ptr_ty, rw_buf.len() as u64));
                    o.repl[si as usize] = vl;
                }
                for q in 0..rw_drop_brs.len() {
                    let bi_br = rw_drop_brs[q];
                    b.insts[bi_br as usize] = Inst {
                        op: O_JMP,
                        ty: T_NONE,
                        aux: 0,
                        a: rw_drop_edges[q],
                        b: 0,
                        c: VNONE,
                    };
                }
                for q in 0..rw_tag_zstores.len() {
                    o.repl[rw_tag_zstores[q] as usize] = DROPPED;
                }
            } else {
                // Mode B: pack `rw_buf` + SSO tag into 3 `ptr`-byte constant stores into `rw_slot`.
                let mut raw: [u8; 24] = [0; 24];
                let bs = rw_buf.as_str();
                for q in 0..bs.len() {
                    raw[q] = bs.byte_at(q);
                }
                raw[tag_off as usize] = bs.len() as u8;
                let sa = if rw_exit != NONE {
                    o.at_end(&mut b, rw_k_init, Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: rw_slot, b: 0, c: VNONE })
                } else {
                    o.before(
                        &mut b,
                        rw_k_init,
                        rw_emit_i,
                        Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: rw_slot, b: 0, c: VNONE },
                    )
                };
                for wi in 0..3usize {
                    let mut w: u64 = 0;
                    for q in 0..ptr as usize {
                        w |= raw[wi * ptr as usize + q] as u64 << (q * 8) as u64;
                    }
                    let vc = if rw_exit != NONE {
                        o.at_end(&mut b, rw_k_init, iconst(ptr_ty, w))
                    } else {
                        o.before(&mut b, rw_k_init, rw_emit_i, iconst(ptr_ty, w))
                    };
                    let st = Inst { op: O_STORE, ty: T_NONE, aux: ptr_al, a: sa, b: vc, c: wi as u32 * ptr };
                    if rw_exit != NONE {
                        let _ = o.at_end(&mut b, rw_k_init, st);
                    } else {
                        let _ = o.before(&mut b, rw_k_init, rw_emit_i, st);
                    }
                }
            }

            for i in 0..rw_dead_inst.len() {
                if rw_dead_inst[i] {
                    o.repl[i] = DROPPED;
                }
            }

            if rw_exit != NONE {
                let pt = b.blocks[rw_k_init as usize].start + b.blocks[rw_k_init as usize].len - 1;
                let ebk = b.blocks[rw_exit as usize];
                let mut exit_args = Vector::<Value>::with_capacity(ebk.param_len as usize);
                for q in 0..ebk.param_len as usize {
                    let pty = b.params[ebk.param_start as usize + q];
                    let ws = &rw_exit_words[q];
                    exit_args.push(ecl_emit_const(o, &mut b, rw_k_init, pty, ws[0..ws.len()]));
                }
                let new_e = b.edge(rw_exit, exit_args[0..exit_args.len()]);
                b.insts.index_mut(pt as usize).a = new_e;
            }

            if rw_mode == 1 && (rw_ptr_sels.len() != 0 || rw_len_sels.len() != 0) {
                opt_apply_repl(&mut b, &o.repl);
            }
            o.rebuild(pk, &mut b);
            let _ = o.run(pk, &mut b, true);
            o.estimate(pk, &mut b);
            o.forget();
            pk.bodies[j] = b;
            if let Some(ev) = ev_opt.as_mut() {
                ev.region_invalidate_body(j as u32);
            }
            body_changed = true;
            es.truncate(0);
        }
        if body_changed && snap.is_some() {
            pre.set(j, snap);
        }
    }
}

fn has_zero_fill(
    pk: &Package,
    b: &Body,
    w: &mut Vector<(u32, i64, i64, bool)>,
    z: &mut Vector<u64>,
    out: &mut Vector<(i64, i64, u32)>,
) bool {
    if b.naked {
        return false;
    }
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        let end = bk.start + bk.len;
        let mut i = bk.start;
        while i < end {
            if !zero_store(pk, b, i) {
                i += 1;
                continue;
            }
            let a = b.insts[i as usize].a;
            i = zero_window(pk, b, i, end, w);
            fill_ranges(b, a, pk.store_pairs, pk.fill_inline, w, z, out);
            if out.len() != 0 {
                return true;
            }
        }
    }
    return false;
}
