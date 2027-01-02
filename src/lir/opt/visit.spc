// LIR GVN instruction/terminator visitor and checked-arithmetic range folding.
import lir::opt::core as *;
import lir::opt::dce_dedup as *;
import lir::opt::analysis as *;
import lir::opt::walk_ifconv as *;
import lir::opt::ranges as *;
import lir::opt::joins_order as *;
import lir::opt::thread as *;
import lir::opt::simd_fold as *;
import lir::opt::combines as *;
import lir::opt::heap_alloc as *;
import lir::opt::mem_hoist as *;
import lir::opt::simplify as *;
import lir::ir as *;
import lir::ir as ir;
import lir::eval as le;
import lir::verify as lv;
import ast::ast as ast;

extend Opt {
    fn checked_plain(self: &mut Self, b: &mut Body, i: u32) bool {
        let t = b.insts[i as usize];
        let p = as_plain(t);
        let h = value_hash(b, p);
        let f = switch self.pure.get(&h) {
            Some(v) => *v,
            None => NONE,
        };
        if f != NONE && b.insts[f as usize].op == t.op && b.insts[f as usize].aux == t.aux && same_value(
            b,
            as_plain(b.insts[f as usize]),
            p,
        ) {
            self.repl[i as usize] = f;
            self.frepl[i as usize] = VFLAG | f;
            return true;
        }
        if f != NONE && same_value(b, b.insts[f as usize], p) {
            b.insts[f as usize] = t;
            self.repl[i as usize] = f;
            self.frepl[i as usize] = VFLAG | f;
            return true;
        }
        self.enter(LOG_PURE, h, i);
        return false;
    }

    // Proves checked arithmetic `i` (`O_ADDO`/`O_SUBO`/`O_MULO`) cannot overflow using signed
    // intervals, unsigned bounds, `PTR_INBOUNDS` loop induction evidence, cyclic ring-buffer
    // wraparound guards, or `addo_loop_safe`. When proved safe, lowers `i` to plain `O_ADD`/`O_SUB`/
    // `O_MUL` and maps its overflow flag (`frepl[i]`) to constant `0`, preserving exact trap semantics.
    fn checked_range(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if is_vec(t.ty) || t.ty == T_I128 || int_bits(b, t.a).is_some() && int_bits(b, t.b).is_some() {
            return false;
        }
        let w = type_bits(t.ty, pk.ptr_bytes);
        if w == 0 || w > 64 {
            return false;
        }
        let signed = (t.aux & OV_SIGNED) != 0;
        let mut safe = false;
        if signed {
            let tmax64 = (mask_of(w) >> 1) as i64;
            let tmin = (-tmax64 - 1) as i128;
            let tmax = tmax64 as i128;
            let ra = self.srange(pk, b, t.a, UB_DEPTH);
            let rb = self.srange(pk, b, t.b, UB_DEPTH);
            if ra.is_some() || rb.is_some() {
                let (la, ha) = switch ra {
                    Some(r) => (r.0 as i128, r.1 as i128),
                    None => (tmin, tmax),
                };
                let (lb, hb) = switch rb {
                    Some(r) => (r.0 as i128, r.1 as i128),
                    None => (tmin, tmax),
                };
                if la <= ha && lb <= hb {
                    if t.op == O_ADDO {
                        safe = la + lb >= tmin && ha + hb <= tmax;
                    } else if t.op == O_SUBO {
                        safe = la - hb >= tmin && ha - lb <= tmax;
                    } else {
                        let p0 = la * lb;
                        let p1 = la * hb;
                        let p2 = ha * lb;
                        let p3 = ha * hb;
                        safe = p0 >= tmin && p0 <= tmax && p1 >= tmin && p1 <= tmax && p2 >= tmin && p2 <= tmax && p3 >= tmin && p3 <= tmax;
                    }
                }
            }
        } else {
            let m = mask_of(w);
            if t.op == O_SUBO {
                if self.le_holds(pk, b, t.b, t.a, 3) {
                    safe = true;
                } else {
                    let la = self.lbound(pk, b, t.a, UB_DEPTH);
                    let hb = self.ubound(pk, b, t.b, UB_DEPTH);
                    if la.is_some() && hb.is_some() && la.unwrap() >= hb.unwrap() {
                        safe = true;
                    }
                }
            } else {
                let x = self.ubound(pk, b, t.a, UB_DEPTH);
                let y = self.ubound(pk, b, t.b, UB_DEPTH);
                if x.is_some() && y.is_some() && if t.op == O_ADDO {
                    x.unwrap() <= m - y.unwrap()
                } else {
                    y.unwrap() == 0 || x.unwrap() <= m / y.unwrap()
                } {
                    safe = true;
                } else if t.op == O_MULO {
                    let mut ua: [Value; 3] = [t.a, VNONE, VNONE];
                    let mut ub: [Value; 3] = [t.b, VNONE, VNONE];
                    let mut na: usize = 1;
                    let mut nb: usize = 1;
                    if self.ub_has(UP_KEY | UP2_KEY) {
                        if (self.ub_bloom & bloom_bit(t.a)) != 0 {
                            for key in [UP_KEY, UP2_KEY] {
                                if let Some(f) = self.ub.get(&(key | t.a as u64)) {
                                    ua[na] = *f;
                                    na += 1;
                                }
                            }
                        }
                        if (self.ub_bloom & bloom_bit(t.b)) != 0 {
                            for key in [UP_KEY, UP2_KEY] {
                                if let Some(f) = self.ub.get(&(key | t.b as u64)) {
                                    ub[nb] = *f;
                                    nb += 1;
                                }
                            }
                        }
                    }
                    for ai in 0..na {
                        for bi in 0..nb {
                            if (ai != 0 || bi != 0) && self.product_no_ovf(pk, b, ua[ai], ub[bi]) {
                                safe = true;
                                break;
                            }
                        }
                        if safe {
                            break;
                        }
                    }
                    if !safe {
                        let (si, sk, _) = self.scaled_affine(pk, b, i);
                        if si != VNONE && self.div_bound_le(pk, b, si, sk, VNONE, false) {
                            safe = true;
                        }
                    }
                } else if t.op == O_ADDO {
                    if y.is_some() && self.room(pk, b, t.a, ROOM_DEPTH) >= y.unwrap() || x.is_some() && self.room(
                        pk,
                        b,
                        t.b,
                        ROOM_DEPTH,
                    ) >= x.unwrap() {
                        safe = true;
                    }
                    if !safe {
                        let (si, sk, sd) = self.scaled_affine(pk, b, i);
                        if si != VNONE && sd <= sk && self.div_bound_le(pk, b, si, sk, VNONE, true) {
                            safe = true;
                        }
                    }
                    if !safe {
                        for side in 0..2u32 {
                            let (mv, z) = ast::pick(side == 0, (t.a, t.b), (t.b, t.a));
                            let mv0 = self.val_known(mv);
                            if mv0 != VNONE && (mv0 & (VPARAM | VFLAG)) == 0 && as_plain(b.insts[mv0 as usize]).op == O_MUL && (b.insts[mv0 as usize].aux & OV_SIGNED) == 0 {
                                let mt = b.insts[mv0 as usize];
                                for fs in 0..2u32 {
                                    let (q, wv) = ast::pick(fs == 0, (mt.a, mt.b), (mt.b, mt.a));
                                    if !self.lt_holds(pk, b, z, wv, 2) {
                                        continue;
                                    }
                                    if self.ub_has(UP_KEY | UP2_KEY) && (self.ub_bloom & bloom_bit(q)) != 0 {
                                        for key in [UP_KEY, UP2_KEY] {
                                            if let Some(f) = self.ub.get(&(key | q as u64)) {
                                                if self.below(q, *f) && self.product_no_ovf(pk, b, wv, *f) {
                                                    safe = true;
                                                    break;
                                                }
                                            }
                                        }
                                    }
                                    if safe {
                                        break;
                                    }
                                }
                            }
                            if safe {
                                break;
                            }
                        }
                    }
                    if !safe && self.ub_has(UP_KEY | UP2_KEY) {
                        for side in 0..2u32 {
                            let (xv, yv) = ast::pick(side == 0, (t.a, t.b), (t.b, t.a));
                            if (self.ub_bloom & bloom_bit(yv)) != 0 {
                                for key in [UP_KEY, UP2_KEY] {
                                    if let Some(df) = self.ub.get(&(key | yv as u64)) {
                                        let d = self.val_known(*df);
                                        if d != VNONE && (d & (VPARAM | VFLAG)) == 0 {
                                            let dt = b.insts[d as usize];
                                            if (dt.op == O_SUB || dt.op == O_SUBO && (dt.aux & OV_SIGNED) == 0) && self.val_known(
                                                dt.b,
                                            ) == self.val_known(xv) && self.le_holds(pk, b, xv, dt.a, 2) {
                                                safe = true;
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                            if safe {
                                break;
                            }
                        }
                    }
                    if !safe && self.ub_has(UP_KEY | UP2_KEY) {
                        let mut ua: [Value; 3] = [t.a, VNONE, VNONE];
                        let mut ub: [Value; 3] = [t.b, VNONE, VNONE];
                        let mut na: usize = 1;
                        let mut nb: usize = 1;
                        if (self.ub_bloom & bloom_bit(t.a)) != 0 {
                            for key in [UP_KEY, UP2_KEY] {
                                if let Some(f) = self.ub.get(&(key | t.a as u64)) {
                                    ua[na] = *f;
                                    na += 1;
                                }
                            }
                        }
                        if (self.ub_bloom & bloom_bit(t.b)) != 0 {
                            for key in [UP_KEY, UP2_KEY] {
                                if let Some(f) = self.ub.get(&(key | t.b as u64)) {
                                    ub[nb] = *f;
                                    nb += 1;
                                }
                            }
                        }
                        for ai in 0..na {
                            for bi in 0..nb {
                                if (ai != 0 || bi != 0) && self.sum_no_ovf(pk, b, ua[ai], ub[bi]) {
                                    safe = true;
                                    break;
                                }
                            }
                            if safe {
                                break;
                            }
                        }
                    }
                    let (v, kv) = ast::pick(
                        int_bits(b, t.b).is_some(),
                        (t.a, int_bits(b, t.b)),
                        (t.b, int_bits(b, t.a)),
                    );
                    if safe {} else if kv.is_some() && self.room(pk, b, v, ROOM_DEPTH) >= (kv.unwrap() & m) {
                        safe = true;
                    } else if kv.is_some() && (kv.unwrap() & m) == 1 && w == 8 * pk.ptr_bytes && (v & VPARAM) != 0 {
                        let vp = v & ~VPARAM;
                        let hk = if vp as usize < self.pblock.len() {
                            self.pblock[vp as usize]
                        } else {
                            NONE
                        };
                        if hk != NONE && (hk == k || self.dominates(hk, k)) {
                            let bk = b.blocks[hk as usize];
                            let slot = vp - bk.param_start;
                            let mut hdr_ib = false;
                            for j in bk.start..bk.start + bk.len - 1 {
                                let u = b.insts[j as usize];
                                if u.op == O_PTRADD && (u.aux & PTR_INBOUNDS) != 0 && scale_of(u) >= 1 && u.c == 0 && (u.b == v || self.val_known(
                                    u.b,
                                ) == v) {
                                    hdr_ib = true;
                                    break;
                                }
                            }
                            let mut all_ok = self.pred_at[hk as usize + 1] > self.pred_at[hk as usize];
                            let mut saw_back = false;
                            let half = m >> 1;
                            for px in self.pred_at[hk as usize]..self.pred_at[hk as usize + 1] {
                                let pb = self.preds[px as usize];
                                let pt = term(b, pb);
                                let mut es: [u32; 2] = [NONE; 2];
                                let mut ne: usize = 0;
                                if pt.op == O_JMP {
                                    es[0] = pt.a;
                                    ne = 1;
                                } else if pt.op == O_BR {
                                    es[0] = pt.b;
                                    es[1] = pt.c;
                                    ne = 2;
                                } else {
                                    all_ok = false;
                                    break;
                                }
                                for ei in 0..ne {
                                    let e = es[ei];
                                    if b.edge_target(e) != hk {
                                        continue;
                                    }
                                    if slot >= b.edge_nargs(e) {
                                        all_ok = false;
                                        break;
                                    }
                                    let arg = self.val_known(b.edge_arg(e, slot));
                                    if let Some(cv) = int_bits(b, arg) {
                                        if (cv & m) <= half {
                                            continue;
                                        }
                                    }
                                    if arg == i {
                                        let mut has_ib = hdr_ib;
                                        if !has_ib {
                                            let pblk = b.blocks[pb as usize];
                                            for j in pblk.start..pblk.start + pblk.len - 1 {
                                                let u = b.insts[j as usize];
                                                if u.op == O_PTRADD && (u.aux & PTR_INBOUNDS) != 0 && scale_of(u) >= 1 && u.c == 0 && (u.b == i || u.b == v) {
                                                    has_ib = true;
                                                    break;
                                                }
                                            }
                                        }
                                        if has_ib {
                                            saw_back = true;
                                            continue;
                                        }
                                    }
                                    all_ok = false;
                                    break;
                                }
                                if !all_ok {
                                    break;
                                }
                            }
                            if all_ok && saw_back {
                                safe = true;
                            }
                            // Check for modulo/ring-buffer counter reset bounded by loop-invariant `cap > 0`.
                            if !safe {
                                let mut cap = VNONE;
                                for px in self.pred_at[hk as usize]..self.pred_at[hk as usize + 1] {
                                    let pb = self.preds[px as usize];
                                    let pt = term(b, pb);
                                    let mut es: [u32; 2] = [NONE; 2];
                                    let mut ne: usize = 0;
                                    if pt.op == O_JMP {
                                        es[0] = pt.a;
                                        ne = 1;
                                    } else if pt.op == O_BR {
                                        es[0] = pt.b;
                                        es[1] = pt.c;
                                        ne = 2;
                                    } else {
                                        continue;
                                    }
                                    for ei in 0..ne {
                                        let e = es[ei];
                                        if b.edge_target(e) != hk || slot >= b.edge_nargs(e) {
                                            continue;
                                        }
                                        let arg = self.val_known(b.edge_arg(e, slot));
                                        if (arg & (VPARAM | VFLAG)) == 0 && arg != VNONE {
                                            let s = b.insts[arg as usize];
                                            if s.op == O_SELECT && (s.a & (VPARAM | VFLAG)) == 0 && s.a != VNONE {
                                                let cm = b.insts[s.a as usize];
                                                if cm.op == O_ICMP {
                                                    let sa = self.val_known(cm.a);
                                                    let sb = self.val_known(cm.b);
                                                    let tb = self.val_known(s.b);
                                                    let tc = self.val_known(s.c);
                                                    let b0 = int_bits(b, tb) == Some(0);
                                                    let c0 = int_bits(b, tc) == Some(0);
                                                    if b0 && tc == i {
                                                        if sa == i && (cm.aux == C_UGE || cm.aux == C_EQ) {
                                                            cap = sb;
                                                        } else if sb == i && (cm.aux == C_ULE || cm.aux == C_EQ) {
                                                            cap = sa;
                                                        }
                                                    } else if c0 && tb == i {
                                                        if sa == i && (cm.aux == C_ULT || cm.aux == C_NE) {
                                                            cap = sb;
                                                        } else if sb == i && (cm.aux == C_UGT || cm.aux == C_NE) {
                                                            cap = sa;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        if cap == VNONE && arg == i && pt.op == O_BR && (pt.a & (VPARAM | VFLAG)) == 0 && pt.a != VNONE {
                                            let cm = b.insts[pt.a as usize];
                                            if cm.op == O_ICMP {
                                                let sa = self.val_known(cm.a);
                                                let sb = self.val_known(cm.b);
                                                let on_true = e == pt.b && e != pt.c;
                                                let on_false = e == pt.c && e != pt.b;
                                                if on_false {
                                                    if sa == i && (cm.aux == C_UGE || cm.aux == C_EQ) {
                                                        cap = sb;
                                                    } else if sb == i && (cm.aux == C_ULE || cm.aux == C_EQ) {
                                                        cap = sa;
                                                    }
                                                } else if on_true {
                                                    if sa == i && (cm.aux == C_ULT || cm.aux == C_NE) {
                                                        cap = sb;
                                                    } else if sb == i && (cm.aux == C_UGT || cm.aux == C_NE) {
                                                        cap = sa;
                                                    }
                                                }
                                            }
                                        }
                                        if cap != VNONE {
                                            break;
                                        }
                                    }
                                    if cap != VNONE {
                                        break;
                                    }
                                }
                                let cap_inv = if cap == VNONE {
                                    false
                                } else if (cap & VPARAM) != 0 {
                                    let cp = cap & ~VPARAM;
                                    cp as usize < self.pblock.len() && self.pblock[cp as usize] != hk && self.dominates(
                                        self.pblock[cp as usize],
                                        hk,
                                    )
                                } else if (cap & VFLAG) == 0 {
                                    cap as usize < self.blk_of.len() && self.blk_of[cap as usize] != hk && self.dominates(
                                        self.blk_of[cap as usize],
                                        hk,
                                    )
                                } else {
                                    false
                                };
                                let cap_pos = cap_inv && (self.lbound(pk, b, cap, UB_DEPTH).is_some_and(|lb| lb >= 1) || self.entry_fact(
                                    pk,
                                    b,
                                    hk,
                                    cap,
                                    0,
                                    THREAD_DEPTH,
                                ) == Some(false));
                                if cap_pos {
                                    let mut wrap_ok = true;
                                    let mut saw_wrap = false;
                                    for px in self.pred_at[hk as usize]..self.pred_at[hk as usize + 1] {
                                        let pb = self.preds[px as usize];
                                        let pt = term(b, pb);
                                        let mut es: [u32; 2] = [NONE; 2];
                                        let mut ne: usize = 0;
                                        if pt.op == O_JMP {
                                            es[0] = pt.a;
                                            ne = 1;
                                        } else if pt.op == O_BR {
                                            es[0] = pt.b;
                                            es[1] = pt.c;
                                            ne = 2;
                                        } else {
                                            wrap_ok = false;
                                            break;
                                        }
                                        for ei in 0..ne {
                                            let e = es[ei];
                                            if b.edge_target(e) != hk {
                                                continue;
                                            }
                                            if slot >= b.edge_nargs(e) {
                                                wrap_ok = false;
                                                break;
                                            }
                                            let arg = self.val_known(b.edge_arg(e, slot));
                                            if int_bits(b, arg) == Some(0) {
                                                continue;
                                            }
                                            let mut edge_ok = false;
                                            if (arg & (VPARAM | VFLAG)) == 0 && arg != VNONE {
                                                let s = b.insts[arg as usize];
                                                if s.op == O_AND {
                                                    for side in 0..2 {
                                                        let mv = self.val_known(ast::pick(side == 0, s.b, s.a));
                                                        if (mv & (VPARAM | VFLAG)) == 0 && mv != VNONE {
                                                            let mt = b.insts[mv as usize];
                                                            if (mt.op == O_SUB || mt.op == O_SUBO && (mt.aux & OV_SIGNED) == 0) && self.val_known(
                                                                mt.a,
                                                            ) == cap && int_bits(b, mt.b) == Some(1) {
                                                                edge_ok = true;
                                                                break;
                                                            }
                                                        }
                                                    }
                                                } else if s.op == O_UREM && self.val_known(s.b) == cap {
                                                    edge_ok = true;
                                                } else if s.op == O_SELECT && (s.a & (VPARAM | VFLAG)) == 0 && s.a != VNONE {
                                                    let cm = b.insts[s.a as usize];
                                                    if cm.op == O_ICMP {
                                                        let sa = self.val_known(cm.a);
                                                        let sb = self.val_known(cm.b);
                                                        let tb = self.val_known(s.b);
                                                        let tc = self.val_known(s.c);
                                                        let b0 = int_bits(b, tb) == Some(0);
                                                        let c0 = int_bits(b, tc) == Some(0);
                                                        if b0 && tc == i && (sa == i && sb == cap && (cm.aux == C_UGE || cm.aux == C_EQ) || sb == i && sa == cap && (cm.aux == C_ULE || cm.aux == C_EQ)) || c0 && tb == i && (sa == i && sb == cap && (cm.aux == C_ULT || cm.aux == C_NE) || sb == i && sa == cap && (cm.aux == C_UGT || cm.aux == C_NE)) {
                                                            edge_ok = true;
                                                            saw_wrap = true;
                                                        }
                                                    }
                                                }
                                            }
                                            if !edge_ok && arg == i && pt.op == O_BR && (pt.a & (VPARAM | VFLAG)) == 0 && pt.a != VNONE {
                                                let cm = b.insts[pt.a as usize];
                                                if cm.op == O_ICMP {
                                                    let sa = self.val_known(cm.a);
                                                    let sb = self.val_known(cm.b);
                                                    let on_true = e == pt.b && e != pt.c;
                                                    let on_false = e == pt.c && e != pt.b;
                                                    if on_false && (sa == i && sb == cap && (cm.aux == C_UGE || cm.aux == C_EQ) || sb == i && sa == cap && (cm.aux == C_ULE || cm.aux == C_EQ)) || on_true && (sa == i && sb == cap && (cm.aux == C_ULT || cm.aux == C_NE) || sb == i && sa == cap && (cm.aux == C_UGT || cm.aux == C_NE)) {
                                                        edge_ok = true;
                                                        saw_wrap = true;
                                                    }
                                                }
                                            }
                                            if !edge_ok {
                                                wrap_ok = false;
                                                break;
                                            }
                                        }
                                        if !wrap_ok {
                                            break;
                                        }
                                    }
                                    if wrap_ok && saw_wrap {
                                        safe = true;
                                    }
                                }
                            }
                        }
                    }
                    if !safe && self.addo_loop_safe(pk, b, k, i, t, m) {
                        safe = true;
                    }
                }
            }
        }
        // Lower proved-safe checked op to plain arithmetic and bind its overflow flag to `0`.
        if !safe {
            return false;
        }
        b.insts[i as usize] = Inst {
            op: if t.op == O_ADDO {
                O_ADD
            } else if t.op == O_SUBO {
                O_SUB
            } else {
                O_MUL
            },
            ty: t.ty,
            aux: 0,
            a: t.a,
            b: t.b,
            c: VNONE,
        };
        self.frepl[i as usize] = self.constant(b, T_I8, 0);
        let _ = self.number(pk, b, k, i);
        return true;
    }

    // Proves unsigned `O_ADDO` `i` on a loop-header parameter `v` cannot wrap by matching either
    // a power-of-two strided induction variable guarded below a multiple of its stride, or a
    // zero-initialized accumulator whose per-iteration increment is dominated by a `nuw` companion
    // induction variable. Read-only; returns `true` only when every incoming edge satisfies the invariant.
    fn addo_loop_safe(self: &Self, pk: &Package, b: &Body, k: u32, i: u32, t: Inst, m: u64) bool {
        if t.op != O_ADDO || (t.aux & OV_SIGNED) != 0 || !is_int(t.ty) || t.ty == T_I128 {
            return false;
        }
        let (v, d) = if (t.a & VPARAM) != 0 {
            (t.a, t.b)
        } else if (t.b & VPARAM) != 0 {
            (t.b, t.a)
        } else {
            return false;
        };
        let vp = v & ~VPARAM;
        let hk = if vp as usize < self.pblock.len() {
            self.pblock[vp as usize]
        } else {
            NONE
        };
        if hk == NONE || hk != k && !self.dominates(hk, k) {
            return false;
        }
        if hk as usize + 1 >= self.pred_at.len() || self.pred_at[hk as usize + 1] <= self.pred_at[hk as usize] {
            return false;
        }
        let hb = b.blocks[hk as usize];
        let c_slot = vp - hb.param_start;
        let d_const = int_bits(b, d);
        let d_max: u64 = if let Some(cv) = d_const {
            let cm = cv & m;
            if cm == 0 {
                return true;
            }
            cm
        } else if let Some(ub) = self.ubound(pk, b, d, UB_DEPTH) {
            ub
        } else if let Some(mc) = mask_count_max(b, d) {
            mc
        } else {
            return false;
        };
        if d_const.is_some() && d_max >= 2 && (d_max & d_max - 1) == 0 {
            let mut ok = true;
            let mut saw_back = false;
            for px in self.pred_at[hk as usize]..self.pred_at[hk as usize + 1] {
                let pb = self.preds[px as usize];
                let pt = term(b, pb);
                let back = pb == hk || self.dominates(hk, pb);
                let mut es: [u32; 2] = [NONE; 2];
                let mut ne: usize = 0;
                if pt.op == O_JMP {
                    es[0] = pt.a;
                    ne = 1;
                } else if pt.op == O_BR {
                    es[0] = pt.b;
                    es[1] = pt.c;
                    ne = 2;
                } else {
                    ok = false;
                    break;
                }
                for ei in 0..ne {
                    let e = es[ei];
                    if b.edge_target(e) != hk {
                        continue;
                    }
                    if c_slot >= b.edge_nargs(e) {
                        ok = false;
                        break;
                    }
                    let arg = self.val_known(b.edge_arg(e, c_slot));
                    if back {
                        if arg == i {
                            saw_back = true;
                        } else {
                            ok = false;
                            break;
                        }
                    } else if !is_mult_pow2(b, arg, d_max, 4) {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    break;
                }
            }
            if ok && saw_back && self.hdr_lt_mult(b, hk, k, v, d_max) {
                return true;
            }
        }
        let mut acc_ok = true;
        let mut acc_back = false;
        for px in self.pred_at[hk as usize]..self.pred_at[hk as usize + 1] {
            let pb = self.preds[px as usize];
            let pt = term(b, pb);
            let back = pb == hk || self.dominates(hk, pb);
            let mut es: [u32; 2] = [NONE; 2];
            let mut ne: usize = 0;
            if pt.op == O_JMP {
                es[0] = pt.a;
                ne = 1;
            } else if pt.op == O_BR {
                es[0] = pt.b;
                es[1] = pt.c;
                ne = 2;
            } else {
                acc_ok = false;
                break;
            }
            for ei in 0..ne {
                let e = es[ei];
                if b.edge_target(e) != hk {
                    continue;
                }
                if c_slot >= b.edge_nargs(e) {
                    acc_ok = false;
                    break;
                }
                let arg = self.val_known(b.edge_arg(e, c_slot));
                if !back {
                    let is_z = if let Some(cv) = int_bits(b, arg) {
                        (cv & m) == 0
                    } else {
                        false
                    };
                    if !is_z {
                        acc_ok = false;
                        break;
                    }
                } else {
                    acc_back = true;
                    if !self.is_acc_step(b, hk, arg, v, i) {
                        acc_ok = false;
                        break;
                    }
                }
            }
            if !acc_ok {
                break;
            }
        }
        if !acc_ok || !acc_back {
            return false;
        }
        for iv_slot in 0..hb.param_len as u32 {
            if iv_slot == c_slot {
                continue;
            }
            let iv = VPARAM | hb.param_start + iv_slot;
            if b.type_of(iv) != t.ty {
                continue;
            }
            let mut step: u64 = 0;
            let mut all_nuw = true;
            let mut all_entry_zero = true;
            let mut all_entry_mult = true;
            let mut all_back_lt = true;
            let mut iv_ok = true;
            let mut iv_back = false;
            for px in self.pred_at[hk as usize]..self.pred_at[hk as usize + 1] {
                let pb = self.preds[px as usize];
                let pt = term(b, pb);
                let back = pb == hk || self.dominates(hk, pb);
                let mut es: [u32; 2] = [NONE; 2];
                let mut ne: usize = 0;
                if pt.op == O_JMP {
                    es[0] = pt.a;
                    ne = 1;
                } else if pt.op == O_BR {
                    es[0] = pt.b;
                    es[1] = pt.c;
                    ne = 2;
                } else {
                    iv_ok = false;
                    break;
                }
                for ei in 0..ne {
                    let e = es[ei];
                    if b.edge_target(e) != hk {
                        continue;
                    }
                    if iv_slot >= b.edge_nargs(e) {
                        iv_ok = false;
                        break;
                    }
                    let arg = self.val_known(b.edge_arg(e, iv_slot));
                    if !back {
                        let is_z = if let Some(cv) = int_bits(b, arg) {
                            (cv & m) == 0
                        } else {
                            false
                        };
                        if !is_z {
                            all_entry_zero = false;
                        }
                    } else {
                        if (arg & (VPARAM | VFLAG)) != 0 || arg == VNONE {
                            iv_ok = false;
                            break;
                        }
                        let ai = b.insts[arg as usize];
                        let is_add = ai.op == O_ADD || ai.op == O_ADDO && (ai.aux & OV_SIGNED) == 0;
                        if !is_add {
                            iv_ok = false;
                            break;
                        }
                        let st_v = if self.val_known(ai.a) == iv {
                            int_bits(b, ai.b)
                        } else if self.val_known(ai.b) == iv {
                            int_bits(b, ai.a)
                        } else {
                            Option::<u64>::None
                        };
                        if st_v.is_none() {
                            iv_ok = false;
                            break;
                        }
                        let st = st_v.unwrap() & m;
                        if st < d_max || step != 0 && step != st {
                            iv_ok = false;
                            break;
                        }
                        step = st;
                        iv_back = true;
                        if !(ai.op == O_ADD && (ai.aux & ARITH_NUW) != 0) {
                            all_nuw = false;
                        }
                        if !self.edge_lt_guard(b, pb, e, arg) {
                            all_back_lt = false;
                        }
                    }
                }
                if !iv_ok {
                    break;
                }
            }
            if !iv_ok || !iv_back || step == 0 {
                continue;
            }
            if all_nuw {
                return true;
            }
            if step == 1 && (self.hdr_lt_any(b, hk, k, iv) || all_entry_zero && all_back_lt) {
                return true;
            }
            if step >= 2 && (step & step - 1) == 0 {
                if !all_entry_zero {
                    for px in self.pred_at[hk as usize]..self.pred_at[hk as usize + 1] {
                        let pb = self.preds[px as usize];
                        if pb == hk || self.dominates(hk, pb) {
                            continue;
                        }
                        let pt = term(b, pb);
                        let mut es: [u32; 2] = [NONE; 2];
                        let ne: usize = if pt.op == O_JMP {
                            es[0] = pt.a;
                            1
                        } else if pt.op == O_BR {
                            es[0] = pt.b;
                            es[1] = pt.c;
                            2
                        } else {
                            0
                        };
                        for ei in 0..ne {
                            let e = es[ei];
                            if b.edge_target(e) != hk {
                                continue;
                            }
                            let arg = self.val_known(b.edge_arg(e, iv_slot));
                            if !is_mult_pow2(b, arg, step, 4) {
                                all_entry_mult = false;
                                break;
                            }
                        }
                        if !all_entry_mult {
                            break;
                        }
                    }
                }
                if (all_entry_zero || all_entry_mult) && self.hdr_lt_mult(b, hk, k, iv, step) {
                    return true;
                }
            }
        }
        return false;
    }

    const fn is_acc_step(self: &Self, b: &Body, hk: u32, arg: Value, v: Value, inc: Value) bool {
        if arg == v || arg == inc {
            return true;
        }
        if (arg & VPARAM) != 0 {
            let jp = arg & ~VPARAM;
            if jp as usize >= self.pblock.len() {
                return false;
            }
            let jb = self.pblock[jp as usize];
            if jb == NONE || jb == hk || !self.dominates(hk, jb) {
                return false;
            }
            let slot = jp - b.blocks[jb as usize].param_start;
            if jb as usize + 1 >= self.pred_at.len() || self.pred_at[jb as usize + 1] <= self.pred_at[jb as usize] {
                return false;
            }
            for px in self.pred_at[jb as usize]..self.pred_at[jb as usize + 1] {
                let pb = self.preds[px as usize];
                if pb == jb || self.dominates(jb, pb) {
                    return false;
                }
                let pt = term(b, pb);
                let mut es: [u32; 2] = [NONE; 2];
                let mut ne: usize = 0;
                if pt.op == O_JMP {
                    es[0] = pt.a;
                    ne = 1;
                } else if pt.op == O_BR {
                    es[0] = pt.b;
                    es[1] = pt.c;
                    ne = 2;
                } else {
                    return false;
                }
                for ei in 0..ne {
                    let e = es[ei];
                    if b.edge_target(e) != jb {
                        continue;
                    }
                    if slot >= b.edge_nargs(e) {
                        return false;
                    }
                    let a = self.val_known(b.edge_arg(e, slot));
                    if a != v && a != inc {
                        return false;
                    }
                }
            }
            return true;
        }
        if (arg & VFLAG) == 0 && arg != VNONE {
            let s = b.insts[arg as usize];
            if s.op == O_SELECT {
                let sb = self.val_known(s.b);
                let sc = self.val_known(s.c);
                return (sb == v || sb == inc) && (sc == v || sc == inc);
            }
        }
        return false;
    }

    const fn hdr_lt_bound(self: &Self, b: &Body, hk: u32, k: u32, iv: Value) Value {
        if hk == k {
            return VNONE;
        }
        let ht = term(b, hk);
        if ht.op != O_BR || (ht.a & (VPARAM | VFLAG)) != 0 || ht.a == VNONE {
            return VNONE;
        }
        let cm = b.insts[ht.a as usize];
        if cm.op != O_ICMP {
            return VNONE;
        }
        let bt = b.edge_target(ht.b);
        let bf = b.edge_target(ht.c);
        let on_true = bt != bf && (bt == k || self.dominates(bt, k)) && !(bf == k || self.dominates(bf, k));
        let on_false = bt != bf && (bf == k || self.dominates(bf, k)) && !(bt == k || self.dominates(bt, k));
        if !on_true && !on_false {
            return VNONE;
        }
        let ca = self.val_known(cm.a);
        let cb = self.val_known(cm.b);
        let aux = ast::pick(on_true, cm.aux, opposite(cm.aux));
        if ca == iv && aux == C_ULT {
            return cb;
        }
        if cb == iv && aux == C_UGT {
            return ca;
        }
        return VNONE;
    }

    const fn hdr_lt_any(self: &Self, b: &Body, hk: u32, k: u32, iv: Value) bool {
        return self.hdr_lt_bound(b, hk, k, iv) != VNONE;
    }

    fn hdr_lt_mult(self: &Self, b: &Body, hk: u32, k: u32, iv: Value, step: u64) bool {
        let bd = self.hdr_lt_bound(b, hk, k, iv);
        return bd != VNONE && is_mult_pow2(b, bd, step, 4);
    }

    const fn edge_lt_guard(self: &Self, b: &Body, pb: u32, e: u32, val: Value) bool {
        let pt = term(b, pb);
        if pt.op != O_BR || (pt.a & (VPARAM | VFLAG)) != 0 || pt.a == VNONE {
            return false;
        }
        let cm = b.insts[pt.a as usize];
        if cm.op != O_ICMP {
            return false;
        }
        let on_true = e == pt.b && e != pt.c;
        let on_false = e == pt.c && e != pt.b;
        if !on_true && !on_false {
            return false;
        }
        let aux = ast::pick(on_true, cm.aux, opposite(cm.aux));
        let ca = self.val_known(cm.a);
        let cb = self.val_known(cm.b);
        return ca == val && aux == C_ULT || cb == val && aux == C_UGT;
    }

    fn fold_checked(self: &mut Self, pk: &Package, b: &mut Body, i: u32) bool {
        let t = b.insts[i as usize];
        if is_vec(t.ty) || t.ty == T_I128 {
            return false;
        }
        let ca = int_bits(b, t.a);
        let cb = int_bits(b, t.b);
        let signed = (t.aux & OV_SIGNED) != 0;
        let base = if t.op == O_ADDO {
            O_ADD
        } else if t.op == O_SUBO {
            O_SUB
        } else {
            O_MUL
        };
        let mut val = VNONE;
        let mut flag: u64 = 0;
        if ca.is_some() && cb.is_some() {
            let mut r: u64 = 0;
            let _ = le::int_fold(base, t.ty, pk.ptr_bytes, ca.unwrap(), cb.unwrap(), &mut r);
            val = self.constant(b, t.ty, r);
            flag = le::overflows(t.op, t.ty, pk.ptr_bytes, signed, ca.unwrap(), cb.unwrap()) as u64;
        } else if t.op == O_SUBO && t.a == t.b {
            val = self.constant(b, t.ty, 0);
        } else if cb.is_some() && (cb.unwrap() == 0 && t.op != O_MULO || cb.unwrap() == 1 && t.op == O_MULO) {
            val = t.a;
        } else if cb.is_some() && cb.unwrap() == 0 && t.op == O_MULO || ca.is_some() && ca.unwrap() == 0 && t.op == O_MULO {
            val = self.constant(b, t.ty, 0);
        } else if ca.is_some() && t.op != O_SUBO && (ca.unwrap() == 0 && t.op == O_ADDO || ca.unwrap() == 1 && t.op == O_MULO) {
            val = t.b;
        } else if t.op == O_SUBO && self.known_eq(t.a, t.b) {
            val = self.constant(b, t.ty, 0);
        } else {
            return false;
        }
        self.repl[i as usize] = val;
        self.frepl[i as usize] = self.constant(b, T_I8, flag);
        return true;
    }

    @always_inline
    fn pinned_const(self: &mut Self, pk: &Package, b: &mut Body, v: Value) Value {
        if self.ub.len() == 0 || (self.ub_tags & UB_PLAIN_TAG) == 0 || v == VNONE || (v & VFLAG) != 0 || (self.ub_bloom & bloom_bit(
            v,
        )) == 0 {
            return v;
        }
        return self.pinned_const_slow(pk, b, v);
    }

    @noinline
    fn pinned_const_slow(self: &mut Self, pk: &Package, b: &mut Body, v: Value) Value {
        if int_bits(b, v).is_some() {
            return v;
        }
        let ty = b.type_of(v);
        if !is_int(ty) || ty == T_I128 || ty == T_PTR {
            return v;
        }
        let fu = switch self.ub.get(&(v as u64)) {
            Some(f) => *f,
            None => NONE,
        };
        if fu == NONE {
            return v;
        }
        let m = width_mask(ty, pk.ptr_bytes);
        let cu = int_bits(b, fu >> 1).unwrap() & width_mask(b.type_of(fu >> 1), pk.ptr_bytes);
        let hi = if (fu & 1) == 0 {
            cu
        } else if cu == 0 {
            0
        } else {
            cu - 1
        };
        if hi == 0 {
            return self.constant(b, ty, 0);
        }
        if (self.lb_bloom & bloom_bit(v)) != 0 && self.ub_has(LB_KEY) {
            if let Some(fl) = self.ub.get(&(LB_KEY | v as u64)) {
                let cl = int_bits(b, *fl >> 1).unwrap() & width_mask(b.type_of(*fl >> 1), pk.ptr_bytes);
                let lo = if (*fl & 1) == 0 || cl == m {
                    cl
                } else {
                    cl + 1
                };
                if lo == hi {
                    return self.constant(b, ty, lo);
                }
            }
        }
        return v;
    }

    @noinline
    fn visit_vec_float(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t0: Inst) bool {
        let mut t = t0;
        if t.op == O_VOP && self.mask_choose(b, k, i, &mut t) {
            b.insts[i as usize] = t;
            let r = simplify(pk, b, i);
            if r != VNONE {
                self.repl[i as usize] = r;
            } else if b.insts[i as usize].op == O_VSEL {
                let _ = self.vsel_const(b, k, i);
            }
            self.refold = true;
            return true;
        }
        if t.op == O_VEXTRACT && self.lane_load(pk, b, k, i, &mut t) || t.op == O_VOP && (self.mask_sum(
            pk,
            b,
            k,
            i,
            &mut t,
        ) || self.gather_lanes(pk, b, k, i, &mut t) || self.scatter_lanes(pk, b, k, i, &mut t) || self.lane0_access(
            pk,
            b,
            k,
            i,
            &mut t,
        )) || t.op == O_POPCNT && self.mask_count(b, k, i, &mut t) || (t.op == O_VOP || t.op == O_FADD || t.op == O_FCMP) && self.float_known(
            pk,
            b,
            i,
            &mut t,
        ) {
            b.insts[i as usize] = t;
            self.refold = true;
            return true;
        }
        if t.op == O_VOP {
            b.insts[i as usize] = t;
            let r = simplify(pk, b, i);
            if r != VNONE {
                self.repl[i as usize] = r;
                self.refold = true;
                return true;
            }
            let nt = b.insts[i as usize];
            if !same(nt, t) {
                if (op_flags(nt.op) & OF_PURE) != 0 {
                    let _ = self.number(pk, b, k, i);
                }
                self.refold = true;
                return true;
            }
        }
        if minmax_vop(t) || mask_cmp_of(b, t).is_some() {
            let h = value_hash(b, t);
            let found = switch self.pure.get(&h) {
                Some(v) => *v,
                None => NONE,
            };
            if found != NONE && same_value(b, b.insts[found as usize], t) {
                self.repl[i as usize] = found;
                return true;
            }
            self.enter(LOG_PURE, h, i);
        }
        b.insts[i as usize] = t;
        return false;
    }

    @noinline
    fn visit_assume(self: &mut Self, pk: &Package, b: &mut Body, i: u32) bool {
        let t0 = b.insts[i as usize];
        let t = self.remap_inst_ops(t0);
        b.insts[i as usize] = t;
        self.ingest_assume(pk, b, t);
        return !same(t, t0);
    }

    @noinline
    fn visit_memcpy_memset(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let mut t = b.insts[i as usize];
        let size = int_bits(b, t.c);
        if size.is_some() && size.unwrap() == 0 {
            self.repl[i as usize] = DROPPED;
            return true;
        }
        if t.op == O_MEMCPY && size.is_some() && (t.aux & MEM_VOLATILE) == 0 {
            let n = size.unwrap();
            let ty = if n == 1 {
                T_I8
            } else if n == 2 {
                T_I16
            } else if n == 4 {
                T_I32
            } else if n == 8 {
                T_I64
            } else {
                T_NONE
            };
            let wait = (ty != T_NONE || n >= 1 && n <= 32) && self.wait_copies && (self.slot_copy(b, t.a) || self.slot_copy(
                b,
                t.b,
            ));
            self.waited = self.waited || wait;
            if !wait && n >= 1 && n <= 32 {
                let (di, ro_off) = ro_span(pk, b, t.b, 0, n as i64);
                if di != NONE {
                    let (base, base_off) = if is_op(b, t.a, O_PTRADD) && b.insts[t.a as usize].b == VNONE && (pk.ptr_bytes > 4 || (b.insts[t.a as usize].aux & PTR_INBOUNDS) != 0) {
                        (b.insts[t.a as usize].a, (b.insts[t.a as usize].c as i32) as i64)
                    } else {
                        (t.a, 0i64)
                    };
                    if base_off >= i32::MIN as i64 && base_off + n as i64 <= i32::MAX as i64 {
                        let d = pk.data[di as usize];
                        let mut pos: u64 = 0;
                        while pos < n {
                            let rem = n - pos;
                            let csz: u64 = if rem >= 8 {
                                8
                            } else if rem >= 4 {
                                4
                            } else if rem >= 2 {
                                2
                            } else {
                                1
                            };
                            let mut v: u64 = 0;
                            for q in 0..csz {
                                let at = ro_off + (pos + q) as i64;
                                if at < d.nbytes as i64 {
                                    v |= pk.bytes[(d.bytes as i64 + at) as usize] as u64 << 8 * q;
                                }
                            }
                            let vc = self.constant(b, int_type(csz as u32), v);
                            let st = Inst {
                                op: O_STORE,
                                ty: T_NONE,
                                aux: 0,
                                a: base,
                                b: vc,
                                c: (base_off + pos as i64) as u32,
                            };
                            if pos + csz < n {
                                let _ = self.before(b, k, i, st);
                            } else {
                                t = st;
                                b.insts[i as usize] = t;
                            }
                            pos += csz;
                        }
                    }
                }
            }
            if t.op == O_MEMCPY && ty != T_NONE && !wait {
                let v = self.before(b, k, i, Inst { op: O_LOAD, ty: ty, aux: 0, a: t.b, b: VNONE, c: 0 });
                t = Inst { op: O_STORE, ty: T_NONE, aux: 0, a: t.a, b: v, c: 0 };
                b.insts[i as usize] = t;
            }
        }
        let fill = if t.op == O_MEMSET && (t.aux & MEM_VOLATILE) == 0 {
            int_bits(b, t.b)
        } else {
            Option::<u64>::None
        };
        if size.is_some() && fill.is_some() {
            let n = size.unwrap();
            if n == 1 || n == 2 || n == 4 || n == 8 {
                let ty = int_type(n as u32);
                let v = self.constant(b, ty, (fill.unwrap() & 0xFF) * 0x0101010101010101 & width_mask(ty, 8));
                let (base, off) = if is_op(b, t.a, O_PTRADD) && b.insts[t.a as usize].b == VNONE && (pk.ptr_bytes > 4 || (b.insts[t.a as usize].aux & PTR_INBOUNDS) != 0) {
                    (b.insts[t.a as usize].a, b.insts[t.a as usize].c)
                } else {
                    (t.a, 0u32)
                };
                t = Inst { op: O_STORE, ty: T_NONE, aux: 0, a: base, b: v, c: off };
                b.insts[i as usize] = t;
            }
        }
        if t.op == O_MEMCPY && (t.aux & MEM_VOLATILE) == 0 && size.is_some() && self.result_into(pk, b, k, i, t) {
            return true;
        }
        if t.op == O_MEMCPY && (t.aux & MEM_VOLATILE) == 0 && size.is_some() {
            let m = self.recall(t.b, self.pprior, T_NONE, self.tprior, 0);
            let mut fwd = false;
            if m != VNONE {
                let c = b.insts[m as usize];
                let ca = self.base(b, c.a);
                let cb = self.base(b, c.b);
                let apart = (c.aux & MEM_OVERLAP) == 0 || ca != NONE && cb != NONE && ca != cb;
                if c.op == O_MEMCPY && c.a == t.b && int_bits(b, c.c) == size && c.b != t.b && apart {
                    t.b = c.b;
                    t.aux |= MEM_OVERLAP;
                    b.insts[i as usize] = t;
                    self.his_ready = false;
                    fwd = true;
                }
            }
            if !fwd {
                let sb = self.base(b, t.b) as usize;
                if sb != NONE as usize && !self.sesc[sb] && self.wat[sb + 1] - self.wat[sb] == 1 {
                    let w = self.wl[self.wat[sb] as usize];
                    let off = self.base_off(t.b);
                    let sz = size.unwrap() as i64;
                    if w.copy != NONE && w.off == off && w.end == off + sz && w.blk != k && self.dominates(w.blk, k) && self.inner[k as usize] == self.inner[w.blk as usize] && self.repl[w.copy as usize] == VNONE {
                        let c = b.insts[w.copy as usize];
                        let src = self.val(c.b);
                        if c.op == O_MEMCPY && (c.aux & MEM_VOLATILE) == 0 && src != VNONE && src != t.b && self.base(
                            b,
                            src,
                        ) != sb as u32 && self.copy_src_clean(pk, b, w.copy, w.blk, k, i, src, sz, true) {
                            t.b = src;
                            t.aux |= MEM_OVERLAP;
                            b.insts[i as usize] = t;
                            self.his_ready = false;
                        }
                    }
                }
            }
            self.enter(LOG_MEM, place_hash(t.a, self.pstate, T_NONE, self.tstate[0], 0), self.places.len() as u32);
            self.places.push(
                Place { addr: t.a, off: self.pstate, ty: T_NONE, tag: 0, state: self.tstate[0], val: i, mem: 0 },
            );
            if i as usize < self.copy_st.len() {
                self.copy_st[i as usize] = self.tstate[0];
                self.copy_pst[i as usize] = self.pstate;
            }
        }
        if t.op == O_MEMSET && (t.aux & MEM_VOLATILE) == 0 && size.is_some() && fill.is_some() {
            self.enter(LOG_MEM, place_hash(t.a, self.pstate, T_NONE, self.tstate[0], 0), self.places.len() as u32);
            self.places.push(
                Place { addr: t.a, off: self.pstate, ty: T_NONE, tag: 0, state: self.tstate[0], val: i, mem: 0 },
            );
        }
        if t.op == O_MEMCPY && (t.aux & MEM_OVERLAP) != 0 {
            let ca = self.base(b, t.a);
            let cb = self.base(b, t.b);
            let sa = if (t.a & (VPARAM | VFLAG)) == 0 && t.a as usize < self.pder.len() {
                self.pder[t.a as usize]
            } else {
                NONE
            };
            let sb = if (t.b & (VPARAM | VFLAG)) == 0 && t.b as usize < self.pder.len() {
                self.pder[t.b as usize]
            } else {
                NONE
            };
            let a_foreign = sa != NONE && !self.pleak[sa as usize] && ((t.b & (VPARAM | VFLAG)) != 0 || t.b as usize < self.pder.len() && self.pder[t.b as usize] != sa);
            let b_foreign = sb != NONE && !self.pleak[sb as usize] && ((t.a & (VPARAM | VFLAG)) != 0 || t.a as usize < self.pder.len() && self.pder[t.a as usize] != sb);
            let mut same_apart = false;
            if ca != NONE && ca == cb && size.is_some() {
                let diff = self.base_off(t.a) - self.base_off(t.b);
                let dist = if diff < 0 {
                    0i64.wrapping_sub(diff)
                } else {
                    diff
                };
                same_apart = dist as u64 >= size.unwrap();
            }
            if ca != NONE && cb != NONE && ca != cb || a_foreign || b_foreign || same_apart {
                t.aux &= ~MEM_OVERLAP;
                b.insts[i as usize] = t;
            }
        }
        return false;
    }

    @noinline
    fn ret_cmp_through(self: &mut Self, pk: &Package, b: &mut Body, k: u32, e: u32) (bool, Value) {
        let jb = b.blocks[b.edge_target(e) as usize];
        if jb.len < 2 || jb.len > 4 || b.insts[(jb.start + jb.len - 1) as usize].op != O_RET {
            return (false, VNONE);
        }
        let r = b.insts[(jb.start + jb.len - 1) as usize];
        if r.a == VNONE || (r.a & (VPARAM | VFLAG)) != 0 || r.a < jb.start || r.a >= jb.start + jb.len - 1 {
            return (false, VNONE);
        }
        for q in jb.start..jb.start + jb.len - 1 {
            let qi = b.insts[q as usize];
            if q == r.a {
                if qi.op != O_ICMP || qi.aux > C_UGE {
                    return (false, VNONE);
                }
            } else if qi.op != O_ICONST || qi.ty == T_I128 {
                return (false, VNONE);
            }
        }
        let rc = b.insts[r.a as usize];
        let mut ops: [Value; 2] = [rc.a, rc.b];
        for side in 0..2 {
            let mut v = ops[side];
            if v == VNONE || (v & VFLAG) != 0 {
                return (false, VNONE);
            }
            if (v & VPARAM) != 0 {
                let p = v & ~VPARAM;
                if p >= jb.param_start && p < jb.param_start + jb.param_len {
                    v = self.val(b.edge_arg(e, p - jb.param_start));
                }
            } else if v >= jb.start && v < jb.start + jb.len - 1 {
                let kv = int_bits(b, v).unwrap();
                v = self.constant(b, b.type_of(v), kv);
            } else if v as usize >= self.blk_of.len() || self.blk_of[v as usize] == b.edge_target(e) {
                return (false, VNONE);
            }
            ops[side] = self.val(v);
        }
        let probe = Inst { op: O_ICMP, ty: rc.ty, aux: rc.aux, a: ops[0], b: ops[1], c: VNONE };
        let f = switch order_test(b, probe, pk.ptr_bytes) {
            Some(x) => x,
            None => {
                let ca = int_bits(b, ops[0]);
                let cb = int_bits(b, ops[1]);
                if ca.is_some() && cb.is_some() {
                    iconst(rc.ty, le::icmp(rc.aux, b.type_of(ops[0]), pk.ptr_bytes, ca.unwrap(), cb.unwrap()) as u64)
                } else if ca.is_some() || cb.is_some() {
                    let (sk, sr) = sel_cmp(b, probe, pk.ptr_bytes, ca.is_none(), SEL_CMP_DEPTH);
                    if sk == SC_VALUE && b.type_of(sr) == rc.ty {
                        return (true, sr);
                    }
                    if sk <= 1 {
                        iconst(rc.ty, sk)
                    } else {
                        return (false, VNONE);
                    }
                } else {
                    return (false, VNONE);
                }
            },
        };
        if f.op == O_ICONST {
            return (true, self.constant(b, f.ty, f.b as u64 << 32 | f.a as u64));
        }
        let found = switch self.pure.get(&value_hash(b, f)) {
            Some(v) => *v,
            None => NONE,
        };
        if found != NONE && same_value(b, b.insts[found as usize], f) {
            return (true, found);
        }
        let nv = self.at_end(b, k, f);
        return (true, nv);
    }

    fn zext_cancel(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if t.op != O_ADD && t.op != O_SUB || is_vec(t.ty) || !is_int(t.ty) || t.ty == T_I128 || t.ty == T_PTR {
            return false;
        }
        if t.a == VNONE || (t.a & (VPARAM | VFLAG)) != 0 || b.insts[t.a as usize].op != O_ZEXT {
            return false;
        }
        let k2o = int_bits(b, t.b);
        if k2o.is_none() {
            return false;
        }
        let z = b.insts[t.a as usize];
        let w = z.a;
        if w == VNONE || (w & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let wi = b.insts[w as usize];
        let nt = wi.ty;
        if !is_int(nt) || is_vec(nt) || nt == T_I128 || nt == T_PTR {
            return false;
        }
        let nbits = type_bits(nt, pk.ptr_bytes);
        let wbits = type_bits(t.ty, pk.ptr_bytes);
        if wbits <= nbits {
            return false;
        }
        if wi.op != O_ADD && wi.op != O_ADDO && wi.op != O_SUB && wi.op != O_SUBO {
            return false;
        }
        let k1o = int_bits(b, wi.b);
        if k1o.is_none() {
            return false;
        }
        let nmask = width_mask(nt, pk.ptr_bytes);
        let k1 = k1o.unwrap() & nmask;
        let is_add_in = wi.op == O_ADD || wi.op == O_ADDO;
        let no_wrap = if is_add_in {
            wi.op == O_ADD && (wi.aux & ARITH_NUW) != 0 || (switch self.ubound(pk, b, wi.a, UB_DEPTH) {
                Some(hi) => (hi & nmask) <= nmask - k1,
                None => false,
            })
        } else {
            wi.op == O_SUB && (wi.aux & ARITH_NUW) != 0 || (switch self.lbound(pk, b, wi.a, UB_DEPTH) {
                Some(lo) => (lo & nmask) >= k1,
                None => false,
            })
        };
        if !no_wrap {
            return false;
        }
        let wmask = width_mask(t.ty, pk.ptr_bytes);
        let k2m = k2o.unwrap() & wmask;
        let d1 = if is_add_in {
            k1
        } else {
            0u64.wrapping_sub(k1) & wmask
        };
        let d2 = if t.op == O_ADD {
            k2m
        } else {
            0u64.wrapping_sub(k2m) & wmask
        };
        let delta = d1.wrapping_add(d2) & wmask;
        if delta != 0 {
            self.readers(b);
            if t.a as usize >= self.icount.len() || self.icount[t.a as usize] > 1 || w as usize >= self.icount.len() || self.icount[w as usize] > 1 {
                return false;
            }
        }
        let zi = Inst { op: O_ZEXT, ty: t.ty, aux: 0, a: wi.a, b: VNONE, c: VNONE };
        let zh = value_hash(b, zi);
        let zf = switch self.pure.get(&zh) {
            Some(v) => *v,
            None => NONE,
        };
        let zx = if zf != NONE && same_value(b, b.insts[zf as usize], zi) {
            zf
        } else {
            self.before(b, k, i, zi)
        };
        if delta == 0 {
            self.repl[i as usize] = zx;
            self.refold = true;
            return true;
        }
        let kv = self.constant(b, t.ty, delta);
        b.insts[i as usize] = Inst { op: O_ADD, ty: t.ty, aux: 0, a: zx, b: kv, c: VNONE };
        self.refold = true;
        return true;
    }

    fn icmp_bool_logic(self: &mut Self, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if t.op != O_ICMP || t.ty != T_I8 || is_vec(t.ty) || t.aux != C_UGT && t.aux != C_ULT && t.aux != C_UGE && t.aux != C_ULE {
            return false;
        }
        if t.a == VNONE || t.b == VNONE || (t.a & (VPARAM | VFLAG)) != 0 || (t.b & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        if b.type_of(t.a) != T_I8 || !zero_one(b, t.a, ZO_DEPTH) || !zero_one(b, t.b, ZO_DEPTH) {
            return false;
        }
        let flip_rhs = t.aux == C_UGT || t.aux == C_UGE;
        let fv = ast::pick(flip_rhs, t.b, t.a);
        let kv = ast::pick(flip_rhs, t.a, t.b);
        let fi = b.insts[fv as usize];
        if fi.op != O_ICMP {
            return false;
        }
        let inv = Inst { op: O_ICMP, ty: T_I8, aux: opposite(fi.aux), a: fi.a, b: fi.b, c: VNONE };
        let ih = value_hash(b, inv);
        let existing = switch self.pure.get(&ih) {
            Some(v) => *v,
            None => NONE,
        };
        let nv = if existing != NONE && same_value(b, b.insts[existing as usize], inv) {
            existing
        } else {
            self.before(b, k, i, inv)
        };
        let bop = ast::pick(t.aux == C_UGT || t.aux == C_ULT, O_AND, O_OR);
        b.insts[i as usize] = Inst { op: bop, ty: T_I8, aux: 0, a: kv, b: nv, c: VNONE };
        self.refold = true;
        return true;
    }

    fn visit_br_slow(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t0: Inst) Inst {
        let mut t = t0;
        let nc = self.coalesce_checks(pk, b, k, i, t);
        if nc != VNONE {
            t.a = nc;
        }
        let e = self.diamond(pk, b, k, i, t);
        if e != NONE {
            return jump(e);
        }
        let r = self.ret_diamond(pk, b, k, i, t);
        if r != NONE {
            if (r & (VPARAM | VFLAG)) == 0 {
                let rop = b.insts[r as usize].op;
                if rop == O_ICMP || rop == O_OR || rop == O_AND {
                    self.refold = true;
                }
            }
            return Inst { op: O_RET, ty: T_NONE, aux: 0, a: r, b: VNONE, c: VNONE };
        }
        let e2 = self.twin_sides(pk, b, k, i, t);
        if e2 != NONE {
            return jump(e2);
        }
        let t2 = self.common_true(pk, b, k, i, t);
        if t2.a == t.a && t2.b == t.b && t2.c == t.c {
            self.hoist_common(pk, b, k, t);
        }
        if t2.op == O_BR {
            self.hoist_common_tls(pk, b, k, t2);
        }
        return t2;
    }

    // Rewrites and simplifies block `k`'s terminator `i` during the dominator-tree GVN walk.
    // Substitutes replaced operands and pinned constants, folds constant or order-decided `O_BR`/
    // `O_SWITCH` into `O_JMP`, collapses `O_JMP` to a trivial `O_RET`, strips branch-redundant
    // `O_SELECT` edge arguments, and propagates join facts onto outgoing edges.
    @noinline
    pub(module) fn visit_term(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let op = b.insts[i as usize].op;
        if op == O_UNREACHABLE {
            return false;
        }
        if op == O_RET {
            let a0 = b.insts[i as usize].a;
            if a0 == VNONE {
                return false;
            }
            let mut a = self.val(a0);
            if unlikely((self.ub_tags & UB_PLAIN_TAG) != 0) && self.ub.len() != 0 && a != VNONE && (self.ub_bloom & bloom_bit(
                a,
            )) != 0 {
                a = self.pinned_const(pk, b, a);
            }
            if a == a0 {
                return false;
            }
            b.insts.index_mut(i as usize).a = a;
            return true;
        }
        if op == O_PANIC {
            let b0 = b.insts[i as usize].b;
            if b0 == VNONE {
                return false;
            }
            let bv = self.val(b0);
            if bv == b0 {
                return false;
            }
            b.insts.index_mut(i as usize).b = bv;
            return true;
        }
        let t0 = b.insts[i as usize];
        let mut t = t0;
        if op == O_JMP {
            let x = t.a;
            for q in 0..b.edge_nargs(x) {
                let at = (x + 2 + q) as usize;
                b.pool[at] = self.val(b.pool[at]);
            }
        } else if op == O_BR {
            t.a = self.val(t.a);
            for side in 0..2u32 {
                let x = ast::pick(side == 0, t.b, t.c);
                for q in 0..b.edge_nargs(x) {
                    let at = (x + 2 + q) as usize;
                    b.pool[at] = self.val(b.pool[at]);
                }
            }
            if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                let n = b.insts[t.a as usize];
                if n.op == O_XOR && int_bits(b, n.b) == Some(1u64) && zero_one(b, n.a, ZO_DEPTH) {
                    t = Inst { op: O_BR, ty: t.ty, aux: br_swap(t.aux), a: n.a, b: t.c, c: t.b };
                }
            }
            let mut c = int_bits(b, t.a);
            if c.is_none() {
                if let Some(x) = self.cond.get(&(t.a as u64)) {
                    c = Some(*x);
                } else {
                    if (t.a & VFLAG) != 0 {
                        let u = t.a & ~VFLAG;
                        if u as usize < b.insts.len() {
                            let ut = b.insts[u as usize];
                            if ut.op == O_SUBO && (ut.aux & OV_SIGNED) == 0 && !is_vec(ut.ty) && ut.ty != T_I128 {
                                let ua = self.val_known(ut.a);
                                let ub = self.val_known(ut.b);
                                let no_uf = ua == ub || self.le_holds(pk, b, ub, ua, 2) || {
                                    let la = self.lbound(pk, b, ua, UB_DEPTH);
                                    let hb = self.ubound(pk, b, ub, UB_DEPTH);
                                    la.is_some() && hb.is_some() && la.unwrap() >= hb.unwrap()
                                };
                                if no_uf {
                                    c = Some(0);
                                }
                            }
                        }
                    } else {
                        c = self.order_decided(pk, b, t.a);
                    }
                }
            }
            if c.is_some() {
                t = jump(ast::pick(c.unwrap() != 0, t.b, t.c));
            } else {
                t = self.visit_br_slow(pk, b, k, i, t);
            }
        } else {
            t.a = self.val(t.a);
            if unlikely((self.ub_tags & UB_PLAIN_TAG) != 0) && self.ub.len() != 0 && (self.ub_bloom & bloom_bit(t.a)) != 0 {
                t.a = self.pinned_const(pk, b, t.a);
            }
            let nec = t.aux as u32 + 1;
            for e in 0..nec {
                let x = b.switch_edge(t, e);
                for q in 0..b.edge_nargs(x) {
                    let at = (x + 2 + q) as usize;
                    b.pool[at] = self.val(b.pool[at]);
                }
            }
            if let Some(cv) = int_bits(b, t.a) {
                let m = width_mask(b.type_of(t.a), pk.ptr_bytes);
                let mut e = b.switch_edge(t, t.aux);
                for q in 0..t.aux as u32 {
                    if (b.words[(t.b + q) as usize] & m) == cv {
                        e = b.switch_edge(t, q);
                        break;
                    }
                }
                t = jump(e);
            } else {
                let mut folded_sel = false;
                let mut sa = t.a;
                let mut cast_op: u8 = 0;
                if sa != VNONE && (sa & (VPARAM | VFLAG)) == 0 {
                    let cs = b.insts[sa as usize];
                    if cs.op == O_ZEXT || cs.op == O_SEXT || cs.op == O_TRUNC {
                        cast_op = cs.op;
                        sa = cs.a;
                    }
                }
                if sa != VNONE && (sa & (VPARAM | VFLAG)) == 0 && b.insts[sa as usize].op == O_SELECT {
                    let sel = b.insts[sa as usize];
                    let sc = self.val(sel.a);
                    if sc != VNONE && b.type_of(sc) == T_I8 {
                        if let Some(k1) = int_bits(b, self.val(sel.b)) {
                            if let Some(k2) = int_bits(b, self.val(sel.c)) {
                                let sw_ty = b.type_of(t.a);
                                let m = width_mask(sw_ty, pk.ptr_bytes);
                                let v1 = if cast_op != 0 {
                                    le::int_convert(cast_op, sel.ty, sw_ty, pk.ptr_bytes, k1)
                                } else {
                                    k1 & m
                                };
                                let v2 = if cast_op != 0 {
                                    le::int_convert(cast_op, sel.ty, sw_ty, pk.ptr_bytes, k2)
                                } else {
                                    k2 & m
                                };
                                let de = b.switch_edge(t, t.aux);
                                let mut e1 = de;
                                let mut e2 = de;
                                for q in 0..t.aux as u32 {
                                    let wv = b.words[(t.b + q) as usize] & m;
                                    if e1 == de && wv == v1 {
                                        e1 = b.switch_edge(t, q);
                                    }
                                    if e2 == de && wv == v2 {
                                        e2 = b.switch_edge(t, q);
                                    }
                                }
                                t = if same_edge(b, e1, e2) {
                                    jump(e1)
                                } else {
                                    Inst { op: O_BR, ty: T_NONE, aux: 0, a: sc, b: e1, c: e2 }
                                };
                                self.refold = true;
                                folded_sel = true;
                            }
                        }
                    }
                }
                if !folded_sel {
                    self.hoist_common(pk, b, k, t);
                    self.hoist_common_tls(pk, b, k, t);
                }
            }
        }
        if t.op == O_JMP {
            let (ok, r) = ret_through(b, t.a);
            let v = self.val(r);
            let x = v & ~VFLAG;
            if ok && (v == VNONE || (v & VPARAM) != 0 || x as usize >= self.blk_of.len() || self.blk_of[x as usize] != b.edge_target(
                t.a,
            )) {
                t = Inst { op: O_RET, ty: T_NONE, aux: 0, a: v, b: VNONE, c: VNONE };
            } else {
                let (cok, cr) = self.ret_cmp_through(pk, b, k, t.a);
                if cok {
                    t = Inst { op: O_RET, ty: T_NONE, aux: 0, a: cr, b: VNONE, c: VNONE };
                    self.refold = true;
                }
            }
        } else if t.op == O_BR {
            for side in 0..2 {
                let e = ast::pick(side == 0, t.b, t.c);
                let na = b.edge_nargs(e);
                let mut ch = false;
                for q in 0..na {
                    let a = self.val(b.edge_arg(e, q));
                    if (a & (VPARAM | VFLAG)) == 0 && a != VNONE && b.insts[a as usize].op == O_SELECT && self.val(
                        b.insts[a as usize].a,
                    ) == t.a {
                        ch = true;
                        break;
                    }
                }
                if ch {
                    self.uses.truncate(0);
                    for q in 0..na {
                        let a = self.val(b.edge_arg(e, q));
                        if (a & (VPARAM | VFLAG)) == 0 && a != VNONE && b.insts[a as usize].op == O_SELECT && self.val(
                            b.insts[a as usize].a,
                        ) == t.a {
                            let s = b.insts[a as usize];
                            self.uses.push(self.val(ast::pick(side == 0, s.b, s.c)));
                        } else {
                            self.uses.push(a);
                        }
                    }
                    let ne = b.edge(b.edge_target(e), &self.uses);
                    if side == 0 {
                        t.b = ne;
                    } else {
                        t.c = ne;
                    }
                }
            }
            if t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && self.blk_of[t.a as usize] == k && !self.moved[t.a as usize] && b.insts[t.a as usize].op == O_ICMP {
                self.step_next(b, k, t);
            }
        }
        if op == O_JMP || op == O_BR {
            self.join_out(pk, b, k, t0, t);
        }
        b.insts[i as usize] = t;
        return !same(t, t0);
    }

    // Visits non-terminator instruction `i` in block `k` during the dominator-tree GVN/CSE/LICM
    // pass. Substitutes replaced operands (preserving `O_SECRET`/`O_PUBLIC` barriers from constant
    // pinning), runs pre-simplification (`OF_VISIT_PRE`), then dispatches pure value numbering and
    // checked-op/fast-math folding, load forwarding/GVN/hoisting, store coalescing/DSE/remembering,
    // and read-only call or TLS `O_SYMADDR` CSE. Returns `true` if `i` or its replacement changed.
    // Bounded same-block backward slot-byte forwarding across read-only calls and disjoint stores.
    fn slot_const_load(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: Inst) Value {
        if (t.aux & (MEM_VOLATILE | MEM_BLOCK)) != 0 || is_vec(t.ty) || !(is_int(t.ty) && t.ty != T_I128 || t.ty == T_PTR) {
            return VNONE;
        }
        let s = self.base(b, t.a);
        if s == NONE || s as usize >= b.slots.len() || b.slots[s as usize].size > 64 {
            return VNONE;
        }
        let sz = type_bytes(t.ty, pk.ptr_bytes) as i64;
        let off = self.base_off(t.a) + (t.c as i32) as i64;
        if sz <= 0 || sz > 8 || off < 0 || off + sz > b.slots[s as usize].size as i64 {
            return VNONE;
        }
        let priv_s = s as usize < self.pleak.len() && !self.pleak[s as usize];
        let bk = b.blocks[k as usize];
        let mut bytes: [u8; 8] = [0; 8];
        let mut got: u8 = 0;
        let want: u8 = ((1u32 << sz as u32) - 1) as u8;
        let mut j = i;
        let mut steps: u32 = 0;
        while j > bk.start && steps < 64 {
            j -= 1;
            steps += 1;
            if self.repl[j as usize] == DROPPED || self.moved[j as usize] {
                continue;
            }
            let u = b.insts[j as usize];
            if u.op == O_STORE {
                if (u.aux & MEM_VOLATILE) != 0 {
                    return VNONE;
                }
                let ua = self.val_known(u.a);
                let ua_s = if ua != VNONE && (ua & (VPARAM | VFLAG)) == 0 && ua as usize < self.pder.len() {
                    self.pder[ua as usize]
                } else {
                    NONE
                };
                let sb = if ua != VNONE {
                    self.base(b, ua)
                } else {
                    NONE
                };
                if sb != NONE && sb < b.slots.len() as u32 {
                    if sb != s {
                        continue;
                    }
                    let so = self.base_off(ua) + (u.c as i32) as i64;
                    let ssz = type_bytes(b.type_of(u.b), pk.ptr_bytes) as i64;
                    if so + ssz <= off || so >= off + sz {
                        continue;
                    }
                    if got == 0 && so == off && ssz == sz && b.type_of(u.b) == t.ty {
                        return self.val(u.b);
                    }
                    let ub = self.val(u.b);
                    if let Some(cv) = int_bits(b, ub) {
                        if ssz > 0 && ssz <= 8 {
                            for bi in 0..sz {
                                let p = off + bi;
                                if p >= so && p < so + ssz && (got >> bi as u8 & 1) == 0 {
                                    bytes[bi as usize] = (cv >> ((p - so) * 8) as u64 & 0xFF) as u8;
                                    got |= 1u8 << bi as u8;
                                }
                            }
                            if got == want {
                                let mut out: u64 = 0;
                                for bi in 0..sz as usize {
                                    out |= bytes[bi] as u64 << (bi * 8) as u64;
                                }
                                return self.constant(b, t.ty, out);
                            }
                            continue;
                        }
                    }
                    return VNONE;
                }
                if ua_s != NONE && ua_s != s {
                    continue;
                }
                if priv_s && ua_s != s {
                    continue;
                }
                return VNONE;
            }
            if u.op == O_MEMSET {
                if (u.aux & MEM_VOLATILE) != 0 {
                    return VNONE;
                }
                let ua = self.val_known(u.a);
                let ua_s = if ua != VNONE && (ua & (VPARAM | VFLAG)) == 0 && ua as usize < self.pder.len() {
                    self.pder[ua as usize]
                } else {
                    NONE
                };
                let sb = if ua != VNONE {
                    self.base(b, ua)
                } else {
                    NONE
                };
                if sb != NONE && sb < b.slots.len() as u32 {
                    if sb != s {
                        continue;
                    }
                    let mo = self.base_off(ua);
                    let nopt = int_bits(b, self.val(u.c));
                    let bopt = int_bits(b, self.val(u.b));
                    if nopt.is_some() && bopt.is_some() {
                        let n = nopt.unwrap() as i64;
                        if mo + n <= off || mo >= off + sz {
                            continue;
                        }
                        let bv = (bopt.unwrap() & 0xFF) as u8;
                        for bi in 0..sz {
                            let p = off + bi;
                            if p >= mo && p < mo + n && (got >> bi as u8 & 1) == 0 {
                                bytes[bi as usize] = bv;
                                got |= 1u8 << bi as u8;
                            }
                        }
                        if got == want {
                            let mut out: u64 = 0;
                            for bi in 0..sz as usize {
                                out |= bytes[bi] as u64 << (bi * 8) as u64;
                            }
                            return self.constant(b, t.ty, out);
                        }
                        continue;
                    }
                    return VNONE;
                }
                if ua_s != NONE && ua_s != s {
                    continue;
                }
                if priv_s && ua_s != s {
                    continue;
                }
                return VNONE;
            }
            if u.op == O_MEMCPY {
                let ua = self.val_known(u.a);
                let ua_s = if ua != VNONE && (ua & (VPARAM | VFLAG)) == 0 && ua as usize < self.pder.len() {
                    self.pder[ua as usize]
                } else {
                    NONE
                };
                let sb = if ua != VNONE {
                    self.base(b, ua)
                } else {
                    NONE
                };
                if sb == s {
                    if let Some(csz) = int_bits(b, self.val(u.c)) {
                        let mo = self.base_off(ua);
                        if csz <= 1u64 << 40 && (mo + csz as i64 <= off || mo >= off + sz) {
                            continue;
                        }
                    }
                }
                if ua_s != NONE && ua_s != s {
                    continue;
                }
                if priv_s && ua_s != s {
                    continue;
                }
                return VNONE;
            }
            if u.op == O_CALL {
                let fx = self.call_fx(pk, b, u);
                if (fx & (FX_WRITE | FX_ARG | FX_PREEMPT)) == 0 {
                    continue;
                }
                let nm = pk.spell(pk.syms[b.syms[u.a as usize] as usize].name);
                if nm == "sugar_write_out" || nm == "sugar_write_out_ln" || nm == "sugar_write_err" || nm == "sugar_write_err_ln" || nm == "puts" || nm == "memcmp" || nm == "strlen" || nm == "memchr" {
                    continue;
                }
                if (fx & (FX_WRITE | FX_PREEMPT)) == 0 {
                    let wargs = self.call_wargs(pk, b, u);
                    let mut safe_call = true;
                    for q in 0..u.aux as u32 {
                        if q < 64 && (wargs >> q as u64 & 1) == 0 {
                            continue;
                        }
                        let av = self.val_known(b.pool[(u.c + q) as usize]);
                        let av_s = if av != VNONE && (av & (VPARAM | VFLAG)) == 0 && av as usize < self.pder.len() {
                            self.pder[av as usize]
                        } else {
                            NONE
                        };
                        if av_s != NONE && av_s != s {
                            continue;
                        }
                        if priv_s && av_s != s {
                            continue;
                        }
                        safe_call = false;
                        break;
                    }
                    if safe_call {
                        continue;
                    }
                }
                if priv_s {
                    let rw = self.call_wargs(pk, b, u) | self.call_esc(pk, b, u);
                    let mut safe_call = true;
                    for q in 0..u.aux as u32 {
                        let av = self.val_known(b.pool[(u.c + q) as usize]);
                        let av_s = if av != VNONE && (av & (VPARAM | VFLAG)) == 0 && av as usize < self.pder.len() {
                            self.pder[av as usize]
                        } else {
                            NONE
                        };
                        if av_s == s && (q >= 64 || (rw >> q as u64 & 1) != 0) {
                            safe_call = false;
                            break;
                        }
                    }
                    if safe_call {
                        continue;
                    }
                }
                return VNONE;
            }
            if (op_flags(u.op) & OF_MEM_WRITE) != 0 && !(u.op == O_SYS && sys_is_prefetch(u.aux)) {
                return VNONE;
            }
        }
        return VNONE;
    }

    fn note_deref_nonnull(self: &mut Self, b: &Body, ptr: Value, inst_off: i64) {
        let mut has_nn = self.ub_has(NONNULL_KEY);
        let mut cur = ptr;
        let mut off = inst_off;
        for _ in 0..8 {
            if cur == VNONE || (cur & VFLAG) != 0 {
                break;
            }
            if (cur & VPARAM) == 0 {
                let op = b.insts[cur as usize].op;
                if op == O_SLOTADDR || op == O_SYMADDR {
                    break;
                }
            }
            if off >= 0 && off < 4096 && (!has_nn || self.ub.get(&(NONNULL_KEY | cur as u64)).is_none()) {
                self.enter(LOG_UB, NONNULL_KEY | cur as u64, 1);
                has_nn = true;
            }
            if (cur & VPARAM) != 0 {
                break;
            }
            let x = b.insts[cur as usize];
            if x.op != O_PTRADD || x.b != VNONE {
                break;
            }
            off += x.c as i32;
            cur = x.a;
        }
    }

    const fn narrow_rotate_lshr_src(
        self: &Self,
        pk: &Package,
        b: &Body,
        v0: Value,
        nty: u8,
        nb: u64,
        wmask: u64,
        nmask: u64,
    ) (u8, Value) {
        let v = self.val(v0);
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return (0, VNONE);
        }
        let vi = b.insts[v as usize];
        if vi.op == O_ZEXT {
            let vt = b.type_of(vi.a);
            if vt == nty {
                return (1, self.val(vi.a));
            }
            if is_int(vt) && vt != T_I128 && type_bits(vt, pk.ptr_bytes) < nb as u32 {
                return (2, self.val(vi.a));
            }
            return (0, VNONE);
        }
        if vi.op == O_AND {
            let (u0, kc_opt) = if let Some(kc) = int_bits(b, vi.b) {
                (vi.a, Some(kc))
            } else if let Some(kc) = int_bits(b, vi.a) {
                (vi.b, Some(kc))
            } else {
                (VNONE, Option::<u64>::None)
            };
            if let Some(kc) = kc_opt {
                let km = kc & wmask;
                if (km & ~nmask) == 0 {
                    if km == nmask {
                        let u = self.val(u0);
                        if u != VNONE && (u & (VPARAM | VFLAG)) == 0 && b.insts[u as usize].op == O_ZEXT {
                            let ut = b.type_of(b.insts[u as usize].a);
                            if ut == nty {
                                return (1, self.val(b.insts[u as usize].a));
                            }
                            if is_int(ut) && ut != T_I128 && type_bits(ut, pk.ptr_bytes) < nb as u32 {
                                return (2, self.val(b.insts[u as usize].a));
                            }
                        }
                        return (3, u);
                    }
                    return (3, v);
                }
            }
        }
        return (0, VNONE);
    }

    fn narrow_widened_rotate(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: Inst, w: Inst) bool {
        if w.op != O_OR && w.op != O_XOR && w.op != O_ADD || !is_int(w.ty) || w.ty == T_I128 || t.ty == T_I128 {
            return false;
        }
        let nb = type_bits(t.ty, pk.ptr_bytes) as u64;
        let wb = type_bits(w.ty, pk.ptr_bytes) as u64;
        if nb == 0 || nb >= wb {
            return false;
        }
        let wa = self.val(w.a);
        let wbv = self.val(w.b);
        if wa == VNONE || wbv == VNONE || (wa & (VPARAM | VFLAG)) != 0 || (wbv & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let pa = b.insts[wa as usize];
        let pb = b.insts[wbv as usize];
        let (shl, lshr) = if pa.op == O_SHL && pb.op == O_LSHR {
            (pa, pb)
        } else if pa.op == O_LSHR && pb.op == O_SHL {
            (pb, pa)
        } else {
            return false;
        };
        if shl.ty != w.ty || lshr.ty != w.ty {
            return false;
        }
        let kl_opt = int_bits(b, shl.b);
        let kr_opt = int_bits(b, lshr.b);
        if kl_opt.is_none() || kr_opt.is_none() {
            return false;
        }
        let kl = kl_opt.unwrap();
        let kr = kr_opt.unwrap();
        if kl == 0 || kl >= nb || kl + kr != nb {
            return false;
        }
        let wmask = width_mask(w.ty, pk.ptr_bytes);
        let nmask = width_mask(t.ty, pk.ptr_bytes);
        let (r_kind, rx) = self.narrow_rotate_lshr_src(pk, b, lshr.a, t.ty, nb, wmask, nmask);
        if r_kind == 0 || rx == VNONE {
            return false;
        }
        self.readers(b);
        if t.a as usize < self.icount.len() && self.icount[t.a as usize] != 1 {
            return false;
        }
        let nx_r = if r_kind == 1 {
            rx
        } else if r_kind == 2 {
            self.made(pk, b, k, i, Inst { op: O_ZEXT, ty: t.ty, aux: 0, a: rx, b: VNONE, c: VNONE })
        } else {
            self.made(pk, b, k, i, Inst { op: O_TRUNC, ty: t.ty, aux: 0, a: rx, b: VNONE, c: VNONE })
        };
        let ra = self.val(lshr.a);
        let sa = self.val(shl.a);
        let nx_l = if sa == ra || r_kind == 3 && sa == rx {
            nx_r
        } else if sa != VNONE && (sa & (VPARAM | VFLAG)) == 0 {
            let si = b.insts[sa as usize];
            if (si.op == O_ZEXT || si.op == O_SEXT) && b.type_of(si.a) == t.ty {
                let sv = self.val(si.a);
                if r_kind == 1 && sv == rx {
                    nx_r
                } else {
                    sv
                }
            } else if si.op == O_ZEXT && is_int(b.type_of(si.a)) && b.type_of(si.a) != T_I128 && type_bits(
                b.type_of(si.a),
                pk.ptr_bytes,
            ) < nb as u32 {
                let sv = self.val(si.a);
                if r_kind == 2 && sv == rx {
                    nx_r
                } else {
                    self.made(pk, b, k, i, Inst { op: O_ZEXT, ty: t.ty, aux: 0, a: sv, b: VNONE, c: VNONE })
                }
            } else {
                let mut u2 = VNONE;
                if si.op == O_AND {
                    if let Some(kc2) = int_bits(b, si.b) {
                        if (kc2 & nmask) == nmask {
                            u2 = self.val(si.a);
                        }
                    } else if let Some(kc2) = int_bits(b, si.a) {
                        if (kc2 & nmask) == nmask {
                            u2 = self.val(si.b);
                        }
                    }
                }
                if u2 != VNONE {
                    if r_kind == 3 && u2 == rx {
                        nx_r
                    } else if (u2 & (VPARAM | VFLAG)) == 0 && (b.insts[u2 as usize].op == O_ZEXT || b.insts[u2 as usize].op == O_SEXT) && b.type_of(
                        b.insts[u2 as usize].a,
                    ) == t.ty {
                        self.val(b.insts[u2 as usize].a)
                    } else {
                        self.made(pk, b, k, i, Inst { op: O_TRUNC, ty: t.ty, aux: 0, a: u2, b: VNONE, c: VNONE })
                    }
                } else {
                    self.made(pk, b, k, i, Inst { op: O_TRUNC, ty: t.ty, aux: 0, a: sa, b: VNONE, c: VNONE })
                }
            }
        } else {
            self.made(pk, b, k, i, Inst { op: O_TRUNC, ty: t.ty, aux: 0, a: sa, b: VNONE, c: VNONE })
        };
        let ck = self.constant(b, t.ty, kl);
        let cr = self.constant(b, t.ty, kr);
        let nshl = self.made(pk, b, k, i, Inst { op: O_SHL, ty: t.ty, aux: 0, a: nx_l, b: ck, c: VNONE });
        let nlshr = self.made(pk, b, k, i, Inst { op: O_LSHR, ty: t.ty, aux: 0, a: nx_r, b: cr, c: VNONE });
        b.insts[i as usize] = Inst { op: w.op, ty: t.ty, aux: 0, a: nshl, b: nlshr, c: VNONE };
        self.refold = true;
        return true;
    }

    pub(module) fn visit(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let op = b.insts[i as usize].op;
        if unlikely(op == O_ASSUME) {
            return self.visit_assume(pk, b, i);
        }
        let fl = op_flags(op);
        let t0 = b.insts[i as usize];
        let m = lv::op_use_mask(t0.op);
        if t0.op == O_CALL && i as usize < self.nofx.len() {
            self.nofx[i as usize] = (self.call_fx(pk, b, t0) & (FX_WRITE | FX_ARG | FX_STALL | FX_PREEMPT)) == 0;
        }
        let mut t = t0;
        let check_sel = k != 0 && self.has_select;
        if (m & lv::U_A) != 0 {
            let va = self.val(t.a);
            t.a = if check_sel {
                self.select_arm(pk, b, k, va)
            } else {
                va
            };
            if unlikely((self.ub_tags & UB_PLAIN_TAG) != 0) && self.ub.len() != 0 && t.op != O_SECRET && t.op != O_PUBLIC {
                t.a = self.pinned_const(pk, b, t.a);
            }
        }
        if (m & lv::U_B) != 0 {
            let vb = self.val(t.b);
            t.b = if check_sel {
                self.select_arm(pk, b, k, vb)
            } else {
                vb
            };
            if unlikely((self.ub_tags & UB_PLAIN_TAG) != 0) && self.ub.len() != 0 && t.op != O_SECRET && t.op != O_PUBLIC {
                t.b = self.pinned_const(pk, b, t.b);
            }
        }
        if unlikely((m & (lv::U_C | lv::U_POOL)) != 0) {
            if (m & lv::U_C) != 0 {
                t.c = self.val(t.c);
                if unlikely((self.ub_tags & UB_PLAIN_TAG) != 0) && self.ub.len() != 0 && t.op == O_SELECT {
                    t.c = self.pinned_const(pk, b, t.c);
                }
            }
            if (m & lv::U_POOL) != 0 {
                if (fl & OF_CALL) != 0 {
                    for q in 0..t.aux as u32 {
                        let at = (t.c + q) as usize;
                        b.pool[at] = self.val(b.pool[at]);
                    }
                } else {
                    for q in 0..t.b {
                        let at = (t.a + q) as usize;
                        b.pool[at] = self.val(b.pool[at]);
                    }
                }
            }
        }
        if unlikely(self.his_ready) && (t.a != t0.a || t.b != t0.b) && (t.op == O_LOAD || t.op == O_STORE || t.op == O_MEMCPY || t.op == O_MEMSET || t.op == O_ALOAD || t.op == O_ASTORE || t.op == O_ARMW || t.op == O_ACAS) {
            if self.der_slot(b, t.a) != self.der_slot(b, t0.a) || t.op == O_MEMCPY && self.der_slot(b, t.b) != self.der_slot(
                b,
                t0.b,
            ) {
                self.his_ready = false;
            }
        }
        // Pre-simplification: alignment strengthening, `O_PTRADD` folding, and `O_ICMP` bit/range rules.
        if (fl & OF_VISIT_PRE) == 0 {
            b.insts[i as usize] = t;
        } else {
            switch t.op {
                ir::O_LOAD | ir::O_STORE | ir::O_PTRADD => {
                    if t.op != O_PTRADD {
                        self.note_deref_nonnull(b, t.a, t.c as i32);
                    }
                    if t.op != O_PTRADD && (t.aux & MEM_BLOCK) == 0 {
                        let mut best_a = (t.aux & 0xF) as u32;
                        if self.ub_has(ALIGN_KEY) {
                            let (base, off) = address(b, t);
                            if let Some(al) = self.ub.get(&(ALIGN_KEY | base as u64)) {
                                let a = al.min(6);
                                if a > best_a && (off & (1i64 << a as i64) - 1) == 0 {
                                    best_a = a;
                                }
                            }
                        }
                        if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_PTRADD && b.insts[t.a as usize].b != VNONE {
                            let pa = b.insts[t.a as usize];
                            let sc = scale_of(pa) as u64;
                            if sc != 0 && (sc & sc - 1) == 0 {
                                let mut base_al: u32 = 0;
                                let mut base_off: i64 = 0;
                                let s = slot_place(b, pa.a, &mut base_off);
                                if s != NONE {
                                    base_al = (b.slots[s as usize].align_log2 as u32).min(6);
                                } else if self.ub_has(ALIGN_KEY) {
                                    if let Some(al) = self.ub.get(&(ALIGN_KEY | pa.a as u64)) {
                                        base_al = al.min(6);
                                    }
                                }
                                if base_al > best_a {
                                    let sc_tz = sc.trailing_zeros() as u32;
                                    let idx_tz = if sc_tz < base_al && self.tnum_has_signal(b, pa.b) {
                                        self.tnum_of(pk, b, pa.b, 3).0.trailing_ones() as u32
                                    } else {
                                        0u32
                                    };
                                    let step_al = (idx_tz + sc_tz).min(6);
                                    let tot_off = base_off + (pa.c as i32) as i64 + (t.c as i32) as i64;
                                    let off_al = if tot_off == 0 {
                                        6u32
                                    } else {
                                        ((tot_off as u64).trailing_zeros() as u32).min(6)
                                    };
                                    let a = base_al.min(step_al).min(off_al);
                                    if a > best_a {
                                        best_a = a;
                                    }
                                }
                            }
                        }
                        if best_a > (t.aux & 0xF) as u32 {
                            t.aux = t.aux & ~0xFu16 | best_a as u16;
                        }
                    }
                    if t.op != O_PTRADD && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_PTRADD && b.insts[t.a as usize].b != VNONE {
                        let pa = b.insts[t.a as usize];
                        let ix = int_bits(b, pa.b);
                        let mut base: i64 = 0;
                        let s = if ix.is_some() {
                            slot_place(b, pa.a, &mut base)
                        } else {
                            NONE
                        };
                        if s != NONE {
                            let rel = (t.c as i32) as i128 + pa.c as i32 + sign_extend(
                                ix.unwrap(),
                                type_bits(b.type_of(pa.b), pk.ptr_bytes),
                            ) as i128 * scale_of(pa);
                            let off = base as i128 + rel;
                            let vt = if t.op == O_LOAD {
                                t.ty
                            } else {
                                b.type_of(t.b)
                            };
                            let al = (t.aux & 15) as u64;
                            let sl = b.slots[s as usize];
                            if off >= 0 && off + type_bytes(vt, pk.ptr_bytes) <= sl.size && al <= sl.align_log2 as u64 && (off as u64 & (1u64 << al) - 1) == 0 && rel >= -0x80000000 && rel <= 0x7FFFFFFF {
                                t.a = pa.a;
                                t.c = rel as u32;
                            }
                        }
                    }
                    if t.op != O_PTRADD && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_PTRADD && b.insts[t.a as usize].b == VNONE {
                        let pa = b.insts[t.a as usize];
                        if pk.ptr_bytes > 4 || (pa.aux & PTR_INBOUNDS) != 0 {
                            let off = (t.c as i32) as i64 + (pa.c as i32) as i64;
                            if off >= -0x80000000 && off <= 0x7FFFFFFF {
                                t.a = pa.a;
                                t.c = off as u32;
                            }
                        }
                    }
                    if (t.op != O_PTRADD || t.b != VNONE) && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_PTRADD && b.insts[t.a as usize].b != VNONE && b.insts[t.a as usize].c != 0 && !self.moved[t.a as usize] && !slot_based(
                        b,
                        b.insts[t.a as usize].a,
                    ) {
                        let pa = b.insts[t.a as usize];
                        let off = (t.c as i32) as i64 + (pa.c as i32) as i64;
                        if (t.op == O_PTRADD || pk.ptr_bytes > 4 || (pa.aux & PTR_INBOUNDS) != 0) && off >= -0x80000000 && off <= 0x7FFFFFFF {
                            let mut q = switch self.unbiased.get(&t.a) {
                                Some(x) => *x,
                                None => NONE,
                            };
                            if q == NONE {
                                q = self.before(
                                    b,
                                    self.blk_of[t.a as usize],
                                    t.a,
                                    Inst { op: O_PTRADD, ty: pa.ty, aux: pa.aux & PTR_SCALE, a: pa.a, b: pa.b, c: 0 },
                                );
                                self.unbiased.insert(t.a, q);
                            }
                            t.a = q;
                            t.c = off as u32;
                            if t.op == O_PTRADD {
                                t.aux &= ~PTR_INBOUNDS;
                            }
                        }
                    }
                    b.insts[i as usize] = t;
                },
                ir::O_ALOAD | ir::O_ASTORE | ir::O_ARMW => {
                    self.note_deref_nonnull(b, t.a, t.c as i32);
                    if (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_PTRADD && b.insts[t.a as usize].b == VNONE {
                        let pa = b.insts[t.a as usize];
                        if pk.ptr_bytes > 4 || (pa.aux & PTR_INBOUNDS) != 0 {
                            let off = (t.c as i32) as i64 + (pa.c as i32) as i64;
                            if off >= -0x80000000 && off <= 0x7FFFFFFF {
                                t.a = pa.a;
                                t.c = off as u32;
                            }
                        }
                    }
                    b.insts[i as usize] = t;
                },
                ir::O_ICMP => {
                    if (t.aux == C_EQ || t.aux == C_NE) && !is_vec(t.ty) {
                        let vty = b.type_of(t.a);
                        if is_int(vty) && vty != T_I128 {
                            if let Some(kc) = int_bits(b, t.b) {
                                if self.tnum_has_signal(b, t.a) {
                                    let m = width_mask(vty, pk.ptr_bytes);
                                    let km = kc & m;
                                    let (kz, ko) = self.tnum_of(pk, b, t.a, 3);
                                    if (kz & km) != 0 || (ko & ~km & m) != 0 {
                                        t = iconst(t.ty, (t.aux == C_NE) as u64);
                                    } else if (kz | ko) == m {
                                        t = iconst(t.ty, (ko == km == (t.aux == C_EQ)) as u64);
                                    }
                                }
                            }
                        }
                    }
                    if t.op == O_ICMP && (t.aux == C_EQ || t.aux == C_NE) {
                        let has_nn = self.ub_has(NONNULL_KEY);
                        if int_bits(b, t.b) == Some(0u64) && (nonnull(b, t.a, pk.ptr_bytes) || nonzero_int(
                            b,
                            t.a,
                            pk.ptr_bytes,
                        ) || self.param_nonzero(b, k, t.a, pk.ptr_bytes) || has_nn && self.ub.get(
                            &(NONNULL_KEY | t.a as u64),
                        ).is_some()) || int_bits(b, t.a) == Some(0u64) && (nonnull(b, t.b, pk.ptr_bytes) || nonzero_int(
                            b,
                            t.b,
                            pk.ptr_bytes,
                        ) || self.param_nonzero(b, k, t.b, pk.ptr_bytes) || has_nn && self.ub.get(
                            &(NONNULL_KEY | t.b as u64),
                        ).is_some()) {
                            t = iconst(t.ty, (t.aux == C_NE) as u64);
                        }
                    }
                    if t.op == O_ICMP && (t.aux == C_EQ || t.aux == C_NE) && (int_bits(b, t.b) == Some(0u64) || int_bits(
                        b,
                        t.a,
                    ) == Some(0u64)) {
                        let z_rhs = int_bits(b, t.b) == Some(0u64);
                        let orig = ast::pick(z_rhs, t.a, t.b);
                        let mut base = orig;
                        let mut stripped = false;
                        for _ in 0..4 {
                            if is_op(b, base, O_PTRTOINT) && type_bits(b.type_of(base), pk.ptr_bytes) == pk.ptr_bytes * 8 && b.type_of(
                                b.insts[base as usize].a,
                            ) == T_PTR {
                                base = b.insts[base as usize].a;
                                continue;
                            }
                            if is_op(b, base, O_PTRADD) && (b.insts[base as usize].aux & PTR_INBOUNDS) != 0 {
                                base = b.insts[base as usize].a;
                                stripped = true;
                                continue;
                            }
                            break;
                        }
                        if stripped {
                            t.a = base;
                            t.b = self.constant(b, T_PTR, 0);
                        }
                        if base != orig && (nonnull(b, base, pk.ptr_bytes) || nonzero_int(b, base, pk.ptr_bytes) || self.param_nonzero(
                            b,
                            k,
                            base,
                            pk.ptr_bytes,
                        ) || self.ub_has(NONNULL_KEY) && self.ub.get(&(NONNULL_KEY | base as u64)).is_some()) {
                            t = iconst(t.ty, (t.aux == C_NE) as u64);
                        }
                    }
                    if t.op == O_ICMP && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                        let ta = b.insts[t.a as usize];
                        if ta.op == O_ADD && (ta.aux & (ARITH_NUW | ARITH_NSW)) != 0 && !is_vec(ta.ty) {
                            if (ta.aux & ARITH_NUW) != 0 && (ta.a == t.b || ta.b == t.b) {
                                if t.aux == C_ULT {
                                    t = iconst(t.ty, 0);
                                } else if t.aux == C_UGE {
                                    t = iconst(t.ty, 1);
                                }
                            } else if (ta.aux & ARITH_NSW) != 0 && ta.a == t.b {
                                if let Some(kc) = int_bits(b, ta.b) {
                                    let w = type_bits(ta.ty, pk.ptr_bytes);
                                    if w > 0 && w <= 64 {
                                        let sk = sign_extend(kc, w);
                                        if sk >= 0 && t.aux == C_SLT {
                                            t = iconst(t.ty, 0);
                                        } else if sk >= 0 && t.aux == C_SGE {
                                            t = iconst(t.ty, 1);
                                        } else if sk > 0 && t.aux == C_SGT {
                                            t = iconst(t.ty, 1);
                                        } else if sk > 0 && t.aux == C_SLE {
                                            t = iconst(t.ty, 0);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if t.op == O_ICMP && t.aux >= C_ULT && t.aux <= C_UGE {
                        let r = umax_cmp(b, t, pk.ptr_bytes);
                        if r.is_some() {
                            t = iconst(t.ty, r.unwrap() as u64);
                        } else if !is_vec(t.ty) && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_AND {
                            let and_i = b.insts[t.a as usize];
                            let w = type_bits(and_i.ty, pk.ptr_bytes);
                            if w > 0 && w <= 64 {
                                if let Some(kc) = int_bits(b, t.b) {
                                    if let Some(mc) = int_bits(b, and_i.b) {
                                        let wm = width_mask(and_i.ty, pk.ptr_bytes);
                                        let kk = kc & wm;
                                        let mm = mc & wm;
                                        let want_ne = t.aux == C_UGE || t.aux == C_UGT;
                                        let p_ok = if t.aux == C_UGE || t.aux == C_ULT {
                                            kk != 0 && (kk & kk - 1) == 0
                                        } else {
                                            kk < wm && (kk + 1 & kk) == 0
                                        };
                                        if p_ok {
                                            let p = ast::pick(t.aux == C_UGE || t.aux == C_ULT, kk, kk + 1);
                                            if mm == (p - 1 | p) {
                                                let pv = self.constant(b, and_i.ty, p);
                                                let masked = self.before(
                                                    b,
                                                    k,
                                                    i,
                                                    Inst {
                                                        op: O_AND,
                                                        ty: and_i.ty,
                                                        aux: 0,
                                                        a: and_i.a,
                                                        b: pv,
                                                        c: VNONE,
                                                    },
                                                );
                                                t.aux = ast::pick(want_ne, C_NE, C_EQ);
                                                t.a = masked;
                                                t.b = self.constant(b, and_i.ty, 0);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let below1 = t.op == O_ICMP && (t.aux == C_ULT || t.aux == C_UGE) && int_bits(b, t.b) == Some(1u64);
                    if below1 && (t.a & VFLAG) == 0 && !((t.a & VPARAM) == 0 && (t.a as usize >= self.blk_of.len() || self.blk_of[t.a as usize] == k)) && int_bits(
                        b,
                        t.a,
                    ).is_none() {
                        let r = self.entry_fact(pk, b, k, t.a, 0, THREAD_DEPTH);
                        if r.is_some() {
                            t = iconst(t.ty, (r.unwrap() == (t.aux == C_ULT)) as u64);
                        }
                    } else if t.op == O_ICMP && (t.aux == C_EQ || t.aux == C_NE) {
                        let kb = int_bits(b, t.b);
                        let a = ast::pick(kb.is_some(), t.a, t.b);
                        let kc = if kb.is_some() {
                            kb
                        } else {
                            int_bits(b, t.a)
                        };
                        let local = (a & VFLAG) != 0 || (a & VPARAM) == 0 && (a as usize >= self.blk_of.len() || self.blk_of[a as usize] == k);
                        if kc.is_some() && int_bits(b, a).is_none() && !local {
                            let r = self.entry_fact(pk, b, k, a, kc.unwrap(), THREAD_DEPTH);
                            if r.is_some() {
                                t = iconst(t.ty, (r.unwrap() == (t.aux == C_EQ)) as u64);
                            }
                        } else if kc.is_none() && !local && is_int(b.type_of(t.a)) {
                            let la = (t.a & VFLAG) != 0 || (t.a & VPARAM) == 0 && (t.a as usize >= self.blk_of.len() || self.blk_of[t.a as usize] == k);
                            let x = if la {
                                Option::<u64>::None
                            } else {
                                self.count_fact(pk, b, k, t.a)
                            };
                            if x.is_some() {
                                let y = self.count_fact(pk, b, k, t.b);
                                if y.is_some() {
                                    t = iconst(t.ty, (x.unwrap() == y.unwrap() == (t.aux == C_EQ)) as u64);
                                }
                            }
                        }
                    }
                    b.insts[i as usize] = t;
                    if t.op == O_ICMP && !is_vec(t.ty) && (self.srel.len() != 0 || self.rel.len() != 0) {
                        if let Some(d) = self.order_decided(pk, b, i) {
                            t = iconst(t.ty, d);
                            b.insts[i as usize] = t;
                        }
                    }
                },
                ir::O_AND => {
                    if !is_vec(t.ty) && is_int(t.ty) && t.ty != T_I128 {
                        if let Some(kc) = int_bits(b, t.b) {
                            if self.tnum_has_signal(b, t.a) {
                                let (kz, ko) = self.tnum_of(pk, b, t.a, 3);
                                let m = width_mask(t.ty, pk.ptr_bytes);
                                let km = kc & m;
                                if (kz & km) == km {
                                    t = iconst(t.ty, 0);
                                } else if (ko & km) == km {
                                    t = iconst(t.ty, km);
                                } else if (~km & m & ~kz) == 0 {
                                    self.repl[i as usize] = t.a;
                                    return true;
                                }
                            }
                        }
                    }
                    if pk.postinc && t.op == O_AND && !is_vec(t.ty) && (t.ty == T_I32 || t.ty == T_I64) {
                        for side in 0..2 {
                            let mv = ast::pick(side == 0, t.b, t.a);
                            let xv = ast::pick(side == 0, t.a, t.b);
                            if (mv & (VPARAM | VFLAG)) != 0 || mv == VNONE {
                                continue;
                            }
                            let mi = b.insts[mv as usize];
                            if mi.op == O_SUB && int_bits(b, mi.b) == Some(1u64) && (mi.a & (VPARAM | VFLAG)) == 0 && mi.a != VNONE {
                                let si = b.insts[mi.a as usize];
                                if si.op == O_SHL && int_bits(b, si.a) == Some(1u64) && int_bits(b, si.b).is_none() {
                                    let neg1 = self.constant(b, t.ty, width_mask(t.ty, pk.ptr_bytes));
                                    let sh = self.before(
                                        b,
                                        k,
                                        i,
                                        Inst { op: O_SHL, ty: t.ty, aux: 0, a: neg1, b: si.b, c: VNONE },
                                    );
                                    let inv = self.before(
                                        b,
                                        k,
                                        i,
                                        Inst { op: O_NOT, ty: t.ty, aux: 0, a: sh, b: VNONE, c: VNONE },
                                    );
                                    t.a = xv;
                                    t.b = inv;
                                    break;
                                }
                            }
                        }
                    }
                    b.insts[i as usize] = t;
                },
                ir::O_MUL => {
                    if !is_vec(t.ty) {
                        if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                            let da = b.insts[t.a as usize];
                            if (da.op == O_UDIV || da.op == O_SDIV) && da.aux == DIV_EXACT && da.b == t.b {
                                self.repl[i as usize] = da.a;
                                return true;
                            }
                        }
                        if (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE {
                            let db = b.insts[t.b as usize];
                            if (db.op == O_UDIV || db.op == O_SDIV) && db.aux == DIV_EXACT && db.b == t.a {
                                self.repl[i as usize] = db.a;
                                return true;
                            }
                        }
                    }
                    b.insts[i as usize] = t;
                },
                ir::O_MULHU | ir::O_MULHS => {
                    if !is_vec(t.ty) && t.ty != T_I128 {
                        if int_bits(b, t.a) == Some(0) || int_bits(b, t.b) == Some(0) {
                            self.repl[i as usize] = self.constant(b, t.ty, 0);
                            return true;
                        }
                        if t.op == O_MULHU {
                            if let Some(ua) = self.ubound(pk, b, t.a, 4) {
                                if let Some(ub) = self.ubound(pk, b, t.b, 4) {
                                    let w = type_bits(t.ty, pk.ptr_bytes);
                                    let lim = if w < 64 {
                                        (1u64 << w as u64) - 1
                                    } else {
                                        u64::MAX
                                    };
                                    if ua == 0 || ub <= lim / ua {
                                        self.repl[i as usize] = self.constant(b, t.ty, 0);
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                    b.insts[i as usize] = t;
                },
                ir::O_UDIV | ir::O_SDIV => {
                    if t.aux == DIV_EXACT && !is_vec(t.ty) && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                        let ma = b.insts[t.a as usize];
                        let need = ast::pick(t.op == O_UDIV, ARITH_NUW, ARITH_NSW);
                        if ma.op == O_MUL && (ma.aux & need) != 0 {
                            if ma.b == t.b {
                                self.repl[i as usize] = ma.a;
                                return true;
                            }
                            if ma.a == t.b {
                                self.repl[i as usize] = ma.b;
                                return true;
                            }
                        }
                    }
                    b.insts[i as usize] = t;
                },
                ir::O_VEXTRACT | ir::O_VOP | ir::O_POPCNT | ir::O_FADD | ir::O_FCMP => {
                    if self.visit_vec_float(pk, b, k, i, t) {
                        return true;
                    }
                },
                ir::O_MEMCPY | ir::O_MEMSET => {
                    b.insts[i as usize] = t;
                    if self.visit_memcpy_memset(pk, b, k, i) {
                        return true;
                    }
                    t = b.insts[i as usize];
                },
                ir::O_CALL | ir::O_CALLIND => {
                    b.insts[i as usize] = t;
                    if t.op == O_CALL && t.a as usize < self.has_csum.len() && self.has_csum[t.a as usize] {
                        let cs = self.csums[t.a as usize];
                        if (cs.ret_flags & (RET_FLOAT_NONNAN | RET_FLOAT_FINITE | RET_FLOAT_NONNEG | RET_FLOAT_NONEG0)) != 0 {
                            let ff = (cs.ret_flags >> 3 & 0xF) as u32;
                            let prev = switch self.ub.get(&(FKNOWN_KEY | i as u64)) {
                                Some(v) => *v,
                                None => 0u32,
                            };
                            self.enter(LOG_UB, FKNOWN_KEY | i as u64, prev | ff);
                        }
                        if cs.ret_rel != 0 {
                            let lc = (cs.ret_rel >> 16) - 1;
                            let pi = cs.ret_rel & 0xFFFF;
                            if pi < t.aux as u32 {
                                let arg = b.pool[(t.c + pi) as usize];
                                self.ingest_ret_rel(pk, b, i, arg, lc as u16);
                            }
                        }
                    }
                    t = self.copied_args(pk, b, i);
                },
                _ => {
                    b.insts[i as usize] = t;
                },
            }
        }
        // Pure-op optimization: checked arithmetic, fast-math, trunc/shift narrowing, and GVN/LICM.
        let tfl = op_flags(t.op);
        if (tfl & OF_PURE) != 0 && (t.op != O_SYMADDR || !tls_addr(pk, b, t)) {
            if t.op >= O_ADDO && t.op <= O_MULO {
                if self.fold_checked(pk, b, i) || self.checked_range(pk, b, k, i) || self.checked_plain(b, i) {
                    return true;
                }
            } else if t.op >= O_FADD && t.op <= O_FDIV {
                if (pk.fmath | b.fmath) != 0 {
                    let r = self.fast_math(pk, b, k, i);
                    if r != VNONE {
                        self.repl[i as usize] = r;
                        return true;
                    }
                }
                let lt = if is_vec(t.ty) {
                    lane_type(t.ty)
                } else {
                    t.ty
                };
                if t.op == O_FDIV && (lt == T_F32 || lt == T_F64) {
                    self.exact_reciprocal(b, i);
                }
            } else if t.op == O_TRUNC && is_int(t.ty) && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                let w = b.insts[t.a as usize];
                if w.op >= O_ADD && w.op <= O_XOR && !(w.op >= O_SDIV && w.op <= O_UREM) {
                    let x = ext_from(b, w.a, t.ty);
                    let y = ext_from(b, w.b, t.ty);
                    if x != VNONE && y != VNONE {
                        self.readers(b);
                        if t.a as usize >= self.icount.len() || self.icount[t.a as usize] == 1 {
                            b.insts[i as usize] = Inst { op: w.op, ty: t.ty, aux: 0, a: x, b: y, c: VNONE };
                        }
                    } else if self.narrow_widened_rotate(pk, b, k, i, t, w) {}
                } else if w.op == O_LSHR && is_int(w.ty) && w.ty != T_I128 || w.op == O_LOAD && is_int(w.ty) && w.ty != T_I128 {
                    let (wa, kc_opt) = if w.op == O_LOAD {
                        (t.a, Some(0u64))
                    } else {
                        (self.val(w.a), int_bits(b, w.b))
                    };
                    if (wa & (VPARAM | VFLAG)) == 0 && wa != VNONE && wa < i && wa as usize < self.blk_of.len() && self.blk_of[wa as usize] == k && !self.moved[wa as usize] {
                        if let Some(kc) = kc_opt {
                            let wbits = type_bits(w.ty, pk.ptr_bytes) as u64;
                            let tbits = type_bits(t.ty, pk.ptr_bytes) as u64;
                            if kc < wbits && kc % 8 == 0 && kc + tbits <= wbits {
                                self.readers(b);
                                let ld = b.insts[wa as usize];
                                let sh = kc / 8;
                                let n = type_bytes(t.ty, pk.ptr_bytes);
                                let wn = type_bytes(ld.ty, pk.ptr_bytes);
                                let off = (ld.c as i32) as i64 + sh as i64;
                                let shift_ok = w.op == O_LOAD || t.a as usize < self.icount.len() && self.icount[t.a as usize] == 1;
                                let mut load_ok = false;
                                let tbaa_ok = (ld.aux & MEM_TBAA) == 0 || w.op == O_LSHR && wa as usize < self.icount.len() && self.icount[wa as usize] == 1;
                                if shift_ok && tbaa_ok && wa as usize < self.icount.len() && ld.op == O_LOAD && is_int(
                                    ld.ty,
                                ) && ld.ty != T_I128 && wn > n && (ld.aux & (MEM_VOLATILE | MEM_BLOCK)) == 0 && off >= -0x80000000 && off <= 0x7FFFFFFF {
                                    let wc = self.icount[wa as usize];
                                    if wc == 1 && w.op == O_LSHR {
                                        load_ok = true;
                                    } else if wc >= 2 && wc <= 4 {
                                        let bk = b.blocks[k as usize];
                                        if bk.len <= 256 {
                                            let mut nu: u32 = 0;
                                            let lbits = type_bits(ld.ty, pk.ptr_bytes) as u64;
                                            for q in wa + 1..bk.start + bk.len {
                                                let u = b.insts[q as usize];
                                                if self.val(u.a) == wa && (u.op == O_TRUNC && is_int(u.ty) && type_bytes(
                                                    u.ty,
                                                    pk.ptr_bytes,
                                                ) < wn || u.op == O_LSHR && is_int(u.ty) && u.ty != T_I128 && int_bits(
                                                    b,
                                                    u.b,
                                                ).is_some() && int_bits(b, u.b).unwrap() > 0 && int_bits(b, u.b).unwrap() < lbits && int_bits(
                                                    b,
                                                    u.b,
                                                ).unwrap() % 8 == 0) {
                                                    nu += 1;
                                                }
                                            }
                                            if nu == wc {
                                                load_ok = true;
                                            }
                                        }
                                    }
                                }
                                if load_ok {
                                    let mut clean = true;
                                    for q in wa + 1..i {
                                        if writes_memory(b.insts[q as usize]) {
                                            clean = false;
                                            break;
                                        }
                                    }
                                    if clean {
                                        let mut al = ld.aux & 15;
                                        let tz = if sh == 0 {
                                            15u16
                                        } else {
                                            sh.trailing_zeros().min(15) as u16
                                        };
                                        if tz < al {
                                            al = tz;
                                        }
                                        let max_al = n.trailing_zeros() as u16;
                                        if al > max_al {
                                            al = max_al;
                                        }
                                        b.insts[i as usize] = Inst {
                                            op: O_LOAD,
                                            ty: t.ty,
                                            aux: al,
                                            a: ld.a,
                                            b: VNONE,
                                            c: off as u32,
                                        };
                                        self.his_ready = false;
                                        if w.op == O_LOAD && self.icount[wa as usize] > 0 {
                                            self.icount[wa as usize] -= 1;
                                        }
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if self.eqs.len() != 0 && (tfl & OF_EQ_BINOP) != 0 && t.a != t.b && !is_vec(t.ty) && self.known_eq(t.a, t.b) {
                let mut u = b.insts[i as usize];
                u.b = u.a;
                b.insts[i as usize] = u;
            }
            if self.cond.len() != 0 {
                let u0 = b.insts[i as usize];
                if (u0.op == O_AND || u0.op == O_OR || u0.op == O_XOR) && u0.ty == T_I8 {
                    let mut u = u0;
                    let mut chg = false;
                    if let Some(ca) = self.cond_val(b, u.a) {
                        u.a = self.constant(b, T_I8, ca);
                        chg = true;
                    }
                    if let Some(cb) = self.cond_val(b, u.b) {
                        u.b = self.constant(b, T_I8, cb);
                        chg = true;
                    }
                    if chg {
                        b.insts[i as usize] = u;
                    }
                } else if u0.op == O_ZEXT && is_int(u0.ty) && u0.ty != T_I128 && b.type_of(u0.a) == T_I8 {
                    if let Some(ca) = self.cond_val(b, u0.a) {
                        b.insts[i as usize] = iconst(u0.ty, ca);
                    }
                } else if u0.op == O_ICMP && (u0.aux == C_EQ || u0.aux == C_NE) && b.type_of(u0.a) == T_I8 {
                    if let Some(kb) = int_bits(b, u0.b) {
                        if let Some(ca) = self.cond_val(b, u0.a) {
                            let eq = (ca & 0xFF) == (kb & 0xFF);
                            b.insts[i as usize] = iconst(u0.ty, (eq == (u0.aux == C_EQ)) as u64);
                        }
                    }
                }
            }
            let r = simplify(pk, b, i);
            if r != VNONE {
                if t.op == O_SELECT && t.ty == T_PTR && (self.der_slot(b, t.b) != NONE || self.der_slot(b, t.c) != NONE) {
                    self.refold = true;
                }
                self.repl[i as usize] = r;
                return true;
            }
            let mut pop = b.insts[i as usize].op;
            if pop == ir::O_AND {
                let ta = b.insts[i as usize];
                if is_int(ta.ty) && ta.ty != T_PTR && ta.ty != T_I128 && is_op(b, ta.a, O_ZEXT) {
                    if let Some(kc) = int_bits(b, ta.b) {
                        let dm = kc & width_mask(ta.ty, pk.ptr_bytes);
                        let z = b.insts[ta.a as usize];
                        let zt = b.type_of(z.a);
                        if is_int(zt) && zt != T_PTR && zt != T_I128 && (dm & ~width_mask(zt, pk.ptr_bytes)) == 0 {
                            let w2 = undemanded(b, z.a, dm, pk.ptr_bytes);
                            if is_op(b, w2, O_TRUNC) && b.type_of(b.insts[w2 as usize].a) == ta.ty {
                                b.insts.index_mut(i as usize).a = b.insts[w2 as usize].a;
                            } else if w2 != z.a {
                                let nz = self.before(
                                    b,
                                    k,
                                    i,
                                    Inst { op: O_ZEXT, ty: ta.ty, aux: 0, a: w2, b: VNONE, c: VNONE },
                                );
                                b.insts.index_mut(i as usize).a = nz;
                            }
                        }
                    }
                }
            }
            if pop == ir::O_SUB {
                let ts = b.insts[i as usize];
                if is_int(ts.ty) && ts.ty != T_PTR && ts.ty != T_I128 {
                    let m = width_mask(ts.ty, pk.ptr_bytes);
                    let mut cm = 0u64;
                    if is_op(b, ts.b, O_ZEXT) {
                        let z = b.insts[ts.b as usize];
                        if is_op(b, z.a, O_TRUNC) && b.insts[z.a as usize].a == ts.a {
                            cm = width_mask(b.insts[z.a as usize].ty, pk.ptr_bytes);
                        }
                    } else if is_op(b, ts.b, O_AND) {
                        let an = b.insts[ts.b as usize];
                        let other = if an.a == ts.a {
                            an.b
                        } else if an.b == ts.a {
                            an.a
                        } else {
                            VNONE
                        };
                        if let Some(kc) = int_bits(b, other) {
                            let kv = kc & m;
                            if (kv & kv.wrapping_add(1)) == 0 || (~kv & m & (~kv & m).wrapping_add(1)) == 0 {
                                cm = kv;
                            }
                        }
                    }
                    if cm != 0 {
                        let c = self.before(b, k, i, iconst(ts.ty, m & ~cm));
                        b.insts[i as usize] = Inst { op: O_AND, ty: ts.ty, aux: 0, a: ts.a, b: c, c: VNONE };
                        pop = ir::O_AND;
                    }
                }
            }
            let mut vm = VISIT_POST[pop as usize];
            if vm != 0 {
                let in_loop = self.inner[k as usize] != NONE;
                if (vm & VP_SOP) != 0 {
                    switch pop {
                        ir::O_ADD | ir::O_SUB => {
                            if pop == ir::O_ADD && self.combine_loads(pk, b, k, i) {
                                return true;
                            }
                            if self.zext_cancel(pk, b, k, i) {
                                return true;
                            }
                            if in_loop {
                                self.invariant_sum(b, k, i);
                            } else if self.wide_trunc(b, k, i) {
                                return true;
                            }
                        },
                        ir::O_OR => {
                            if !is_vec(t.ty) && is_int(t.ty) && t.ty != T_I128 {
                                let ot = b.insts[i as usize];
                                if ot.op == O_OR {
                                    if let Some(kc) = int_bits(b, ot.b) {
                                        if self.tnum_has_signal(b, ot.a) {
                                            let m = width_mask(ot.ty, pk.ptr_bytes);
                                            let km = kc & m;
                                            let (kz, ko) = self.tnum_of(pk, b, ot.a, 3);
                                            if (ko & km) == km {
                                                self.repl[i as usize] = ot.a;
                                                return true;
                                            }
                                            if (kz | ko | km) == m {
                                                self.repl[i as usize] = self.constant(b, ot.ty, (ko | km) & m);
                                                return true;
                                            }
                                        }
                                    }
                                }
                            }
                            if self.combine_loads(pk, b, k, i) || self.byte_perm(pk, b, i) {
                                return true;
                            }
                            if pk.bitrev && bit_reverse(pk, b, i) {
                                let _ = self.number(pk, b, k, i);
                                return true;
                            }
                            if !in_loop && self.wide_trunc(b, k, i) {
                                return true;
                            }
                        },
                        ir::O_XOR => {
                            if !is_vec(t.ty) && is_int(t.ty) && t.ty != T_I128 {
                                let xt = b.insts[i as usize];
                                if xt.op == O_XOR {
                                    if let Some(kc) = int_bits(b, xt.b) {
                                        if self.tnum_has_signal(b, xt.a) {
                                            let m = width_mask(xt.ty, pk.ptr_bytes);
                                            let km = kc & m;
                                            let (kz, ko) = self.tnum_of(pk, b, xt.a, 3);
                                            if (kz | ko) == m {
                                                self.repl[i as usize] = self.constant(b, xt.ty, (ko ^ km) & m);
                                                return true;
                                            }
                                        }
                                    }
                                }
                            }
                            if !in_loop && self.wide_trunc(b, k, i) {
                                return true;
                            }
                        },
                        ir::O_SELECT => {
                            nonzero_arm(b, i);
                            if b.insts[i as usize].op == O_SELECT && !is_vec(t.ty) && is_int(t.ty) && t.ty != T_I128 {
                                let st = b.insts[i as usize];
                                let zb = int_bits(b, st.b) == Some(0u64);
                                let zc = int_bits(b, st.c) == Some(0u64);
                                if zb != zc {
                                    let arm = ast::pick(zc, st.b, st.c);
                                    if (arm & (VPARAM | VFLAG)) == 0 && arm != VNONE && arm as usize < self.icount.len() && b.insts[arm as usize].op == O_ZEXT && self.icount[arm as usize] == 1 {
                                        let inner = b.insts[arm as usize].a;
                                        let it = b.type_of(inner);
                                        let is_flag = (inner & VFLAG) != 0 || (inner & VPARAM) == 0 && inner != VNONE && (b.insts[inner as usize].op == O_ICMP || b.insts[inner as usize].op == O_FCMP);
                                        if !is_flag && is_int(it) && type_bits(it, pk.ptr_bytes) >= 8 && type_bits(
                                            it,
                                            pk.ptr_bytes,
                                        ) < type_bits(st.ty, pk.ptr_bytes) {
                                            let nz = self.constant(b, it, 0);
                                            let nsel = self.before(
                                                b,
                                                k,
                                                i,
                                                Inst {
                                                    op: O_SELECT,
                                                    ty: it,
                                                    aux: 0,
                                                    a: st.a,
                                                    b: ast::pick(zc, inner, nz),
                                                    c: ast::pick(zc, nz, inner),
                                                },
                                            );
                                            b.insts[i as usize] = Inst {
                                                op: O_ZEXT,
                                                ty: st.ty,
                                                aux: 0,
                                                a: nsel,
                                                b: VNONE,
                                                c: VNONE,
                                            };
                                            let _ = self.number(pk, b, k, i);
                                            return true;
                                        }
                                    }
                                }
                            }
                            if !in_loop && self.wide_trunc(b, k, i) {
                                return true;
                            }
                            if b.insts[i as usize].op == O_SELECT {
                                if self.sign_select(pk, b, k, i) {
                                    return true;
                                }
                                let rf = self.floor_sub(b, i);
                                if rf != VNONE {
                                    self.repl[i as usize] = rf;
                                    return true;
                                }
                                if self.select_edge_phi(pk, b, k, i) {
                                    return true;
                                }
                                self.flag_next(b, k, i);
                            }
                        },
                        ir::O_VSEL => {
                            if self.vsel_const(b, k, i) {
                                return true;
                            }
                        },
                        ir::O_ICMP => {
                            if self.narrow_cmp(pk, b, i) {
                                let _ = self.number(pk, b, k, i);
                                return true;
                            }
                            if self.icmp_select(pk, b, k, i) || self.icmp_bool_logic(b, k, i) {
                                return true;
                            }
                        },
                        _ => {},
                    }
                    pop = b.insts[i as usize].op;
                    vm = VISIT_POST[pop as usize];
                }
                if (vm & VP_RANGE) != 0 {
                    let rr = self.range_fold(pk, b, i);
                    if rr != VNONE {
                        self.repl[i as usize] = rr;
                        return true;
                    }
                    if b.insts[i as usize].op == O_ICMP && self.flag_test(b, k, i) {
                        if self.repl[i as usize] == VNONE {
                            let _ = self.number(pk, b, k, i);
                        }
                        return true;
                    }
                    pop = b.insts[i as usize].op;
                    vm = VISIT_POST[pop as usize];
                }
                if (vm & VP_LOP) != 0 {
                    switch pop {
                        ir::O_VCMP => {
                            if self.signed_vcmp(pk, b, k, i) {
                                return true;
                            }
                        },
                        ir::O_CLZ | ir::O_CTZ => {
                            if b.insts[i as usize].aux == 0 {
                                let lo = self.lbound(pk, b, t.a, UB_DEPTH);
                                if lo.is_some() && lo.unwrap() != 0 {
                                    b.insts.index_mut(i as usize).aux = CNT_NONZERO;
                                }
                            }
                            if pop == O_CTZ && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && is_int(
                                b.insts[i as usize].ty,
                            ) {
                                let x = b.insts[t.a as usize];
                                if x.op == O_NEG {
                                    b.insts.index_mut(i as usize).a = x.a;
                                } else if x.op == O_SUB || x.op == O_SUBO {
                                    let probe = Inst { op: O_SUB, ty: x.ty, aux: 0, a: x.b, b: x.a, c: VNONE };
                                    let h = value_hash(b, probe);
                                    let found = switch self.pure.get(&h) {
                                        Some(v) => *v,
                                        None => NONE,
                                    };
                                    if found != NONE && same_value(b, as_plain(b.insts[found as usize]), probe) {
                                        b.insts.index_mut(i as usize).a = found;
                                    }
                                }
                            }
                            if self.narrow_count(pk, b, k, i) {
                                return true;
                            }
                        },
                        ir::O_POPCNT => {
                            if self.narrow_count(pk, b, k, i) {
                                return true;
                            }
                        },
                        ir::O_TRUNC => {
                            if self.narrow_const(pk, b, k, i) || self.narrow_or_bits(pk, b, k, i) {
                                return true;
                            }
                        },
                        ir::O_AND | ir::O_OR => {
                            if self.range_check(pk, b, k, i) || self.pow2_test(pk, b, k, i) || self.bound_min(b, k, i) || self.bit_set(
                                pk,
                                b,
                                k,
                                i,
                            ) {
                                return true;
                            }
                        },
                        ir::O_ICMP => {
                            if self.srem_cmp(pk, b, k, i) || self.masked_eq_cmp(pk, b, k, i) {
                                return true;
                            }
                            if self.mask_icmp(pk, b, k, i) {
                                self.refold = true;
                                return true;
                            }
                        },
                        ir::O_MUL | ir::O_UDIV | ir::O_UREM => {
                            self.pow2(b, i);
                        },
                        ir::O_SDIV => {
                            if b.insts[i as usize].aux == DIV_EXACT {
                                self.pow2(b, i);
                            }
                        },
                        _ => {},
                    }
                    pop = b.insts[i as usize].op;
                    vm = VISIT_POST[pop as usize];
                }
                if (vm & VP_LOP2) != 0 {
                    switch pop {
                        ir::O_LSHR | ir::O_SHL | ir::O_ASHR => {
                            self.shift_pair(pk, b, k, i);
                        },
                        ir::O_ADD | ir::O_SUB | ir::O_MUL | ir::O_AND | ir::O_OR | ir::O_XOR => {
                            if int_bits(b, b.insts[i as usize].b).is_some() {
                                self.add_pair(pk, b, i);
                            }
                        },
                        ir::O_PTRADD => {
                            if in_loop {
                                self.split_base(pk, b, k, i);
                            }
                        },
                        ir::O_SDIV | ir::O_UDIV | ir::O_SREM | ir::O_UREM => {
                            if (pop == O_UREM || pop == O_SREM) && self.rem_by_quotient(b, k, i) {
                                self.refold = true;
                                return true;
                            }
                            if self.divide(pk, b, k, i) {
                                self.refold = true;
                                let dt = b.insts[i as usize];
                                if !is_vec(dt.ty) && dt.ty != T_I128 && (dt.op == O_UDIV || dt.op == O_SDIV) {
                                    let h = value_hash(b, dt);
                                    let found = switch self.pure.get(&h) {
                                        Some(v) => *v,
                                        None => NONE,
                                    };
                                    if found == NONE || !same_value(b, b.insts[found as usize], dt) {
                                        self.enter(LOG_PURE, h, i);
                                    }
                                }
                                return true;
                            }
                        },
                        _ => {},
                    }
                }
            }
            return self.number(pk, b, k, i) || !same(b.insts[i as usize], t0);
        } else if t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 {
            // Non-volatile load: private/memcpy/memset forwarding, TBAA-keyed GVN, PRE, and hoisting.
            let mut p = self.private_load(pk, b, k, i, t);
            if p == PRIV_NONE {
                let (a, c) = self.copy_source(pk, b, k, i, t);
                if a != VNONE {
                    t.a = a;
                    t.c = c;
                    b.insts[i as usize] = t;
                    self.his_ready = false;
                    p = self.private_load(pk, b, k, i, t);
                }
            }
            if p == PRIV_NONE {
                p = self.private_fill(pk, b, k, i, t);
            }
            if p == PRIV_NONE {
                p = self.copy_fed(pk, b, k, i, t);
            }
            if p == PRIV_NONE && (t.aux & MEM_BLOCK) == 0 && t.a != VNONE {
                let mc = self.recall(t.a, self.pstate, T_NONE, self.tstate[0], 0);
                if mc != VNONE && (mc & (VPARAM | VFLAG)) == 0 {
                    let c = b.insts[mc as usize];
                    let off = (t.c as i32) as i64;
                    let sz = type_bytes(t.ty, pk.ptr_bytes) as i64;
                    if c.op == O_MEMCPY && c.a == t.a && (c.aux & (MEM_VOLATILE | MEM_OVERLAP)) == 0 && c.b != t.a {
                        let csz = int_bits(b, c.c);
                        if csz.is_some() && off >= 0 && (off + sz) as u64 <= csz.unwrap() {
                            let src = self.val(c.b);
                            if src != VNONE {
                                t.a = src;
                                t.aux = t.aux & ~(MEM_TBAA | 15);
                                b.insts[i as usize] = t;
                                self.his_ready = false;
                                self.rewrote = true;
                                p = PRIV_REWRITTEN;
                            }
                        }
                    } else if c.op == O_MEMSET && c.a == t.a && (c.aux & MEM_VOLATILE) == 0 && !is_vec(t.ty) && (is_int(
                        t.ty,
                    ) || t.ty == T_PTR) && sz <= 8 {
                        let csz = int_bits(b, c.c);
                        let fb = int_bits(b, self.val(c.b));
                        if csz.is_some() && fb.is_some() && off >= 0 && (off + sz) as u64 <= csz.unwrap() {
                            let val = (fb.unwrap() & 0xFF) * 0x0101010101010101u64 & width_mask(t.ty, pk.ptr_bytes);
                            p = self.constant(b, t.ty, val);
                        }
                    }
                }
            }
            if p == PRIV_REWRITTEN {
                t = b.insts[i as usize];
                let st = ast::pick(self.private(t), self.pstate, self.tstate[0]);
                let seen = self.recall(t.a, t.c, t.ty, st, 0);
                if seen != VNONE {
                    self.repl[i as usize] = self.val(seen);
                } else {
                    self.remember(t.a, t.c, t.ty, i, st, self.member(i), 0);
                }
                return true;
            }
            if p != PRIV_NONE && p != PRIV_KEPT {
                self.repl[i as usize] = p;
                return true;
            }
            let sv = if p == PRIV_NONE {
                self.private_splat(pk, b, k, i, t)
            } else {
                VNONE
            };
            if sv != VNONE {
                b.insts[i as usize] = Inst { op: O_SPLAT, ty: t.ty, aux: 0, a: sv, b: VNONE, c: VNONE };
                let _ = self.number(pk, b, k, i);
                return true;
            }
            let word = view_word(b, t);
            let kept = p == PRIV_KEPT || word || i as usize < self.acls.len() && self.acls[i as usize] == CL_FROZEN;
            let priv_ld = self.private(t);
            let tag = ast::pick(kept || priv_ld, 0u8, tbaa(t) as u8);
            let st = if kept {
                KEPT_STATE
            } else if priv_ld {
                self.pstate
            } else if tag as usize < TBAA_TAGS {
                self.tstate[tag as usize]
            } else {
                self.tstate[0]
            };
            let mut seen = self.recall(t.a, t.c, t.ty, st, tag);
            let mut from_untagged = false;
            if seen == VNONE && tag != 0 && tag < TBAA_COUNT_DELTA as u8 {
                seen = self.recall(t.a, t.c, t.ty, self.tstate[0], 0);
                from_untagged = seen != VNONE;
            }
            if seen != VNONE {
                let sv = self.val(seen);
                self.repl[i as usize] = sv;
                if from_untagged {
                    self.remember(t.a, t.c, t.ty, sv, st, self.member(i), tag);
                }
                return true;
            }
            if tag < TBAA_COUNT_DELTA as u8 {
                let part_st = ast::pick(tag == 0, st, self.tstate[0]);
                if t.ty == T_PTR {
                    let iv = self.recall(t.a, t.c, int_type(pk.ptr_bytes), part_st, 0);
                    if iv != VNONE && int_bits(b, self.val(iv)) == Some(0u64) {
                        let z = self.constant(b, T_PTR, 0);
                        self.repl[i as usize] = z;
                        self.remember(t.a, t.c, t.ty, z, st, self.member(i), tag);
                        return true;
                    }
                } else if t.ty == T_F32 || t.ty == T_F64 {
                    let iv = self.recall(t.a, t.c, ast::pick(t.ty == T_F64, T_I64, T_I32), part_st, 0);
                    if iv != VNONE {
                        if let Some(bits) = int_bits(b, self.val(iv)) {
                            b.insts[i as usize] = Inst {
                                op: O_FCONST,
                                ty: t.ty,
                                aux: 0,
                                a: bits as u32,
                                b: (bits >> 32) as u32,
                                c: VNONE,
                            };
                            let _ = self.number(pk, b, k, i);
                            return true;
                        }
                    }
                }
                let part = self.recall_part(pk, b, k, i, t, part_st);
                if part != VNONE {
                    self.repl[i as usize] = part;
                    self.remember(t.a, t.c, t.ty, part, st, self.member(i), tag);
                    return true;
                }
            }
            if !kept && !priv_ld && (t.aux & MEM_VOLATILE) == 0 && tag < TBAA_COUNT_DELTA as u8 {
                let back = self.recall_back(pk, b, k, i, t, tag as usize);
                if back != VNONE {
                    self.repl[i as usize] = back;
                    self.remember(t.a, t.c, t.ty, back, st, self.member(i), tag);
                    return true;
                }
            }
            let sc = self.slot_const_load(pk, b, k, i, t);
            if sc != VNONE {
                self.repl[i as usize] = sc;
                self.remember(t.a, t.c, t.ty, sc, st, self.member(i), tag);
                return true;
            }
            if fold_data(pk, b, i) || fold_ptr(pk, b, i, self.unit) {
                let _ = self.number(pk, b, k, i);
                return true;
            }
            if self.pre_cold != NONE && st != KEPT_STATE && !priv_ld && self.pre_cold_load(pk, b, k, i, t, st) {
                return true;
            }
            self.remember(t.a, t.c, t.ty, i, st, self.member(i), tag);
            if is_int(t.ty) && t.ty != T_I8 && t.ty != T_I128 && (t.aux & MEM_BLOCK) == 0 && tag < TBAA_COUNT_DELTA as u8 {
                let wn = type_bytes(t.ty, pk.ptr_bytes);
                let hi_off = (t.c as i32) as i64 + (wn - 1) as i64;
                if hi_off >= -0x80000000 && hi_off <= 0x7FFFFFFF {
                    let hi_st = ast::pick(tag == 0, st, self.tstate[0]);
                    let hi = self.recall(t.a, hi_off as u32, T_I8, hi_st, 0);
                    if hi != VNONE {
                        if let Some(lb) = self.lbound(pk, b, hi, 2) {
                            if lb >= 1 && lb <= 0xFF {
                                let wlb = lb << 8 * (wn - 1) as u64;
                                if self.lbound(pk, b, i, 0).unwrap_or(0) < wlb {
                                    let kc = self.constant(b, t.ty, wlb);
                                    self.enter(LOG_UB, LB_KEY | i as u64, kc << 1);
                                }
                            }
                        }
                    }
                }
            }
            let safe = self.safe_load(pk, b, t);
            if (safe || self.runs_first(b, k, i)) && self.hoist(pk, b, k, i, true, p == PRIV_KEPT || word, !safe) {
                if self.inner[k as usize] != k || self.preh[k as usize] != self.blk_of[i as usize] {
                    b.insts[i as usize] = unguarded(b.insts[i as usize]);
                }
                return true;
            }
            if safe && self.sink_load(pk, b, k, i, t) {
                return true;
            }
        } else if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 {
            // Non-volatile store: redundant-store drop, RMW/constant coalescing, and forwarding record.
            let sty = b.type_of(t.b);
            let priv_st = self.private(t);
            let stag = ast::pick(priv_st, 0u8, tbaa(t) as u8);
            let mut prev = self.recall(t.a, t.c, sty, self.prior, stag);
            if prev == VNONE && stag != 0 && stag < TBAA_COUNT_DELTA as u8 {
                prev = self.recall(t.a, t.c, sty, self.tprior, 0);
            }
            if prev != VNONE && self.val(prev) == t.b {
                self.repl[i as usize] = DROPPED;
                return true;
            }
            if !priv_st && prev != VNONE && (sty == T_I64 || sty == T_I32 || sty == T_I16) && (t.b & (VPARAM | VFLAG)) == 0 {
                let pv = self.val_known(prev);
                let wbytes = type_bytes(sty, pk.ptr_bytes) as u64;
                let wm = width_mask(sty, pk.ptr_bytes);
                let u = b.insts[t.b as usize];
                let mut and_v = VNONE;
                let mut ins = VNONE;
                if u.op == O_AND {
                    and_v = t.b;
                } else if u.op == O_OR {
                    if (u.a & (VPARAM | VFLAG)) == 0 && b.insts[u.a as usize].op == O_AND {
                        let au = b.insts[u.a as usize];
                        if self.val_known(au.a) == pv && int_bits(b, au.b).is_some() || self.val_known(au.b) == pv && int_bits(
                            b,
                            au.a,
                        ).is_some() {
                            and_v = u.a;
                            ins = u.b;
                        }
                    }
                    if and_v == VNONE && (u.b & (VPARAM | VFLAG)) == 0 && b.insts[u.b as usize].op == O_AND {
                        let au = b.insts[u.b as usize];
                        if self.val_known(au.a) == pv && int_bits(b, au.b).is_some() || self.val_known(au.b) == pv && int_bits(
                            b,
                            au.a,
                        ).is_some() {
                            and_v = u.b;
                            ins = u.a;
                        }
                    }
                }
                if and_v != VNONE {
                    let au = b.insts[and_v as usize];
                    let km_opt = if self.val_known(au.a) == pv {
                        int_bits(b, au.b)
                    } else if self.val_known(au.b) == pv {
                        int_bits(b, au.a)
                    } else {
                        Option::<u64>::None
                    };
                    if let Some(km_raw) = km_opt {
                        let cleared = ~(km_raw & wm) & wm;
                        if cleared != 0 && cleared != wm {
                            let tz = cleared.trailing_zeros() as u64;
                            let shifted = cleared >> tz;
                            let mut nty = T_NONE;
                            let mut nbytes: u64 = 0;
                            let mut nal: u16 = 0;
                            if (tz & 7) == 0 {
                                if shifted == 0xFFFFFFFF && (tz & 31) == 0 && wbytes > 4 {
                                    nty = T_I32;
                                    nbytes = 4;
                                    nal = 2;
                                } else if shifted == 0xFFFF && (tz & 15) == 0 && wbytes > 2 {
                                    nty = T_I16;
                                    nbytes = 2;
                                    nal = 1;
                                } else if shifted == 0xFF && wbytes > 1 {
                                    nty = T_I8;
                                    nbytes = 1;
                                    nal = 0;
                                }
                            }
                            let new_off = (t.c as i32) as i64 + (tz >> 3) as i64;
                            if nty != T_NONE && new_off >= -0x80000000 && new_off <= 0x7FFFFFFF {
                                let nm = width_mask(nty, pk.ptr_bytes);
                                let mut nval = VNONE;
                                if ins == VNONE {
                                    nval = self.constant(b, nty, 0);
                                } else if let Some(kc) = int_bits(b, ins) {
                                    if (kc & wm & ~cleared) == 0 {
                                        nval = self.constant(b, nty, kc >> tz & nm);
                                    }
                                } else {
                                    if tz == 0 {
                                        let iv = self.val_known(ins);
                                        if (iv & (VPARAM | VFLAG)) == 0 {
                                            let iu = b.insts[iv as usize];
                                            if iu.op == O_ZEXT && b.type_of(iu.a) == nty {
                                                nval = iu.a;
                                            } else if iu.op == O_ZEXT && is_int(b.type_of(iu.a)) && type_bytes(
                                                b.type_of(iu.a),
                                                pk.ptr_bytes,
                                            ) < nbytes as i64 {
                                                nval = self.before(
                                                    b,
                                                    k,
                                                    i,
                                                    Inst { op: O_ZEXT, ty: nty, aux: 0, a: iu.a, b: VNONE, c: 0 },
                                                );
                                            } else if iu.op == O_AND {
                                                let cm = int_bits(b, iu.b);
                                                if let Some(cval) = cm {
                                                    if (cval & wm & ~cleared) == 0 {
                                                        let src_t = ast::pick((cval & wm) == nm, iu.a, iv);
                                                        nval = self.before(
                                                            b,
                                                            k,
                                                            i,
                                                            Inst {
                                                                op: O_TRUNC,
                                                                ty: nty,
                                                                aux: 0,
                                                                a: src_t,
                                                                b: VNONE,
                                                                c: 0,
                                                            },
                                                        );
                                                    }
                                                }
                                            }
                                        }
                                    } else {
                                        let iv = self.val_known(ins);
                                        if (iv & (VPARAM | VFLAG)) == 0 && b.insts[iv as usize].op == O_SHL && int_bits(
                                            b,
                                            b.insts[iv as usize].b,
                                        ) == Some(tz) {
                                            let sa = self.val_known(b.insts[iv as usize].a);
                                            let is_top = tz + 8 * nbytes == 8 * wbytes;
                                            if (sa & (VPARAM | VFLAG)) == 0 && b.insts[sa as usize].op == O_ZEXT && b.type_of(
                                                b.insts[sa as usize].a,
                                            ) == nty {
                                                nval = b.insts[sa as usize].a;
                                            } else if (sa & (VPARAM | VFLAG)) == 0 && b.insts[sa as usize].op == O_ZEXT && is_int(
                                                b.type_of(b.insts[sa as usize].a),
                                            ) && type_bytes(b.type_of(b.insts[sa as usize].a), pk.ptr_bytes) < nbytes as i64 {
                                                nval = self.before(
                                                    b,
                                                    k,
                                                    i,
                                                    Inst {
                                                        op: O_ZEXT,
                                                        ty: nty,
                                                        aux: 0,
                                                        a: b.insts[sa as usize].a,
                                                        b: VNONE,
                                                        c: 0,
                                                    },
                                                );
                                            } else if is_top {
                                                nval = self.before(
                                                    b,
                                                    k,
                                                    i,
                                                    Inst { op: O_TRUNC, ty: nty, aux: 0, a: sa, b: VNONE, c: 0 },
                                                );
                                            } else if (sa & (VPARAM | VFLAG)) == 0 && b.insts[sa as usize].op == O_AND {
                                                let sau = b.insts[sa as usize];
                                                if let Some(cval) = int_bits(b, sau.b) {
                                                    if (cval & wm) <= nm {
                                                        let src_t = ast::pick((cval & wm) == nm, sau.a, sa);
                                                        nval = self.before(
                                                            b,
                                                            k,
                                                            i,
                                                            Inst {
                                                                op: O_TRUNC,
                                                                ty: nty,
                                                                aux: 0,
                                                                a: src_t,
                                                                b: VNONE,
                                                                c: 0,
                                                            },
                                                        );
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                if nval != VNONE {
                                    let new_al = (t.aux & 15).min(nal);
                                    t.b = nval;
                                    t.c = new_off as u32;
                                    t.aux = t.aux & ~(MEM_TBAA | 15) | new_al;
                                    b.insts[i as usize] = t;
                                    if stag != 0 {
                                        for h in 0..TBAA_COUNT_DELTA as usize {
                                            self.tstate[h] = self.state;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if i > 0 && self.blk_of[i as usize - 1] == k && self.repl[i as usize - 1] == VNONE && !self.moved[i as usize - 1] && b.insts[i as usize - 1].op == O_STORE {
                let p = b.insts[i as usize - 1];
                let ty = b.type_of(t.b);
                let n = type_bytes(ty, pk.ptr_bytes);
                let kp = int_bits(b, p.b);
                let kt = int_bits(b, t.b);
                let kept = ~(MEM_TBAA | 15);
                let fit = (n == 1 || n == 2 || n == 4) && ty != T_PTR && is_int(ty) && (p.aux & kept) == (t.aux & kept) && p.a == t.a && kp.is_some() && kt.is_some() && b.type_of(
                    p.b,
                ) == ty;
                let pc = (p.c as i32) as i64;
                let tc = (t.c as i32) as i64;
                if fit && (tc == pc + n as i64 || pc == tc + n as i64) {
                    let m = (1u64 << 8 * n as u64) - 1;
                    let (lo, hi, at, al) = if pc < tc {
                        (kp.unwrap(), kt.unwrap(), p.c, p.aux)
                    } else {
                        (kt.unwrap(), kp.unwrap(), t.c, t.aux)
                    };
                    let wty = if n == 1 {
                        T_I16
                    } else if n == 2 {
                        T_I32
                    } else {
                        T_I64
                    };
                    t.b = self.constant(b, wty, lo & m | (hi & m) << 8 * n as u64);
                    t.c = at;
                    t.aux = al & ~MEM_TBAA;
                    b.insts[i as usize] = t;
                    self.repl[i as usize - 1] = DROPPED;
                }
            }
            if self.combine_stores(pk, b, k, i) {
                return true;
            }
            let rtag = ast::pick(priv_st, 0u8, tbaa(t) as u8);
            let rst = ast::pick(priv_st, self.pstate, ast::pick(rtag != 0, self.state, self.tstate[0]));
            self.remember(t.a, t.c, b.type_of(t.b), t.b, rst, self.member(i), rtag);
            if priv_st && self.inner[k as usize] != NONE && self.hoist_inv_store(pk, b, k, i) {
                return true;
            }
        } else if t.op == O_CALL {
            // Call and TLS address CSE: memcmp/vector idioms and pure/read-only call numbering.
            if named_alloc(pk, b, t) == ALLOC_MEMCMP && self.memcmp_eq(pk, b, k, i) {
                return true;
            }
            if self.copysign_bits(pk, b, k, i) || self.lane_call(pk, b, k, i) || self.pmull_vec_call(pk, b, k, i) {
                return true;
            }
            if t.ty != T_NONE && (self.call_fx(pk, b, t) & (FX_WRITE | FX_ARG | FX_PREEMPT)) == 0 {
                let reads = (self.call_fx(pk, b, t) & FX_READ) != 0;
                let h = mix(
                    call_hash(b, t),
                    if reads {
                        self.tstate[0] as u64 + 1
                    } else {
                        0u64
                    },
                );
                let found = switch self.pure.get(&h) {
                    Some(v) => *v,
                    None => NONE,
                };
                if found != NONE && same_call(b, b.insts[found as usize], t) {
                    self.repl[i as usize] = found;
                    return true;
                }
                self.enter(LOG_PURE, h, i);
                if self.hoist_call(pk, b, k, i) {
                    return true;
                }
            }
        } else if t.op == O_SYMADDR && tls_addr(pk, b, t) {
            let h = mix(value_hash(b, t), self.tstate[TBAA_COUNT_DELTA as usize] as u64 + 1);
            let found = switch self.pure.get(&h) {
                Some(v) => *v,
                None => NONE,
            };
            if found != NONE && same_value(b, as_plain(b.insts[found as usize]), t) {
                self.repl[i as usize] = found;
                return true;
            }
            self.enter(LOG_PURE, h, i);
            if self.hoist(pk, b, k, i, false, false, false) {
                return true;
            }
        } else if t.op == O_ACAS {
            self.note_deref_nonnull(b, t.a, 0);
        }
        return !same(t, t0);
    }

    const fn tls_only_preds(self: &Self, k: u32, s: u32) bool {
        if s == k || s as usize + 1 >= self.pred_at.len() {
            return false;
        }
        let p0 = self.pred_at[s as usize];
        let p1 = self.pred_at[s as usize + 1];
        if p0 == p1 {
            return false;
        }
        for p in p0..p1 {
            if self.preds[p as usize] != k {
                return false;
            }
        }
        return true;
    }

    const fn tls_in_block(self: &Self, pk: &Package, b: &Body, blk: u32, sym_id: u32, off: u32, hit_barrier: &mut bool) u32 {
        let yb = b.blocks[blk as usize];
        if yb.len == 0 {
            return NONE;
        }
        for j in yb.start..yb.start + (yb.len - 1).min(COMMON_MAX) {
            if self.moved[j as usize] || self.repl[j as usize] != VNONE {
                continue;
            }
            let w = b.insts[j as usize];
            if w.op == O_SYMADDR && tls_addr(pk, b, w) && w.a == sym_id && w.b == off && w.ty == T_PTR {
                return j;
            }
            if tls_barrier(w) {
                *hit_barrier = true;
                return NONE;
            }
        }
        return NONE;
    }

    const fn tls_in_arm(
        self: &Self,
        pk: &Package,
        b: &Body,
        k: u32,
        k_loop: u32,
        s: u32,
        sym_id: u32,
        off: u32,
        is_direct: &mut bool,
    ) u32 {
        *is_direct = false;
        if s == k || s as usize < self.inner.len() && self.inner[s as usize] != k_loop || b.blocks[s as usize].len == 0 {
            return NONE;
        }
        if self.tls_only_preds(k, s) {
            let mut bar = false;
            let found = self.tls_in_block(pk, b, s, sym_id, off, &mut bar);
            if found != NONE {
                *is_direct = true;
                return found;
            }
            if bar {
                return NONE;
            }
            let sb = b.blocks[s as usize];
            let tm = b.insts[(sb.start + sb.len - 1) as usize];
            if tm.op == O_JMP {
                let jb = b.edge_target(tm.a);
                if jb != k && jb != s && self.dominates(k, jb) && (jb as usize >= self.inner.len() || self.inner[jb as usize] == k_loop) && b.blocks[jb as usize].len != 0 {
                    let mut jbar = false;
                    return self.tls_in_block(pk, b, jb, sym_id, off, &mut jbar);
                }
            }
            return NONE;
        }
        if self.dominates(k, s) {
            let mut bar = false;
            return self.tls_in_block(pk, b, s, sym_id, off, &mut bar);
        }
        return NONE;
    }

    // Hoists TLS `O_SYMADDR` instructions unconditionally evaluated on every arm of `O_BR` or
    // `O_SWITCH` into `k` when no coroutine-preempting/barrier operation intervenes, and enters
    // them into `self.pure` keyed by `tstate[TBAA_COUNT_DELTA]` so join blocks can CSE too.
    @noinline
    fn hoist_common_tls(self: &mut Self, pk: &Package, b: &mut Body, k: u32, t: Inst) {
        if pk.no_coro_migrate {
            return;
        }
        let mut arms: [u32; COMMON_ARMS_MAX] = [NONE; COMMON_ARMS_MAX];
        let mut narms: usize = 0;
        if t.op == O_BR {
            let s0 = b.edge_target(t.b);
            let s1 = b.edge_target(t.c);
            if s0 == s1 || s0 == k || s1 == k {
                return;
            }
            arms[0] = s0;
            arms[1] = s1;
            narms = 2;
        } else if t.op == O_SWITCH {
            let ne = t.aux as u32 + 1;
            for q in 0..ne {
                let s = b.edge_target(b.switch_edge(t, q));
                if s == k {
                    return;
                }
                let mut seen = false;
                for a in 0..narms {
                    if arms[a] == s {
                        seen = true;
                        break;
                    }
                }
                if !seen {
                    if narms == COMMON_ARMS_MAX {
                        return;
                    }
                    arms[narms] = s;
                    narms += 1;
                }
            }
            if narms < 2 {
                return;
            }
        } else {
            return;
        }
        let k_loop = if k as usize < self.inner.len() {
            self.inner[k as usize]
        } else {
            NONE
        };
        let mut seed_arm = usize::MAX;
        for a in 0..narms {
            let s = arms[a];
            if s == k || b.blocks[s as usize].len == 0 || s as usize < self.inner.len() && self.inner[s as usize] != k_loop {
                return;
            }
            if self.tls_only_preds(k, s) {
                if seed_arm == usize::MAX {
                    seed_arm = a;
                }
            } else if !self.dominates(k, s) {
                return;
            }
        }
        if seed_arm == usize::MAX {
            return;
        }
        let sb = b.blocks[arms[seed_arm] as usize];
        let mut matches: [u32; COMMON_ARMS_MAX] = [NONE; COMMON_ARMS_MAX];
        let mut is_dir: [bool; COMMON_ARMS_MAX] = [false; COMMON_ARMS_MAX];
        for i in sb.start..sb.start + (sb.len - 1).min(COMMON_MAX) {
            if self.moved[i as usize] || self.repl[i as usize] != VNONE {
                continue;
            }
            let u = b.insts[i as usize];
            if tls_barrier(u) {
                break;
            }
            if u.op != O_SYMADDR || !tls_addr(pk, b, u) {
                continue;
            }
            let h = mix(value_hash(b, u), self.tstate[TBAA_COUNT_DELTA as usize] as u64 + 1);
            if let Some(prev) = self.pure.get(&h) {
                if same_value(b, as_plain(b.insts[(*prev) as usize]), u) {
                    continue;
                }
            }
            matches[seed_arm] = i;
            is_dir[seed_arm] = true;
            let mut all_ok = true;
            let mut distinct_other = false;
            for a in 0..narms {
                if a == seed_arm {
                    continue;
                }
                let mut dir = false;
                let f = self.tls_in_arm(pk, b, k, k_loop, arms[a], u.a, u.b, &mut dir);
                if f == NONE {
                    all_ok = false;
                    break;
                }
                matches[a] = f;
                is_dir[a] = dir;
                if f != i {
                    distinct_other = true;
                }
            }
            if !all_ok || !distinct_other {
                continue;
            }
            self.moved[i as usize] = true;
            self.blk_of[i as usize] = k;
            self.hoisted.push(k as u64 << 32 | i as u64);
            for a in 0..narms {
                if a != seed_arm && is_dir[a] {
                    self.repl[matches[a] as usize] = i;
                }
            }
            self.rewrote = true;
            self.enter(LOG_PURE, h, i);
        }
    }
}

const fn tls_barrier(u: Inst) bool {
    return u.op == O_CALL || u.op == O_CALLIND || u.op == O_ASM || u.op == O_FENCE || u.op == O_PANIC || u.op == O_UNREACHABLE || u.op == O_SYS && !sys_is_prefetch(
        u.aux,
    );
}
