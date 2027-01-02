// LIR SIMD mask/lane/bitscan folding and standalone vector simplification helpers.
import lir::opt::core as *;
import lir::opt::dce_dedup as *;
import lir::opt::analysis as *;
import lir::opt::walk_ifconv as *;
import lir::opt::ranges as *;
import lir::opt::thread as *;
import lir::opt::combines as *;
import lir::opt::heap_alloc as *;
import lir::opt::mem_hoist as *;
import lir::opt::simplify as *;
import lir::opt::const_fold as *;
import lir::opt::pkg_fx as *;
import lir::opt::pkg_xform as *;
import lir::ir as *;
import ir::core as core;
import lir::eval as le;
import lir::verify as lv;
import ast::ast as ast;

extend Opt {
    pub(module) fn mask_choose(self: &mut Self, b: &mut Body, k: u32, i: u32, t: &mut Inst) bool {
        let code = (t.aux & VOP_CODE) as u32;
        if code != core::OP_SIMD + core::SIMD_CHOOSE as u32 || t.b != 3 || t.c != VNONE || !is_vec(t.ty) {
            return false;
        }
        let x = b.pool[(t.a + 1) as usize];
        let y = b.pool[(t.a + 2) as usize];
        if b.type_of(x) != t.ty || b.type_of(y) != t.ty {
            return false;
        }
        let mut mk = self.lane_mask_of(b, k, i, b.pool[t.a as usize], lanes(t.ty));
        if mk == VNONE {
            mk = self.bits_lanes(b, k, i, b.pool[t.a as usize], t.ty);
        }
        if mk == VNONE {
            return false;
        }
        let m = self.mask_width(b, k, i, mk, mask_type(t.ty));
        *t = Inst { op: O_VSEL, ty: t.ty, aux: 0, a: m, b: x, c: y };
        return true;
    }

    pub(module) fn vsel_const(self: &mut Self, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if t.op != O_VSEL || !is_vec(t.ty) || !is_int(lane_type(t.ty)) || b.type_of(t.a) != t.ty || !lane_mask(
            b,
            t.a,
            4,
        ) {
            return false;
        }
        if !is_op(b, t.b, O_ADD) && !is_op(b, t.b, O_SUB) {
            return false;
        }
        let w = b.insts[t.b as usize];
        let kv = if w.a == t.c {
            w.b
        } else if w.op == O_ADD && w.b == t.c {
            w.a
        } else {
            VNONE
        };
        if kv == VNONE || splat_of(b, kv).is_none() && !is_op(b, kv, O_WCONST) {
            return false;
        }
        let masked = self.before(b, k, i, Inst { op: O_AND, ty: t.ty, aux: 0, a: t.a, b: kv, c: VNONE });
        b.insts[i as usize] = Inst { op: w.op, ty: t.ty, aux: 0, a: t.c, b: masked, c: VNONE };
        return true;
    }

    fn bits_lanes(self: &mut Self, b: &mut Body, k: u32, i: u32, v: Value, vt: u8) Value {
        let bt = b.type_of(v);
        let n = lanes(vt);
        let eb = type_bytes(lane_type(vt), 8);
        let rep = ast::pick(eb == 8, 2u32, 1u32);
        let w = if eb == 8 {
            4u32
        } else if 8 * eb < n {
            2 * eb
        } else {
            eb
        };
        if !is_int(bt) || bt == T_I128 || bt == T_PTR || 8 * w < n || type_bits(bt, 8) < n {
            return VNONE;
        }
        let it = int_type(w);
        let wt = vec_type(it, n * rep);
        let x = if type_bits(bt, 8) == 8 * w {
            v
        } else {
            self.before(
                b,
                k,
                i,
                Inst {
                    op: ast::pick(type_bits(bt, 8) < 8 * w, O_ZEXT, O_TRUNC),
                    ty: it,
                    aux: 0,
                    a: v,
                    b: VNONE,
                    c: VNONE,
                },
            )
        };
        let s = self.before(b, k, i, Inst { op: O_SPLAT, ty: wt, aux: 0, a: x, b: VNONE, c: VNONE });
        let wc = self.lane_bits(b, k, i, wt, rep);
        let a = self.before(b, k, i, Inst { op: O_AND, ty: wt, aux: 0, a: s, b: wc, c: VNONE });
        let mk = self.before(b, k, i, Inst { op: O_VCMP, ty: mask_type(wt), aux: C_EQ, a: a, b: wc, c: VNONE });
        if rep == 1 {
            return mk;
        }
        return self.before(b, k, i, Inst { op: O_BITCAST, ty: mask_type(vt), aux: 0, a: mk, b: VNONE, c: VNONE });
    }

    fn lane_bits(self: &mut Self, b: &mut Body, k: u32, i: u32, wt: u8, rep: u32) Value {
        let n = lanes(wt);
        let w = type_bytes(lane_type(wt), 8);
        let at = b.words.len() as u32;
        let per = 8 / w;
        let nw = (n * w + 7) / 8;
        for qw in 0..nw {
            let mut word: u64 = 0;
            for l in 0..per {
                if qw * per + l < n {
                    word |= 1u64 << ((qw * per + l) / rep) as u64 << (8 * w * l) as u64;
                }
            }
            b.words.push(word);
        }
        return self.before(b, k, i, Inst { op: O_WCONST, ty: wt, aux: 0, a: at, b: nw, c: VNONE });
    }

    pub(module) fn mask_count(self: &mut Self, b: &mut Body, k: u32, i: u32, t: &mut Inst) bool {
        if !is_int(t.ty) || self.bits_kept(b, t.a, i) {
            return false;
        }
        let mk = self.counted_mask(b, k, i, t.a, COUNT_DEPTH);
        if mk == VNONE {
            return false;
        }
        let mt = b.type_of(mk);
        let code = (core::OP_SIMD + core::SIMD_REDUCE_ADD as u32) as u16;
        let at = b.pool_list([mk]);
        let sum = self.before(b, k, i, Inst { op: O_VOP, ty: lane_type(mt), aux: code, a: at, b: 1, c: VNONE });
        let sw = type_bytes(lane_type(mt), 8);
        let cw = type_bytes(t.ty, 8);
        let w = if sw == cw {
            sum
        } else {
            self.before(
                b,
                k,
                i,
                Inst { op: ast::pick(sw < cw, O_SEXT, O_TRUNC), ty: t.ty, aux: 0, a: sum, b: VNONE, c: VNONE },
            )
        };
        *t = Inst { op: O_NEG, ty: t.ty, aux: 0, a: w, b: VNONE, c: VNONE };
        return true;
    }

    fn counted_mask(self: &mut Self, b: &mut Body, k: u32, i: u32, v: Value, depth: u32) Value {
        let mut m = self.lane_mask_of(b, k, i, v, 0);
        for _ in 0..3 {
            if is_op(b, m, O_SEXT) {
                m = b.insts[m as usize].a;
            }
        }
        if m != VNONE || depth == 0 {
            return m;
        }
        let mut x = v;
        let mut kept: u32 = 64;
        for _ in 0..6 {
            if is_op(b, x, O_ZEXT) || is_op(b, x, O_TRUNC) {
                if b.insts[x as usize].op == O_TRUNC {
                    kept = kept.min(type_bits(b.insts[x as usize].ty, 8));
                }
                x = b.insts[x as usize].a;
            }
        }
        if is_op(b, x, O_NOT) {
            let t = b.insts[x as usize];
            let l = self.counted_mask(b, k, i, t.a, depth - 1);
            if l == VNONE || kept < lanes(b.type_of(l)) {
                return VNONE;
            }
            let lt = b.type_of(l);
            if type_bits(t.ty, 8) != lanes(lt) {
                return VNONE;
            }
            return self.before(b, k, i, Inst { op: O_NOT, ty: lt, aux: 0, a: l, b: VNONE, c: VNONE });
        }
        if !is_op(b, x, O_AND) && !is_op(b, x, O_OR) && !is_op(b, x, O_XOR) {
            return VNONE;
        }
        let t = b.insts[x as usize];
        let l = self.counted_mask(b, k, i, t.a, depth - 1);
        if l == VNONE || kept < lanes(b.type_of(l)) {
            return VNONE;
        }
        let lt = b.type_of(l);
        let c = int_bits(b, t.b);
        if c.is_some() {
            if t.op != O_XOR || trunc_bits(c.unwrap(), type_bits(t.ty, 8)) != mask_of(lanes(lt)) {
                return VNONE;
            }
            return self.before(b, k, i, Inst { op: O_NOT, ty: lt, aux: 0, a: l, b: VNONE, c: VNONE });
        }
        let r = self.counted_mask(b, k, i, t.b, depth - 1);
        if r == VNONE || b.type_of(r) != lt {
            return VNONE;
        }
        return self.before(b, k, i, Inst { op: t.op, ty: lt, aux: 0, a: l, b: r, c: VNONE });
    }

    fn bits_kept(self: &mut Self, b: &Body, v: Value, i: u32) bool {
        let mut x = v;
        for _ in 0..6 {
            if (x & (VPARAM | VFLAG)) == 0 && x != VNONE && (b.insts[x as usize].op == O_ZEXT || b.insts[x as usize].op == O_TRUNC) {
                x = b.insts[x as usize].a;
            }
        }
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let bm = bits_mask(b, x);
        let mc = mask_cmp(b, x);
        let nb = if bm != VNONE {
            type_bytes(b.type_of(bm), 8)
        } else if mc.is_some() {
            type_bytes(b.type_of(mc.unwrap().1), 8)
        } else {
            0u32
        };
        return nb > 16 && !self.mask_single_use(b, v, i);
    }

    fn pred_reads(self: &mut Self, b: &Body, i: u32, vpred: bool, max_bytes: u32) bool {
        let mut n: u32 = 0;
        for j in 0..b.insts.len() as u32 {
            let t = b.insts[j as usize];
            lv::uses_edges(b, t, &mut self.uses);
            for q in 0..self.uses.len() {
                if self.uses[q] != i {
                    continue;
                }
                if pred_mask_max(b, t, max_bytes).0 == C_COUNT || b.pool[(t.a + 1) as usize] != i || !vpred && (t.aux & VOP_PRED) == 0 {
                    return false;
                }
                n += 1;
            }
        }
        return n != 0;
    }

    fn may_be_counted_mask(b: &Body, v: Value, depth: u32) bool {
        let mut x = v;
        for _ in 0..6 {
            if (x & (VPARAM | VFLAG)) == 0 && x != VNONE && (b.insts[x as usize].op == O_ZEXT || b.insts[x as usize].op == O_TRUNC) {
                x = b.insts[x as usize].a;
            }
        }
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let t = b.insts[x as usize];
        if t.op == O_VOP {
            return mask_cmp_of(b, t).is_some() || bits_mask(b, x) != VNONE;
        }
        if depth == 0 {
            return false;
        }
        if t.op == O_NOT {
            return Opt::may_be_counted_mask(b, t.a, depth - 1);
        }
        if t.op != O_AND && t.op != O_OR && t.op != O_XOR {
            return false;
        }
        if !Opt::may_be_counted_mask(b, t.a, depth - 1) {
            return false;
        }
        return int_bits(b, t.b).is_some() || Opt::may_be_counted_mask(b, t.b, depth - 1);
    }

    fn mask_single_use(self: &mut Self, b: &Body, v: Value, i: u32) bool {
        let mut chain: [Value; 7] = [VNONE; 7];
        let mut n: usize = 0;
        let mut x = v;
        for _ in 0..6 {
            if (x & (VPARAM | VFLAG)) == 0 && x != VNONE && (b.insts[x as usize].op == O_ZEXT || b.insts[x as usize].op == O_TRUNC) {
                chain[n] = x;
                n += 1;
                x = b.insts[x as usize].a;
            }
        }
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        chain[n] = x;
        n += 1;
        for j in 0..b.insts.len() as u32 {
            if j == i || chain[0..n].contains(&j) {
                continue;
            }
            lv::uses_edges(b, b.insts[j as usize], &mut self.uses);
            for q in 0..self.uses.len() {
                if chain[0..n].contains(&self.uses[q]) {
                    return false;
                }
            }
        }
        return true;
    }

    pub(module) fn mask_icmp(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if t.op != O_ICMP || t.aux != C_EQ && t.aux != C_NE || !is_int(b.type_of(t.a)) {
            return false;
        }
        let kc = int_bits(b, t.b);
        if kc.is_none() {
            return false;
        }
        let kv = kc.unwrap();
        let is_zero = kv == 0;
        if !is_zero && (pk.mask_bits || (kv & kv.wrapping_add(1)) != 0) {
            return false;
        }
        if !Opt::may_be_counted_mask(b, t.a, COUNT_DEPTH) {
            return false;
        }
        if !self.mask_single_use(b, t.a, i) {
            return false;
        }
        let mk = self.counted_mask(b, k, i, t.a, COUNT_DEPTH);
        if mk == VNONE {
            return false;
        }
        let mt = b.type_of(mk);
        let nb = type_bytes(mt, 8);
        let vmax = pk.cpu_of(b).vector.max(16);
        if nb > vmax || nb > 32 {
            return false;
        }
        let lt = lane_type(mt);
        if is_zero {
            let rc = (core::OP_SIMD + core::SIMD_REDUCE_OR as u32) as u16;
            let at = b.pool_list([mk]);
            let r = self.before(b, k, i, Inst { op: O_VOP, ty: lt, aux: rc, a: at, b: 1, c: VNONE });
            let z = self.constant(b, lt, 0);
            b.insts[i as usize] = Inst { op: O_ICMP, ty: t.ty, aux: t.aux, a: r, b: z, c: VNONE };
            return true;
        }
        if kv != mask_of(lanes(mt)) {
            return false;
        }
        let rc = (core::OP_SIMD + core::SIMD_REDUCE_AND as u32) as u16;
        let at = b.pool_list([mk]);
        let r = self.before(b, k, i, Inst { op: O_VOP, ty: lt, aux: rc, a: at, b: 1, c: VNONE });
        let z = self.constant(b, lt, 0);
        b.insts[i as usize] = Inst { op: O_ICMP, ty: t.ty, aux: opposite(t.aux), a: r, b: z, c: VNONE };
        return true;
    }

    // Rewrites SIMD comparison-mask bitscan chains (`O_CTZ`/`O_CLZ`/`O_POPCNT` and `x & (x - 1)`
    // clear-lowest-bit loops) to operate directly on a 64-bit packed nibble/byte lane mask instead
    // of extracting a compact bitmask (`movemask`), avoiding slow cross-lane bit-extraction on
    // targets without `pk.cmp_bits` (e.g., AArch64 NEON). Skips any mask whose value escapes to
    // an unsupported consumer or mixes `O_CLZ` with LSB-masked `x & (x - 1)` iteration.
    pub(module) fn fold_mask_bitscans(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if pk.cmp_bits || (self.kept & KB_INSTS) != 0 && ((self.body_ext & BX_BITSCAN) == 0 || (self.body_ops & OF_VOP) == 0) {
            return false;
        }
        let mut has_scan = false;
        let mut has_mask = false;
        for j in 0..b.insts.len() as u32 {
            let u = b.insts[j as usize];
            if u.op == O_CTZ || u.op == O_CLZ || u.op == O_POPCNT {
                has_scan = true;
            } else if u.op == O_VOP && (mask_cmp_of(b, u).is_some() || bits_mask(b, j) != VNONE) {
                has_mask = true;
            }
            if has_scan && has_mask {
                break;
            }
        }
        if !has_scan || !has_mask {
            return false;
        }
        self.tables(pk, b, K_GRAPH);
        self.fresh(b);
        let ni = b.insts.len();
        let mut changed = false;
        for m in 0..ni as u32 {
            if self.blk_of[m as usize] == NONE {
                continue;
            }
            let mc = mask_cmp(b, m);
            let mut raw_mk = VNONE;
            if mc.is_none() {
                let bm = bits_mask(b, m);
                if bm == VNONE {
                    continue;
                }
                raw_mk = bm;
                for _ in 0..3 {
                    if is_op(b, raw_mk, O_SEXT) {
                        raw_mk = b.insts[raw_mk as usize].a;
                    }
                }
            }
            let mt = if mc.is_some() {
                mask_type(b.type_of(mc.unwrap().1))
            } else {
                b.type_of(raw_mk)
            };
            let nb = type_bytes(mt, 8);
            let n = lanes(mt);
            let eb = type_bytes(lane_type(mt), 8);
            if nb != 8 && nb != 16 || n != 2 && n != 4 && n != 8 && n != 16 {
                continue;
            }
            let mut vals: [Value; 32] = [VNONE; 32];
            let mut val_src: [Value; 32] = [VNONE; 32];
            let mut val_kind: [u8; 32] = [0; 32];
            let mut nvals: usize = 1;
            vals[0] = m;
            let mut subs: [u32; 16] = [0; 16];
            let mut sub_and: [u32; 16] = [0; 16];
            let mut nsubs: usize = 0;
            let mut param_blks: [u32; 16] = [0; 16];
            let mut param_slots: [u32; 16] = [0; 16];
            let mut nparams: usize = 0;
            let mut expanded = true;
            let mut ok = true;
            let mut need_lsb = false;
            let mut has_clz = false;
            let mut scans: [u32; 32] = [0; 32];
            let mut nscans: usize = 0;
            let mut cmps: [u32; 32] = [0; 32];
            let mut cmp_vals: [Value; 32] = [VNONE; 32];
            let mut cmp_all: [bool; 32] = [false; 32];
            let mut ncmps: usize = 0;
            let all_mask = mask_of(n);
            // Expand the closed use-def cone of mask `m` across zext/trunc, block params, and `x & (x - 1)`.
            for _ in 0..24 {
                if !expanded || !ok {
                    break;
                }
                expanded = false;
                nscans = 0;
                ncmps = 0;
                for j in 0..ni as u32 {
                    if vals[0..nvals].contains(&j) || subs[0..nsubs].contains(&j) {
                        continue;
                    }
                    let u = b.insts[j as usize];
                    lv::uses_edges(b, u, &mut self.uses);
                    let mut reads = false;
                    for q in 0..self.uses.len() {
                        if vals[0..nvals].contains(&self.uses[q]) {
                            reads = true;
                            break;
                        }
                    }
                    if !reads {
                        continue;
                    }
                    if u.op == O_JMP || u.op == O_BR || u.op == O_SWITCH {
                        if u.op == O_BR && vals[0..nvals].contains(&u.a) || u.op == O_SWITCH && vals[0..nvals].contains(
                            &u.a,
                        ) {
                            ok = false;
                            break;
                        }
                        let nec = edge_count(u);
                        let mut added_p = false;
                        for ei in 0..nec {
                            let ed = edge_of(b, u, ei);
                            let tb = b.pool[ed as usize];
                            let na = b.edge_nargs(ed);
                            for q in 0..na {
                                let av = b.edge_arg(ed, q);
                                if !vals[0..nvals].contains(&av) {
                                    continue;
                                }
                                let pv = VPARAM | b.blocks[tb as usize].param_start + q;
                                if b.params[(pv & ~VPARAM) as usize] != T_I64 {
                                    ok = false;
                                    break;
                                }
                                if !vals[0..nvals].contains(&pv) {
                                    if nvals >= 32 || nparams >= 16 {
                                        ok = false;
                                        break;
                                    }
                                    vals[nvals] = pv;
                                    val_src[nvals] = VNONE;
                                    val_kind[nvals] = 3;
                                    nvals += 1;
                                    param_blks[nparams] = tb;
                                    param_slots[nparams] = q;
                                    nparams += 1;
                                    added_p = true;
                                }
                            }
                            if !ok {
                                break;
                            }
                        }
                        if !ok {
                            break;
                        }
                        if added_p {
                            expanded = true;
                            break;
                        }
                        continue;
                    }
                    if u.op == O_ZEXT || u.op == O_TRUNC && type_bits(u.ty, pk.ptr_bytes) >= n {
                        if nvals >= 32 {
                            ok = false;
                            break;
                        }
                        vals[nvals] = j;
                        val_src[nvals] = u.a;
                        val_kind[nvals] = 1;
                        nvals += 1;
                        expanded = true;
                        break;
                    }
                    if u.op == O_ICMP && (u.aux == C_EQ || u.aux == C_NE) {
                        let a_in = vals[0..nvals].contains(&u.a);
                        let other = ast::pick(a_in, u.b, u.a);
                        if !vals[0..nvals].contains(&other) && ncmps < 32 {
                            let kv = int_bits(b, other);
                            if kv == Some(0) || kv == Some(all_mask) {
                                cmps[ncmps] = j;
                                cmp_vals[ncmps] = ast::pick(a_in, u.a, u.b);
                                cmp_all[ncmps] = kv != Some(0);
                                ncmps += 1;
                                continue;
                            }
                        }
                    }
                    if (u.op == O_CTZ || u.op == O_POPCNT) && is_int(u.ty) && u.ty != T_I128 && vals[0..nvals].contains(
                        &u.a,
                    ) && nscans < 32 {
                        scans[nscans] = j;
                        nscans += 1;
                        continue;
                    }
                    if u.op == O_CLZ && is_int(u.ty) && u.ty != T_I128 && vals[0..nvals].contains(&u.a) && nscans < 32 {
                        has_clz = true;
                        scans[nscans] = j;
                        nscans += 1;
                        continue;
                    }
                    if u.ty == T_I64 && (u.op == O_SUB && int_bits(b, u.b) == Some(1) && vals[0..nvals].contains(&u.a) || u.op == O_ADD && vals[0..nvals].contains(
                        &u.a,
                    ) && int_bits(b, u.b) == Some(u64::MAX)) {
                        let x = u.a;
                        let mut sole_and: u32 = NONE;
                        let mut sub_ok = true;
                        for r in 0..ni as u32 {
                            let ru = b.insts[r as usize];
                            lv::uses_edges(b, ru, &mut self.uses);
                            let mut uses_sub = false;
                            for q in 0..self.uses.len() {
                                if self.uses[q] == j {
                                    uses_sub = true;
                                    break;
                                }
                            }
                            if !uses_sub {
                                continue;
                            }
                            if sole_and == NONE && ru.op == O_AND && ru.ty == T_I64 && (ru.a == x && ru.b == j || ru.b == x && ru.a == j) {
                                sole_and = r;
                            } else {
                                sub_ok = false;
                                break;
                            }
                        }
                        if sub_ok && sole_and != NONE && !vals[0..nvals].contains(&sole_and) && nsubs < 16 && nvals < 32 {
                            subs[nsubs] = j;
                            sub_and[nsubs] = sole_and;
                            nsubs += 1;
                            vals[nvals] = sole_and;
                            val_src[nvals] = x;
                            val_kind[nvals] = 2;
                            nvals += 1;
                            need_lsb = true;
                            expanded = true;
                            break;
                        }
                    }
                    ok = false;
                    break;
                }
            }
            if !ok || expanded || nscans == 0 || need_lsb && has_clz {
                continue;
            }
            for pi in 0..nparams {
                let tb = param_blks[pi];
                let slot = param_slots[pi];
                for j in 0..ni as u32 {
                    let u = b.insts[j as usize];
                    if u.op != O_JMP && u.op != O_BR && u.op != O_SWITCH {
                        continue;
                    }
                    let nec = edge_count(u);
                    for ei in 0..nec {
                        let ed = edge_of(b, u, ei);
                        if b.pool[ed as usize] == tb {
                            let av = b.edge_arg(ed, slot);
                            if !vals[0..nvals].contains(&av) {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if !ok {
                        break;
                    }
                }
                if !ok {
                    break;
                }
            }
            if !ok {
                continue;
            }
            // Emit packed 64-bit lane mask and rewrite every closed-cone consumer to scaled bit positions.
            let mk_blk = self.blk_of[m as usize];
            let mk = if mc.is_some() {
                let (c, p, q) = mc.unwrap();
                self.before(b, mk_blk, m, Inst { op: O_VCMP, ty: mt, aux: c, a: p, b: q, c: VNONE })
            } else {
                raw_mk
            };
            let packed = if nb == 8 {
                mk
            } else if eb == 1 {
                let v8h = vec_type(T_I16, 8);
                let v8b = vec_type(T_I8, 8);
                let bc = self.before(b, mk_blk, m, Inst { op: O_BITCAST, ty: v8h, aux: 0, a: mk, b: VNONE, c: VNONE });
                let c4 = self.before(b, mk_blk, m, iconst(T_I16, 4));
                let s4 = self.before(b, mk_blk, m, Inst { op: O_SPLAT, ty: v8h, aux: 0, a: c4, b: VNONE, c: VNONE });
                let sh = self.before(b, mk_blk, m, Inst { op: O_LSHR, ty: v8h, aux: 0, a: bc, b: s4, c: VNONE });
                self.before(b, mk_blk, m, Inst { op: O_TRUNC, ty: v8b, aux: 0, a: sh, b: VNONE, c: VNONE })
            } else {
                let nt = vec_type(int_type(eb / 2), n);
                self.before(b, mk_blk, m, Inst { op: O_TRUNC, ty: nt, aux: 0, a: mk, b: VNONE, c: VNONE })
            };
            let raw64 = self.before(
                b,
                mk_blk,
                m,
                Inst { op: O_BITCAST, ty: T_I64, aux: 0, a: packed, b: VNONE, c: VNONE },
            );
            let lsb_mask = if n == 16 {
                0x1111111111111111u64
            } else if n == 8 {
                0x0101010101010101u64
            } else if n == 4 {
                0x0001000100010001u64
            } else {
                0x0000000100000001u64
            };
            let bits64 = if need_lsb {
                let lmc = self.before(b, mk_blk, m, iconst(T_I64, lsb_mask));
                self.before(b, mk_blk, m, Inst { op: O_AND, ty: T_I64, aux: 0, a: raw64, b: lmc, c: VNONE })
            } else {
                raw64
            };
            let mut val_rep: [Value; 32] = [VNONE; 32];
            for vi in 0..nvals {
                let k = val_kind[vi];
                if k == 0 {
                    val_rep[vi] = bits64;
                } else if k == 1 {
                    let src = val_src[vi];
                    let mut rep = bits64;
                    for si in 0..vi {
                        if vals[si] == src {
                            rep = val_rep[si];
                            break;
                        }
                    }
                    val_rep[vi] = rep;
                } else {
                    val_rep[vi] = vals[vi];
                }
            }
            let z64 = self.before(b, mk_blk, m, iconst(T_I64, 0));
            let shift = (64 / n).trailing_zeros() as u64;
            let shc = self.before(b, mk_blk, m, iconst(T_I64, shift));
            for si in 0..nsubs {
                let sj = subs[si];
                let aj = sub_and[si];
                let mut x = b.insts[sj as usize].a;
                for vi in 0..nvals {
                    if vals[vi] == x {
                        x = val_rep[vi];
                        break;
                    }
                }
                let su = b.insts[sj as usize];
                b.insts[sj as usize] = Inst { op: su.op, ty: T_I64, aux: 0, a: x, b: su.b, c: VNONE };
                let au = b.insts[aj as usize];
                let na = ast::pick(au.a == sj, sj, x);
                let nb2 = ast::pick(au.b == sj, sj, x);
                b.insts[aj as usize] = Inst { op: O_AND, ty: T_I64, aux: 0, a: na, b: nb2, c: VNONE };
            }
            for pi in 0..nparams {
                let tb = param_blks[pi];
                let slot = param_slots[pi];
                for j in 0..ni as u32 {
                    let u = b.insts[j as usize];
                    if u.op != O_JMP && u.op != O_BR && u.op != O_SWITCH {
                        continue;
                    }
                    let nec = edge_count(u);
                    for ei in 0..nec {
                        let ed = edge_of(b, u, ei);
                        if b.pool[ed as usize] == tb {
                            let av = b.edge_arg(ed, slot);
                            for vi in 0..nvals {
                                if vals[vi] == av {
                                    b.pool[(ed + 2 + slot) as usize] = val_rep[vi];
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            let mut all64 = VNONE;
            for ci in 0..ncmps {
                let u = cmps[ci];
                let ui = b.insts[u as usize];
                let mut cv = cmp_vals[ci];
                for vi in 0..nvals {
                    if vals[vi] == cv {
                        cv = val_rep[vi];
                        break;
                    }
                }
                let rhs = if cmp_all[ci] {
                    if all64 == VNONE {
                        all64 = self.before(b, mk_blk, m, iconst(T_I64, ast::pick(need_lsb, lsb_mask, ~0u64)));
                    }
                    all64
                } else {
                    z64
                };
                b.insts[u as usize] = Inst { op: O_ICMP, ty: ui.ty, aux: ui.aux, a: cv, b: rhs, c: VNONE };
            }
            for si in 0..nscans {
                let u = scans[si];
                let ui = b.insts[u as usize];
                let ub = self.blk_of[u as usize];
                let mut sv = ui.a;
                for vi in 0..nvals {
                    if vals[vi] == sv {
                        sv = val_rep[vi];
                        break;
                    }
                }
                if ui.op == O_CTZ {
                    let ubits = type_bits(ui.ty, pk.ptr_bytes);
                    if (ui.aux & CNT_NONZERO) != 0 || ubits == n {
                        let c64 = self.before(
                            b,
                            ub,
                            u,
                            Inst { op: O_CTZ, ty: T_I64, aux: ui.aux, a: sv, b: VNONE, c: VNONE },
                        );
                        if ui.ty == T_I64 {
                            b.insts[u as usize] = Inst { op: O_LSHR, ty: T_I64, aux: 0, a: c64, b: shc, c: VNONE };
                        } else {
                            let r64 = self.before(
                                b,
                                ub,
                                u,
                                Inst { op: O_LSHR, ty: T_I64, aux: 0, a: c64, b: shc, c: VNONE },
                            );
                            b.insts[u as usize] = Inst { op: O_TRUNC, ty: ui.ty, aux: 0, a: r64, b: VNONE, c: VNONE };
                        }
                    } else {
                        let c64 = self.before(
                            b,
                            ub,
                            u,
                            Inst { op: O_CTZ, ty: T_I64, aux: 0, a: sv, b: VNONE, c: VNONE },
                        );
                        let shv = self.before(
                            b,
                            ub,
                            u,
                            Inst { op: O_LSHR, ty: T_I64, aux: 0, a: c64, b: shc, c: VNONE },
                        );
                        let isz = self.before(
                            b,
                            ub,
                            u,
                            Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: sv, b: z64, c: VNONE },
                        );
                        let zv = self.before(b, ub, u, iconst(T_I64, ubits));
                        if ui.ty == T_I64 {
                            b.insts[u as usize] = Inst { op: O_SELECT, ty: T_I64, aux: 0, a: isz, b: zv, c: shv };
                        } else {
                            let sel = self.before(
                                b,
                                ub,
                                u,
                                Inst { op: O_SELECT, ty: T_I64, aux: 0, a: isz, b: zv, c: shv },
                            );
                            b.insts[u as usize] = Inst { op: O_TRUNC, ty: ui.ty, aux: 0, a: sel, b: VNONE, c: VNONE };
                        }
                    }
                } else if ui.op == O_POPCNT {
                    if need_lsb {
                        if ui.ty == T_I64 {
                            b.insts[u as usize] = Inst { op: O_POPCNT, ty: T_I64, aux: 0, a: sv, b: VNONE, c: VNONE };
                        } else {
                            let c64 = self.before(
                                b,
                                ub,
                                u,
                                Inst { op: O_POPCNT, ty: T_I64, aux: 0, a: sv, b: VNONE, c: VNONE },
                            );
                            b.insts[u as usize] = Inst { op: O_TRUNC, ty: ui.ty, aux: 0, a: c64, b: VNONE, c: VNONE };
                        }
                    } else {
                        let c64 = self.before(
                            b,
                            ub,
                            u,
                            Inst { op: O_POPCNT, ty: T_I64, aux: 0, a: sv, b: VNONE, c: VNONE },
                        );
                        if ui.ty == T_I64 {
                            b.insts[u as usize] = Inst { op: O_LSHR, ty: T_I64, aux: 0, a: c64, b: shc, c: VNONE };
                        } else {
                            let r64 = self.before(
                                b,
                                ub,
                                u,
                                Inst { op: O_LSHR, ty: T_I64, aux: 0, a: c64, b: shc, c: VNONE },
                            );
                            b.insts[u as usize] = Inst { op: O_TRUNC, ty: ui.ty, aux: 0, a: r64, b: VNONE, c: VNONE };
                        }
                    }
                } else {
                    let c64 = self.before(
                        b,
                        ub,
                        u,
                        Inst { op: ui.op, ty: T_I64, aux: ui.aux, a: sv, b: VNONE, c: VNONE },
                    );
                    let bias = type_bits(ui.ty, pk.ptr_bytes) - n;
                    if ui.ty == T_I64 && bias == 0 {
                        b.insts[u as usize] = Inst { op: O_LSHR, ty: T_I64, aux: 0, a: c64, b: shc, c: VNONE };
                    } else if ui.ty == T_I64 {
                        let shv = self.before(
                            b,
                            ub,
                            u,
                            Inst { op: O_LSHR, ty: T_I64, aux: 0, a: c64, b: shc, c: VNONE },
                        );
                        let bv = self.before(b, ub, u, iconst(T_I64, bias));
                        b.insts[u as usize] = Inst { op: O_ADD, ty: T_I64, aux: 0, a: shv, b: bv, c: VNONE };
                    } else {
                        let shv = self.before(
                            b,
                            ub,
                            u,
                            Inst { op: O_LSHR, ty: T_I64, aux: 0, a: c64, b: shc, c: VNONE },
                        );
                        let res64 = if bias == 0 {
                            shv
                        } else {
                            let bv = self.before(b, ub, u, iconst(T_I64, bias));
                            self.before(b, ub, u, Inst { op: O_ADD, ty: T_I64, aux: 0, a: shv, b: bv, c: VNONE })
                        };
                        b.insts[u as usize] = Inst { op: O_TRUNC, ty: ui.ty, aux: 0, a: res64, b: VNONE, c: VNONE };
                    }
                }
            }
            changed = true;
        }
        if changed {
            self.rebuild(pk, b);
        }
        return changed;
    }

    pub(module) fn mask_sum(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: &mut Inst) bool {
        let cpu = pk.cpu_of(b);
        if pk.cmp_bits || !is_int(t.ty) || self.pred_reads(b, i, cpu.vpred, cpu.vector.max(16)) {
            return false;
        }
        let mc = mask_cmp(b, i);
        if mc.is_none() {
            return false;
        }
        let (c, p, q) = mc.unwrap();
        let tp = b.type_of(p);
        let n = lanes(tp);
        let mut w = type_bytes(lane_type(tp), 8);
        while 8 * w < n && w < 8 {
            w *= 2;
        }
        if 8 * w < n || n * w > 64 || n * w % 8 != 0 || type_bits(t.ty, 8) < n || type_bytes(tp, 8) == 16 && n * w > 16 {
            return false;
        }
        let wt = vec_type(int_type(w), n);
        let mk = self.before(b, k, i, Inst { op: O_VCMP, ty: mask_type(tp), aux: c, a: p, b: q, c: VNONE });
        let m = self.mask_width(b, k, i, mk, wt);
        let wc = self.lane_bits(b, k, i, wt, 1);
        let a = self.before(b, k, i, Inst { op: O_AND, ty: wt, aux: 0, a: m, b: wc, c: VNONE });
        let code = (core::OP_SIMD + core::SIMD_REDUCE_ADD as u32) as u16;
        let pl = b.pool_list([a]);
        let sum = Inst { op: O_VOP, ty: int_type(w), aux: code, a: pl, b: 1, c: VNONE };
        if w == type_bytes(t.ty, 8) {
            *t = sum;
        } else {
            let sv = self.before(b, k, i, sum);
            *t = Inst {
                op: ast::pick(w < type_bytes(t.ty, 8), O_ZEXT, O_TRUNC),
                ty: t.ty,
                aux: 0,
                a: sv,
                b: VNONE,
                c: VNONE,
            };
        }
        return true;
    }

    pub(module) const fn lane_load(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: &mut Inst) bool {
        let mut lv = t.a;
        if !is_int(t.ty) || (lv & (VPARAM | VFLAG)) != 0 || lv == VNONE {
            return false;
        }
        let x = b.insts[lv as usize];
        let ext = x.op == O_ZEXT || x.op == O_SEXT;
        if ext {
            lv = x.a;
        }
        if (lv & (VPARAM | VFLAG)) != 0 || lv == VNONE {
            return false;
        }
        let l = b.insts[lv as usize];
        if l.op != O_LOAD || !is_vec(l.ty) || (l.aux & MEM_VOLATILE) != 0 || self.blk_of[lv as usize] != k || self.moved[lv as usize] {
            return false;
        }
        // Keep multi-lane vector loads intact when 3+ lanes are extracted in the same block so
        // `O_VINSERT` rebuilds can fold to SIMD zip/shuffle ops instead of scalarizing into many loads.
        if !ext {
            let bk = b.blocks[k as usize];
            let lim = (bk.start + bk.len).min(i + 256);
            let mut nex: u32 = 1;
            for q in lv + 1..lim {
                if q != i && b.insts[q as usize].op == O_VEXTRACT && b.insts[q as usize].a == lv {
                    nex += 1;
                    if nex >= 3 {
                        return false;
                    }
                }
            }
        }
        // A store into a slot whose address leaks nowhere holds no byte of a load not derived from it.
        let ls = if (l.a & (VPARAM | VFLAG)) == 0 && l.a as usize < self.pder.len() {
            self.pder[l.a as usize]
        } else {
            NONE
        };
        for q in lv + 1..i {
            let w = b.insts[q as usize];
            let ws = if w.op == O_STORE && (w.a & (VPARAM | VFLAG)) == 0 && w.a as usize < self.pder.len() && (w.aux & MEM_VOLATILE) == 0 {
                self.pder[w.a as usize]
            } else {
                NONE
            };
            if writes_memory(w) && !(ws != NONE && !self.pleak[ws as usize] && ws != ls) {
                return false;
            }
        }
        let et = ast::pick(ext, lane_type(l.ty), t.ty);
        let eb = type_bytes(et, pk.ptr_bytes);
        let off = (l.c as i32) as i64 + (t.aux as u32 * eb) as i64;
        if off > 0x7FFFFFFF || (l.aux & MEM_BLOCK) != 0 {
            return false;
        }
        let al = (l.aux & 15).min(eb.trailing_zeros() as u16);
        let ld = Inst { op: O_LOAD, ty: et, aux: al | l.aux & MEM_TBAA, a: l.a, b: VNONE, c: (off as i32) as u32 };
        *t = if ext {
            let e = self.before(b, k, i, ld);
            Inst { op: x.op, ty: t.ty, aux: 0, a: e, b: VNONE, c: VNONE }
        } else {
            ld
        };
        return true;
    }

    pub(module) fn lane0_access(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: &mut Inst) bool {
        let code = (t.aux & VOP_CODE) as u32;
        let ld = code == core::OP_SIMD + core::SIMD_LOAD_MASKED_PTR as u32;
        if !ld && code != core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32 || t.b != 3 || t.c != VNONE || pk.lane_mem {
            return false;
        }
        let p = b.pool[t.a as usize];
        let mb = int_bits(b, b.pool[(t.a + 1) as usize]);
        let v = b.pool[(t.a + 2) as usize];
        let vt = b.type_of(v);
        if mb.is_none() || !is_vec(vt) || type_bytes(vt, pk.ptr_bytes) != 16 || (mb.unwrap() & ~0u64 >> (64 - lanes(vt)) as u64) != 1 {
            return false;
        }
        let lt = lane_type(vt);
        if ld {
            let x = self.before(b, k, i, Inst { op: O_LOAD, ty: lt, aux: 0, a: p, b: VNONE, c: 0 });
            *t = Inst { op: O_VINSERT, ty: vt, aux: 0, a: v, b: x, c: VNONE };
        } else {
            let x = self.before(b, k, i, Inst { op: O_VEXTRACT, ty: lt, aux: 0, a: v, b: VNONE, c: VNONE });
            *t = Inst { op: O_STORE, ty: T_NONE, aux: 0, a: p, b: x, c: 0 };
        }
        return true;
    }

    pub(module) fn scatter_lanes(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: &mut Inst) bool {
        let code = (t.aux & VOP_CODE) as u32;
        if code != core::OP_SIMD + core::SIMD_SCATTER as u32 || (t.aux & VOP_UNCHECKED) == 0 || t.b != 4 || t.c != VNONE || t.ty != T_NONE {
            return false;
        }
        let s = b.pool[t.a as usize];
        let ix = b.pool[(t.a + 1) as usize];
        let mb = int_bits(b, b.pool[(t.a + 2) as usize]);
        let val = b.pool[(t.a + 3) as usize];
        let vt = b.type_of(val);
        if mb.is_none() || !is_vec(vt) {
            return false;
        }
        let n = lanes(vt);
        let lt = lane_type(vt);
        let lb = type_bytes(lt, pk.ptr_bytes);
        let it = lane_type(b.type_of(ix));
        if lanes(b.type_of(ix)) != n || !is_int(it) || lb > PTR_SCALE as u32 {
            return false;
        }
        let m = mb.unwrap() & ~0u64 >> (64 - n) as u64;
        if m == 0 {
            *t = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: VNONE };
            return true;
        }
        let nb = n * lb;
        let ib = type_bytes(it, pk.ptr_bytes);
        if pk.cpu_of(b).vector == 64 && nb >= 32 && (lb == 4 || lb == 8) && (ib == 4 || ib == 8) {
            return false;
        }
        let pi = int_type(pk.ptr_bytes);
        let ptr = self.before(
            b,
            k,
            i,
            Inst { op: O_LOAD, ty: T_PTR, aux: pk.ptr_bytes.trailing_zeros() as u16, a: s, b: VNONE, c: 0 },
        );
        let mut last_lane: u32 = 0;
        for j in 0..n {
            if (m >> j as u64 & 1) != 0 {
                last_lane = j;
            }
        }
        for j in 0..n {
            if (m >> j as u64 & 1) == 0 {
                continue;
            }
            let e = self.before(b, k, i, Inst { op: O_VEXTRACT, ty: it, aux: j as u16, a: ix, b: VNONE, c: VNONE });
            let z = if type_bytes(it, pk.ptr_bytes) < pk.ptr_bytes {
                self.before(b, k, i, Inst { op: O_ZEXT, ty: pi, aux: 0, a: e, b: VNONE, c: VNONE })
            } else if type_bytes(it, pk.ptr_bytes) > pk.ptr_bytes {
                self.before(b, k, i, Inst { op: O_TRUNC, ty: pi, aux: 0, a: e, b: VNONE, c: VNONE })
            } else {
                e
            };
            let p = self.before(b, k, i, Inst { op: O_PTRADD, ty: T_PTR, aux: lb as u16, a: ptr, b: z, c: 0 });
            let xv = self.before(b, k, i, Inst { op: O_VEXTRACT, ty: lt, aux: j as u16, a: val, b: VNONE, c: VNONE });
            let st = Inst { op: O_STORE, ty: T_NONE, aux: lb.trailing_zeros() as u16, a: p, b: xv, c: 0 };
            if j == last_lane {
                *t = st;
            } else {
                let _ = self.before(b, k, i, st);
            }
        }
        return true;
    }

    pub(module) fn gather_lanes(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: &mut Inst) bool {
        let code = (t.aux & VOP_CODE) as u32;
        if code != core::OP_SIMD + core::SIMD_GATHER_UNCHECKED as u32 || t.b != 4 || t.c != VNONE || !is_vec(t.ty) {
            return false;
        }
        let s = b.pool[t.a as usize];
        let ix = b.pool[(t.a + 1) as usize];
        let mb = int_bits(b, b.pool[(t.a + 2) as usize]);
        let fb = b.pool[(t.a + 3) as usize];
        let n = lanes(t.ty);
        let lt = lane_type(t.ty);
        let lb = type_bytes(lt, pk.ptr_bytes);
        let it = lane_type(b.type_of(ix));
        if mb.is_none() || lanes(b.type_of(ix)) != n || b.type_of(fb) != t.ty || !is_int(it) || lb > PTR_SCALE as u32 {
            return false;
        }
        let m = mb.unwrap() & ~0u64 >> (64 - n) as u64;
        if m == 0 {
            self.repl[i as usize] = fb;
            return true;
        }
        let nb = n * lb;
        let ib = type_bytes(it, pk.ptr_bytes);
        if pk.cpu_of(b).vector == 64 && nb >= 32 && (lb == 4 || lb == 8) && (ib == 4 || ib == 8) {
            return false;
        }
        let pi = int_type(pk.ptr_bytes);
        let ptr = self.before(
            b,
            k,
            i,
            Inst { op: O_LOAD, ty: T_PTR, aux: pk.ptr_bytes.trailing_zeros() as u16, a: s, b: VNONE, c: 0 },
        );
        let cl = nb.min(16) / lb;
        let nc = n / cl;
        let ct = vec_type(lt, cl);
        let full = ~0u64 >> (64 - cl) as u64;
        let mut chunks = Vector::<Value>::with_capacity(nc as usize);
        let mut next = Vector::<Value>::new();
        let mut ads = Vector::<Value>::with_capacity(cl as usize);
        for c in 0..nc {
            let cm = m >> (c * cl) as u64 & full;
            let base = if cm == full {
                VNONE
            } else {
                self.chunk_of(b, k, i, fb, c, nc)
            };
            if cm == 0 {
                chunks.push(base);
                continue;
            }
            ads.truncate(0);
            for j in 0..cl {
                if (cm >> j as u64 & 1) == 0 {
                    ads.push(VNONE);
                    continue;
                }
                let e = self.before(
                    b,
                    k,
                    i,
                    Inst { op: O_VEXTRACT, ty: it, aux: (c * cl + j) as u16, a: ix, b: VNONE, c: VNONE },
                );
                let z = if type_bytes(it, pk.ptr_bytes) < pk.ptr_bytes {
                    self.before(b, k, i, Inst { op: O_ZEXT, ty: pi, aux: 0, a: e, b: VNONE, c: VNONE })
                } else if type_bytes(it, pk.ptr_bytes) > pk.ptr_bytes {
                    self.before(b, k, i, Inst { op: O_TRUNC, ty: pi, aux: 0, a: e, b: VNONE, c: VNONE })
                } else {
                    e
                };
                ads.push(z);
            }
            if !pk.lane_insert {
                chunks.push(self.gather_zips(pk, b, k, i, ct, ptr, &ads, base));
                continue;
            }
            let mut acc = base;
            for j in 0..cl {
                if ads[j as usize] == VNONE {
                    continue;
                }
                let x = self.gather_load(b, k, i, lt, lb, ptr, ads[j as usize]);
                acc = self.before(
                    b,
                    k,
                    i,
                    if acc == VNONE {
                        Inst { op: O_SPLAT, ty: ct, aux: 0, a: x, b: VNONE, c: VNONE }
                    } else {
                        Inst { op: O_VINSERT, ty: ct, aux: j as u16, a: acc, b: x, c: VNONE }
                    },
                );
            }
            chunks.push(acc);
        }
        let cat = (core::OP_SIMD + core::SIMD_CONCAT as u32) as u16;
        while chunks.len() > 1 {
            next.truncate(0);
            for p in 0..chunks.len() / 2 {
                let mut ab = [chunks[2 * p], chunks[2 * p + 1]];
                let ht = vec_type(lt, lanes(t.ty) * type_bytes(b.type_of(ab[0]), pk.ptr_bytes) / nb);
                for h in 0..2usize {
                    if b.type_of(ab[h]) != ht {
                        ab[h] = self.before(
                            b,
                            k,
                            i,
                            Inst { op: O_BITCAST, ty: ht, aux: 0, a: ab[h], b: VNONE, c: VNONE },
                        );
                    }
                }
                let wt = vec_type(lt, 2 * lanes(ht));
                let at = b.pool_list([ab[0], ab[1]]);
                next.push(self.before(b, k, i, Inst { op: O_VOP, ty: wt, aux: cat, a: at, b: 2, c: VNONE }));
            }
            chunks.truncate(0);
            chunks.extend_copy(&next);
        }
        *t = Inst { op: O_BITCAST, ty: t.ty, aux: 0, a: chunks[0], b: VNONE, c: VNONE };
        return true;
    }

    fn gather_load(self: &mut Self, b: &mut Body, k: u32, i: u32, lt: u8, lb: u32, ptr: Value, ad: Value) Value {
        let a = self.before(
            b,
            k,
            i,
            Inst { op: O_PTRADD, ty: T_PTR, aux: lb as u16 | PTR_INBOUNDS, a: ptr, b: ad, c: 0 },
        );
        return self.before(b, k, i, Inst { op: O_LOAD, ty: lt, aux: lb.trailing_zeros() as u16, a: a, b: VNONE, c: 0 });
    }

    fn chunk_of(self: &mut Self, b: &mut Body, k: u32, i: u32, v: Value, c: u32, nc: u32) Value {
        let mut x = v;
        let mut n = nc;
        let mut at = c;
        while n > 1 {
            n /= 2;
            let hi = at >= n;
            let xt = b.type_of(x);
            let code = (core::OP_SIMD + ast::pick(hi, core::SIMD_HIGH_HALF, core::SIMD_LOW_HALF) as u32) as u16;
            let pl = b.pool_list([x]);
            x = self.before(
                b,
                k,
                i,
                Inst { op: O_VOP, ty: vec_type(lane_type(xt), lanes(xt) / 2), aux: code, a: pl, b: 1, c: VNONE },
            );
            if hi {
                at -= n;
            }
        }
        return x;
    }

    fn gather_zips(
        self: &mut Self,
        pk: &Package,
        b: &mut Body,
        k: u32,
        i: u32,
        ct: u8,
        ptr: Value,
        ads: &Vector<Value>,
        base: Value,
    ) Value {
        let lt = lane_type(ct);
        let eb = type_bytes(lt, pk.ptr_bytes);
        let cb = type_bytes(ct, pk.ptr_bytes);
        let mut level = Vector::<Value>::with_capacity(ads.len());
        let mut next = Vector::<Value>::new();
        let mut zero = VNONE;
        for j in 0..ads.len() {
            if ads[j] == VNONE {
                let x = self.before(
                    b,
                    k,
                    i,
                    Inst { op: O_VEXTRACT, ty: lt, aux: j as u16, a: base, b: VNONE, c: VNONE },
                );
                level.push(self.before(b, k, i, Inst { op: O_SPLAT, ty: ct, aux: 0, a: x, b: VNONE, c: VNONE }));
                continue;
            }
            let x = self.gather_load(b, k, i, lt, eb, ptr, ads[j]);
            if eb < 4 {
                level.push(self.before(b, k, i, Inst { op: O_SPLAT, ty: ct, aux: 0, a: x, b: VNONE, c: VNONE }));
                continue;
            }
            if zero == VNONE {
                let (w, nw) = splat_words(b, ct, 0);
                zero = self.before(b, k, i, Inst { op: O_WCONST, ty: ct, aux: 0, a: w, b: nw, c: VNONE });
            }
            level.push(self.before(b, k, i, Inst { op: O_VINSERT, ty: ct, aux: 0, a: zero, b: x, c: VNONE }));
        }
        let mut w = eb;
        while level.len() > 1 {
            next.truncate(0);
            let wt = vec_type(int_type(w), cb / w);
            for p in 0..level.len() / 2 {
                let mut ab = [level[2 * p], level[2 * p + 1]];
                for h in 0..2usize {
                    if b.type_of(ab[h]) != wt {
                        ab[h] = self.before(
                            b,
                            k,
                            i,
                            Inst { op: O_BITCAST, ty: wt, aux: 0, a: ab[h], b: VNONE, c: VNONE },
                        );
                    }
                }
                next.push(self.before(b, k, i, Inst { op: O_VZIPLO, ty: wt, aux: 0, a: ab[0], b: ab[1], c: VNONE }));
            }
            level.truncate(0);
            level.extend_copy(&next);
            w *= 2;
        }
        return level[0];
    }

    fn lane_mask_of(self: &mut Self, b: &mut Body, k: u32, i: u32, v: Value, n: u32) Value {
        let mut x = v;
        let mut kept: u32 = 64;
        for _ in 0..6 {
            if (x & (VPARAM | VFLAG)) == 0 && x != VNONE && (b.insts[x as usize].op == O_ZEXT || b.insts[x as usize].op == O_TRUNC) {
                if b.insts[x as usize].op == O_TRUNC {
                    kept = kept.min(type_bits(b.insts[x as usize].ty, 8));
                }
                x = b.insts[x as usize].a;
            }
        }
        let mc = mask_cmp(b, x);
        if mc.is_some() {
            let (c, p, q) = mc.unwrap();
            let tp = b.type_of(p);
            if n != 0 && lanes(tp) != n || kept < lanes(tp) {
                return VNONE;
            }
            return self.before(b, k, i, Inst { op: O_VCMP, ty: mask_type(tp), aux: c, a: p, b: q, c: VNONE });
        }
        let m = bits_mask(b, x);
        return ast::pick(m != VNONE && (n == 0 || lanes(b.type_of(m)) == n) && kept >= lanes(b.type_of(m)), m, VNONE);
    }

    fn mask_width(self: &mut Self, b: &mut Body, k: u32, i: u32, mk: Value, to: u8) Value {
        let mut v = mk;
        let tw = type_bytes(lane_type(to), 8);
        for _ in 0..3 {
            let ft = b.type_of(v);
            let fw = type_bytes(lane_type(ft), 8);
            if fw == tw {
                return v;
            }
            let nw = ast::pick(fw > tw, fw / 2, fw * 2);
            let nt = vec_type(int_type(nw), lanes(ft));
            v = self.before(
                b,
                k,
                i,
                Inst { op: ast::pick(fw > tw, O_TRUNC, O_SEXT), ty: nt, aux: 0, a: v, b: VNONE, c: VNONE },
            );
        }
        return v;
    }

    pub(module) fn signed_vcmp(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        let vt = b.type_of(t.a);
        let lt = lane_type(vt);
        let nb = type_bytes(vt, 8);
        if pk.vucmp || t.aux < C_ULT || t.aux > C_UGE || !is_int(lt) || nb > 32 || nb % 8 != 0 {
            return false;
        }
        let bits = 8 * type_bytes(lt, 8);
        let mut w: u64 = 0;
        for l in 0..64 / bits {
            w |= 1u64 << (l * bits + bits - 1) as u64;
        }
        let at = b.words.len() as u32;
        for _ in 0..nb / 8 {
            b.words.push(w);
        }
        let s = self.before(b, k, i, Inst { op: O_WCONST, ty: vt, aux: 0, a: at, b: nb / 8, c: VNONE });
        let x = self.before(b, k, i, Inst { op: O_XOR, ty: vt, aux: 0, a: t.a, b: s, c: VNONE });
        let y = self.before(b, k, i, Inst { op: O_XOR, ty: vt, aux: 0, a: t.b, b: s, c: VNONE });
        b.insts[i as usize] = Inst { op: O_VCMP, ty: t.ty, aux: t.aux - C_ULT + C_SLT, a: x, b: y, c: VNONE };
        return true;
    }

    pub(module) fn add_pair(self: &mut Self, pk: &Package, b: &mut Body, i: u32) {
        let t = b.insts[i as usize];
        let bits = type_bits(t.ty, pk.ptr_bytes);
        if !is_int(t.ty) || t.ty == T_I128 || (t.a & (VPARAM | VFLAG)) != 0 {
            return;
        }
        let x = b.insts[t.a as usize];
        let k2 = int_bits(b, t.b);
        if x.ty != t.ty || k2.is_none() {
            return;
        }
        if t.op == O_MUL || t.op == O_AND || t.op == O_OR || t.op == O_XOR {
            if x.op != t.op {
                return;
            }
            let k1 = int_bits(b, x.b);
            if k1.is_none() {
                return;
            }
            let (a, c) = (k1.unwrap(), k2.unwrap());
            let r = if t.op == O_MUL {
                a.wrapping_mul(c)
            } else if t.op == O_AND {
                a & c
            } else if t.op == O_OR {
                a | c
            } else {
                a ^ c
            };
            let rv = trunc_bits(r, bits);
            let kv = self.constant(b, t.ty, rv);
            b.insts[i as usize] = Inst { op: t.op, ty: t.ty, aux: 0, a: x.a, b: kv, c: VNONE };
            let f = simplify(pk, b, i);
            if f != VNONE {
                self.repl[i as usize] = f;
            }
            return;
        }
        if t.op != O_ADD && t.op != O_SUB || x.op != O_ADD && x.op != O_SUB {
            return;
        }
        let k1 = int_bits(b, x.b);
        if k1.is_none() {
            return;
        }
        let s1 = if x.op == O_ADD {
            k1.unwrap()
        } else {
            0u64.wrapping_sub(k1.unwrap())
        };
        let s2 = if t.op == O_ADD {
            k2.unwrap()
        } else {
            0u64.wrapping_sub(k2.unwrap())
        };
        let kv = self.constant(b, t.ty, trunc_bits(s1.wrapping_add(s2), bits));
        b.insts[i as usize] = Inst { op: O_ADD, ty: t.ty, aux: 0, a: x.a, b: kv, c: VNONE };
    }

    // Address `i` of block `k`, `ptradd p, (x + y) * s + c` (or `x - y`) in a loop that defines `x` but
    // neither `p` nor `y`: in place `ptradd q, x * s + c`, `q = ptradd p, y * s` made in the loop's preheader. The same
    // address (both wrap alike); the loop's access steps through `x` alone, the shape the loop vectorizer
    // reads (a row's elements `m[r * w + x]`).
    // Return 2 if `rhs <u lhs`, 1 if `rhs <=u lhs`, 0 if unknown, by walking `rhs` (or `a` of `a + d`
    // with `ubound(d) = d_hi`) along `UP_KEY`/`UP2_KEY` and `min`-selects to `n - k1` matching
    // `lhs = n - k2` (or `n`) when `lbound(n) >= k1` and `d_hi <= k1 - k2`.
    pub(module) fn le_sub_offset(self: &Self, pk: &Package, b: &Body, lhs: Value, rhs: Value) u8 {
        let ty = b.type_of(lhs);
        if is_vec(ty) || ty == T_I128 || b.type_of(rhs) != ty || !self.ub_has(UP_KEY | UP2_KEY) {
            return 0;
        }
        let m = width_mask(ty, pk.ptr_bytes);
        let mut base_n = lhs;
        let mut k2 = 0u64;
        if is_op(b, lhs, O_SUB) || is_op(b, lhs, O_SUBO) && (b.insts[lhs as usize].aux & OV_SIGNED) == 0 {
            let ls = b.insts[lhs as usize];
            if let Some(kc) = int_bits(b, ls.b) {
                base_n = ls.a;
                k2 = kc & m;
            }
        }
        let mut cands: [(Value, u64); 3] = [(rhs, 0u64), (VNONE, 0u64), (VNONE, 0u64)];
        let mut nc: usize = 1;
        if is_op(b, rhs, O_ADD) || is_op(b, rhs, O_ADDO) && (b.insts[rhs as usize].aux & OV_SIGNED) == 0 {
            let ad = b.insts[rhs as usize];
            if let Some(db) = self.ubound(pk, b, ad.b, 2) {
                cands[nc] = (ad.a, db);
                nc += 1;
            }
            if let Some(da) = self.ubound(pk, b, ad.a, 2) {
                cands[nc] = (ad.b, da);
                nc += 1;
            }
        }
        let mut lo_n_cached: u8 = 0;
        let mut lo_n_val: u64 = 0;
        for ci in 0..nc {
            let a0 = cands[ci].0;
            let d_hi = cands[ci].1;
            let mut qv: [Value; 8] = [VNONE; 8];
            let mut qs: [bool; 8] = [false; 8];
            qv[0] = a0;
            let mut qlen: usize = 1;
            let mut qi: usize = 0;
            while qi < qlen {
                let cur = qv[qi];
                let st = qs[qi];
                qi += 1;
                if cur == base_n {
                    if k2 == 0 && d_hi == 0 {
                        return ast::pick(st, 2u8, 1u8);
                    }
                } else if is_op(b, cur, O_SUB) || is_op(b, cur, O_SUBO) && (b.insts[cur as usize].aux & OV_SIGNED) == 0 {
                    let cs = b.insts[cur as usize];
                    if cs.a == base_n {
                        if let Some(k1c) = int_bits(b, cs.b) {
                            let k1 = k1c & m;
                            if k1 >= k2 && d_hi <= k1 - k2 {
                                if lo_n_cached == 0 {
                                    if let Some(lv) = self.lbound(pk, b, base_n, UB_DEPTH) {
                                        lo_n_cached = 2;
                                        lo_n_val = lv;
                                    } else {
                                        lo_n_cached = 1;
                                    }
                                }
                                if lo_n_cached == 2 && lo_n_val >= k1 {
                                    return ast::pick(st || d_hi < k1 - k2, 2u8, 1u8);
                                }
                            }
                        }
                    }
                }
                if qlen >= 8 {
                    continue;
                }
                if (self.ub_bloom & bloom_bit(cur)) != 0 {
                    for key in [UP_KEY, UP2_KEY] {
                        if qlen >= 8 {
                            break;
                        }
                        if let Some(u) = self.ub.get(&(key | cur as u64)) {
                            let uv = *u;
                            let mut dup = false;
                            for j in 0..qlen {
                                if qv[j] == uv {
                                    dup = true;
                                    break;
                                }
                            }
                            if !dup {
                                qv[qlen] = uv;
                                qs[qlen] = st || self.below(cur, uv);
                                qlen += 1;
                            }
                        }
                    }
                }
                if (cur & (VPARAM | VFLAG)) == 0 && cur != VNONE {
                    let t = b.insts[cur as usize];
                    if t.op == O_SELECT && !is_vec(t.ty) {
                        let (u, w, neg) = Opt::as_ult(b, t.a);
                        if u == t.b && w == t.c && !neg || u == t.c && w == t.b && neg {
                            for arm in [t.b, t.c] {
                                if qlen >= 8 {
                                    break;
                                }
                                let mut dup = false;
                                for j in 0..qlen {
                                    if qv[j] == arm {
                                        dup = true;
                                        break;
                                    }
                                }
                                if !dup {
                                    qv[qlen] = arm;
                                    qs[qlen] = st;
                                    qlen += 1;
                                }
                            }
                        }
                    } else if t.op == O_SUB && qlen < 8 {
                        if self.lbound(pk, b, t.b, 1).is_some_and(|lr| lr >= 1) && self.known_le(t.b, t.a) {
                            let mut target = t.a;
                            let mut nst = true;
                            if is_op(b, t.a, O_ADD) && int_bits(b, b.insts[t.a as usize].b) == Some(1u64) {
                                let q0 = b.insts[t.a as usize].a;
                                if self.ubound(pk, b, q0, 1).is_some_and(|hq| hq < m) {
                                    target = q0;
                                    nst = st;
                                }
                            }
                            let mut dup = false;
                            for j in 0..qlen {
                                if qv[j] == target {
                                    dup = true;
                                    break;
                                }
                            }
                            if !dup {
                                qv[qlen] = target;
                                qs[qlen] = nst;
                                qlen += 1;
                            }
                        }
                    }
                }
            }
        }
        return 0;
    }

    pub(module) fn split_base(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) {
        let t = b.insts[i as usize];
        let h = self.inner[k as usize];
        if t.op != O_PTRADD || h == NONE || self.preh[h as usize] == NONE || t.b == VNONE || (t.b & (VPARAM | VFLAG)) != 0 || !self.outside(
            t.a,
            h,
        ) {
            return;
        }
        let s = b.insts[t.b as usize];
        if s.op != O_SUB && s.op != O_ADD {
            return;
        }
        // Only split `ptradd(inv_base, x +/- inv_y)` into `ptradd(inv_base +/- inv_y, x)` when `s`
        // has no non-`O_PTRADD` uses; otherwise `s` remains live in the loop and hoisting `inv_base +/- inv_y`
        // adds a live-through loop register for zero instruction savings.
        self.ensure_wuse(b);
        if t.b as usize < self.wuse.len() && (self.wuse[t.b as usize] & 0x80) != 0 {
            return;
        }
        if s.op == O_SUB && !self.outside(s.a, h) && self.outside(s.b, h) && int_bits(b, s.b).is_none() {
            let p = self.preh[h as usize];
            let at = b.blocks[p as usize].start + b.blocks[p as usize].len - 1;
            let zero = self.constant(b, s.ty, 0);
            let ny = self.placed(b, p, at, Inst { op: O_SUB, ty: s.ty, aux: 0, a: zero, b: s.b, c: VNONE }, false);
            let q = self.placed(
                b,
                p,
                at,
                Inst { op: O_PTRADD, ty: T_PTR, aux: t.aux & PTR_SCALE, a: t.a, b: ny, c: 0 },
                false,
            );
            b.insts[i as usize] = Inst { op: O_PTRADD, ty: T_PTR, aux: t.aux & ~PTR_INBOUNDS, a: q, b: s.a, c: t.c };
            return;
        }
        if s.op != O_ADD {
            return;
        }
        for side in 0..2u32 {
            let (x, y) = if side == 0 {
                (s.a, s.b)
            } else {
                (s.b, s.a)
            };
            if self.outside(x, h) || !self.outside(y, h) || int_bits(b, y).is_some() {
                continue;
            }
            let p = self.preh[h as usize];
            let at = b.blocks[p as usize].start + b.blocks[p as usize].len - 1;
            let mut ybase = y;
            let mut new_c = t.c;
            if (y & (VPARAM | VFLAG)) == 0 && type_bytes(s.ty, pk.ptr_bytes) == pk.ptr_bytes {
                let yi = b.insts[y as usize];
                if (yi.op == O_ADD || yi.op == O_SUB) && yi.ty == s.ty {
                    let ck = int_bits(b, yi.b);
                    if ck.is_some() && self.outside(yi.a, h) {
                        let kv = sign_extend(ck.unwrap(), pk.ptr_bytes * 8);
                        let d: i128 = if yi.op == O_SUB {
                            0i128 - kv
                        } else {
                            kv
                        };
                        let off = (t.c as i32) as i128 + d * scale_of(t);
                        if kv > -0x80000000 && kv < 0x80000000 && off >= -0x80000000 && off <= 0x7FFFFFFF {
                            ybase = yi.a;
                            new_c = (off as i32) as u32;
                        }
                    }
                }
            }
            let q = self.placed(
                b,
                p,
                at,
                Inst { op: O_PTRADD, ty: T_PTR, aux: t.aux & PTR_SCALE, a: t.a, b: ybase, c: 0 },
                false,
            );
            // `q` may leave the object: the address is no longer in bounds of its base.
            b.insts[i as usize] = Inst { op: O_PTRADD, ty: T_PTR, aux: t.aux & ~PTR_INBOUNDS, a: q, b: x, c: new_c };
            return;
        }
    }

    pub(module) fn shift_pair(self: &mut Self, pk: &Package, b: &mut Body, blk: u32, i: u32) {
        let mut t = b.insts[i as usize];
        if t.op != O_LSHR && t.op != O_SHL && t.op != O_ASHR || !is_int(t.ty) || t.ty == T_I128 || (t.a & (VPARAM | VFLAG)) != 0 {
            return;
        }
        let k = int_bits(b, t.b);
        let bits = type_bits(t.ty, pk.ptr_bytes) as u64;
        if t.op == O_LSHR && k.is_some() && k.unwrap() > 0 && k.unwrap() < bits {
            for _ in 0..4u32 {
                if (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
                    break;
                }
                let ox = b.insts[t.a as usize];
                if ox.op != O_OR && ox.op != O_XOR || ox.ty != t.ty {
                    break;
                }
                if low_bits_only(b, ox.a, pk.ptr_bytes, k.unwrap(), 4) {
                    t.a = ox.b;
                    b.insts[i as usize] = t;
                } else if low_bits_only(b, ox.b, pk.ptr_bytes, k.unwrap(), 4) {
                    t.a = ox.a;
                    b.insts[i as usize] = t;
                } else {
                    break;
                }
            }
            if (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
                return;
            }
        }
        let x = b.insts[t.a as usize];
        if t.op == O_LSHR && x.op == O_TRUNC && k.is_some() && k.unwrap() < bits && (x.a & (VPARAM | VFLAG)) == 0 && x.a != VNONE {
            let y = b.insts[x.a as usize];
            let wb = type_bits(y.ty, pk.ptr_bytes) as u64;
            let c1 = if y.op == O_LSHR && is_int(y.ty) && y.ty != T_PTR && y.ty != T_I128 {
                int_bits(b, y.b)
            } else {
                Option::<u64>::None
            };
            if c1.is_some() && c1.unwrap() < wb && c1.unwrap() + bits >= wb {
                let s = c1.unwrap() + k.unwrap();
                if s >= wb {
                    b.insts[i as usize] = iconst(t.ty, 0);
                } else {
                    let sv = self.constant(b, y.ty, s);
                    let sh = self.before(b, blk, i, Inst { op: O_LSHR, ty: y.ty, aux: 0, a: y.a, b: sv, c: VNONE });
                    b.insts[i as usize] = Inst { op: O_TRUNC, ty: t.ty, aux: 0, a: sh, b: VNONE, c: VNONE };
                }
                return;
            }
        }
        let k1 = if x.op == t.op {
            int_bits(b, x.b)
        } else {
            Option::<u64>::None
        };
        if x.ty == t.ty && k.is_some() && k1.is_some() && k.unwrap() < bits && k1.unwrap() < bits {
            let s = k.unwrap() + k1.unwrap();
            if s >= bits && t.op != O_ASHR {
                b.insts[i as usize] = iconst(t.ty, 0);
                return;
            }
            let sv = self.constant(b, t.ty, s.min(bits - 1));
            b.insts[i as usize] = Inst { op: t.op, ty: t.ty, aux: 0, a: x.a, b: sv, c: VNONE };
            return;
        }
        let back_ok = t.op == O_LSHR && x.op == O_SHL || t.op == O_SHL && (x.op == O_LSHR || x.op == O_ASHR);
        if !back_ok || k.is_none() || k.unwrap() == 0 || k.unwrap() >= bits {
            return;
        }
        let s_opt = int_bits(b, x.b);
        if s_opt.is_none() {
            return;
        }
        let kv = k.unwrap();
        let sv0 = s_opt.unwrap();
        if sv0 != kv {
            if t.op == O_LSHR && x.op == O_SHL && sv0 > 0 && sv0 < bits && low_bits_only(
                b,
                x.a,
                pk.ptr_bytes,
                bits - sv0,
                4,
            ) {
                if sv0 > kv {
                    let sh = self.constant(b, t.ty, sv0 - kv);
                    b.insts[i as usize] = Inst { op: O_SHL, ty: t.ty, aux: 0, a: x.a, b: sh, c: VNONE };
                } else {
                    let sh = self.constant(b, t.ty, kv - sv0);
                    b.insts[i as usize] = Inst { op: O_LSHR, ty: t.ty, aux: 0, a: x.a, b: sh, c: VNONE };
                }
            }
            return;
        }
        let ones = trunc_bits(0xFFFFFFFFFFFFFFFF, bits as u32);
        let m = if t.op == O_LSHR {
            ones >> kv
        } else {
            ones << kv & ones
        };
        let mv = self.constant(b, t.ty, m);
        b.insts[i as usize] = Inst { op: O_AND, ty: t.ty, aux: 0, a: x.a, b: mv, c: VNONE };
    }

    pub(module) fn narrow_or_bits(self: &mut Self, pk: &Package, b: &mut Body, blk: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if t.op != O_TRUNC || !is_int(t.ty) || t.ty == T_I128 || is_vec(t.ty) || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
            return false;
        }
        let nb = type_bits(t.ty, pk.ptr_bytes) as u64;
        if nb == 0 || nb >= 64 {
            return false;
        }
        let x = b.insts[t.a as usize];
        if (x.op == O_OR || x.op == O_XOR) && is_int(x.ty) && x.ty != T_I128 {
            if high_bits_only(b, x.a, nb, 4) {
                b.insts.index_mut(i as usize).a = x.b;
                return true;
            }
            if high_bits_only(b, x.b, nb, 4) {
                b.insts.index_mut(i as usize).a = x.a;
                return true;
            }
            return false;
        }
        if x.op == O_LSHR && is_int(x.ty) && x.ty != T_I128 && (x.a & (VPARAM | VFLAG)) == 0 && x.a != VNONE {
            let k = int_bits(b, x.b);
            let wb = type_bits(x.ty, pk.ptr_bytes) as u64;
            if k.is_some() && k.unwrap() < wb && k.unwrap() + nb < wb {
                let y = b.insts[x.a as usize];
                if (y.op == O_OR || y.op == O_XOR) && y.ty == x.ty {
                    let top = k.unwrap() + nb;
                    if high_bits_only(b, y.a, top, 4) {
                        let sh = self.before(b, blk, i, Inst { op: O_LSHR, ty: x.ty, aux: 0, a: y.b, b: x.b, c: VNONE });
                        b.insts.index_mut(i as usize).a = sh;
                        return true;
                    }
                    if high_bits_only(b, y.b, top, 4) {
                        let sh = self.before(b, blk, i, Inst { op: O_LSHR, ty: x.ty, aux: 0, a: y.a, b: x.b, c: VNONE });
                        b.insts.index_mut(i as usize).a = sh;
                        return true;
                    }
                }
            }
        }
        return false;
    }

    pub(module) fn pow2(self: &mut Self, b: &mut Body, i: u32) {
        let t = b.insts[i as usize];
        if t.op != O_MUL && t.op != O_UDIV && t.op != O_UREM && !(t.op == O_SDIV && t.aux == DIV_EXACT) || !is_int(t.ty) {
            return;
        }
        if t.ty == T_I128 {
            let w = wide_of(b, t.b);
            if w.is_none() {
                return;
            }
            let (yl, yh) = w.unwrap();
            let lo_pow = yh == 0 && yl > 1 && (yl & yl - 1) == 0;
            let hi_pow = yl == 0 && yh != 0 && (yh & yh - 1) == 0;
            if !lo_pow && !hi_pow {
                return;
            }
            let k: u64 = if lo_pow {
                yl.trailing_zeros() as u64
            } else {
                64 + yh.trailing_zeros() as u64
            };
            if t.op == O_UREM {
                let (ml, mh) = if lo_pow {
                    (yl - 1, 0u64)
                } else {
                    (~0u64, yh - 1)
                };
                let mv = self.wconstant(b, ml, mh);
                b.insts[i as usize] = Inst { op: O_AND, ty: T_I128, aux: 0, a: t.a, b: mv, c: VNONE };
                return;
            }
            let sv = self.wconstant(b, k, 0);
            let op = ast::pick(t.op == O_MUL, O_SHL, O_LSHR);
            b.insts[i as usize] = Inst { op: op, ty: T_I128, aux: 0, a: t.a, b: sv, c: VNONE };
            return;
        }
        let c = int_bits(b, t.b);
        if c.is_none() || c.unwrap() == 0 || (c.unwrap() & c.unwrap() - 1) != 0 {
            return;
        }
        let y = c.unwrap();
        if t.op == O_SDIV {
            let bits = type_bits(t.ty, 8);
            let half = mask_of(bits) >> 1;
            if y < 2 || y > half {
                return;
            }
            let s = self.constant(b, t.ty, y.trailing_zeros() as u64);
            b.insts[i as usize] = Inst { op: O_ASHR, ty: t.ty, aux: 0, a: t.a, b: s, c: VNONE };
            return;
        }
        if t.op == O_UREM {
            let m = self.constant(b, t.ty, y - 1);
            b.insts[i as usize] = Inst { op: O_AND, ty: t.ty, aux: 0, a: t.a, b: m, c: VNONE };
            return;
        }
        let s = self.constant(b, t.ty, y.trailing_zeros() as u64);
        let op = ast::pick(t.op == O_MUL, O_SHL, O_LSHR);
        let ax = ast::pick(t.op == O_UDIV && t.aux == DIV_EXACT, SH_EXACT, 0u16);
        b.insts[i as usize] = Inst { op: op, ty: t.ty, aux: ax, a: t.a, b: s, c: VNONE };
    }
}

const UMAX_DEPTH: u32 = 4;

pub(module) const fn umax_cmp(b: &Body, t: Inst, ptr: u32) Option<bool> {
    if t.aux == C_ULE && umin_of(b, t.a, t.b) || t.aux == C_UGE && umin_of(b, t.b, t.a) {
        return Some(true);
    }
    if t.aux == C_UGT && umin_of(b, t.a, t.b) || t.aux == C_ULT && umin_of(b, t.b, t.a) {
        return Some(false);
    }
    let ty = b.type_of(t.a);
    let ka = int_bits(b, t.a);
    let kb = int_bits(b, t.b);
    if !is_int(ty) || ty == T_I128 || ka.is_some() == kb.is_some() {
        return None;
    }
    let all = mask_of(type_bits(ty, ptr));
    let (c, m, op) = if kb.is_some() {
        (kb.unwrap() & all, umax_of(b, t.a, ptr, UMAX_DEPTH), t.aux)
    } else {
        (
            ka.unwrap() & all,
            umax_of(b, t.b, ptr, UMAX_DEPTH),
            if t.aux < C_UGT {
                t.aux + 2
            } else {
                t.aux - 2
            }
        )
    };
    if op == C_ULT && m < c || op == C_ULE && m <= c {
        return Some(true);
    }
    if op == C_UGT && m <= c || op == C_UGE && m < c {
        return Some(false);
    }
    return None;
}

const fn umin_of(b: &Body, v: Value, w: Value) bool {
    if (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_SELECT {
        return false;
    }
    let s = b.insts[v as usize];
    if (s.a & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let c = b.insts[s.a as usize];
    return c.op == O_ICMP && (c.aux == C_ULT || c.aux == C_ULE) && c.a == s.b && c.b == s.c && (w == s.b || w == s.c);
}

pub(module) const fn view_len_max(b: &Body, t: Inst, ptr: u32) Option<u64> {
    if t.op != O_LOAD || t.c != ptr || !is_int(t.ty) || type_bytes(t.ty, ptr) != ptr || (t.aux & MEM_VOLATILE) != 0 {
        return None;
    }
    let q = entry_param(b, t.a);
    if q == NONE || q as usize >= b.refs.len() || (b.refs[q as usize] & REF_INNER) == 0 || (b.refs[q as usize] & REF_BYTES) == 0 {
        return None;
    }
    return Some((mask_of(type_bits(t.ty, ptr)) >> 1) / (b.refs[q as usize] & REF_BYTES) as u64);
}

pub(module) const fn umax_of(b: &Body, v: Value, ptr: u32, depth: u32) u64 {
    let all = mask_of(type_bits(b.type_of(v), ptr));
    let k = int_bits(b, v);
    if k.is_some() {
        return k.unwrap() & all;
    }
    if (v & VFLAG) != 0 {
        return ast::pick(1u64 < all, 1u64, all);
    }
    if (v & VPARAM) != 0 {
        let ep = entry_param(b, v);
        if ep < 64 && (b.bools >> ep as u64 & 1) != 0 {
            return ast::pick(1u64 < all, 1u64, all);
        }
        if let Some((sg, lo, hi)) = param_range(b, v) {
            if !sg || lo as i64 >= 0 {
                let u = hi & all;
                return ast::pick(u < all, u, all);
            }
        }
        return all;
    }
    if depth == 0 {
        return all;
    }
    let t = b.insts[v as usize];
    if let Some(lb) = load_bound(t, all) {
        return lb;
    }
    if (t.op == O_CALL || t.op == O_CALLIND) && (b.pool[t.b as usize + 2] & (AGG | SIG_BOOL)) == SIG_BOOL {
        return ast::pick(1u64 < all, 1u64, all);
    }
    if t.op == O_AND {
        let x = umax_of(b, t.a, ptr, depth - 1);
        let y = umax_of(b, t.b, ptr, depth - 1);
        return ast::pick(x < y, x, y);
    }
    if t.op == O_ZEXT {
        return umax_of(b, t.a, ptr, depth - 1);
    }
    if t.op == O_SELECT {
        let x = umax_of(b, t.b, ptr, depth - 1);
        let y = umax_of(b, t.c, ptr, depth - 1);
        return ast::pick(x > y, x, y);
    }
    if t.op == O_CLZ || t.op == O_CTZ || t.op == O_POPCNT {
        return type_bits(b.type_of(t.a), ptr);
    }
    if t.op == O_UDIV || t.op == O_LSHR {
        let x = umax_of(b, t.a, ptr, depth - 1);
        let s = int_bits(b, t.b);
        if s.is_none() {
            return x;
        }
        let d = s.unwrap() & all;
        return if t.op == O_UDIV && d != 0 {
            x / d
        } else if t.op == O_LSHR && d < 64 {
            x >> d
        } else {
            x
        };
    }
    if let Some(n) = view_len_max(b, t, ptr) {
        return n;
    }
    if t.op == O_UREM {
        let x = umax_of(b, t.a, ptr, depth - 1);
        let y = umax_of(b, t.b, ptr, depth - 1);
        return if y != 0 && y - 1 < x {
            y - 1
        } else {
            x
        };
    }
    return all;
}

pub(module) const fn ret_part(b: &Body, ptr: u32, j: u32, pv: Value) (u32, u32, Value, u64) {
    let none = (NONE, 0u32, VNONE, 0u64);
    let s = b.insts[j as usize];
    if (s.aux & MEM_VOLATILE) != 0 {
        return none;
    }
    if s.op == O_STORE {
        let vt = b.type_of(s.b);
        if s.a != pv || s.c >= 16 || is_vec(vt) || vt == T_I128 || vt == T_PTR {
            return none;
        }
        return (s.c, type_bytes(vt, ptr), s.b, 0);
    }
    if s.op != O_MEMSET {
        return none;
    }
    let n = int_bits(b, s.c);
    let f = int_bits(b, s.b);
    let (base, off) = if is_op(b, s.a, O_PTRADD) && b.insts[s.a as usize].b == VNONE {
        (b.insts[s.a as usize].a, b.insts[s.a as usize].c)
    } else {
        (s.a, 0u32)
    };
    if base != pv || n.is_none() || f.is_none() || n.unwrap() == 0 || n.unwrap() > 8 || off >= 16 {
        return none;
    }
    let sz = n.unwrap() as u32;
    let bits = (f.unwrap() & 0xFF) * 0x0101010101010101;
    return (
        off,
        sz,
        VNONE,
        if sz == 8 {
            bits
        } else {
            bits & (1u64 << 8 * sz) - 1
        }
    );
}

pub(module) const fn zero_test(b: &Body, v: Value, eq: bool) Value {
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
        return VNONE;
    }
    let t = b.insts[v as usize];
    let ty = if t.op == O_ICMP {
        b.type_of(t.a)
    } else {
        T_NONE
    };
    if t.op != O_ICMP || t.aux != ast::pick(eq, C_EQ, C_NE) || !is_int(ty) || ty == T_PTR || ty == T_I128 || int_bits(
        b,
        t.b,
    ) != Some(0u64) {
        return VNONE;
    }
    return t.a;
}

pub(module) const fn low_clear(b: &Body, ptr: u32, v: Value, ne: bool, x: Value) Value {
    if x == VNONE || (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
        return VNONE;
    }
    let t = b.insts[v as usize];
    if t.op != O_ICMP || t.aux != ast::pick(ne, C_NE, C_EQ) || int_bits(b, t.b) != Some(0u64) || !is_op(b, t.a, O_AND) {
        return VNONE;
    }
    let a = b.insts[t.a as usize];
    let d = if a.a == x {
        a.b
    } else if a.b == x {
        a.a
    } else {
        VNONE
    };
    if d == VNONE || (d & (VPARAM | VFLAG)) != 0 {
        return VNONE;
    }
    let s = b.insts[d as usize];
    let ones = width_mask(b.type_of(x), ptr);
    return ast::pick(
        s.a == x && (s.op == O_ADD && int_bits(b, s.b) == Some(ones) || s.op == O_SUB && int_bits(b, s.b) == Some(1u64)),
        d,
        VNONE,
    );
}

pub(module) const fn same_test(b: &Body, x: Value, c: Value) u8 {
    if x == c {
        return 1;
    }
    if !is_op(b, x, O_ICMP) || !is_op(b, c, O_ICMP) {
        return 0;
    }
    let p = b.insts[x as usize];
    let q = b.insts[c as usize];
    if p.a != q.a || p.b != q.b {
        return 0;
    }
    return if p.aux == q.aux {
        1
    } else if p.aux == opposite(q.aux) {
        2
    } else {
        0
    };
}

pub(module) const fn thru_val(b: &Body, jb: Block, e: u32, sub: &[Value; THREAD_BLOCK_MAX as usize], v: Value) (
    Value,
    bool
) {
    if v == VNONE || (v & VFLAG) != 0 {
        return (v, true);
    }
    if (v & VPARAM) != 0 {
        let q = v & ~VPARAM;
        if q >= jb.param_start && q < jb.param_start + jb.param_len as u32 {
            return (b.edge_arg(e, q - jb.param_start), true);
        }
        return (v, true);
    }
    if v >= jb.start && v < jb.start + jb.len {
        let w = sub[(v - jb.start) as usize];
        return (w, w != VNONE);
    }
    return (v, true);
}

pub(module) const fn slice_of(b: &Body, p: Value) Value {
    let mut q = p;
    if is_op(b, q, O_PTRTOINT) {
        q = b.insts[q as usize].a;
    }
    for _ in 0..NONNULL_STEPS {
        if !is_op(b, q, O_PTRADD) {
            break;
        }
        q = b.insts[q as usize].a;
    }
    if !is_op(b, q, O_LOAD) || b.insts[q as usize].c != 0 || b.insts[q as usize].ty != T_PTR {
        return VNONE;
    }
    let s = b.insts[q as usize].a;
    let e = b.blocks[0].param_start;
    return ast::pick(
        (s & VPARAM) == 0 || s == VNONE || (s & ~VPARAM) < e || ((s & ~VPARAM) - e) as usize >= b.refs.len() || (b.refs[((s & ~VPARAM) - e) as usize] & REF_INNER) == 0,
        VNONE,
        s,
    );
}

pub(module) fn len_set(b: &Body, ptr: u32, s: Value, c: Value, holds: bool) bool {
    if !is_op(b, c, O_ICMP) {
        return false;
    }
    let k = b.insts[c as usize];
    let cc = if holds {
        k.aux
    } else {
        opposite(k.aux)
    };
    let len = |v: Value| is_op(b, v, O_LOAD) && b.insts[v as usize].a == s && b.insts[v as usize].c == ptr;
    return cc == C_ULT && len(k.b) || cc == C_UGT && len(k.a) || cc == C_NE && (len(k.a) && int_bits(b, k.b) == Some(
        0u64,
    ) || len(k.b) && int_bits(b, k.a) == Some(0u64));
}

pub(module) fn is_mult_pow2(b: &Body, v: Value, step: u64, depth: u32) bool {
    let mask = step - 1;
    if let Some(cv) = int_bits(b, v) {
        return (cv & mask) == 0;
    }
    if depth == 0 || v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_AND {
        if let Some(cv) = int_bits(b, t.b) {
            if (cv & mask) == 0 {
                return true;
            }
        }
    }
    if t.op == O_SHL {
        if let Some(sh) = int_bits(b, t.b) {
            if sh >= step.trailing_zeros() as u64 {
                return true;
            }
        }
    }
    if t.op == O_SUB && (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE {
        let r = b.insts[t.b as usize];
        if r.op == O_AND && r.a == t.a {
            if let Some(cv) = int_bits(b, r.b) {
                if cv == mask {
                    return true;
                }
            }
        }
    }
    if t.op == O_SELECT {
        return is_mult_pow2(b, t.b, step, depth - 1) && is_mult_pow2(b, t.c, step, depth - 1);
    }
    return false;
}

fn vcmp_tree_lanes(b: &Body, v: Value, depth: u32) u32 {
    if depth == 0 || v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return 0;
    }
    let t = b.insts[v as usize];
    if !is_vec(t.ty) || lane_type(t.ty) != T_I8 {
        return 0;
    }
    if t.op == O_VCMP {
        return lanes(t.ty);
    }
    if t.op == O_ADD {
        let a = vcmp_tree_lanes(b, t.a, depth - 1);
        let c = vcmp_tree_lanes(b, t.b, depth - 1);
        if a != 0 && c != 0 && a + c <= 127 {
            return a + c;
        }
    }
    return 0;
}

pub(module) fn mask_count_max(b: &Body, v: Value) Option<u64> {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return None;
    }
    let ng = b.insts[v as usize];
    if ng.op != O_NEG || ng.a == VNONE || (ng.a & (VPARAM | VFLAG)) != 0 {
        return None;
    }
    let sx = b.insts[ng.a as usize];
    if sx.op != O_SEXT || sx.a == VNONE || (sx.a & (VPARAM | VFLAG)) != 0 {
        return None;
    }
    let rd = b.insts[sx.a as usize];
    if rd.op != O_VOP || rd.ty != T_I8 || rd.aux != (core::OP_SIMD + core::SIMD_REDUCE_ADD as u32) as u16 || rd.b != 1 {
        return None;
    }
    let n = vcmp_tree_lanes(b, b.pool[rd.a as usize], 8);
    if n == 0 {
        return None;
    }
    return Some(n);
}

pub(module) const fn zero_unless_zero(b: &Body, v: Value, x: Value) bool {
    let mut u = v;
    for _ in 0..ZERO_TEST_DEPTH {
        if u == VNONE || (u & VPARAM) != 0 {
            return false;
        }
        let t = cmp_view(b, u);
        if t.op == O_ICMP {
            let k = int_bits(b, t.b);
            return t.a == x && k.is_some() && (k.unwrap() == 0 && (t.aux == C_EQ || t.aux == C_ULE) || k.unwrap() == 1 && t.aux == C_ULT);
        }
        if t.op == O_SUB && int_bits(b, t.a) == Some(0u64) {
            u = t.b;
            continue;
        }
        if t.op != O_ZEXT && t.op != O_SEXT && t.op != O_NEG {
            return false;
        }
        u = t.a;
    }
    return false;
}

pub(module) const fn cmp_view(b: &Body, v: Value) Inst {
    if (v & VFLAG) == 0 {
        return b.insts[v as usize];
    }
    let d = b.insts[(v & ~VFLAG) as usize];
    if d.op == O_SUBO && d.aux != OV_SIGNED {
        return Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: d.a, b: d.b, c: VNONE };
    }
    return Inst { op: O_UNREACHABLE, ty: T_NONE, aux: 0, a: VNONE, b: VNONE, c: VNONE };
}

pub(module) const fn wide_of(b: &Body, v: Value) Option<(u64, u64)> {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_WCONST || b.insts[v as usize].ty != T_I128 {
        return None;
    }
    let w = b.insts[v as usize].a as usize;
    return Some((b.words[w], b.words[w + 1]));
}

pub(module) fn simplify_wide(b: &mut Body, i: u32) Value {
    let mut t = b.insts[i as usize];
    let mut r: (u64, u64) = (0, 0);
    if t.op == O_ZEXT || t.op == O_SEXT {
        let x = int_bits(b, t.a);
        if x.is_none() {
            return VNONE;
        }
        let bits = type_bits(b.type_of(t.a), 8);
        let l = if t.op == O_SEXT {
            sign_extend(x.unwrap(), bits) as u64
        } else {
            x.unwrap()
        };
        r = (
            l,
            if t.op == O_SEXT && l >> 63 != 0 {
                ~0u64
            } else {
                0u64
            }
        );
    } else if t.op >= O_ADD && t.op <= O_NOT {
        let op = t.op;
        if (op == O_ADD || op == O_MUL || op == O_AND || op == O_OR || op == O_XOR) && wide_of(b, t.a).is_some() && wide_of(
            b,
            t.b,
        ).is_none() {
            let sw = t.a;
            t.a = t.b;
            t.b = sw;
            b.insts[i as usize] = t;
        }
        let x = wide_of(b, t.a);
        let y = if op == O_NEG || op == O_NOT {
            Option::<(u64, u64)>::Some((0, 0))
        } else {
            wide_of(b, t.b)
        };
        if x.is_some() && y.is_some() {
            let (xl, xh) = x.unwrap();
            let (yl, yh) = y.unwrap();
            let (trap, rl, rh) = le::int128_fold(op, xl, xh, yl, yh);
            if trap != le::FOLD_OK {
                return VNONE;
            }
            r = (rl, rh);
        } else if op == O_NEG || op == O_NOT {
            if is_op(b, t.a, op) {
                return b.insts[t.a as usize].a;
            }
            if op == O_NEG && is_op(b, t.a, O_SUB) {
                let s = b.insts[t.a as usize];
                b.insts[i as usize] = Inst { op: O_SUB, ty: T_I128, aux: 0, a: s.b, b: s.a, c: VNONE };
            }
            return VNONE;
        } else if y.is_some() {
            let (yl, yh) = y.unwrap();
            let zero = yl == 0 && yh == 0;
            let one = yl == 1 && yh == 0;
            let ones = yl == ~0u64 && yh == ~0u64;
            if zero && (op == O_ADD || op == O_SUB || op == O_OR || op == O_XOR || op == O_SHL || op == O_LSHR || op == O_ASHR) || one && (op == O_MUL || op == O_UDIV || op == O_SDIV) || ones && op == O_AND {
                return t.a;
            }
            if zero && (op == O_MUL || op == O_AND) || one && (op == O_UREM || op == O_SREM) {
                r = (0, 0);
            } else if ones && op == O_OR {
                r = (~0u64, ~0u64);
            } else if ones && op == O_MUL {
                b.insts[i as usize] = Inst { op: O_NEG, ty: T_I128, aux: 0, a: t.a, b: VNONE, c: VNONE };
                return VNONE;
            } else {
                return cancel(b, t);
            }
        } else {
            if op == O_ADD || op == O_SUB {
                if is_op(b, t.b, O_NEG) {
                    let o = ast::pick(op == O_ADD, O_SUB, O_ADD);
                    b.insts[i as usize] = Inst {
                        op: o,
                        ty: T_I128,
                        aux: 0,
                        a: t.a,
                        b: b.insts[t.b as usize].a,
                        c: VNONE,
                    };
                    return VNONE;
                }
                if op == O_ADD && is_op(b, t.a, O_NEG) {
                    b.insts[i as usize] = Inst {
                        op: O_SUB,
                        ty: T_I128,
                        aux: 0,
                        a: t.b,
                        b: b.insts[t.a as usize].a,
                        c: VNONE,
                    };
                    return VNONE;
                }
            }
            if t.a == t.b {
                if op == O_AND || op == O_OR {
                    return t.a;
                }
                if op == O_SUB || op == O_XOR {
                    r = (0, 0);
                } else {
                    return VNONE;
                }
            } else {
                return cancel(b, t);
            }
        }
    } else {
        return VNONE;
    }
    let w = b.words.len() as u32;
    b.words.push(r.0);
    b.words.push(r.1);
    b.insts[i as usize] = Inst { op: O_WCONST, ty: T_I128, aux: 0, a: w, b: 2, c: VNONE };
    return VNONE;
}

pub(module) const fn ext_from(b: &Body, v: Value, ty: u8) Value {
    if (v & (VPARAM | VFLAG)) != 0 {
        return VNONE;
    }
    let t = b.insts[v as usize];
    return ast::pick((t.op == O_ZEXT || t.op == O_SEXT) && b.type_of(t.a) == ty, t.a, VNONE);
}

// Lane access `i` of `b` (`O_VEXTRACT`, `O_VINSERT`) through the lanes it reads: a lane of a splat is its
// scalar; a lane of an insert is the inserted scalar, or the same lane of the vector inserted into; an
// insert of a vector's own lane is the vector; inserts of every lane of one vector, each into its own
// lane, are that vector (`rebuilt`); an insert into an insert of the same lane replaces it. The value it
// equals, else VNONE (and maybe `i` rewritten in place).
pub(module) fn lane_fold(pk: &Package, b: &mut Body, i: u32) Value {
    let mut t = b.insts[i as usize];
    if t.op == O_VINSERT {
        if (t.b & (VPARAM | VFLAG)) == 0 && b.insts[t.b as usize].op == O_VEXTRACT && b.insts[t.b as usize].a == t.a && b.insts[t.b as usize].aux == t.aux {
            return t.a;
        }
        let (w, mark) = rebuilt(b, i);
        if w != VNONE && !mark {
            return w;
        }
        if w != VNONE {
            b.insts[i as usize] = Inst { op: O_SECRET, ty: t.ty, aux: 0, a: w, b: VNONE, c: VNONE };
            return VNONE;
        }
        if (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_VINSERT && b.insts[t.a as usize].aux == t.aux {
            t.a = b.insts[t.a as usize].a;
            b.insts[i as usize] = t;
        }
        let n = lanes(t.ty);
        let mut set: u64 = 0;
        let mut v = i;
        for _ in 0..n.min(LANE_WALK) {
            if (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_VINSERT || b.insts[v as usize].b != t.b {
                break;
            }
            set |= 1u64 << b.insts[v as usize].aux as u64;
            v = b.insts[v as usize].a;
        }
        if n <= LANE_WALK && set == if n == 64 {
            ~0u64
        } else {
            (1u64 << n as u64) - 1
        } {
            b.insts[i as usize] = Inst { op: O_SPLAT, ty: t.ty, aux: 0, a: t.b, b: VNONE, c: VNONE };
            return VNONE;
        }
        let lt = lane_type(t.ty);
        let nb = type_bytes(t.ty, 8);
        if (is_int(lt) || is_float(lt)) && nb % 8 == 0 && t.aux as u32 < n {
            let mut x: [u64; 8] = [0; 8];
            if vec_words(b, t.a, t.ty, &mut x) {
                let cv_opt = if is_int(lt) {
                    int_bits(b, t.b)
                } else {
                    float_const(b, t.b)
                };
                if let Some(cv) = cv_opt {
                    let bits = 8 * type_bytes(lt, 8);
                    let m = if bits == 64 {
                        ~0u64
                    } else {
                        (1u64 << bits as u64) - 1
                    };
                    let lpw = 64 / bits;
                    let q = (t.aux as u32 / lpw) as usize;
                    let sh = (t.aux as u32 % lpw * bits) as u64;
                    x[q] = x[q] & ~(m << sh) | (cv & m) << sh;
                    let at = b.words.len() as u32;
                    for qi in 0..nb as usize / 8 {
                        b.words.push(x[qi]);
                    }
                    b.insts[i as usize] = Inst { op: O_WCONST, ty: t.ty, aux: 0, a: at, b: nb / 8, c: VNONE };
                    return VNONE;
                }
            }
        }
        // Full lane-extract rebuild from 1 or 2 vectors of the same type (`zip`/`uzp`/`trn`/slide/rotate):
        // rewrite to `O_VZIPLO`/`O_VZIPHI` or `O_VOP(SIMD_SWIZZLE/SIMD_SHUFFLE)` to stay in SIMD registers.
        if n >= 2 && n <= 16 && (nb == 8 || nb == 16) {
            let all_m = (1u64 << n as u64) - 1;
            let mut got: u64 = 0;
            let mut w0 = VNONE;
            let mut w1 = VNONE;
            let mut idx: [u32; 16] = [0; 16];
            let mut ok = true;
            let mut cur_v = i;
            for _ in 0..LANE_WALK {
                if got == all_m || (cur_v & (VPARAM | VFLAG)) != 0 || b.insts[cur_v as usize].op != O_VINSERT {
                    break;
                }
                let s = b.insts[cur_v as usize];
                cur_v = s.a;
                let ln = s.aux as u32;
                if ln >= n {
                    ok = false;
                    break;
                }
                let bit = 1u64 << ln as u64;
                if (got & bit) != 0 {
                    continue;
                }
                got |= bit;
                let ex = s.b;
                if (ex & (VPARAM | VFLAG)) != 0 || b.insts[ex as usize].op != O_VEXTRACT {
                    ok = false;
                    break;
                }
                let e = b.insts[ex as usize];
                if b.type_of(e.a) != t.ty || e.aux as u32 >= n {
                    ok = false;
                    break;
                }
                if w0 == VNONE || e.a == w0 {
                    w0 = e.a;
                    idx[ln as usize] = e.aux;
                } else if w1 == VNONE || e.a == w1 {
                    w1 = e.a;
                    idx[ln as usize] = n + e.aux as u32;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok && got == all_m && w0 != VNONE {
                if w1 == VNONE {
                    if pk.vops == VOPS_ALL {
                        let l0 = idx[0];
                        let mut is_rot = l0 > 0 && l0 < n;
                        let eb = type_bytes(lt, 8);
                        let m = 8 / eb;
                        let rev = m > 1 && (l0 & m - 1) == m - 1;
                        let swap = n > m && (l0 & ~(m - 1)) == n - m;
                        let want = rev as u32 * (m - 1) | swap as u32 * (n - m);
                        let mut is_rev = (rev || swap) && l0 == want;
                        for k in 0..n {
                            is_rot = is_rot && idx[k as usize] == (l0 + k) % n;
                            is_rev = is_rev && idx[k as usize] == (k ^ l0);
                        }
                        if is_rot || is_rev {
                            let ops = [w0];
                            let pa = b.pool_list(ops[0..1]);
                            let mut meta: [u32; 17] = [0; 17];
                            meta[0] = n;
                            for k in 0..n {
                                meta[1 + k as usize] = idx[k as usize];
                            }
                            let pc = b.pool_list(meta[0..1 + n as usize]);
                            let code = (core::OP_SIMD + core::SIMD_SWIZZLE as u32) as u16;
                            b.insts[i as usize] = Inst { op: O_VOP, ty: t.ty, aux: code, a: pa, b: 1, c: pc };
                            return VNONE;
                        }
                    }
                } else {
                    let half = n / 2;
                    let mut zlo = true;
                    let mut zhi = true;
                    let mut ulo = true;
                    let mut uhi = true;
                    let mut tlo = true;
                    let mut thi = true;
                    for k in 0..half {
                        zlo = zlo && idx[2 * k as usize] == k && idx[2 * k as usize + 1] == n + k;
                        zhi = zhi && idx[2 * k as usize] == half + k && idx[2 * k as usize + 1] == n + half + k;
                        ulo = ulo && idx[k as usize] == 2 * k && idx[(half + k) as usize] == n + 2 * k;
                        uhi = uhi && idx[k as usize] == 2 * k + 1 && idx[(half + k) as usize] == n + 2 * k + 1;
                        tlo = tlo && idx[2 * k as usize] == 2 * k && idx[2 * k as usize + 1] == n + 2 * k;
                        thi = thi && idx[2 * k as usize] == 2 * k + 1 && idx[2 * k as usize + 1] == n + 2 * k + 1;
                    }
                    if zlo {
                        b.insts[i as usize] = Inst { op: O_VZIPLO, ty: t.ty, aux: 0, a: w0, b: w1, c: VNONE };
                        return VNONE;
                    }
                    if zhi {
                        b.insts[i as usize] = Inst { op: O_VZIPHI, ty: t.ty, aux: 0, a: w0, b: w1, c: VNONE };
                        return VNONE;
                    }
                    let l0 = idx[0];
                    let mut is_slide = l0 > 0 && l0 < n;
                    if is_slide {
                        let split = n - l0;
                        for k in 0..split {
                            is_slide = is_slide && idx[k as usize] == l0 + k;
                        }
                        for k in split..n {
                            is_slide = is_slide && idx[k as usize] == n + (k - split);
                        }
                    }
                    if pk.vops == VOPS_ALL && (ulo || uhi || tlo || thi || is_slide) {
                        let ops = [w0, w1];
                        let pa = b.pool_list(ops[0..2]);
                        let mut meta: [u32; 17] = [0; 17];
                        meta[0] = n;
                        for k in 0..n {
                            meta[1 + k as usize] = idx[k as usize];
                        }
                        let pc = b.pool_list(meta[0..1 + n as usize]);
                        let code = (core::OP_SIMD + core::SIMD_SHUFFLE as u32) as u16;
                        b.insts[i as usize] = Inst { op: O_VOP, ty: t.ty, aux: code, a: pa, b: 2, c: pc };
                        return VNONE;
                    }
                }
            }
        }
        return VNONE;
    }
    let mut v = t.a;
    for _ in 0..LANE_WALK {
        if (v & (VPARAM | VFLAG)) != 0 {
            break;
        }
        let s = b.insts[v as usize];
        if s.op == O_SPLAT {
            return s.a;
        }
        if s.op == O_WCONST {
            let nb = type_bytes(s.ty, 8);
            let n = lanes(s.ty);
            if nb % 8 == 0 && t.aux as u32 < n {
                let bits = 8 * type_bytes(t.ty, 8);
                let lpw = 64 / bits;
                let q = (t.aux as u32 / lpw) as usize;
                let sh = (t.aux as u32 % lpw * bits) as u64;
                let m = if bits == 64 {
                    ~0u64
                } else {
                    (1u64 << bits as u64) - 1
                };
                let cv = b.words[s.a as usize + q] >> sh & m;
                if is_int(t.ty) {
                    b.insts[i as usize] = iconst(t.ty, cv);
                    return VNONE;
                }
                if t.ty == T_F32 || t.ty == T_F64 {
                    b.insts[i as usize] = Inst {
                        op: O_FCONST,
                        ty: t.ty,
                        aux: 0,
                        a: cv as u32,
                        b: (cv >> 32) as u32,
                        c: VNONE,
                    };
                    return VNONE;
                }
            }
            break;
        }
        if s.op != O_VINSERT {
            break;
        }
        if s.aux == t.aux {
            return s.b;
        }
        v = s.a;
    }
    if v != t.a {
        t.a = v;
        b.insts[i as usize] = t;
    }
    return VNONE;
}

const fn rebuilt(b: &Body, i: u32) (Value, bool) {
    let t = b.insts[i as usize];
    let n = lanes(t.ty);
    if n > LANE_WALK {
        return VNONE, false;
    }
    let all = if n == 64 {
        ~0u64
    } else {
        (1u64 << n as u64) - 1
    };
    let mut set: u64 = 0;
    let mut w = VNONE;
    let mut mark = false;
    let mut v = i;
    for _ in 0..LANE_WALK {
        if set == all || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_VINSERT {
            break;
        }
        let s = b.insts[v as usize];
        v = s.a;
        let bit = 1u64 << s.aux as u64;
        if (set & bit) != 0 {
            continue;
        }
        set |= bit;
        let mut x = s.b;
        if (x & (VPARAM | VFLAG)) != 0 {
            return VNONE, false;
        }
        if b.insts[x as usize].op == O_SECRET {
            mark = true;
            x = b.insts[x as usize].a;
            if (x & (VPARAM | VFLAG)) != 0 {
                return VNONE, false;
            }
        }
        let e = b.insts[x as usize];
        if e.op != O_VEXTRACT || e.aux != s.aux || b.type_of(e.a) != t.ty || w != VNONE && e.a != w {
            return VNONE, false;
        }
        w = e.a;
    }
    return ast::pick(set == all, w, VNONE), mark;
}

pub(module) const fn quiet(b: &Body, v0: Value) bool {
    return quiet_d(b, v0, 4);
}

const fn quiet_d(b: &Body, v0: Value, depth: u32) bool {
    if depth == 0 || (v0 & (VPARAM | VFLAG)) != 0 || v0 == VNONE {
        return false;
    }
    let t = b.insts[v0 as usize];
    if t.op == O_VEXTRACT {
        return quiet_d(b, t.a, depth - 1);
    }
    if t.op == O_SELECT || t.op == O_VSEL {
        return quiet_d(b, t.b, depth - 1) && quiet_d(b, t.c, depth - 1);
    }
    let op = t.op;
    return op >= O_FADD && op <= O_FDIV || op == O_FMA || op == O_FSQRT || op >= O_FPEXT && op <= O_FPTRUNC || op == O_SITOFP || op == O_UITOFP;
}

const LANE_WALK: u32 = 64;

pub(module) const FC_QUIET: u8 = 1;
pub(module) const FC_NUMBER: u8 = 3;

pub(module) const fn minmax_vop(t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    return t.op == O_VOP && t.b == 2 && t.c == VNONE && is_vec(t.ty) && is_float(lane_type(t.ty)) && (code == core::OP_SIMD + core::SIMD_MIN as u32 || code == core::OP_SIMD + core::SIMD_MAX as u32);
}

pub(module) const fn bits_fclass(lt: u8, x: u64) u8 {
    let (eb, mb) = ast::pick(lt == T_F64, (11u64, 52u64), (8u64, 23u64));
    if (x >> mb & (1u64 << eb) - 1) != (1u64 << eb) - 1 || (x & (1u64 << mb) - 1) == 0 {
        return FC_NUMBER;
    }
    return ast::pick((x >> mb - 1 & 1) != 0, FC_QUIET, 0u8);
}

pub(module) const fn float_splat(b: &Body, v: Value) Option<u64> {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return None;
    }
    let t = b.insts[v as usize];
    if t.op == O_SPLAT {
        return float_const(b, t.a);
    }
    if t.op != O_WCONST || !is_float(lane_type(t.ty)) {
        return float_const(b, v);
    }
    let lb = type_bits(lane_type(t.ty), 8) as u64;
    let lm = ast::pick(lb == 64, ~0u64, (1u64 << lb % 64) - 1);
    let x = b.words[t.a as usize] & lm;
    for q in 1..lanes(t.ty) as u64 {
        if (b.words[t.a as usize + (q * lb / 64) as usize] >> q * lb % 64 & lm) != x {
            return None;
        }
    }
    return Some(x);
}

pub(module) const fn float_const(b: &Body, v: Value) Option<u64> {
    if (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_FCONST {
        return None;
    }
    let t = b.insts[v as usize];
    return Some(t.b as u64 << 32 | t.a as u64);
}

pub(package) fn vec_minmaxes(b: &mut Body, max: u32, absd: u8, max_eb: u32) bool {
    let mut any = false;
    for i in 0..b.insts.len() {
        let op = b.insts[i].op;
        if op == O_VSEL && type_bytes(b.insts[i].ty, 8) <= max && (vec_minmax(b, i as u32, max_eb) || vec_absdiff(
            b,
            i as u32,
            absd,
        )) {
            any = true;
        } else if op == O_AND && is_vec(b.insts[i].ty) && type_bytes(b.insts[i].ty, 8) <= max && vec_and_minmax(
            b,
            i as u32,
            max_eb,
        ) {
            any = true;
        }
    }
    return any;
}

fn vec_and_minmax(b: &mut Body, i: u32, max_eb: u32) bool {
    let t = b.insts[i as usize];
    let lt = lane_type(t.ty);
    if !is_int(lt) || type_bytes(lt, 8) > max_eb {
        return false;
    }
    for side in 0..2u32 {
        let (mv, xv) = ast::pick(side == 0, (t.a, t.b), (t.b, t.a));
        if mv == VNONE || (mv & (VPARAM | VFLAG)) != 0 || xv == VNONE {
            continue;
        }
        let m = unflip(b, b.insts[mv as usize]);
        if m.op != O_VCMP || m.ty != t.ty {
            continue;
        }
        let gt = m.aux == C_SGT || m.aux == C_SGE;
        let lt_ = m.aux == C_SLT || m.aux == C_SLE;
        if !gt && !lt_ {
            continue;
        }
        let (same, zv) = if m.a == xv && splat_of(b, m.b) == Some(0) {
            (true, m.b)
        } else if m.b == xv && splat_of(b, m.a) == Some(0) {
            (false, m.a)
        } else {
            (false, VNONE)
        };
        if zv == VNONE {
            continue;
        }
        let max = gt == same;
        let code = (core::OP_SIMD + ast::pick(max, core::SIMD_MAX, core::SIMD_MIN) as u32) as u16 | VOP_SIGNED;
        let ops = [xv, zv];
        let at = b.pool_list(ops[0..2]);
        b.insts[i as usize] = Inst { op: O_VOP, ty: t.ty, aux: code, a: at, b: 2, c: VNONE };
        return true;
    }
    return false;
}

fn vec_absdiff(b: &mut Body, i: u32, absd: u8) bool {
    let t = b.insts[i as usize];
    let lt = lane_type(t.ty);
    if !is_int(lt) || (absd & type_bytes(lt, 8) as u8) == 0 || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
        return false;
    }
    let (m, d, e) = (unflip(b, b.insts[t.a as usize]), t.b, t.c);
    if m.op != O_VCMP || (d & (VPARAM | VFLAG)) != 0 || (e & (VPARAM | VFLAG)) != 0 || d == VNONE || e == VNONE {
        return false;
    }
    let (sd, se) = (b.insts[d as usize], b.insts[e as usize]);
    let gt = m.aux == C_SGT || m.aux == C_SGE || m.aux == C_UGT || m.aux == C_UGE;
    let lt_ = m.aux == C_SLT || m.aux == C_SLE || m.aux == C_ULT || m.aux == C_ULE;
    let (hi, lo) = ast::pick(gt, (m.a, m.b), (m.b, m.a));
    if !gt && !lt_ || sd.op != O_SUB || se.op != O_SUB || sd.ty != t.ty || se.ty != t.ty || sd.a != hi || sd.b != lo || se.a != lo || se.b != hi {
        return false;
    }
    let signed = m.aux == C_SGT || m.aux == C_SGE || m.aux == C_SLT || m.aux == C_SLE;
    let code = (core::OP_SIMD + core::SIMD_ABS_DIFF as u32) as u16 | ast::pick(signed, VOP_SIGNED, 0);
    let ops = [hi, lo];
    let at = b.pool_list(ops[0..2]);
    b.insts[i as usize] = Inst { op: O_VOP, ty: t.ty, aux: code, a: at, b: 2, c: VNONE };
    return true;
}

const fn unflip(b: &Body, m: Inst) Inst {
    if m.op != O_VCMP || m.aux < C_SLT || m.aux > C_SGE || !is_op(b, m.a, O_XOR) || !is_op(b, m.b, O_XOR) {
        return m;
    }
    let (x, y) = (b.insts[m.a as usize], b.insts[m.b as usize]);
    let vt = b.type_of(m.a);
    let sign = 1u64 << (8 * type_bytes(lane_type(vt), 8) - 1) as u64;
    if x.b != y.b || !lanes_are(b, x.b, vt, sign) {
        return m;
    }
    return Inst { op: O_VCMP, ty: m.ty, aux: m.aux - C_SLT + C_ULT, a: x.a, b: y.a, c: VNONE };
}

fn vec_minmax(b: &mut Body, i: u32, max_eb: u32) bool {
    let t = b.insts[i as usize];
    let lt = lane_type(t.ty);
    if !is_int(lt) || type_bytes(lt, 8) > max_eb || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
        return false;
    }
    let m = unflip(b, b.insts[t.a as usize]);
    let same = m.a == t.b && m.b == t.c;
    if m.op != O_VCMP || !same && !(m.a == t.c && m.b == t.b) || m.a == m.b {
        return false;
    }
    let gt = m.aux == C_SGT || m.aux == C_SGE || m.aux == C_UGT || m.aux == C_UGE;
    let lt_ = m.aux == C_SLT || m.aux == C_SLE || m.aux == C_ULT || m.aux == C_ULE;
    if !gt && !lt_ {
        return false;
    }
    let signed = m.aux == C_SGT || m.aux == C_SGE || m.aux == C_SLT || m.aux == C_SLE;
    let max = gt == same;
    let code = (core::OP_SIMD + ast::pick(max, core::SIMD_MAX, core::SIMD_MIN) as u32) as u16 | ast::pick(
        signed,
        VOP_SIGNED,
        0,
    );
    let ops = [t.b, t.c];
    let at = b.pool_list(ops[0..2]);
    b.insts[i as usize] = Inst { op: O_VOP, ty: t.ty, aux: code, a: at, b: 2, c: VNONE };
    return true;
}

// Simplifies integer SIMD instructions in place: `O_ADD`/`O_SUB` of `O_NEG`, masked `O_VSEL`
// reductions to `O_NOT`/`O_AND`/`O_OR`/`O_ADD`/`O_SUB`, `O_AND`-masked blend recovery into
// `O_VSEL`, and constant vector `O_VCMP` folding.
pub(module) fn simplify_vec(b: &mut Body, i: u32) {
    let t = b.insts[i as usize];
    let lt = lane_type(t.ty);
    let nb = type_bytes(t.ty, 8);
    if t.op == O_VSEL && nb % 8 == 0 && type_bytes(b.type_of(t.a), 8) == nb {
        let mut xm: [u64; 8] = [0; 8];
        let mut xa: [u64; 8] = [0; 8];
        let mut xb: [u64; 8] = [0; 8];
        if vec_words(b, t.a, b.type_of(t.a), &mut xm) && vec_words(b, t.b, t.ty, &mut xa) && vec_words(
            b,
            t.c,
            t.ty,
            &mut xb,
        ) {
            let at = b.words.len() as u32;
            for q in 0..nb / 8 {
                let mq = xm[q as usize];
                b.words.push(xa[q as usize] & mq | xb[q as usize] & ~mq);
            }
            b.insts[i as usize] = Inst { op: O_WCONST, ty: t.ty, aux: 0, a: at, b: nb / 8, c: VNONE };
            return;
        }
    }
    if is_float(lt) {
        if nb % 8 != 0 {
            return;
        }
        let bits = 8 * type_bytes(lt, 8);
        let m = if bits == 64 {
            ~0u64
        } else {
            (1u64 << bits as u64) - 1
        };
        let mut x: [u64; 8] = [0; 8];
        let mut y: [u64; 8] = [0; 8];
        let mut out: [u64; 8] = [0; 8];
        if (t.op == O_FNEG || t.op == O_FSQRT) && vec_words(b, t.a, t.ty, &mut x) {
            let sign = 1u64 << (bits - 1) as u64;
            for q in 0..nb / 8 {
                let mut w: u64 = 0;
                for l in 0..64 / bits {
                    let sh = (l * bits) as u64;
                    let p = x[q as usize] >> sh & m;
                    let v = if t.op == O_FNEG {
                        p ^ sign
                    } else {
                        let r = le::float_op(O_FSQRT, lt, p, 0);
                        if is_nan(lt, r) {
                            return;
                        }
                        r
                    };
                    w |= (v & m) << sh;
                }
                out[q as usize] = w;
            }
            let at = b.words.len() as u32;
            for q in 0..nb / 8 {
                b.words.push(out[q as usize]);
            }
            b.insts[i as usize] = Inst { op: O_WCONST, ty: t.ty, aux: 0, a: at, b: nb / 8, c: VNONE };
            return;
        }
        if t.op >= O_FADD && t.op <= O_FDIV && vec_words(b, t.a, t.ty, &mut x) && vec_words(b, t.b, t.ty, &mut y) {
            for q in 0..nb / 8 {
                let mut w: u64 = 0;
                for l in 0..64 / bits {
                    let sh = (l * bits) as u64;
                    let (p, r) = (x[q as usize] >> sh & m, y[q as usize] >> sh & m);
                    let v = le::float_op(t.op, lt, p, r);
                    if is_nan(lt, v) {
                        return;
                    }
                    w |= (v & m) << sh;
                }
                out[q as usize] = w;
            }
            let at = b.words.len() as u32;
            for q in 0..nb / 8 {
                b.words.push(out[q as usize]);
            }
            b.insts[i as usize] = Inst { op: O_WCONST, ty: t.ty, aux: 0, a: at, b: nb / 8, c: VNONE };
        }
        return;
    }
    if !is_int(lt) {
        return;
    }
    if (t.op == O_ADD || t.op == O_SUB) && is_op(b, t.b, O_NEG) {
        let o = ast::pick(t.op == O_ADD, O_SUB, O_ADD);
        b.insts[i as usize] = Inst { op: o, ty: t.ty, aux: 0, a: t.a, b: b.insts[t.b as usize].a, c: VNONE };
        return;
    }
    if t.op == O_ADD && is_op(b, t.a, O_NEG) {
        b.insts[i as usize] = Inst { op: O_SUB, ty: t.ty, aux: 0, a: t.b, b: b.insts[t.a as usize].a, c: VNONE };
        return;
    }
    let mut x: [u64; 8] = [0; 8];
    let mut y: [u64; 8] = [0; 8];
    if t.op == O_VSEL && is_int(lt) && b.type_of(t.a) == t.ty && lane_mask(b, t.a, 4) {
        let bits = 8 * type_bytes(lt, 8);
        let lm = if bits == 64 {
            ~0u64
        } else {
            (1u64 << bits as u64) - 1
        };
        let kb = splat_of(b, t.b);
        let kc = splat_of(b, t.c);
        if kb == Some(0) && kc == Some(lm) {
            b.insts[i as usize] = Inst { op: O_NOT, ty: t.ty, aux: 0, a: t.a, b: VNONE, c: VNONE };
            return;
        }
        if kc == Some(0) {
            b.insts[i as usize] = Inst { op: O_AND, ty: t.ty, aux: 0, a: t.a, b: t.b, c: VNONE };
            return;
        }
        if kb == Some(lm) {
            b.insts[i as usize] = Inst { op: O_OR, ty: t.ty, aux: 0, a: t.a, b: t.c, c: VNONE };
            return;
        }
        if kb.is_some() && kc.is_some() {
            let d = kb.unwrap().wrapping_sub(kc.unwrap()) & lm;
            if d == lm {
                b.insts[i as usize] = Inst { op: O_ADD, ty: t.ty, aux: 0, a: t.a, b: t.c, c: VNONE };
                return;
            }
            if d == 1 {
                b.insts[i as usize] = Inst { op: O_SUB, ty: t.ty, aux: 0, a: t.c, b: t.a, c: VNONE };
                return;
            }
        }
        if is_op(b, t.b, O_ADD) || is_op(b, t.b, O_SUB) {
            let w = b.insts[t.b as usize];
            let kv = if w.a == t.c {
                w.b
            } else if w.op == O_ADD && w.b == t.c {
                w.a
            } else {
                VNONE
            };
            let k = splat_of(b, kv);
            if k == Some(1) || k == Some(lm) {
                let is_add = w.op == O_ADD == (k == Some(lm));
                b.insts[i as usize] = Inst {
                    op: ast::pick(is_add, O_ADD, O_SUB),
                    ty: t.ty,
                    aux: 0,
                    a: t.c,
                    b: t.a,
                    c: VNONE,
                };
                return;
            }
        }
        if is_op(b, t.c, O_ADD) || is_op(b, t.c, O_SUB) {
            let w = b.insts[t.c as usize];
            let kv = if w.a == t.b {
                w.b
            } else if w.op == O_ADD && w.b == t.b {
                w.a
            } else {
                VNONE
            };
            let k = splat_of(b, kv);
            if k == Some(1) || k == Some(lm) {
                let is_add = w.op == O_ADD == (k == Some(1));
                b.insts[i as usize] = Inst {
                    op: ast::pick(is_add, O_ADD, O_SUB),
                    ty: t.ty,
                    aux: 0,
                    a: t.c,
                    b: t.a,
                    c: VNONE,
                };
                return;
            }
        }
    }
    if t.op == O_ADD || t.op == O_SUB {
        let n_sides = ast::pick(t.op == O_ADD, 2usize, 1usize);
        let sides: [(Value, Value); 2] = [(t.b, t.a), (t.a, t.b)];
        for q in 0..n_sides {
            let (s, o) = sides[q];
            if is_op(b, s, O_AND) {
                let m = b.insts[s as usize];
                let mk = if lanes_are(b, m.b, t.ty, 1) {
                    m.a
                } else if lanes_are(b, m.a, t.ty, 1) {
                    m.b
                } else {
                    VNONE
                };
                if mk != VNONE && b.type_of(mk) == t.ty && lane_mask(b, mk, 4) {
                    b.insts[i as usize] = Inst {
                        op: ast::pick(t.op == O_ADD, O_SUB, O_ADD),
                        ty: t.ty,
                        aux: 0,
                        a: o,
                        b: mk,
                        c: VNONE,
                    };
                    return;
                }
            }
        }
    }
    if (t.op == O_OR || t.op == O_XOR) && is_op(b, t.a, O_AND) && is_op(b, t.b, O_AND) {
        let bits = 8 * type_bytes(lt, 8);
        let lm = if bits == 64 {
            ~0u64
        } else {
            (1u64 << bits as u64) - 1
        };
        let ta = b.insts[t.a as usize];
        let tb = b.insts[t.b as usize];
        let ap: [(Value, Value); 2] = [(ta.a, ta.b), (ta.b, ta.a)];
        let bp: [(Value, Value); 2] = [(tb.a, tb.b), (tb.b, tb.a)];
        for ai in 0..2usize {
            let (ma, xa) = ap[ai];
            for bi in 0..2usize {
                let (mb, xb) = bp[bi];
                let mut m_hit = VNONE;
                let mut x_hit = VNONE;
                let mut y_hit = VNONE;
                if is_op(b, mb, O_NOT) && b.insts[mb as usize].a == ma || is_op(b, mb, O_XOR) && (b.insts[mb as usize].a == ma && lanes_are(
                    b,
                    b.insts[mb as usize].b,
                    t.ty,
                    lm,
                ) || b.insts[mb as usize].b == ma && lanes_are(b, b.insts[mb as usize].a, t.ty, lm)) {
                    m_hit = ma;
                    x_hit = xa;
                    y_hit = xb;
                } else if is_op(b, ma, O_NOT) && b.insts[ma as usize].a == mb || is_op(b, ma, O_XOR) && (b.insts[ma as usize].a == mb && lanes_are(
                    b,
                    b.insts[ma as usize].b,
                    t.ty,
                    lm,
                ) || b.insts[ma as usize].b == mb && lanes_are(b, b.insts[ma as usize].a, t.ty, lm)) {
                    m_hit = mb;
                    x_hit = xb;
                    y_hit = xa;
                }
                if m_hit != VNONE && b.type_of(m_hit) == t.ty && lane_mask(b, m_hit, 4) {
                    b.insts[i as usize] = Inst { op: O_VSEL, ty: t.ty, aux: 0, a: m_hit, b: x_hit, c: y_hit };
                    return;
                }
            }
        }
    }
    if t.op == O_VCMP && nb % 8 == 0 && b.type_of(t.a) == b.type_of(t.b) && type_bytes(b.type_of(t.a), 8) == nb {
        let aty = b.type_of(t.a);
        let alt = lane_type(aty);
        if (aty == t.ty || is_float(alt)) && vec_words(b, t.a, aty, &mut x) && vec_words(b, t.b, aty, &mut y) {
            let at = b.words.len() as u32;
            let bits = 8 * type_bytes(lt, 8);
            let m = if bits == 64 {
                ~0u64
            } else {
                (1u64 << bits as u64) - 1
            };
            let fl = is_float(alt);
            for q in 0..nb / 8 {
                let mut w: u64 = 0;
                for l in 0..64 / bits {
                    let sh = (l * bits) as u64;
                    let (p, r) = (x[q as usize] >> sh & m, y[q as usize] >> sh & m);
                    let hit = if fl {
                        le::fcmp_bits(t.aux, alt, p, r)
                    } else {
                        le::icmp(t.aux, lt, 8, p, r)
                    };
                    if hit {
                        w |= m << sh;
                    }
                }
                b.words.push(w);
            }
            b.insts[i as usize] = Inst { op: O_WCONST, ty: t.ty, aux: 0, a: at, b: nb / 8, c: VNONE };
            return;
        }
    }
    if (t.op == O_NEG || t.op == O_NOT) && nb % 8 == 0 && vec_words(b, t.a, t.ty, &mut x) {
        let at = b.words.len() as u32;
        let bits = 8 * type_bytes(lt, 8);
        let m = if bits == 64 {
            ~0u64
        } else {
            (1u64 << bits as u64) - 1
        };
        for q in 0..nb / 8 {
            if t.op == O_NOT {
                b.words.push(~x[q as usize]);
            } else {
                let mut w: u64 = 0;
                for l in 0..64 / bits {
                    let sh = (l * bits) as u64;
                    let p = x[q as usize] >> sh & m;
                    w |= (p.wrapping_neg() & m) << sh;
                }
                b.words.push(w);
            }
        }
        b.insts[i as usize] = Inst { op: O_WCONST, ty: t.ty, aux: 0, a: at, b: nb / 8, c: VNONE };
        return;
    }
    let lanewise = t.op == O_ADD || t.op == O_SUB || t.op == O_MUL || t.op == O_AND || t.op == O_OR || t.op == O_XOR;
    if lanewise && nb % 8 == 0 && vec_words(b, t.a, t.ty, &mut x) && vec_words(b, t.b, t.ty, &mut y) {
        let at = b.words.len() as u32;
        let bits = 8 * type_bytes(lt, 8);
        let m = if bits == 64 {
            ~0u64
        } else {
            (1u64 << bits as u64) - 1
        };
        for q in 0..nb / 8 {
            let mut w: u64 = 0;
            for l in 0..64 / bits {
                let sh = (l * bits) as u64;
                let (p, r) = (x[q as usize] >> sh & m, y[q as usize] >> sh & m);
                let v = if t.op == O_ADD {
                    p.wrapping_add(r)
                } else if t.op == O_SUB {
                    p.wrapping_sub(r)
                } else if t.op == O_MUL {
                    p.wrapping_mul(r)
                } else if t.op == O_AND {
                    p & r
                } else if t.op == O_OR {
                    p | r
                } else {
                    p ^ r
                };
                w |= (v & m) << sh;
            }
            b.words.push(w);
        }
        b.insts[i as usize] = Inst { op: O_WCONST, ty: t.ty, aux: 0, a: at, b: nb / 8, c: VNONE };
    }
}

pub(module) const fn lanes_are(b: &Body, v: Value, vt: u8, k: u64) bool {
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
        return false;
    }
    let t = b.insts[v as usize];
    let bits = 8 * type_bytes(lane_type(vt), 8);
    if t.op == O_SPLAT {
        let c = int_bits(b, t.a);
        return c.is_some() && trunc_bits(c.unwrap(), bits) == k;
    }
    let mut w: [u64; 8] = [0; 8];
    if type_bytes(vt, 8) % 8 != 0 || !vec_words(b, v, vt, &mut w) {
        return false;
    }
    let mut e: u64 = 0;
    for l in 0..64 / bits {
        e |= k << (l * bits) as u64;
    }
    for q in 0..type_bytes(vt, 8) / 8 {
        if w[q as usize] != e {
            return false;
        }
    }
    return true;
}

pub(module) const MARK_DEPTH: u32 = 6;

pub(module) fn marked(b: &Body, v: Value, depth: u32) bool {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_SECRET {
        return true;
    }
    let f = OPS[t.op as usize].form;
    if depth == 0 || t.op == O_PUBLIC || f < F_UN || f > F_TRI {
        return false;
    }
    return marked(b, t.a, depth - 1) || f != F_UN && marked(b, t.b, depth - 1) || f == F_TRI && marked(
        b,
        t.c,
        depth - 1,
    );
}

pub(module) const fn extension(b: &Body, v: Value) Inst {
    if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && (b.insts[v as usize].op == O_ZEXT || b.insts[v as usize].op == O_SEXT) && (b.insts[v as usize].a & VFLAG) == 0 {
        return b.insts[v as usize];
    }
    return iconst(T_I32, 0);
}

// Local algebraic simplifier and constant folder for a single pure instruction `i`.
// Collapses redundant `O_SECRET` barriers on already-marked values, dispatches `T_I128` and SIMD
// vectors to dedicated helpers, folds `O_SELECT`, `O_PTRADD` (preserving `PTR_INBOUNDS` and
// `PTR_NONNULL` soundness), `O_ICMP`, float/cast ops, and scalar integer identities.
// Returns a replacement `Value` when `i` simplifies to an existing value (`VNONE` if mutated in place).
