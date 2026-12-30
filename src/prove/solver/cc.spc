// Prover congruence closure, array select, and Nelson-Oppen model agreement.
import prove::solver::core as *;
import ast::ast as *;
import prove::terms as *;
import prove::kernel as *;
import prove::blast as *;
import prove::sat as *;
import std::simd;

extend Solver {
    // Nelson-Oppen model agreement check: joins integer classes sharing a Simplex model value and closes
    // under congruence; returns true when no disequality, constant, literal, or select-fold conflict arises.
    pub(module) fn agreed(self: &mut Self, tm: &Terms, st: &Stated) bool {
        let n = self.cc_term.len();
        vec_simd_fill_bool(&mut self.ag_has, n, false);
        vec_simd_fill_bool(&mut self.ag_held, n, false);
        vec_simd_fill_num_zero(&mut self.ag_val, n);
        vec_simd_fill_u32(&mut self.ag_size, n, 1);
        vec_simd_iota_u32(&mut self.jroot, n);
        let mut ok = self.spend(n as u32);
        let ctp = self.cc_term.as_ptr();
        let rp = self.rep.as_ptr();
        let ahas = self.ag_has.as_mut_ptr();
        // Phase 1: propagate Simplex integer assignments and constants onto each CC class representative.
        let aval = self.ag_val.as_mut_ptr();
        let aheld = self.ag_held.as_mut_ptr();
        for i in 0..n {
            if !ok {
                break;
            }
            let t = unsafe ctp[i];
            let x = tm.ref_at(t);
            let r = (unsafe rp[i]) as usize;
            let (op, xa) = (x.op, x.a);
            let v = if op == T_BOOL || op == T_INT {
                Some(tm.num(x))
            } else if tm.is_int(t) {
                self.model_value(tm, t)
            } else {
                Option::<Num>::None
            };
            if let Some(v) = v {
                ok = !unsafe ahas[r] || unsafe aval[r] == v;
                unsafe ahas[r] = true;
                unsafe aval[r] = v;
            }
            let mut base = NONE;
            if op == T_AGG || op == T_UPD {
                unsafe aheld[r] = true;
            } else if op == T_SEL {
                base = xa;
            } else if op == T_CALL {
                let kix = x.k_ix;
                if unlikely(kix == tm.seq_viewa_kix) {
                    unsafe aheld[r] = true;
                } else if unlikely(kix == tm.seq_len_kix || kix == tm.seq_at_kix) {
                    base = tm.args[xa as usize];
                }
            }
            if base != NONE {
                if let Some(b) = self.cc_ix.get(&base) {
                    unsafe aheld[rp[(*b) as usize] as usize] = true;
                }
            }
        }
        self.ag_byv.clear();
        // Phase 2: merge distinct integer classes that evaluate to the same LP model value.
        vec_simd_fill_u32(&mut self.ag_next, n, NONE);
        let anext = self.ag_next.as_mut_ptr();
        for i in 0..n {
            if !ok {
                break;
            }
            if (unsafe rp[i]) as usize != i || !unsafe ahas[i] || !tm.is_int(unsafe ctp[i]) {
                continue;
            }
            let h = (unsafe aval[i]).hash_mix(0);
            let (head, added) = self.ag_byv.get_or_insert(h, i as u32);
            if !added {
                let mut cur = head;
                let mut found = false;
                for _s in 0..n {
                    if cur == NONE {
                        break;
                    }
                    if unsafe aval[cur as usize] == unsafe aval[i] {
                        ok = self.join(cur, i as u32);
                        found = true;
                        break;
                    }
                    cur = unsafe anext[cur as usize];
                }
                if !found {
                    unsafe anext[i] = head;
                    self.ag_byv.insert(h, i as u32);
                }
            }
        }
        let osp = self.ostart.as_ptr();
        let olp = self.olist.as_ptr();
        // Phase 3: close merged classes under function congruence (`ag_sig`) until fixpoint.
        let csb = self.cc_sig_base.as_ptr();
        let csc = self.cc_sig_comm.as_ptr();
        for _round in 0..n + 1 {
            if !ok || !self.spend((n / 2) as u32) {
                ok = false;
                break;
            }
            self.ag_sig.clear();
            vec_simd_fill_u32(&mut self.ag_next, n, NONE);
            let anext2 = self.ag_next.as_mut_ptr();
            let mut joined = false;
            for i in 0..n {
                if !ok {
                    break;
                }
                let s = (unsafe osp[i]) as usize;
                let end = (unsafe osp[i + 1]) as usize;
                if s == end {
                    continue;
                }
                let mut h = unsafe csb[i];
                if unsafe csc[i] != 0 {
                    let p = self.cls(unsafe olp[s]);
                    let q2 = self.cls(unsafe olp[s + 1]);
                    h = hmix(hmix(h, p.min(q2)), p.max(q2));
                } else {
                    let mut k2 = s;
                    while k2 < end {
                        h = hmix(h, self.cls(unsafe olp[k2]));
                        k2 += 1;
                    }
                }
                let (head, added) = self.ag_sig.get_or_insert(h, i as u32);
                if !added {
                    let mut cur = head;
                    let mut matched = false;
                    for _s in 0..n {
                        if cur == NONE {
                            break;
                        }
                        if self.congruent(tm, i as u32, cur) {
                            matched = true;
                            let ci = self.cls(i as u32);
                            let cj = self.cls(cur);
                            if ci != cj {
                                ok = self.join(ci, cj);
                                joined = true;
                            }
                            break;
                        }
                        cur = unsafe anext2[cur as usize];
                    }
                    if !matched {
                        unsafe anext2[i] = head;
                        self.ag_sig.insert(h, i as u32);
                    }
                }
            }
            if !joined {
                break;
            }
        }
        // Phase 4: verify no stated disequality or opposite-polarity boolean literal collapsed into one class.
        for j in 0..st.neqs.len() {
            if !ok {
                break;
            }
            let e = st.neqs[j];
            ok = self.cls(*self.cc_ix.get(&((e >> 32) as u32)).unwrap()) != self.cls(
                *self.cc_ix.get(&(e as u32)).unwrap(),
            );
        }
        if ok && st.lits.len() != 0 {
            const MULTI: u32 = NONE - 1;
            vec_simd_fill_u32(&mut self.ag_pos, n, NONE);
            vec_simd_fill_u32(&mut self.ag_neg, n, NONE);
            for i in 0..st.lits.len() {
                let l = st.lits[i];
                let u = *self.cc_ix.get(&((l >> 1) as u32)).unwrap();
                let c = self.cls(u) as usize;
                if (l & 1) != 0 {
                    let other = self.ag_neg[c];
                    if other != NONE && other != u {
                        ok = false;
                        break;
                    }
                    if self.ag_pos[c] == NONE {
                        self.ag_pos.set(c, u);
                    } else if self.ag_pos[c] != u {
                        self.ag_pos.set(c, MULTI);
                    }
                } else {
                    let other = self.ag_pos[c];
                    if other != NONE && other != u {
                        ok = false;
                        break;
                    }
                    if self.ag_neg[c] == NONE {
                        self.ag_neg.set(c, u);
                    } else if self.ag_neg[c] != u {
                        self.ag_neg.set(c, MULTI);
                    }
                }
            }
        }
        self.jroot.clear_copy();
        return ok;
    }

    pub(module) const fn join(self: &mut Self, a: u32, b: u32) bool {
        let (ra, rb) = (self.cls(a) as usize, self.cls(b) as usize);
        if ra == rb {
            return true;
        }
        if self.ag_held[ra] || self.ag_held[rb] || self.ag_has[ra] && self.ag_has[rb] && self.ag_val[ra] != self.ag_val[rb] {
            return false;
        }
        let (small, big) = if self.ag_size[ra] < self.ag_size[rb] {
            (ra, rb)
        } else {
            (rb, ra)
        };
        self.jroot.set(small, big as u32);
        self.ag_size.set(big, self.ag_size[big] + self.ag_size[small]);
        if self.ag_has[small] && !self.ag_has[big] {
            self.ag_has.set(big, true);
            self.ag_val.set(big, self.ag_val[small]);
        }
        return true;
    }

    pub(module) fn parted(self: &mut Self, tm: &Terms, a: u32, b: u32) bool {
        let va = self.model_value(tm, a);
        let vb = self.model_value(tm, b);
        return va.is_some() && vb.is_some() && va.unwrap() != vb.unwrap();
    }

    // Builds or incrementally updates congruence closure over `st` by keeping the longest matching
    // `st.src_lits` prefix (rolling back only diverged tail entries when `cc_ix` did not overflow).
    pub(module) fn cc_build(self: &mut Self, tm: &Terms, st: &Stated) bool {
        self.cc_on = true;
        let nlit_blk = st.src_lits.len().min(st.ends.len() >> 2);
        let endp = st.ends.index_range(0..nlit_blk << 2);
        let src = st.src_lits.index_range(0..nlit_blk);
        let prev_n_all = self.cc_term.len();
        let mut start_k: usize = 0;
        // Phase 1: check incremental prefix reuse against `cc_prev_lits` (SIMD compare) and roll back diverged tail.
        let mut keep = false;
        let prev_nk = self.cc_prev_lits.len();
        if self.cc_valid && self.cc_tm_ptr == st.tm_ptr && self.cc_tm_gen == st.tm_gen && prev_nk != 0 && self.cc_k_terms.len() == prev_nk {
            let max_k = prev_nk.min(nlit_blk);
            let pl = self.cc_prev_lits.as_slice();
            let mut match_k: usize = 0;
            while match_k <= max_k && max_k - match_k >= 2 {
                let v0 = simd::load::<u64, 2>(src, match_k);
                let v1 = simd::load::<u64, 2>(pl, match_k);
                if simd::reduce_or(v0 ^ v1) != 0 {
                    break;
                }
                match_k += 2;
            }
            while match_k < max_k && src[match_k] == pl[match_k] {
                match_k += 1;
            }
            if match_k == prev_nk {
                keep = true;
                start_k = match_k;
            } else if match_k > 0 && self.cc_ix.ovf_empty() {
                let keep_n = self.cc_k_terms[match_k - 1] as usize;
                let cur_n = self.cc_term.len();
                let ctp = self.cc_term.as_slice();
                for ci in keep_n..cur_n {
                    let _ = self.cc_ix.remove_fast(ctp[ci]);
                }
                self.cc_term.truncate_copy(keep_n);
                self.cc_sig_base.truncate_copy(keep_n);
                self.cc_sig_comm.truncate_copy(keep_n);
                let kn32 = keep_n as u32;
                while self.cc_consts.len() != 0 && self.cc_consts[self.cc_consts.len() - 1] >= kn32 {
                    self.cc_consts.truncate_copy(self.cc_consts.len() - 1);
                }
                while self.cc_sels.len() != 0 && self.cc_sels[self.cc_sels.len() - 1] >= kn32 {
                    self.cc_sels.truncate_copy(self.cc_sels.len() - 1);
                }
                while self.cc_apps.len() != 0 && self.cc_apps[self.cc_apps.len() - 1] >= kn32 {
                    self.cc_apps.truncate_copy(self.cc_apps.len() - 1);
                }
                while self.cc_seq_at.len() != 0 && self.cc_seq_at[self.cc_seq_at.len() - 1] >= kn32 {
                    self.cc_seq_at.truncate_copy(self.cc_seq_at.len() - 1);
                }
                while self.cc_seq_viewa.len() != 0 && self.cc_seq_viewa[self.cc_seq_viewa.len() - 1] >= kn32 {
                    self.cc_seq_viewa.truncate_copy(self.cc_seq_viewa.len() - 1);
                }
                let nsig_old = self.cc_sig_id.len();
                while self.cc_sig_id.len() != 0 && self.cc_sig_id[self.cc_sig_id.len() - 1] >= kn32 {
                    self.cc_sig_id.truncate_copy(self.cc_sig_id.len() - 1);
                    self.cc_sig_h.truncate_copy(self.cc_sig_h.len() - 1);
                }
                let nsig_keep = self.cc_sig_id.len();
                if self.sig_base_valid && self.sig.slots.len() != 0 && self.cc_sig_base_undo.len() == nsig_old {
                    let sp = self.sig.slots.as_mut_ptr();
                    let mut slen = self.sig.len;
                    {
                        let us = self.sig_undo.as_slice();
                        let mut ui = us.len();
                        while ui > 0 {
                            ui -= 1;
                            let u = us[ui];
                            let p = unsafe (sp + u.slot as usize);
                            if u.old_val == NONE {
                                unsafe (*p).stamp = 0;
                                slen -= 1;
                            } else {
                                unsafe (*p).val = u.old_val;
                            }
                        }
                    }
                    self.sig_undo.clear_copy();
                    {
                        let bus = self.cc_sig_base_undo.as_slice();
                        let mut bi = nsig_old;
                        while bi > nsig_keep {
                            bi -= 1;
                            let u = bus[bi];
                            if u.slot != NONE {
                                let p = unsafe (sp + u.slot as usize);
                                if u.old_val == NONE {
                                    unsafe (*p).stamp = 0;
                                    slen -= 1;
                                } else {
                                    unsafe (*p).val = u.old_val;
                                }
                            }
                        }
                    }
                    self.sig.len = slen;
                    self.cc_sig_base_undo.truncate_copy(nsig_keep);
                    while self.cc_init_cong.len() != 0 && (self.cc_init_cong[self.cc_init_cong.len() - 1] >> 32) as u32 >= kn32 {
                        self.cc_init_cong.truncate_copy(self.cc_init_cong.len() - 1);
                    }
                } else {
                    self.sig_base_valid = false;
                    self.cc_sig_base_undo.clear_copy();
                }
                let o_keep = self.ostart[keep_n] as usize;
                let ols0 = self.olist.as_slice();
                let uns0 = self.unext.as_slice();
                let uhs0 = self.uhead.as_mut_slice();
                let mut oj = self.olist.len();
                while oj > o_keep {
                    oj -= 1;
                    uhs0[ols0[oj] as usize] = uns0[oj];
                }
                self.uhead.truncate_copy(keep_n);
                self.unext.truncate_copy(o_keep);
                self.uval.truncate_copy(o_keep);
                self.ostart.truncate_copy(keep_n + 1);
                self.olist.truncate_copy(o_keep);
                self.cc_prev_lits.truncate_copy(match_k);
                self.cc_k_terms.truncate_copy(match_k);
                keep = true;
                start_k = match_k;
            }
        }
        // Phase 2: full reset when prefix cannot be reused, then intern new literal blocks and subterms via BFS.
        if !keep {
            self.sig_base_valid = false;
            self.cc_sig_base_undo.clear_copy();
            start_k = 0;
            self.cc_term.clear_copy();
            self.cc_consts.clear_copy();
            self.cc_sels.clear_copy();
            self.cc_apps.clear_copy();
            self.cc_seq_at.clear_copy();
            self.cc_seq_viewa.clear_copy();
            self.cc_sig_h.clear_copy();
            self.cc_sig_id.clear_copy();
            self.cc_sig_base.clear_copy();
            self.cc_sig_comm.clear_copy();
            self.cc_ix.clear();
            self.ostart.clear_copy();
            self.ostart.push(0);
            self.olist.clear_copy();
            self.uhead.clear_copy();
            self.unext.clear_copy();
            self.uval.clear_copy();
            self.cc_prev_lits.clear_copy();
            self.cc_k_terms.clear_copy();
        }
        let n0 = self.cc_term.len();
        let apps0 = self.cc_apps.len();
        if start_k < nlit_blk {
            let mut q = n0;
            let _ = self.ostart.pop();
            self.cc_ix.ensure_fast(tm.ts.len());
            let flen = self.cc_ix.fast_len();
            let fptr = self.cc_ix.fast_mut_ptr();
            let fnow = self.cc_ix.stamp_now();
            let tsp = tm.ts.as_ptr();
            let ap = tm.args.as_ptr();
            let eqp = st.eqs.as_slice();
            let neqp = st.neqs.as_slice();
            let litp = st.lits.as_slice();
            let rowp = st.rows.as_slice();
            let poolp = st.pool.as_slice();
            let eq_len = eqp.len();
            let neq_len = neqp.len();
            let lit_len = litp.len();
            let row_len = rowp.len();
            let pool_len = poolp.len();
            let (mut r0, mut e0, mut d0, mut l0) = if start_k == 0 {
                (0usize, 0usize, 0usize, 0usize)
            } else {
                let pb = start_k - 1 << 2;
                (endp[pb] as usize, endp[pb + 1] as usize, endp[pb + 2] as usize, endp[pb + 3] as usize)
            };
            for k in start_k..nlit_blk {
                let kb = k << 2;
                let (r1, e1, d1, l1) = (
                    endp[kb] as usize,
                    endp[kb + 1] as usize,
                    endp[kb + 2] as usize,
                    endp[kb + 3] as usize
                );
                self.queue.clear_copy();
                let e1c = e1.min(eq_len);
                for j in e0..e1c {
                    let eqv = eqp[j];
                    self.queue.push((eqv >> 32) as u32);
                    self.queue.push(eqv as u32);
                }
                let d1c = d1.min(neq_len);
                for j in d0..d1c {
                    let nqv = neqp[j];
                    self.queue.push((nqv >> 32) as u32);
                    self.queue.push(nqv as u32);
                }
                let l1c = l1.min(lit_len);
                for j in l0..l1c {
                    self.queue.push((litp[j] >> 1) as u32);
                }
                let r1c = r1.min(row_len);
                for r in r0..r1c {
                    let x = rowp[r];
                    let xs = x.start as usize;
                    let end = xs.wrapping_add(x.len as usize).min(pool_len);
                    for j in xs..end {
                        self.queue.push(poolp[j].atom);
                    }
                }
                r0 = r1;
                e0 = e1;
                d0 = d1;
                l0 = l1;
                let qn = self.queue.len();
                let qp = self.queue.as_slice();
                for j in 0..qn {
                    let t = qp[j];
                    let tu = t as usize;
                    if likely(tu < flen) {
                        let sl = unsafe (fptr + tu);
                        if unsafe (*sl).stamp != fnow {
                            let id = self.cc_term.len() as u32;
                            unsafe (*sl).stamp = fnow;
                            unsafe (*sl).val = id;
                            self.cc_term.push(t);
                        }
                    } else {
                        let (_, added) = self.cc_ix.get_or_insert_ovf(t, self.cc_term.len() as u32);
                        if added {
                            self.cc_term.push(t);
                        }
                    }
                }
                for _s in 0..CC_MAX + 1 {
                    if q == self.cc_term.len() || self.cc_term.len() > CC_MAX {
                        break;
                    }
                    let ci = q as u32;
                    let t = self.cc_term[q];
                    q += 1;
                    self.ostart.push(self.olist.len() as u32);
                    let tx = unsafe &tsp[t as usize];
                    let op = tx.op;
                    if op == T_INT || op == T_BOOL {
                        self.cc_consts.push(ci);
                        continue;
                    } else if op == T_SEL {
                        self.cc_sels.push(ci);
                    } else if op == T_CALL {
                        let xk = tm.num_ref(tx);
                        if unlikely(xk.is_seq_tag()) {
                            let l0 = xk.limb(0);
                            if l0 == SEQ_LEN || l0 == SEQ_AT {
                                self.cc_seq_at.push(ci);
                            } else if l0 == SEQ_VIEWA {
                                self.cc_seq_viewa.push(ci);
                            }
                        }
                    }
                    if pooled(op) {
                        for j in tx.a..tx.a + tx.b {
                            let o = unsafe ap[j as usize];
                            let ou = o as usize;
                            let cid = if likely(ou < flen) {
                                let sl = unsafe (fptr + ou);
                                if unsafe (*sl).stamp == fnow {
                                    unsafe (*sl).val
                                } else {
                                    let id = self.cc_term.len() as u32;
                                    unsafe (*sl).stamp = fnow;
                                    unsafe (*sl).val = id;
                                    self.cc_term.push(o);
                                    id
                                }
                            } else {
                                let (c, added) = self.cc_ix.get_or_insert_ovf(o, self.cc_term.len() as u32);
                                if added {
                                    self.cc_term.push(o);
                                }
                                c
                            };
                            self.olist.push(cid);
                        }
                    } else if (NO_OPND_MASK >> (op & 63) as u64 & 1u64) == 0 {
                        let o0 = tx.a;
                        let o0u = o0 as usize;
                        let cid0 = if likely(o0u < flen) {
                            let sl = unsafe (fptr + o0u);
                            if unsafe (*sl).stamp == fnow {
                                unsafe (*sl).val
                            } else {
                                let id = self.cc_term.len() as u32;
                                unsafe (*sl).stamp = fnow;
                                unsafe (*sl).val = id;
                                self.cc_term.push(o0);
                                id
                            }
                        } else {
                            let (c, added) = self.cc_ix.get_or_insert_ovf(o0, self.cc_term.len() as u32);
                            if added {
                                self.cc_term.push(o0);
                            }
                            c
                        };
                        self.olist.push(cid0);
                        if !unary_op(op) {
                            let o1 = tx.b;
                            let o1u = o1 as usize;
                            let cid1 = if likely(o1u < flen) {
                                let sl = unsafe (fptr + o1u);
                                if unsafe (*sl).stamp == fnow {
                                    unsafe (*sl).val
                                } else {
                                    let id = self.cc_term.len() as u32;
                                    unsafe (*sl).stamp = fnow;
                                    unsafe (*sl).val = id;
                                    self.cc_term.push(o1);
                                    id
                                }
                            } else {
                                let (c, added) = self.cc_ix.get_or_insert_ovf(o1, self.cc_term.len() as u32);
                                if added {
                                    self.cc_term.push(o1);
                                }
                                c
                            };
                            self.olist.push(cid1);
                        }
                    }
                }
                if unlikely(q != self.cc_term.len() || self.cc_term.len() > CC_MAX) {
                    self.cc_ix.set_len(self.cc_term.len());
                    self.cc_big = true;
                    self.cc_valid = false;
                    return false;
                }
                self.cc_k_terms.push(self.cc_term.len() as u32);
            }
            self.ostart.push(self.olist.len() as u32);
            self.cc_prev_lits.truncate_copy(start_k);
            self.cc_prev_lits.extend_from_slice(src[start_k..nlit_blk]);
        }
        let n = self.cc_term.len();
        self.cc_ix.set_len(n);
        if unlikely(!self.spend(((n + n - n0) / 2) as u32)) {
            self.cc_valid = false;
            return false;
        }
        self.cc_tm_ptr = st.tm_ptr;
        self.cc_tm_gen = st.tm_gen;
        self.cc_valid = true;
        if unlikely(self.rep.len() < n) {
            let nl = n.max(self.rep.len() * 2);
            vec_grow_zero_u32(&mut self.rep, nl);
            vec_grow_zero_u32(&mut self.next, nl);
            vec_grow_zero_u32(&mut self.size, nl);
            vec_grow_zero_u32(&mut self.ehead, nl);
        }
        let sparse_init = keep && prev_n_all <= self.rep.len() && self.edges.len() * 8 < n0;
        {
            let rp = self.rep.as_mut_slice();
            let np = self.next.as_mut_slice();
            let sp = self.size.as_mut_slice();
            let ep = self.ehead.as_mut_slice();
            let lim = rp.len().min(np.len()).min(sp.len()).min(ep.len());
            let n_lim = n.min(lim);
            if sparse_init {
                let edges_s = self.edges.as_slice();
                let en = edges_s.len();
                for ei in 0..en {
                    let e = edges_s[ei];
                    let mut m = e.u as usize;
                    if likely(m < lim) && (ep[m] != NONE || rp[m] != e.u || np[m] != e.u) {
                        for _k in 0..lim {
                            let nxt = np[m] as usize;
                            rp[m] = m as u32;
                            np[m] = m as u32;
                            sp[m] = 1;
                            ep[m] = NONE;
                            if unlikely(nxt >= lim) || ep[nxt] == NONE && rp[nxt] == nxt as u32 && np[nxt] == nxt as u32 {
                                break;
                            }
                            m = nxt;
                        }
                    }
                    m = e.v as usize;
                    if likely(m < lim) && (ep[m] != NONE || rp[m] != e.v || np[m] != e.v) {
                        for _k in 0..lim {
                            let nxt = np[m] as usize;
                            rp[m] = m as u32;
                            np[m] = m as u32;
                            sp[m] = 1;
                            ep[m] = NONE;
                            if unlikely(nxt >= lim) || ep[nxt] == NONE && rp[nxt] == nxt as u32 && np[nxt] == nxt as u32 {
                                break;
                            }
                            m = nxt;
                        }
                    }
                }
                let mut i = n0;
                while i < n_lim {
                    rp[i] = i as u32;
                    np[i] = i as u32;
                    sp[i] = 1;
                    ep[i] = NONE;
                    i += 1;
                }
            } else {
                let mut iv = Simd::<u32, 4>::from_array([0u32, 1u32, 2u32, 3u32]);
                let step4 = Simd::<u32, 4>::splat(4u32);
                let one4 = Simd::<u32, 4>::splat(1u32);
                let none4 = Simd::<u32, 4>::splat(NONE);
                let mut i: usize = 0;
                while i <= n_lim && n_lim - i >= 4 {
                    simd::store::<u32, 4>(rp, i, iv);
                    simd::store::<u32, 4>(np, i, iv);
                    simd::store::<u32, 4>(sp, i, one4);
                    simd::store::<u32, 4>(ep, i, none4);
                    iv = iv.wrapping_add(step4);
                    i += 4;
                }
                while i < n_lim {
                    rp[i] = i as u32;
                    np[i] = i as u32;
                    sp[i] = 1;
                    ep[i] = NONE;
                    i += 1;
                }
            }
        }
        if unlikely(self.seen.len() < n) {
            let nl = n.max(self.seen.len() * 2);
            vec_grow_zero_u16(&mut self.seen, nl);
            vec_grow_zero_u32(&mut self.sedge, nl);
        }
        self.cc_valid = true;
        let nsig0 = self.cc_sig_id.len();
        self.pend.clear_copy();
        // Phase 3: reset union-find forest/proof edges and precompute base signature hashes for newly interned terms.
        self.edges.clear_copy();
        self.enext.clear_copy();
        if self.memo.len() != 0 {
            self.memo.clear();
        }
        if n > n0 {
            if self.cc_sig_base.len() < n {
                self.cc_sig_base.resize_default(n);
            } else {
                self.cc_sig_base.truncate_copy(n);
            }
            if self.cc_sig_comm.len() < n {
                self.cc_sig_comm.resize_default(n);
            } else {
                self.cc_sig_comm.truncate_copy(n);
            }
            self.cc_sig_h.reserve(n - n0);
            self.cc_sig_id.reserve(n - n0);
            let sbs = self.cc_sig_base.as_mut_slice();
            let scs = self.cc_sig_comm.as_mut_slice();
            let oss = self.ostart.as_slice();
            let ols = self.olist.as_slice();
            let cts = self.cc_term.as_slice();
            for i in n0..n {
                let s = oss[i];
                let nu = oss[i + 1] - s;
                let x = tm.ref_at(cts[i]);
                if nu != 0 {
                    self.cc_apps.push(i as u32);
                }
                if nu != 0 || x.op == T_INT {
                    let op = x.op;
                    let ty = pick(exact_op(op) || op == T_INT, 0u64, x.w as u64 << 1 | x.sg as u64);
                    let mut bh = hmix(0x9E3779B97F4A7C15u64, op as u64 << 24 | ty);
                    if has_k(op) {
                        let xk = tm.num_ref(x);
                        if likely((xk.raw & 1) == 0) {
                            let v = xk.raw as i64 >> 1;
                            bh = hmix(bh, v as u64);
                            if (SIG_WIDE_K_MASK >> op as u64 & 1u64) != 0 {
                                let hi = (v >> 63) as u64;
                                bh = hmix(hmix(hmix(bh, hi), hi), hi);
                            }
                        } else {
                            bh = hmix(bh, xk.limb(0));
                            if (SIG_WIDE_K_MASK >> op as u64 & 1u64) != 0 {
                                bh = hmix(bh, xk.limb(1));
                                bh = hmix(bh, xk.limb(2));
                                bh = hmix(bh, xk.limb(3));
                            }
                        }
                    }
                    bh = hmix(bh, nu);
                    let is_comm = nu == 2 && commutes(op);
                    sbs[i] = bh;
                    scs[i] = pick(is_comm, 1u8, 0u8);
                    let mut h = bh;
                    if is_comm {
                        let p = ols[s as usize];
                        let q = ols[(s + 1) as usize];
                        h = hmix(hmix(h, p.min(q)), p.max(q));
                    } else {
                        for j in s..s + nu {
                            h = hmix(h, ols[j as usize]);
                        }
                    }
                    self.cc_sig_h.push(h);
                    self.cc_sig_id.push(i as u32);
                } else {
                    sbs[i] = 0;
                    scs[i] = 0;
                }
            }
            if !keep || n0 == 0 {
                vec_simd_fill_u32(&mut self.uhead, n, NONE);
                vec_prep_u32(&mut self.unext, self.olist.len());
                vec_prep_u32(&mut self.uval, self.olist.len());
            } else {
                vec_grow_zero_u32(&mut self.uhead, n);
                let uhp_init = self.uhead.as_mut_slice();
                let u_lim = n.min(uhp_init.len());
                let none4 = Simd::<u32, 4>::splat(NONE);
                let mut ui = n0;
                while ui <= u_lim && u_lim - ui >= 4 {
                    simd::store::<u32, 4>(uhp_init, ui, none4);
                    ui += 4;
                }
                while ui < u_lim {
                    uhp_init[ui] = NONE;
                    ui += 1;
                }
                let olen = self.olist.len();
                vec_grow_zero_u32(&mut self.unext, olen);
                vec_grow_zero_u32(&mut self.uval, olen);
            }
            let uhs = self.uhead.as_mut_slice();
            let uns = self.unext.as_mut_slice();
            let uvs = self.uval.as_mut_slice();
            let app_s = self.cc_apps.as_slice();
            let napps = app_s.len();
            for ai in apps0..napps {
                let i = app_s[ai];
                let s0 = oss[i as usize] as usize;
                let s1 = oss[i as usize + 1] as usize;
                for j in s0..s1 {
                    let o = ols[j] as usize;
                    uns[j] = uhs[o];
                    uvs[j] = i;
                    uhs[o] = j as u32;
                }
            }
        }
        let nsig = self.cc_sig_id.len();
        // Phase 4: restore or rebuild the congruence signature hash table (`self.sig`) using `sig_undo`.
        let mut sig_from: usize = 0;
        let mut reuse_sig = keep && self.sig_base_valid && self.sig.slots.len() != 0 && self.cc_sig_base_undo.len() == nsig0;
        if reuse_sig {
            let cap0 = self.sig.slots.len();
            let sp = self.sig.slots.as_mut_ptr();
            let mut slen = self.sig.len;
            {
                let us = self.sig_undo.as_slice();
                let mut ui = us.len();
                while ui > 0 {
                    ui -= 1;
                    let u = us[ui];
                    let p = unsafe (sp + u.slot as usize);
                    if u.old_val == NONE {
                        unsafe (*p).stamp = 0;
                        slen -= 1;
                    } else {
                        unsafe (*p).val = u.old_val;
                    }
                }
            }
            self.sig.len = slen;
            self.sig_undo.clear_copy();
            self.sig.reserve(n);
            if self.sig.slots.len() != cap0 {
                reuse_sig = false;
            } else {
                let ics = self.cc_init_cong.as_slice();
                for ic in 0..ics.len() {
                    let e = ics[ic];
                    self.pend.push(Edge { u: (e >> 32) as u32, v: e as u32, p: NONE, q: NONE, kind: E_CONG });
                }
                sig_from = nsig0;
            }
        }
        if !reuse_sig {
            self.sig.clear();
            self.sig.reserve(n);
            self.sig_undo.clear_copy();
            self.cc_sig_base_undo.clear_copy();
            self.cc_init_cong.clear_copy();
            self.sig_base_valid = true;
            sig_from = 0;
        }
        if sig_from < nsig {
            let shp = self.cc_sig_h.as_ptr();
            let sip = self.cc_sig_id.as_ptr();
            let sig_cap = self.sig.slots.len();
            let sig_mask = sig_cap - 1;
            let sig_now = self.sig.now;
            let sig_sp = self.sig.slots.as_mut_ptr();
            let mut sig_len = self.sig.len;
            self.cc_sig_base_undo.reserve(nsig - sig_from);
            for si in sig_from..nsig {
                let h = unsafe shp[si];
                let id = unsafe sip[si];
                let mut slot = HashU64U32::slot_of(h, sig_mask);
                for _ in 0..sig_cap {
                    let p = unsafe (sig_sp + slot);
                    if unsafe (*p).stamp != sig_now {
                        unsafe (*p).stamp = sig_now;
                        unsafe (*p).key = h;
                        unsafe (*p).val = id;
                        sig_len += 1;
                        self.cc_sig_base_undo.push(SigUndo { slot: slot as u32, old_val: NONE });
                        break;
                    }
                    if unsafe (*p).key == h {
                        let hit = unsafe (*p).val;
                        if self.congruent(tm, id, hit) {
                            self.cc_init_cong.push(id as u64 << 32 | hit as u64);
                            self.pend.push(Edge { u: id, v: hit, p: NONE, q: NONE, kind: E_CONG });
                            self.cc_sig_base_undo.push(SigUndo { slot: NONE, old_val: NONE });
                        } else {
                            unsafe (*p).val = id;
                            self.cc_sig_base_undo.push(SigUndo { slot: slot as u32, old_val: hit });
                        }
                        break;
                    }
                    slot = slot + 1 & sig_mask;
                }
            }
            self.sig.len = sig_len;
        }
        return true;
    }

    @always_inline
    const fn cls(self: &Self, o: u32) u32 {
        let mut c = self.rep[o as usize];
        let js = self.jroot.as_slice();
        let jlen = js.len();
        if jlen == 0 {
            return c;
        }
        for _k in 0..jlen {
            let p = js[c as usize];
            if p == c {
                break;
            }
            c = p;
        }
        return c;
    }

    const fn congruent(self: &Self, tm: &Terms, u: u32, v: u32) bool {
        let x = tm.ref_at(self.cc_term[u as usize]);
        let y = tm.ref_at(self.cc_term[v as usize]);
        let nu = self.ostart[u as usize + 1] - self.ostart[u as usize];
        let nv = self.ostart[v as usize + 1] - self.ostart[v as usize];
        if !same_op(tm, x, y) || nu != nv || nu == 0 && x.op != T_INT {
            return false;
        }
        return nu == 0 || self.paired(u, v, false) || nu == 2 && commutes(x.op) && self.paired(u, v, true);
    }

    const fn paired(self: &Self, u: u32, v: u32, swap: bool) bool {
        let su = self.ostart[u as usize] as usize;
        let sv = self.ostart[v as usize] as usize;
        let nu = self.ostart[u as usize + 1] as usize - su;
        let olp = self.olist.as_slice();
        if !swap && self.jroot.len() == 0 {
            let rp = self.rep.as_slice();
            for j in 0..nu {
                if rp[olp[su + j] as usize] != rp[olp[sv + j] as usize] {
                    return false;
                }
            }
            return true;
        }
        for j in 0..nu {
            let a = olp[su + j];
            let b = olp[sv + pick(swap, nu - 1 - j, j)];
            if self.cls(a) != self.cls(b) {
                return false;
            }
        }
        return true;
    }

    pub(module) fn lit_edges(self: &mut Self, tm: &Terms, st: &Stated) {
        if st.lits.len() == 0 {
            return;
        }
        let mut kc: [u32; 2] = [NONE, NONE];
        if tm.false_id != NONE {
            if let Some(p) = self.cc_ix.get(&tm.false_id) {
                kc[0] = *p;
            }
        }
        if tm.true_id != NONE {
            if let Some(p) = self.cc_ix.get(&tm.true_id) {
                kc[1] = *p;
            }
        }
        if kc[0] == NONE && kc[1] == NONE {
            return;
        }
        for j in 0..st.lits.len() {
            let l = st.lits[j];
            let c = kc[(l & 1) as usize];
            let t = (l >> 1) as u32;
            if c == NONE || !tm.is_bool(t) {
                continue;
            }
            let u = *self.cc_ix.get(&t).unwrap();
            self.pend.push(Edge { u: u, v: c, p: j as u32, q: NONE, kind: E_LIT });
        }
    }

    fn opp_row_tree(self: &mut Self, a: u32, b: u32, r: u32) u32 {
        let one = Num::one();
        let ms = self.pf.mults.len() as u32;
        self.pf.mults.push(Mult { m: one, r: RowRef { i: r, kind: RW_IN } });
        self.pf.mults.push(Mult { m: one, r: RowRef { i: NONE, kind: RW_HYP } });
        let nd = self.pf.nodes.len() as u32;
        self.pf.nodes.push(
            TreeNode { v: Num::zero(), atom: NONE, left: NONE, right: NONE, ms: ms, mn: 2, kind: N_LEAF },
        );
        self.pf.trees.push(Tree { root: nd, ha: a, hb: b, upto: 0 });
        return (self.pf.trees.len() - 1) as u32;
    }

    const fn has_cc_user(self: &Self, tm: &Terms, u: u32) bool {
        let unp = self.unext.as_slice();
        let uvp = self.uval.as_slice();
        let ctp = self.cc_term.as_slice();
        let mut ue = self.uhead[u as usize];
        while ue != NONE {
            let op = tm.ref_at(ctp[uvp[ue as usize] as usize]).op;
            if (CC_USER_MASK >> op as u64 & 1u64) != 0 {
                return true;
            }
            ue = unp[ue as usize];
        }
        return false;
    }

    pub(module) fn opp_row_edges(self: &mut Self, tm: &Terms, st: &Stated) {
        let nr = st.rows.len();
        if nr < 2 {
            return;
        }
        if self.opp_seen.len() != 0 {
            self.opp_seen.clear();
        }
        let rows = st.rows.as_slice();
        let pool = st.pool.as_slice();
        let plen = pool.len();
        let cfl = self.cc_ix.fast_len();
        let cfp = self.cc_ix.fast_mut_ptr();
        let cfn = self.cc_ix.stamp_now();
        let rp = self.rep.as_ptr();
        for r in 0..nr {
            let x = rows[r];
            if x.len != 2 || !x.k.is_zero() {
                continue;
            }
            let s = x.start as usize;
            if unlikely(s + 1 >= plen) {
                continue;
            }
            let t0 = pool[s];
            let t1 = pool[s + 1];
            let (pos, neg) = if t0.c.raw == 2u64 && t1.c.raw == 0xFFFFFFFFFFFFFFFEu64 {
                (t0.atom, t1.atom)
            } else if t0.c.raw == 0xFFFFFFFFFFFFFFFEu64 && t1.c.raw == 2u64 {
                (t1.atom, t0.atom)
            } else {
                continue;
            };
            if !tm.is_int(pos) || !tm.is_int(neg) {
                continue;
            }
            let u = if likely(pos as usize < cfl) {
                let sl = unsafe (cfp + pos as usize);
                if unsafe (*sl).stamp == cfn {
                    unsafe (*sl).val
                } else {
                    continue;
                }
            } else {
                switch self.cc_ix.get(&pos) {
                    Some(v) => *v,
                    None => {
                        continue;
                    },
                }
            };
            let v = if likely(neg as usize < cfl) {
                let sl = unsafe (cfp + neg as usize);
                if unsafe (*sl).stamp == cfn {
                    unsafe (*sl).val
                } else {
                    continue;
                }
            } else {
                switch self.cc_ix.get(&neg) {
                    Some(w) => *w,
                    None => {
                        continue;
                    },
                }
            };
            if unsafe rp[u as usize] == unsafe rp[v as usize] || !self.has_cc_user(tm, u) || !self.has_cc_user(tm, v) {
                continue;
            }
            if let Some(ro) = self.opp_seen.get(&pair(neg, pos)) {
                let t_ab = self.opp_row_tree(pos, neg, *ro);
                let t_ba = self.opp_row_tree(neg, pos, r as u32);
                self.pend.push(Edge { u: u, v: v, p: t_ab, q: t_ba, kind: E_ARITH });
            } else {
                self.opp_seen.insert(pair(pos, neg), r as u32);
            }
        }
    }

    // Fast linear bound-propagation refuter over `st.rows` (up to 6 Bellman-Ford-like passes over unit
    // and two-variable inequalities): returns a TCB-verifiable `TreeNode` index with exact Farkas
    // multipliers when `lo[u] > hi[u]`, or `NONE` to fall through to full Simplex.
    pub(module) fn bound_refute_st(self: &mut Self, tm: &Terms, st: &Stated) u32 {
        if st.rows.len() == 0 {
            return NONE;
        }
        let one = Num::one();
        let zero = Num::zero();
        self.br_ix.clear();
        self.br_ix.ensure_fast(tm.ts.len());
        let br_flen = self.br_ix.fast_len();
        let br_fptr = self.br_ix.fast_mut_ptr();
        let br_fnow = self.br_ix.stamp_now();
        self.br_atoms.clear_copy();
        self.br_ea.clear_copy();
        self.br_eb.clear_copy();
        self.br_ek.clear_copy();
        self.br_er.clear_copy();
        // Phase 1: scan `st.rows` for immediate 0-var contradictions (`0 < k`), collect 2-var difference edges,
        // and intern active atoms with type bounds.
        let nrows = st.rows.len();
        let mut has_unit = false;
        for i in 0..nrows {
            let x = st.rows[i];
            if x.len == 0 {
                if zero < x.k {
                    let rr = RowRef { i: i as u32, kind: RW_IN };
                    let ms = self.pf.mults.len() as u32;
                    self.pf.mults.push(Mult { m: one, r: rr });
                    let nd = self.pf.nodes.len() as u32;
                    self.pf.nodes.push(
                        TreeNode { v: zero, atom: NONE, left: NONE, right: NONE, ms: ms, mn: 1, kind: N_LEAF },
                    );
                    return nd;
                }
                continue;
            }
            if x.len == 1 {
                let t0 = st.pool[x.start as usize];
                if t0.c.raw == 2u64 || t0.c.raw == 0xFFFFFFFFFFFFFFFEu64 {
                    has_unit = true;
                    let tu = t0.atom as usize;
                    if likely(tu < br_flen) {
                        let sl = unsafe (br_fptr + tu);
                        if unsafe (*sl).stamp != br_fnow {
                            let id = self.br_atoms.len() as u32;
                            unsafe (*sl).stamp = br_fnow;
                            unsafe (*sl).val = id;
                            self.br_atoms.push(t0.atom);
                        }
                    } else {
                        let next_id = self.br_atoms.len() as u32;
                        let (_, ins) = self.br_ix.get_or_insert_ovf(t0.atom, next_id);
                        if ins {
                            self.br_atoms.push(t0.atom);
                        }
                    }
                }
                continue;
            }
            if x.len == 2 {
                let t0 = st.pool[x.start as usize];
                let t1 = st.pool[(x.start + 1) as usize];
                if t0.atom == t1.atom {
                    continue;
                }
                let (pa, pb) = if t0.c.raw == 2u64 && t1.c.raw == 0xFFFFFFFFFFFFFFFEu64 {
                    (t0.atom, t1.atom)
                } else if t0.c.raw == 0xFFFFFFFFFFFFFFFEu64 && t1.c.raw == 2u64 {
                    (t1.atom, t0.atom)
                } else {
                    continue;
                };
                let pau = pa as usize;
                let ua = if likely(pau < br_flen) {
                    let sl = unsafe (br_fptr + pau);
                    if unsafe (*sl).stamp == br_fnow {
                        unsafe (*sl).val
                    } else {
                        let id = self.br_atoms.len() as u32;
                        unsafe (*sl).stamp = br_fnow;
                        unsafe (*sl).val = id;
                        self.br_atoms.push(pa);
                        id
                    }
                } else {
                    let id_a = self.br_atoms.len() as u32;
                    let (u0, ins_a) = self.br_ix.get_or_insert_ovf(pa, id_a);
                    if ins_a {
                        self.br_atoms.push(pa);
                    }
                    u0
                };
                let pbu = pb as usize;
                let ub = if likely(pbu < br_flen) {
                    let sl = unsafe (br_fptr + pbu);
                    if unsafe (*sl).stamp == br_fnow {
                        unsafe (*sl).val
                    } else {
                        let id = self.br_atoms.len() as u32;
                        unsafe (*sl).stamp = br_fnow;
                        unsafe (*sl).val = id;
                        self.br_atoms.push(pb);
                        id
                    }
                } else {
                    let id_b = self.br_atoms.len() as u32;
                    let (u1, ins_b) = self.br_ix.get_or_insert_ovf(pb, id_b);
                    if ins_b {
                        self.br_atoms.push(pb);
                    }
                    u1
                };
                self.br_ea.push(ua);
                self.br_eb.push(ub);
                self.br_ek.push(x.k);
                self.br_er.push(RowRef { i: i as u32, kind: RW_IN });
            }
        }
        let na = self.br_atoms.len();
        self.br_ix.set_len(na);
        if na == 0 || !self.spend(1) {
            return NONE;
        }
        vec_simd_fill_bool(&mut self.br_has_lo, na, false);
        vec_simd_fill_bool(&mut self.br_has_hi, na, false);
        vec_simd_fill_num_zero(&mut self.br_lo, na);
        vec_simd_fill_num_zero(&mut self.br_hi, na);
        vec_simd_fill_u32(&mut self.br_lo_id, na, NONE);
        vec_simd_fill_u32(&mut self.br_hi_id, na, NONE);
        self.br_lo_d.assign_fill(na, 0);
        self.br_hi_d.assign_fill(na, 0);
        self.br_log_prev.clear_copy();
        self.br_log_r.clear_copy();
        {
            let atoms = self.br_atoms[0..na];
            let hlo = self.br_has_lo.index_range_mut(0..na);
            let hhi = self.br_has_hi.index_range_mut(0..na);
            let lo_s = self.br_lo.index_range_mut(0..na);
            let hi_s = self.br_hi.index_range_mut(0..na);
            let lo_id = self.br_lo_id.index_range_mut(0..na);
            let hi_id = self.br_hi_id.index_range_mut(0..na);
            for u in 0..na {
                let a = atoms[u];
                let (lo, hi) = tm.atom_bounds(a);
                if let Some(l) = lo {
                    hlo[u] = true;
                    lo_s[u] = l;
                    lo_id[u] = self.br_log_r.len() as u32;
                    self.br_log_prev.push(NONE);
                    self.br_log_r.push(RowRef { i: a, kind: RW_LO });
                }
                if let Some(h) = hi {
                    hhi[u] = true;
                    hi_s[u] = h;
                    hi_id[u] = self.br_log_r.len() as u32;
                    self.br_log_prev.push(NONE);
                    self.br_log_r.push(RowRef { i: a, kind: RW_HI });
                }
            }
        }
        // Phase 2: seed tight per-atom bounds from 1-variable rows (`a * x + k <= 0`).
        let mut bad = NONE;
        if has_unit {
            for i in 0..nrows {
                let x = st.rows[i];
                if x.len != 1 {
                    continue;
                }
                let t0 = st.pool[x.start as usize];
                if t0.c.raw != 0xFFFFFFFFFFFFFFFEu64 && t0.c.raw != 2u64 {
                    continue;
                }
                let u = if likely(t0.atom as usize < br_flen) {
                    let sl = unsafe (br_fptr + t0.atom as usize);
                    if unsafe (*sl).stamp == br_fnow {
                        (unsafe (*sl).val) as usize
                    } else {
                        continue;
                    }
                } else {
                    switch self.br_ix.get(&t0.atom) {
                        Some(v) => (*v) as usize,
                        None => {
                            continue;
                        },
                    }
                };
                let rr = RowRef { i: i as u32, kind: RW_IN };
                if t0.c.raw == 0xFFFFFFFFFFFFFFFEu64 {
                    if !self.br_has_lo[u] || self.br_lo[u] < x.k {
                        self.br_has_lo[u] = true;
                        self.br_lo[u] = x.k;
                        self.br_lo_id[u] = self.br_log_r.len() as u32;
                        self.br_lo_d[u] = 0;
                        self.br_log_prev.push(NONE);
                        self.br_log_r.push(rr);
                    }
                } else {
                    let vo = if likely((x.k.raw & 1) == 0 && x.k.raw != 0x8000000000000000u64) {
                        Some(Num { raw: 0u64.wrapping_sub(x.k.raw) })
                    } else {
                        ck(zero.checked_sub(&x.k))
                    };
                    if let Some(v) = vo {
                        if !self.br_has_hi[u] || v < self.br_hi[u] {
                            self.br_has_hi[u] = true;
                            self.br_hi[u] = v;
                            self.br_hi_id[u] = self.br_log_r.len() as u32;
                            self.br_hi_d[u] = 0;
                            self.br_log_prev.push(NONE);
                            self.br_log_r.push(rr);
                        }
                    }
                }
                if self.br_has_lo[u] && self.br_has_hi[u] && self.br_hi[u] < self.br_lo[u] {
                    bad = u as u32;
                    break;
                }
            }
        }
        // Phase 3: relax 2-variable bounds for up to 6 passes, tagging each tightened bound with its reason edge.
        let ne = self.br_ea.len();
        for pass in 0..6u32 {
            if bad != NONE || ne == 0 || !self.spend(1) {
                break;
            }
            let p_u8 = pass as u8;
            let next_gen = p_u8 + 1 << 4;
            let mut ch = false;
            {
                let ea = self.br_ea[0..ne];
                let eb = self.br_eb[0..ne];
                let ek = self.br_ek[0..ne];
                let er = self.br_er[0..ne];
                let hlo = self.br_has_lo.index_range_mut(0..na);
                let hhi = self.br_has_hi.index_range_mut(0..na);
                let lo_s = self.br_lo.index_range_mut(0..na);
                let hi_s = self.br_hi.index_range_mut(0..na);
                let lo_id = self.br_lo_id.index_range_mut(0..na);
                let hi_id = self.br_hi_id.index_range_mut(0..na);
                let lo_d = self.br_lo_d.index_range_mut(0..na);
                let hi_d = self.br_hi_d.index_range_mut(0..na);
                for e in 0..ne {
                    let ua = ea[e] as usize;
                    let ub = eb[e] as usize;
                    if unlikely(ua >= na || ub >= na) {
                        continue;
                    }
                    let k = ek[e];
                    let da = lo_d[ua];
                    if hlo[ua] && da >> 4 >= p_u8 && (da & 15) < 8 {
                        let la = lo_s[ua];
                        let v_opt = if likely((la.raw & 1) == 0 && (k.raw & 1) == 0) {
                            if let Some(s) = (la.raw as i64).checked_add(k.raw as i64) {
                                Some(Num { raw: s as u64 })
                            } else {
                                ck(la.checked_add(&k))
                            }
                        } else {
                            ck(la.checked_add(&k))
                        };
                        if let Some(v) = v_opt {
                            if !hlo[ub] || lo_s[ub] < v {
                                hlo[ub] = true;
                                lo_s[ub] = v;
                                let nid = self.br_log_r.len() as u32;
                                self.br_log_prev.push(lo_id[ua]);
                                self.br_log_r.push(er[e]);
                                lo_id[ub] = nid;
                                lo_d[ub] = next_gen | (da & 15) + 1;
                                ch = true;
                                if hhi[ub] && hi_s[ub] < v {
                                    bad = ub as u32;
                                    break;
                                }
                            }
                        }
                    }
                    let db = hi_d[ub];
                    if hhi[ub] && db >> 4 >= p_u8 && (db & 15) < 8 {
                        let hb = hi_s[ub];
                        let v_opt = if likely((hb.raw & 1) == 0 && (k.raw & 1) == 0) {
                            if let Some(s) = (hb.raw as i64).checked_sub(k.raw as i64) {
                                Some(Num { raw: s as u64 })
                            } else {
                                ck(hb.checked_sub(&k))
                            }
                        } else {
                            ck(hb.checked_sub(&k))
                        };
                        if let Some(v) = v_opt {
                            if !hhi[ua] || v < hi_s[ua] {
                                hhi[ua] = true;
                                hi_s[ua] = v;
                                let nid = self.br_log_r.len() as u32;
                                self.br_log_prev.push(hi_id[ub]);
                                self.br_log_r.push(er[e]);
                                hi_id[ua] = nid;
                                hi_d[ua] = next_gen | (db & 15) + 1;
                                ch = true;
                                if hlo[ua] && v < lo_s[ua] {
                                    bad = ua as u32;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            if !ch {
                break;
            }
        }
        // Phase 4: unwind the conflicting `lo[bad]` and `hi[bad]` derivation chains into a Farkas `TreeNode`.
        if bad == NONE {
            return NONE;
        }
        let u = bad as usize;
        if ck(self.br_lo[u].checked_sub(&self.br_hi[u])).is_none() {
            return NONE;
        }
        let ms = self.pf.mults.len() as u32;
        let mut cur = self.br_lo_id[u];
        for _s in 0..16 {
            if cur == NONE {
                break;
            }
            self.pf.mults.push(Mult { m: one, r: self.br_log_r[cur as usize] });
            cur = self.br_log_prev[cur as usize];
        }
        cur = self.br_hi_id[u];
        for _s in 0..16 {
            if cur == NONE {
                break;
            }
            self.pf.mults.push(Mult { m: one, r: self.br_log_r[cur as usize] });
            cur = self.br_log_prev[cur as usize];
        }
        let mn = self.pf.mults.len() as u32 - ms;
        let nd = self.pf.nodes.len() as u32;
        self.pf.nodes.push(TreeNode { v: zero, atom: NONE, left: NONE, right: NONE, ms: ms, mn: mn, kind: N_LEAF });
        return nd;
    }

    // Runs congruence closure over the pending merge queue `self.pend` (small-to-large union-find with
    // signature re-hashing and undo logging), interleaving `sel_merges` (array/seq read-over-write axioms)
    // and checking `conflict`. Returns `Some(true)` on conflict, `Some(false)` if consistent, `None` on budget abort.
    pub(module) fn cc_run(self: &mut Self, tm: &Terms, st: &Stated) Option<bool> {
        let mut q: usize = 0;
        let nc = self.cc_term.len();
        let rp = self.rep.as_mut_ptr();
        let np = self.next.as_mut_ptr();
        let sp = self.size.as_mut_ptr();
        let ehp = self.ehead.as_mut_ptr();
        let uhp = self.uhead.as_ptr();
        let unp = self.unext.as_ptr();
        let uvp = self.uval.as_ptr();
        let csb = self.cc_sig_base.as_ptr();
        let csc = self.cc_sig_comm.as_ptr();
        let osp = self.ostart.as_ptr();
        let olp = self.olist.as_ptr();
        let mut sig_cap = self.sig.slots.len();
        let mut sig_mask = sig_cap.wrapping_sub(1);
        let mut sig_now = self.sig.now;
        let mut sig_sp = self.sig.slots.as_mut_ptr();
        let mut sig_len = self.sig.len;
        // Phase 1: drain `pend` merges, re-hash affected parent signatures in `self.sig`, and queue congruences.
        let mut sig_base_valid = self.sig_base_valid;
        let sig_undo_lim = self.cc_sig_id.len() >> 1;
        for _s in 0..CC_MAX * 8 {
            if q == self.pend.len() {
                break;
            }
            let e = self.pend[q];
            q += 1;
            let ru = unsafe rp[e.u as usize];
            let rv = unsafe rp[e.v as usize];
            if ru == rv {
                continue;
            }
            if !self.spend(1) {
                self.sig.len = sig_len;
                self.sig_base_valid = sig_base_valid;
                return None;
            }
            let ei = self.edges.len() as u32;
            self.edges.push(e);
            self.enext.push(unsafe ehp[e.u as usize]);
            unsafe ehp[e.u as usize] = ei * 2;
            self.enext.push(unsafe ehp[e.v as usize]);
            unsafe ehp[e.v as usize] = ei * 2 + 1;
            let (small, big) = if unsafe sp[ru as usize] < unsafe sp[rv as usize] {
                (ru, rv)
            } else {
                (rv, ru)
            };
            let mut m = small;
            for _k in 0..nc {
                unsafe rp[m as usize] = big;
                m = unsafe np[m as usize];
                if m == small {
                    break;
                }
            }
            m = small;
            for _k in 0..nc {
                let mu = m as usize;
                let mut ue = unsafe uhp[mu];
                while ue != NONE {
                    let u = unsafe uvp[ue as usize];
                    ue = unsafe unp[ue as usize];
                    let ui = u as usize;
                    let mut h = unsafe csb[ui];
                    let s = (unsafe osp[ui]) as usize;
                    let end = (unsafe osp[ui + 1]) as usize;
                    if unsafe csc[ui] != 0 {
                        let p = unsafe rp[olp[s] as usize];
                        let q2 = unsafe rp[olp[s + 1] as usize];
                        h = hmix(hmix(h, p.min(q2)), p.max(q2));
                    } else {
                        let mut k2 = s;
                        while k2 < end {
                            h = hmix(h, unsafe rp[olp[k2] as usize]);
                            k2 += 1;
                        }
                    }
                    if unlikely(2 * (sig_len + 1) > sig_cap) {
                        self.sig.len = sig_len;
                        self.sig.reserve(sig_len + 1);
                        sig_cap = self.sig.slots.len();
                        sig_mask = sig_cap - 1;
                        sig_now = self.sig.now;
                        sig_sp = self.sig.slots.as_mut_ptr();
                        sig_base_valid = false;
                        self.sig_undo.clear_copy();
                    }
                    let mut slot = HashU64U32::slot_of(h, sig_mask);
                    for _ in 0..sig_cap {
                        let p = unsafe (sig_sp + slot);
                        if unsafe (*p).stamp != sig_now {
                            unsafe (*p).stamp = sig_now;
                            unsafe (*p).key = h;
                            unsafe (*p).val = u;
                            sig_len += 1;
                            if sig_base_valid {
                                if self.sig_undo.len() < sig_undo_lim {
                                    self.sig_undo.push(SigUndo { slot: slot as u32, old_val: NONE });
                                } else {
                                    sig_base_valid = false;
                                    self.sig_undo.clear_copy();
                                }
                            }
                            break;
                        }
                        if unsafe (*p).key == h {
                            let hit = unsafe (*p).val;
                            if hit != u && unsafe rp[hit as usize] != unsafe rp[u as usize] && self.congruent(
                                tm,
                                u,
                                hit,
                            ) {
                                self.pend.push(Edge { u: u, v: hit, p: NONE, q: NONE, kind: E_CONG });
                            } else if hit != u {
                                unsafe (*p).val = u;
                                if sig_base_valid {
                                    if self.sig_undo.len() < sig_undo_lim {
                                        self.sig_undo.push(SigUndo { slot: slot as u32, old_val: hit });
                                    } else {
                                        sig_base_valid = false;
                                        self.sig_undo.clear_copy();
                                    }
                                }
                            }
                            break;
                        }
                        slot = slot + 1 & sig_mask;
                    }
                }
                m = unsafe np[mu];
                if m == small {
                    break;
                }
            }
            let nb = unsafe np[big as usize];
            unsafe np[big as usize] = unsafe np[small as usize];
            unsafe np[small as usize] = nb;
            unsafe sp[big as usize] = unsafe sp[big as usize] + unsafe sp[small as usize];
        }
        self.sig.len = sig_len;
        self.sig_base_valid = sig_base_valid;
        if q != self.pend.len() {
            return None;
        }
        // Phase 2: trigger bounded array/sequence select-store reduction rounds, then check EUF conflicts.
        self.pend.clear_copy();
        if self.sel_round < SEL_ROUNDS && self.sel_merges(tm) {
            self.sel_round += 1;
            let r = self.cc_run(tm, st);
            self.sel_round -= 1;
            return r;
        }
        switch self.conflict(tm) {
            Some(c) => {
                if c {
                    return Some(true);
                }
            },
            None => {
                return None;
            },
        }
        return self.conflict_st(st);
    }

    fn push_want(self: &mut Self, a: u32, b: u32, via: u32) {
        if self.want.len() >= WANT_MAX {
            return;
        }
        let e = a as u64 << 32 | b as u64;
        if !self.want.contains(&e) {
            self.want.push(e);
            self.want_via.push(via);
        }
    }

    // Instantiates read-over-write and view/sequence congruence merges inside CC (`seq_at`, `seq_len`,
    // `seq_view`, and `T_SEL(T_STORE(a, i, v), j)` when `i == j` or `i != j` in the current CC state),
    // enqueuing proof-tracked merges onto `self.pend` and returning true if any new merge was added.
    fn sel_merges(self: &mut Self, tm: &Terms) bool {
        if self.cc_seq_at.len() == 0 && self.cc_seq_viewa.len() == 0 && self.cc_sels.len() == 0 {
            return false;
        }
        // Phase 1: sequence indexing/length (`SEQ_AT`/`SEQ_LEN`) reductions over `SEQ_UPD`/`SEQ_PUSH`/`SEQ_SLICE`.
        let n = self.cc_term.len();
        let mut any = false;
        for si_idx in 0..self.cc_seq_at.len() {
            let i = self.cc_seq_at[si_idx] as usize;
            let ti = self.cc_term[i];
            let is_len = seq_term(tm, ti, SEQ_LEN);
            let s = tm.args[tm.ref_at(ti).a as usize];
            let si = switch self.cc_ix.get(&s) {
                Some(v) => *v,
                None => {
                    continue;
                },
            };
            let mut m = si;
            for _k in 0..n {
                let mt = self.cc_term[m as usize];
                let mtx = tm.ref_at(mt);
                if m != si && mtx.op == T_CALL && tm.num_ref(mtx).shr72_is_one() && !seq_term(tm, mt, SEQ_AT) {
                    self.push_want(ti, mt, NONE);
                }
                if !is_len && seq_term(tm, mt, SEQ_VIEWA) {
                    let x = tm.args[mtx.a as usize];
                    let xx = tm.ref_at(x);
                    if xx.op == T_AGG || xx.op == T_UPD {
                        let w = sel_fold(tm, x, tm.args[(tm.ref_at(ti).a + 1) as usize]);
                        if w != NONE {
                            if let Some(wi) = self.cc_ix.get(&w) {
                                if self.rep[(*wi) as usize] != self.rep[i] {
                                    self.pend.push(Edge { u: i as u32, v: *wi, p: si, q: m, kind: E_SEQ });
                                    any = true;
                                    break;
                                }
                            }
                        }
                    } else if let Some(xi0) = self.cc_ix.get(&x) {
                        let xi = (*xi0) as usize;
                        let mut ue = self.uhead[xi];
                        while ue != NONE {
                            let j = self.uval[ue as usize] as usize;
                            ue = self.unext[ue as usize];
                            let t = self.cc_term[j];
                            let tx = tm.ref_at(t);
                            if tx.op == T_SEL && tx.a == x && self.rep[j] != self.rep[i] && seq_fold(tm, ti, mt, t) {
                                self.pend.push(Edge { u: i as u32, v: j as u32, p: si, q: m, kind: E_SEQ });
                                any = true;
                                break;
                            }
                        }
                    }
                }
                m = self.next[m as usize];
                if m == si {
                    break;
                }
            }
        }
        // Phase 2: index active `SEQ_VIEW` array-backed views by base array representative.
        let mut has_views = false;
        for vi_idx in 0..self.cc_seq_viewa.len() {
            let i = self.cc_seq_viewa[vi_idx] as usize;
            let ti = self.cc_term[i];
            if !has_views {
                self.sel_views.clear();
                has_views = true;
            }
            let a0 = tm.args[tm.ref_at(ti).a as usize];
            self.sel_views.insert(a0, i as u32);
            let ax = tm.ref_at(a0);
            if ax.op == T_AGG && ax.b != 0 && tm.ref_at(tm.args[ax.a as usize]).op == T_SEL {
                let base = tm.ref_at(tm.args[ax.a as usize]).a;
                let mut whole = true;
                for j in 0..ax.b {
                    let ej = tm.ref_at(tm.args[(ax.a + j) as usize]);
                    let kj = tm.ref_at(ej.b);
                    whole = whole && ej.op == T_SEL && ej.a == base && kj.op == T_INT && *tm.num_ref(kj) == wide(j);
                }
                if whole {
                    self.sel_views.insert(base, i as u32);
                }
            }
        }
        // Phase 3: apply McCarthy select-over-store (`T_SEL`/`T_STORE`) and view-bridge merges.
        for sel_idx in 0..self.cc_sels.len() {
            let i = self.cc_sels[sel_idx] as usize;
            let cti = self.cc_term[i];
            let x = tm.ref_at(cti);
            let (xa, xb) = (x.a, x.b);
            if has_views {
                if let Some(vi0) = self.sel_views.get(&xa) {
                    let vi = *vi0;
                    let mut m = vi;
                    for _k in 0..n {
                        let mt = self.cc_term[m as usize];
                        let mtx = tm.ref_at(mt);
                        let sq = mtx.op == T_VAR || mtx.op == T_CALL && tm.num_ref(mtx).shr72_is_one();
                        if m != vi && sq {
                            self.push_want(cti, mt, self.cc_term[vi as usize]);
                        }
                        m = self.next[m as usize];
                        if m == vi {
                            break;
                        }
                    }
                }
            }
            let bx = tm.ref_at(xa);
            if bx.op == T_DOWN {
                let (bxa, bxk) = (bx.a, tm.num(bx));
                if let Some(yi) = self.cc_ix.get(&bxa) {
                    let yi = *yi;
                    let mut m = yi;
                    for _k in 0..n {
                        let mt = self.cc_term[m as usize];
                        let mx = tm.ref_at(mt);
                        if mx.op == T_AGG && *tm.num_ref(mx) == bxk + Num::one() {
                            let w = sel_fold(tm, mt, xb);
                            if w != NONE {
                                if let Some(wi) = self.cc_ix.get(&w) {
                                    if self.rep[(*wi) as usize] != self.rep[i] {
                                        self.pend.push(Edge { u: i as u32, v: *wi, p: yi, q: m, kind: E_SEL });
                                        any = true;
                                        break;
                                    }
                                }
                            }
                        }
                        m = self.next[m as usize];
                        if m == yi {
                            break;
                        }
                    }
                }
            }
            let ti = switch self.cc_ix.get(&xa) {
                Some(v) => *v,
                None => {
                    continue;
                },
            };
            let mut m = ti;
            for _k in 0..n {
                let mx = tm.ref_at(self.cc_term[m as usize]);
                if mx.op == T_CALL && mx.b == 4 && tm.num_ref(mx).shr72_is_zero() && m != ti {
                    self.push_want(self.cc_term[i], self.cc_term[m as usize], NONE);
                }
                if mx.op == T_AGG || mx.op == T_UPD {
                    let w = sel_fold_read(tm, self.cc_term[m as usize], self.cc_term[i]);
                    let wi = if w != NONE {
                        switch self.cc_ix.get(&w) {
                            Some(v) => *v,
                            None => NONE,
                        }
                    } else {
                        NONE
                    };
                    if wi != NONE {
                        if self.rep[wi as usize] != self.rep[i] {
                            self.pend.push(Edge { u: i as u32, v: wi, p: ti, q: m, kind: E_SEL });
                            any = true;
                            break;
                        }
                    } else if m != ti {
                        self.push_want(self.cc_term[i], self.cc_term[m as usize], NONE);
                    }
                }
                m = self.next[m as usize];
                if m == ti {
                    break;
                }
            }
        }
        return any;
    }

    fn conflict(self: &mut Self, tm: &Terms) Option<bool> {
        let nc = self.cc_consts.len();
        if nc < 2 {
            return Some(false);
        }
        let n = self.cc_term.len();
        vec_prep_u32(&mut self.cc_tmp, n);
        let kp = self.cc_tmp.as_mut_slice();
        let rp = self.rep.as_slice();
        let ctp = self.cc_term.as_slice();
        let ccp = self.cc_consts.as_slice();
        for j in 0..nc {
            let i = ccp[j] as usize;
            kp[rp[i] as usize] = NONE;
        }
        for j in 0..nc {
            let i = ccp[j] as usize;
            let r = rp[i] as usize;
            let c = kp[r];
            if c == NONE {
                kp[r] = i as u32;
            } else {
                let x = tm.ref_at(ctp[i]);
                let cx = tm.ref_at(ctp[c as usize]);
                if cx.k_ix != x.k_ix && *tm.num_ref(cx) != *tm.num_ref(x) {
                    return self.end_with(X_CONST, c, i as u32, NONE);
                }
            }
        }
        return Some(false);
    }

    fn conflict_st(self: &mut Self, st: &Stated) Option<bool> {
        let rp = self.rep.as_ptr();
        let neqs = st.neqs.as_slice();
        for j in 0..neqs.len() {
            let e = neqs[j];
            let u = *self.cc_ix.get(&((e >> 32) as u32)).unwrap();
            let v = *self.cc_ix.get(&(e as u32)).unwrap();
            if unsafe rp[u as usize] == unsafe rp[v as usize] {
                return self.end_with(X_NEQ, u, v, j as u32);
            }
        }
        let nl = st.lits.len();
        if nl < 2 {
            return Some(false);
        }
        let nc = self.cc_term.len();
        if unlikely(self.cc_lit_stamp.len() < nc) {
            let ns = nc.max(self.cc_lit_stamp.len() * 2);
            vec_grow_zero_u16(&mut self.cc_lit_stamp, ns);
            vec_grow_zero_u32(&mut self.cc_lit_p1, ns);
            vec_grow_zero_u32(&mut self.cc_lit_p2, ns);
            vec_grow_zero_u32(&mut self.cc_lit_i1, ns);
            vec_grow_zero_u32(&mut self.cc_lit_i2, ns);
        }
        self.cc_lit_now = self.cc_lit_now.wrapping_add(1);
        if unlikely(self.cc_lit_now == 0) {
            zero_vec(&mut self.cc_lit_stamp);
            self.cc_lit_now = 1;
        }
        let now = self.cc_lit_now;
        let sts = self.cc_lit_stamp.as_mut_slice();
        let p1s = self.cc_lit_p1.as_mut_slice();
        let p2s = self.cc_lit_p2.as_mut_slice();
        let i1s = self.cc_lit_i1.as_mut_slice();
        let i2s = self.cc_lit_i2.as_mut_slice();
        let ls = st.lits.as_slice();
        let mut any_pos = false;
        for i in 0..nl {
            let a = ls[i];
            if (a & 1) == 0 {
                continue;
            }
            any_pos = true;
            let u = *self.cc_ix.get(&((a >> 1) as u32)).unwrap();
            let ru = (unsafe rp[u as usize]) as usize;
            if sts[ru] != now {
                sts[ru] = now;
                p1s[ru] = u;
                p2s[ru] = NONE;
                i1s[ru] = i as u32;
            } else if p2s[ru] == NONE && p1s[ru] != u {
                p2s[ru] = u;
                i2s[ru] = i as u32;
            }
        }
        if !any_pos {
            return Some(false);
        }
        let mut best_i: u32 = NONE;
        let mut best_u: u32 = 0;
        let mut best_v: u32 = 0;
        for j in 0..nl {
            let b = ls[j];
            if (b & 1) != 0 {
                continue;
            }
            let v = *self.cc_ix.get(&((b >> 1) as u32)).unwrap();
            let rv = (unsafe rp[v as usize]) as usize;
            if sts[rv] == now {
                let mut u = p1s[rv];
                let mut ci = i1s[rv];
                if u == v {
                    u = p2s[rv];
                    if u == NONE {
                        continue;
                    }
                    ci = i2s[rv];
                }
                if ci < best_i {
                    best_i = ci;
                    best_u = u;
                    best_v = v;
                }
            }
        }
        if best_i != NONE {
            return self.end_with(X_LITS, best_u, best_v, NONE);
        }
        return Some(false);
    }

    fn end_with(self: &mut Self, kind: u8, u: u32, v: u32, q: u32) Option<bool> {
        let f = self.explain(u, v, 0);
        if f == NONE {
            return None;
        }
        self.pf.end = kind;
        self.pf.p = f;
        self.pf.q = q;
        return Some(true);
    }

    pub(module) fn explain(self: &mut Self, u: u32, v: u32, depth: u32) u32 {
        if depth > DEPTH_MAX {
            return NONE;
        }
        let key = pair(pick(u < v, u, v), pick(u < v, v, u));
        if let Some(f) = self.memo.get(&key) {
            return *f;
        }
        self.now = self.now.wrapping_add(1);
        if unlikely(self.now == 0) {
            zero_vec(&mut self.seen);
            self.now = 1;
        }
        self.queue.clear_copy();
        self.queue.push(u);
        self.seen.set(u as usize, self.now);
        self.sedge.set(u as usize, NONE);
        let mut q: usize = 0;
        for _s in 0..self.cc_term.len() + 1 {
            if q == self.queue.len() || self.seen[v as usize] == self.now {
                break;
            }
            let x = self.queue[q];
            q += 1;
            let mut h = self.ehead[x as usize];
            for _e in 0..2 * self.edges.len() + 1 {
                if h == NONE {
                    break;
                }
                let ed = self.edges[(h / 2) as usize];
                let y = pick((h & 1) == 0, ed.v, ed.u);
                if self.seen[y as usize] != self.now {
                    self.seen.set(y as usize, self.now);
                    self.sedge.set(y as usize, h);
                    self.queue.push(y);
                }
                h = self.enext[h as usize];
            }
        }
        if self.seen[v as usize] != self.now {
            return NONE;
        }
        let path_start = self.s_exp_path.len();
        let mut x = v;
        for _s in 0..self.cc_term.len() + 1 {
            if x == u {
                break;
            }
            let h = self.sedge[x as usize];
            self.s_exp_path.push(h);
            let ed = self.edges[(h / 2) as usize];
            x = pick((h & 1) == 0, ed.u, ed.v);
        }
        let mut cur = NONE;
        let mut j = self.s_exp_path.len();
        while j > path_start {
            j -= 1;
            let h = self.s_exp_path[j];
            let g = self.edge_fact(h / 2, depth);
            if g == NONE {
                self.s_exp_path.truncate_copy(path_start);
                return NONE;
            }
            if cur == NONE {
                cur = g;
                continue;
            }
            let ed = self.edges[(h / 2) as usize];
            let far = pick((h & 1) == 0, ed.v, ed.u);
            cur = self.add_fact(
                Fact { a: self.cc_term[u as usize], b: self.cc_term[far as usize], p: cur, q: g, kind: F_TRANS },
            );
            if cur == NONE {
                self.s_exp_path.truncate_copy(path_start);
                return NONE;
            }
        }
        self.s_exp_path.truncate_copy(path_start);
        self.memo.insert(key, cur);
        return cur;
    }

    fn edge_fact(self: &mut Self, e: u32, depth: u32) u32 {
        let ed = self.edges[e as usize];
        let a = self.cc_term[ed.u as usize];
        let b = self.cc_term[ed.v as usize];
        if ed.kind == E_IN {
            return self.add_fact(Fact { a: a, b: b, p: ed.p, q: NONE, kind: F_IN });
        }
        if ed.kind == E_LIT {
            return self.add_fact(Fact { a: a, b: b, p: ed.p, q: NONE, kind: F_LIT });
        }
        if ed.kind == E_ARITH {
            return self.add_fact(Fact { a: a, b: b, p: ed.p, q: ed.q, kind: F_ARITH });
        }
        if ed.kind == E_SEL || ed.kind == E_SEQ {
            let g = if ed.p == ed.q {
                NONE
            } else {
                let f = self.explain(ed.p, ed.q, depth + 1);
                if f == NONE {
                    return NONE;
                }
                f
            };
            return self.add_fact(
                Fact { a: a, b: b, p: g, q: self.cc_term[ed.q as usize], kind: pick(ed.kind == E_SEL, F_SEL, F_SEQ) },
            );
        }
        let n = self.ostart[ed.u as usize + 1] - self.ostart[ed.u as usize];
        let swap = !self.paired(ed.u, ed.v, false);
        let args_start = self.s_exp_args.len();
        for j in 0..n {
            let x = self.olist[(self.ostart[ed.u as usize] + j) as usize];
            let y = self.olist[(self.ostart[ed.v as usize] + pick(swap, n - 1 - j, j)) as usize];
            if x == y {
                self.s_exp_args.push(NONE);
                continue;
            }
            let f = self.explain(x, y, depth + 1);
            if f == NONE {
                self.s_exp_args.truncate_copy(args_start);
                return NONE;
            }
            self.s_exp_args.push(f);
        }
        let p = self.pf.cargs.len() as u32;
        for j in args_start..args_start + n as usize {
            self.pf.cargs.push(self.s_exp_args[j]);
        }
        self.s_exp_args.truncate_copy(args_start);
        return self.add_fact(Fact { a: a, b: b, p: p, q: n, kind: F_CONG });
    }

    fn add_fact(self: &mut Self, f: Fact) u32 {
        if self.pf.facts.len() >= FACTS_MAX || !self.spend(1) {
            return NONE;
        }
        self.pf.facts.push(f);
        return (self.pf.facts.len() - 1) as u32;
    }

    pub(module) fn eq_rows(self: &mut Self, tm: &Terms) bool {
        let n = self.cc_term.len();
        if n == 0 || self.edges.len() == 0 {
            return true;
        }
        vec_simd_fill_u32(&mut self.cc_tmp, n, NONE);
        let ranow = self.ratom_now;
        let ralen = self.ratom_stamp.len();
        let rastp = self.ratom_stamp.as_ptr();
        let ctp = self.cc_term.as_ptr();
        let ts = tm.ts.as_slice();
        let rp = self.rep.as_ptr();
        let szp = self.size.as_ptr();
        let tmpp = self.cc_tmp.as_mut_ptr();
        for i in 0..n {
            let r = (unsafe rp[i]) as usize;
            if unsafe szp[r] <= 1 {
                continue;
            }
            let t = unsafe ctp[i];
            let ti = t as usize;
            let x = &ts[ti];
            if x.w == W_BOOL || x.w == 0 {
                continue;
            }
            if x.op != T_INT && !(ti < ralen && unsafe rastp[ti] == ranow) {
                continue;
            }
            let f0 = unsafe tmpp[r];
            if f0 == NONE {
                unsafe tmpp[r] = i as u32;
                continue;
            }
            let key = pair(f0, i as u32);
            if self.eqk.contains_key(&key) {
                continue;
            }
            let f = self.explain(f0, i as u32, 0);
            if f == NONE {
                return false;
            }
            self.eqk.insert(key, 1);
            self.eqf.push(f);
        }
        return true;
    }

    fn pairs_equal(
        self: &mut Self,
        tm: &Terms,
        u: u32,
        v: u32,
        swap: bool,
        use_model: bool,
        cand: &mut Vector<u64>,
        sure: &mut Vector<bool>,
    ) bool {
        cand.clear_copy();
        sure.clear_copy();
        let su = self.ostart[u as usize] as usize;
        let sv = self.ostart[v as usize] as usize;
        let n = self.ostart[u as usize + 1] as usize - su;
        for j in 0..n {
            let a = self.olist[su + j];
            let b = self.olist[sv + pick(swap, n - 1 - j, j)];
            if self.rep[a as usize] == self.rep[b as usize] {
                continue;
            }
            let fa = self.op_flags[a as usize];
            let fb = self.op_flags[b as usize];
            if (fa & fb & 1) == 0 {
                return false;
            }
            let ta = self.cc_term[a as usize];
            let tb = self.cc_term[b as usize];
            let same = ((fa & 4) == 0 || (fb & 4) == 0 || self.op_form_h[a as usize] == self.op_form_h[b as usize]) && self.same_form(
                tm,
                ta,
                tb,
            );
            if !same {
                if !use_model || (fa & fb & 2) == 0 || self.op_model_h[a as usize] != self.op_model_h[b as usize] {
                    return false;
                }
                let va = self.model_value(tm, ta);
                let vb = self.model_value(tm, tb);
                if va.is_none() || vb.is_none() || va.unwrap() != vb.unwrap() {
                    return false;
                }
            }
            cand.push(pair(pick(a < b, a, b), pick(a < b, b, a)));
            sure.push(same);
        }
        return true;
    }

    fn same_form(self: &mut Self, tm: &Terms, a: u32, b: u32) bool {
        if let Some(r) = tm.same_lin(a, b, &mut self.lin, &mut self.stack) {
            return r;
        }
        self.lin.clear_copy();
        let mut k = Num::zero();
        if !lin_form(tm, a, Num::one(), &mut k, &mut self.lin, &mut self.stack) || !lin_form(
            tm,
            b,
            wide(-1),
            &mut k,
            &mut self.lin,
            &mut self.stack,
        ) {
            return false;
        }
        return k.is_zero() && merge_terms(&mut self.lin, 0, self.lin.len()) == Some(0);
    }

    // Buckets same-op application operands by linear form or model value to suggest candidate integer
    // equalities for Nelson-Oppen theory combination without quadratic all-pairs probing.
    pub(module) fn suggest(
        self: &mut Self,
        tm: &Terms,
        st: &Stated,
        use_model: bool,
        out: &mut Vector<u64>,
        outsure: &mut Vector<bool>,
    ) bool {
        let nc = self.cc_term.len();
        let napps = self.cc_apps.len();
        if napps > APPS_MAX || napps < 2 {
            return true;
        }
        let rp = self.rep.as_ptr();
        let sap = self.cc_apps.as_ptr();
        let csb = self.cc_sig_base.as_ptr();
        let mut cap: usize = 64;
        let need_cap = napps * 2;
        while cap < need_cap {
            cap = cap << 1;
        }
        if self.s_ht.len() < cap {
            self.s_ht.assign_fill(cap, SuggestSlot { key: 0, stamp: 0, val: 0, aux: 0 });
        }
        self.s_ht_now = self.s_ht_now.wrapping_add(1);
        if self.s_ht_now == 0 {
            let htp0 = self.s_ht.as_mut_ptr();
            for z in 0..self.s_ht.len() {
                unsafe htp0[z].stamp = 0;
            }
            self.s_ht_now = 1;
        }
        let now_a = self.s_ht_now;
        if self.s_bh_slot.len() < napps {
            self.s_bh_slot.resize_default(napps);
        }
        let htp = self.s_ht.as_mut_ptr();
        let bss = self.s_bh_slot.as_mut_slice();
        // Phase 1: filter `cc_apps` to operators appearing in >= 2 distinct CC equivalence classes.
        let mask_a = cap - 1;
        let mut any_active = false;
        for x in 0..napps {
            let ui = (unsafe sap[x]) as usize;
            let bh = unsafe csb[ui];
            let r = unsafe rp[ui];
            let mut slot = bh as usize & mask_a;
            for _p in 0..cap {
                let sp = unsafe (htp + slot);
                if unsafe (*sp).stamp != now_a {
                    unsafe (*sp).stamp = now_a;
                    unsafe (*sp).key = bh;
                    unsafe (*sp).val = r;
                    bss[x] = slot as u32;
                    break;
                }
                if unsafe (*sp).key == bh {
                    let pv = unsafe (*sp).val;
                    if pv != NONE && pv != r {
                        unsafe (*sp).val = NONE;
                        any_active = true;
                    }
                    bss[x] = slot as u32;
                    break;
                }
                slot = slot + 1 & mask_a;
            }
        }
        if !any_active {
            return true;
        }
        self.s_active.clear_copy();
        for x in 0..napps {
            if unsafe htp[bss[x] as usize].val == NONE {
                self.s_active.push(x as u32);
            }
        }
        let nactive = self.s_active.len();
        let sactp = self.s_active.as_ptr();
        let mut uf = replace(&mut self.kuf, KeyFind::new());
        uf.reset(nc);
        if self.op_seen_stamp.len() < nc {
            let ns = nc.max(self.op_seen_stamp.len() * 2);
            self.op_seen_stamp.resize_default(ns);
            self.op_flags.resize_default(ns);
            self.op_form_h.resize_default(ns);
            self.op_model_h.resize_default(ns);
        }
        self.op_seen_now = self.op_seen_now.wrapping_add(1);
        if self.op_seen_now == 0 {
            zero_vec(&mut self.op_seen_stamp);
            self.op_seen_now = 1;
        }
        let now = self.op_seen_now;
        let olp = self.olist.as_ptr();
        let osp2 = self.ostart.as_ptr();
        // Phase 2: mark operand classes shared across active apps so singleton operands skip bucket hashing.
        let stp = self.op_seen_stamp.as_mut_ptr();
        let mut any_join = false;
        for k in 0..nactive {
            let u = (unsafe sap[sactp[k] as usize]) as usize;
            let q0 = (unsafe osp2[u]) as usize;
            let q1 = (unsafe osp2[u + 1]) as usize;
            for q in q0..q1 {
                let a = unsafe olp[q];
                if unsafe stp[a as usize] != now {
                    unsafe stp[a as usize] = now;
                    if self.operand_nodes(tm, a, &mut uf, use_model) {
                        any_join = true;
                    }
                }
            }
        }
        if !any_join {
            self.kuf = uf;
            return true;
        }
        let mut cap_b: usize = 64;
        let need_b = nactive * 2;
        while cap_b < need_b {
            cap_b = cap_b << 1;
        }
        self.s_ht_now = self.s_ht_now.wrapping_add(1);
        if self.s_ht_now == 0 {
            let htp0 = self.s_ht.as_mut_ptr();
            for z in 0..self.s_ht.len() {
                unsafe htp0[z].stamp = 0;
            }
            self.s_ht_now = 1;
        }
        let now_b = self.s_ht_now;
        if self.s_bnext.len() < nactive {
            self.s_bnext.resize_default(nactive);
        }
        self.s_multi.clear_copy();
        let htp_b = self.s_ht.as_mut_ptr();
        let bns = self.s_bnext.as_mut_slice();
        // Phase 3: hash active apps into buckets by `(op_base, non-int operand classes)` (canonicalizing commutative args).
        let csc = self.cc_sig_comm.as_slice();
        let mask_b = cap_b - 1;
        for k in 0..nactive {
            let ui = (unsafe sap[sactp[k] as usize]) as usize;
            let mut h = unsafe csb[ui];
            let s = (unsafe osp2[ui]) as usize;
            let end = (unsafe osp2[ui + 1]) as usize;
            if csc[ui] != 0 {
                let k0 = uf.find(unsafe rp[olp[s] as usize]) as u64;
                let k1 = uf.find(unsafe rp[olp[s + 1] as usize]) as u64;
                h = hmix(hmix(h, k0.min(k1)), k0.max(k1));
            } else {
                let mut k2 = s;
                while k2 < end {
                    h = hmix(h, uf.find(unsafe rp[olp[k2] as usize]));
                    k2 += 1;
                }
            }
            let r = unsafe rp[ui];
            let mut slot = h as usize & mask_b;
            for _p in 0..cap_b {
                let sp = unsafe (htp_b + slot);
                if unsafe (*sp).stamp != now_b {
                    unsafe (*sp).stamp = now_b;
                    unsafe (*sp).key = h;
                    unsafe (*sp).val = k as u32;
                    unsafe (*sp).aux = r;
                    bns[k] = NONE;
                    break;
                }
                if unsafe (*sp).key == h {
                    bns[k] = unsafe (*sp).val;
                    unsafe (*sp).val = k as u32;
                    let pv = unsafe (*sp).aux;
                    if pv != NONE && pv != r {
                        unsafe (*sp).aux = NONE;
                        self.s_multi.push(slot as u32);
                    }
                    break;
                }
                slot = slot + 1 & mask_b;
            }
        }
        self.kuf = uf;
        let nmulti = self.s_multi.len();
        if nmulti == 0 {
            return true;
        }
        self.s_pairs.clear_copy();
        let sms = self.s_multi.as_slice();
        // Phase 4: enumerate candidate same-bucket application pairs and deduplicate sorted pair IDs.
        let mut prev_pair: u64 = 0;
        let mut pairs_sorted = true;
        for m in 0..nmulti {
            let slot = sms[m] as usize;
            let mut ka = unsafe htp_b[slot].val;
            for _a in 0..nactive {
                if ka == NONE {
                    break;
                }
                let iy = (unsafe sactp[ka as usize]) as usize;
                let ruy = unsafe rp[sap[iy] as usize];
                let mut kb = bns[ka as usize];
                for _b in 0..nactive {
                    if kb == NONE {
                        break;
                    }
                    let ix = (unsafe sactp[kb as usize]) as usize;
                    if ruy != unsafe rp[sap[ix] as usize] {
                        let pv = ix as u64 << 32 | iy as u64;
                        if pv < prev_pair {
                            pairs_sorted = false;
                        }
                        prev_pair = pv;
                        self.s_pairs.push(pv);
                    }
                    kb = bns[kb as usize];
                }
                ka = bns[ka as usize];
            }
        }
        let npairs = self.s_pairs.len();
        if npairs == 0 {
            return true;
        }
        if !pairs_sorted {
            sort_u64_scratch(&mut self.s_pairs, &mut self.sort_buf);
        }
        vec_simd_fill_bool(&mut self.s_used, nc, false);
        vec_simd_fill_bool(&mut self.s_named, nc, false);
        let uhs = self.uhead.as_slice();
        let sup = self.s_used.as_mut_slice();
        let su_len = sup.len();
        let u_lim = nc.min(uhs.len());
        let none4 = Simd::<u32, 4>::splat(NONE);
        let mut ui: usize = 0;
        while ui <= u_lim && u_lim - ui >= 4 {
            let v0 = simd::load::<u32, 4>(uhs, ui);
            if simd::reduce_or((v0 ^ none4).bitcast::<u64, 2>()) != 0 {
                if uhs[ui] != NONE {
                    let r0 = (unsafe rp[ui]) as usize;
                    if likely(r0 < su_len) {
                        sup[r0] = true;
                    }
                }
                if uhs[ui + 1] != NONE {
                    let r1 = (unsafe rp[ui + 1]) as usize;
                    if likely(r1 < su_len) {
                        sup[r1] = true;
                    }
                }
                if uhs[ui + 2] != NONE {
                    let r2 = (unsafe rp[ui + 2]) as usize;
                    if likely(r2 < su_len) {
                        sup[r2] = true;
                    }
                }
                if uhs[ui + 3] != NONE {
                    let r3 = (unsafe rp[ui + 3]) as usize;
                    if likely(r3 < su_len) {
                        sup[r3] = true;
                    }
                }
            }
            ui += 4;
        }
        while ui < u_lim {
            if uhs[ui] != NONE {
                let r = (unsafe rp[ui]) as usize;
                if likely(r < su_len) {
                    sup[r] = true;
                }
            }
            ui += 1;
        }
        // Phase 5: prioritize pairs whose result classes appear in `st.neqs`/`st.lits` and score model-equal integer args.
        let snsm = self.s_named.as_mut_slice();
        let neqs = st.neqs.as_slice();
        for j in 0..neqs.len() {
            let nv = neqs[j];
            let t0 = (nv >> 32) as u32;
            let t1 = nv as u32;
            snsm[(unsafe rp[(*self.cc_ix.get(&t0).unwrap()) as usize]) as usize] = true;
            snsm[(unsafe rp[(*self.cc_ix.get(&t1).unwrap()) as usize]) as usize] = true;
        }
        let lits_s = st.lits.as_slice();
        for j in 0..lits_s.len() {
            let t = (lits_s[j] >> 1) as u32;
            snsm[(unsafe rp[(*self.cc_ix.get(&t).unwrap()) as usize]) as usize] = true;
        }
        let mut cand = replace(&mut self.s_cand, Vector::<u64>::new());
        let mut sure = replace(&mut self.s_sure, Vector::<bool>::new());
        let mut ok = true;
        let ctp = self.cc_term.as_ptr();
        let sup2 = self.s_used.as_ptr();
        let snp = self.s_named.as_ptr();
        let spp = self.s_pairs.as_ptr();
        let ts_s = tm.ts.as_slice();
        let ts_len = ts_s.len();
        for p in 0..npairs {
            let pair_xy = unsafe spp[p];
            let u = unsafe sap[(pair_xy >> 32) as usize];
            let v = unsafe sap[(pair_xy & 0xFFFFFFFF) as usize];
            let ru = (unsafe rp[u as usize]) as usize;
            let rv = (unsafe rp[v as usize]) as usize;
            if ru == rv {
                continue;
            }
            let n = unsafe osp2[u as usize + 1] - unsafe osp2[u as usize];
            if n != unsafe osp2[v as usize + 1] - unsafe osp2[v as usize] {
                continue;
            }
            let tu_ix = (unsafe ctp[u as usize]) as usize;
            let tv_ix = (unsafe ctp[v as usize]) as usize;
            if unlikely(tu_ix >= ts_len || tv_ix >= ts_len) {
                continue;
            }
            let tu = &ts_s[tu_ix];
            let tv = &ts_s[tv_ix];
            if !same_op(tm, tu, tv) {
                continue;
            }
            if !self.spend(1) {
                ok = false;
                break;
            }
            if !self.pairs_equal(tm, u, v, false, use_model, &mut cand, &mut sure) && !(n == 2 && commutes(tu.op) && self.pairs_equal(
                tm,
                u,
                v,
                true,
                use_model,
                &mut cand,
                &mut sure,
            )) {
                continue;
            }
            let mut idle = is_sum(tm, unsafe ctp[u as usize]) && is_sum(tm, unsafe ctp[v as usize]) && !(unsafe sup2[ru] && unsafe sup2[rv]) && !unsafe snp[ru] && !unsafe snp[rv];
            for j in 0..cand.len() {
                let cj = cand[j];
                idle = idle && !unsafe snp[rp[(cj >> 32) as usize] as usize] && !unsafe snp[rp[(cj & 0xFFFFFFFF) as usize] as usize];
            }
            if idle {
                continue;
            }
            if cand.len() != 0 {
                out.reserve(cand.len());
                outsure.reserve(cand.len());
            }
            for j in 0..cand.len() {
                if !self.tested.contains_key(&cand[j]) {
                    out.push(cand[j]);
                    outsure.push(sure[j]);
                }
            }
        }
        self.s_cand = cand;
        self.s_sure = sure;
        return ok;
    }

    fn operand_nodes(self: &mut Self, tm: &Terms, a: u32, uf: &mut KeyFind, use_model: bool) bool {
        let ai = a as usize;
        let t = self.cc_term[ai];
        if !tm.is_int(t) {
            self.op_flags[ai] = 0;
            return false;
        }
        let r = self.rep[ai];
        let tx = tm.ref_at(t);
        let op = tx.op;
        if op == T_INT {
            let kh = tm.num_ref(tx).hash_mix(0);
            let mut fl: u8 = 5;
            let mut joined = false;
            if use_model {
                joined = uf.join_key(2u64 << 62 | kh >> 2, r);
                self.op_model_h[ai] = kh;
                fl |= 2;
            }
            if uf.join_key(3u64 << 62 | kh >> 2, r) {
                joined = true;
            }
            self.op_form_h[ai] = kh;
            self.op_flags[ai] = fl;
            return joined;
        }
        if op != T_ADD && op != T_SUB && op != T_NEG && op != T_MUL {
            let mut fl: u8 = 5;
            let mut joined = false;
            if use_model {
                if let Some(ixp) = self.lp.ix.get(&t) {
                    let v = self.lp.val[(*ixp) as usize];
                    if v.d == Num::one() {
                        let mh = v.n.hash_mix(0);
                        joined = uf.join_key(2u64 << 62 | mh >> 2, r);
                        self.op_model_h[ai] = mh;
                        fl |= 2;
                    }
                }
            }
            let fh = Num::one().hash_mix(hmix(Num::zero().hash_mix(0), t));
            if uf.join_key(3u64 << 62 | fh >> 2, r) {
                joined = true;
            }
            self.op_form_h[ai] = fh;
            self.op_flags[ai] = fl;
            return joined;
        }
        self.lin.clear_copy();
        let mut k = Num::zero();
        if !lin_form(tm, t, Num::one(), &mut k, &mut self.lin, &mut self.stack) {
            self.op_flags[ai] = 0;
            return false;
        }
        let mut fl: u8 = 1;
        let mut joined = false;
        if use_model {
            if let Some(v) = self.eval_lin_model(&self.lin, k, true) {
                let h = v.hash_mix(0);
                joined = uf.join_key(2u64 << 62 | h >> 2, r);
                self.op_model_h[ai] = h;
                fl |= 2;
            }
        }
        let n = self.lin.len();
        if let Some(m) = merge_terms(&mut self.lin, 0, n) {
            let mut h = k.hash_mix(0);
            for j in 0..m {
                h = hmix(h, self.lin[j].atom);
                h = self.lin[j].c.hash_mix(h);
            }
            if uf.join_key(3u64 << 62 | h >> 2, r) {
                joined = true;
            }
            self.op_form_h[ai] = h;
            fl |= 4;
        }
        self.op_flags[ai] = fl;
        return joined;
    }
}
