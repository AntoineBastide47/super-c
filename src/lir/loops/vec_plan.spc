// LIR loop vectorization profitability model, idiom recognition, and dependence/aliasing checks.
import lir::loops::core as *;
import lir::loops::final_values as *;
import lir::loops::linearize as *;
import lir::loops::vec_ops as *;
import lir::loops::transform as *;
import lir::loops::scalar_opt as *;
import lir::loops::nest as *;
import lir::loops::iv_rewrites as *;
import lir::ir as *;
import ir::core as core;
import ast::ast as ast;

extend LoopOpt {
    pub(module) const fn unreject(self: &mut Self, l: Loc) {
        let k = self.refusal(l);
        if k != NONE {
            let _ = self.rejected.remove(k as usize);
            let _ = self.rkept.remove(k as usize);
        }
    }

    pub(module) const fn keep_refusal(self: &mut Self, b: &Body, h: u32) {
        let k = self.refusal(b.lines[b.locs[b.blocks[h as usize].start as usize] as usize]);
        if k != NONE {
            self.rkept[k as usize] = true;
        }
    }

    pub(package) fn reset_refusals(self: &mut Self) {
        self.rejected.truncate(0);
        self.rkept.truncate(0);
        self.vectorized.truncate(0);
        self.bce_versioned.truncate(0);
        self.unswitches = 0;
    }

    pub(module) const fn refusal(self: &Self, l: Loc) u32 {
        for k in 0..self.rejected.len() {
            let r = self.rejected[k].0;
            if r.file == l.file && r.line == l.line && r.col == l.col {
                return k as u32;
            }
        }
        return NONE;
    }

    pub(module) const fn no(self: &mut Self, why: str<'static>, op: u8) bool {
        self.why = why;
        self.why_op = op;
        return false;
    }

    pub(module) fn vplan(self: &mut Self, b: &Body, ptr: u32, fmath: u8, h: u32, p: u32, u: u32, cl: Classes, one: bool) bool {
        self.vnoid = false;
        self.vtried = false;
        let ok = self.vplan_with(b, ptr, fmath, h, p, u, cl, one);
        if ok || !self.vtried {
            return ok;
        }
        self.vnoid = true;
        return self.vplan_with(b, ptr, fmath, h, p, u, cl, one);
    }

    // Plans SIMD vectorization (or scalar interleaving when `one == true`) for counted single-block
    // loop `(h, u)`. Classifies every carried recurrence (IVs, reductions, argmin/argmax, prefix scans,
    // last-match, modulo IVs) and every body instruction into `VK_*` lane/mask/addr kinds, then validates
    // memory dependence, runtime alias checks, and profitability.
    fn vplan_with(self: &mut Self, b: &Body, ptr: u32, fmath: u8, h: u32, p: u32, u: u32, cl: Classes, one: bool) bool {
        self.vone = one;
        self.vord_cost_fail = false;
        self.vbytes = self.vmax;
        self.vgroups = false;
        self.vind.truncate(0);
        self.vctr = false;
        self.vstep = VNONE;
        self.vptr = ptr;
        self.vpre = p;
        if !self.counted(b, h, u) {
            if self.lblocks.len() != 2 || u == h {
                return self.no("its body is not one block", 0);
            }
            return false;
        }
        let hb = b.blocks[h as usize];
        let ub = b.blocks[u as usize];
        let q = self.viv;
        let qt = b.params[(q & ~VPARAM) as usize];
        let narrow = type_bytes(qt, ptr) != ptr && !one;
        if self.vsigned && !self.vrev {
            let init = b.edge_arg(term(b, p).a, (q & ~VPARAM) - hb.param_start);
            let bits = type_bits(qt, ptr);
            if top_of(b, init, bits, 4) > type_max(bits, true) && !assumed_ge_zero(b, p, init) {
                return self.no("its signed counter may start below 0", 0);
            }
        }
        let tu = term(b, u);
        fill(&mut self.vk, ub.len as usize, 0);
        self.vred.truncate(0);
        self.vrup.truncate(0);
        self.vrel.truncate(0);
        self.vord.truncate(0);
        self.vzr.truncate(0);
        self.vfr.truncate(0);
        self.vcw.truncate(0);
        self.vbo.truncate(0);
        self.vivp.truncate(0);
        self.vfop.truncate(0);
        self.vfox.truncate(0);
        self.vivk.truncate(0);
        self.vivs.truncate(0);
        self.vivn.truncate(0);
        self.vwa.truncate(0);
        self.vrn.truncate(0);
        self.vwn.truncate(0);
        self.vdr.truncate(0);
        self.vam.truncate(0);
        self.vak.truncate(0);
        self.vapr.truncate(0);
        self.vapl.truncate(0);
        self.vares.truncate(0);
        self.vlmp.truncate(0);
        self.vlma.truncate(0);
        self.vlminv.truncate(0);
        self.vlm_cur.truncate(0);
        self.vpsp.truncate(0);
        self.vpsa.truncate(0);
        self.vps_leaves.truncate(0);
        self.vps_lstart.truncate(0);
        self.vps_llen.truncate(0);
        self.vps_nint.truncate(0);
        self.vpsop.truncate(0);
        self.vpsrel.truncate(0);
        self.vpsstep.truncate(0);
        self.vpssub.truncate(0);
        self.vpsexcl.truncate(0);
        self.vps_cur.truncate(0);
        self.vps_base.truncate(0);
        self.vps_agg.truncate(0);
        self.vpxv.truncate(0);
        self.vmdp.truncate(0);
        self.vmda.truncate(0);
        self.vmdu.truncate(0);
        self.vmd_uv.truncate(0);
        self.vmd_sv.truncate(0);
        self.vmd_cur.truncate(0);
        self.vmd_next.truncate(0);
        self.vqk = 1;
        self.vsz = 0;
        self.vmin = 0;
        fill(&mut self.vid, ub.len as usize, 0);
        fill(&mut self.vida, ub.len as usize, VNONE);
        fill(&mut self.vidb, ub.len as usize, VNONE);
        fill(&mut self.vidk, ub.len as usize, 0);
        self.mark_loop_assumes(b, u);
        if !one && !self.vnoid {
            self.idioms(b, h, u);
        }
        // Classify loop-carried header parameters into IVs, reductions, prefix scans, and recurrences.
        for k in 0..hb.param_len as u32 {
            let pv = VPARAM | hb.param_start + k;
            let a = b.edge_arg(ast::pick(self.vexit, self.vback, tu.a), k);
            if !self.in_body(b, u, a) {
                return self.no("a value it carries does not come from its body", 0);
            }
            let at = b.insts[a as usize];
            if pv == q {
                let add_ok = at.op == O_ADD || at.op == O_ADDO && !self.flag_used(b, u, a);
                let kq = if add_ok && at.a == q && is_const(b, at.b) {
                    raw_const(b, at.b)
                } else if add_ok && at.b == q && is_const(b, at.a) {
                    raw_const(b, at.a)
                } else {
                    0u64
                };
                if !self.vrev && (kq == 0 || kq > 16 || kq > 1 && (one || self.vexit)) {
                    return self.no("its counter does not step by 1", at.op);
                }
                self.vqk = ast::pick(self.vrev, 1u32, kq as u32);
                self.vk[(a - ub.start) as usize] = VK_STEP;
                continue;
            }
            let ty = b.params[(hb.param_start + k) as usize];
            let kv = if at.op == O_ADD && at.a == pv {
                at.b
            } else if at.op == O_ADD && at.b == pv || at.op == O_SUB && at.a == pv {
                ast::pick(at.op == O_ADD, at.a, at.b)
            } else {
                VNONE
            };
            if !one && !self.vrev && kv != VNONE && (is_const(b, kv) || !self.defined_in(kv) && b.type_of(kv) == ty) && is_int(
                ty,
            ) && ty != T_I128 && ty != T_PTR && at.ty == ty && self.lane_size(ty, ptr) {
                let c = is_const(b, kv);
                let kc = if c {
                    raw_const(b, kv)
                } else {
                    0u64
                };
                self.vivp.push(pv);
                self.vivk.push(ast::pick(at.op == O_SUB, 0u64.wrapping_sub(kc), kc));
                self.vivs.push(ast::pick(c, VNONE, kv));
                self.vivn.push(at.op == O_SUB);
                continue;
            }
            if at.op == O_SELECT && !one && (self.vam.contains(&pv) || self.vak.contains(&pv) || self.arg_pair(
                b,
                ptr,
                p,
                u,
                hb,
                tu.a,
                pv,
                a,
            )) {
                let mut rel: u16 = 0;
                for x in 0..self.vam.len() {
                    rel = ast::pick(self.vam[x] == pv, self.vapr[x], rel);
                }
                self.vctr = self.vctr || rel == 0;
                self.vk[(a - ub.start) as usize] = VK_RED;
                self.vk[(at.a - ub.start) as usize] = VK_RCMP;
                self.vred.push(pv);
                self.vrup.push(a);
                self.vrel.push(rel);
                self.vord.push(false);
                self.vzr.push(false);
                self.vfr.push(0);
                self.vcw.push(VNONE);
                self.vbo.push(0);
                self.vwa.push(0);
                self.vrn.push(VNONE);
                self.vwn.push(0);
                self.vdr.push(0);
                continue;
            }
            let cn = if at.op == O_SELECT && !one {
                self.cond_count(b, u, pv, a)
            } else {
                0u32
            };
            if cn != 0 {
                self.vk[(a - ub.start) as usize] = VK_RED;
                self.vk[(ast::pick(at.b == pv, at.c, at.b) - ub.start) as usize] = VK_RCMP;
                self.vred.push(pv);
                self.vrup.push(a);
                self.vrel.push(0);
                self.vord.push(false);
                self.vzr.push(false);
                self.vfr.push(0);
                self.vcw.push(ast::pick(at.b == pv, at.c, at.b));
                self.vbo.push(0);
                self.vwa.push(cn);
                self.vrn.push(at.a);
                self.vwn.push(cn);
                self.vdr.push(0);
                continue;
            }
            let fi = if at.op == O_SELECT && !one {
                let f = self.ieee_red(b, ptr, u, pv, a);
                if f != 0 {
                    f
                } else {
                    self.num_red(b, ptr, u, pv, a)
                }
            } else {
                0u8
            };
            if at.op == O_SELECT && !one && fi == 0 {
                let rel = self.minmax(b, ptr, fmath, u, pv, a);
                let rz = if rel == NONE16 && is_float(ty) {
                    self.minmax(b, ptr, fmath | FM_NSZ, u, pv, a)
                } else {
                    NONE16
                };
                let w = if rel == NONE16 && rz == NONE16 {
                    self.cond_red(b, ptr, fmath, u, pv, a)
                } else {
                    VNONE
                };
                let bo = if rel == NONE16 && rz == NONE16 && w == VNONE {
                    self.bool_red(b, ptr, p, u, k, pv, a)
                } else {
                    0u8
                };
                if bo != 0 {
                    self.vk[(a - ub.start) as usize] = VK_RED;
                    self.vred.push(pv);
                    self.vrup.push(a);
                    self.vrel.push(0);
                    self.vord.push(false);
                    self.vzr.push(false);
                    self.vfr.push(0);
                    self.vcw.push(VNONE);
                    self.vbo.push(bo);
                    self.vwa.push(0);
                    self.vrn.push(VNONE);
                    self.vwn.push(0);
                    self.vdr.push(0);
                    continue;
                }
                if rel == NONE16 && rz == NONE16 && w == VNONE {
                    if self.last_match(b, ptr, u, pv, a) {
                        self.vk[(a - ub.start) as usize] = VK_LM;
                        self.vctr = true;
                        continue;
                    }
                    if self.prefix_scan(b, ptr, fmath, u, pv, a) {
                        continue;
                    }
                    if self.mod_iv(b, ptr, u, pv, a) {
                        continue;
                    }
                    return self.no("a value it carries is no reduction it widens", at.op);
                }
                self.vk[(a - ub.start) as usize] = VK_RED;
                self.vk[(ast::pick(w == VNONE, at.a, w) - ub.start) as usize] = VK_RCMP;
                self.vred.push(pv);
                self.vrup.push(a);
                self.vrel.push(ast::pick(w != VNONE, 0u16, ast::pick(rel == NONE16, rz, rel)));
                self.vord.push(false);
                let r0 = b.edge_arg(term(b, p).a, k);
                let roth = ast::pick(at.b == pv, at.c, at.b);
                let no_neg0 = rel == NONE16 && w == VNONE && (assumed_float_flags(b, p, u, r0) & AF_NO_NEG0) != 0 && (assumed_float_flags(
                    b,
                    p,
                    u,
                    roth,
                ) & AF_NO_NEG0) != 0;
                self.vzr.push(rel == NONE16 && w == VNONE && !no_neg0);
                self.vfr.push(0);
                self.vcw.push(w);
                self.vbo.push(0);
                let mut cwa: u32 = 0;
                let mut cwn: Value = VNONE;
                let mut cwb: u32 = 0;
                let mut cdr: u32 = 0;
                if w != VNONE && is_int(ty) && !self.vexit {
                    let wt = b.insts[w as usize];
                    if wt.op == O_ADD && wt.a == pv != (wt.b == pv) {
                        let wo = ast::pick(wt.a == pv, wt.b, wt.a);
                        if self.in_body(b, u, wo) && self.count_bytes(b, u, wo) == 0 {
                            let (wa0, wn0, wb0) = self.widening(b, u, wt, pv, ty);
                            if wa0 != 0 && (wa0 != wb0 || self.vdot_at == VDR_HALF16) {
                                cwa = wa0;
                                cwn = wn0;
                                cwb = wb0;
                                cdr = self.vdot_at;
                            }
                        }
                    }
                }
                if w != VNONE && cwa == 0 && !self.lane_size(ty, ptr) {
                    return self.no("a value it carries is no reduction it widens", at.op);
                }
                self.vwa.push(cwa);
                self.vrn.push(cwn);
                self.vwn.push(cwb);
                self.vdr.push(cdr);
                continue;
            }
            let fr = if fi != 0 {
                fi
            } else {
                self.call_red(b, ptr, u, pv, a)
            };
            if fr != 0 && !one {
                self.vk[(a - ub.start) as usize] = VK_RED;
                self.vred.push(pv);
                self.vrup.push(a);
                self.vrel.push(0);
                self.vord.push(false);
                self.vzr.push(false);
                self.vfr.push(fr);
                self.vcw.push(VNONE);
                self.vbo.push(0);
                self.vwa.push(0);
                self.vrn.push(VNONE);
                self.vwn.push(0);
                self.vdr.push(0);
                continue;
            }
            let int_op = at.op == O_ADD || at.op == O_SUB && at.a == pv || at.op == O_AND || at.op == O_OR || at.op == O_XOR || at.op == O_MUL && (one || type_bytes(
                ty,
                ptr,
            ) < 8);
            let assoc = (fmath & FM_ASSOC) != 0;
            let f_op = at.op == O_FADD || at.op == O_FMUL || at.op == O_FSUB && at.a == pv && !assoc;
            let ok_op = is_int(ty) && ty != T_I128 && int_op || is_float(ty) && f_op;
            let red_shape = ok_op && at.ty == ty && at.a == pv != (at.b == pv) && self.reads(b, u, pv) - self.exit_reads(
                b,
                u,
                pv,
            ) == 1 && self.reads(b, u, a) - self.exit_reads(b, u, a) == 1;
            let (wa, wn, wb) = if red_shape && (at.op == O_ADD || at.op == O_SUB) && is_int(ty) && !one {
                self.widening(b, u, at, pv, ty)
            } else {
                (0u32, VNONE, 0u32)
            };
            if !red_shape || wa == 0 && !self.lane_size(ty, ptr) {
                if !one && !self.vrev && !self.vexit && self.first_order(b, ptr, u, pv, a, ty) {
                    self.vfop.push(pv);
                    self.vfox.push(a);
                    continue;
                }
                if self.prefix_scan(b, ptr, fmath, u, pv, a) {
                    continue;
                }
                return self.no("a value it carries is no reduction it widens", at.op);
            }
            self.vk[(a - ub.start) as usize] = VK_RED;
            self.vred.push(pv);
            self.vrup.push(a);
            self.vrel.push(0);
            self.vord.push(is_float(ty) && !assoc);
            self.vzr.push(false);
            self.vfr.push(0);
            self.vcw.push(VNONE);
            self.vbo.push(0);
            self.vwa.push(wa);
            self.vrn.push(wn);
            self.vwn.push(wb);
            self.vdr.push(ast::pick(wa != 0, self.vdot_at, 0u32));
        }
        self.vacc.truncate(0);
        self.vgat.truncate(0);
        self.vblk.truncate(0);
        self.vblkt = int_type(ptr);
        self.vstrided = false;
        let mut has_barrier = false;
        for i in ub.start..ub.start + ub.len - 1 {
            let op = b.insts[i as usize].op;
            if op == O_CALL || op == O_CALLIND || op == O_ASM || op == O_ALOAD || op == O_ASTORE || op == O_ARMW || op == O_ACAS || op == O_FENCE {
                has_barrier = true;
                break;
            }
        }
        if !has_barrier {
            self.vec_cand = true;
        }
        for i in ub.start..ub.start + ub.len - 1 {
            let x = (i - ub.start) as usize;
            let t = b.insts[i as usize];
            if self.vk[x] == VK_STEP {
                if self.reads(b, u, i) != 1 {
                    if one || t.op != O_ADD && t.op != O_SUB || !is_const(b, t.b) || self.vqk != 1 {
                        return self.no("its counter's next value has another use", 0);
                    }
                    self.vstep = i;
                }
                continue;
            }
            if self.vk[x] == VK_RCMP || self.vk[x] == VK_IDI || self.vk[x] == VK_TLANE || self.vk[x] == VK_ASSUME || self.vk[x] == VK_MOD {
                continue;
            }
            if self.vk[x] == VK_LM {
                let mut m: usize = 0;
                while self.vlma[m] != i {
                    m += 1;
                }
                let xv = ast::pick(self.vlminv[m], t.c, t.b);
                let kx = self.kind(b, u, xv);
                if self.kind(b, u, t.a) != VK_MASK || !(xv == q || kx == VK_LANE || kx == VK_INV || !self.defined_in(xv)) {
                    return self.no("a reduction takes no lane value", t.op);
                }
                continue;
            }
            if self.vk[x] == VK_PSCAN {
                let p = self.pscan_of(i) as usize;
                let ls = self.vps_lstart[p] as usize;
                let ll = self.vps_llen[p] as usize;
                for j in ls..ls + ll {
                    let uo = self.vps_leaves[j];
                    let ku = self.kind(b, u, uo);
                    if !(uo == q || ku == VK_LANE || ku == VK_INV || !self.defined_in(uo)) {
                        return self.no("a prefix scan takes no lane value", t.op);
                    }
                    if uo == q {
                        if b.type_of(q) != t.ty {
                            return self.no("a prefix scan takes no lane value", t.op);
                        }
                        self.vctr = true;
                    }
                }
                continue;
            }
            if self.vk[x] == VK_RED && self.vak.contains(&self.vred[self.red_of(i) as usize]) {
                continue;
            }
            if self.vk[x] == VK_RED {
                let wn = self.vrn[self.red_of(i) as usize];
                let cw = self.vcw[self.red_of(i) as usize];
                if cw != VNONE && self.kind(b, u, t.a) != VK_MASK {
                    return self.no("a reduction takes no lane value", t.op);
                }
                if self.vbo[self.red_of(i) as usize] != 0 {
                    if self.kind(b, u, self.bool_other(b, i)) != VK_MASK {
                        return self.no("a reduction takes no lane value", t.op);
                    }
                    continue;
                }
                let o = if wn != VNONE {
                    wn
                } else if cw != VNONE {
                    self.cond_other(b, i)
                } else if self.vfr[self.red_of(i) as usize] != 0 {
                    self.call_other(b, i)
                } else if t.op == O_SELECT && self.vred.contains(&t.b) {
                    t.c
                } else if t.op == O_SELECT {
                    t.b
                } else if self.vred.contains(&t.a) {
                    t.b
                } else {
                    t.a
                };
                let dx = self.vdr[self.red_of(i) as usize];
                if dx != 0 && dx < VDR_SUM_U {
                    let o2 = self.vidb[dx as usize - 1];
                    if o2 != VNONE && self.kind(b, u, o2) != VK_LANE && self.kind(b, u, o2) != VK_INV && self.defined_in(
                        o2,
                    ) {
                        return self.no("a reduction takes no lane value", t.op);
                    }
                }
                let cnt = self.count_red(self.red_of(i));
                let ko = self.kind(b, u, o);
                let mut lane = cnt || ko == VK_LANE || ko == VK_INV || (one || cw != VNONE) && !self.defined_in(o);
                let mut v = ast::pick(cnt, o, VNONE);
                for _ in 0..FLAG_DEPTH {
                    if v != VNONE {
                        let (f, next, _, _, _) = count_link(b, v);
                        lane = lane && self.kind(b, u, f) == VK_MASK;
                        v = next;
                    }
                }
                if !lane {
                    return self.no("a reduction takes no lane value", t.op);
                }
                continue;
            }
            let k = if self.vid[x] != 0 {
                self.idiom_class(b, ptr, u, x as u32)
            } else if !one && self.ctr_off_trunc(b, ptr, u, q, i) {
                VK_STEP
            } else if !one && t.op == O_TRUNC && (t.a == q || t.a == self.vstep && t.a != VNONE || (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && t.a >= ub.start && t.a < ub.start + ub.len - 1 && self.vk[(t.a - ub.start) as usize] == VK_STEP) && is_int(
                t.ty,
            ) && self.lane_size(t.ty, ptr) {
                self.vind.push(i);
                VK_LANE
            } else if self.mod_index(b, ptr, u, i, t) {
                VK_MIDX
            } else {
                self.vclass(b, ptr, u, i, t)
            };
            if k == 0 {
                return self.no("an instruction it does not widen", t.op);
            }
            self.vk[x] = k;
            if (t.op == O_LOAD || t.op == O_STORE) && k != VK_INV && k != VK_INVP {
                if self.kind(b, u, t.a) == VK_GADDR {
                    self.vgat.push(i);
                } else {
                    self.vacc.push(i);
                }
            }
        }
        // Reject any remaining non-index use of the loop counter and validate linearized conditional memory ops.
        for i in ub.start..ub.start + ub.len {
            let x = (i - ub.start) as usize;
            if i < ub.start + ub.len - 1 && (self.vk[x] == VK_ADDR || self.vk[x] == VK_RADDR || self.vk[x] == VK_RIDX || self.vk[x] == VK_STEP || self.vk[x] == VK_XIV || self.vk[x] == VK_MIDX || self.vk[x] == VK_MADDR || self.vk[x] == VK_ASSUME || self.vind.contains(
                &i,
            )) {
                if narrow && self.vind.contains(&i) {
                    return self.no("its counter is narrower than a pointer", O_TRUNC);
                }
                continue;
            }
            if self.vexit && i == ub.start + ub.len - 1 {
                if tu.a == q {
                    return self.no("its counter is a value besides an index", O_BR);
                }
                continue;
            }
            let ti = b.insts[i as usize];
            if self.vctr && (self.vk[x] == VK_LANE || self.vk[x] == VK_MASK) && (ti.a == q || ti.b == q) {
                continue;
            }
            if self.vk[x] == VK_RED && (ti.b == q || ti.c == q) && self.vak.contains(
                &self.vred[self.red_of(i) as usize],
            ) {
                continue;
            }
            if self.vk[x] == VK_LM && (ti.b == q || ti.c == q) {
                continue;
            }
            if self.vctr && (self.vk[x] == VK_PSCAN || self.vk[x] == VK_RCMP && self.vpsp.len() != 0 && !self.is_red_rcmp(
                b,
                i,
            )) {
                continue;
            }
            self.outside_uses(b, b.insts[i as usize]);
            if self.uses.contains(&q) && (!one || self.vgat.len() != 0) {
                return self.no("its counter is a value besides an index", b.insts[i as usize].op);
            }
        }
        if self.vsz == 0 {
            return self.no("it computes no lane value", 0);
        }
        self.lcb.truncate(0);
        for x in 0..self.lcs.len() {
            let s = self.lcs[x];
            if s < ub.start || s >= ub.start + ub.len {
                self.lcb.push(NONE);
                continue;
            }
            let t = b.insts[s as usize];
            let c = self.lcc[x];
            let c2 = self.lcc2[x];
            if one || !self.in_body(b, u, c) || self.kind(b, u, c) != VK_MASK || c2 != VNONE && (!self.in_body(b, u, c2) || self.kind(
                b,
                u,
                c2,
            ) != VK_MASK) || self.kind(b, u, t.a) != VK_ADDR || self.stride(b, t.a) != type_bytes(b.type_of(t.b), ptr) {
                return self.no("a store of a branch's side has no lane condition", O_STORE);
            }
            let eb = type_bytes(b.type_of(t.b), ptr);
            let mut blend = NONE;
            if !self.lcl_masked(eb) {
                blend = self.cond_store_blend_load(b, ub, s, ptr, cl);
                if blend == NONE {
                    return self.no("a conditional store has no native masked-store instruction", O_STORE);
                }
            }
            self.lcb.push(blend);
        }
        for x in 0..self.lcl.len() {
            let s = self.lcl[x];
            if s < ub.start || s >= ub.start + ub.len {
                continue;
            }
            let t = b.insts[s as usize];
            let c = self.lclc[x];
            if one || self.vexit || self.vrev || !self.in_body(b, u, c) || self.kind(b, u, c) != VK_MASK || self.kind(
                b,
                u,
                t.a,
            ) != VK_ADDR || self.stride(b, t.a) != type_bytes(t.ty, ptr) || (t.aux & MEM_VOLATILE) != 0 {
                return self.no("a load of a branch's side may read where the loop does not", O_LOAD);
            }
        }
        if self.vexit {
            let k = self.kind(b, u, self.vxc);
            if one || k != VK_LANE && k != VK_MASK || b.insts[self.vxc as usize].op != O_ICMP && b.insts[self.vxc as usize].op != O_FCMP && k != VK_MASK {
                return self.no("its early exit is no lane condition", 0);
            }
            let at = ub.start + ast::pick(self.lsplit == NONE, ub.len - 1, self.lsplit);
            if self.vstrided || self.vgroups {
                return self.no("an early exit reads past its iteration", 0);
            }
            let tp = term(b, p);
            let start = if self.vrev && tp.op == O_JMP && b.edge_target(tp.a) == h {
                b.edge_arg(tp.a, (self.viv & ~VPARAM) - b.blocks[h as usize].param_start)
            } else if self.vrev && tp.op == O_BR && b.edge_target(tp.b) == h != (b.edge_target(tp.c) == h) {
                let pe = ast::pick(b.edge_target(tp.b) == h, tp.b, tp.c);
                b.edge_arg(pe, (self.viv & ~VPARAM) - b.blocks[h as usize].param_start)
            } else {
                VNONE
            };
            for x in 0..self.vgat.len() {
                if self.vgat[x] < at {
                    return self.no("an early exit reads past its iteration", O_LOAD);
                }
            }
            for x in 0..self.vacc.len() {
                let t = b.insts[self.vacc[x] as usize];
                let counted = if t.op == O_LOAD && self.kind(b, u, t.a) == VK_MADDR {
                    slot_holds(b, t)
                } else if self.vrev {
                    self.counted_down(b, t, start, ptr)
                } else {
                    self.counted_slice(b, t, ptr)
                };
                if self.vacc[x] < at && (t.op == O_STORE || !counted) {
                    let ka = self.kind(b, u, t.a);
                    if t.op == O_LOAD && self.vgat.len() == 0 && !self.vrev && (ka == VK_ADDR || ka == VK_RADDR) && scale_of(
                        b.insts[t.a as usize],
                    ) == type_bytes(t.ty, ptr) && (t.aux & MEM_VOLATILE) == 0 && self.plan_lanes() * type_bytes(
                        t.ty,
                        ptr,
                    ) <= self.vmax && slot_root(b, t.a) == VNONE && !self.vblk_align_false(b, h, p, ptr, ka, t) {
                        self.vblk.push(self.vacc[x]);
                        continue;
                    }
                    return self.no("an early exit reads past its iteration", t.op);
                }
            }
            if at <= self.vxc {
                return self.no("its early exit is no lane condition", 0);
            }
        }
        let mut stores = false;
        for x in 0..self.vacc.len() {
            stores = stores || b.insts[self.vacc[x] as usize].op == O_STORE;
        }
        for r in 0..self.vzr.len() {
            if self.vzr[r] && stores {
                self.vzr[r] = false;
                self.vrel[r] = 0;
                self.vord[r] = true;
            }
        }
        if !one && self.vord.contains(&true) {
            let mut work = false;
            for x in 0..ub.len as usize - 1 {
                let o = b.insts[ub.start as usize + x].op;
                work = work || self.vk[x] == VK_LANE && o != O_LOAD && o != O_PTRADD;
            }
            if !work {
                return self.no("an ordered reduction of loads alone gains nothing", 0);
            }
        }
        if self.vstep != VNONE {
            let mut n = 1u32;
            for x in 0..self.vind.len() {
                n += (b.insts[self.vind[x] as usize].a == self.vstep) as u32;
            }
            for x in 0..ub.len - 1 {
                let i = ub.start + x;
                if self.vk[x as usize] == VK_ADDR && b.insts[i as usize].b == self.vstep {
                    n += 1;
                }
            }
            self.vctr = self.vctr || self.reads(b, u, self.vstep) > n;
        }
        if self.vgroups && !self.store_groups(b) {
            return self.no("a strided store's group does not write every element", 0);
        }
        if self.vrev {
            if self.vgat.len() != 0 {
                return self.no("a loop counting down reads a stride per lane", 0);
            }
            for x in 0..self.vacc.len() {
                let t = b.insts[self.vacc[x] as usize];
                let ty = if t.op == O_STORE {
                    b.type_of(t.b)
                } else {
                    t.ty
                };
                let step = self.stride(b, t.a);
                if step != type_bytes(ty, ptr) && t.op == O_LOAD && !self.group_start(b, t, step) {
                    return self.no("a loop counting down reads its counter or a stride per lane", 0);
                }
            }
        }
        if self.vgroups && self.vbytes > 32 {
            self.vbytes = 32;
        }
        if self.vbytes > 16 {
            for x in 0..self.vacc.len() {
                let t = b.insts[self.vacc[x] as usize];
                let ty = if t.op == O_STORE {
                    b.type_of(t.b)
                } else {
                    t.ty
                };
                if self.stride(b, t.a) == 3 * type_bytes(ty, ptr) {
                    self.vbytes = 16;
                    break;
                }
            }
        }
        self.vtail = !one && self.vred.len() == 0 && self.vlmp.len() == 0 && self.vfop.len() == 0 && self.vpsp.len() == 0 && self.vmdp.len() == 0 && !self.vexit && !self.vrev && self.vqk == 1 && !self.vstrided && !self.vgroups && self.vgat.len() == 0;
        for x in 0..self.vacc.len() {
            let s = b.insts[self.vacc[x] as usize];
            if s.op != O_STORE {
                continue;
            }
            for y in 0..self.vacc.len() {
                let o = b.insts[self.vacc[y] as usize];
                if o.op == O_LOAD && b.insts[o.a as usize].a == b.insts[s.a as usize].a {
                    self.vtail = false;
                }
            }
        }
        self.vlanes = if one {
            1
        } else {
            self.plan_lanes()
        };
        if !one && (h as usize < self.rem_cap.len() && self.rem_cap[h as usize] != 0 && self.rem_cap[h as usize] < self.vlanes || self.max_trips_ubound(
            b,
            h,
            p,
            ptr,
        ) < self.vlanes as u64) {
            return self.no("its remaining trip count is smaller than one vector", 0);
        }
        if self.vpsp.len() != 0 {
            if self.vlanes < 2 || !self.vlanes.is_power_of_two() {
                return self.no("a prefix scan needs a power-of-two vector width", 0);
            }
            for ps in 0..self.vpsp.len() {
                if self.vpsstep[ps] != 0 {
                    let ty = b.params[(self.vpsp[ps] & ~VPARAM) as usize];
                    let bits = type_bits(ty, ptr);
                    let signed = self.vpsrel[ps] == C_SLT || self.vpsrel[ps] == C_SGT;
                    if self.vpsstep[ps] > type_max(bits, signed) / self.vlanes as u64 {
                        return self.no("a prefix scan's step overflows its lane width", O_ADD);
                    }
                }
            }
        }
        self.vmodk = 0;
        for x in 0..ub.len - 1 {
            if self.vk[x as usize] == VK_MIDX {
                self.vmodk = gcd(self.vmodk, mod_k(b, b.insts[(ub.start + x) as usize]));
            }
        }
        if self.vmodk != 0 {
            let st = self.ctr_start(b);
            if st.is_none() {
                return self.no("a modulo address from a counter of no constant start", O_UREM);
            }
            self.vmodk = gcd(self.vmodk, st.unwrap());
            if self.vmodk % self.vlanes != 0 {
                return self.no("a modulo address wraps inside a vector", O_UREM);
            }
        }
        for r in 0..self.vwa.len() {
            let wa = self.vwa[r];
            if self.half16_red(r as u32) {
                if self.vlanes < 4 || self.vlanes * 4 != self.vbytes || self.vbytes < VBYTES || self.vbytes > self.vmax {
                    return self.no("a split-16 widening sum needs a full vector of u32 lanes", O_ADD);
                }
            } else if wa != self.vwn[r] && (self.vlanes * self.vwn[r] != self.vbytes || self.vbytes % wa != 0) {
                return self.no("a widening sum's lanes do not fill a vector", O_ADD);
            }
        }
        for x in 0..self.vacc.len() {
            let t = b.insts[self.vacc[x] as usize];
            if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                let a = b.insts[t.a as usize];
                if a.op == O_PTRADD && (a.a & (VPARAM | VFLAG)) == 0 && a.a != VNONE && b.insts[a.a as usize].op == O_SLOTADDR {
                    let ssz = b.slots[b.insts[a.a as usize].a as usize].size as i64;
                    let off = (a.c as i32) as i64 + (t.c as i32) as i64;
                    let step = self.stride(b, t.a) as i64;
                    let eb = type_bytes(t.ty, 8) as i64;
                    if off < 0 || off + (self.vlanes as i64 - 1) * step + eb > ssz {
                        return self.no("a slot is smaller than one vector iteration", t.op);
                    }
                }
            }
        }
        if !self.vchecks(b, ptr, cl) {
            return false;
        }
        if !one && !self.cheaper(b, ub, ptr) {
            self.vord_cost_fail = self.vord.contains(&true);
            return self.no("its vector iterations cost more than its scalar ones", 0);
        }
        return true;
    }

    fn cond_store_blend_load(self: &mut Self, b: &Body, ub: Block, s: u32, ptr: u32, cl: Classes) u32 {
        let st = b.insts[s as usize];
        if (st.aux & MEM_VOLATILE) != 0 || (st.a & (VPARAM | VFLAG)) != 0 || st.a == VNONE {
            return NONE;
        }
        let store_ty = b.type_of(st.b);
        let addr = b.insts[st.a as usize];
        if addr.op != O_PTRADD || addr.a == VNONE {
            return NONE;
        }
        let mut ld_idx = NONE;
        for i in ub.start..s {
            let t = b.insts[i as usize];
            if writes_memory(t) {
                return NONE;
            }
            if t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 && t.a == st.a && t.c == st.c && t.ty == store_ty && self.side_load(
                i,
            ) == NONE {
                ld_idx = i;
            }
        }
        if ld_idx == NONE {
            return NONE;
        }
        for x in 0..self.lcs.len() {
            let o = self.lcs[x];
            if o != s && o >= ub.start && o < ub.start + ub.len {
                let ot = b.insts[o as usize];
                if ot.a == st.a && ot.c == st.c {
                    return NONE;
                }
            }
        }
        let ld = b.insts[ld_idx as usize];
        // Prove exclusive writable ownership (no read-only memory trap, no concurrent data race).
        let base = addr.a;
        if (base & (VPARAM | VFLAG)) != 0 {
            let pk = entry_param_idx(b, base);
            if pk != NONE && pk as usize < b.refs.len() {
                let rf = b.refs[pk as usize];
                if (rf & (REF_INNER | REF_NOALIAS | REF_READONLY)) == REF_NOALIAS {
                    return ld_idx;
                }
            }
            return NONE;
        }
        let bt = b.insts[base as usize];
        if bt.op == O_LOAD && (bt.aux & MEM_VOLATILE) == 0 {
            let pk = entry_param_idx(b, bt.a);
            if pk != NONE && pk as usize < b.refs.len() {
                let rf = b.refs[pk as usize];
                if (rf & (REF_INNER | REF_NOALIAS | REF_READONLY)) == (REF_INNER | REF_NOALIAS) && self.counted_slice(
                    b,
                    ld,
                    ptr,
                ) {
                    return ld_idx;
                }
            }
        } else if bt.op == O_SLOTADDR {
            if s as usize < cl.obj.len() && (cl.obj[s as usize] & OBJ_PRIVATE) != 0 && self.counted_slice(b, ld, ptr) {
                return ld_idx;
            }
        }
        return NONE;
    }

    const fn entry_init_edge(self: &Self, b: &Body, h: u32, p: u32) u32 {
        if p == NONE || p as usize >= b.blocks.len() {
            return NONE;
        }
        let pt = term(b, p);
        if pt.op == O_JMP && b.edge_target(pt.a) == h {
            return pt.a;
        }
        if pt.op == O_BR && b.edge_target(pt.b) == h != (b.edge_target(pt.c) == h) {
            return ast::pick(b.edge_target(pt.b) == h, pt.b, pt.c);
        }
        return NONE;
    }

    // Returns true when a speculative-load runtime alignment guard (`(edge & (gb - 1)) == 0`)
    // is statically false because `edge = base + const_off` with aligned base and misaligned offset.
    const fn vblk_align_false(self: &Self, b: &Body, h: u32, p: u32, ptr: u32, ka: u8, t: Inst) bool {
        if ka != VK_ADDR || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
            return false;
        }
        let req = (self.plan_lanes() * type_bytes(t.ty, ptr)) as u64;
        if req < 2 || !req.is_power_of_two() {
            return false;
        }
        let pe = self.entry_init_edge(b, h, p);
        if pe == NONE {
            return false;
        }
        let hb = b.blocks[h as usize];
        let init = b.edge_arg(pe, (self.viv & ~VPARAM) - hb.param_start);
        if !is_const(b, init) {
            return false;
        }
        let a = b.insts[t.a as usize];
        let mut off: i64 = (a.c as i32) as i64 + (t.c as i32) as i64;
        let is_sext = (a.b & (VPARAM | VFLAG)) == 0 && a.b != VNONE && b.insts[a.b as usize].op == O_SEXT;
        let ibits = type_bits(b.type_of(self.viv), ptr);
        let i0 = if is_sext {
            sign_extend(raw_const(b, init), ibits)
        } else {
            (raw_const(b, init) & mask_of(ibits)) as i64
        };
        off = off.wrapping_add(i0.wrapping_mul(scale_of(a)));
        let mut cur = a.a;
        let mut base_align: u64 = 0;
        for _ in 0..16u32 {
            if cur == VNONE || (cur & (VPARAM | VFLAG)) != 0 {
                break;
            }
            let ct = b.insts[cur as usize];
            if ct.op == O_PTRADD && ct.b == VNONE {
                off = off.wrapping_add(ct.c as i32);
                cur = ct.a;
                continue;
            }
            if ct.op == O_SLOTADDR {
                base_align = 1u64 << (b.slots[ct.a as usize].align_log2 as u64).min(12);
            } else if ct.op == O_CALL && ct.ty == T_PTR && ct.a < 64 && (self.alloc_fresh_mask >> ct.a as u64 & 1) != 0 {
                base_align = ast::pick(ptr == 8, 16u64, 8u64);
            }
            break;
        }
        if base_align < 2 {
            return false;
        }
        let g = base_align.min(req);
        return (off as u64 & g - 1) != 0;
    }

    const fn max_trips_ubound(self: &Self, b: &Body, h: u32, p: u32, ptr: u32) u64 {
        let pe = self.entry_init_edge(b, h, p);
        if pe == NONE {
            return u64::MAX;
        }
        let hb = b.blocks[h as usize];
        let init = b.edge_arg(pe, (self.viv & ~VPARAM) - hb.param_start);
        let qt = b.type_of(self.viv);
        let bits = type_bits(qt, ptr);
        let m = mask_of(bits);
        let qk = self.vqk as u64;
        if qk == 0 {
            return u64::MAX;
        }
        if !self.vrev {
            let mut max_span = u64::MAX;
            if is_const(b, self.vn) && is_const(b, init) {
                if !self.vsigned {
                    let i0 = raw_const(b, init) & m;
                    let lim = raw_const(b, self.vn) & m;
                    if lim <= i0 {
                        return if self.vne && lim < i0 {
                            u64::MAX
                        } else {
                            0u64
                        };
                    }
                    max_span = lim - i0;
                } else {
                    let i0s = sign_extend(raw_const(b, init), bits);
                    let lims = sign_extend(raw_const(b, self.vn), bits);
                    if lims <= i0s {
                        return if self.vne && lims < i0s {
                            u64::MAX
                        } else {
                            0u64
                        };
                    }
                    max_span = (lims as u64).wrapping_sub(i0s as u64);
                }
                if self.vne && max_span % qk != 0 {
                    return u64::MAX;
                }
            } else {
                let init_zero = is_const(b, init) && (raw_const(b, init) & m) == 0;
                if self.vne && (!init_zero || qk != 1) {
                    return u64::MAX;
                }
                max_span = assumed_trip_bounds(b, p, init, self.vn, self.vsigned, bits).1;
                if init_zero {
                    let vu = Self::value_ubound(b, p, self.vn, 4);
                    if vu < max_span {
                        max_span = vu;
                    }
                }
            }
            if max_span < u64::MAX {
                return max_span / qk + ast::pick(max_span % qk != 0, 1u64, 0u64);
            }
        } else if !self.vne && is_const(b, self.vn) && (raw_const(b, self.vn) & m) == 0 {
            let vu = Self::value_ubound(b, p, init, 4);
            if vu < u64::MAX && (!self.vsigned || vu <= type_max(bits, true)) {
                return vu / qk + ast::pick(vu % qk != 0, 1u64, 0u64);
            }
        }
        return u64::MAX;
    }

    pub(module) const fn const_cap(self: &Self, b: &Body, h: u32, p: u32, n: u32) u32 {
        if self.vrev || self.vlanes == 0 {
            return n;
        }
        let mut res = n;
        if h as usize < self.rem_cap.len() && self.rem_cap[h as usize] != 0 {
            let max_c = (self.rem_cap[h as usize] / self.vlanes).max(1);
            if max_c < res {
                res = max_c;
            }
        }
        let hb = b.blocks[h as usize];
        let pt = term(b, p);
        if pt.op != O_JMP {
            return res;
        }
        let init = b.edge_arg(pt.a, (self.viv & ~VPARAM) - hb.param_start);
        let qt = b.type_of(self.viv);
        let qk = self.vqk as u64;
        if !self.vsigned && is_const(b, self.vn) && is_const(b, init) {
            let m = mask_of(type_bits(qt, 8));
            let i0 = raw_const(b, init) & m;
            let lim = raw_const(b, self.vn) & m;
            if lim <= i0 {
                return 1;
            }
            let span = lim - i0;
            let trips = span / qk + ast::pick(span % qk != 0, 1u64, 0u64);
            let max_c = (trips / self.vlanes as u64).max(1);
            return if max_c < res as u64 {
                max_c as u32
            } else {
                res
            };
        }
        let (_, max_t) = assumed_trip_bounds(b, p, init, self.vn, self.vsigned, type_bits(qt, 8));
        if max_t < u64::MAX {
            let trips = max_t / qk + ast::pick(max_t % qk != 0, 1u64, 0u64);
            let max_c = (trips / self.vlanes as u64).max(1);
            return if max_c < res as u64 {
                max_c as u32
            } else {
                res
            };
        }
        return res;
    }

    pub(module) const fn vcopies(self: &Self, b: &Body, n: u32) u32 {
        let mut regs: u32 = 0;
        for r in 0..self.vred.len() {
            if !self.vord[r] {
                let rregs = (type_bytes(self.acc_ty(b, r as u32), 8) + self.vmax - 1) / self.vmax;
                regs += ast::pick(self.half16_red(r as u32), 2 * rregs, rregs);
            }
        }
        regs += 2 * self.vlmp.len() as u32 + 2 * self.vpsp.len() as u32 + self.vmdp.len() as u32;
        let mut c = n;
        if self.vaccs != 0 && regs != 0 {
            c = n.min(self.vaccs / regs).max(1);
        }
        if self.vpsp.len() != 0 {
            if self.vlanes * self.vsz > self.vmax {
                c = 1;
            } else {
                c = c.min(2);
            }
        }
        c = 1u32 << 31 - c.leading_zeros() as u32;
        for x in 0..self.vblk.len() {
            let eb = type_bytes(b.insts[self.vblk[x] as usize].ty, 8);
            while c > 1 && self.vlanes * c * eb > BLOCK_BYTES {
                c /= 2;
            }
        }
        for x in 0..self.vacc.len() {
            let t = b.insts[self.vacc[x] as usize];
            if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                let a = b.insts[t.a as usize];
                if a.op == O_PTRADD && (a.a & (VPARAM | VFLAG)) == 0 && a.a != VNONE && b.insts[a.a as usize].op == O_SLOTADDR {
                    let ssz = b.slots[b.insts[a.a as usize].a as usize].size as i64;
                    let off = (a.c as i32) as i64 + (t.c as i32) as i64;
                    let step = self.stride(b, t.a) as i64;
                    let eb = type_bytes(t.ty, 8) as i64;
                    while c > 1 && off + (self.vlanes as i64 * c as i64 - 1) * step + eb > ssz {
                        c /= 2;
                    }
                }
            }
        }
        if self.vmodk != 0 && self.vmodk % self.vlanes == 0 && self.vmodk / self.vlanes <= MOD_COPIES {
            let mc = self.vmodk / self.vlanes;
            if self.vblk.len() == 0 || mc.is_power_of_two() && mc <= c {
                return mc;
            }
        }
        while self.vmodk != 0 && c > 1 && self.vmodk % (self.vlanes * c) != 0 {
            c /= 2;
        }
        return c;
    }

    const fn plan_lanes(self: &Self) u32 {
        return (self.vbytes / self.vsz).max(ast::pick(self.vsz > 2 * self.vmin, 8 / self.vmin, 1u32));
    }

    const fn cheaper(self: &Self, b: &Body, ub: Block, ptr: u32) bool {
        let lanes = self.plan_lanes();
        let mut s: u32 = 2;
        let mut v: u32 = 2;
        for x in 0..ub.len - 1 {
            let i = ub.start + x;
            let t = b.insts[i as usize];
            let k = self.vk[x as usize];
            if k == VK_ADDR || k == VK_RADDR || k == VK_RIDX || k == VK_GADDR || k == VK_INV || k == VK_INVP || k == VK_STEP || k == VK_XIV || k == VK_MIDX || k == VK_MADDR || k == VK_ASSUME || k == 0 {
                continue;
            }
            s += 1;
            if k == VK_IDI || k == VK_TLANE {
                continue;
            }
            let ty = if t.op == O_STORE {
                b.type_of(t.b)
            } else {
                t.ty
            };
            if t.op == O_LOAD && self.vgat.contains(&i) {
                let eb = type_bytes(ty, ptr);
                v += if self.vmax >= 32 && (eb == 4 || eb == 8) {
                    lanes.min(4)
                } else {
                    2 * lanes
                };
            } else if (t.op == O_LOAD || t.op == O_STORE) && self.kind(b, self.latch, t.a) == VK_RADDR {
                v += 2;
            } else if t.op == O_STORE && self.vgat.contains(&i) {
                let eb = type_bytes(ty, ptr);
                v += if self.vmax == 64 && (eb == 4 || eb == 8) {
                    lanes.min(4)
                } else {
                    3 * lanes
                };
            } else if t.op == O_LOAD && self.stride(b, t.a) != type_bytes(ty, ptr) {
                let n = self.stride(b, t.a) / type_bytes(ty, ptr);
                let mut first = true;
                for y in ub.start..i {
                    let o = b.insts[y as usize];
                    first = first && !(o.op == O_LOAD && o.a == t.a && o.ty == t.ty);
                }
                v += if n == 3 && self.vld3 != 0 {
                    self.vld3
                } else {
                    ast::pick(first, n, 0) + ast::pick(n == 3, self.vperm3, n - 1)
                };
            } else if t.op == O_STORE && self.stride(b, t.a) != type_bytes(ty, ptr) {
                let n = self.stride(b, t.a) / type_bytes(ty, ptr);
                v += ast::pick(n == 3, 1 + self.vperm3, 2 * n - 1);
            } else if t.op == O_STORE && self.cond_store(i) != NONE {
                let cs = self.cond_store(i) as usize;
                v += if cs < self.lcb.len() && self.lcb[cs] != NONE {
                    3
                } else {
                    2
                };
            } else if t.op == O_FDIV || t.op == O_VOP && (t.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_SQRT as u32 {
                s += 4;
                v += 5;
            } else if k == VK_RED && self.vord[self.red_of(i) as usize] {
                // Ordered FP reduction cost is charged below with extraction + serial dependency latency.
                continue;
            } else if self.by_lane(b, t, ptr) {
                v += 10 * lanes;
            } else if t.op == O_CLZ && (self.vbits & type_bytes(ty, ptr)) == 0 {
                let eb = type_bytes(ty, ptr);
                v += 2 * (8 * eb).trailing_zeros() as u32 + 2 + eb.trailing_zeros() as u32;
            } else if t.op == O_POPCNT && (self.vbits >> 8 & type_bytes(ty, ptr)) == 0 {
                v += self.count_cost(type_bytes(ty, ptr), lanes * type_bytes(ty, ptr));
                if !self.vpopcnt {
                    s += 11;
                }
            } else if t.op == O_MUL && type_bytes(ty, ptr) == 8 && is_int(ty) && self.vid[x as usize] == 0 {
                if is_const(b, t.b) {
                    let k = raw_const(b, t.b);
                    let (_, sq, how) = mul_split(k);
                    v += if how == 1 {
                        1
                    } else if how != 0 {
                        2 + (sq != 0) as u32
                    } else {
                        6 + 2 * (k >> 32 != 0) as u32
                    };
                } else if self.vpred && lanes * 8 == 64 {
                    v += 1;
                } else {
                    v += 10;
                }
            } else if k == VK_LM {
                let iw = type_bytes(b.type_of(self.viv), ptr);
                let vw = type_bytes(ty, ptr);
                v += 6 + ast::pick(iw > vw, 2u32, 0u32);
            } else if k == VK_PSCAN {
                let ps = self.pscan_of(i) as usize;
                let stages = lanes.trailing_zeros() as u32;
                let eb = type_bytes(ty, ptr);
                let op_cost: u32 = if self.vpsrel[ps] != 0 {
                    ast::pick(eb <= 4, 1u32, 2u32)
                } else {
                    1u32
                };
                let step_cost: u32 = if self.vpsstep[ps] != 0 {
                    if (self.vsat & eb as u8) != 0 {
                        1u32
                    } else {
                        op_cost + 1
                    }
                } else {
                    0u32
                };
                let already = self.vps_nint[ps];
                let fold_cost = (self.vps_llen[ps] - 1) * op_cost;
                let total = fold_cost + stages * (1 + op_cost + step_cost) + op_cost + step_cost + 1 + self.vpsexcl[ps] as u32;
                v += ast::pick(total > already, total - already, 0u32);
            } else if k == VK_MOD {
                v += 3;
            } else {
                v += 1;
            }
        }
        for r in 0..self.vord.len() {
            if self.vord[r] {
                let eb = type_bytes(b.params[(self.vred[r] & ~VPARAM) as usize], ptr);
                // Account for serial per-lane extract + dependent FP add + lost FMA,
                // plus cross-lane 128-bit extract penalty on >16B vectors.
                let per_lane = ast::pick(lanes * eb > 16, 8u32, 6u32);
                v += per_lane * lanes;
            }
        }
        return v < s * lanes;
    }

    const fn group_start(self: &Self, b: &Body, t: Inst, step: u32) bool {
        let eb = type_bytes(t.ty, 8);
        let mut lo = (t.c as i32) as i64;
        for y in 0..self.vacc.len() {
            let o = b.insts[self.vacc[y] as usize];
            let d = (t.c as i32) as i64 - (o.c as i32) as i64;
            if o.op == O_LOAD && o.a == t.a && o.ty == t.ty && d > 0 && d < step as i64 && d % eb as i64 == 0 {
                lo = lo.min(o.c as i32);
            }
        }
        let a = b.insts[t.a as usize];
        return (lo + (a.c as i32) as i64) % step as i64 == 0;
    }

    const fn store_groups(self: &Self, b: &Body) bool {
        for x in 0..self.vacc.len() {
            let s = b.insts[self.vacc[x] as usize];
            if !self.strided_store(b, s) {
                continue;
            }
            let ty = b.type_of(s.b);
            let eb = type_bytes(ty, 8);
            let n = self.stride(b, s.a) / eb;
            let mut lo = (s.c as i32) as i64;
            for y in 0..self.vacc.len() {
                let o = b.insts[self.vacc[y] as usize];
                if o.op == O_STORE && o.a == s.a {
                    lo = lo.min(o.c as i32);
                }
            }
            let mut seen: u32 = 0;
            let mut last: u32 = 0;
            for y in 0..self.vacc.len() {
                let o = b.insts[self.vacc[y] as usize];
                if o.a == s.a && o.op == O_STORE {
                    last = last.max(self.vacc[y]);
                }
            }
            for y in 0..self.vacc.len() {
                let o = b.insts[self.vacc[y] as usize];
                if o.a != s.a {
                    continue;
                }
                if o.op == O_LOAD {
                    let lo_o = (o.c as i32) as i64;
                    for z in 0..self.vacc.len() {
                        let w = b.insts[self.vacc[z] as usize];
                        let lo_w = (w.c as i32) as i64;
                        if self.vacc[y] < last && w.a == s.a && w.op == O_STORE && self.vacc[z] < self.vacc[y] && lo_o < lo_w + eb as i64 && lo_w < lo_o + type_bytes(
                            o.ty,
                            8,
                        ) as i64 {
                            return false;
                        }
                    }
                    continue;
                }
                let d = (o.c as i32) as i64 - lo;
                if o.op != O_STORE || b.type_of(o.b) != ty || d % eb as i64 != 0 || d / eb as i64 >= n as i64 || (seen >> (d / eb as i64) as u32 & 1) != 0 {
                    return false;
                }
                seen |= 1u32 << (d / eb as i64) as u32;
            }
            if seen != (1u32 << n) - 1 {
                return false;
            }
        }
        return true;
    }

    pub(module) const fn strided_store(self: &Self, b: &Body, s: Inst) bool {
        return s.op == O_STORE && !self.vone && b.insts[s.a as usize].op == O_PTRADD && self.stride(b, s.a) != type_bytes(
            b.type_of(s.b),
            8,
        );
    }

    pub(module) fn counted(self: &mut Self, b: &Body, h: u32, u: u32) bool {
        return self.lblocks.len() == 2 && u != h && self.counted_by(b, h, u, u);
    }

    pub(module) fn header_counts(self: &mut Self, b: &Body, h: u32) bool {
        let hb = b.blocks[h as usize];
        let t = term(b, h);
        if (hb.flags & BLOCK_NOVEC) != 0 {
            return self.no("its header is marked `novec`", 0);
        }
        if hb.len == 2 {
            if t.op != O_BR || (t.a & (VPARAM | VFLAG)) != 0 || t.a != hb.start {
                return self.no("its header does more than test the counter", 0);
            }
            return b.insts[t.a as usize].op == O_ICMP;
        }
        if hb.len < 2 || hb.len > 64 || t.op != O_BR || (t.a & (VPARAM | VFLAG)) != 0 || t.a < hb.start || t.a >= hb.start + hb.len - 1 || b.insts[t.a as usize].op != O_ICMP {
            return self.no("its header does more than test the counter", 0);
        }
        let mut mask: u64 = 0;
        for i in hb.start..hb.start + hb.len - 1 {
            if b.insts[i as usize].op == O_ASSUME {
                mask |= 1u64 << (i - hb.start) as u64;
            }
        }
        if mask == 0 {
            return self.no("its header does more than test the counter", 0);
        }
        let mut x = hb.len - 1;
        while x > 0 {
            x -= 1;
            let i = hb.start + x;
            if i == t.a || (mask & 1u64 << x as u64) != 0 {
                continue;
            }
            if !cf_pure(b, b.insts[i as usize]) {
                return self.no("its header does more than test the counter", 0);
            }
            for j in i + 1..hb.start + hb.len {
                self.outside_uses(b, b.insts[j as usize]);
                if self.uses.contains(&i) || self.uses.contains(&(i | VFLAG)) {
                    if j == hb.start + hb.len - 1 || (mask & 1u64 << (j - hb.start) as u64) == 0 {
                        return self.no("its header does more than test the counter", 0);
                    }
                }
            }
            for k in 0..b.blocks.len() {
                if k as u32 == h {
                    continue;
                }
                let bk = b.blocks[k];
                for j in bk.start..bk.start + bk.len {
                    self.outside_uses(b, b.insts[j as usize]);
                    if self.uses.contains(&i) || self.uses.contains(&(i | VFLAG)) {
                        return self.no("its header does more than test the counter", 0);
                    }
                }
            }
            mask |= 1u64 << x as u64;
        }
        return true;
    }

    pub(module) fn counted_by(self: &mut Self, b: &Body, h: u32, e: u32, u: u32) bool {
        let hb = b.blocks[h as usize];
        let t = term(b, h);
        if !self.header_counts(b, h) {
            return false;
        }
        if b.edge_target(t.b) != e && b.edge_target(t.c) != e {
            return self.no("its header does more than test the counter", 0);
        }
        let ci = b.insts[t.a as usize];
        let in_taken = b.edge_target(t.b) == e;
        if b.edge_nargs(ast::pick(in_taken, t.b, t.c)) != 0 {
            return false;
        }
        let pa = (ci.a & VPARAM) != 0 && (ci.a & ~VPARAM) >= hb.param_start && (ci.a & ~VPARAM) < hb.param_start + hb.param_len as u32;
        let pb = (ci.b & VPARAM) != 0 && (ci.b & ~VPARAM) >= hb.param_start && (ci.b & ~VPARAM) < hb.param_start + hb.param_len as u32;
        let za = is_const(b, ci.a) && raw_const(b, ci.a) == 0;
        let zb = is_const(b, ci.b) && raw_const(b, ci.b) == 0;
        let nz_a = pa && zb && (in_taken && (ci.aux == C_NE || ci.aux == C_UGT) || !in_taken && (ci.aux == C_EQ || ci.aux == C_ULE));
        let nz_b = pb && za && (in_taken && (ci.aux == C_NE || ci.aux == C_ULT) || !in_taken && (ci.aux == C_EQ || ci.aux == C_UGE));
        let sg_a = pa && zb && (in_taken && ci.aux == C_SGT || !in_taken && ci.aux == C_SLE);
        let sg_b = pb && za && (in_taken && ci.aux == C_SLT || !in_taken && ci.aux == C_SGE);
        self.vrev = false;
        self.vne = false;
        self.vexit = false;
        if nz_a || nz_b || sg_a || sg_b {
            let q = ast::pick(nz_a || sg_a, ci.a, ci.b);
            let qt = b.params[(q & ~VPARAM) as usize];
            let tu = term(b, u);
            let mut back = NONE;
            if tu.op == O_JMP && b.edge_target(tu.a) == h {
                back = tu.a;
            } else if tu.op == O_BR && (tu.a & (VPARAM | VFLAG)) == 0 && tu.a != VNONE && e == u {
                let tb = b.edge_target(tu.b);
                let tc = b.edge_target(tu.c);
                if tb == h && !self.inl[tc as usize] || tc == h && !self.inl[tb as usize] {
                    back = ast::pick(tb == h, tu.b, tu.c);
                }
            }
            if is_int(qt) && qt != T_I128 && back != NONE {
                let nx = b.edge_arg(back, (q & ~VPARAM) - hb.param_start);
                if (nx & (VPARAM | VFLAG)) == 0 && down_by_one(b, b.insts[nx as usize], q) {
                    self.viv = q;
                    self.vn = ast::pick(nz_a || sg_a, ci.b, ci.a);
                    self.vsigned = sg_a || sg_b;
                    self.vrev = true;
                    if tu.op == O_BR {
                        self.vexit = true;
                        self.vback = back;
                        self.vxc = tu.a;
                        self.vxs = back == tu.b;
                    }
                    return true;
                }
            }
        }
        let ne = in_taken && ci.aux == C_NE || !in_taken && ci.aux == C_EQ;
        self.vne = ne;
        let (q, n, cond) = loop_lt_cmp(ci, in_taken, ne, pa);
        if q == VNONE {
            return self.no("its test is no `i < n`", ci.op);
        }
        if (q & VPARAM) == 0 || (q & ~VPARAM) < hb.param_start || (q & ~VPARAM) >= hb.param_start + hb.param_len as u32 || n == VNONE || self.defined_in(
            n,
        ) {
            return self.no("its test is no `i < n` of a counter and a bound from outside it", 0);
        }
        let qt = b.params[(q & ~VPARAM) as usize];
        let tu = term(b, u);
        if !is_int(qt) || qt == T_I128 {
            return false;
        }
        self.vexit = false;
        if tu.op == O_BR && (tu.a & (VPARAM | VFLAG)) == 0 && tu.a != VNONE && e == u {
            let tb = b.edge_target(tu.b);
            let tc = b.edge_target(tu.c);
            if tb == h && !self.inl[tc as usize] || tc == h && !self.inl[tb as usize] {
                self.vexit = true;
                self.vback = ast::pick(tb == h, tu.b, tu.c);
                self.vxc = tu.a;
                self.vxs = tb == h;
            }
        }
        if !self.vexit && (tu.op != O_JMP || b.edge_target(tu.a) != h) {
            return false;
        }
        self.viv = q;
        self.vn = n;
        self.vsigned = cond == C_SLT;
        return true;
    }

    // Classifies instruction `t` inside a candidate vectorized loop into its vectorization role
    // (`VK_XIV`, `VK_RIDX`, `VK_ADDR`/`VK_GADDR`/`VK_RADDR`/`VK_MADDR`, `VK_INVP`, `VK_INV`,
    // `VK_LANE`, `VK_MASK`, `VK_STORE`, `VK_IDI`, or `0` when unsupported). Validates lane widths,
    // supported stride multiples, non-volatile memory ops, and target conversion/compare legality.
    const fn vclass(self: &mut Self, b: &Body, ptr: u32, u: u32, idx: u32, t: Inst) u8 {
        let op = t.op;
        if (op == O_ZEXT || op == O_SEXT) && t.a == self.viv && !self.vone && !self.vrev && type_bytes(t.ty, ptr) == ptr && (op == O_ZEXT || self.vsigned) {
            return VK_XIV;
        }
        if op == O_SUB && t.b == self.viv && !self.defined_in(t.a) && !self.vone && !self.vrev && type_bytes(t.ty, ptr) == ptr && type_bytes(
            b.type_of(t.a),
            ptr,
        ) == ptr {
            return VK_RIDX;
        }
        if op == O_PTRADD {
            let invp = self.defined_in(t.a) && self.kind(b, u, t.a) == VK_INVP;
            if t.a == VNONE || self.defined_in(t.a) && !invp {
                return 0;
            }
            if !invp && self.kind(b, u, t.b) == VK_MIDX && scale_of(t) != 0 {
                return VK_MADDR;
            }
            if !invp && self.kind(b, u, t.b) == VK_RIDX && scale_of(t) != 0 && self.vqk == 1 {
                return VK_RADDR;
            }
            let iv = t.b == self.viv && (type_bytes(b.type_of(t.b), ptr) == ptr || self.vsigned);
            let step_down = self.vrev && t.b == self.vstep && self.vstep != VNONE && type_bytes(b.type_of(t.b), ptr) == ptr;
            return if (iv || step_down || self.kind(b, u, t.b) == VK_XIV) && scale_of(t) != 0 {
                VK_ADDR
            } else if !invp && self.kind(b, u, t.b) == VK_LANE && is_int(b.type_of(t.b)) {
                VK_GADDR
            } else {
                0
            };
        }
        if self.vone && (op == O_SEXT || op == O_ZEXT || op == O_TRUNC) && is_int(t.ty) && t.ty != T_I128 && self.lane_size(
            t.ty,
            ptr,
        ) {
            return self.lane_operands(b, u, t, true);
        }
        if !self.vone && (op == O_ZEXT || op == O_SEXT) && self.kind(b, u, t.a) == VK_MASK && is_int(t.ty) && t.ty != T_I128 && self.lane_size(
            t.ty,
            ptr,
        ) {
            return VK_LANE;
        }
        if !self.vone && self.vops != 0 && op >= O_SEXT && op <= O_UITOFP && t.ty != T_I128 && b.type_of(t.a) != T_I128 && vconv_ok(
            op,
            b.type_of(t.a),
            t.ty,
            ptr,
            self.vmax,
        ) && self.lane_size(b.type_of(t.a), ptr) && self.lane_size(t.ty, ptr) {
            return self.lane_operands(b, u, t, true);
        }
        if op == O_BITCAST && (is_int(t.ty) && t.ty != T_I128 || is_float(t.ty)) && (is_int(b.type_of(t.a)) && b.type_of(
            t.a,
        ) != T_I128 || is_float(b.type_of(t.a))) && type_bytes(t.ty, ptr) == type_bytes(b.type_of(t.a), ptr) && self.lane_size(
            t.ty,
            ptr,
        ) {
            return self.lane_operands(b, u, t, true);
        }
        if op == O_ICONST && is_int(t.ty) && t.ty != T_I128 {
            if !self.vone && t.ty == T_I8 && (raw_const(b, idx) & 0xFF) == 1 && self.mask_not_const(b, u, idx) {
                return VK_IDI;
            }
            return ast::pick(self.lane_size(t.ty, ptr), VK_INV, 0);
        }
        if op == O_LOAD && t.ty == T_PTR && !self.vone && !self.vexit && !self.defined_in(t.a) && (t.aux & MEM_VOLATILE) == 0 {
            return VK_INVP;
        }
        if op == O_LOAD && !self.defined_in(t.a) && (t.aux & MEM_VOLATILE) == 0 && is_int(t.ty) && t.ty != T_I128 || op == O_LOAD && !self.defined_in(
            t.a,
        ) && (t.aux & MEM_VOLATILE) == 0 && is_float(t.ty) {
            return ast::pick(self.lane_size(t.ty, ptr), VK_INV, 0);
        }
        if op == O_LOAD || op == O_STORE {
            let ty = if op == O_LOAD {
                t.ty
            } else {
                b.type_of(t.b)
            };
            let ka = self.kind(b, u, t.a);
            let eb = type_bytes(ty, ptr);
            if (t.aux & MEM_VOLATILE) != 0 || is_vec(ty) || ty == T_PTR || !self.lane_size(ty, ptr) || ka != VK_ADDR && ka != VK_GADDR && ka != VK_RADDR && ka != VK_MADDR {
                return 0;
            }
            if ka == VK_MADDR && scale_of(b.insts[t.a as usize]) != eb {
                return 0;
            }
            if ka == VK_RADDR && scale_of(b.insts[t.a as usize]) != eb {
                return 0;
            }
            if ka == VK_ADDR {
                let step = self.stride(b, t.a);
                let s = step / eb;
                let three = s == 3 && self.vperm3 != 0 && !self.vrev;
                if step != eb && !self.vone && !(step % eb == 0 && (s == 2 || s == 4 || three || op == O_LOAD && (s == 8 || s == 16))) {
                    return 0;
                }
                if op == O_LOAD {
                    self.vstrided = self.vstrided || step != eb && !self.vone;
                } else {
                    self.vgroups = self.vgroups || step != eb && !self.vone;
                }
            }
            if op == O_LOAD {
                return VK_LANE;
            }
            return ast::pick(
                self.kind(b, u, t.b) == VK_LANE || self.kind(b, u, t.b) == VK_INV || !self.defined_in(t.b) || self.kind(
                    b,
                    u,
                    t.b,
                ) == VK_MASK && b.type_of(t.b) == T_I8,
                VK_STORE,
                0,
            );
        }
        if op == O_ICMP || op == O_FCMP {
            let ot = b.type_of(t.a);
            if !(is_int(ot) && ot != T_I128 || is_float(ot)) || !self.vcmp_supported(
                op,
                t.aux,
                ot,
                t.a == t.b,
                !self.vone,
            ) || !self.lane_size(ot, ptr) {
                return 0;
            }
            let k = self.lane_operands(b, u, t, false);
            if k != 0 && !self.vone && (t.a == self.viv || t.b == self.viv) {
                self.vctr = true;
            }
            return k;
        }
        if (op == O_AND || op == O_OR || op == O_XOR) && self.kind(b, u, t.a) == VK_MASK && self.kind(b, u, t.b) == VK_MASK {
            return VK_MASK;
        }
        if op == O_XOR && t.ty == T_I8 && (self.kind(b, u, t.a) == VK_MASK && is_const(b, t.b) && (raw_const(b, t.b) & 0xFF) == 1 || self.kind(
            b,
            u,
            t.b,
        ) == VK_MASK && is_const(b, t.a) && (raw_const(b, t.a) & 0xFF) == 1) {
            return VK_MASK;
        }
        if op == O_SELECT {
            let kc = self.kind(b, u, t.a);
            if kc != VK_MASK && self.defined_in(t.a) || !(is_int(t.ty) && t.ty != T_I128 || is_float(t.ty)) || !self.lane_size(
                t.ty,
                ptr,
            ) {
                return 0;
            }
            let ks = self.kind(b, u, t.b);
            let kt = self.kind(b, u, t.c);
            let os = ks == VK_LANE || ks == VK_INV || !self.defined_in(t.b);
            let ot = kt == VK_LANE || kt == VK_INV || !self.defined_in(t.c);
            return ast::pick((kc == VK_MASK || ks == VK_LANE || kt == VK_LANE) && os && ot, VK_LANE, 0);
        }
        if op >= O_SDIV && op <= O_UREM {
            if !is_int(t.ty) || !by_constant(b, t) || !self.lane_size(t.ty, ptr) || !self.vone && (self.vmulh & type_bytes(
                t.ty,
                ptr,
            ) as u8) == 0 {
                return 0;
            }
            return self.lane_operands(b, u, t, false);
        }
        let shift = (op == O_SHL || op == O_LSHR || op == O_ASHR) && self.vops != 0 && !self.vone;
        let mark = op == O_SECRET || op == O_PUBLIC;
        let dead_ovf = (op == O_ADDO || op == O_SUBO) && !self.vone && !self.flag_used(b, u, idx);
        let int_op = op == O_ADD || op == O_SUB || dead_ovf || op == O_AND || op == O_OR || op == O_XOR || op == O_NEG || op == O_NOT || op == O_MUL || shift || mark;
        if op == O_CALL && !self.vone && t.a as usize < self.vfn.len() && self.vfn[t.a as usize] != 0 && is_float(t.ty) && self.lane_size(
            t.ty,
            ptr,
        ) {
            let mut lane = false;
            for q in 0..t.aux as u32 {
                let a = b.pool[(t.c + q) as usize];
                let k = self.kind(b, u, a);
                if b.type_of(a) != t.ty || k != VK_LANE && k != VK_INV && self.defined_in(a) {
                    return 0;
                }
                lane = lane || k == VK_LANE;
            }
            return ast::pick(lane, VK_LANE, 0);
        }
        if op == O_FMA && self.vfma && !self.vone && self.lane_size(t.ty, ptr) {
            let ops = [t.a, t.b, t.c];
            let mut lane = false;
            for q in 0..3usize {
                let k = self.kind(b, u, ops[q]);
                if k != VK_LANE && k != VK_INV && self.defined_in(ops[q]) {
                    return 0;
                }
                lane = lane || k == VK_LANE;
            }
            return ast::pick(lane, VK_LANE, 0);
        }
        if (op == O_CLZ || op == O_POPCNT || op == O_BSWAP) && !self.vone {
            if !is_int(t.ty) || t.ty == T_I128 || !self.lane_size(t.ty, ptr) {
                return 0;
            }
            let eb = type_bytes(t.ty, ptr);
            let native = (self.vbits >> bit_shift(op) & eb) != 0;
            let smear = op == O_CLZ && eb <= 2 && self.vops != 0 && (self.vbits >> 8 & eb) != 0;
            if !native && !smear && (op != O_POPCNT || eb > 1 && self.vpopcnt && !self.vtbl) {
                return 0;
            }
            return self.lane_operands(b, u, t, true);
        }
        let float_op = op >= O_FADD && op <= O_FNEG || op == O_FSQRT;
        if !(is_int(t.ty) && t.ty != T_I128 && int_op || is_float(t.ty) && float_op) || !self.lane_size(t.ty, ptr) {
            return 0;
        }
        if op == O_MUL && type_bytes(t.ty, ptr) == 8 && !self.vone && !(is_const(b, t.b) && (mul_split(
            raw_const(b, t.b),
        ).2 != 0 || (self.vmulh & 4) != 0) || !is_const(b, t.b) && ((self.vmulh & 4) != 0 || self.vpred && self.vmax == 64)) {
            return 0;
        }
        let k = self.lane_operands(b, u, t, op == O_NEG || op == O_NOT || op == O_FNEG || op == O_FSQRT || mark);
        if k != 0 && !self.vone && (t.a == self.viv || t.b == self.viv) {
            self.vctr = true;
        }
        return k;
    }

    const fn vcmp_supported(self: &Self, op: u8, c: u16, ot: u8, same_ab: bool, vec_cmp: bool) bool {
        if op == O_FCMP {
            return vcmp_ok(c, ot) || c == C_UNO && same_ab;
        }
        if !vcmp_ok(c, ot) {
            return false;
        }
        return !(vec_cmp && self.vops == VOPS_SOME && self.vmsk && self.vmax < 32 && ot == T_I64 && c != C_EQ && c != C_NE);
    }

    const fn lane_operands(self: &Self, b: &Body, u: u32, t: Inst, unary: bool) u8 {
        let ka = self.ctr_kind(b, u, t, t.a);
        let kb = if unary {
            0u8
        } else {
            self.ctr_kind(b, u, t, t.b)
        };
        let la = ka == VK_LANE;
        let lb = kb == VK_LANE;
        let oa = la || ka == VK_INV || !self.defined_in(t.a);
        let ob = unary || lb || kb == VK_INV || !self.defined_in(t.b);
        return if !((la || lb || ka == VK_INV || kb == VK_INV) && oa && ob) {
            0
        } else if t.op == O_ICMP || t.op == O_FCMP {
            VK_MASK
        } else {
            VK_LANE
        };
    }

    const fn ctr_kind(self: &Self, b: &Body, u: u32, t: Inst, v: Value) u8 {
        let ty = ast::pick(t.op == O_ICMP, b.type_of(v), t.ty);
        if !self.vone && v == self.viv && v != VNONE && b.type_of(v) == ty && (type_bytes(ty, 8) < self.vptr || t.op != O_ADD && t.op != O_SUB) {
            return VK_LANE;
        }
        return self.kind(b, u, v);
    }

    pub(module) const fn lane_size(self: &mut Self, ty: u8, ptr: u32) bool {
        let n = type_bytes(ty, ptr);
        if n == 0 || n > 8 {
            return false;
        }
        if self.vsz == 0 {
            self.vsz = n;
            self.vmin = n;
        }
        if self.vsz == n && self.vmin == n || self.vone {
            return true;
        }
        let lo = self.vmin.min(n);
        let hi = self.vsz.max(n);
        if self.vops == 0 || hi > 8 * lo {
            return false;
        }
        self.vmin = lo;
        self.vsz = hi;
        return true;
    }

    fn idioms(self: &mut Self, b: &Body, h: u32, u: u32) {
        let ub = b.blocks[u as usize];
        for i in ub.start..ub.start + ub.len - 1 {
            let t = b.insts[i as usize];
            if t.op == O_MUL && is_int(t.ty) && type_bytes(t.ty, 8) <= 8 {
                let _ = self.mul_wide(b, u, i, t);
                continue;
            }
            if t.op != O_SELECT || !is_int(t.ty) || type_bytes(t.ty, 8) > 8 {
                continue;
            }
            if (t.a & VFLAG) != 0 {
                let _ = self.sat_ovf(b, u, i, t);
            } else if self.in_body(b, u, t.a) && !self.sat_sum(b, u, i, t) {
                let _ = self.abs_diff(b, h, u, i, t);
            }
        }
    }

    fn sat_ovf(self: &mut Self, b: &Body, u: u32, i: u32, t: Inst) bool {
        let n = type_bytes(t.ty, 8);
        if (self.vsat & n as u8) == 0 || (t.a & VFLAG) == 0 || t.c != (t.a & ~VFLAG) || !self.in_body(b, u, t.c) {
            return false;
        }
        let o = b.insts[t.c as usize];
        let sg = (o.aux & OV_SIGNED) != 0;
        if o.op != O_ADDO && o.op != O_SUBO || o.ty != t.ty {
            return false;
        }
        let add = o.op == O_ADDO;
        let top = mask_of(8 * n);
        let min = 1u64 << (8 * n - 1) as u64;
        let mut parts = Vector::<Value>::with_capacity(4);
        parts.push(t.a);
        parts.push(t.c);
        if !sg {
            if !is_const(b, t.b) || (raw_const(b, t.b) & top) != ast::pick(add, top, 0) {
                return false;
            }
        } else {
            if (t.b & (VPARAM | VFLAG)) != 0 || !self.in_body(b, u, t.b) {
                return false;
            }
            let m = b.insts[t.b as usize];
            let want = ast::pick(add, min - 1, min);
            if m.op == O_XOR {
                let (sh, k) = ast::pick(is_const(b, m.b), (m.a, m.b), (m.b, m.a));
                if !is_const(b, k) || (raw_const(b, k) & top) != want || (sh & (VPARAM | VFLAG)) != 0 || !self.in_body(
                    b,
                    u,
                    sh,
                ) {
                    return false;
                }
                let st = b.insts[sh as usize];
                if st.op != O_ASHR || st.a != o.b || !is_const(b, st.b) || raw_const(b, st.b) != (8 * n - 1) as u64 || self.reads(
                    b,
                    u,
                    t.b,
                ) != 1 || self.reads(b, u, sh) != 1 {
                    return false;
                }
                parts.push(t.b);
                parts.push(sh);
            } else if m.op != O_SELECT || (m.a & (VPARAM | VFLAG)) != 0 || !self.in_body(b, u, m.a) || !is_const(b, m.b) || !is_const(
                b,
                m.c,
            ) {
                return false;
            }
        }
        if sg && b.insts[t.b as usize].op == O_SELECT {
            let m = b.insts[t.b as usize];
            let c = b.insts[m.a as usize];
            let (rel, other) = if c.a == o.b && is_const(b, c.b) && (raw_const(b, c.b) & top) == 0 {
                (c.aux, c.a)
            } else if c.b == o.b && is_const(b, c.a) && (raw_const(b, c.a) & top) == 0 {
                (mirror(c.aux), c.b)
            } else {
                (NONE16, VNONE)
            };
            let pos = rel == C_SGT || rel == C_SGE;
            let neg = rel == C_SLT || rel == C_SLE;
            let (kp, kn) = if pos {
                (raw_const(b, m.b) & top, raw_const(b, m.c) & top)
            } else {
                (raw_const(b, m.c) & top, raw_const(b, m.b) & top)
            };
            let want = ast::pick(add, min - 1, min);
            if c.op != O_ICMP || other == VNONE || !pos && !neg || kp != want || kn != ast::pick(add, min, min - 1) || self.reads(
                b,
                u,
                t.b,
            ) != 1 || self.reads(b, u, m.a) != 1 {
                return false;
            }
            parts.push(t.b);
            parts.push(m.a);
        }
        if self.reads(b, u, t.c) != 1 || self.reads(b, u, t.a) != 1 || !self.lane_operand(b, u, o.a) || !self.lane_operand(
            b,
            u,
            o.b,
        ) {
            return false;
        }
        let x = (i - b.blocks[u as usize].start) as usize;
        self.vid[x] = if !sg && add {
            ID_SAT
        } else if !sg {
            ID_SATU_SUB
        } else if add {
            ID_SATS_ADD
        } else {
            ID_SATS_SUB
        };
        self.vida[x] = o.a;
        self.vidb[x] = o.b;
        self.vidk[x] = 0;
        self.idiom_parts(b, u, parts[0..parts.len()]);
        return true;
    }

    const fn lane_operand(self: &Self, b: &Body, u: u32, v: Value) bool {
        return v != VNONE && (v & VFLAG) == 0 && (self.in_body(b, u, v) || !self.defined_in(v)) && !is_const(b, v);
    }

    fn sat_sum(self: &mut Self, b: &Body, u: u32, i: u32, t: Inst) bool {
        let n = type_bytes(t.ty, 8);
        let top = mask_of(8 * n);
        let c = b.insts[t.a as usize];
        if (self.vsat & n as u8) == 0 || c.op != O_ICMP {
            return false;
        }
        let (sv, kc, rel) = if is_const(b, c.b) {
            (c.a, raw_const(b, c.b), c.aux)
        } else if is_const(b, c.a) {
            (c.b, raw_const(b, c.a), mirror(c.aux))
        } else {
            return false;
        };
        let over = rel == C_UGT && kc == top || rel == C_UGE && kc == top + 1;
        let under = rel == C_ULE && kc == top || rel == C_ULT && kc == top + 1;
        let (sat, tr) = if over {
            (t.b, t.c)
        } else if under {
            (t.c, t.b)
        } else {
            return false;
        };
        if !is_const(b, sat) || (raw_const(b, sat) & top) != top || !self.in_body(b, u, tr) || !self.in_body(b, u, sv) {
            return false;
        }
        let trt = b.insts[tr as usize];
        let st = b.insts[sv as usize];
        if st.op != O_ADD || !is_int(st.ty) || type_bytes(st.ty, 8) <= n || type_bytes(st.ty, 8) > 8 {
            return false;
        }
        let (oka, xa, ka) = self.narrow_of(b, u, st.a, t.ty, top);
        let (okb, xb, kb) = self.narrow_of(b, u, st.b, t.ty, top);
        let trunc = trt.op == O_TRUNC && trt.a == sv;
        let narrow = trt.op == O_ADD && trt.ty == t.ty && (same_lane(b, trt.a, xa, ka, top) && same_lane(
            b,
            trt.b,
            xb,
            kb,
            top,
        ) || same_lane(b, trt.a, xb, kb, top) && same_lane(b, trt.b, xa, ka, top));
        if !oka || !okb || xa == VNONE && xb == VNONE || !trunc && !narrow || self.reads(b, u, sv) != 1 + trunc as u32 || self.reads(
            b,
            u,
            t.a,
        ) != 1 || self.reads(b, u, tr) != 1 {
            return false;
        }
        let x = (i - b.blocks[u as usize].start) as usize;
        self.vid[x] = ID_SAT;
        self.vida[x] = ast::pick(xa == VNONE, xb, xa);
        self.vidb[x] = ast::pick(xa == VNONE, xa, xb);
        self.vidk[x] = ast::pick(xa == VNONE, ka, kb);
        let parts = [t.a, tr, sv, st.a, st.b];
        self.idiom_parts(b, u, parts[0..5]);
        return true;
    }

    fn narrow_of(self: &mut Self, b: &Body, u: u32, v: Value, ty: u8, top: u64) (bool, Value, u64) {
        if is_const(b, v) {
            let k = raw_const(b, v) & mask_of(type_bits(b.type_of(v), 8));
            return (k <= top, VNONE, k);
        }
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return (false, VNONE, 0u64);
        }
        let t = b.insts[v as usize];
        let ok = t.op == O_ZEXT && b.type_of(t.a) == ty && (!self.in_body(b, u, v) || self.reads(b, u, v) == 1);
        return (ok, t.a, 0u64);
    }

    fn abs_diff(self: &mut Self, b: &Body, h: u32, u: u32, i: u32, t: Inst) bool {
        let m = type_bytes(t.ty, 8);
        let neg1 = mask_of(8 * m);
        let c = b.insts[t.a as usize];
        if c.op != O_ICMP {
            return false;
        }
        let (d, kc, rel) = if is_const(b, c.b) {
            (c.a, raw_const(b, c.b) & neg1, c.aux)
        } else if is_const(b, c.a) {
            (c.b, raw_const(b, c.a) & neg1, mirror(c.aux))
        } else {
            return false;
        };
        let below = rel == C_SLT && kc == 0 || rel == C_SLE && kc == neg1;
        let above = rel == C_SGT && kc == neg1 || rel == C_SGE && kc == 0;
        let (ng, ps) = if below {
            (t.b, t.c)
        } else if above {
            (t.c, t.b)
        } else {
            return false;
        };
        if ps != d || !self.in_body(b, u, ng) || !self.in_body(b, u, d) {
            return false;
        }
        let nt = b.insts[ng as usize];
        let dt = b.insts[d as usize];
        let swapped = dt.op == O_SUB && nt.op == O_SUB && nt.ty == t.ty && nt.a == dt.b && nt.b == dt.a;
        let negated = swapped || nt.op == O_SUB && nt.b == d && is_const(b, nt.a) && (raw_const(b, nt.a) & neg1) == 0 || nt.op == O_NEG && nt.a == d;
        if !negated || dt.op != O_SUB || dt.ty != t.ty || (dt.a & (VPARAM | VFLAG)) != 0 || (dt.b & (VPARAM | VFLAG)) != 0 || dt.a == dt.b || dt.a == VNONE || dt.b == VNONE {
            return false;
        }
        let ea = b.insts[dt.a as usize];
        let eb = b.insts[dt.b as usize];
        if ea.op != O_ZEXT && ea.op != O_SEXT || eb.op != ea.op {
            return false;
        }
        let ty = b.type_of(ea.a);
        let n = type_bytes(ty, 8);
        if b.type_of(eb.a) != ty || !is_int(ty) || n >= m || (self.vabsd & n as u8) == 0 {
            return false;
        }
        let want_e = ast::pick(swapped, 2u32, 1u32);
        let want_d = ast::pick(swapped, 2u32, 3u32);
        if self.in_body(b, u, dt.a) && self.reads(b, u, dt.a) != want_e || self.in_body(b, u, dt.b) && self.reads(
            b,
            u,
            dt.b,
        ) != want_e {
            return false;
        }
        if self.reads(b, u, d) != want_d || self.reads(b, u, ng) != 1 || self.reads(b, u, t.a) != 1 {
            return false;
        }
        let ub = b.blocks[u as usize];
        let hb = b.blocks[h as usize];
        for j in ub.start..ub.start + ub.len {
            let r = b.insts[j as usize];
            self.outside_uses(b, r);
            if !self.uses.contains(&i) {
                continue;
            }
            let pa = ast::pick(r.a == i, r.b, r.a);
            let hp = (pa & VPARAM) != 0 && (pa & ~VPARAM) >= hb.param_start && (pa & ~VPARAM) < hb.param_start + hb.param_len as u32;
            if r.op == O_TRUNC && r.ty == ty {
                continue;
            }
            if r.op != O_ADD || r.a == r.b || !hp || self.wide_lanes(n, m) == 0 {
                return false;
            }
        }
        let x = (i - ub.start) as usize;
        self.vid[x] = ast::pick(ea.op == O_SEXT, ID_ABSDS, ID_ABSD);
        self.vida[x] = ea.a;
        self.vidb[x] = eb.a;
        let parts = [t.a, ng, d, dt.a, dt.b];
        self.idiom_parts(b, u, parts[0..5]);
        for j in ub.start..ub.start + ub.len - 1 {
            let r = b.insts[j as usize];
            if r.op == O_TRUNC && r.a == i {
                self.vk[(j - ub.start) as usize] = VK_TLANE;
            }
        }
        return true;
    }

    fn mul_wide(self: &mut Self, b: &Body, u: u32, i: u32, t: Inst) bool {
        let m = type_bytes(t.ty, 8);
        let ops = [t.a, t.b];
        let mut nar = [VNONE, VNONE];
        let mut op: u8 = 0;
        let mut nt = T_NONE;
        for k in 0..2usize {
            let v = ops[k];
            if is_const(b, v) {
                continue;
            }
            if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
                return false;
            }
            let e = b.insts[v as usize];
            let x = e.a;
            if e.op != O_SEXT && e.op != O_ZEXT || op != 0 && e.op != op || nt != T_NONE && b.type_of(x) != nt || (x & VFLAG) != 0 || x == VNONE {
                return false;
            }
            if !self.in_body(b, u, x) && self.defined_in(x) {
                return false;
            }
            op = e.op;
            nt = b.type_of(x);
            nar[k] = x;
        }
        let n = type_bytes(nt, 8);
        let sh = ast::pick(op == O_SEXT, 8u32, 0u32);
        if op == 0 || !is_int(nt) || 2 * n > m || ((self.vmulw | self.vdot) >> sh & n as u16) == 0 {
            return false;
        }
        let mut kn: u64 = 0;
        if nar[0] == VNONE || nar[1] == VNONE {
            let c = ast::pick(nar[0] == VNONE, t.a, t.b);
            let wm = mask_of(8 * m);
            let k = raw_const(b, c) & wm;
            kn = k & mask_of(8 * n);
            let back = ast::pick(op == O_SEXT, sign_extend(kn, 8 * n) as u64 & wm, kn);
            if back != k {
                return false;
            }
        }
        let x = (i - b.blocks[u as usize].start) as usize;
        self.vid[x] = ast::pick(op == O_SEXT, ID_MULWS, ID_MULW);
        self.vida[x] = ast::pick(nar[0] == VNONE, nar[1], nar[0]);
        self.vidb[x] = ast::pick(nar[0] == VNONE, VNONE, nar[1]);
        self.vidk[x] = kn;
        let mut parts = Vector::<Value>::with_capacity(2);
        let uses = ast::pick(t.a == t.b, 2u32, 1u32);
        for k in 0..2usize {
            let v = ops[k];
            if !parts.contains(&v) && self.in_body(b, u, v) && self.reads(b, u, v) == uses {
                parts.push(v);
            }
        }
        self.idiom_parts(b, u, &parts);
        return true;
    }

    const fn idiom_parts(self: &mut Self, b: &Body, u: u32, vs: []Value) {
        self.vtried = true;
        for k in 0..vs.len() {
            if self.in_body(b, u, vs[k]) {
                self.vk[(vs[k] - b.blocks[u as usize].start) as usize] = VK_IDI;
            }
        }
    }

    const fn idiom_class(self: &mut Self, b: &Body, ptr: u32, u: u32, x: u32) u8 {
        let ops = [self.vida[x as usize], self.vidb[x as usize]];
        let mut lane = false;
        for k in 0..2usize {
            let v = ops[k];
            let kv = self.kind(b, u, v);
            if v != VNONE && kv != VK_LANE && kv != VK_INV && self.defined_in(v) {
                return 0;
            }
            lane = lane || kv == VK_LANE;
        }
        let nt = b.type_of(ops[0]);
        let id = self.vid[x as usize];
        if id == ID_MULW || id == ID_MULWS {
            let rt = b.insts[(b.blocks[u as usize].start + x) as usize].ty;
            let pt = int_type(2 * type_bytes(nt, 8));
            let mulw = (self.vmulw >> ast::pick(id == ID_MULWS, 8u32, 0u32) & type_bytes(nt, 8) as u16) != 0;
            return ast::pick(
                mulw && lane && self.lane_size(nt, ptr) && self.lane_size(pt, ptr) && self.lane_size(rt, ptr),
                VK_LANE,
                0u8,
            );
        }
        return ast::pick(lane && self.lane_size(nt, ptr), VK_LANE, 0u8);
    }

    const fn wide_lanes(self: &Self, n: u32, m: u32) u32 {
        let mut a = m;
        while a <= 8 {
            if a > n && (self.vsumw & sumw_bit(n, a)) != 0 {
                return a;
            }
            a *= 2;
        }
        return 0;
    }

    fn widening(self: &mut Self, b: &Body, u: u32, at: Inst, pv: Value, ty: u8) (u32, Value, u32) {
        self.vdot_at = 0;
        let o = ast::pick(at.a == pv, at.b, at.a);
        if !self.in_body(b, u, o) {
            return (0u32, VNONE, 0u32);
        }
        let ub = b.blocks[u as usize];
        let x = (o - ub.start) as usize;
        let n = self.count_bytes(b, u, o);
        let mut v = ast::pick(n != 0, o, VNONE);
        for _ in 0..FLAG_DEPTH {
            if v != VNONE {
                let (f, next, _, _, _) = count_link(b, v);
                if f != v {
                    self.vk[(v - ub.start) as usize] = VK_IDI;
                }
                v = next;
            }
        }
        if n != 0 {
            return (n, o, n);
        }
        if at.op != O_ADD || self.vnoid {
            return (0u32, VNONE, 0u32);
        }
        let ot = b.insts[o as usize];
        if (self.vid[x] == ID_MULW || self.vid[x] == ID_MULWS) && self.reads(b, u, o) == 1 && type_bytes(ty, 8) == 4 {
            let n = type_bytes(b.type_of(self.vida[x]), 8);
            if n < 4 && (self.vdot >> ast::pick(self.vid[x] == ID_MULWS, 8u32, 0u32) & n as u16) != 0 {
                self.vk[x] = VK_IDI;
                self.vtried = true;
                self.vdot_at = x as u32 + 1;
                return (4u32, self.vida[x], n);
            }
        }
        if ot.op == O_SEXT && self.vk[x] == 0 && self.reads(b, u, o) == 1 && type_bytes(ty, 8) == 4 {
            let nt = b.type_of(ot.a);
            if is_int(nt) {
                let nb = type_bytes(nt, 8);
                if (nb == 1 || nb == 2) && (self.vdot >> 8 & nb as u16) != 0 {
                    self.vk[x] = VK_IDI;
                    self.vtried = true;
                    self.vdot_at = VDR_SUM_S;
                    return (4u32, ot.a, nb);
                }
            }
        }
        if ot.op == O_ZEXT && self.vk[x] == 0 && self.reads(b, u, o) == 1 && type_bytes(ty, 8) == 4 && self.vdot_sum && (self.vdot & 1) != 0 {
            let nt = b.type_of(ot.a);
            if is_int(nt) && type_bytes(nt, 8) == 1 {
                self.vk[x] = VK_IDI;
                self.vtried = true;
                self.vdot_at = VDR_SUM_U;
                return (4u32, ot.a, 1u32);
            }
        }
        if (self.vid[x] == ID_ABSD || self.vid[x] == ID_ABSDS) && type_bytes(ty, 8) == 4 && self.vdot_sum && (self.vdot & 1) != 0 {
            let nt = b.type_of(self.vida[x]);
            if is_int(nt) && type_bytes(nt, 8) == 1 {
                self.vtried = true;
                self.vdot_at = VDR_SUM_U;
                return (4u32, o, 1u32);
            }
        }
        let (y, nt) = if self.vid[x] == ID_ABSD || self.vid[x] == ID_ABSDS {
            (o, b.type_of(self.vida[x]))
        } else if ot.op == O_ZEXT && self.vk[x] == 0 && self.reads(b, u, o) == 1 {
            (ot.a, b.type_of(ot.a))
        } else {
            return (0u32, VNONE, 0u32);
        };
        if !is_int(nt) {
            return (0u32, VNONE, 0u32);
        }
        let wa = self.wide_lanes(type_bytes(nt, 8), type_bytes(ty, 8));
        if wa == 0 {
            if ot.op == O_ZEXT && type_bytes(nt, 8) == 4 && type_bytes(ty, 8) == 8 && !self.vexit {
                self.vk[x] = VK_IDI;
                self.vtried = true;
                self.vdot_at = VDR_HALF16;
                return (4u32, y, 4u32);
            }
            return (0u32, VNONE, 0u32);
        }
        if y != o {
            self.vk[x] = VK_IDI;
        }
        self.vtried = true;
        return (wa, y, type_bytes(nt, 8));
    }

    fn count_bytes(self: &mut Self, b: &Body, u: u32, o: Value) u32 {
        let mut v = o;
        let mut n: u32 = 0;
        let mut unit: i32 = 0;
        for _ in 0..FLAG_DEPTH {
            if !self.in_body(b, u, v) {
                return 0;
            }
            let (f, next, _, _, k) = count_link(b, v);
            let fb = self.flag_bytes(b, u, f, FLAG_DEPTH);
            if fb == 0 || k * unit < 0 || f != v && (self.vk[(v - b.blocks[u as usize].start) as usize] != 0 || self.reads(
                b,
                u,
                v,
            ) != 1) {
                return 0;
            }
            n = ast::pick(n == 0, fb, n);
            unit = ast::pick(k != 0, k, unit);
            if next == VNONE {
                return n;
            }
            v = next;
        }
        return 0;
    }

    pub(module) fn count_mask(self: &mut Self, b: &mut Body, u: u32, c: u32, o: Value, vt: u8, l: u32) Value {
        let (f, next, inv, any, _) = count_link(b, o);
        let fv = self.vval(b, u, c, f);
        let mut m = self.vmask(b, fv, vt, l);
        if inv {
            m = self.vi(b, Inst { op: O_NOT, ty: vt, aux: 0, a: m, b: VNONE, c: VNONE }, l);
        }
        if next == VNONE {
            return m;
        }
        let r = self.count_mask(b, u, c, next, vt, l);
        return self.vi(b, Inst { op: ast::pick(any, O_OR, O_AND), ty: vt, aux: 0, a: m, b: r, c: 0 }, l);
    }

    fn cond_count(self: &mut Self, b: &Body, u: u32, pv: Value, a: u32) u32 {
        let s = b.insts[a as usize];
        let w = ast::pick(s.b == pv, s.c, s.b);
        if s.b == pv == (s.c == pv) || !self.in_body(b, u, w) || !is_int(s.ty) || s.ty == T_I128 {
            return 0;
        }
        let t = b.insts[w as usize];
        if t.op != O_ADD && t.op != O_SUB {
            return 0;
        }
        let k = count_unit(b, t.b, type_bits(s.ty, 8));
        if t.a != pv || k != 1 && k != -1 || self.reads(b, u, pv) != 2 || self.reads(b, u, w) != 1 || self.reads(
            b,
            u,
            a,
        ) != 1 {
            return 0;
        }
        return self.flag_bytes(b, u, s.a, FLAG_DEPTH);
    }

    pub(module) const fn count_how(self: &Self, b: &Body, r: u32) (bool, bool) {
        let up = b.insts[self.vrup[r as usize] as usize];
        let w = self.vcw[r as usize];
        if w != VNONE {
            let t = b.insts[w as usize];
            let down = count_unit(b, t.b, type_bits(t.ty, 8)) < 0;
            return (up.b == self.vred[r as usize], t.op == O_SUB != down);
        }
        let mut v = self.vrn[r as usize];
        let mut unit: i32 = 0;
        for _ in 0..FLAG_DEPTH {
            if v != VNONE {
                let (_, next, _, _, k) = count_link(b, v);
                unit = ast::pick(k != 0, k, unit);
                v = next;
            }
        }
        let down = unit < 0;
        return (false, up.op == O_SUB != down);
    }

    const fn flag_bytes(self: &Self, b: &Body, u: u32, v: Value, depth: u32) u32 {
        if !self.in_body(b, u, v) {
            return 0;
        }
        let t = b.insts[v as usize];
        if t.op == O_ICMP || t.op == O_FCMP {
            return type_bytes(b.type_of(t.a), 8);
        }
        if depth == 0 {
            return 0;
        }
        if t.op == O_XOR {
            if is_const(b, t.b) && (raw_const(b, t.b) & 0xFF) == 1 {
                return self.flag_bytes(b, u, t.a, depth - 1);
            }
            if is_const(b, t.a) && (raw_const(b, t.a) & 0xFF) == 1 {
                return self.flag_bytes(b, u, t.b, depth - 1);
            }
        }
        if t.op != O_AND && t.op != O_OR && t.op != O_XOR || self.flag_bytes(b, u, t.b, depth - 1) == 0 {
            return 0;
        }
        return self.flag_bytes(b, u, t.a, depth - 1);
    }

    pub(module) const fn half16_red(self: &Self, r: u32) bool {
        return self.vdr[r as usize] == VDR_HALF16;
    }

    pub(module) const fn count_red(self: &Self, r: u32) bool {
        return self.vdr[r as usize] == 0 && self.vwa[r as usize] != 0 && self.vwa[r as usize] == self.vwn[r as usize];
    }

    pub(module) const fn acc_ty(self: &Self, b: &Body, r: u32) u8 {
        let rt = b.params[(self.vred[r as usize] & ~VPARAM) as usize];
        let wa = self.vwa[r as usize];
        if wa != 0 {
            return vec_type(int_type(wa), self.vlanes * self.vwn[r as usize] / wa);
        }
        return ast::pick(self.vord[r as usize], rt, self.lane_ty(rt));
    }

    pub(module) fn vidiom(self: &mut Self, b: &mut Body, u: u32, c: u32, x: u32, l: u32) Value {
        let id = self.vid[x as usize];
        let nt = b.type_of(self.vida[x as usize]);
        let vt = vec_type(nt, self.vlanes);
        let mut ops = [VNONE, VNONE];
        let vs = [self.vida[x as usize], self.vidb[x as usize]];
        for k in 0..2usize {
            let v = vs[k];
            let o = if v == VNONE {
                self.vsplat_const(b, vt, self.vidk[x as usize], l)
            } else {
                self.vval(b, u, c, v)
            };
            ops[k] = o;
        }
        if id == ID_MULW || id == ID_MULWS {
            let sg = id == ID_MULWS;
            let rt = vec_type(b.insts[(b.blocks[u as usize].start + x) as usize].ty, self.vlanes);
            let pt = vec_type(int_type(2 * type_bytes(nt, 8)), self.vlanes);
            let p = self.vi(
                b,
                Inst { op: O_VMULW, ty: pt, aux: ast::pick(sg, MULW_SIGNED, 0u16), a: ops[0], b: ops[1], c: VNONE },
                l,
            );
            if pt == rt {
                return p;
            }
            return self.vconv(
                b,
                Inst { op: ast::pick(sg, O_SEXT, O_ZEXT), ty: rt, aux: 0, a: p, b: VNONE, c: VNONE },
                l,
            );
        }
        let rule = if id == ID_SAT || id == ID_SATS_ADD {
            core::SIMD_SAT_ADD
        } else if id == ID_SATU_SUB || id == ID_SATS_SUB {
            core::SIMD_SAT_SUB
        } else {
            core::SIMD_ABS_DIFF
        };
        let code = (core::OP_SIMD + rule as u32) as u16 | ast::pick(
            id == ID_ABSDS || id == ID_SATS_ADD || id == ID_SATS_SUB,
            VOP_SIGNED,
            0u16,
        );
        let at = b.pool_list(ops[0..2]);
        return self.vi(b, Inst { op: O_VOP, ty: vt, aux: code, a: at, b: 2, c: VNONE }, l);
    }

    pub(module) const fn kind(self: &Self, b: &Body, u: u32, v: Value) u8 {
        if self.vone && v == self.viv || self.vivp.contains(&v) || self.vfop.contains(&v) || self.vpsp.contains(&v) || self.vmdp.contains(
            &v,
        ) || v == self.vstep && v != VNONE {
            return VK_LANE;
        }
        if !self.in_body(b, u, v) {
            return 0;
        }
        let k = self.vk[(v - b.blocks[u as usize].start) as usize];
        return ast::pick(k == VK_TLANE || k == VK_PSCAN || k == VK_MOD, VK_LANE, k);
    }

    pub(module) const fn in_body(self: &Self, b: &Body, u: u32, v: Value) bool {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let ub = b.blocks[u as usize];
        return v >= ub.start && v < ub.start + ub.len;
    }

    pub(module) fn counter_free(self: &mut Self, b: &Body, u: u32) bool {
        if self.vstep != VNONE {
            return false;
        }
        let ub = b.blocks[u as usize];
        let tm = b.insts[(ub.start + ub.len - 1) as usize];
        let test = ast::pick(tm.op == O_BR, tm.a, VNONE);
        for i in ub.start..ub.start + ub.len - 1 {
            if self.vk[(i - ub.start) as usize] == VK_STEP || self.vk[(i - ub.start) as usize] == VK_ASSUME || b.insts[i as usize].op == O_ASSUME || i == test {
                continue;
            }
            self.outside_uses(b, b.insts[i as usize]);
            for q in 0..self.uses.len() {
                if self.uses[q] == self.viv {
                    return false;
                }
            }
        }
        return true;
    }

    pub(module) fn reads(self: &mut Self, b: &Body, u: u32, v: Value) u32 {
        let ub = b.blocks[u as usize];
        let mut n: u32 = 0;
        for i in ub.start..ub.start + ub.len {
            let ti = b.insts[i as usize];
            if ti.op == O_ASSUME || u == self.latch && i < ub.start + ub.len - 1 && self.vk.len() == ub.len as usize && self.vk[(i - ub.start) as usize] == VK_ASSUME {
                continue;
            }
            self.outside_uses(b, ti);
            for q in 0..self.uses.len() {
                n += (self.uses[q] == v) as u32;
            }
        }
        return n;
    }

    const fn exit_reads(self: &Self, b: &Body, u: u32, v: Value) u32 {
        let t = term(b, u);
        if !self.vexit || t.op != O_BR {
            return 0;
        }
        let e = ast::pick(self.inl[b.edge_target(t.b) as usize], t.c, t.b);
        let mut n: u32 = 0;
        for q in 0..b.edge_nargs(e) {
            n += (b.edge_arg(e, q) == v) as u32;
        }
        return n;
    }

    fn vchecks(self: &mut Self, b: &Body, ptr: u32, cl: Classes) bool {
        self.vca.truncate(0);
        self.vcb.truncate(0);
        let ub = b.blocks[self.latch as usize];
        for x in 0..ub.len {
            let li = ub.start + x;
            if self.vk[x as usize] != VK_INV && self.vk[x as usize] != VK_INVP || b.insts[li as usize].op != O_LOAD {
                continue;
            }
            let is_invp = self.vk[x as usize] == VK_INVP;
            for y in 0..self.vacc.len() {
                if b.insts[self.vacc[y] as usize].op != O_STORE {
                    continue;
                }
                if is_invp && self.vacc[y] < li && !self.apart(cl, li, self.vacc[y]) {
                    return self.no("a store may write the place an invariant load reads", 0);
                }
                if self.apart(cl, li, self.vacc[y]) || self.inv_below(b, li, self.vacc[y]) {
                    continue;
                }
                if self.defined_in(b.insts[li as usize].a) || self.vca.len() == MAX_CHECKS {
                    return self.no("a store may write the place an invariant load reads", 0);
                }
                self.vca.push(self.vacc[y]);
                self.vcb.push(li);
            }
        }
        for x in 0..self.vgat.len() {
            let g = self.vgat[x];
            let sc = b.insts[g as usize].op == O_STORE;
            for y in 0..self.vacc.len() {
                if (sc || b.insts[self.vacc[y] as usize].op == O_STORE) && !self.apart(cl, g, self.vacc[y]) {
                    return self.no("a store may write what a gathered load reads", 0);
                }
            }
            for y in 0..self.vgat.len() {
                if sc && y != x && !self.apart(cl, g, self.vgat[y]) {
                    return self.no("a scattered store may write what another access touches", 0);
                }
            }
        }
        for x in 0..self.vacc.len() {
            let s = b.insts[self.vacc[x] as usize];
            if s.op != O_STORE {
                continue;
            }
            let sa = b.insts[s.a as usize];
            for y in 0..self.vacc.len() {
                if x == y {
                    continue;
                }
                let o = b.insts[self.vacc[y] as usize];
                let oa = b.insts[o.a as usize];
                if o.a == s.a && self.strided_store(b, s) && self.strided_store(b, o) {
                    continue;
                }
                let rs = self.kind(b, self.latch, s.a) == VK_RADDR;
                let ro = self.kind(b, self.latch, o.a) == VK_RADDR;
                if oa.a == sa.a {
                    if rs && ro && oa.b == sa.b {
                        let d = (oa.c as i32) as i64 + (o.c as i32) as i64 - (sa.c as i32) as i64 - (s.c as i32) as i64;
                        if oa.aux != sa.aux || d != 0 {
                            return self.no("a store and another access through its base touch different elements", 0);
                        }
                        continue;
                    }
                    if !rs && !ro {
                        let modulo = self.kind(b, self.latch, s.a) == VK_MADDR || self.kind(b, self.latch, o.a) == VK_MADDR;
                        if modulo && oa.b != sa.b {
                            return self.no("a store and another access through its base touch different elements", 0);
                        }
                        let step_adj = if self.vrev && self.vstep != VNONE {
                            ast::pick(oa.b == self.vstep, -(scale_of(oa) as i64), 0i64) - ast::pick(
                                sa.b == self.vstep,
                                -(scale_of(sa) as i64),
                                0i64,
                            )
                        } else {
                            0i64
                        };
                        let d = (oa.c as i32) as i64 + (o.c as i32) as i64 - (sa.c as i32) as i64 - (s.c as i32) as i64 + step_adj;
                        if oa.aux != sa.aux || d != 0 && !self.distance_ok(b, self.vacc[x], self.vacc[y], d) {
                            return self.no("a store and another access through its base touch different elements", 0);
                        }
                        continue;
                    }
                    if rs != ro && !self.vrev && self.vqk == 1 && sa.op == O_PTRADD && oa.op == O_PTRADD && scale_of(sa) == scale_of(
                        oa,
                    ) && sa.c == 0 && oa.c == 0 && s.c == 0 && o.c == 0 && self.ctr_start(b) == Option::<u32>::Some(0) {
                        let ra = ast::pick(rs, sa, oa);
                        let st_ty = b.type_of(s.b);
                        let ot_ty = if o.op == O_STORE {
                            b.type_of(o.b)
                        } else {
                            o.ty
                        };
                        let se = type_bytes(st_ty, ptr);
                        let oe = type_bytes(ot_ty, ptr);
                        if se <= scale_of(sa) && oe <= scale_of(oa) && (ra.b & (VPARAM | VFLAG)) == 0 && b.insts[ra.b as usize].op == O_SUB && self.half_range_apart(
                            b,
                            self.vn,
                            b.insts[ra.b as usize].a,
                        ) {
                            continue;
                        }
                    }
                }
                if self.apart(cl, self.vacc[x], self.vacc[y]) {
                    continue;
                }
                if sa.op == O_PTRADD && oa.op == O_PTRADD && self.swapped_apart_bases(b, ptr, cl, sa.a, oa.a) {
                    continue;
                }
                if !self.vrev && self.vqk == 1 && sa.op == O_PTRADD && oa.op == O_PTRADD && sa.c == 0 && oa.c == 0 && s.c == 0 && o.c == 0 && assumed_apart_bases(
                    b,
                    self.vpre,
                    sa.a,
                    oa.a,
                    self.vn,
                    scale_of(sa),
                    scale_of(oa),
                ) {
                    continue;
                }
                let mut seen = false;
                for z in 0..self.vca.len() {
                    seen = seen || self.vca[z] == self.vacc[y] && self.vcb[z] == self.vacc[x] || self.vca[z] == self.vacc[x] && self.vcb[z] == self.vacc[y];
                }
                if seen {
                    continue;
                }
                if self.vca.len() == MAX_CHECKS {
                    return self.no("its accesses need too many overlap checks", 0);
                }
                self.vca.push(self.vacc[x]);
                self.vcb.push(self.vacc[y]);
            }
        }
        return true;
    }

    fn mod_index(self: &mut Self, b: &Body, ptr: u32, u: u32, i: u32, t: Inst) bool {
        if t.op != O_UREM && t.op != O_AND || self.vone || self.vrev || type_bytes(t.ty, ptr) != ptr || mod_k(b, t) == 0 {
            return false;
        }
        if t.a != self.viv && self.kind(b, u, t.a) != VK_XIV {
            return false;
        }
        let ub = b.blocks[u as usize];
        for j in ub.start..ub.start + ub.len {
            let r = b.insts[j as usize];
            self.outside_uses(b, r);
            if self.uses.contains(&i) && !(r.op == O_PTRADD && r.b == i && r.a != i) {
                return false;
            }
        }
        return true;
    }

    const fn ctr_start(self: &Self, b: &Body) Option<u32> {
        if self.vpre == NONE {
            return None;
        }
        let pt = term(b, self.vpre);
        if pt.op != O_JMP {
            return None;
        }
        let hb = b.blocks[self.powner[(self.viv & ~VPARAM) as usize] as usize];
        let init = b.edge_arg(pt.a, (self.viv & ~VPARAM) - hb.param_start);
        if !is_const(b, init) || raw_const(b, init) > 0xFFFFFFFF {
            return None;
        }
        return Some(raw_const(b, init) as u32);
    }

    const fn inv_below(self: &Self, b: &Body, x: u32, y: u32) bool {
        let l = b.insts[x as usize];
        let s = b.insts[y as usize];
        if self.vrev || self.vpre == NONE || (s.a & (VPARAM | VFLAG)) != 0 || (l.a & VFLAG) != 0 || self.vsigned {
            return false;
        }
        let sa = b.insts[s.a as usize];
        if sa.op != O_PTRADD || sa.b != self.viv || scale_of(sa) == 0 {
            return false;
        }
        let (base, lo) = if (l.a & VPARAM) == 0 && b.insts[l.a as usize].op == O_PTRADD && b.insts[l.a as usize].b == VNONE {
            let la = b.insts[l.a as usize];
            (la.a, (la.c as i32) as i64 + (l.c as i32) as i64)
        } else {
            (l.a, (l.c as i32) as i64)
        };
        if base != sa.a || lo < 0 {
            return false;
        }
        let opt_i0 = self.ctr_start(b);
        if opt_i0.is_none() {
            return false;
        }
        let first = opt_i0.unwrap() as i64 * scale_of(sa) as i64 + (sa.c as i32) as i64 + (s.c as i32) as i64;
        return first >= lo + type_bytes(l.ty, self.vptr) as i64;
    }

    pub(module) fn vreverse(self: &mut Self, b: &mut Body, v: Value, ty: u8, l: u32) Value {
        return self.vswap(b, v, ty, lanes(ty) - 1, l);
    }

    pub(module) fn vperm(self: &mut Self, b: &mut Body, vt: u8, parts: &Vector<Value>, k: u32, zip: bool, l: u32) Value {
        let n = lanes(vt);
        let ix = b.pool.len() as u32;
        b.pool.push(n);
        for m in 0..n {
            let q = k * n + m;
            b.pool.push(ast::pick(zip, q % 3 * n + q / 3, 3 * m + k));
        }
        let at = b.pool_list(parts.as_slice());
        let code = (core::OP_SIMD + core::SIMD_SHUFFLE as u32) as u16;
        return self.vi(b, Inst { op: O_VOP, ty: vt, aux: code, a: at, b: 3, c: ix }, l);
    }

    pub(module) fn vswap(self: &mut Self, b: &mut Body, v: Value, ty: u8, s: u32, l: u32) Value {
        let n = lanes(ty);
        let ix = b.pool.len() as u32;
        b.pool.push(n);
        for k in 0..n {
            b.pool.push(k ^ s);
        }
        let vs: []Value = [v];
        let at = b.pool_list(vs);
        let code = (core::OP_SIMD + core::SIMD_SWIZZLE as u32) as u16;
        return self.vi(b, Inst { op: O_VOP, ty: ty, aux: code, a: at, b: 1, c: ix }, l);
    }

    pub(module) const fn stride(self: &Self, b: &Body, a: Value) u32 {
        return scale_of(b.insts[a as usize]) * self.vqk;
    }

    const fn by_lane(self: &Self, b: &Body, t: Inst, ptr: u32) bool {
        if self.vops != VOPS_SOME {
            return false;
        }
        let op = t.op;
        let eb = type_bytes(t.ty, ptr);
        if op == O_SHL || op == O_LSHR || op == O_ASHR {
            if is_const(b, t.b) {
                return eb < 2 || op == O_ASHR && eb == 8;
            }
            return self.vbytes < 32 || eb < 4 || op == O_ASHR && eb == 8;
        }
        if op != O_SITOFP && op != O_UITOFP && op != O_FPTOSI && op != O_FPTOUI {
            return false;
        }
        let ft = b.type_of(t.a);
        let wider = is_int(ft) && type_bytes(ft, ptr) < eb;
        return (op == O_SITOFP || op == O_UITOFP) && t.ty == T_F64 || op == O_FPTOSI && t.ty == T_I64 || op == O_UITOFP && !wider || op == O_FPTOUI;
    }

    pub(module) fn counted_slice(self: &mut Self, b: &Body, t: Inst, ptr: u32) bool {
        return self.counted_at(b, b.insts[t.a as usize], t, ptr);
    }

    pub(module) fn counted_at(self: &mut Self, b: &Body, a: Inst, t: Inst, ptr: u32) bool {
        if a.op != O_PTRADD || scale_of(a) != type_bytes(t.ty, ptr) || (a.a & (VPARAM | VFLAG)) != 0 || self.vn == VNONE || (self.vn & VFLAG) != 0 {
            return false;
        }
        if a.b != VNONE && (a.b & (VPARAM | VFLAG)) == 0 && b.insts[a.b as usize].op == O_SUB && b.insts[a.b as usize].b == self.viv {
            return false;
        }
        let pl = b.insts[a.a as usize];
        if pl.op == O_SLOTADDR {
            let off = (a.c as i32) as i64 + (t.c as i32) as i64;
            let ntop = top_of(b, self.vn, type_bits(b.type_of(self.vn), ptr), ZERO_DEPTH);
            let eb = type_bytes(t.ty, ptr) as u64;
            if off >= 0 && ntop > 0 && ntop <= 0x10000000 {
                let end = off as u64 + ntop * eb;
                if end <= b.slots[pl.a as usize].size as u64 {
                    return true;
                }
            }
            return false;
        }
        if a.c != 0 || t.c != 0 {
            return false;
        }
        return min_of_len(b, self.vn, pl, ptr, GUARD_MIN) || self.guard_le(b, pl, ptr);
    }

    fn guard_le(self: &mut Self, b: &Body, pl: Inst, ptr: u32) bool {
        let mut k = self.vpre;
        for _ in 0..GUARD_UP {
            let mut from = NONE;
            let mut c = VNONE;
            let mut holds = false;
            let mut n: u32 = 0;
            for j in 0..b.blocks.len() as u32 {
                let tj = term(b, j);
                b.succ_edges(tj, &mut self.edges);
                for e in 0..self.edges.len() {
                    if b.edge_target(self.edges[e]) == k {
                        n += 1;
                        from = j;
                        c = ast::pick(tj.op == O_BR, tj.a, VNONE);
                        holds = tj.op == O_BR && self.edges[e] == tj.b;
                    }
                }
            }
            if n != 1 {
                return false;
            }
            if c != VNONE && self.holds_le(b, c, holds, pl, ptr) {
                return true;
            }
            k = from;
        }
        return false;
    }

    fn holds_le(self: &Self, b: &Body, c: Value, holds: bool, pl: Inst, ptr: u32) bool {
        let mut work: [Value; 8] = [VNONE; 8];
        work[0] = c;
        let mut top: usize = 1;
        let mut seen: u32 = 0;
        while top != 0 && seen < GUARD_AND {
            top -= 1;
            let v = work[top];
            seen += 1;
            if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
                continue;
            }
            let x = b.insts[v as usize];
            if holds && x.op == O_AND && x.ty == T_I8 && top + 2 <= 8 {
                work[top] = x.a;
                work[top + 1] = x.b;
                top += 2;
                continue;
            }
            if x.op != O_ICMP || is_vec(x.ty) {
                continue;
            }
            let bits = type_bits(b.type_of(self.vn), ptr);
            let nn = top_of(b, self.vn, bits, 4) <= type_max(bits, true);
            let (lo, hi) = if holds && (x.aux == C_ULE || x.aux == C_ULT || nn && (x.aux == C_SLE || x.aux == C_SLT)) || !holds && (x.aux == C_UGT || x.aux == C_UGE || nn && (x.aux == C_SGT || x.aux == C_SGE)) {
                (x.a, x.b)
            } else if holds && (x.aux == C_UGE || x.aux == C_UGT || nn && (x.aux == C_SGE || x.aux == C_SGT)) || !holds && (x.aux == C_ULT || x.aux == C_ULE || nn && (x.aux == C_SLT || x.aux == C_SLE)) {
                (x.b, x.a)
            } else {
                (VNONE, VNONE)
            };
            if lo == self.vn && min_of_len(b, hi, pl, ptr, GUARD_MIN) {
                return true;
            }
        }
        return false;
    }

    // Vectorizes unbounded single-load early-exit search loops (e.g., `strlen`/`memchr` scans) by
    // peeling `SCAN_FIRST` scalar iterations, aligning the pointer to vector width `vb` (so loads never
    // cross a page boundary), and scanning full vectors with mask-to-index extraction on first hit.
    // Soundness: rejects stack-slot bases and requires natural element alignment (`aux >= log2(e)`).
    pub(module) fn aligned_scan(
        self: &mut Self,
        b: &mut Body,
        h: u32,
        p: u32,
        u: u32,
        ptr: u32,
        dpre: []u32,
        dpost: []u32,
    ) bool {
        let vb = self.vmax;
        let hb = b.blocks[h as usize];
        let ub = b.blocks[u as usize];
        let th = term(b, h);
        let tu = term(b, u);
        if self.lblocks.len() != 2 || u == h || hb.param_len != 1 || ub.param_len != 0 || ub.len != 2 || tu.op != O_JMP || b.edge_target(
            tu.a,
        ) != h || b.edge_nargs(tu.a) != 1 || b.edge_arg(tu.a, 0) != ub.start || th.op != O_BR || (hb.flags & BLOCK_NOVEC) != 0 || vb < 16 {
            return false;
        }
        let q = VPARAM | hb.param_start;
        let qt = b.params[hb.param_start as usize];
        let mut ld = NONE;
        let mut pa = NONE;
        for i in hb.start..hb.start + hb.len - 1 {
            let t = b.insts[i as usize];
            if t.op == O_PTRADD && t.b == q && pa == NONE && !self.defined_in(t.a) {
                pa = i;
            } else if t.op == O_LOAD && ld == NONE {
                ld = i;
            }
        }
        if ld == NONE {
            return false;
        }
        let lt = b.insts[ld as usize];
        let ty = lt.ty;
        let e = type_bytes(ty, ptr);
        let via = ast::pick(pa == NONE, q, pa);
        if !is_int(ty) || ty == T_I128 || e > vb / 4 || (lt.aux & MEM_VOLATILE) != 0 || lt.a != via || pa != NONE && scale_of(
            b.insts[pa as usize],
        ) != e || slot_root(b, via) != VNONE {
            return false;
        }
        let st = b.insts[ub.start as usize];
        let steps = if pa != NONE {
            is_int(qt) && st.op == O_ADD && st.a == q && is_const(b, st.b) && raw_const(b, st.b) == 1
        } else {
            qt == T_PTR && st.op == O_PTRADD && st.a == q && st.b == VNONE && st.c == e
        };
        if !steps {
            return false;
        }
        let mut kind = Vector::<u8>::with_capacity(hb.len as usize);
        for i in hb.start..hb.start + hb.len - 1 {
            let t = b.insts[i as usize];
            kind.push(SK_NONE);
            if i == pa {
                continue;
            }
            let x = (i - hb.start) as usize;
            if i == ld {
                kind[x] = SK_LANE;
                continue;
            }
            let ka = if self.in_body(b, h, t.a) {
                kind[(t.a - hb.start) as usize]
            } else {
                SK_NONE
            };
            let kb = if self.in_body(b, h, t.b) {
                kind[(t.b - hb.start) as usize]
            } else {
                SK_NONE
            };
            let oa = ka == SK_LANE || !self.defined_in(t.a);
            let ob = kb == SK_LANE || !self.defined_in(t.b);
            let arith = (t.op == O_ADD || t.op == O_SUB || t.op >= O_AND && t.op <= O_XOR) && t.ty == ty;
            if (arith || t.op == O_ICMP) && (ka == SK_LANE || kb == SK_LANE) && oa && ob {
                kind[x] = ast::pick(t.op == O_ICMP, SK_MASK, SK_LANE);
            } else if (t.op == O_AND || t.op == O_OR) && ka == SK_MASK && kb == SK_MASK {
                kind[x] = SK_MASK;
            } else {
                return false;
            }
        }
        let stay_b = b.edge_target(th.b) == u;
        let stay = ast::pick(stay_b, th.b, th.c);
        if !self.in_body(b, h, th.a) || kind[(th.a - hb.start) as usize] != SK_MASK || b.edge_target(stay) != u || b.edge_nargs(
            stay,
        ) != 0 || self.inl[b.edge_target(ast::pick(stay_b, th.c, th.b)) as usize] {
            return false;
        }
        let n = vb / e;
        let vt = vec_type(ty, n);
        let mt = mask_type(vt);
        let it = int_type(ptr);
        let l = b.locs[(hb.start + hb.len - 1) as usize];
        let (ba, poff) = if pa == NONE {
            (VNONE, 0i64)
        } else {
            (b.insts[pa as usize].a, (b.insts[pa as usize].c as i32) as i64)
        };
        let off = (lt.c as i32) as i64 + poff;
        let tp = term(b, p);
        if off < -0x80000000 || off > 0x7FFFFFFF || tp.op != O_JMP || b.edge_target(tp.a) != h || b.edge_nargs(tp.a) != 1 || pa != NONE && qt != it || (lt.aux & 15) as u32 < e.trailing_zeros() as u32 {
            return false;
        }
        if !self.close(b, h, dpre, dpost) {
            return false;
        }
        let first = b.blocks.len() as u32;
        let nl = self.lblocks.len() as u32;
        let lu = self.lpos(u);
        self.peel(b, h, p, SCAN_FIRST);
        let pl = first + (SCAN_FIRST - 1) * nl + lu;
        let q0 = b.edge_arg(term(b, pl).a, 0);
        let fl = b.blocks[pl as usize].flags & ~(BLOCK_NOVEC | BLOCK_EPI);
        let th2 = term(b, h);
        let ex = ast::pick(stay_b, th2.c, th2.b);
        let mut direct = true;
        for k in 0..b.edge_nargs(ex) {
            direct = direct && b.edge_arg(ex, k) == q;
        }
        let bm = b.blocks.len() as u32;
        let bxm = bm + 1;
        let bv = bm + 2;
        let bxv = bm + 3;
        let bj = bm + 4;
        let none: []Value = [];
        let sm = b.insts.len() as u32;
        let a0 = self.scan_addr(b, q0, pa, ba, e, off, l);
        let ai = self.vi(b, Inst { op: O_PTRTOINT, ty: it, aux: 0, a: a0, b: VNONE, c: VNONE }, l);
        let km = self.vconst(b, it, vb - 1, l);
        let mis = self.vi(b, Inst { op: O_AND, ty: it, aux: 0, a: ai, b: km, c: 0 }, l);
        let sh = self.vconst(b, it, e.trailing_zeros() as u64, l);
        let ml = self.vi(b, Inst { op: O_LSHR, ty: it, aux: 0, a: mis, b: sh, c: 0 }, l);
        let j0 = if pa == NONE {
            let z0 = self.vconst(b, it, 0, l);
            let neg = self.vi(b, Inst { op: O_SUB, ty: it, aux: 0, a: z0, b: mis, c: 0 }, l);
            self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 1, a: q0, b: neg, c: 0 }, l)
        } else {
            self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: q0, b: ml, c: 0 }, l)
        };
        let mut inv = Vector::<Value>::new();
        let mut spl = Vector::<Value>::new();
        for i in hb.start..hb.start + hb.len - 1 {
            let t = b.insts[i as usize];
            if i == pa || i == ld {
                continue;
            }
            let ops = [t.a, t.b];
            for k in 0..2usize {
                let v = ops[k];
                if self.defined_in(v) || inv.contains(&v) {
                    continue;
                }
                let sv = if (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_ICONST {
                    self.vsplat_const(b, vt, raw_const(b, v), l)
                } else {
                    self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: v, b: VNONE, c: VNONE }, l)
                };
                inv.push(v);
                spl.push(sv);
            }
        }
        let tag = lt.aux & MEM_TBAA;
        let narrow = vb == 16;
        let lane = ScanLane {
            h: h,
            pa: pa,
            ld: ld,
            ba: ba,
            e: e,
            off: off,
            stay_b: stay_b,
            vt: vt,
            mt: mt,
            aux: vb.trailing_zeros() as u16 | tag | MEM_BLOCK,
            test: th.a,
            ptr: ptr,
            to: ast::pick(direct, b.edge_target(ex), bj),
            nargs: ast::pick(direct, b.edge_nargs(ex), 1u32),
        };
        let s0 = self.scan_block(b, &lane, &kind, &inv, &spl, j0, l);
        let x0 = self.scan_leaves(b, &lane, s0, l);
        let j1 = self.scan_next(b, &lane, j0, l);
        let next0 = [j1];
        let to_v = b.edge(bv, next0[0..1]);
        let to_xm = b.edge(bxm, none);
        if narrow {
            let w0 = self.scan_bits(b, x0, l);
            let mw = if it == T_I64 {
                mis
            } else {
                self.vi(b, Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: mis, b: VNONE, c: VNONE }, l)
            };
            let k2 = self.vconst(b, T_I64, ast::pick(self.vmsk, 0u64, 2u64), l);
            let sb = self.vi(b, Inst { op: O_SHL, ty: T_I64, aux: 0, a: mw, b: k2, c: 0 }, l);
            let w1 = self.vi(b, Inst { op: O_LSHR, ty: T_I64, aux: 0, a: w0, b: sb, c: 0 }, l);
            let z = self.vconst(b, T_I64, 0, l);
            let on0 = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: w1, b: z, c: 0 }, l);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: on0, b: to_v, c: to_xm }, l);
            self.vblock(b, bm, sm, b.params.len() as u32, 0, fl, pl);
            let sxm = b.insts.len() as u32;
            self.scan_at(b, &lane, w1, ast::pick(self.vmsk, 1u32, 4u32), q0, l);
            self.vblock(b, bxm, sxm, b.params.len() as u32, 0, fl, pl);
        } else {
            let x1 = self.scan_first(b, &lane, x0, ml, to_v, to_xm, l);
            self.vblock(b, bm, sm, b.params.len() as u32, 0, fl, pl);
            let sxm = b.insts.len() as u32;
            self.scan_exit(b, &lane, x1, j0, l);
            self.vblock(b, bxm, sxm, b.params.len() as u32, 0, fl, pl);
        }
        let ps = b.params.len() as u32;
        b.params.push(qt);
        let j = VPARAM | ps;
        let svs = b.insts.len() as u32;
        let sv0 = self.scan_block(b, &lane, &kind, &inv, &spl, j, l);
        let sv = self.scan_leaves(b, &lane, sv0, l);
        let on = self.scan_stays(b, &lane, sv, l);
        let j2 = self.scan_next(b, &lane, j, l);
        let next = [j2];
        let again = b.edge(bv, next[0..1]);
        let to_xv = b.edge(bxv, none);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: on, b: again, c: to_xv }, l);
        self.vblock(b, bv, svs, ps, 1, fl | BLOCK_NOVEC, pl);
        let sxv = b.insts.len() as u32;
        if narrow {
            let wv = self.scan_bits(b, sv, l);
            self.scan_at(b, &lane, wv, ast::pick(self.vmsk, 1u32, 4u32), j, l);
        } else {
            self.scan_exit(b, &lane, sv, j, l);
        }
        self.vblock(b, bxv, sxv, b.params.len() as u32, 0, fl, pl);
        let pj = b.params.len() as u32;
        b.params.push(qt);
        let sj = b.insts.len() as u32;
        let at = [VPARAM | pj];
        let eh = b.edge(h, at[0..1]);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: eh, b: 0, c: 0 }, l);
        self.vblock(b, bj, sj, pj, 1, fl, pl);
        let into = b.edge(bm, none);
        let pt = tp_at(b, pl);
        b.insts.index_mut(pt as usize).a = into;
        b.blocks.index_mut(h as usize).flags |= BLOCK_NOVEC;
        return true;
    }

    // Vectorizes a 5-block filter/compress loop (`if pred(a[i]) { out[k] = val; k += 1; }` with
    // bounds check `k < len`) into chunked SIMD `compress_store` with a runtime alias/headroom guard
    // and scalar tail fallback. Supports 32-bit and 64-bit integer or float lanes.
    pub(module) fn compress_loop(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32, ptr: u32) bool {
        let hb = b.blocks[h as usize];
        let ub = b.blocks[u as usize];
        let th = term(b, h);
        let it = int_type(ptr);
        if self.lblocks.len() != 5 || u == h || hb.param_len != 2 || hb.len != 2 || th.op != O_BR || (hb.flags & BLOCK_NOVEC) != 0 || self.vmax < 16 {
            return false;
        }
        let c0 = b.insts[hb.start as usize];
        if th.a != hb.start || c0.op != O_ICMP || c0.aux != C_ULT || self.defined_in(c0.b) || !self.inl[b.edge_target(
            th.b,
        ) as usize] || self.inl[b.edge_target(th.c) as usize] {
            return false;
        }
        let ps = hb.param_start;
        let pi = c0.a;
        let n = c0.b;
        let first_i = pi == (VPARAM | ps);
        let pk = if first_i {
            VPARAM | ps + 1
        } else {
            VPARAM | ps
        };
        if !first_i && pi != (VPARAM | ps + 1) || b.params[(pi & ~VPARAM) as usize] != it || b.params[(pk & ~VPARAM) as usize] != it {
            return false;
        }
        for q in 0..b.edge_nargs(th.c) {
            if b.edge_arg(th.c, q) != pk {
                return false;
            }
        }
        let tu = term(b, u);
        let st = b.insts[ub.start as usize];
        let kk = VPARAM | ub.param_start;
        if ub.param_len != 1 || ub.len != 2 || tu.op != O_JMP || b.edge_target(tu.a) != h || st.op != O_ADD || st.a != pi || !is_const(
            b,
            st.b,
        ) || raw_const(b, st.b) != 1 || b.edge_arg(tu.a, ast::pick(first_i, 0u32, 1u32)) != ub.start || b.edge_arg(
            tu.a,
            ast::pick(first_i, 1u32, 0u32),
        ) != kk {
            return false;
        }
        let bb = b.edge_target(th.b);
        let bbk = b.blocks[bb as usize];
        let tb = term(b, bb);
        if b.edge_nargs(th.b) != 0 || bbk.param_len != 0 || tb.op != O_BR || bb == u || (tb.a & (VPARAM | VFLAG)) != 0 || tb.a < bbk.start || tb.a >= bbk.start + bbk.len {
            return false;
        }
        let skip_t = b.edge_target(tb.b) == u;
        let (es, ek) = ast::pick(skip_t, (tb.c, tb.b), (tb.b, tb.c));
        if b.edge_target(ek) != u || b.edge_nargs(ek) != 1 || b.edge_arg(ek, 0) != pk || b.edge_nargs(es) != 0 {
            return false;
        }
        self.vec_cand = true;
        let tc = b.edge_target(es);
        let tcb = b.blocks[tc as usize];
        let tt = term(b, tc);
        let ck = b.insts[tcb.start as usize];
        if tcb.param_len != 0 || tcb.len != 2 || tt.op != O_BR || tt.a != tcb.start || ck.op != O_ICMP || ck.aux != C_UGE || ck.a != pk || self.defined_in(
            ck.b,
        ) || b.edge_nargs(tt.b) != 0 || b.edge_nargs(tt.c) != 0 {
            return false;
        }
        let len = ck.b;
        let pb = b.edge_target(tt.b);
        let sb = b.edge_target(tt.c);
        let pbk = b.blocks[pb as usize];
        let pend = b.insts[(pbk.start + pbk.len - 1) as usize].op;
        if self.inl[pb as usize] || pend != O_UNREACHABLE && pend != O_PANIC {
            return false;
        }
        let sbk = b.blocks[sb as usize];
        let ts = term(b, sb);
        if sbk.param_len != 0 || sbk.len != 4 || ts.op != O_JMP || b.edge_target(ts.a) != u || b.edge_nargs(ts.a) != 1 || b.edge_arg(
            ts.a,
            0,
        ) != sbk.start + 2 {
            return false;
        }
        let ad = b.insts[sbk.start as usize];
        let so = b.insts[(sbk.start + 1) as usize];
        let k1 = b.insts[(sbk.start + 2) as usize];
        if ad.op != O_PTRADD || ad.b != pk || ad.c != 0 || self.defined_in(ad.a) || so.op != O_STORE || so.a != sbk.start || so.c != 0 || (so.aux & MEM_VOLATILE) != 0 || k1.op != O_ADD || k1.a != pk || !is_const(
            b,
            k1.b,
        ) || raw_const(b, k1.b) != 1 {
            return false;
        }
        let ty = b.type_of(so.b);
        let e = type_bytes(ty, ptr);
        if is_vec(ty) || ty == T_PTR || ty == T_I128 || !is_int(ty) && !is_float(ty) || e != 4 && e != 8 || scale_of(ad) != e {
            return false;
        }
        let mut kind = Vector::<u8>::with_capacity(bbk.len as usize);
        let mut bases = Vector::<Value>::new();
        for i in bbk.start..bbk.start + bbk.len - 1 {
            let t = b.insts[i as usize];
            let ka = if self.in_body(b, bb, t.a) {
                kind[(t.a - bbk.start) as usize]
            } else {
                SK_NONE
            };
            let kb = if self.in_body(b, bb, t.b) {
                kind[(t.b - bbk.start) as usize]
            } else {
                SK_NONE
            };
            let oa = ka == SK_LANE || !self.defined_in(t.a);
            let ob = kb == SK_LANE || !self.defined_in(t.b);
            let arith = t.ty == ty && (is_int(ty) && (t.op == O_ADD || t.op == O_SUB || t.op == O_MUL || t.op >= O_AND && t.op <= O_XOR) || is_float(
                ty,
            ) && (t.op == O_FADD || t.op == O_FSUB || t.op == O_FMUL));
            let cmp = (t.op == O_ICMP && is_int(ty) || t.op == O_FCMP && is_float(ty)) && b.type_of(t.a) == ty && b.type_of(
                t.b,
            ) == ty && self.vcmp_supported(t.op, t.aux, ty, t.a == t.b, true) && i == tb.a;
            let k = if t.op == O_PTRADD && t.b == pi && t.c == 0 && !self.defined_in(t.a) && scale_of(t) == e {
                bases.push(t.a);
                SK_ADDR
            } else if t.op == O_LOAD && ka == SK_ADDR && t.ty == ty && t.c == 0 && (t.aux & MEM_VOLATILE) == 0 {
                SK_LANE
            } else if (arith || cmp) && (ka == SK_LANE || kb == SK_LANE) && oa && ob {
                ast::pick(cmp, SK_MASK, SK_LANE)
            } else {
                return false;
            };
            kind.push(k);
        }
        let vk = if self.in_body(b, bb, so.b) {
            kind[(so.b - bbk.start) as usize]
        } else {
            SK_NONE
        };
        if kind[(tb.a - bbk.start) as usize] != SK_MASK || vk != SK_LANE && self.defined_in(so.b) || bases.len() > MAX_CHECKS {
            return false;
        }
        for k in 0..self.lblocks.len() {
            let lb = self.lblocks[k];
            if lb == bb {
                continue;
            }
            let lk = b.blocks[lb as usize];
            for i in lk.start..lk.start + lk.len {
                if i == sbk.start + 1 {
                    continue;
                }
                self.outside_uses(b, b.insts[i as usize]);
                for q in 0..self.uses.len() {
                    let v = self.uses[q];
                    if (v & (VPARAM | VFLAG)) == 0 && v >= bbk.start && v < bbk.start + bbk.len {
                        return false;
                    }
                }
            }
        }
        let cm = b.insts[tb.a as usize];
        let code = cmp_code(cm);
        if code == NONE16 {
            return false;
        }
        let tp = tp_at(b, p);
        let pt = b.insts[tp as usize];
        let fp = op_form(pt.op);
        let pe = if fp == F_JMP && b.edge_target(pt.a) == h {
            pt.a
        } else if fp == F_BR && b.edge_target(pt.b) == h {
            pt.b
        } else if fp == F_BR && b.edge_target(pt.c) == h {
            pt.c
        } else {
            NONE
        };
        if pe == NONE || b.edge_nargs(pe) != 2 {
            return false;
        }
        let i0 = b.edge_arg(pe, ast::pick(first_i, 0u32, 1u32));
        let k0 = b.edge_arg(pe, ast::pick(first_i, 1u32, 0u32));
        let nl = 16 / e;
        let vt = vec_type(ty, nl);
        let mt = mask_type(vt);
        let bt8 = vec_type(T_I8, 16);
        let l = b.locs[tb.a as usize];
        let fl = b.blocks[p as usize].flags & ~(BLOCK_NOVEC | BLOCK_EPI | BLOCK_RARE);
        let bc = b.blocks.len() as u32;
        let checks = bases.len() != 0;
        let bt = bc + 1 + checks as u32;
        let bv = bt + 1;
        let none: []Value = [];
        let sc = b.insts.len() as u32;
        let vl = self.vconst(b, it, nl, l);
        let vl2 = self.vconst(b, it, 2 * nl as u64, l);
        let ie = self.vi(b, Inst { op: O_ADD, ty: it, aux: 0, a: i0, b: vl, c: 0 }, l);
        let mut ok = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: ie, b: n, c: 0 }, l);
        let ke = self.vi(b, Inst { op: O_ADD, ty: it, aux: 0, a: k0, b: vl2, c: 0 }, l);
        let okk = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: ke, b: len, c: 0 }, l);
        ok = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: ok, b: okk, c: 0 }, l);
        let args0 = [b.edge_arg(pe, 0), b.edge_arg(pe, 1)];
        if checks {
            let to_h = b.edge(h, args0[0..2]);
            let to_checks = b.edge(bc + 1, none);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: ok, b: to_checks, c: to_h }, l);
            self.vblock(b, bc, sc, b.params.len() as u32, 0, fl, p);
            ok = VNONE;
        }
        let sk = b.insts.len() as u32;
        let os = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: e as u16, a: ad.a, b: k0, c: 0 }, l);
        let oi = self.vi(b, Inst { op: O_PTRTOINT, ty: it, aux: 0, a: os, b: VNONE, c: VNONE }, l);
        for q in 0..bases.len() {
            let bs = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: e as u16, a: bases[q], b: i0, c: 0 }, l);
            let bi = self.vi(b, Inst { op: O_PTRTOINT, ty: it, aux: 0, a: bs, b: VNONE, c: VNONE }, l);
            let before = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: oi, b: bi, c: 0 }, l);
            let be = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: e as u16, a: bases[q], b: n, c: 0 }, l);
            let bei = self.vi(b, Inst { op: O_PTRTOINT, ty: it, aux: 0, a: be, b: VNONE, c: VNONE }, l);
            let past = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_UGE, a: oi, b: bei, c: 0 }, l);
            let apart = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: before, b: past, c: 0 }, l);
            ok = self.both(b, ok, apart, l);
        }
        let to_t = b.edge(bt, none);
        let to_h = b.edge(h, args0[0..2]);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: ok, b: to_t, c: to_h }, l);
        if checks {
            self.vblock(b, bc + 1, sk, b.params.len() as u32, 0, fl, bc);
        } else {
            self.vblock(b, bc, sc, b.params.len() as u32, 0, fl, p);
        }
        let stt = b.insts.len() as u32;
        let slot = b.slots.len() as u32;
        let rows = 1u32 << nl;
        let ta = rows;
        let tb_ = rows + nl + 1;
        b.slots.push(Slot { size: 16 * (rows + 2 * (nl + 1)), align_log2: 4, owned_mask: 0 });
        let sa = self.vi(b, Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: slot, b: VNONE, c: VNONE }, l);
        for r in 0..rows + 2 * (nl + 1) {
            let mut row: [u8; 16] = [0x80; 16];
            let mut at: u32 = 0;
            for j in 0..nl {
                if r < rows && (r >> j & 1) != 0 {
                    for q in 0..e {
                        row[(at + q) as usize] = (j * e + q) as u8;
                    }
                    at += e;
                }
                let c = if r >= tb_ {
                    r - tb_
                } else if r >= ta {
                    r - ta
                } else {
                    0
                };
                let from = j + c;
                if r >= ta && r < tb_ == from < nl {
                    for q in 0..e {
                        row[(j * e + q) as usize] = (from % nl * e + q) as u8;
                    }
                }
            }
            let w = b.words.len() as u32;
            for h2 in 0..2usize {
                let mut word: u64 = 0;
                for q in 0..8usize {
                    word |= row[h2 * 8 + q] as u64 << (8 * q) as u64;
                }
                b.words.push(word);
            }
            let rv = self.vi(b, Inst { op: O_WCONST, ty: bt8, aux: 0, a: w, b: 2, c: VNONE }, l);
            let _ = self.vi(b, Inst { op: O_STORE, ty: T_NONE, aux: 4, a: sa, b: rv, c: 16 * r }, l);
        }
        let w = b.words.len() as u32;
        let per = 8 / e;
        for q in 0..2u32 {
            let mut word: u64 = 0;
            for j in 0..per {
                word |= (q * per + j) as u64 << (8 * e * j) as u64;
            }
            b.words.push(word);
        }
        let iota = self.vi(b, Inst { op: O_WCONST, ty: mt, aux: 0, a: w, b: 2, c: VNONE }, l);
        let mut inv = Vector::<Value>::new();
        let mut spl = Vector::<Value>::new();
        for i in bbk.start..bbk.start + bbk.len {
            let t = b.insts[i as usize];
            let k = (i - bbk.start) as usize;
            if k + 1 == bbk.len as usize || kind[k] == SK_ADDR || t.op == O_LOAD {
                continue;
            }
            let ops = [t.a, t.b];
            for q in 0..2usize {
                let v = ops[q];
                if v == VNONE || self.defined_in(v) || inv.contains(&v) {
                    continue;
                }
                inv.push(v);
                spl.push(self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: v, b: VNONE, c: VNONE }, l));
            }
        }
        if !self.defined_in(so.b) && !inv.contains(&so.b) {
            inv.push(so.b);
            spl.push(self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: so.b, b: VNONE, c: VNONE }, l));
        }
        let oa0 = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: ad.aux, a: ad.a, b: k0, c: 0 }, l);
        let old0 = self.vi(
            b,
            Inst { op: O_LOAD, ty: vt, aux: so.aux & ~(MEM_BOOL | MEM_RANGE), a: oa0, b: VNONE, c: 0 },
            l,
        );
        let into = [i0, k0, old0];
        let to_v = b.edge(bv, into[0..3]);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_v, b: 0, c: 0 }, l);
        self.vblock(b, bt, stt, b.params.len() as u32, 0, fl, p);
        let vp = b.params.len() as u32;
        b.params.push(it);
        b.params.push(it);
        b.params.push(vt);
        let vi_ = VPARAM | vp;
        let vk_ = VPARAM | vp + 1;
        let old = VPARAM | vp + 2;
        let sv = b.insts.len() as u32;
        let mut vmap = Vector::<Value>::with_capacity(bbk.len as usize);
        for i in bbk.start..bbk.start + bbk.len - 1 {
            let t = b.insts[i as usize];
            let k = (i - bbk.start) as usize;
            let mut ops = [t.a, t.b];
            for q in 0..2usize {
                let v = ops[q];
                if self.in_body(b, bb, v) {
                    ops[q] = vmap[(v - bbk.start) as usize];
                } else if v != VNONE && !self.defined_in(v) && kind[k] != SK_ADDR && t.op != O_LOAD {
                    ops[q] = self.vmapped(b, bb, &vmap, &inv, &spl, v);
                }
            }
            let x = if kind[k] == SK_ADDR {
                self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: t.aux, a: t.a, b: vi_, c: 0 }, l)
            } else if t.op == O_LOAD {
                self.vi(
                    b,
                    Inst { op: O_LOAD, ty: vt, aux: t.aux & ~(MEM_BOOL | MEM_RANGE), a: ops[0], b: VNONE, c: 0 },
                    l,
                )
            } else if kind[k] == SK_MASK {
                VNONE
            } else {
                self.vi(b, Inst { op: t.op, ty: vt, aux: t.aux, a: ops[0], b: ops[1], c: t.c }, l)
            };
            vmap.push(x);
        }
        let ca = self.vmapped(b, bb, &vmap, &inv, &spl, cm.a);
        let cb = self.vmapped(b, bb, &vmap, &inv, &spl, cm.b);
        let val = self.vmapped(b, bb, &vmap, &inv, &spl, so.b);
        let pl = b.pool_list([ca, cb]);
        let bits0 = self.vi(b, Inst { op: O_VOP, ty: T_I8, aux: code, a: pl, b: 2, c: VNONE }, l);
        let pc = self.vi(b, Inst { op: O_POPCNT, ty: T_I8, aux: 0, a: bits0, b: VNONE, c: VNONE }, l);
        let (bits, cnt8) = if skip_t {
            let full = self.vconst(b, T_I8, (1u32 << nl) - 1, l);
            let bx = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: bits0, b: full, c: 0 }, l);
            let nk = self.vconst(b, T_I8, nl, l);
            (bx, self.vi(b, Inst { op: O_SUB, ty: T_I8, aux: 0, a: nk, b: pc, c: 0 }, l))
        } else {
            (bits0, pc)
        };
        let cnt = self.vi(b, Inst { op: O_ZEXT, ty: it, aux: 0, a: cnt8, b: VNONE, c: VNONE }, l);
        let bz = self.vi(b, Inst { op: O_ZEXT, ty: it, aux: 0, a: bits, b: VNONE, c: VNONE }, l);
        let ra = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 16 | PTR_INBOUNDS, a: sa, b: bz, c: 0 }, l);
        let row = self.vi(b, Inst { op: O_LOAD, ty: bt8, aux: 4, a: ra, b: VNONE, c: 0 }, l);
        let vb8 = self.vi(b, Inst { op: O_BITCAST, ty: bt8, aux: 0, a: val, b: VNONE, c: VNONE }, l);
        let sl = b.pool_list([vb8, row]);
        let sh = self.vi(
            b,
            Inst {
                op: O_VOP,
                ty: bt8,
                aux: (core::OP_SIMD + core::SIMD_SWIZZLE_ZERO as u32) as u16,
                a: sl,
                b: 2,
                c: VNONE,
            },
            l,
        );
        let packed = self.vi(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: sh, b: VNONE, c: VNONE }, l);
        let oa = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: ad.aux, a: ad.a, b: vk_, c: 0 }, l);
        let cl = self.vi(b, Inst { op: O_TRUNC, ty: lane_type(mt), aux: 0, a: cnt, b: VNONE, c: VNONE }, l);
        let cs = self.vi(b, Inst { op: O_SPLAT, ty: mt, aux: 0, a: cl, b: VNONE, c: VNONE }, l);
        let lm = self.vi(b, Inst { op: O_VCMP, ty: mt, aux: C_ULT, a: iota, b: cs, c: VNONE }, l);
        let res = self.vi(b, Inst { op: O_VSEL, ty: vt, aux: 0, a: lm, b: packed, c: old }, l);
        let _ = self.vi(b, Inst { op: O_STORE, ty: T_NONE, aux: so.aux, a: oa, b: res, c: 0 }, l);
        let nxt = self.vi(
            b,
            Inst { op: O_LOAD, ty: vt, aux: so.aux & ~(MEM_BOOL | MEM_RANGE), a: oa, b: VNONE, c: 16 },
            l,
        );
        let ca_ = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 16 | PTR_INBOUNDS, a: sa, b: cnt, c: 16 * ta }, l);
        let cb_ = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 16 | PTR_INBOUNDS, a: sa, b: cnt, c: 16 * tb_ }, l);
        let rwa = self.vi(b, Inst { op: O_LOAD, ty: bt8, aux: 4, a: ca_, b: VNONE, c: 0 }, l);
        let rwb = self.vi(b, Inst { op: O_LOAD, ty: bt8, aux: 4, a: cb_, b: VNONE, c: 0 }, l);
        let o8 = self.vi(b, Inst { op: O_BITCAST, ty: bt8, aux: 0, a: old, b: VNONE, c: VNONE }, l);
        let n8 = self.vi(b, Inst { op: O_BITCAST, ty: bt8, aux: 0, a: nxt, b: VNONE, c: VNONE }, l);
        let pa_ = b.pool_list([o8, rwa]);
        let pb_ = b.pool_list([n8, rwb]);
        let swz = (core::OP_SIMD + core::SIMD_SWIZZLE_ZERO as u32) as u16;
        let sa_ = self.vi(b, Inst { op: O_VOP, ty: bt8, aux: swz, a: pa_, b: 2, c: VNONE }, l);
        let sb_ = self.vi(b, Inst { op: O_VOP, ty: bt8, aux: swz, a: pb_, b: 2, c: VNONE }, l);
        let s8 = self.vi(b, Inst { op: O_OR, ty: bt8, aux: 0, a: sa_, b: sb_, c: 0 }, l);
        let old2 = self.vi(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: s8, b: VNONE, c: VNONE }, l);
        let i2 = self.vi(b, Inst { op: O_ADD, ty: it, aux: 0, a: vi_, b: vl, c: 0 }, l);
        let k2 = self.vi(b, Inst { op: O_ADD, ty: it, aux: 0, a: vk_, b: cnt, c: 0 }, l);
        let ie2 = self.vi(b, Inst { op: O_ADD, ty: it, aux: 0, a: i2, b: vl, c: 0 }, l);
        let c1 = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: ie2, b: n, c: 0 }, l);
        let ke2 = self.vi(b, Inst { op: O_ADD, ty: it, aux: 0, a: k2, b: vl2, c: 0 }, l);
        let c2 = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: ke2, b: len, c: 0 }, l);
        let more = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: c1, b: c2, c: 0 }, l);
        let nx = [i2, k2, old2];
        let again = b.edge(bv, nx[0..3]);
        let hx = ast::pick(first_i, [i2, k2], [k2, i2]);
        let out = b.edge(h, hx[0..2]);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: more, b: again, c: out }, l);
        self.vblock(b, bv, sv, vp, 3, fl | BLOCK_NOVEC, p);
        let ent = b.edge(bc, none);
        if fp == F_JMP {
            b.insts.index_mut(tp as usize).a = ent;
        } else if pe == pt.b {
            b.insts.index_mut(tp as usize).b = ent;
        } else {
            b.insts.index_mut(tp as usize).c = ent;
        }
        b.blocks.index_mut(h as usize).flags |= BLOCK_NOVEC;
        return true;
    }

    const fn vmapped(
        self: &Self,
        b: &Body,
        bb: u32,
        vmap: &Vector<Value>,
        inv: &Vector<Value>,
        spl: &Vector<Value>,
        v: Value,
    ) Value {
        if self.in_body(b, bb, v) {
            return vmap[(v - b.blocks[bb as usize].start) as usize];
        }
        for q in 0..inv.len() {
            if inv[q] == v {
                return spl[q];
            }
        }
        return VNONE;
    }

    fn scan_first(self: &mut Self, b: &mut Body, ls: &ScanLane, x0: Value, ml: Value, to_v: u32, to_xm: u32, l: u32) Value {
        let vt = ls.vt;
        let ty = lane_type(vt);
        let n = lanes(vt);
        let it = b.type_of(ml);
        let lb = type_bits(ty, 8);
        let w = b.words.len() as u32;
        let nw = (n * lb + 63) / 64;
        b.words.resize_default(b.words.len() + nw as usize);
        for k in 0..n {
            let bit = (k * lb) as u64;
            let at = (w as u64 + bit / 64) as usize;
            b.words[at] = b.words[at] | k as u64 << bit % 64;
        }
        let iota = self.vi(b, Inst { op: O_WCONST, ty: vt, aux: 0, a: w, b: nw, c: VNONE }, l);
        let mlt = if ty == it {
            ml
        } else {
            self.vi(b, Inst { op: O_TRUNC, ty: ty, aux: 0, a: ml, b: VNONE, c: VNONE }, l)
        };
        let ms = self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: mlt, b: VNONE, c: VNONE }, l);
        let after = self.vi(b, Inst { op: O_VCMP, ty: ls.mt, aux: C_UGE, a: iota, b: ms, c: 0 }, l);
        let s1 = self.vi(b, Inst { op: O_AND, ty: ls.mt, aux: 0, a: x0, b: after, c: 0 }, l);
        let on0 = self.scan_stays(b, ls, s1, l);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: on0, b: to_v, c: to_xm }, l);
        return s1;
    }

    fn scan_bits(self: &mut Self, b: &mut Body, x: Value, l: u32) Value {
        if !self.vmsk {
            return self.nibbles(b, x, l);
        }
        let bt = vec_type(T_I8, 16);
        let y = if b.type_of(x) == bt {
            x
        } else {
            self.vi(b, Inst { op: O_BITCAST, ty: bt, aux: 0, a: x, b: VNONE, c: VNONE }, l)
        };
        let z = self.vsplat_const(b, bt, 0, l);
        let ops = [y, z];
        let at = b.pool_list(ops[0..2]);
        let code = (core::OP_SIMD + core::SIMD_CMP_LT as u32) as u16 | VOP_SIGNED;
        let m = self.vi(b, Inst { op: O_VOP, ty: T_I16, aux: code, a: at, b: 2, c: VNONE }, l);
        return self.vi(b, Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: m, b: VNONE, c: VNONE }, l);
    }

    pub(module) fn nibbles(self: &mut Self, b: &mut Body, x: Value, l: u32) Value {
        let ht = vec_type(T_I16, 8);
        let h = self.vi(b, Inst { op: O_BITCAST, ty: ht, aux: 0, a: x, b: VNONE, c: VNONE }, l);
        let k4 = self.vsplat_const(b, ht, 4, l);
        let sh = self.vi(b, Inst { op: O_LSHR, ty: ht, aux: 0, a: h, b: k4, c: 0 }, l);
        let nt = vec_type(T_I8, 8);
        let nr = self.vi(b, Inst { op: O_TRUNC, ty: nt, aux: 0, a: sh, b: VNONE, c: VNONE }, l);
        return self.vi(b, Inst { op: O_BITCAST, ty: T_I64, aux: 0, a: nr, b: VNONE, c: VNONE }, l);
    }

    fn scan_at(self: &mut Self, b: &mut Body, ls: &ScanLane, w: Value, bits: u32, j: Value, l: u32) {
        let tz = self.vi(b, Inst { op: O_CTZ, ty: T_I64, aux: CNT_NONZERO, a: w, b: VNONE, c: VNONE }, l);
        self.scan_go(b, ls, tz, bits.trailing_zeros() as u32, j, l);
    }

    fn scan_go(self: &mut Self, b: &mut Body, ls: &ScanLane, bit: Value, s0: u32, j: Value, l: u32) {
        let s = s0 + ast::pick(ls.pa == NONE, 0u32, ls.e.trailing_zeros() as u32);
        let ks = self.vconst(b, T_I64, s, l);
        let by = self.vi(b, Inst { op: O_LSHR, ty: T_I64, aux: 0, a: bit, b: ks, c: 0 }, l);
        let qt = b.type_of(j);
        let ct = ast::pick(ls.pa == NONE, int_type(ls.ptr), qt);
        let d = if ct == T_I64 {
            by
        } else {
            self.vi(b, Inst { op: O_TRUNC, ty: ct, aux: 0, a: by, b: VNONE, c: VNONE }, l)
        };
        let qx = if ls.pa == NONE {
            self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 1, a: j, b: d, c: 0 }, l)
        } else {
            self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: j, b: d, c: 0 }, l)
        };
        let mut at = Vector::<Value>::new();
        for _ in 0..ls.nargs {
            at.push(qx);
        }
        let eh = b.edge(ls.to, &at);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: eh, b: 0, c: 0 }, l);
    }

    fn scan_addr(self: &mut Self, b: &mut Body, j: Value, pa: u32, ba: Value, e: u32, off: i64, l: u32) Value {
        return self.vi(
            b,
            Inst {
                op: O_PTRADD,
                ty: T_PTR,
                aux: ast::pick(pa == NONE, 0u16, e as u16),
                a: ast::pick(pa == NONE, j, ba),
                b: ast::pick(pa == NONE, VNONE, j),
                c: off as u32,
            },
            l,
        );
    }

    fn scan_block(
        self: &mut Self,
        b: &mut Body,
        ls: &ScanLane,
        kind: &Vector<u8>,
        inv: &Vector<Value>,
        spl: &Vector<Value>,
        j: Value,
        l: u32,
    ) Value {
        let hb = b.blocks[ls.h as usize];
        let va = self.scan_addr(b, j, ls.pa, ls.ba, ls.e, ls.off, l);
        let vx = self.vi(b, Inst { op: O_LOAD, ty: ls.vt, aux: ls.aux, a: va, b: VNONE, c: 0 }, l);
        self.vmap.truncate(0);
        for i in hb.start..hb.start + hb.len - 1 {
            let t = b.insts[i as usize];
            let mut v = VNONE;
            if i == ls.ld {
                v = vx;
            } else if i != ls.pa {
                let ops = [t.a, t.b];
                let mut vs = [VNONE, VNONE];
                for k in 0..2usize {
                    let o = ops[k];
                    let mut m = VNONE;
                    if self.in_body(b, ls.h, o) {
                        m = self.vmap[(o - hb.start) as usize];
                    }
                    for k2 in 0..inv.len() {
                        if inv[k2] == o {
                            m = spl[k2];
                        }
                    }
                    vs[k] = m;
                }
                v = if t.op == O_ICMP {
                    self.vi(b, Inst { op: O_VCMP, ty: ls.mt, aux: t.aux, a: vs[0], b: vs[1], c: 0 }, l)
                } else {
                    let kt = ast::pick(kind[(i - hb.start) as usize] == SK_MASK, ls.mt, ls.vt);
                    self.vi(b, Inst { op: t.op, ty: kt, aux: 0, a: vs[0], b: vs[1], c: 0 }, l)
                };
            }
            self.vmap.push(v);
        }
        return self.vmap[(ls.test - hb.start) as usize];
    }

    fn scan_leaves(self: &mut Self, b: &mut Body, ls: &ScanLane, m: Value, l: u32) Value {
        if !ls.stay_b {
            return m;
        }
        let t = b.insts[m as usize];
        if t.op == O_VCMP {
            return self.vi(b, Inst { op: O_VCMP, ty: t.ty, aux: opposite(t.aux), a: t.a, b: t.b, c: 0 }, l);
        }
        let ones = self.vsplat_const(b, ls.mt, ~0u64, l);
        return self.vi(b, Inst { op: O_XOR, ty: ls.mt, aux: 0, a: m, b: ones, c: 0 }, l);
    }

    fn scan_stays(self: &mut Self, b: &mut Body, ls: &ScanLane, x: Value, l: u32) Value {
        let rl = lane_type(ls.mt);
        let rc = (core::OP_SIMD + core::SIMD_REDUCE_OR as u32) as u16;
        let red = [x];
        let at = b.pool_list(red[0..1]);
        let rv = self.vi(b, Inst { op: O_VOP, ty: rl, aux: rc, a: at, b: 1, c: VNONE }, l);
        let z = self.vconst(b, rl, 0, l);
        return self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: rv, b: z, c: 0 }, l);
    }

    fn scan_next(self: &mut Self, b: &mut Body, ls: &ScanLane, j: Value, l: u32) Value {
        let vb = type_bytes(ls.vt, 8);
        if ls.pa == NONE {
            return self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: j, b: VNONE, c: vb }, l);
        }
        let qt = b.type_of(j);
        let k = self.vconst(b, qt, vb / ls.e, l);
        return self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: j, b: k, c: 0 }, l);
    }

    fn scan_exit(self: &mut Self, b: &mut Body, ls: &ScanLane, leave: Value, j: Value, l: u32) {
        let vb = type_bytes(ls.vt, 8);
        let wt = vec_type(T_I64, vb / 8);
        let w = self.vi(b, Inst { op: O_BITCAST, ty: wt, aux: 0, a: leave, b: VNONE, c: VNONE }, l);
        let z = self.vconst(b, T_I64, 0, l);
        let mut r = VNONE;
        let mut k = vb / 8;
        while k > 0 {
            k -= 1;
            let wk = self.vi(b, Inst { op: O_VEXTRACT, ty: T_I64, aux: k as u16, a: w, b: VNONE, c: VNONE }, l);
            let tz = self.vi(b, Inst { op: O_CTZ, ty: T_I64, aux: 0, a: wk, b: VNONE, c: VNONE }, l);
            let kb = self.vconst(b, T_I64, 64 * k as u64, l);
            let bit = self.vi(b, Inst { op: O_ADD, ty: T_I64, aux: 0, a: tz, b: kb, c: 0 }, l);
            r = if r == VNONE {
                bit
            } else {
                let nz = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: wk, b: z, c: 0 }, l);
                self.vi(b, Inst { op: O_SELECT, ty: T_I64, aux: 0, a: nz, b: bit, c: r }, l)
            };
        }
        self.scan_go(b, ls, r, 3, j, l);
    }

    const fn counted_down(self: &Self, b: &Body, t: Inst, start: Value, ptr: u32) bool {
        let a = b.insts[t.a as usize];
        if start == VNONE || (start & VFLAG) != 0 || a.op != O_PTRADD || scale_of(a) != type_bytes(t.ty, ptr) || (a.a & (VPARAM | VFLAG)) != 0 || a.b == VNONE {
            return false;
        }
        let off = (a.c as i32) as i64 + (t.c as i32) as i64;
        let below = (a.b & (VPARAM | VFLAG)) == 0 && down_by_one(b, b.insts[a.b as usize], self.viv) && off == 0 || a.b == self.viv && off == -(type_bytes(
            t.ty,
            ptr,
        ) as i64);
        if !below {
            return false;
        }
        let pl = b.insts[a.a as usize];
        if pl.op == O_SLOTADDR {
            let stop = top_of(b, start, type_bits(b.type_of(start), ptr), ZERO_DEPTH);
            let eb = type_bytes(t.ty, ptr) as u64;
            return stop > 0 && stop <= 0x10000000 && stop * eb <= b.slots[pl.a as usize].size as u64;
        }
        return min_of_len(b, start, pl, ptr, GUARD_MIN);
    }

    const fn distance_ok(self: &Self, b: &Body, s: u32, o: u32, d: i64) bool {
        let st = b.insts[s as usize];
        let ot = b.insts[o as usize];
        let step = self.stride(b, st.a) as i64;
        let sw = type_bytes(b.type_of(st.b), 8) as i64;
        if ot.op == O_STORE {
            let ow = type_bytes(b.type_of(ot.b), 8) as i64;
            if step < ow || step < sw {
                return false;
            }
            let r = d.rem_euclid(step);
            if r >= sw && r <= step - ow {
                return true;
            }
            if self.vrev || self.vexit {
                return false;
            }
            let ad = if d < 0 {
                -d
            } else {
                d
            };
            return ad >= (self.vlanes * self.vnv) as i64 * step + sw.max(ow);
        }
        if ot.op != O_LOAD || step < type_bytes(ot.ty, 8) as i64 || step < sw {
            return false;
        }
        let r = d.rem_euclid(step);
        if r >= sw && r <= step - type_bytes(ot.ty, 8) as i64 {
            return true;
        }
        if self.vrev {
            return false;
        }
        if d > 0 {
            return o < s || !self.vexit && self.ahead_load(b, o) != NONE;
        }
        return -d >= (self.vlanes * self.vnv) as i64 * step;
    }

    pub(module) const fn ahead_load(self: &Self, b: &Body, o: u32) u32 {
        let ot = b.insts[o as usize];
        let oa = b.insts[ot.a as usize];
        let mut first = o;
        for y in 0..self.vacc.len() {
            let s = self.vacc[y];
            let st = b.insts[s as usize];
            if st.op != O_STORE || s > o || b.insts[st.a as usize].a != oa.a {
                continue;
            }
            let sa = b.insts[st.a as usize];
            let d = (oa.c as i32) as i64 + (ot.c as i32) as i64 - (sa.c as i32) as i64 - (st.c as i32) as i64;
            if sa.aux != oa.aux || d <= 0 {
                return NONE;
            }
            first = first.min(s);
        }
        return ast::pick(first == o || !self.in_body(b, self.latch, ot.a) || ot.a < first, first, NONE);
    }

    pub(module) const fn apart(self: &Self, cl: Classes, x: u32, y: u32) bool {
        let ox = obj_at(cl, self.orig(x));
        let oy = obj_at(cl, self.orig(y));
        if ox != oy && (ox != NONE && oy != NONE || private_obj(ox) || private_obj(oy)) {
            return true;
        }
        let cx = class_at(cl, self.orig(x));
        let cy = class_at(cl, self.orig(y));
        return cx != cy && self.scope_ok(cl, cx, y) && self.scope_ok(cl, cy, x);
    }

    const fn scope_ok(self: &Self, cl: Classes, c: u8, i: u32) bool {
        if c >= CL_MANY {
            return false;
        }
        if c < 64 && (cl.scoped >> c as u64 & 1) == 0 {
            return true;
        }
        let r = cl.root[c as usize];
        let o = self.orig(i);
        let m = if o as usize < cl.member.len() {
            cl.member[o as usize]
        } else {
            0u64
        };
        return r != NONE && !self.inl[r as usize] && (m >> c as u64 & 1) != 0;
    }
}
