// x86-64 MIR call/tail-call/return ABI, switch lowering, inline asm, and intrinsics.
import lir::ir as *;
import lir::switches as sws;
import codegen::live as lv;
import codegen::abi as ab;
import codegen::place as place;
import codegen::gen_core as gc;
import codegen::greedy_ra as gra;
import target::x64 as x;
import target::x64asm as xa;
import target::x64mir as m;
import target::x64mir_simd as xsimd;
import target::intrin as intrin;
import ast::ast as ast;
import target::x64mir_isel::core as *;

extend Isel {
    // Lower direct, indirect, and tail `O_CALL`/`O_CALLIND` instructions under
    // SysV or Win64 ABI (including Super-C wide-return and internal conventions).
    // Handles pure constant-call folding, outgoing stack arguments, by-ref copies,
    // sret setup, register argument moves, `AL` XMM count for SysV varargs,
    // `memcmp` fast-paths, and scalar/aggregate/SROA return extraction.
    pub(module) fn lower_call(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        bk: Block,
        i: u32,
        t: Inst,
    ) bool {
        let b = cr.b();
        let p = cr.p();
        let sig = t.b;
        let np = b.pool[sig as usize];
        let rt = b.pool[sig as usize + 2];
        let variadic = (b.pool[sig as usize + 1] & SIG_VARIADIC) != 0;
        let is_ind = t.op == O_CALLIND;
        let sc = !is_ind && cfg.win && place::sc_conv(p, b.syms[t.a as usize]);
        let sc_wide = !is_ind && place::sc_wide_ret(p, b.syms[t.a as usize], b.pool[sig as usize + 1]);
        classify_sig(cfg.win, sc, sc_wide, b, sig, cr.ptr, cr.vregs, &mut self.call_lay);
        let is_tail = is_tail_shape(b, cr, cfg.win, cfg.tail_ok, bk, i, t, &self.call_lay);
        if !is_tail && b.tail_call && is_tail_position_call(b, bk, i, t) {
            let _ = cr.refuse("tail call in '@tail_call' function cannot lower to a sibling jump");
            return false;
        }
        let max_cc_regs: u32 = if cfg.win {
            4u32
        } else {
            6u32
        };
        let mut cc_key = String::new();
        if !is_ind && !is_tail && place::const_call_key(cr, i, t, max_cc_regs, !cfg.win && p.pic, &mut cc_key) {
            let mut cc_arg_mask: u64 = 0;
            for k in 0..np {
                cc_arg_mask |= bit(arg_gp(cfg.win, k as u8));
            }
            let abi_clob = ast::pick(cfg.win, ABI_CLOB_WIN, ABI_CLOB_SYSV) | if cfg.win && mf.uses_ymm {
                0xFFFFFFFF0000u64
            } else {
                0u64
            };
            let mut clob_mask = abi_clob | cc_arg_mask;
            let callee_sym = b.syms[t.a as usize];
            if place::preserve_most(p, callee_sym, b.pool[sig as usize + 1]) {
                let pm_m = bit(x::RAX) | bit(x::RDX) | abi_clob & ~0xFFFFu64 | cc_arg_mask;
                clob_mask &= pm_m;
            }
            if cr.lv.clob_at.len() == cr.lv.order.len() + 1 {
                let a = cr.lv.clob_at[self.cur_ord as usize] as usize;
                let z = cr.lv.clob_at[self.cur_ord as usize + 1] as usize;
                for j in a..z {
                    if cr.lv.clob_inst[j] == i {
                        let cm = cr.lv.clob_mask[j];
                        if cm != ~0u64 {
                            clob_mask &= cm & gra::PHYS_MASK | cc_arg_mask;
                        }
                        break;
                    }
                }
            }
            let is_noret = lv::dead_end(p, b, &cr.lv, i as usize, &mut cr.uses);
            let call_idx = mf.calls.len() as u32;
            mf.calls.push(
                m::MirCall {
                    sym: i,
                    ext_kind: 28,
                    is_indirect: false,
                    is_tail: false,
                    is_noret: is_noret,
                    has_al: false,
                    al_count: 0,
                    arg_mask: 0,
                    ret_mask: 0,
                    clob_mask: clob_mask,
                },
            );
            let mut ci = m::minit(m::MI_CALL, 0);
            ci.imm_idx = call_idx;
            ci.fl |= m::MIF_WFLAGS;
            self.emit(ci);
            mf.called = true;
            return false;
        }
        let mut ref_offs = Vector::<u32>::new();
        fill(&mut ref_offs, np as usize, NONE);
        // Phase 1: marshal stack-passed and by-ref arguments before writing
        // outgoing argument registers (avoiding clobbering live vregs).
        for k in 0..np {
            let loc = self.call_lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            let pt = b.pool[(sig + 3 + k) as usize];
            let agg = (pt & AGG) != 0;
            if loc.kind == ab::L_STACK {
                let dst_m = MemOp { base: m::MEM_OUT, idx: m::NO_REG, scale: 0, disp: loc.off as i32 };
                if agg {
                    let mut elided_copy = false;
                    if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && b.insts[v as usize].op == O_SLOTADDR {
                        let s = b.insts[v as usize].a as usize;
                        if s < self.slot_off.len() && self.slot_off[s] != NONE && b.slots[s].size >= loc.size {
                            let soff = self.slot_off[s] as i64;
                            let send = soff + loc.size as i64;
                            // Verify no other slot shares bytes with `s` in `[soff .. send)`.
                            let mut ok_elide = true;
                            for s2 in 0..self.slot_off.len() {
                                if s2 != s && self.slot_off[s2] != NONE {
                                    let o2 = self.slot_off[s2] as i64;
                                    let e2 = o2 + b.slots[s2].size as i64;
                                    if o2 < send && soff < e2 {
                                        ok_elide = false;
                                        break;
                                    }
                                }
                            }
                            // Verify every use of `s` in the body is a non-volatile write in `bk` before `i`
                            // (or this single argument `k` of call `i`), with no intervening call/asm.
                            let mut first_use = i;
                            if ok_elide {
                                for a2 in 0..np {
                                    if a2 != k {
                                        let av2 = b.pool[(t.c + a2) as usize];
                                        if (av2 & (VPARAM | VFLAG)) == 0 && av2 != VNONE && b.insts[av2 as usize].op == O_SLOTADDR && b.insts[av2 as usize].a as usize == s {
                                            ok_elide = false;
                                            break;
                                        }
                                    }
                                }
                            }
                            if ok_elide && (rt & AGG) != 0 {
                                let rv2 = b.pool[(t.c + np) as usize];
                                if (rv2 & (VPARAM | VFLAG)) == 0 && rv2 != VNONE && b.insts[rv2 as usize].op == O_SLOTADDR && b.insts[rv2 as usize].a as usize == s {
                                    ok_elide = false;
                                }
                            }
                            if ok_elide {
                                for q2 in 0..cr.lv.order.len() {
                                    let bk2 = b.blocks[cr.lv.order[q2] as usize];
                                    let same_bk = bk2.start == bk.start && bk2.len == bk.len;
                                    for j2 in bk2.start..bk2.start + bk2.len {
                                        let u2 = b.insts[j2 as usize];
                                        if u2.op == O_SLOTADDR && u2.a as usize == s {
                                            if !same_bk || j2 > i {
                                                ok_elide = false;
                                                break;
                                            }
                                            continue;
                                        }
                                        self.tmp_uses.truncate(0);
                                        lv::each_use(b, u2, &mut self.tmp_uses);
                                        let mut touches = false;
                                        for ui2 in 0..self.tmp_uses.len() {
                                            let uv2 = self.tmp_uses[ui2];
                                            if (uv2 & (VPARAM | VFLAG)) == 0 && uv2 != VNONE && b.insts[uv2 as usize].op == O_SLOTADDR && b.insts[uv2 as usize].a as usize == s {
                                                touches = true;
                                                break;
                                            }
                                        }
                                        if !touches {
                                            continue;
                                        }
                                        if !same_bk || j2 > i {
                                            ok_elide = false;
                                            break;
                                        }
                                        if j2 == i {
                                            continue;
                                        }
                                        if u2.op != O_STORE || (u2.aux & MEM_VOLATILE) != 0 || (u2.a & (VPARAM | VFLAG)) != 0 || b.insts[u2.a as usize].op != O_SLOTADDR || b.insts[u2.a as usize].a as usize != s || u2.b == u2.a {
                                            ok_elide = false;
                                            break;
                                        }
                                        if j2 < first_use {
                                            first_use = j2;
                                        }
                                    }
                                    if !ok_elide {
                                        break;
                                    }
                                }
                            }
                            if ok_elide && first_use < i {
                                for j2 in first_use..i {
                                    let op2 = b.insts[j2 as usize].op;
                                    if op2 == O_CALL || op2 == O_CALLIND || op2 == O_ASM || op2 == O_MEMCPY || op2 == O_MEMSET {
                                        ok_elide = false;
                                        break;
                                    }
                                }
                            }
                            if ok_elide && first_use < i {
                                // Scan current staging block's emitted MIR instructions since the last call/asm.
                                let sb_lo = self.sblks[self.cur_sb as usize].insts_lo as usize;
                                let sb_hi = self.sinsts.len();
                                let mut scan_lo = sb_hi;
                                while scan_lo > sb_lo {
                                    let prev_op = self.sinsts[scan_lo - 1].op;
                                    if prev_op == m::MI_CALL || prev_op == m::MI_TAILCALL || prev_op == m::MI_ASM {
                                        break;
                                    }
                                    scan_lo -= 1;
                                }
                                let out_lo = loc.off as i64;
                                let out_hi = out_lo + loc.size as i64;
                                let mut saw_st = false;
                                let mut mir_ok = true;
                                let slot_vreg = self.inst_vreg[v as usize];
                                for mi in scan_lo..sb_hi {
                                    let ins = self.sinsts[mi];
                                    if ins.base == m::MEM_OUT {
                                        let msz = if ins.sz > 0 {
                                            ins.sz as i64
                                        } else {
                                            64i64
                                        };
                                        if ins.idx != m::NO_REG || ins.disp as i64 < out_hi && out_lo < ins.disp as i64 + msz {
                                            mir_ok = false;
                                            break;
                                        }
                                    }
                                    if ins.base != m::MEM_RSP {
                                        continue;
                                    }
                                    if ins.op == m::MI_LEA && ins.idx == m::NO_REG && ins.disp as i64 == soff && ins.dst == slot_vreg {
                                        continue;
                                    }
                                    let is_st = ins.op == m::MI_STORE || ins.op == m::MI_STOREI || ins.op == m::MI_FP_STORE;
                                    let msz = if ins.sz > 0 {
                                        ins.sz as i64
                                    } else {
                                        64i64
                                    };
                                    let m0 = ins.disp as i64;
                                    let m1 = m0 + msz;
                                    if ins.idx != m::NO_REG || m0 < send && soff < m1 {
                                        if !is_st || ins.idx != m::NO_REG || (ins.fl & m::MIF_VOLATILE) != 0 || m0 < soff || m1 > send {
                                            mir_ok = false;
                                            break;
                                        }
                                        saw_st = true;
                                    }
                                }
                                // Also ensure no instruction BEFORE `scan_lo` in `sb` touched `[soff .. send)`
                                // (which would mean an earlier call intervened).
                                if mir_ok && saw_st {
                                    for mi in sb_lo..scan_lo {
                                        let ins = self.sinsts[mi];
                                        if ins.base == m::MEM_RSP {
                                            let msz = if ins.sz > 0 {
                                                ins.sz as i64
                                            } else {
                                                64i64
                                            };
                                            if ins.idx != m::NO_REG || ins.disp as i64 < send && soff < ins.disp as i64 + msz {
                                                mir_ok = false;
                                                break;
                                            }
                                        }
                                    }
                                }
                                if mir_ok && saw_st {
                                    let delta = loc.off as i32 - self.slot_off[s] as i32;
                                    for mi in scan_lo..sb_hi {
                                        let ins = self.sinsts[mi];
                                        if ins.base == m::MEM_RSP && ins.op == m::MI_LEA && ins.idx == m::NO_REG && ins.disp as i64 == soff && ins.dst == slot_vreg {
                                            self.sinsts.index_mut(mi).fl |= m::MIF_DEAD;
                                        } else if ins.base == m::MEM_RSP && ins.disp as i64 >= soff && ins.disp as i64 + ins.sz as i64 <= send {
                                            self.sinsts.index_mut(mi).base = m::MEM_OUT;
                                            self.sinsts.index_mut(mi).disp = ins.disp + delta;
                                        }
                                    }
                                    // Reclaim `s` from `cr.spill_base` when `s` is the topmost allocated slot
                                    // and no scratch, canary, or varargs slots exist above `cr.spill_base`.
                                    if cr.spill_top == 0 && cr.free_slots.len() == 0 && cr.canary < 0 && mf.va_save_off < 0 && self.ret_agg_buf_off == NONE {
                                        let mut max_other: u32 = cfg.out_size;
                                        for s2 in 0..self.slot_off.len() {
                                            if s2 != s && self.slot_off[s2] != NONE {
                                                let end2 = self.slot_off[s2] + b.slots[s2].size.max(1);
                                                if end2 > max_other {
                                                    max_other = end2;
                                                }
                                            }
                                        }
                                        let new_base = max_other + 15 & ~15u32;
                                        if new_base < cr.spill_base && self.slot_off[s] >= new_base {
                                            cr.spill_base = new_base;
                                            mf.spill_base = new_base;
                                            self.slot_off[s] = NONE;
                                        }
                                    }
                                    elided_copy = true;
                                }
                            }
                        }
                    }
                    if !elided_copy {
                        let src_m = self.resolve_addr(cr, mf, v, 0);
                        self.copy_mem_inline(mf, dst_m, src_m, loc.size, false);
                    }
                } else {
                    let vty = b.type_of(v);
                    if vty == T_I128 {
                        let mut st0 = m::minit(m::MI_STORE, 8);
                        st0.src0 = self.use_vreg(v);
                        st0.base = m::MEM_OUT;
                        st0.disp = loc.off as i32;
                        self.emit(st0);
                        let mut st1 = m::minit(m::MI_STORE, 8);
                        st1.src0 = self.use_vreg_hi(v);
                        st1.base = m::MEM_OUT;
                        st1.disp = loc.off as i32 + 8;
                        self.emit(st1);
                    } else if is_vec(vty) {
                        self.store_vec_to_mem(cfg, mf, v, vty, dst_m, 0);
                    } else {
                        let vsz = type_bytes(vty, 8) as u8;
                        if is_float(vty) {
                            let mut st = m::minit(m::MI_FP_STORE, vsz);
                            st.src0 = self.use_vreg(v);
                            st.base = m::MEM_OUT;
                            st.disp = loc.off as i32;
                            st.fl |= m::MIF_FP;
                            self.emit(st);
                        } else {
                            let mut imm: i32 = 0;
                            if imm32_of(b, v, vsz as u32 * 8, &mut imm) {
                                let mut sti = m::minit(m::MI_STOREI, vsz);
                                sti.base = m::MEM_OUT;
                                sti.disp = loc.off as i32;
                                sti.imm_idx = mf.push_imm(imm);
                                self.emit(sti);
                            } else {
                                let mut st = m::minit(m::MI_STORE, vsz);
                                st.src0 = self.use_vreg(v);
                                st.base = m::MEM_OUT;
                                st.disp = loc.off as i32;
                                self.emit(st);
                            }
                        }
                    }
                }
            } else if loc.kind == ab::L_REF_STACK || loc.kind == ab::L_REF_REG {
                let mut pass_direct = false;
                if !agg && b.type_of(v) == T_I128 {
                    let at = cr.slot_alloc(16, 16);
                    let mut st0 = m::minit(m::MI_STORE, 8);
                    st0.src0 = self.use_vreg(v);
                    st0.base = m::MEM_RSP;
                    st0.disp = at as i32;
                    self.emit(st0);
                    let mut st1 = m::minit(m::MI_STORE, 8);
                    st1.src0 = self.use_vreg_hi(v);
                    st1.base = m::MEM_RSP;
                    st1.disp = at as i32 + 8;
                    self.emit(st1);
                    ref_offs[k as usize] = at;
                } else if !agg && is_vec(b.type_of(v)) {
                    let vty = b.type_of(v);
                    let nb = type_bytes(vty, 8);
                    let at = cr.slot_alloc(nb, nb.min(64));
                    self.store_vec_to_mem(
                        cfg,
                        mf,
                        v,
                        vty,
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: at as i32 },
                        0,
                    );
                    ref_offs[k as usize] = at;
                } else {
                    let l = (pt & ~AGG) as usize;
                    let sz = b.pool[l];
                    pass_direct = sz > p.arg_copy && !ab::int128(b, l);
                    if !pass_direct && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_SLOTADDR {
                        let s = b.insts[v as usize].a as usize;
                        let req_al = if ab::int128(b, l) {
                            16u32
                        } else {
                            1u32 << (b.slots[s].align_log2 as u32).min(4)
                        };
                        if s < self.slot_off.len() && self.slot_off[s] != NONE && self.slot_off[s] % req_al == 0 {
                            let mut dead_after = true;
                            for a2 in 0..np {
                                if a2 != k {
                                    let av2 = b.pool[(t.c + a2) as usize];
                                    if (av2 & (VPARAM | VFLAG)) == 0 && av2 != VNONE && b.insts[av2 as usize].op == O_SLOTADDR && b.insts[av2 as usize].a as usize == s {
                                        dead_after = false;
                                        break;
                                    }
                                }
                            }
                            if dead_after && (b.pool[sig as usize + 2] & AGG) != 0 {
                                let rv2 = b.pool[(t.c + np) as usize];
                                if (rv2 & (VPARAM | VFLAG)) == 0 && rv2 != VNONE && b.insts[rv2 as usize].op == O_SLOTADDR && b.insts[rv2 as usize].a as usize == s {
                                    dead_after = false;
                                }
                            }
                            if dead_after {
                                // Also reject if `O_SLOTADDR(s)` escaped earlier in the current block
                                // (anything other than direct load or write-destination into `s`).
                                for j0 in bk.start..i {
                                    let u0 = b.insts[j0 as usize];
                                    if u0.op == O_SLOTADDR {
                                        continue;
                                    }
                                    self.tmp_uses.truncate(0);
                                    lv::each_use(b, u0, &mut self.tmp_uses);
                                    for ui0 in 0..self.tmp_uses.len() {
                                        let uv0 = self.tmp_uses[ui0];
                                        if (uv0 & (VPARAM | VFLAG)) == 0 && uv0 != VNONE && b.insts[uv0 as usize].op == O_SLOTADDR && b.insts[uv0 as usize].a as usize == s {
                                            let safe_use = u0.op == O_LOAD && u0.a == uv0 || u0.op == O_STORE && u0.a == uv0 && u0.b != uv0 || (u0.op == O_MEMCPY || u0.op == O_MEMSET) && u0.a == uv0 && u0.b != uv0 && u0.c != uv0;
                                            if !safe_use {
                                                dead_after = false;
                                                break;
                                            }
                                        }
                                    }
                                    if !dead_after {
                                        break;
                                    }
                                }
                            }
                            if dead_after {
                                for q2 in 0..cr.lv.order.len() {
                                    let bk2 = b.blocks[cr.lv.order[q2] as usize];
                                    let same_bk = bk2.start == bk.start && bk2.len == bk.len;
                                    let start2 = if same_bk {
                                        i + 1
                                    } else {
                                        bk2.start
                                    };
                                    for j2 in start2..bk2.start + bk2.len {
                                        let u2 = b.insts[j2 as usize];
                                        if u2.op == O_SLOTADDR && u2.a as usize == s {
                                            dead_after = false;
                                            break;
                                        }
                                        self.tmp_uses.truncate(0);
                                        lv::each_use(b, u2, &mut self.tmp_uses);
                                        for ui2 in 0..self.tmp_uses.len() {
                                            let uv2 = self.tmp_uses[ui2];
                                            if (uv2 & (VPARAM | VFLAG)) == 0 && uv2 != VNONE && b.insts[uv2 as usize].op == O_SLOTADDR && b.insts[uv2 as usize].a as usize == s {
                                                dead_after = false;
                                                break;
                                            }
                                        }
                                        if !dead_after {
                                            break;
                                        }
                                    }
                                    if !dead_after {
                                        break;
                                    }
                                }
                            }
                            if dead_after {
                                pass_direct = true;
                            }
                        }
                    }
                    if !pass_direct {
                        let at = cr.slot_alloc(sz, 16);
                        let src_m = self.resolve_addr(cr, mf, v, 0);
                        self.copy_mem_inline(
                            mf,
                            MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: at as i32 },
                            src_m,
                            sz,
                            false,
                        );
                        ref_offs[k as usize] = at;
                    }
                }
                if loc.kind == ab::L_REF_STACK {
                    let ptr_v = if pass_direct {
                        self.use_vreg(v)
                    } else {
                        let tv = mf.new_vreg(false);
                        self.emit_lea(
                            mf,
                            tv,
                            MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: ref_offs[k as usize] as i32 },
                            true,
                        );
                        tv
                    };
                    let mut st = m::minit(m::MI_STORE, 8);
                    st.src0 = ptr_v;
                    st.base = m::MEM_OUT;
                    st.disp = loc.off as i32;
                    self.emit(st);
                }
            }
        }
        let mut reg_arg_vals = Vector::<(u32, u32, u8, bool, u8)>::new();
        let mut arg_mask: u64 = 0;
        for k in 0..np {
            let loc = self.call_lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            let pt = b.pool[(sig + 3 + k) as usize];
            let agg = (pt & AGG) != 0;
            if loc.kind == ab::L_REF_REG {
                let pa = self.call_lay.parts[loc.p0 as usize];
                let ptr_v = if ref_offs[k as usize] == NONE {
                    if agg && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_SLOTADDR && b.insts[v as usize].a as usize < self.slot_off.len() && self.slot_off[b.insts[v as usize].a as usize] != NONE {
                        let tv = mf.new_vreg(false);
                        self.emit_lea(
                            mf,
                            tv,
                            MemOp {
                                base: m::MEM_RSP,
                                idx: m::NO_REG,
                                scale: 0,
                                disp: self.slot_off[b.insts[v as usize].a as usize] as i32,
                            },
                            true,
                        );
                        tv
                    } else {
                        self.use_vreg(v)
                    }
                } else {
                    let tv = mf.new_vreg(false);
                    self.emit_lea(
                        mf,
                        tv,
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: ref_offs[k as usize] as i32 },
                        true,
                    );
                    tv
                };
                reg_arg_vals.push((pa.reg as u32, ptr_v, 8, false, 0));
                arg_mask |= bit(pa.reg);
                continue;
            }
            if loc.kind != ab::L_REG {
                continue;
            }
            if agg {
                let mut relayed = false;
                if cr.lv.relay.len() != 0 && (v & (VPARAM | VFLAG)) == 0 && v != VNONE && b.insts[v as usize].op == O_SLOTADDR {
                    let s = b.insts[v as usize].a;
                    let (rlo, rhi) = cr.lv.relayed_of(i);
                    for rq_i in rlo..rhi {
                        let rq = cr.lv.relayed[rq_i as usize];
                        let st = b.insts[(rq & 0xFFFFFFFF) as usize];
                        if b.insts[st.a as usize].a != s {
                            continue;
                        }
                        let pq = place::arg_part_ex(
                            b,
                            &self.call_lay,
                            cr.ptr,
                            loc,
                            st,
                            cfg.cpu.vector >= 16,
                            cfg.cpu.vector >= 16,
                        );
                        if pq == NONE {
                            continue;
                        }
                        relayed = true;
                        if (pq & place::SPAN4) != 0 {
                            let q0 = pq & ~place::SPAN4;
                            let vty = b.type_of(st.b);
                            let pa0 = self.call_lay.parts[(loc.p0 + q0) as usize];
                            let pa1 = self.call_lay.parts[(loc.p0 + q0 + 1) as usize];
                            let pa2 = self.call_lay.parts[(loc.p0 + q0 + 2) as usize];
                            let pa3 = self.call_lay.parts[(loc.p0 + q0 + 3) as usize];
                            let p0 = m::FP_BASE + pa0.reg as u32;
                            let p1 = m::FP_BASE + pa1.reg as u32;
                            let p2 = m::FP_BASE + pa2.reg as u32;
                            let p3 = m::FP_BASE + pa3.reg as u32;
                            if vec_is_pair(cfg.cpu, vty) {
                                let sv_lo = self.use_vreg(st.b);
                                let sv_hi = self.use_vreg_hi(st.b);
                                let v0 = mf.new_vreg(true);
                                self.emit_copy(v0, sv_lo, 8, true);
                                let v1 = mf.new_vreg(true);
                                self.emit_vec_shuf(m::FP_PSHUFD, v1, sv_lo, 0xEEu8);
                                let v2 = mf.new_vreg(true);
                                self.emit_copy(v2, sv_hi, 8, true);
                                let v3 = mf.new_vreg(true);
                                self.emit_vec_shuf(m::FP_PSHUFD, v3, sv_hi, 0xEEu8);
                                reg_arg_vals.push((p0, v0, 8, true, 0));
                                reg_arg_vals.push((p1, v1, 8, true, 0));
                                reg_arg_vals.push((p2, v2, 8, true, 0));
                                reg_arg_vals.push((p3, v3, 8, true, 0));
                            } else {
                                let sv = self.use_vreg(st.b);
                                let v0 = mf.new_vreg(true);
                                self.emit_copy(v0, sv, 8, true);
                                let v1 = mf.new_vreg(true);
                                self.emit_vec_shuf(m::FP_PSHUFD, v1, sv, 0xEEu8);
                                let v2 = mf.new_vreg(true);
                                let ms2 = m::MirSimd {
                                    kind: m::MS_VEXTRACT,
                                    ty: T_F64,
                                    src_ty: vec_type(T_F64, 4),
                                    src_ty2: T_NONE,
                                    aux: 2,
                                    clob: xsimd::CLOB_V1,
                                    imm0: 0,
                                    imm1: 0,
                                    w_lo: 0,
                                    w_len: 0,
                                };
                                self.emit_simd(
                                    mf,
                                    ms2,
                                    16,
                                    v2,
                                    sv,
                                    m::NO_REG,
                                    m::NO_REG,
                                    m::NO_REG,
                                    m::MIF_FP | m::MIF_EARLY_CLOB,
                                );
                                let v3 = mf.new_vreg(true);
                                self.emit_vec_shuf(m::FP_PSHUFD, v3, v2, 0xEEu8);
                                reg_arg_vals.push((p0, v0, 8, true, 0));
                                reg_arg_vals.push((p1, v1, 8, true, 0));
                                reg_arg_vals.push((p2, v2, 8, true, 0));
                                reg_arg_vals.push((p3, v3, 8, true, 0));
                            }
                            arg_mask |= bit(p0) | bit(p1) | bit(p2) | bit(p3);
                            continue;
                        }
                        if (pq & place::SPAN) != 0 {
                            let q0 = pq & ~place::SPAN;
                            let pa0 = self.call_lay.parts[(loc.p0 + q0) as usize];
                            let pa1 = self.call_lay.parts[(loc.p0 + q0 + 1) as usize];
                            let p0 = m::FP_BASE + pa0.reg as u32;
                            let p1 = m::FP_BASE + pa1.reg as u32;
                            let sv = self.use_vreg(st.b);
                            let v0 = mf.new_vreg(true);
                            self.emit_copy(v0, sv, 8, true);
                            let v1 = mf.new_vreg(true);
                            self.emit_vec_shuf(m::FP_PSHUFD, v1, sv, 0xEEu8);
                            reg_arg_vals.push((p0, v0, 8, true, 0));
                            reg_arg_vals.push((p1, v1, 8, true, 0));
                            arg_mask |= bit(p0) | bit(p1);
                            continue;
                        }
                        let pa = self.call_lay.parts[(loc.p0 + pq) as usize];
                        let phys = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        let sty = b.type_of(st.b);
                        let sv0 = self.use_vreg(st.b);
                        let sv = if is_float(sty) != pa.v {
                            let csz = type_bytes(sty, 8) as u8;
                            let tv = mf.new_vreg(pa.v);
                            let mut cvt = m::minit(m::MI_FP_CVT, csz);
                            cvt.sub = ast::pick(pa.v, m::CVT_GP_XMM, m::CVT_XMM_GP);
                            cvt.scale = csz;
                            cvt.dst = tv;
                            cvt.src0 = sv0;
                            cvt.fl |= m::MIF_FP;
                            self.emit(cvt);
                            tv
                        } else {
                            sv0
                        };
                        let ssz = if pa.v {
                            pa.size
                        } else {
                            wsz(type_bits(sty, 8))
                        };
                        reg_arg_vals.push((phys, sv, ssz, pa.v, 0));
                        arg_mask |= bit(phys);
                    }
                }
                if relayed {
                    continue;
                }
                let src_m = self.resolve_addr(cr, mf, v, 0);
                let (b_reg, b_disp) = if src_m.idx == m::NO_REG && src_m.base != m::MEM_RIP {
                    (src_m.base, src_m.disp)
                } else {
                    let bv = mf.new_vreg(false);
                    self.emit_lea(mf, bv, src_m, false);
                    (bv, 0i32)
                };
                for q in 0..loc.n as u32 {
                    let pa = self.call_lay.parts[(loc.p0 + q) as usize];
                    if pa.v {
                        let tv = if pa.size >= 32 {
                            mf.new_vec_vreg(pa.size)
                        } else {
                            mf.new_vreg(true)
                        };
                        let mut ld = m::minit(m::MI_FP_LOAD, pa.size);
                        ld.dst = tv;
                        ld.base = b_reg;
                        ld.disp = b_disp + pa.off as i32;
                        ld.fl |= m::MIF_FP;
                        self.emit(ld);
                        let phys = m::FP_BASE + pa.reg as u32;
                        reg_arg_vals.push((phys, tv, pa.size, true, 0));
                        arg_mask |= bit(phys);
                    } else {
                        let tv = mf.new_vreg(false);
                        self.load_part_gp(mf, tv, b_reg, b_disp + pa.off as i32, pa.size);
                        let phys = pa.reg as u32;
                        reg_arg_vals.push((phys, tv, 8, false, 0));
                        arg_mask |= bit(phys);
                    }
                }
            } else {
                let vty = b.type_of(v);
                if vty == T_I128 && loc.n == 2 {
                    let pa0 = self.call_lay.parts[loc.p0 as usize];
                    let pa1 = self.call_lay.parts[(loc.p0 + 1) as usize];
                    reg_arg_vals.push((pa0.reg as u32, self.use_vreg(v), 8, false, 0));
                    reg_arg_vals.push((pa1.reg as u32, self.use_vreg_hi(v), 8, false, 0));
                    arg_mask |= bit(pa0.reg) | bit(pa1.reg);
                } else if is_vec(vty) {
                    let nb = type_bytes(vty, 8);
                    let pa0 = self.call_lay.parts[loc.p0 as usize];
                    if loc.n == 1 && pa0.v && xsimd::in_reg_of(cfg.cpu, vty) && pa0.size as u32 == nb {
                        let phys = m::FP_BASE + pa0.reg as u32;
                        reg_arg_vals.push((phys, self.use_vreg(v), nb as u8, true, 0));
                        arg_mask |= bit(phys);
                    } else if loc.n == 1 && !pa0.v && nb == 8 && pa0.size == 8 && xsimd::in_reg_of(cfg.cpu, vty) {
                        let gv = mf.new_vreg(false);
                        let mut cvt = m::minit(m::MI_FP_CVT, 8);
                        cvt.sub = m::CVT_XMM_GP;
                        cvt.scale = 8;
                        cvt.dst = gv;
                        cvt.src0 = self.use_vreg(v);
                        cvt.fl |= m::MIF_FP;
                        self.emit(cvt);
                        reg_arg_vals.push((pa0.reg as u32, gv, 8, false, 0));
                        arg_mask |= bit(pa0.reg);
                    } else {
                        let soff = self.vec_to_slot(cr, cfg, mf, v, vty);
                        for q in 0..loc.n as u32 {
                            let pa = self.call_lay.parts[(loc.p0 + q) as usize];
                            if pa.v {
                                let tv = mf.new_vec_vreg(pa.size);
                                let mut ld = m::minit(m::MI_FP_LOAD, pa.size);
                                ld.dst = tv;
                                ld.base = m::MEM_RSP;
                                ld.disp = soff + pa.off as i32;
                                ld.fl |= m::MIF_FP;
                                self.emit(ld);
                                let phys = m::FP_BASE + pa.reg as u32;
                                reg_arg_vals.push((phys, tv, pa.size, true, 0));
                                arg_mask |= bit(phys);
                            } else {
                                let tv = mf.new_vreg(false);
                                self.load_part_gp(mf, tv, m::MEM_RSP, soff + pa.off as i32, pa.size);
                                reg_arg_vals.push((pa.reg as u32, tv, 8, false, 0));
                                arg_mask |= bit(pa.reg);
                            }
                        }
                    }
                } else {
                    let vsz = type_bytes(vty, 8) as u8;
                    let sv = self.use_vreg(v);
                    for q in 0..loc.n as u32 {
                        let pa = self.call_lay.parts[(loc.p0 + q) as usize];
                        let phys = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        if is_float(vty) && !pa.v {
                            let gv = mf.new_vreg(false);
                            let mut cvt = m::minit(m::MI_FP_CVT, vsz);
                            cvt.sub = m::CVT_XMM_GP;
                            cvt.scale = vsz;
                            cvt.dst = gv;
                            cvt.src0 = sv;
                            cvt.fl |= m::MIF_FP;
                            self.emit(cvt);
                            reg_arg_vals.push((phys, gv, vsz, false, 0));
                        } else {
                            let ext = if q == 0 {
                                loc.ext
                            } else {
                                0
                            };
                            let msz = if pa.v || ext != 0 {
                                vsz
                            } else {
                                wsz(vsz as u32 * 8)
                            };
                            reg_arg_vals.push((phys, sv, msz, pa.v, ext));
                        }
                        arg_mask |= bit(phys);
                    }
                }
            }
        }
        let mut vec_sret_off: i32 = -1;
        // Phase 2: bind `sret`, move register arguments into physical ABI regs,
        // emit the `MI_CALL`/`MI_TAILCALL` instruction with clobber masks.
        if self.call_lay.ret.kind == ab::L_SRET {
            let sret_phys = arg_gp(cfg.win, 0) as u32;
            let sret_ptr = if (rt & AGG) != 0 {
                self.use_vreg(b.pool[(t.c + np) as usize])
            } else {
                vec_sret_off = self.vec_dst_slot(cr, cfg, i, t.ty);
                let pv = mf.new_vreg(false);
                self.emit_lea(mf, pv, MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: vec_sret_off }, false);
                pv
            };
            reg_arg_vals.push((sret_phys, sret_ptr, 8, false, 0));
            arg_mask |= bit(sret_phys);
        }
        for q in 0..reg_arg_vals.len() {
            let (phys, sv, sz, is_fp, ext) = reg_arg_vals[q];
            if ext == 1 {
                self.emit_movzx(phys, sv, sz, 4);
            } else if ext == 2 {
                self.emit_movsx(phys, sv, sz, 4);
            } else {
                self.emit_copy(phys, sv, sz, is_fp);
            }
        }
        let has_al = variadic && !cfg.win;
        let al_count = ast::pick(has_al, self.call_lay.vr_used, 0u8);
        let tail_ind_reg = if is_ind && is_tail {
            self.emit_copy(x::R11, self.use_vreg(t.a), 8, false);
            arg_mask |= bit(x::R11);
            x::R11 as u32
        } else {
            m::NO_REG
        };
        let mut ret_mask: u64 = 0;
        if self.call_lay.ret.kind == ab::L_REG {
            for q in 0..self.call_lay.ret.n as u32 {
                let pa = self.call_lay.parts[(self.call_lay.ret.p0 + q) as usize];
                let phys = if pa.v {
                    m::FP_BASE + pa.reg as u32
                } else {
                    pa.reg as u32
                };
                ret_mask |= bit(phys);
            }
        } else if self.call_lay.ret.kind == ab::L_SRET {
            ret_mask |= bit(x::RAX);
        }
        let abi_clob = ast::pick(cfg.win, ABI_CLOB_WIN, ABI_CLOB_SYSV) | if cfg.win && mf.uses_ymm {
            0xFFFFFFFF0000u64
        } else {
            0u64
        };
        let mut clob_mask = abi_clob | arg_mask | ret_mask;
        if !is_ind {
            let callee_sym = b.syms[t.a as usize];
            if place::preserve_most(p, callee_sym, b.pool[sig as usize + 1]) {
                let pm_m = bit(x::RAX) | bit(x::RDX) | abi_clob & ~0xFFFFu64 | arg_mask | ret_mask;
                clob_mask &= pm_m;
            }
            if cr.lv.clob_at.len() == cr.lv.order.len() + 1 {
                let a = cr.lv.clob_at[self.cur_ord as usize] as usize;
                let z = cr.lv.clob_at[self.cur_ord as usize + 1] as usize;
                for j in a..z {
                    if cr.lv.clob_inst[j] == i {
                        let cm = cr.lv.clob_mask[j];
                        if cm != ~0u64 {
                            clob_mask &= cm & gra::PHYS_MASK | arg_mask | ret_mask;
                        }
                        break;
                    }
                }
            }
        }
        if has_al {
            clob_mask |= bit(x::RAX);
        }
        let is_noret = !is_ind && !is_tail && lv::dead_end(p, b, &cr.lv, i as usize, &mut cr.uses);
        let mut call_ext: u8 = 0;
        if !is_ind && !is_tail && t.aux == 3 && t.ty == T_I32 && !cr.rare(i) && i as usize < cr.lv.uses.len() && cr.lv.uses[i as usize] == 1 {
            let cs = p.syms[b.syms[t.a as usize] as usize];
            if cs.ext && p.spell(cs.name) == "memcmp" && !place::cold_abi(
                p.syms[cfg.sym as usize],
                p.spell(p.syms[cfg.sym as usize].name),
            ) {
                for j in i + 1..bk.start + bk.len {
                    let u = b.insts[j as usize];
                    if u.op == O_ICMP && (u.aux == C_EQ || u.aux == C_NE) {
                        let mut kv: u64 = 1;
                        if u.a == i && lv::const_of(b, u.b, &mut kv) && kv == 0 || u.b == i && lv::const_of(
                            b,
                            u.a,
                            &mut kv,
                        ) && kv == 0 {
                            call_ext = 27;
                            break;
                        }
                    }
                }
            }
        }
        let call_idx = mf.calls.len() as u32;
        mf.calls.push(
            m::MirCall {
                sym: ast::pick(is_ind || call_ext != 0, NONE, t.a),
                ext_kind: call_ext,
                is_indirect: is_ind,
                is_tail: is_tail,
                is_noret: is_noret,
                has_al: has_al,
                al_count: al_count,
                arg_mask: arg_mask,
                ret_mask: ret_mask,
                clob_mask: clob_mask,
            },
        );
        let mut ci = m::minit(ast::pick(is_tail, m::MI_TAILCALL, m::MI_CALL), 0);
        ci.imm_idx = call_idx;
        if is_ind {
            ci.src0 = if is_tail {
                tail_ind_reg
            } else {
                self.use_vreg(t.a)
            };
        }
        ci.fl |= m::MIF_WFLAGS;
        if ymm_parts(&self.call_lay) {
            ci.fl |= m::MIF_YMM_CALL;
        }
        let sret_fwd_call = !is_tail && self.call_lay.ret.kind == ab::L_SRET && (rt & AGG) != 0 && b.sig != NONE && cr.self_lay.ret.kind == ab::L_SRET && (b.pool[b.sig as usize + 2] & AGG) != 0 && unwrap_ptradd0(
            b,
            b.pool[(t.c + np) as usize],
        ) == (VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize]);
        self.emit(ci);
        // Phase 3: unpack return value(s) from physical ABI return registers or sret buffer.
        if is_tail {
            return true;
        }
        mf.called = true;
        if sret_fwd_call {
            self.sret_rax_ok = true;
        }
        if vec_sret_off >= 0 && t.ty != T_NONE {
            self.vec_from_slot(cfg, mf, i, t.ty, vec_sret_off);
            return false;
        }
        if self.call_lay.ret.kind == ab::L_REG {
            if (rt & AGG) != 0 {
                let mut ret_tmps = Vector::<(u32, ab::Part)>::new();
                for q in 0..self.call_lay.ret.n as u32 {
                    let pa = self.call_lay.parts[(self.call_lay.ret.p0 + q) as usize];
                    let phys = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    let tv = if pa.v && pa.size >= 32 {
                        mf.new_vec_vreg(pa.size)
                    } else {
                        mf.new_vreg(pa.v)
                    };
                    let msz = if pa.v {
                        pa.size
                    } else {
                        8u8
                    };
                    self.emit_copy(tv, phys, msz, pa.v);
                    ret_tmps.push((tv, pa));
                }
                let rn = self.res_relay_n[i as usize];
                let rv_v = b.pool[(t.c + np) as usize];
                let rv_sroa_slot = if rn == 0 && (rv_v & (VPARAM | VFLAG)) == 0 && b.insts[rv_v as usize].op == O_SLOTADDR {
                    let s = b.insts[rv_v as usize].a;
                    if s as usize < self.res_sroa_call.len() && self.res_sroa_call[s as usize] == i {
                        s
                    } else {
                        NONE
                    }
                } else {
                    NONE
                };
                if rv_sroa_slot != NONE {
                    let umask = self.res_sroa_used[rv_sroa_slot as usize];
                    for q in 0..ret_tmps.len() {
                        if (umask & 1u8 << q as u8) != 0 {
                            self.res_sroa_vregs.index_mut(rv_sroa_slot as usize)[q] = ret_tmps[q].0;
                        }
                    }
                } else if rn != 0 {
                    let mut pass_lo = NONE;
                    let mut pass_hi = NONE;
                    if self.ret_direct && rn == 2 && cr.self_lay.ret.kind == ab::L_REG && cr.self_lay.ret.n == 1 && cr.self_lay.parts[cr.self_lay.ret.p0 as usize].v && cr.self_lay.parts[cr.self_lay.ret.p0 as usize].size == 16 {
                        let pq0 = place::result_part(&self.call_lay, cr.ptr, b.insts[(i + 1) as usize]);
                        let pq1 = place::result_part(&self.call_lay, cr.ptr, b.insts[(i + 2) as usize]);
                        let (lo_i, hi_i) = if (pq0 & place::HALF_LO) != 0 && (pq1 & place::HALF_HI) != 0 && (pq0 & ~(place::HALF_LO | place::HALF_HI)) == (pq1 & ~(place::HALF_LO | place::HALF_HI)) {
                            (i + 1, i + 2)
                        } else if (pq0 & place::HALF_HI) != 0 && (pq1 & place::HALF_LO) != 0 && (pq0 & ~(place::HALF_LO | place::HALF_HI)) == (pq1 & ~(place::HALF_LO | place::HALF_HI)) {
                            (i + 2, i + 1)
                        } else {
                            (NONE, NONE)
                        };
                        if lo_i != NONE && self.use_cnt[lo_i as usize] == 1 && self.use_cnt[hi_i as usize] == 1 {
                            let ret_v = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
                            let mut saw_lo = false;
                            let mut saw_hi = false;
                            for j2 in i + 3..bk.start + bk.len {
                                let u2 = b.insts[j2 as usize];
                                if u2.op == O_STORE && u2.a == ret_v {
                                    if u2.b == lo_i && u2.c == 0 {
                                        saw_lo = true;
                                    } else if u2.b == hi_i && u2.c == 8 {
                                        saw_hi = true;
                                    }
                                }
                            }
                            if saw_lo && saw_hi {
                                pass_lo = lo_i;
                                pass_hi = hi_i;
                            }
                        }
                    }
                    for j in 0..rn {
                        let li = i + 1 + j;
                        let u = b.insts[li as usize];
                        let pq = place::result_part(&self.call_lay, cr.ptr, u);
                        let p_idx = pq & ~(place::HALF_LO | place::HALF_HI);
                        let (rv_tmp, pa) = ret_tmps[p_idx as usize];
                        if li == pass_lo || li == pass_hi {
                            self.half_xmm_vreg[li as usize] = rv_tmp;
                            continue;
                        }
                        if (pq & place::HALF_LO) != 0 {
                            let mut cvt = m::minit(m::MI_FP_CVT, 8);
                            cvt.sub = m::CVT_XMM_GP;
                            cvt.scale = 8;
                            cvt.dst = self.inst_vreg[li as usize];
                            cvt.src0 = rv_tmp;
                            cvt.fl |= m::MIF_FP;
                            self.emit(cvt);
                        } else if (pq & place::HALF_HI) != 0 {
                            let sh_v = mf.new_vreg(true);
                            let mut sh = m::minit(m::MI_FP_ALU_RR, 16);
                            sh.sub = m::FP_PSRLDQ_I;
                            sh.dst = sh_v;
                            sh.src0 = rv_tmp;
                            sh.disp = 8;
                            sh.fl |= m::MIF_FP | m::MIF_TIED;
                            self.emit(sh);
                            let mut cvt = m::minit(m::MI_FP_CVT, 8);
                            cvt.sub = m::CVT_XMM_GP;
                            cvt.scale = 8;
                            cvt.dst = self.inst_vreg[li as usize];
                            cvt.src0 = sh_v;
                            cvt.fl |= m::MIF_FP;
                            self.emit(cvt);
                        } else if is_float(u.ty) != pa.v {
                            let csz = type_bytes(u.ty, 8) as u8;
                            let mut cvt = m::minit(m::MI_FP_CVT, csz);
                            cvt.sub = ast::pick(is_float(u.ty), m::CVT_GP_XMM, m::CVT_XMM_GP);
                            cvt.scale = csz;
                            cvt.dst = self.inst_vreg[li as usize];
                            cvt.src0 = rv_tmp;
                            cvt.fl |= m::MIF_FP;
                            self.emit(cvt);
                        } else {
                            let rsz = if pa.v {
                                type_bytes(u.ty, 8) as u8
                            } else {
                                wsz(type_bits(u.ty, 8))
                            };
                            self.emit_copy(self.inst_vreg[li as usize], rv_tmp, rsz, pa.v);
                        }
                    }
                } else {
                    let rv = b.pool[(t.c + np) as usize];
                    let dst_m = self.resolve_addr(cr, mf, rv, 0);
                    let (b_reg, b_disp) = if dst_m.idx == m::NO_REG && dst_m.base != m::MEM_RIP {
                        (dst_m.base, dst_m.disp)
                    } else {
                        let bv = mf.new_vreg(false);
                        self.emit_lea(mf, bv, dst_m, false);
                        (bv, 0i32)
                    };
                    for q in 0..ret_tmps.len() {
                        let (tv, pa) = ret_tmps[q];
                        if pa.v {
                            let mut st = m::minit(m::MI_FP_STORE, pa.size);
                            st.src0 = tv;
                            st.base = b_reg;
                            st.disp = b_disp + pa.off as i32;
                            st.fl |= m::MIF_FP;
                            self.emit(st);
                        } else {
                            self.store_part_gp(mf, tv, b_reg, b_disp + pa.off as i32, pa.size);
                        }
                    }
                }
            } else if t.ty == T_I128 {
                if self.call_lay.ret.n == 2 {
                    let pa0 = self.call_lay.parts[self.call_lay.ret.p0 as usize];
                    let pa1 = self.call_lay.parts[(self.call_lay.ret.p0 + 1) as usize];
                    self.emit_copy(self.inst_vreg[i as usize], pa0.reg, 8, false);
                    self.emit_copy(self.inst_vreg_hi[i as usize], pa1.reg, 8, false);
                } else {
                    let pa = self.call_lay.parts[self.call_lay.ret.p0 as usize];
                    let tv = mf.new_vreg(true);
                    self.emit_copy(tv, m::FP_BASE + pa.reg as u32, 16, true);
                    let off = self.ensure_i128_tmp(cr);
                    let mut st = m::minit(m::MI_FP_STORE, 16);
                    st.src0 = tv;
                    st.base = m::MEM_RSP;
                    st.disp = off as i32;
                    st.fl |= m::MIF_FP;
                    self.emit(st);
                    let mut ld0 = m::minit(m::MI_LOAD, 8);
                    ld0.dst = self.inst_vreg[i as usize];
                    ld0.base = m::MEM_RSP;
                    ld0.disp = off as i32;
                    self.emit(ld0);
                    let mut ld1 = m::minit(m::MI_LOAD, 8);
                    ld1.dst = self.inst_vreg_hi[i as usize];
                    ld1.base = m::MEM_RSP;
                    ld1.disp = off as i32 + 8;
                    self.emit(ld1);
                }
            } else if t.ty != T_NONE && is_vec(t.ty) {
                let nb = type_bytes(t.ty, 8);
                let pa0 = self.call_lay.parts[self.call_lay.ret.p0 as usize];
                if self.call_lay.ret.n == 1 && pa0.v && xsimd::in_reg_of(cfg.cpu, t.ty) && pa0.size as u32 == nb {
                    self.emit_copy(self.inst_vreg[i as usize], m::FP_BASE + pa0.reg as u32, nb as u8, true);
                } else if self.call_lay.ret.n == 1 && !pa0.v && nb == 8 && pa0.size == 8 && xsimd::in_reg_of(
                    cfg.cpu,
                    t.ty,
                ) {
                    let mut cvt = m::minit(m::MI_FP_CVT, 8);
                    cvt.sub = m::CVT_GP_XMM;
                    cvt.scale = 8;
                    cvt.dst = self.inst_vreg[i as usize];
                    cvt.src0 = pa0.reg;
                    cvt.fl |= m::MIF_FP;
                    self.emit(cvt);
                } else {
                    let doff = self.vec_dst_slot(cr, cfg, i, t.ty);
                    let mut rtmps = Vector::<(u32, ab::Part)>::new();
                    for q in 0..self.call_lay.ret.n as u32 {
                        let pa = self.call_lay.parts[(self.call_lay.ret.p0 + q) as usize];
                        let phys = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        let tv = if pa.v {
                            mf.new_vec_vreg(pa.size)
                        } else {
                            mf.new_vreg(false)
                        };
                        self.emit_copy(tv, phys, ast::pick(pa.v, pa.size, 8u8), pa.v);
                        rtmps.push((tv, pa));
                    }
                    for q in 0..rtmps.len() {
                        let (tv, pa) = rtmps[q];
                        if pa.v {
                            let mut st = m::minit(m::MI_FP_STORE, pa.size);
                            st.src0 = tv;
                            st.base = m::MEM_RSP;
                            st.disp = doff + pa.off as i32;
                            st.fl |= m::MIF_FP;
                            self.emit(st);
                        } else {
                            self.store_part_gp(mf, tv, m::MEM_RSP, doff + pa.off as i32, pa.size);
                        }
                    }
                    self.vec_from_slot(cfg, mf, i, t.ty, doff);
                }
            } else if t.ty != T_NONE {
                let pa = self.call_lay.parts[self.call_lay.ret.p0 as usize];
                let phys = if pa.v {
                    m::FP_BASE + pa.reg as u32
                } else {
                    pa.reg as u32
                };
                let rsz = if pa.v {
                    type_bytes(t.ty, 8) as u8
                } else {
                    wsz(type_bits(t.ty, 8))
                };
                self.emit_copy(self.inst_vreg[i as usize], phys, rsz, pa.v);
            }
        }
        return false;
    }

    fn emit_switch_cmp(self: &mut Self, mf: &mut m::MirFn, val_v: u32, bits: u32, sz: u8, cval: u64) u32 {
        let sv = sign_extend(cval, bits);
        if bits < 64 || sv >= -2147483648 && sv <= 2147483647 {
            let mut cmp = m::minit(m::MI_CMP_RI, sz);
            cmp.src0 = val_v;
            cmp.imm_idx = mf.push_imm(sv);
            cmp.disp = sv as i32;
            cmp.fl |= m::MIF_WFLAGS;
            self.emit(cmp);
            return m::NO_REG;
        } else {
            let kv = mf.new_vreg(false);
            self.emit_movi(mf, kv, cval as i64, 8, true);
            let mut cmp = m::minit(m::MI_CMP_RR, 8);
            cmp.src0 = val_v;
            cmp.src1 = kv;
            cmp.fl |= m::MIF_WFLAGS;
            self.emit(cmp);
            return kv;
        }
    }

    fn emit_switch_tree(
        self: &mut Self,
        mf: &mut m::MirFn,
        sb: u32,
        val_v: u32,
        bits: u32,
        sz: u8,
        cases: &Vector<SwitchCase>,
        case_tgts: &Vector<u32>,
        lo: usize,
        hi: usize,
        def_tgt: u32,
        freq: u32,
        depth: u16,
    ) {
        let count = hi - lo;
        if count == 0 {
            self.emit_jmp(def_tgt);
            self.end_sb(def_tgt, m::NONE_BLK);
            return;
        }
        if count <= 3 {
            let mut cur = sb;
            for idx in lo..hi {
                let tgt = case_tgts[idx];
                if cur != sb {
                    self.begin_sb(cur);
                }
                let _ = self.emit_switch_cmp(mf, val_v, bits, sz, cases[idx].val);
                let nxt = if idx + 1 < hi {
                    self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord)
                } else {
                    def_tgt
                };
                self.emit_jcc(x::CC_E, tgt);
                self.emit_jmp(nxt);
                self.end_sb(tgt, nxt);
                cur = nxt;
            }
            return;
        }
        let min_v = cases[lo].val;
        let max_v = cases[hi - 1].val;
        let diff = max_v - min_v;
        if count >= 6 && diff < 256 {
            let span = (diff + 1) as u32;
            let cnt = count as u64;
            if 2 * span as u64 <= 5 * cnt {
                let idx_v = self.norm_switch_idx(mf, val_v, min_v, bits, sz);
                let tgt_lo = mf.jt_targets.len() as u32;
                for _ in 0..span {
                    mf.jt_targets.push(def_tgt);
                }
                for idx in lo..hi {
                    let off = (cases[idx].val - min_v) as usize;
                    mf.jt_targets[tgt_lo as usize + off] = case_tgts[idx];
                }
                let jid = mf.jtbls.len() as u32;
                mf.jtbls.push(m::MirJtbl { tgt_lo: tgt_lo, tgt_len: span, def_blk: def_tgt });
                let mut jt = m::minit(
                    m::MI_JTBL,
                    if sz < 4 {
                        4u8
                    } else {
                        sz
                    },
                );
                jt.src0 = idx_v;
                jt.imm_idx = jid;
                jt.fl |= m::MIF_WFLAGS;
                self.emit(jt);
                self.end_sb(def_tgt, m::NONE_BLK);
                return;
            }
        }
        let mid = lo + count / 2;
        let cmp_rhs = self.emit_switch_cmp(mf, val_v, bits, sz, cases[mid].val);
        let split_sb = self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord);
        let left_sb = self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord);
        let right_sb = self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord);
        self.emit_jcc(x::CC_E, case_tgts[mid]);
        self.emit_jmp(split_sb);
        self.end_sb(case_tgts[mid], split_sb);
        self.begin_sb(split_sb);
        if cmp_rhs == m::NO_REG {
            let _ = self.emit_switch_cmp(mf, val_v, bits, sz, cases[mid].val);
        } else {
            let mut cmp = m::minit(m::MI_CMP_RR, 8);
            cmp.src0 = val_v;
            cmp.src1 = cmp_rhs;
            cmp.fl |= m::MIF_WFLAGS;
            self.emit(cmp);
        }
        self.emit_jcc(x::CC_A, right_sb);
        self.emit_jmp(left_sb);
        self.end_sb(right_sb, left_sb);
        self.begin_sb(left_sb);
        self.emit_switch_tree(mf, left_sb, val_v, bits, sz, cases, case_tgts, lo, mid, def_tgt, freq, depth);
        self.sblks.index_mut(right_sb as usize).seq = self.next_seq;
        self.next_seq += 1;
        self.begin_sb(right_sb);
        self.emit_switch_tree(mf, right_sb, val_v, bits, sz, cases, case_tgts, mid + 1, hi, def_tgt, freq, depth);
    }

    // Attempt to lower a dense `O_SWITCH` whose arms all pass constants to a
    // shared merge block into a single range-checked `.rodata` lookup table
    // instead of a jump table or binary search tree. Returns false if any arm
    // has side effects or non-constant block arguments.
    fn try_lower_switch_lookup(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        t: Inst,
        val_v: u32,
        bits: u32,
        sz: u8,
        freq: u32,
        depth: u16,
    ) bool {
        let b = cr.b();
        let mut lk = sws::Lookup::new();
        if !sws::switch_lookup(b, t, bits, cr.ptr, false, &mut lk) || lk.span == 0 || lk.span > 1024 {
            return false;
        }
        let to = b.edge_target(b.switch_edge(t, 0));
        let tb = b.blocks[to as usize];
        if tb.param_len == 0 {
            return false;
        }
        for q in 0..tb.param_len as u32 {
            let pty = b.params[(tb.param_start + q) as usize];
            if is_vec(pty) || pty == T_I128 || is_float(pty) && pty != T_F32 && pty != T_F64 {
                return false;
            }
            let e = type_bytes(pty, 8);
            if e != 1 && e != 2 && e != 4 && e != 8 {
                return false;
            }
            if lk.off[q as usize] > 0x7FFFFFFFu32 {
                return false;
            }
        }
        let d = b.switch_edge(t, t.aux);
        let d_unreach = sws::default_unreachable(b, t);
        let to_sb = self.lir_to_sb[to as usize];

        let cmp_sz: u8 = if bits == 64 {
            8u8
        } else {
            4u8
        };
        let base_v = if bits < 32 {
            let zv = mf.new_vreg(false);
            let mut zx = m::minit(m::MI_MOVZX, 4);
            zx.sub = sz;
            zx.dst = zv;
            zx.src0 = val_v;
            self.emit(zx);
            zv
        } else if bits == 32 && lk.min == 0 {
            let zv = mf.new_vreg(false);
            let mut zx = m::minit(m::MI_MOVZX, 8);
            zx.sub = 4;
            zx.dst = zv;
            zx.src0 = val_v;
            self.emit(zx);
            zv
        } else {
            val_v
        };
        let idx_v = if lk.min == 0 {
            base_v
        } else {
            let iv = mf.new_vreg(false);
            if bits < 64 || lk.min <= 0x7FFFFFFFu64 {
                let imm_s = if bits == 32 {
                    (lk.min as i32) as i64
                } else {
                    lk.min as i64
                };
                let mut sub = m::minit(m::MI_ALU_RI, cmp_sz);
                sub.sub = x::SUB as u8;
                sub.dst = iv;
                sub.src0 = base_v;
                sub.imm_idx = mf.push_imm(imm_s);
                sub.disp = lk.min as i32;
                sub.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(sub);
            } else {
                let kv = mf.new_vreg(false);
                self.emit_movi(mf, kv, lk.min as i64, 8, true);
                let mut sub = m::minit(m::MI_ALU_RR, 8);
                sub.sub = x::SUB as u8;
                sub.dst = iv;
                sub.src0 = base_v;
                sub.src1 = kv;
                sub.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(sub);
            }
            if bits < 32 && lk.min + lk.span as u64 > 1u64 << bits as u64 {
                let mv = mf.new_vreg(false);
                let mask = ((1u64 << bits as u64) - 1) as i64;
                let mut an = m::minit(m::MI_ALU_RI, 4);
                an.sub = x::AND as u8;
                an.dst = mv;
                an.src0 = iv;
                an.imm_idx = mf.push_imm(mask);
                an.disp = mask as i32;
                an.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(an);
                mv
            } else {
                iv
            }
        };

        let next_sb = if !d_unreach && lk.holes != 0 {
            self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord)
        } else {
            m::NONE_BLK
        };
        let load_sb = self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord);
        let mut def_tgt: u32 = m::NONE_BLK;
        let mut def_real: u32 = m::NONE_BLK;
        let mut def_tramp = false;
        if !d_unreach || lk.holes != 0 {
            def_real = self.lir_to_sb[b.edge_target(d) as usize];
            if self.edge_has_copies(cfg, b, d) {
                let dfreq = if freq > 4 {
                    freq / 4
                } else {
                    1u32
                };
                def_tgt = self.alloc_sb(m::NONE_BLK, dfreq, depth, 0, self.cur_ord);
                def_tramp = true;
            } else {
                def_tgt = def_real;
            }
        }
        if !d_unreach {
            let mut cmp = m::minit(m::MI_CMP_RI, cmp_sz);
            cmp.src0 = idx_v;
            cmp.imm_idx = mf.push_imm(lk.span - 1);
            cmp.disp = (lk.span - 1) as i32;
            cmp.fl |= m::MIF_WFLAGS;
            self.emit(cmp);
            let fall_sb = if lk.holes != 0 {
                next_sb
            } else {
                load_sb
            };
            self.emit_jcc(x::CC_A, def_tgt);
            self.emit_jmp(fall_sb);
            self.end_sb(def_tgt, fall_sb);
            if lk.holes != 0 {
                self.begin_sb(next_sb);
            }
        }
        if lk.holes != 0 {
            let mv = mf.new_vreg(false);
            self.emit_movi(mf, mv, lk.holes as i64, 8, true);
            let mut bt = m::minit(m::MI_BT_RR, 8);
            bt.src0 = mv;
            bt.src1 = idx_v;
            bt.fl |= m::MIF_WFLAGS;
            self.emit(bt);
            self.emit_jcc(x::CC_B, def_tgt);
            self.emit_jmp(load_sb);
            self.end_sb(def_tgt, load_sb);
        } else if d_unreach {
            self.emit_jmp(load_sb);
            self.end_sb(load_sb, m::NONE_BLK);
        }

        self.begin_sb(load_sb);
        let os = gc::table_sym(cr, &lk);
        let sym_idx = mf.syms.len() as i32;
        mf.syms.push(m::MirSym { lir_sym: os, addend: 0, is_got: false });
        let tbl_v = mf.new_vreg(false);
        mf.vreg_remat[(tbl_v - m::VREG_BASE) as usize] = true;
        let mut sa = m::minit(m::MI_SYMADDR, 8);
        sa.sub = 3;
        sa.dst = tbl_v;
        sa.disp = sym_idx;
        sa.fl |= m::MIF_REMAT;
        self.emit(sa);
        let multi_p = tb.param_len > 1;
        let mut tmp_p = Vector::<u32>::new();
        if multi_p {
            tmp_p.reserve(tb.param_len as usize);
        }
        for q in 0..tb.param_len as u32 {
            let p_idx = (tb.param_start + q) as usize;
            let pty = b.params[p_idx];
            let fp = is_float(pty);
            let dst_v = if multi_p {
                let tv = mf.new_vreg(fp);
                tmp_p.push(tv);
                tv
            } else {
                self.param_vreg[p_idx]
            };
            let e = type_bytes(pty, 8) as u8;
            let sc = (e as u32).trailing_zeros() as u8;
            let off = lk.off[q as usize] as i32;
            if fp {
                let mut ld = m::minit(m::MI_FP_LOAD, e);
                ld.dst = dst_v;
                ld.base = tbl_v;
                ld.idx = idx_v;
                ld.scale = sc;
                ld.disp = off;
                ld.fl |= m::MIF_FP;
                self.emit(ld);
            } else if e == 1 || e == 2 {
                let mut ld = m::minit(m::MI_MOVZX_M, 4);
                ld.sub = e;
                ld.dst = dst_v;
                ld.base = tbl_v;
                ld.idx = idx_v;
                ld.scale = sc;
                ld.disp = off;
                self.emit(ld);
            } else {
                let mut ld = m::minit(m::MI_LOAD, e);
                ld.dst = dst_v;
                ld.base = tbl_v;
                ld.idx = idx_v;
                ld.scale = sc;
                ld.disp = off;
                self.emit(ld);
            }
        }
        if multi_p {
            for q in 0..tb.param_len as u32 {
                let p_idx = (tb.param_start + q) as usize;
                let pty = b.params[p_idx];
                let e = type_bytes(pty, 8) as u8;
                let csz = if is_float(pty) {
                    e
                } else if e <= 4 {
                    4u8
                } else {
                    8u8
                };
                self.emit_copy(self.param_vreg[p_idx], tmp_p[q as usize], csz, is_float(pty));
            }
        }
        self.emit_jmp(to_sb);
        self.end_sb(to_sb, m::NONE_BLK);
        if def_tramp {
            self.begin_sb(def_tgt);
            self.emit_edge_copies(cr, cfg, b, mf, d);
            self.emit_jmp(def_real);
            self.end_sb(def_real, m::NONE_BLK);
        }
        return true;
    }

    pub(module) fn lower_switch(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        t: Inst,
        freq: u32,
        depth: u16,
    ) {
        let b = cr.b();
        let n = t.aux as u32;
        let def_e = b.switch_edge(t, n);
        let ty = b.type_of(t.a);
        let bits = type_bits(ty, 8);
        let sz = (bits / 8) as u8;
        let val_v = self.use_vreg(t.a);
        if cr.o != null && self.try_lower_switch_lookup(cr, cfg, mf, t, val_v, bits, sz, freq, depth) {
            return;
        }
        let mut cases = Vector::<SwitchCase>::new();
        for k in 0..n {
            let e = b.switch_edge(t, k);
            if same_edge(b, e, def_e) {
                continue;
            }
            cases.push(SwitchCase { val: trunc_bits(b.words[(t.b + k) as usize], bits), edge: e });
        }
        for a in 1..cases.len() {
            let key = cases[a];
            let mut j = a;
            while j > 0 && cases[j - 1].val > key.val {
                cases[j] = cases[j - 1];
                j -= 1;
            }
            cases[j] = key;
        }
        if cases.len() == 0 {
            self.emit_edge_copies(cr, cfg, b, mf, def_e);
            let dt = self.lir_to_sb[b.edge_target(def_e) as usize];
            self.emit_jmp(dt);
            self.end_sb(dt, m::NONE_BLK);
            return;
        }
        let mut uniq_edges = Vector::<u32>::new();
        let mut uniq_tgts = Vector::<u32>::new();
        let mut tramp_sbs = Vector::<u32>::new();
        let mut tramp_edges = Vector::<u32>::new();
        let mut tramp_reals = Vector::<u32>::new();
        let def_real = self.lir_to_sb[b.edge_target(def_e) as usize];
        let def_tgt = if self.edge_has_copies(cfg, b, def_e) {
            let tb = self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord);
            tramp_sbs.push(tb);
            tramp_edges.push(def_e);
            tramp_reals.push(def_real);
            tb
        } else {
            def_real
        };
        uniq_edges.push(def_e);
        uniq_tgts.push(def_tgt);
        let mut case_tgts = Vector::<u32>::with_capacity(cases.len());
        for k in 0..cases.len() {
            let e = cases[k].edge;
            let mut found = m::NONE_BLK;
            for j in 0..uniq_edges.len() {
                if same_edge(b, uniq_edges[j], e) {
                    found = uniq_tgts[j];
                    break;
                }
            }
            if found == m::NONE_BLK {
                let real_t = self.lir_to_sb[b.edge_target(e) as usize];
                found = if self.edge_has_copies(cfg, b, e) {
                    let tb = self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord);
                    tramp_sbs.push(tb);
                    tramp_edges.push(e);
                    tramp_reals.push(real_t);
                    tb
                } else {
                    real_t
                };
                uniq_edges.push(e);
                uniq_tgts.push(found);
            }
            case_tgts.push(found);
        }
        let mut jt_es = Vector::<u32>::new();
        let (jt_ok, min_v, span, cover) = gc::jump_table_plan(b, t, bits, &mut jt_es);
        if jt_ok && span <= 1024 {
            let idx_v = self.norm_switch_idx(mf, val_v, min_v, bits, sz);
            let tgt_lo = mf.jt_targets.len() as u32;
            for q in 0..span {
                let e = jt_es[q as usize];
                let mut tgt = def_tgt;
                for j in 0..uniq_edges.len() {
                    if same_edge(b, uniq_edges[j], e) {
                        tgt = uniq_tgts[j];
                        break;
                    }
                }
                mf.jt_targets.push(tgt);
            }
            let jid = mf.jtbls.len() as u32;
            let jt_def = if cover != 0 {
                m::NONE_BLK
            } else {
                def_tgt
            };
            mf.jtbls.push(m::MirJtbl { tgt_lo: tgt_lo, tgt_len: span, def_blk: jt_def });
            let mut jt = m::minit(
                m::MI_JTBL,
                if sz < 4 {
                    4u8
                } else {
                    sz
                },
            );
            jt.src0 = idx_v;
            jt.imm_idx = jid;
            jt.fl |= m::MIF_WFLAGS;
            self.emit(jt);
            self.end_sb(jt_def, m::NONE_BLK);
        } else {
            let root_sb = self.cur_sb;
            self.emit_switch_tree(
                mf,
                root_sb,
                val_v,
                bits,
                sz,
                &cases,
                &case_tgts,
                0,
                cases.len(),
                def_tgt,
                freq,
                depth,
            );
        }
        // Emit deferred switch edge-copy trampolines after root_sb and all dispatch blocks are closed.
        for ti in 0..tramp_sbs.len() {
            let tb = tramp_sbs[ti];
            let te = tramp_edges[ti];
            let tr = tramp_reals[ti];
            self.sblks.index_mut(tb as usize).seq = self.next_seq;
            self.next_seq += 1;
            self.begin_sb(tb);
            self.emit_edge_copies(cr, cfg, b, mf, te);
            self.emit_jmp(tr);
            self.end_sb(tr, m::NONE_BLK);
        }
    }

    // Lower `O_RET`: copy scalar, `i128`, vector, or aggregate return values into
    // physical ABI return registers (or store into the hidden `sret` buffer),
    // update `mf.ret_mask`, and emit `MI_RET`.
    pub(module) fn lower_ret(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, t: Inst) {
        let b = cr.b();
        let rl = cr.self_lay.ret;
        let rt = b.pool[b.sig as usize + 2];
        let np = b.pool[b.sig as usize];
        let e0 = b.blocks[0].param_start;
        if rl.kind == ab::L_SRET {
            if (rt & AGG) != 0 {
                if !self.sret_rax_ok {
                    let sret_v = self.param_vreg[(e0 + np) as usize];
                    self.emit_copy(x::RAX, sret_v, 8, false);
                }
                mf.ret_mask |= bit(x::RAX);
            } else {
                let sret_v = self.sret_vec_vreg;
                if t.a != VNONE {
                    let vty = b.type_of(t.a);
                    if is_vec(vty) {
                        self.store_vec_to_mem(
                            cfg,
                            mf,
                            t.a,
                            vty,
                            MemOp { base: sret_v, idx: m::NO_REG, scale: 0, disp: 0 },
                            0,
                        );
                    }
                }
                self.emit_copy(x::RAX, sret_v, 8, false);
                mf.ret_mask |= bit(x::RAX);
            }
        } else if rl.kind == ab::L_REG {
            if (rt & AGG) != 0 {
                if self.ret_direct {
                    for q in 0..rl.n as u32 {
                        let pa = cr.self_lay.parts[(rl.p0 + q) as usize];
                        let phys = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        let rv = self.ret_part_vregs[q as usize];
                        let rhi = self.ret_part_hi[q as usize];
                        if pa.v && pa.size == 16 && (rhi != m::NO_REG || rv != m::NO_REG && rv >= m::VREG_BASE && !mf.vreg_fp[(rv - m::VREG_BASE) as usize]) {
                            let lo_g = if rv != m::NO_REG {
                                rv
                            } else {
                                let zv = mf.new_vreg(false);
                                self.emit_movi(mf, zv, 0, 4, false);
                                zv
                            };
                            let hi_g = if rhi != m::NO_REG {
                                rhi
                            } else {
                                let zv = mf.new_vreg(false);
                                self.emit_movi(mf, zv, 0, 4, false);
                                zv
                            };
                            let t0 = mf.new_vreg(true);
                            let mut c0 = m::minit(m::MI_FP_CVT, 8);
                            c0.sub = m::CVT_GP_XMM;
                            c0.scale = 8;
                            c0.dst = t0;
                            c0.src0 = lo_g;
                            c0.fl |= m::MIF_FP;
                            self.emit(c0);
                            let t1 = mf.new_vreg(true);
                            let mut c1 = m::minit(m::MI_FP_CVT, 8);
                            c1.sub = m::CVT_GP_XMM;
                            c1.scale = 8;
                            c1.dst = t1;
                            c1.src0 = hi_g;
                            c1.fl |= m::MIF_FP;
                            self.emit(c1);
                            let dv = mf.new_vreg(true);
                            let mut pu = m::minit(m::MI_FP_ALU_RR, 16);
                            pu.sub = m::FP_PUNPCKLQDQ;
                            pu.dst = dv;
                            pu.src0 = t0;
                            pu.src1 = t1;
                            pu.fl |= m::MIF_FP | m::MIF_TIED;
                            self.emit(pu);
                            self.emit_copy(phys, dv, 16, true);
                        } else if rv != m::NO_REG {
                            let msz = if pa.v {
                                pa.size
                            } else {
                                8u8
                            };
                            self.emit_copy(phys, rv, msz, pa.v);
                        } else if !pa.v {
                            self.emit_movi(mf, phys, 0, 4, false);
                        } else {
                            let mut zi = m::minit(m::MI_FP_MOVI, pa.size);
                            zi.dst = phys;
                            zi.imm_idx = mf.push_imm(0);
                            let nw = if pa.size >= 16 {
                                (pa.size / 8) as usize
                            } else {
                                1usize
                            };
                            for _ in 1..nw {
                                let _ = mf.push_imm(0);
                            }
                            zi.fl |= m::MIF_FP;
                            self.emit(zi);
                        }
                        mf.ret_mask |= bit(phys);
                    }
                } else {
                    self.load_ret_parts(cr, mf, rl, self.ret_agg_buf_off as i32);
                }
            } else if t.a != VNONE && b.type_of(t.a) == T_I128 {
                if rl.n == 2 {
                    let pa0 = cr.self_lay.parts[rl.p0 as usize];
                    let pa1 = cr.self_lay.parts[(rl.p0 + 1) as usize];
                    self.emit_copy(pa0.reg, self.use_vreg(t.a), 8, false);
                    self.emit_copy(pa1.reg, self.use_vreg_hi(t.a), 8, false);
                    mf.ret_mask |= bit(pa0.reg) | bit(pa1.reg);
                } else {
                    let pa = cr.self_lay.parts[rl.p0 as usize];
                    let phys = m::FP_BASE + pa.reg as u32;
                    let off = self.ensure_i128_tmp(cr);
                    let mut st0 = m::minit(m::MI_STORE, 8);
                    st0.src0 = self.use_vreg(t.a);
                    st0.base = m::MEM_RSP;
                    st0.disp = off as i32;
                    self.emit(st0);
                    let mut st1 = m::minit(m::MI_STORE, 8);
                    st1.src0 = self.use_vreg_hi(t.a);
                    st1.base = m::MEM_RSP;
                    st1.disp = off as i32 + 8;
                    self.emit(st1);
                    let tv = mf.new_vreg(true);
                    let mut ld = m::minit(m::MI_FP_LOAD, 16);
                    ld.dst = tv;
                    ld.base = m::MEM_RSP;
                    ld.disp = off as i32;
                    ld.fl |= m::MIF_FP;
                    self.emit(ld);
                    self.emit_copy(phys, tv, 16, true);
                    mf.ret_mask |= bit(phys);
                }
            } else if t.a != VNONE && is_vec(b.type_of(t.a)) {
                let vty = b.type_of(t.a);
                let nb = type_bytes(vty, 8);
                let pa0 = cr.self_lay.parts[rl.p0 as usize];
                if rl.n == 1 && pa0.v && xsimd::in_reg_of(cfg.cpu, vty) && pa0.size as u32 == nb {
                    let phys = m::FP_BASE + pa0.reg as u32;
                    self.emit_copy(phys, self.use_vreg(t.a), nb as u8, true);
                    mf.ret_mask |= bit(phys);
                } else if rl.n == 1 && !pa0.v && nb == 8 && pa0.size == 8 && xsimd::in_reg_of(cfg.cpu, vty) {
                    let mut cvt = m::minit(m::MI_FP_CVT, 8);
                    cvt.sub = m::CVT_XMM_GP;
                    cvt.scale = 8;
                    cvt.dst = pa0.reg;
                    cvt.src0 = self.use_vreg(t.a);
                    cvt.fl |= m::MIF_FP;
                    self.emit(cvt);
                    mf.ret_mask |= bit(pa0.reg);
                } else {
                    let soff = self.vec_to_slot(cr, cfg, mf, t.a, vty);
                    self.load_ret_parts(cr, mf, rl, soff);
                }
            } else if t.a != VNONE {
                let pa = cr.self_lay.parts[rl.p0 as usize];
                let phys = if pa.v {
                    m::FP_BASE + pa.reg as u32
                } else {
                    pa.reg as u32
                };
                let ty = b.type_of(t.a);
                let sz = if pa.v {
                    type_bytes(ty, 8) as u8
                } else {
                    wsz(type_bits(ty, 8))
                };
                self.emit_copy(phys, self.use_vreg(t.a), sz, pa.v);
                mf.ret_mask |= bit(phys);
            }
        }
        let ret_sz: u8 = if t.a != VNONE && is_int(b.type_of(t.a)) && type_bytes(b.type_of(t.a), 8) == 1 && mf.ret_mask == bit(
            x::RAX,
        ) {
            1u8
        } else {
            0u8
        };
        let ret = m::minit(m::MI_RET, ret_sz);
        self.emit(ret);
    }

    pub(module) fn finalize(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn) {
        let nsb = self.sblks.len();
        let mut first_after_ord: u32 = 0xFFFFFFFF;
        if cr.shrink {
            for q in 0..cr.lv.order.len() {
                let k = cr.lv.order[q] as usize;
                if k < cr.lv.after.len() && cr.lv.after[k] {
                    first_after_ord = q as u32;
                    break;
                }
            }
            if first_after_ord != 0xFFFFFFFF {
                for k in 0..nsb {
                    let sb = self.sblks[k];
                    if sb.lir_blk == m::NONE_BLK && sb.parent_ord < first_after_ord && sb.succ0 != m::NONE_BLK && sb.succ1 == m::NONE_BLK && sb.insts_hi > sb.insts_lo && self.sinsts[(sb.insts_hi - 1) as usize].op == m::MI_JMP {
                        let t_ord = self.sblks[sb.succ0 as usize].parent_ord;
                        if t_ord >= first_after_ord {
                            self.sblks.index_mut(k).parent_ord = first_after_ord;
                        }
                    }
                }
            }
        }
        let mut order = Vector::<u32>::with_capacity(nsb);
        for k in 0..nsb {
            order.push(k as u32);
        }
        for a in 1..nsb {
            let key = order[a];
            let k_ord = self.sblks[key as usize].parent_ord;
            let k_seq = self.sblks[key as usize].seq;
            let mut j = a;
            while j > 0 {
                let prev = self.sblks[order[j - 1] as usize];
                if prev.parent_ord < k_ord || prev.parent_ord == k_ord && prev.seq <= k_seq {
                    break;
                }
                order[j] = order[j - 1];
                j -= 1;
            }
            order[j] = key;
        }
        let mut old_to_new = Vector::<u32>::new();
        fill(&mut old_to_new, nsb, m::NONE_BLK);
        for pos in 0..nsb {
            old_to_new[order[pos] as usize] = pos as u32;
        }
        for pos in 0..nsb {
            let sb = self.sblks[order[pos] as usize];
            let lo = mf.insts.len() as u32;
            for k in sb.insts_lo..sb.insts_hi {
                let mut ins = self.sinsts[k as usize];
                if ins.op == m::MI_JMP || ins.op == m::MI_JCC {
                    ins.disp = old_to_new[ins.disp as usize] as i32;
                }
                mf.insts.push(ins);
            }
            let hi = mf.insts.len() as u32;
            let s0 = if sb.succ0 != m::NONE_BLK {
                old_to_new[sb.succ0 as usize]
            } else {
                m::NONE_BLK
            };
            let s1 = if sb.succ1 != m::NONE_BLK {
                old_to_new[sb.succ1 as usize]
            } else {
                m::NONE_BLK
            };
            let bflags = sb.flags | if sb.parent_ord >= first_after_ord {
                m::MBF_AFTER
            } else {
                0u16
            };
            mf.blocks.push(
                m::MBlock {
                    lo: lo,
                    hi: hi,
                    succ0: s0,
                    succ1: s1,
                    lir_blk: sb.lir_blk,
                    freq: sb.freq,
                    loop_depth: sb.loop_depth,
                    flags: bflags,
                },
            );
        }
        for k in 0..mf.jt_targets.len() {
            let old = mf.jt_targets[k];
            if old != m::NONE_BLK {
                mf.jt_targets[k] = old_to_new[old as usize];
            }
        }
        for k in 0..mf.jtbls.len() {
            let d = mf.jtbls[k].def_blk;
            if d != m::NONE_BLK {
                mf.jtbls.index_mut(k).def_blk = old_to_new[d as usize];
            }
        }
        rebuild_vreg_defs(mf);
    }

    // Lower inline assembly (`O_ASM`): validate clobbers (rejecting `rbp`), bind
    // pinned/general input and output constraints to physical registers or memory,
    // record the `MirAsm` template entry, and copy outputs back to LIR vregs.
    pub(module) fn lower_asm(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) bool {
        let b = cr.b();
        let p = cr.p();
        let r = t.c;
        let no = asm_nout(b, r);
        let n = no + asm_nin(b, r);
        let mut clob: u64 = 0;
        for k in 0..asm_nclob(b, r) {
            let creg = mir_x64_clobber(p.spell(p.msgs[b.msgs[asm_clob(b, r, k) as usize] as usize]));
            if creg == x::RBP {
                return cr.refuse("inline assembly cannot clobber the frame pointer register 'rbp'");
            }
            if creg != place::NOREG {
                clob |= bit(creg);
            }
        }
        let mut cls = Vector::<u8>::new();
        let mut reg = Vector::<u8>::new();
        let mut tys = Vector::<u8>::new();
        let mut imm = Vector::<i64>::new();
        let mut plus = Vector::<bool>::new();
        let mut ties = Vector::<u32>::new();
        let mut early = Vector::<bool>::new();
        let mut taken: u64 = clob;
        let mut in_named: u64 = 0;
        for k in 0..n {
            let con_id = if k < no {
                asm_out_con(b, r, k)
            } else {
                asm_in_con(b, r, k - no)
            };
            let con = p.spell(p.msgs[b.msgs[con_id as usize] as usize]);
            let v = b.pool[(t.a + k) as usize];
            let ty = if k < no {
                asm_out_ty(b, r, k)
            } else {
                b.type_of(v)
            };
            let mut c: u8 = 0xFF;
            let mut rg: u8 = place::NOREG;
            let mut pl = false;
            let mut ec = false;
            let mut tie: u32 = NONE;
            let mut can_gp = false;
            let mut can_fp = false;
            let mut can_mem = false;
            let mut can_imm = false;
            for j in 0..con.len() {
                let ch = con.byte_at(j);
                if ch == b'+' {
                    pl = true;
                } else if ch == b'&' {
                    ec = true;
                } else if ch == b'a' || ch == b'b' || ch == b'c' || ch == b'd' || ch == b'S' || ch == b'D' {
                    can_gp = true;
                    rg = (switch ch {
                        b'a' => 0u8,
                        b'b' => 3u8,
                        b'c' => 1u8,
                        b'd' => 2u8,
                        b'S' => 6u8,
                        _ => 7u8,
                    });
                } else if ch == b'r' || ch == b'q' || ch == b'Q' || ch == b'R' {
                    can_gp = true;
                } else if ch == b'g' {
                    can_gp = true;
                    can_mem = true;
                    can_imm = true;
                } else if ch == b'x' || ch == b'v' {
                    can_fp = true;
                } else if ch == b'm' || ch == b'o' {
                    can_mem = true;
                } else if ch == b'i' || ch == b'n' || ch == b'e' || ch >= b'I' && ch <= b'N' {
                    can_imm = true;
                } else if ch >= b'0' && ch <= b'9' && k >= no {
                    tie = ch - b'0';
                }
            }
            let mut kv: u64 = 0;
            if tie != NONE {
                if tie >= no || cls[tie as usize] == gc::AK_MEM {
                    return cr.refuse("an asm input matches no register output");
                }
                c = cls[tie as usize];
                rg = reg[tie as usize];
            } else {
                let has_imm = k >= no && can_imm && lv::const_of(b, v, &mut kv);
                let imm_fits = has_imm && (kv as i64 >= -0x80000000i64 && kv as i64 <= 0x7FFFFFFFi64 || !can_gp && !can_mem);
                if imm_fits {
                    c = gc::AK_IMM;
                    rg = place::NOREG;
                } else if is_float(ty) && can_fp {
                    c = gc::AK_FP;
                } else if !is_float(ty) && can_gp {
                    c = gc::AK_GP;
                } else if can_mem {
                    c = gc::AK_MEM;
                    rg = place::NOREG;
                } else if can_imm {
                    c = gc::AK_IMM;
                } else if can_fp {
                    c = gc::AK_FP;
                } else if can_gp {
                    c = gc::AK_GP;
                }
            }
            if c == 0xFF {
                return cr.refuse("an asm constraint this generator does not take");
            }
            if c == gc::AK_FP && !is_float(ty) || k < no && c == gc::AK_IMM || c == gc::AK_GP && is_float(ty) {
                return cr.refuse("an asm operand of the wrong class for its type");
            }
            if rg != place::NOREG && tie == NONE && k >= no && (taken & ~clob & bit(rg)) != 0 && (in_named & bit(rg)) == 0 {
                for j in 0..no {
                    if reg[j as usize] == rg && !early[j as usize] && !plus[j as usize] {
                        tie = j;
                    }
                }
            }
            if rg != place::NOREG && tie == NONE {
                if (taken & bit(rg)) != 0 {
                    return cr.refuse("two asm operands name one register, or a clobbered one");
                }
                taken |= bit(rg);
                if k >= no {
                    in_named |= bit(rg);
                }
            }
            if c == gc::AK_IMM && !lv::const_of(b, v, &mut kv) {
                return cr.refuse("an asm immediate operand of no constant value");
            }
            cls.push(c);
            reg.push(rg);
            tys.push(ty);
            imm.push(kv as i64);
            plus.push(pl);
            ties.push(tie);
            early.push(ec);
        }
        let gp_pool: u64 = ast::pick(cfg.win, 0x0F07u64, 0x0FC7u64) & ~(bit(x::R10) | bit(x::R11));
        let fp_pool: u64 = ast::pick(cfg.win, 0x003F0000u64, 0xFFFF0000u64);
        for k in 0..n as usize {
            let c = cls[k];
            if ties[k] != NONE {
                reg[k] = reg[ties[k] as usize];
                continue;
            }
            if reg[k] != place::NOREG || c == gc::AK_IMM || c == gc::AK_MEM && k >= no as usize {
                continue;
            }
            let free = ast::pick(c == gc::AK_FP, fp_pool, gp_pool) & ~taken;
            if free == 0 {
                return cr.refuse("an asm with more register operands than the free registers");
            }
            let rg = free.trailing_zeros() as u8;
            taken |= bit(rg);
            reg[k] = rg;
        }
        let mut in_mask: u64 = 0;
        let mut out_mask: u64 = 0;
        let mut out_addrs = Vector::<u32>::new();
        for k in 0..no {
            let (el, _, _) = cr.asm_out_info(i, k);
            if el && cls[k as usize] != gc::AK_MEM {
                out_addrs.push(m::NO_REG);
            } else {
                let v = b.pool[(t.a + k) as usize];
                out_addrs.push(self.use_vreg(v));
            }
        }
        let mut mem_slots = Vector::<u32>::new();
        for k in 0..n {
            let rg = reg[k as usize];
            let c = cls[k as usize];
            let v = b.pool[(t.a + k) as usize];
            let ty = tys[k as usize];
            if k < no {
                if c == gc::AK_MEM {
                    self.emit_copy(rg, out_addrs[k as usize], 8, false);
                    in_mask |= bit(rg);
                } else {
                    out_mask |= bit(rg);
                    if plus[k as usize] {
                        let is_fp = c == gc::AK_FP;
                        let sz = type_bytes(ty, 8) as u8;
                        let (el, init_v, _) = cr.asm_out_info(i, k);
                        if el {
                            let csz = if is_fp {
                                sz
                            } else {
                                wsz(type_bits(ty, 8))
                            };
                            self.emit_copy(rg, self.use_vreg(init_v), csz, is_fp);
                        } else {
                            let tv = mf.new_vreg(is_fp);
                            if is_fp {
                                let mut ld = m::minit(m::MI_FP_LOAD, sz);
                                ld.dst = tv;
                                ld.base = out_addrs[k as usize];
                                ld.fl |= m::MIF_FP;
                                self.emit(ld);
                            } else {
                                let mut ld = m::minit(m::MI_LOAD, sz);
                                ld.dst = tv;
                                ld.base = out_addrs[k as usize];
                                self.emit(ld);
                            }
                            self.emit_copy(rg, tv, sz, is_fp);
                        }
                        in_mask |= bit(rg);
                    }
                }
                continue;
            }
            if c == gc::AK_MEM {
                let off = cr.slot_alloc(16, 16);
                let is_fp = is_float(ty);
                let sz = type_bytes(ty, 8) as u8;
                let vv = self.use_vreg(v);
                if is_fp {
                    let mut st = m::minit(m::MI_FP_STORE, sz);
                    st.src0 = vv;
                    st.base = m::MEM_RSP;
                    st.disp = off as i32;
                    st.fl |= m::MIF_FP;
                    self.emit(st);
                } else {
                    let mut st = m::minit(m::MI_STORE, sz);
                    st.src0 = vv;
                    st.base = m::MEM_RSP;
                    st.disp = off as i32;
                    self.emit(st);
                }
                imm[k as usize] = off;
                mem_slots.push(off);
            } else if c != gc::AK_IMM {
                let is_fp = c == gc::AK_FP;
                let sz = if is_fp {
                    type_bytes(ty, 8) as u8
                } else {
                    wsz(type_bits(ty, 8))
                };
                self.emit_copy(rg, self.use_vreg(v), sz, is_fp);
                in_mask |= bit(rg);
            }
        }
        let tpl = p.spell(p.msgs[b.msgs[asm_template(b, r) as usize] as usize]);
        let mut text = String::new();
        let why = place::format_asm_tpl(i, tpl, no, n, true, &cls, &reg, &tys, &imm, mir_x64_operand_text, &mut text);
        if why.len() != 0 {
            return cr.refuse(why);
        }
        let aid = mf.asms.len() as u32;
        mf.asms.push(m::MirAsm { text: text, in_mask: in_mask, out_mask: out_mask, clob_mask: clob | out_mask });
        let mut ai = m::minit(m::MI_ASM, 0);
        ai.sub = 2;
        ai.imm_idx = aid;
        ai.fl |= m::MIF_VOLATILE | m::MIF_WFLAGS;
        self.emit(ai);
        for k in 0..mem_slots.len() {
            cr.free_slots.push(16u64 << 32 | mem_slots[k] as u64);
        }
        for k in 0..no {
            if cls[k as usize] == gc::AK_MEM {
                continue;
            }
            let rg = reg[k as usize];
            let ty = tys[k as usize];
            let is_fp = cls[k as usize] == gc::AK_FP;
            let sz = type_bytes(ty, 8) as u8;
            let (el, _, ld_i) = cr.asm_out_info(i, k);
            if el {
                if ld_i != NONE {
                    let csz = if is_fp {
                        sz
                    } else {
                        wsz(type_bits(ty, 8))
                    };
                    self.emit_copy(self.inst_vreg[ld_i as usize], rg, csz, is_fp);
                }
                continue;
            }
            let tv = mf.new_vreg(is_fp);
            self.emit_copy(tv, rg, sz, is_fp);
            if is_fp {
                let mut st = m::minit(m::MI_FP_STORE, sz);
                st.src0 = tv;
                st.base = out_addrs[k as usize];
                st.fl |= m::MIF_FP;
                self.emit(st);
            } else {
                let mut st = m::minit(m::MI_STORE, sz);
                st.src0 = tv;
                st.base = out_addrs[k as usize];
                self.emit(st);
            }
        }
        return true;
    }

    // Lower recognized scalar math/bit/target intrinsic calls (`fabs`, `round`,
    // `floor`, `ceil`, `trunc`, `fma`, `sqrt`, `copysign`, etc.) directly to
    // SSE/AVX/x86 MIR instructions; returns false to fall back to a normal call.
    pub(module) fn lower_intrin(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) bool {
        let b = cr.b();
        let p = cr.p();
        let nm = p.spell(p.syms[b.syms[t.a as usize] as usize].name);
        let sn = if nm.starts_with("__sc_x_") {
            nm.slice(7, nm.len())
        } else {
            nm
        };
        if sn == "fabs" || sn == "fabsf" || sn == "round" || sn == "roundf" {
            let sz: u8 = if sn == "fabs" || sn == "round" {
                8u8
            } else {
                4u8
            };
            let mut ins = m::minit(m::MI_FP_ALU_RR, sz);
            ins.sub = ast::pick(sn == "fabs" || sn == "fabsf", m::FP_ABS, m::FP_ROUND);
            ins.dst = self.inst_vreg[i as usize];
            ins.src0 = self.use_vreg(b.pool[t.c as usize]);
            ins.fl |= m::MIF_FP | m::MIF_TIED;
            self.emit(ins);
            return true;
        }
        let tpl = String::from_str(cr.intrinsic(t.a));
        let mut text = String::new();
        if !gc::call_expand(cr, t, &tpl, &mut text) {
            return false;
        }
        let gp: [u8; 8] = [x::RDI, x::RSI, x::RDX, x::RCX, x::R8, x::R9, x::R10, x::R11];
        let ret: [u8; 2] = [x::RAX, x::RDX];
        let mut lay = ab::CallLayout::new();
        ab::intrinsic_layout(b, t.b, cr.ptr, gp[0..8], ret[0..2], &mut lay);
        let np = b.pool[t.b as usize];
        if np == 2 && self.inst_vreg[i as usize] != m::NO_REG && lay.ret.kind == ab::L_REG && lay.ret.n == 1 && lay.locs[0].kind == ab::L_REG && lay.locs[0].n == 1 && lay.locs[1].kind == ab::L_REG && lay.locs[1].n == 1 {
            let p0 = lay.parts[lay.locs[0].p0 as usize];
            let p1 = lay.parts[lay.locs[1].p0 as usize];
            let pr = lay.parts[lay.ret.p0 as usize];
            let tx0 = text.as_str();
            let extra_clob = scan_asm_clobbers(tx0);
            let only_xmm01 = (extra_clob & ~(bit(m::FP_BASE) | bit(m::FP_BASE + 1))) == 0;
            let a0_in_reg = !is_vec(b.type_of(b.pool[t.c as usize])) || xsimd::in_reg_of(
                cfg.cpu,
                b.type_of(b.pool[t.c as usize]),
            );
            let a1_in_reg = !is_vec(b.type_of(b.pool[(t.c + 1) as usize])) || xsimd::in_reg_of(
                cfg.cpu,
                b.type_of(b.pool[(t.c + 1) as usize]),
            );
            if p0.v && p0.reg == 0 && p1.v && p1.reg == 1 && pr.v && pr.reg == 0 && a0_in_reg && a1_in_reg && only_xmm01 && !intrin::vfixed(
                tx0,
                0,
            ) && !intrin::vfixed(tx0, 1) && !intrin::vwrites(false, tx0, 1) {
                let mut a0 = b.pool[t.c as usize];
                let mut a1 = b.pool[(t.c + 1) as usize];
                let is_comm_intrin = sn == "_mm_min_epu8" || sn == "_mm_max_epu8" || sn == "_mm_min_epi16" || sn == "_mm_max_epi16" || sn == "_mm_min_epi8" || sn == "_mm_max_epi8" || sn == "_mm_min_epu16" || sn == "_mm_max_epu16" || sn == "_mm_min_epi32" || sn == "_mm_max_epi32" || sn == "_mm_min_epu32" || sn == "_mm_max_epu32" || sn == "_mm_and_si128" || sn == "_mm_or_si128" || sn == "_mm_xor_si128" || sn == "_mm_add_epi8" || sn == "_mm_add_epi16" || sn == "_mm_add_epi32" || sn == "_mm_add_epi64" || sn == "_mm_and_ps" || sn == "_mm_or_ps" || sn == "_mm_xor_ps" || sn == "_mm_and_pd" || sn == "_mm_or_pd" || sn == "_mm_xor_pd";
                if is_comm_intrin && self.dies_at(a1, i) && !self.dies_at(a0, i) {
                    let tmp = a0;
                    a0 = a1;
                    a1 = tmp;
                }
                let vsz = type_bytes(t.ty, 8) as u8;
                if vsz >= 32 {
                    mf.uses_ymm = true;
                    if vsz >= 64 {
                        mf.uses_zmm = true;
                    }
                }
                let aid = mf.asms.len() as u32;
                mf.asms.push(m::MirAsm { text: text, in_mask: 0, out_mask: 0, clob_mask: 0 });
                let mut ai = m::minit(m::MI_ASM, vsz);
                ai.sub = 1;
                ai.imm_idx = aid;
                ai.dst = self.inst_vreg[i as usize];
                ai.src0 = self.use_vreg(a0);
                ai.src1 = self.use_vreg(a1);
                ai.fl |= m::MIF_FP | m::MIF_TIED;
                self.emit(ai);
                return true;
            }
        }
        let mut in_mask: u64 = 0;
        let mut out_mask: u64 = 0;
        for k in 0..np {
            let v = b.pool[(t.c + k) as usize];
            let loc = lay.locs[k as usize];
            if loc.kind != ab::L_REG {
                return false;
            }
            let ty = b.type_of(v);
            if ty == T_I128 && loc.n == 2 {
                let p0 = lay.parts[loc.p0 as usize].reg as u32;
                let p1 = lay.parts[(loc.p0 + 1) as usize].reg as u32;
                self.emit_copy(p0, self.use_vreg(v), 8, false);
                self.emit_copy(p1, self.use_vreg_hi(v), 8, false);
                in_mask |= bit(p0) | bit(p1);
            } else {
                let pa = lay.parts[loc.p0 as usize];
                let phys = if pa.v {
                    m::FP_BASE + pa.reg as u32
                } else {
                    pa.reg as u32
                };
                let sz = if pa.v {
                    type_bytes(ty, 8) as u8
                } else {
                    wsz(type_bits(ty, 8))
                };
                if pa.v && sz >= 32 {
                    mf.uses_ymm = true;
                    if sz >= 64 {
                        mf.uses_zmm = true;
                    }
                }
                if pa.v && is_vec(ty) && !xsimd::in_reg_of(cfg.cpu, ty) {
                    let off = self.vec_to_slot(cr, cfg, mf, v, ty);
                    let mut ld = m::minit(m::MI_FP_LOAD, sz);
                    ld.dst = phys;
                    ld.base = m::MEM_RSP;
                    ld.disp = off;
                    ld.fl |= m::MIF_FP;
                    self.emit(ld);
                } else {
                    self.emit_copy(phys, self.use_vreg(v), sz, pa.v);
                }
                in_mask |= bit(phys);
            }
        }
        let mut clob: u64 = 0;
        let na = lay.nargs();
        for q in 0..lay.parts.len() {
            let pa = lay.parts[q];
            let pr = if pa.v {
                m::FP_BASE + pa.reg as u32
            } else {
                pa.reg as u32
            };
            if pa.v || q >= na {
                clob |= bit(pr);
            }
        }
        clob |= scan_asm_clobbers(&text);
        if lay.ret.kind == ab::L_REG {
            for q in 0..lay.ret.n as u32 {
                let pa = lay.parts[(lay.ret.p0 + q) as usize];
                let pr = if pa.v {
                    m::FP_BASE + pa.reg as u32
                } else {
                    pa.reg as u32
                };
                out_mask |= bit(pr);
            }
        }
        let aid = mf.asms.len() as u32;
        mf.asms.push(m::MirAsm { text: text, in_mask: in_mask, out_mask: out_mask, clob_mask: clob | out_mask });
        let mut ai = m::minit(m::MI_ASM, 0);
        ai.sub = 2;
        ai.imm_idx = aid;
        ai.fl |= m::MIF_VOLATILE | m::MIF_WFLAGS;
        self.emit(ai);
        let dst = self.inst_vreg[i as usize];
        if lay.ret.kind == ab::L_REG {
            if is_vec(t.ty) && type_bytes(t.ty, 8) >= 32 {
                mf.uses_ymm = true;
                if type_bytes(t.ty, 8) >= 64 {
                    mf.uses_zmm = true;
                }
            }
            if t.ty == T_I128 && lay.ret.n == 2 {
                if dst != m::NO_REG {
                    let p0 = lay.parts[lay.ret.p0 as usize].reg as u32;
                    let p1 = lay.parts[(lay.ret.p0 + 1) as usize].reg as u32;
                    self.emit_copy(dst, p0, 8, false);
                    self.emit_copy(self.inst_vreg_hi[i as usize], p1, 8, false);
                }
            } else {
                let pa = lay.parts[lay.ret.p0 as usize];
                let pr = if pa.v {
                    m::FP_BASE + pa.reg as u32
                } else {
                    pa.reg as u32
                };
                let sz = if pa.v {
                    type_bytes(t.ty, 8) as u8
                } else {
                    wsz(type_bits(t.ty, 8))
                };
                if pa.v && is_vec(t.ty) && !xsimd::in_reg_of(cfg.cpu, t.ty) {
                    let od = self.vec_dst_slot(cr, cfg, i, t.ty);
                    let mut st = m::minit(m::MI_FP_STORE, sz);
                    st.src0 = pr;
                    st.base = m::MEM_RSP;
                    st.disp = od;
                    st.fl |= m::MIF_FP;
                    self.emit(st);
                    self.vec_from_slot(cfg, mf, i, t.ty, od);
                } else if dst != m::NO_REG {
                    self.emit_copy(dst, pr, sz, pa.v);
                }
            }
        }
        return true;
    }
}

fn mir_x64_operand_text(o: &mut String, c: u8, rg: u8, ty: u8, kv: i64, md: u8, out: bool) bool {
    if c == gc::AK_IMM {
        if md == 0 {
            o.push_byte(b'$');
        } else if md != b'c' && md != b'P' {
            return false;
        }
        o.push_i64(kv);
        return true;
    }
    if c == gc::AK_MEM {
        if md != 0 {
            return false;
        }
        if out {
            o.format_into("(%{})", xa::gp_name(rg as usize, 8));
        } else {
            o.format_into("{}(%rsp)", kv);
        }
        return true;
    }
    if c == gc::AK_FP {
        let l = switch md {
            0 | b'x' => "xmm",
            b't' => "ymm",
            b'g' => "zmm",
            _ => "",
        };
        if l.len() == 0 {
            return false;
        }
        o.format_into("%{}{}", l, rg - m::FP_BASE as u8);
        return true;
    }
    let size: u32 = switch md {
        b'b' => 1u32,
        b'h' => 0u32,
        b'w' => 2u32,
        b'k' => 4u32,
        b'q' => 8u32,
        0 => type_bytes(ty, 8),
        _ => 99u32,
    };
    if size == 99 || size == 0 && rg > x::RBX {
        return false;
    }
    o.push_byte(b'%');
    o.push_str(ast::pick(size == 0, xa::gp_name(16 + rg as usize, 1), xa::gp_name(rg as usize, size as u8)));
    return true;
}

const fn mir_x64_clobber(s0: str) u8 {
    let s = if s0.starts_with("%") {
        s0.slice(1, s0.len())
    } else {
        s0
    };
    if s.starts_with("xmm") || s.starts_with("ymm") || s.starts_with("zmm") {
        return switch s.slice(3, s.len()).parse_u32() {
            Some(n) => if n < 16 {
                m::FP_BASE as u8 + n as u8
            } else {
                place::NOREG
            },
            None => place::NOREG,
        };
    }
    let mut size: u8 = 8;
    while size != 0 && s.len() != 0 {
        for r in 0..20u8 {
            if xa::gp_name(r as usize, size) == s {
                return r & 15;
            }
        }
        size /= 2;
    }
    return place::NOREG;
}
extend Isel {
    fn norm_switch_idx(self: &mut Self, mf: &mut m::MirFn, val_v: u32, min_v: u64, bits: u32, sz: u8) u32 {
        let mut idx_v = val_v;
        if min_v != 0 {
            let iv = mf.new_vreg(false);
            if bits < 64 || min_v <= 0x7FFFFFFFu64 {
                let mut sub = m::minit(
                    m::MI_ALU_RI,
                    if sz < 4 {
                        4u8
                    } else {
                        sz
                    },
                );
                sub.sub = x::SUB as u8;
                sub.dst = iv;
                sub.src0 = val_v;
                sub.imm_idx = mf.push_imm(min_v as i64);
                sub.disp = min_v as i32;
                sub.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(sub);
            } else {
                let kv = mf.new_vreg(false);
                self.emit_movi(mf, kv, min_v as i64, 8, true);
                let mut sub = m::minit(m::MI_ALU_RR, 8);
                sub.sub = x::SUB as u8;
                sub.dst = iv;
                sub.src0 = val_v;
                sub.src1 = kv;
                sub.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(sub);
            }
            idx_v = iv;
        }
        if sz < 4 {
            let zv = mf.new_vreg(false);
            let mut zx = m::minit(m::MI_MOVZX, 4);
            zx.sub = sz;
            zx.dst = zv;
            zx.src0 = idx_v;
            self.emit(zx);
            idx_v = zv;
        }
        return idx_v;
    }

    fn load_ret_parts(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, rl: ab::ALoc, base_off: i32) {
        let mut part_tmps = Vector::<(u32, u32, u8, bool)>::new();
        for q in 0..rl.n as u32 {
            let pa = cr.self_lay.parts[(rl.p0 + q) as usize];
            let phys = if pa.v {
                m::FP_BASE + pa.reg as u32
            } else {
                pa.reg as u32
            };
            if pa.v {
                let tv = mf.new_vec_vreg(pa.size);
                let mut ld = m::minit(m::MI_FP_LOAD, pa.size);
                ld.dst = tv;
                ld.base = m::MEM_RSP;
                ld.disp = base_off + pa.off as i32;
                ld.fl |= m::MIF_FP;
                self.emit(ld);
                part_tmps.push((phys, tv, pa.size, true));
            } else {
                let tv = mf.new_vreg(false);
                self.load_part_gp(mf, tv, m::MEM_RSP, base_off + pa.off as i32, pa.size);
                part_tmps.push((phys, tv, 8, false));
            }
            mf.ret_mask |= bit(phys);
        }
        for q in 0..part_tmps.len() {
            let (phys, tv, sz, is_fp) = part_tmps[q];
            self.emit_copy(phys, tv, sz, is_fp);
        }
    }

    pub(module) fn emit_wide_mul64(
        self: &mut Self,
        cr: &place::Core,
        mf: &mut m::MirFn,
        b: &Body,
        i: u32,
        t: Inst,
        sgn: bool,
    ) {
        let lb = (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.fold_load[t.b as usize] == i;
        let la = !lb && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.fold_load[t.a as usize] == i;
        if lb || la {
            let (ld_v, reg_v) = if lb {
                (t.b, t.a)
            } else {
                (t.a, t.b)
            };
            let lt = b.insts[ld_v as usize];
            let mem = self.resolve_addr(cr, mf, lt.a, lt.c as i32);
            self.emit_copy(x::RAX, self.use_vreg(reg_v), 8, false);
            let mut mul = m::minit(m::MI_IDIV, 8);
            mul.sub = ast::pick(sgn, m::DIV_SMUL, m::DIV_UMUL);
            mul.base = mem.base;
            mul.idx = mem.idx;
            mul.scale = mem.scale;
            mul.disp = mem.disp;
            mul.fl |= m::MIF_WFLAGS;
            self.emit(mul);
        } else {
            let ra = self.use_vreg(t.a);
            let rb = self.use_vreg(t.b);
            self.emit_copy(x::RAX, ra, 8, false);
            let mut mul = m::minit(m::MI_IDIV, 8);
            mul.sub = ast::pick(sgn, m::DIV_SMUL, m::DIV_UMUL);
            mul.src0 = rb;
            mul.fl |= m::MIF_WFLAGS;
            self.emit(mul);
        }
    }

    pub(module) fn emit_sysv_va_overflow(
        self: &mut Self,
        cr: &place::Core,
        mf: &mut m::MirFn,
        ra: u32,
        ty: u8,
        sz: u32,
        addr_v: u32,
    ) {
        let ov_p0 = mf.new_vreg(false);
        let mut lov = m::minit(m::MI_LOAD, 8);
        lov.dst = ov_p0;
        lov.base = ra;
        lov.disp = 8;
        self.emit(lov);
        let mut ov_p = ov_p0;
        if type_align(ty, cr.ptr) == 16 {
            let al1 = mf.new_vreg(false);
            let mut a1 = m::minit(m::MI_ALU_RI, 8);
            a1.sub = x::ADD as u8;
            a1.dst = al1;
            a1.src0 = ov_p0;
            a1.imm_idx = mf.push_imm(15);
            a1.disp = 15;
            a1.fl |= m::MIF_TIED | m::MIF_WFLAGS;
            self.emit(a1);
            let al2 = mf.new_vreg(false);
            let mut a2 = m::minit(m::MI_ALU_RI, 8);
            a2.sub = x::AND as u8;
            a2.dst = al2;
            a2.src0 = al1;
            a2.imm_idx = mf.push_imm(-16);
            a2.disp = -16;
            a2.fl |= m::MIF_TIED | m::MIF_WFLAGS;
            self.emit(a2);
            ov_p = al2;
        }
        self.emit_copy(addr_v, ov_p, 8, false);
        let ov_nxt = mf.new_vreg(false);
        self.emit_lea(mf, ov_nxt, MemOp { base: ov_p, idx: m::NO_REG, scale: 0, disp: (sz + 7 & ~7u32) as i32 }, false);
        let mut stov = m::minit(m::MI_STORE, 8);
        stov.src0 = ov_nxt;
        stov.base = ra;
        stov.disp = 8;
        self.emit(stov);
    }
}

const fn scan_asm_clobbers(tx: str) u64 {
    let mut clob: u64 = 0;
    let mut j: usize = 0;
    while j < tx.len() {
        if tx.byte_at(j) != b'%' {
            j += 1;
            continue;
        }
        let st = j + 1;
        j = st;
        while j < tx.len() {
            let ch = tx.byte_at(j);
            if !(ch >= b'a' && ch <= b'z' || ch >= b'0' && ch <= b'9') {
                break;
            }
            j += 1;
        }
        let r = mir_x64_clobber(tx.slice(st, j));
        if r != place::NOREG {
            clob |= bit(r);
        }
    }
    return clob;
}
