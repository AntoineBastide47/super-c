// Shared post-RA CFG register and spill-slot pass (`postreg::solve`):
// Operates on ISA-neutral flat instruction records (`RegOp`) and basic blocks (`CfgBlock`) using
// 64-bit bitmasks. Both ARM64 (`target::a64mir` / `target::a64gen`) and x86-64 (`target::x64gen`)
// share this solver before prologue/epilogue emission (`finish`):
//   0. O(1) fast-path skip when neither liveness nor spills/copies are present.
//   1. Backward CFG physical-register liveness (`l_in`, `l_out`) via per-block affine `(gen, pass)`.
//   2. Forward CFG spill-slot -> register tracking (redundant reload -> copy/delete, dup store -> delete).
//   3. Backward CFG spill-slot liveness (`sp_in`, `sp_out`) + dead spill-store / half-pair elimination.
//   4. Free-register spill promotion: promotes live spill slots into physical registers proven dead
//      across the slot's entire live range (zero prologue CSR cost, respects `avoid_mask`).
//   5. Dead pure copy/write elimination + final `used_regs` / `live_slots` summary for `finish()`.
import ast::ast as ast;

pub(package) const NO_REG: u8 = 0xFF;
pub(package) const ZERO_REG: u8 = 0xFD;
pub(package) const NO_SLOT: i16 = -1;
pub(package) const NONE: u32 = 0xFFFFFFFF;

// Instruction flags (`RegOp.fl`).
pub(package) const RF_DEAD: u16 = 1;
pub(package) const RF_PIN: u16 = 2;
pub(package) const RF_CALL: u16 = 4;
pub(package) const RF_RET: u16 = 8;
pub(package) const RF_NORET: u16 = 16;
pub(package) const RF_SPILL_LD: u16 = 32;
pub(package) const RF_SPILL_ST: u16 = 64;
pub(package) const RF_COPY: u16 = 128;
pub(package) const RF_FP: u16 = 256;
pub(package) const RF_PURE: u16 = 512;
pub(package) const RF_PAIR: u16 = 1024;
pub(package) const RF_UNKNOWN_MEM: u16 = 2048;
pub(package) const RF_PROMOTE_OK: u16 = 4096;
pub(package) const RF_FWD_OK: u16 = 8192;
pub(package) const RF_FULL_COPY: u16 = 16384;
pub(package) const RF_MAT: u16 = 32768;

// Block terminator kinds (`CfgBlock.term`).
pub(package) const TERM_FALL: u8 = 0;
pub(package) const TERM_JMP: u8 = 1;
pub(package) const TERM_COND: u8 = 2;
pub(package) const TERM_RET: u8 = 3;
pub(package) const TERM_NORET: u8 = 4;
pub(package) const TERM_IND: u8 = 5;

// Rewrite actions emitted per instruction (`PostBuf.act`).
pub(package) const ACT_NONE: u8 = 0;
pub(package) const ACT_DEL: u8 = 1;
pub(package) const ACT_FWD_ST: u8 = 2; // replace spill reload with forwarded store reg (`act_reg`)
pub(package) const ACT_FWD_LD: u8 = 3; // replace spill reload with CSE'd load reg (`act_reg`)
pub(package) const ACT_HALF_ST1: u8 = 4; // narrow pair store to first slot only
pub(package) const ACT_HALF_ST2: u8 = 5; // narrow pair store to second slot only
pub(package) const ACT_PROMO_ST: u8 = 6; // replace spill store with `mov act_reg, reg`
pub(package) const ACT_PROMO_LD: u8 = 7; // replace spill load with `mov reg, act_reg`
pub(package) const ACT_CSE_MAT: u8 = 8; // replace materialization with `mov reg, act_reg`

/// Deterministic non-zero 64-bit key for an integer constant materialization.
pub(package) const fn mat_const_key(val: u64) u64 {
    let h = (val ^ 0x517CC1B727220A95u64).wrapping_mul(0x9E3779B97F4A7C15u64) ^ val >> 31;
    return if h == 0 {
        1u64
    } else {
        h | 1u64
    };
}

/// Deterministic non-zero 64-bit key for a symbol-address `(sym, addend)` materialization.
pub(package) const fn mat_sym_key(sym: u32, addend: i64) u64 {
    let a = (sym as u64).wrapping_mul(0xBF58476D1CE4E5B9u64) ^ (addend as u64).wrapping_mul(0x94D049BB133111EBu64);
    let h = (a ^ a >> 29).wrapping_mul(0x9E3779B97F4A7C15u64) & ~1u64;
    return if h == 0 {
        2u64
    } else {
        h
    };
}

/// One ISA-neutral machine instruction record for post-RA CFG register analysis.
pub(package) struct RegOp {
    pub(package) rd: u64,
    pub(package) wr: u64,
    pub(package) clob: u64,
    pub(package) smask: u64,
    pub(package) fl: u16,
    pub(package) slot: i16,
    pub(package) reg: u8,
    pub(package) src: u8,
    pub(package) width: u8,
    pub(package) _pad: u8,
}

extend RegOp as Copy {}

/// One basic block in the emitted machine CFG.
pub(package) struct CfgBlock {
    pub(package) lo: u32,
    pub(package) hi: u32,
    pub(package) succ0: u32,
    pub(package) succ1: u32,
    pub(package) term: u8,
    pub(package) ind_entry: bool,
}

extend CfgBlock as Copy {}

/// Target-supplied configuration for one body's post-RA solve.
pub(package) struct Cfg {
    pub(package) all_regs: u64, // valid physical register bits (e.g. 0xFFFFFFFF or full 64-bit)
    pub(package) ret_live: u64, // physical registers live on function return
    pub(package) gp_promo_pool: u64, // GP physical registers eligible for spill promotion
    pub(package) fp_promo_pool: u64, // FP physical registers eligible for spill promotion
    pub(package) fp16_call_clob: u64, // FP CSRs whose upper 64 bits calls clobber (AAPCS64 v8..v15)
    pub(package) caller_saved: u64, // caller-saved registers (zero prologue cost)
    pub(package) saved_csr: u64, // callee-saved registers already saved by this body
    pub(package) avoid_mask: u64, // top-down call-register avoidance preference mask
    pub(package) bad_slots: u64, // spill slots unsafe to forward/eliminate/promote
    pub(package) call_bad: u64, // nocapture call-addressed slots clobbered/read at RF_CALL only
    pub(package) has_spills: bool, // whether any spill slot access exists in `ops`
    pub(package) has_copies: bool, // whether any removable copy/pure write exists
    pub(package) has_mats: bool, // whether any constant/symbol materialization exists in `ops`
    pub(package) want_liveness: bool, // compute `l_in`/`l_out` even when no spills/copies
    pub(package) allow_promote: bool, // enable free-register spill promotion
    pub(package) allow_dead_pure: bool, // enable dead pure copy/write elimination in Step 5
}

extend Cfg as Copy {}

/// Reusable scratch and output buffer for `postreg::solve`.
pub(package) struct PostBuf {
    pub(package) ops: Vector<RegOp>,
    pub(package) blocks: Vector<CfgBlock>,
    pub(package) ind_succs: Vector<u32>,
    // Optional materialization side tables (populated only when `cfg.has_mats`):
    pub(package) mat_key: Vector<u64>,
    pub(package) mat_cost: Vector<u8>,
    pub(package) mat_span: Vector<u8>,
    // Outputs per instruction:
    pub(package) act: Vector<u8>,
    pub(package) act_reg: Vector<u8>,
    // Outputs per block:
    pub(package) l_in: Vector<u64>,
    pub(package) l_out: Vector<u64>,
    pub(package) sp_in: Vector<u64>,
    pub(package) sp_out: Vector<u64>,
    // Summary outputs:
    pub(package) used_regs: u64,
    pub(package) live_slots: u64,
    pub(package) changed: bool,
    pub(package) st_ld_fwd: u32,
    pub(package) dead_store: u32,
    pub(package) promoted: u32,
    pub(package) dead_copy: u32,
    pub(package) mat_cse: u32,
    // Internal scratch (reused across bodies):
    pub(package) l_gen: Vector<u64>,
    pub(package) l_pass: Vector<u64>,
    pub(package) sp_reg: Vector<u8>,
    pub(package) sp_w: Vector<u8>,
    pub(package) sp_from: Vector<u8>,
    pub(package) blk_reach: Vector<bool>,
    pub(package) blk_sp_touch: Vector<u64>,
    pub(package) eq_out_reg: Vector<u8>,
    pub(package) eq_out_w: Vector<u8>,
    pub(package) eq_out_full: Vector<u8>,
    pub(package) eq_in_mask: Vector<u64>,
    pub(package) eq_out_mask: Vector<u64>,
    pub(package) eq_pred_cnt: Vector<u32>,
    pub(package) eq_sole_pred: Vector<u32>,
    pub(package) eq_bad_in: Vector<bool>,
    pub(package) eq_pred_off: Vector<u32>,
    pub(package) eq_preds: Vector<u32>,
    pub(package) eq_pred_cur: Vector<u32>,
    pub(package) mc_in_mask: Vector<u64>,
    pub(package) mc_out_mask: Vector<u64>,
    pub(package) mc_in_key: Vector<u64>,
    pub(package) mc_out_key: Vector<u64>,
    pub(package) mc_inited: Vector<bool>,
}

const SP_WIDE_HI: u8 = 0xFC;
const SP_TOP: u8 = 0xFE;
const SP_BOT: u8 = 0xFF;

extend PostBuf {
    pub(package) fn new() PostBuf {
        return PostBuf {
            ops: Vector::<RegOp>::new(),
            blocks: Vector::<CfgBlock>::new(),
            ind_succs: Vector::<u32>::new(),
            mat_key: Vector::<u64>::new(),
            mat_cost: Vector::<u8>::new(),
            mat_span: Vector::<u8>::new(),
            act: Vector::<u8>::new(),
            act_reg: Vector::<u8>::new(),
            l_in: Vector::<u64>::new(),
            l_out: Vector::<u64>::new(),
            sp_in: Vector::<u64>::new(),
            sp_out: Vector::<u64>::new(),
            used_regs: 0,
            live_slots: 0,
            changed: false,
            st_ld_fwd: 0,
            dead_store: 0,
            promoted: 0,
            dead_copy: 0,
            mat_cse: 0,
            l_gen: Vector::<u64>::new(),
            l_pass: Vector::<u64>::new(),
            sp_reg: Vector::<u8>::new(),
            sp_w: Vector::<u8>::new(),
            sp_from: Vector::<u8>::new(),
            blk_reach: Vector::<bool>::new(),
            blk_sp_touch: Vector::<u64>::new(),
            eq_out_reg: Vector::<u8>::new(),
            eq_out_w: Vector::<u8>::new(),
            eq_out_full: Vector::<u8>::new(),
            eq_in_mask: Vector::<u64>::new(),
            eq_out_mask: Vector::<u64>::new(),
            eq_pred_cnt: Vector::<u32>::new(),
            eq_sole_pred: Vector::<u32>::new(),
            eq_bad_in: Vector::<bool>::new(),
            eq_pred_off: Vector::<u32>::new(),
            eq_preds: Vector::<u32>::new(),
            eq_pred_cur: Vector::<u32>::new(),
            mc_in_mask: Vector::<u64>::new(),
            mc_out_mask: Vector::<u64>::new(),
            mc_in_key: Vector::<u64>::new(),
            mc_out_key: Vector::<u64>::new(),
            mc_inited: Vector::<bool>::new(),
        };
    }

    pub(package) fn clear(self: &mut Self) {
        self.ops.truncate(0);
        self.blocks.truncate(0);
        self.ind_succs.truncate(0);
        self.mat_key.truncate(0);
        self.mat_cost.truncate(0);
        self.mat_span.truncate(0);
        self.act.truncate(0);
        self.act_reg.truncate(0);
        self.used_regs = 0;
        self.live_slots = 0;
        self.changed = false;
        self.st_ld_fwd = 0;
        self.dead_store = 0;
        self.promoted = 0;
        self.dead_copy = 0;
        self.mat_cse = 0;
    }
}

// Compute backward physical-register liveness (`l_in`, `l_out`) via per-block affine `(gen, pass)`.
pub(package) fn compute_reg_liveness(buf: &mut PostBuf, all_regs: u64, ret_live: u64) {
    let nb = buf.blocks.len();
    buf.l_in.truncate(0);
    buf.l_out.truncate(0);
    buf.l_in.resize_default(nb);
    buf.l_out.resize_default(nb);
    buf.l_gen.truncate(0);
    buf.l_pass.truncate(0);
    buf.l_gen.reserve(nb);
    buf.l_pass.reserve(nb);
    for b in 0..nb {
        let bk = buf.blocks[b];
        let lo = bk.lo as usize;
        let hi = bk.hi as usize;
        let mut gen: u64 = 0;
        let mut pass: u64 = all_regs;
        let mut k = hi;
        while k > lo {
            k -= 1;
            let op = buf.ops[k];
            if (op.fl & RF_DEAD) != 0 {
                continue;
            }
            if (op.fl & RF_NORET) != 0 {
                gen = op.rd & all_regs;
                pass = 0;
                continue;
            }
            if (op.fl & RF_RET) != 0 {
                gen = (ret_live | op.rd) & all_regs;
                pass = 0;
                continue;
            }
            let kill = (op.wr | op.clob) & all_regs;
            let use_r = op.rd & all_regs;
            gen = use_r | gen & ~kill;
            pass &= ~kill;
        }
        buf.l_gen.push(gen);
        buf.l_pass.push(pass);
    }
    let mut converged = false;
    for _ in 0..64u32 {
        let mut any = false;
        let mut b = nb;
        while b > 0 {
            b -= 1;
            let bk = buf.blocks[b];
            let mut out_l: u64 = 0;
            if bk.term == TERM_FALL {
                if b + 1 < nb {
                    out_l = buf.l_in[b + 1];
                } else {
                    out_l = ret_live;
                }
            } else if bk.term == TERM_JMP {
                if bk.succ0 == NONE {
                    out_l = ret_live;
                } else if bk.succ0 as usize < nb {
                    out_l = buf.l_in[bk.succ0 as usize];
                } else {
                    out_l = all_regs;
                }
            } else if bk.term == TERM_COND {
                if b + 1 < nb {
                    out_l |= buf.l_in[b + 1];
                } else {
                    out_l |= ret_live;
                }
                if bk.succ0 == NONE {
                    out_l |= ret_live;
                } else if bk.succ0 as usize < nb {
                    out_l |= buf.l_in[bk.succ0 as usize];
                } else {
                    out_l = all_regs;
                }
            } else if bk.term == TERM_RET {
                out_l = ret_live;
            } else if bk.term == TERM_NORET {
                out_l = 0;
            } else if bk.term == TERM_IND {
                if bk.succ0 == NONE {
                    out_l = all_regs;
                } else {
                    for j in bk.succ0..bk.succ1 {
                        let t = buf.ind_succs[j as usize];
                        if t == NONE {
                            out_l |= ret_live;
                        } else if t as usize < nb {
                            out_l |= buf.l_in[t as usize];
                        } else {
                            out_l = all_regs;
                        }
                    }
                }
            }
            let in_l = buf.l_gen[b] | out_l & buf.l_pass[b];
            if out_l != buf.l_out[b] || in_l != buf.l_in[b] {
                buf.l_out.set(b, out_l);
                buf.l_in.set(b, in_l);
                any = true;
            }
        }
        if !any {
            converged = true;
            break;
        }
    }
    if !converged {
        for b in 0..nb {
            buf.l_in.set(b, all_regs);
            buf.l_out.set(b, all_regs);
        }
    }
}

// Meet one incoming spill state `(r, w, fr)` into target block `tb`'s slot `s`.
@always_inline
const fn meet_slot(
    sp_reg: &mut Vector<u8>,
    sp_w: &mut Vector<u8>,
    sp_from: &mut Vector<u8>,
    tb: usize,
    s: usize,
    r: u8,
    w: u8,
    fr: u8,
) bool {
    let idx = tb * 64 + s;
    let cur = sp_reg[idx];
    if cur == SP_BOT || r == SP_TOP {
        return false;
    }
    if cur == SP_TOP {
        sp_reg.set(idx, r);
        sp_w.set(idx, w);
        sp_from.set(idx, fr);
        return true;
    }
    if r == SP_BOT || cur != r || sp_w[idx] != w {
        sp_reg.set(idx, SP_BOT);
        return true;
    }
    // Same register and width: if one path came from a store and one from a load, stay conservative (`from_ld = 0`).
    if sp_from[idx] != 0 && fr == 0 {
        sp_from.set(idx, 0);
        return true;
    }
    return false;
}

@always_inline
const fn set_slot_reg(s_reg: &mut [u8; 64], s_alt: &mut [u8; 64], active_s: &mut u64, s: usize, r: u8) {
    s_reg[s] = r;
    s_alt[s] = NO_REG;
    if r < 64 {
        *active_s |= 1u64 << s as u64;
    } else {
        *active_s &= ~(1u64 << s as u64);
    }
}

@always_inline
const fn kill_slots(s_reg: &mut [u8; 64], s_alt: &mut [u8; 64], active_s: &mut u64, kill: u64, kill16: u64) {
    let mut m = *active_s;
    while m != 0 {
        let k = m.trailing_zeros();
        m &= m - 1;
        let rk = s_reg[k];
        let is_w = k + 1 < 64 && s_reg[k + 1] == SP_WIDE_HI;
        let km = ast::pick(is_w, kill16, kill);
        let alt = s_alt[k];
        if alt < 64 && (km >> alt as u64 & 1) != 0 {
            s_alt[k] = NO_REG;
        }
        if (km >> rk as u64 & 1) != 0 {
            if s_alt[k] < 64 {
                s_reg[k] = s_alt[k];
                s_alt[k] = NO_REG;
            } else {
                s_reg[k] = SP_BOT;
                *active_s &= ~(1u64 << k as u64);
                if is_w {
                    s_reg[k + 1] = SP_BOT;
                }
            }
        }
    }
}

// Track compatible pure reg-to-reg copies (`mov dst, src`) as alternate slot holders so spill
// forwarding survives when the original holder is overwritten, then apply `kill_slots`.
@always_inline
const fn step_non_spill_slots(
    s_reg: &mut [u8; 64],
    s_alt: &mut [u8; 64],
    s_w: &[u8; 64],
    active_s: &mut u64,
    op: RegOp,
    kill: u64,
    kill16: u64,
) {
    let mut matched: u64 = 0;
    if (op.fl & (RF_COPY | RF_PURE)) == (RF_COPY | RF_PURE) && (op.fl & RF_PIN) == 0 && op.reg < 64 && op.src < 64 && op.reg != op.src && (op.clob >> op.reg as u64 & 1) == 0 {
        let op_fp = (op.fl & RF_FP) != 0;
        let full = (op.fl & RF_FULL_COPY) != 0;
        let mut m = *active_s;
        while m != 0 {
            let k = m.trailing_zeros();
            m &= m - 1;
            if s_reg[k] == op.src || s_alt[k] == op.src {
                let sw = s_w[k] & 0x7F;
                let sfp = (s_w[k] & 0x80) != 0;
                let is_w = k + 1 < 64 && s_reg[k + 1] == SP_WIDE_HI;
                let ok = op_fp == sfp && if is_w {
                    full && op.width == 16
                } else {
                    op.width == sw || full && op.width >= sw
                };
                if ok {
                    matched |= 1u64 << k as u64;
                }
            }
        }
    }
    if kill16 != 0 && *active_s != 0 {
        kill_slots(s_reg, s_alt, active_s, kill, kill16);
    }
    let mut mm = matched;
    while mm != 0 {
        let k = mm.trailing_zeros();
        mm &= mm - 1;
        if s_reg[k] < 64 && s_reg[k] != op.reg {
            s_alt[k] = op.reg;
        }
    }
}

// Compute incoming edge counts and sole predecessor per block for single-predecessor fallthroughs.
fn compute_pred_info(buf: &mut PostBuf) {
    let nb = buf.blocks.len();
    buf.eq_pred_cnt.truncate(0);
    buf.eq_sole_pred.truncate(0);
    buf.eq_bad_in.truncate(0);
    buf.eq_pred_cnt.resize_default(nb);
    buf.eq_sole_pred.resize_default(nb);
    buf.eq_bad_in.resize_default(nb);
    buf.eq_bad_in.set(0, true);
    for b in 0..nb {
        let bk = buf.blocks[b];
        if bk.ind_entry {
            buf.eq_bad_in.set(b, true);
        }
        if bk.term == TERM_FALL || bk.term == TERM_COND {
            if b + 1 < nb {
                buf.eq_pred_cnt.set(b + 1, buf.eq_pred_cnt[b + 1] + 1);
                buf.eq_sole_pred.set(b + 1, b as u32);
            }
        }
        if bk.term == TERM_JMP || bk.term == TERM_COND {
            if bk.succ0 != NONE && bk.succ0 as usize < nb {
                let s = bk.succ0 as usize;
                buf.eq_pred_cnt.set(s, buf.eq_pred_cnt[s] + 1);
                buf.eq_sole_pred.set(s, b as u32);
            }
        } else if bk.term == TERM_IND && bk.succ0 != NONE {
            for j in bk.succ0..bk.succ1 {
                let t = buf.ind_succs[j as usize];
                if t != NONE && t as usize < nb {
                    let s = t as usize;
                    buf.eq_pred_cnt.set(s, buf.eq_pred_cnt[s] + 1);
                    buf.eq_sole_pred.set(s, b as u32);
                }
            }
        }
    }
}

// Forward CFG spill-slot -> register forwarding (redundant reload -> copy/delete, dup store -> delete).
fn forward_spills(buf: &mut PostBuf, cfg: Cfg) bool {
    let nb = buf.blocks.len();
    if nb == 0 {
        return false;
    }
    let mut used_slots: u64 = 0;
    for i in 0..buf.ops.len() {
        let op = buf.ops[i];
        if (op.fl & RF_DEAD) == 0 && (op.fl & (RF_SPILL_LD | RF_SPILL_ST)) != 0 {
            used_slots |= op.smask;
            if op.slot >= 0 && op.slot < 64 {
                used_slots |= 1u64 << op.slot as u64;
                if (op.fl & RF_PAIR) != 0 && op.slot < 63 {
                    used_slots |= 1u64 << (op.slot + 1) as u64;
                }
            }
        }
    }
    if used_slots == 0 {
        return false;
    }
    let mut use_cfg = nb <= 512;
    let mut changed = false;
    if use_cfg {
        let tot = nb * 64;
        if buf.sp_reg.len() < tot {
            buf.sp_reg.resize_default(tot);
            buf.sp_w.resize_default(tot);
            buf.sp_from.resize_default(tot);
        }
        buf.blk_reach.truncate(0);
        buf.blk_reach.resize_default(nb);
        for b in 0..nb {
            let entry = b == 0 || buf.blocks[b].ind_entry;
            buf.blk_reach.set(b, entry);
            let init = ast::pick(entry, SP_BOT, SP_TOP);
            let base = b * 64;
            let mut um = used_slots;
            while um != 0 {
                let s = um.trailing_zeros();
                um &= um - 1;
                buf.sp_reg.set(base + s, init);
            }
        }
        let mut s_reg: [u8; 64] = [SP_BOT; 64];
        let mut s_alt: [u8; 64] = [NO_REG; 64];
        let mut s_w: [u8; 64] = [0; 64];
        let mut s_fr: [u8; 64] = [0; 64];
        let mut sp_conv = false;
        for _ in 0..32u32 {
            let mut any = false;
            for b in 0..nb {
                if !buf.blk_reach[b] {
                    continue;
                }
                let bk = buf.blocks[b];
                let base = b * 64;
                let mut active_s: u64 = 0;
                let mut um = used_slots;
                while um != 0 {
                    let s = um.trailing_zeros();
                    um &= um - 1;
                    let v = buf.sp_reg[base + s];
                    s_reg[s] = v;
                    s_alt[s] = NO_REG;
                    if v < 64 {
                        active_s |= 1u64 << s as u64;
                    }
                    s_w[s] = buf.sp_w[base + s];
                    s_fr[s] = buf.sp_from[base + s];
                }
                for i in bk.lo as usize..bk.hi as usize {
                    let op = buf.ops[i];
                    if (op.fl & RF_DEAD) != 0 {
                        continue;
                    }
                    if (op.fl & (RF_UNKNOWN_MEM | RF_NORET)) != 0 {
                        let mut cm = used_slots;
                        while cm != 0 {
                            let s = cm.trailing_zeros();
                            cm &= cm - 1;
                            s_reg[s] = SP_BOT;
                            s_alt[s] = NO_REG;
                        }
                        active_s = 0;
                        continue;
                    }
                    let kill = op.wr | op.clob;
                    let is_pair = (op.fl & RF_PAIR) != 0;
                    let is_single = !is_pair && op.smask != 0 && (op.smask & op.smask - 1) == 0;
                    let is_wide16 = !is_pair && (op.fl & RF_FP) != 0 && op.slot >= 0 && op.slot < 63 && op.smask == 3u64 << op.slot as u64;
                    let op_w: u8 = op.width | ast::pick((op.fl & RF_FP) != 0, 0x80u8, 0u8);
                    if (op.fl & (RF_SPILL_LD | RF_SPILL_ST)) != 0 && (op.fl & RF_PIN) == 0 && (op.smask & cfg.bad_slots) == 0 && op.slot >= 0 {
                        let s = op.slot as usize;
                        if is_pair && s + 1 < 64 {
                            if (op.fl & RF_SPILL_ST) != 0 {
                                if kill != 0 && active_s != 0 {
                                    kill_slots(&mut s_reg, &mut s_alt, &mut active_s, kill, kill);
                                }
                                if s > 0 && s_reg[s] == SP_WIDE_HI {
                                    set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s - 1, SP_BOT);
                                }
                                if s + 2 < 64 && s_reg[s + 2] == SP_WIDE_HI {
                                    s_reg[s + 2] = SP_BOT;
                                }
                                let r1_ok = op.reg < 64 || op.reg == ZERO_REG;
                                let r2_ok = op.src < 64 || op.src == ZERO_REG;
                                set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, ast::pick(r1_ok, op.reg, SP_BOT));
                                s_w[s] = op_w;
                                s_fr[s] = 0;
                                set_slot_reg(
                                    &mut s_reg,
                                    &mut s_alt,
                                    &mut active_s,
                                    s + 1,
                                    ast::pick(r2_ok, op.src, SP_BOT),
                                );
                                s_w[s + 1] = op_w;
                                s_fr[s + 1] = 0;
                            } else {
                                if kill != 0 && active_s != 0 {
                                    kill_slots(&mut s_reg, &mut s_alt, &mut active_s, kill, kill);
                                }
                                if op.reg < 64 && s_reg[s] >= SP_TOP {
                                    set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, op.reg);
                                    s_w[s] = op_w;
                                    s_fr[s] = 1;
                                } else if op.reg < 64 && s_reg[s] < 64 && s_reg[s] != op.reg && s_w[s] == op_w {
                                    s_alt[s] = op.reg;
                                }
                                if op.src < 64 && s_reg[s + 1] >= SP_TOP {
                                    set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s + 1, op.src);
                                    s_w[s + 1] = op_w;
                                    s_fr[s + 1] = 1;
                                } else if op.src < 64 && s_reg[s + 1] < 64 && s_reg[s + 1] != op.src && s_w[s + 1] == op_w {
                                    s_alt[s + 1] = op.src;
                                }
                            }
                            continue;
                        } else if is_wide16 {
                            if (op.fl & RF_SPILL_ST) != 0 {
                                if kill != 0 && active_s != 0 {
                                    kill_slots(&mut s_reg, &mut s_alt, &mut active_s, kill, kill);
                                }
                                if s > 0 && s_reg[s] == SP_WIDE_HI {
                                    set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s - 1, SP_BOT);
                                }
                                if s + 2 < 64 && s_reg[s + 2] == SP_WIDE_HI {
                                    s_reg[s + 2] = SP_BOT;
                                }
                                if op.reg < 64 {
                                    set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, op.reg);
                                    s_w[s] = op_w;
                                    s_fr[s] = 0;
                                    set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s + 1, SP_WIDE_HI);
                                    s_w[s + 1] = op_w;
                                    s_fr[s + 1] = 0;
                                } else {
                                    set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, SP_BOT);
                                    set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s + 1, SP_BOT);
                                }
                            } else {
                                if kill != 0 && active_s != 0 {
                                    kill_slots(&mut s_reg, &mut s_alt, &mut active_s, kill, kill);
                                }
                                if op.reg < 64 && (op.fl & RF_FWD_OK) != 0 {
                                    if s_reg[s] >= SP_TOP || s_reg[s + 1] != SP_WIDE_HI {
                                        set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, op.reg);
                                        s_w[s] = op_w;
                                        s_fr[s] = 1;
                                        set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s + 1, SP_WIDE_HI);
                                        s_w[s + 1] = op_w;
                                        s_fr[s + 1] = 1;
                                    } else if s_reg[s] < 64 && s_reg[s] != op.reg && s_w[s] == op_w {
                                        s_alt[s] = op.reg;
                                    }
                                }
                            }
                            continue;
                        } else if is_single && s < 64 {
                            if (op.fl & RF_SPILL_ST) != 0 {
                                if kill != 0 && active_s != 0 {
                                    kill_slots(&mut s_reg, &mut s_alt, &mut active_s, kill, kill);
                                }
                                if s > 0 && s_reg[s] == SP_WIDE_HI {
                                    set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s - 1, SP_BOT);
                                }
                                if s + 1 < 64 && s_reg[s + 1] == SP_WIDE_HI {
                                    s_reg[s + 1] = SP_BOT;
                                }
                                let r_ok = op.reg < 64 || op.reg == ZERO_REG;
                                set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, ast::pick(r_ok, op.reg, SP_BOT));
                                s_w[s] = op_w;
                                s_fr[s] = 0;
                            } else {
                                if kill != 0 && active_s != 0 {
                                    kill_slots(&mut s_reg, &mut s_alt, &mut active_s, kill, kill);
                                }
                                if op.reg < 64 && (op.fl & RF_FWD_OK) != 0 {
                                    if s_reg[s] >= SP_TOP {
                                        set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, op.reg);
                                        s_w[s] = op_w;
                                        s_fr[s] = 1;
                                    } else if s_reg[s] < 64 && s_reg[s] != op.reg && s_w[s] == op_w {
                                        s_alt[s] = op.reg;
                                    }
                                }
                            }
                            continue;
                        }
                    }
                    if (op.fl & RF_SPILL_ST) != 0 {
                        let mut m = op.smask;
                        while m != 0 {
                            let s = m.trailing_zeros();
                            m &= m - 1;
                            set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, SP_BOT);
                            if s + 1 < 64 && s_reg[s + 1] == SP_WIDE_HI {
                                s_reg[s + 1] = SP_BOT;
                            }
                        }
                    }
                    if (op.fl & RF_CALL) != 0 && cfg.call_bad != 0 {
                        let mut cm = cfg.call_bad;
                        while cm != 0 {
                            let s = cm.trailing_zeros();
                            cm &= cm - 1;
                            if s_reg[s] != SP_BOT {
                                set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, SP_BOT);
                            }
                            if s + 1 < 64 && s_reg[s + 1] == SP_WIDE_HI {
                                s_reg[s + 1] = SP_BOT;
                            }
                        }
                    }
                    let kill16 = ast::pick((op.fl & RF_CALL) != 0, kill | cfg.fp16_call_clob, kill);
                    step_non_spill_slots(&mut s_reg, &mut s_alt, &s_w, &mut active_s, op, kill, kill16);
                }
                // Propagate out-state to CFG successors.
                if bk.term == TERM_FALL || bk.term == TERM_COND {
                    if b + 1 < nb {
                        if !buf.blk_reach[b + 1] {
                            buf.blk_reach.set(b + 1, true);
                            any = true;
                        }
                        let mut um2 = used_slots;
                        while um2 != 0 {
                            let s = um2.trailing_zeros();
                            um2 &= um2 - 1;
                            if meet_slot(
                                &mut buf.sp_reg,
                                &mut buf.sp_w,
                                &mut buf.sp_from,
                                b + 1,
                                s,
                                s_reg[s],
                                s_w[s],
                                s_fr[s],
                            ) {
                                any = true;
                            }
                        }
                    }
                }
                if bk.term == TERM_JMP || bk.term == TERM_COND {
                    if bk.succ0 != NONE && bk.succ0 as usize < nb {
                        let tb = bk.succ0 as usize;
                        if !buf.blk_reach[tb] {
                            buf.blk_reach.set(tb, true);
                            any = true;
                        }
                        let mut um2 = used_slots;
                        while um2 != 0 {
                            let s = um2.trailing_zeros();
                            um2 &= um2 - 1;
                            if meet_slot(
                                &mut buf.sp_reg,
                                &mut buf.sp_w,
                                &mut buf.sp_from,
                                tb,
                                s,
                                s_reg[s],
                                s_w[s],
                                s_fr[s],
                            ) {
                                any = true;
                            }
                        }
                    }
                } else if bk.term == TERM_IND && bk.succ0 != NONE {
                    for j in bk.succ0..bk.succ1 {
                        let t = buf.ind_succs[j as usize];
                        if t != NONE && t as usize < nb {
                            let tb = t as usize;
                            if !buf.blk_reach[tb] {
                                buf.blk_reach.set(tb, true);
                                any = true;
                            }
                            let mut um2 = used_slots;
                            while um2 != 0 {
                                let s = um2.trailing_zeros();
                                um2 &= um2 - 1;
                                if meet_slot(
                                    &mut buf.sp_reg,
                                    &mut buf.sp_w,
                                    &mut buf.sp_from,
                                    tb,
                                    s,
                                    s_reg[s],
                                    s_w[s],
                                    s_fr[s],
                                ) {
                                    any = true;
                                }
                            }
                        }
                    }
                }
            }
            if !any {
                sp_conv = true;
                break;
            }
        }
        use_cfg = sp_conv;
    }

    // Apply forwarding and redundant-store deletions using converged entry state (or single-predecessor
    // fallthroughs when CFG mode is inactive / to preserve secondary copy holders `s_alt`).
    compute_pred_info(buf);
    let mut s_reg: [u8; 64] = [SP_BOT; 64];
    let mut s_alt: [u8; 64] = [NO_REG; 64];
    let mut s_w: [u8; 64] = [0; 64];
    let mut s_fr: [u8; 64] = [0; 64];
    let mut active_s: u64 = 0;
    let mut prev_fall = false;
    for b in 0..nb {
        let bk = buf.blocks[b];
        let keep_fall = prev_fall && b > 0 && (!use_cfg || buf.blk_reach[b]) && !buf.eq_bad_in[b] && buf.eq_pred_cnt[b] == 1 && buf.eq_sole_pred[b] == (b - 1) as u32;
        if !keep_fall {
            active_s = 0;
            if use_cfg && buf.blk_reach[b] {
                let base = b * 64;
                let mut um = used_slots;
                while um != 0 {
                    let s = um.trailing_zeros();
                    um &= um - 1;
                    let v = buf.sp_reg[base + s];
                    let r = ast::pick(v < 64 || v == ZERO_REG || v == SP_WIDE_HI, v, SP_BOT);
                    s_reg[s] = r;
                    s_alt[s] = NO_REG;
                    if r < 64 {
                        active_s |= 1u64 << s as u64;
                    }
                    s_w[s] = buf.sp_w[base + s];
                    s_fr[s] = buf.sp_from[base + s];
                }
            } else {
                let mut um = used_slots;
                while um != 0 {
                    let s = um.trailing_zeros();
                    um &= um - 1;
                    s_reg[s] = SP_BOT;
                    s_alt[s] = NO_REG;
                }
            }
        }
        for i in bk.lo as usize..bk.hi as usize {
            let op = buf.ops[i];
            if (op.fl & RF_DEAD) != 0 {
                continue;
            }
            if (op.fl & (RF_UNKNOWN_MEM | RF_NORET)) != 0 {
                let mut cm = used_slots;
                while cm != 0 {
                    let s = cm.trailing_zeros();
                    cm &= cm - 1;
                    s_reg[s] = SP_BOT;
                    s_alt[s] = NO_REG;
                }
                active_s = 0;
                continue;
            }
            let is_pair = (op.fl & RF_PAIR) != 0;
            let is_single = !is_pair && op.smask != 0 && (op.smask & op.smask - 1) == 0;
            let is_wide16 = !is_pair && (op.fl & RF_FP) != 0 && op.slot >= 0 && op.slot < 63 && op.smask == 3u64 << op.slot as u64;
            let op_w: u8 = op.width | ast::pick((op.fl & RF_FP) != 0, 0x80u8, 0u8);
            if (op.fl & (RF_SPILL_LD | RF_SPILL_ST)) != 0 && (op.fl & RF_PIN) == 0 && (op.smask & cfg.bad_slots) == 0 && op.slot >= 0 {
                let s = op.slot as usize;
                if is_pair && s + 1 < 64 {
                    if (op.fl & RF_SPILL_ST) != 0 {
                        let r1_ok = op.reg < 64 || op.reg == ZERO_REG;
                        let r2_ok = op.src < 64 || op.src == ZERO_REG;
                        let m1 = s_reg[s] == op.reg || op.reg < 64 && s_alt[s] == op.reg;
                        let m2 = s_reg[s + 1] == op.src || op.src < 64 && s_alt[s + 1] == op.src;
                        if r1_ok && r2_ok && m1 && s_w[s] == op_w && m2 && s_w[s + 1] == op_w {
                            buf.act.set(i, ACT_DEL);
                            buf.ops.index_mut(i).fl |= RF_DEAD;
                            buf.dead_store += 1;
                            changed = true;
                            continue;
                        }
                        if s > 0 && s_reg[s] == SP_WIDE_HI {
                            set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s - 1, SP_BOT);
                        }
                        if s + 2 < 64 && s_reg[s + 2] == SP_WIDE_HI {
                            s_reg[s + 2] = SP_BOT;
                        }
                        set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, ast::pick(r1_ok, op.reg, SP_BOT));
                        s_w[s] = op_w;
                        s_fr[s] = 0;
                        set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s + 1, ast::pick(r2_ok, op.src, SP_BOT));
                        s_w[s + 1] = op_w;
                        s_fr[s + 1] = 0;
                        continue;
                    } else {
                        let m1 = s_reg[s] == op.reg || op.reg < 64 && s_alt[s] == op.reg;
                        let m2 = s_reg[s + 1] == op.src || op.src < 64 && s_alt[s + 1] == op.src;
                        if op.reg < 64 && op.src < 64 && m1 && s_w[s] == op_w && m2 && s_w[s + 1] == op_w {
                            buf.act.set(i, ACT_DEL);
                            buf.ops.index_mut(i).fl |= RF_DEAD;
                            buf.st_ld_fwd += 1;
                            changed = true;
                            continue;
                        }
                        let kill = op.wr | op.clob;
                        if kill != 0 && active_s != 0 {
                            kill_slots(&mut s_reg, &mut s_alt, &mut active_s, kill, kill);
                        }
                        if op.reg < 64 && s_reg[s] >= SP_TOP {
                            set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, op.reg);
                            s_w[s] = op_w;
                            s_fr[s] = 1;
                        } else if op.reg < 64 && s_reg[s] < 64 && s_reg[s] != op.reg && s_w[s] == op_w {
                            s_alt[s] = op.reg;
                        }
                        if op.src < 64 && s_reg[s + 1] >= SP_TOP {
                            set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s + 1, op.src);
                            s_w[s + 1] = op_w;
                            s_fr[s + 1] = 1;
                        } else if op.src < 64 && s_reg[s + 1] < 64 && s_reg[s + 1] != op.src && s_w[s + 1] == op_w {
                            s_alt[s + 1] = op.src;
                        }
                        continue;
                    }
                } else if is_wide16 {
                    if (op.fl & RF_SPILL_ST) != 0 {
                        if op.reg < 64 && (s_reg[s] == op.reg || s_alt[s] == op.reg) && s_w[s] == op_w && s_reg[s + 1] == SP_WIDE_HI && s_w[s + 1] == op_w {
                            buf.act.set(i, ACT_DEL);
                            buf.ops.index_mut(i).fl |= RF_DEAD;
                            buf.dead_store += 1;
                            changed = true;
                            continue;
                        }
                        if s > 0 && s_reg[s] == SP_WIDE_HI {
                            set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s - 1, SP_BOT);
                        }
                        if s + 2 < 64 && s_reg[s + 2] == SP_WIDE_HI {
                            s_reg[s + 2] = SP_BOT;
                        }
                        if op.reg < 64 {
                            set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, op.reg);
                            s_w[s] = op_w;
                            s_fr[s] = 0;
                            set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s + 1, SP_WIDE_HI);
                            s_w[s + 1] = op_w;
                            s_fr[s + 1] = 0;
                        } else {
                            set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, SP_BOT);
                            set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s + 1, SP_BOT);
                        }
                        continue;
                    } else {
                        let cur = if op.reg < 64 && s_alt[s] == op.reg {
                            op.reg
                        } else {
                            s_reg[s]
                        };
                        if cur < 64 && s_w[s] == op_w && s_reg[s + 1] == SP_WIDE_HI && s_w[s + 1] == op_w && (op.fl & RF_FWD_OK) != 0 && op.reg < 64 {
                            if cur == op.reg {
                                buf.act.set(i, ACT_DEL);
                                buf.ops.index_mut(i).fl |= RF_DEAD;
                                buf.st_ld_fwd += 1;
                                changed = true;
                                continue;
                            }
                            buf.act.set(i, ast::pick(s_fr[s] != 0, ACT_FWD_LD, ACT_FWD_ST));
                            buf.act_reg.set(i, cur);
                            let mut nop = op;
                            nop.fl = nop.fl & ~RF_SPILL_LD | RF_COPY | RF_PURE | RF_FULL_COPY;
                            nop.rd = 1u64 << cur as u64;
                            nop.smask = 0;
                            nop.slot = NO_SLOT;
                            nop.src = cur;
                            buf.ops.set(i, nop);
                            let kill = nop.wr | nop.clob;
                            if kill != 0 && active_s != 0 {
                                kill_slots(&mut s_reg, &mut s_alt, &mut active_s, kill, kill);
                            }
                            if s_reg[s] >= SP_TOP || s_reg[s + 1] != SP_WIDE_HI {
                                set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, op.reg);
                                s_w[s] = op_w;
                                s_fr[s] = 1;
                                set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s + 1, SP_WIDE_HI);
                                s_w[s + 1] = op_w;
                                s_fr[s + 1] = 1;
                            } else if s_reg[s] < 64 && s_reg[s] != op.reg {
                                s_alt[s] = op.reg;
                            }
                            buf.st_ld_fwd += 1;
                            changed = true;
                            continue;
                        }
                        let kill = op.wr | op.clob;
                        if kill != 0 && active_s != 0 {
                            kill_slots(&mut s_reg, &mut s_alt, &mut active_s, kill, kill);
                        }
                        if op.reg < 64 && (op.fl & RF_FWD_OK) != 0 {
                            if s_reg[s] >= SP_TOP || s_reg[s + 1] != SP_WIDE_HI {
                                set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, op.reg);
                                s_w[s] = op_w;
                                s_fr[s] = 1;
                                set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s + 1, SP_WIDE_HI);
                                s_w[s + 1] = op_w;
                                s_fr[s + 1] = 1;
                            } else if s_reg[s] < 64 && s_reg[s] != op.reg && s_w[s] == op_w {
                                s_alt[s] = op.reg;
                            }
                        }
                        continue;
                    }
                } else if is_single && s < 64 {
                    if (op.fl & RF_SPILL_ST) != 0 {
                        let r_ok = op.reg < 64 || op.reg == ZERO_REG;
                        if r_ok && (s_reg[s] == op.reg || op.reg < 64 && s_alt[s] == op.reg) && s_w[s] == op_w {
                            buf.act.set(i, ACT_DEL);
                            buf.ops.index_mut(i).fl |= RF_DEAD;
                            buf.dead_store += 1;
                            changed = true;
                            continue;
                        }
                        if s > 0 && s_reg[s] == SP_WIDE_HI {
                            set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s - 1, SP_BOT);
                        }
                        if s + 1 < 64 && s_reg[s + 1] == SP_WIDE_HI {
                            s_reg[s + 1] = SP_BOT;
                        }
                        set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, ast::pick(r_ok, op.reg, SP_BOT));
                        s_w[s] = op_w;
                        s_fr[s] = 0;
                        continue;
                    } else {
                        let cur = if op.reg < 64 && s_alt[s] == op.reg {
                            op.reg
                        } else {
                            s_reg[s]
                        };
                        if (cur < 64 || cur == ZERO_REG) && s_w[s] == op_w && (op.fl & RF_FWD_OK) != 0 && op.reg < 64 {
                            if cur == op.reg && s_fr[s] != 0 {
                                buf.act.set(i, ACT_DEL);
                                buf.ops.index_mut(i).fl |= RF_DEAD;
                                buf.st_ld_fwd += 1;
                                changed = true;
                                continue;
                            }
                            let trunc_st = s_fr[s] == 0 && ((op.fl & RF_FP) == 0 && op_w < 8 || (op.fl & RF_FP) != 0 && op_w < 16);
                            buf.act.set(i, ast::pick(s_fr[s] != 0, ACT_FWD_LD, ACT_FWD_ST));
                            buf.act_reg.set(i, cur);
                            // Update `RegOp` in place so downstream backward spill liveness drops this load.
                            let mut nop = op;
                            nop.fl = nop.fl & ~(RF_SPILL_LD | RF_COPY | RF_FULL_COPY) | ast::pick(
                                trunc_st,
                                0u16,
                                RF_COPY,
                            );
                            nop.rd = if cur < 64 {
                                1u64 << cur as u64
                            } else {
                                0u64
                            };
                            nop.smask = 0;
                            nop.slot = NO_SLOT;
                            nop.src = cur;
                            buf.ops.set(i, nop);
                            let kill = nop.wr | nop.clob;
                            if kill != 0 && active_s != 0 {
                                kill_slots(&mut s_reg, &mut s_alt, &mut active_s, kill, kill);
                            }
                            if s_reg[s] >= SP_TOP {
                                set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, op.reg);
                                s_w[s] = op_w;
                                s_fr[s] = 1;
                            } else if s_reg[s] < 64 && s_reg[s] != op.reg {
                                s_alt[s] = op.reg;
                            }
                            buf.st_ld_fwd += 1;
                            changed = true;
                            continue;
                        }
                        let kill = op.wr | op.clob;
                        if kill != 0 && active_s != 0 {
                            kill_slots(&mut s_reg, &mut s_alt, &mut active_s, kill, kill);
                        }
                        if op.reg < 64 && (op.fl & RF_FWD_OK) != 0 {
                            if s_reg[s] >= SP_TOP {
                                set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, op.reg);
                                s_w[s] = op_w;
                                s_fr[s] = 1;
                            } else if s_reg[s] < 64 && s_reg[s] != op.reg && s_w[s] == op_w {
                                s_alt[s] = op.reg;
                            }
                        }
                        continue;
                    }
                }
            }
            if (op.fl & RF_SPILL_ST) != 0 {
                let mut m = op.smask;
                while m != 0 {
                    let s = m.trailing_zeros();
                    m &= m - 1;
                    set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, SP_BOT);
                    if s + 1 < 64 && s_reg[s + 1] == SP_WIDE_HI {
                        s_reg[s + 1] = SP_BOT;
                    }
                }
            }
            if (op.fl & RF_CALL) != 0 && cfg.call_bad != 0 {
                let mut cm = cfg.call_bad;
                while cm != 0 {
                    let s = cm.trailing_zeros();
                    cm &= cm - 1;
                    if s_reg[s] != SP_BOT {
                        set_slot_reg(&mut s_reg, &mut s_alt, &mut active_s, s, SP_BOT);
                    }
                    if s + 1 < 64 && s_reg[s + 1] == SP_WIDE_HI {
                        s_reg[s + 1] = SP_BOT;
                    }
                }
            }
            let kill = op.wr | op.clob;
            let kill16 = ast::pick((op.fl & RF_CALL) != 0, kill | cfg.fp16_call_clob, kill);
            step_non_spill_slots(&mut s_reg, &mut s_alt, &s_w, &mut active_s, op, kill, kill16);
        }
        prev_fall = bk.term == TERM_FALL || bk.term == TERM_COND;
    }
    return changed;
}

// Backward CFG spill-slot liveness (`sp_in`, `sp_out`) and dead spill-store elimination.
fn backward_spills(buf: &mut PostBuf, cfg: Cfg) (bool, bool) {
    let nb = buf.blocks.len();
    buf.sp_in.truncate(0);
    buf.sp_out.truncate(0);
    buf.sp_in.resize_default(nb);
    buf.sp_out.resize_default(nb);
    let mut converged = false;
    for _ in 0..48u32 {
        let mut any = false;
        let mut b = nb;
        while b > 0 {
            b -= 1;
            let bk = buf.blocks[b];
            let mut out_s: u64 = 0;
            if bk.term == TERM_FALL {
                if b + 1 < nb {
                    out_s = buf.sp_in[b + 1];
                }
            } else if bk.term == TERM_JMP {
                if bk.succ0 == NONE {
                    out_s = 0;
                } else if bk.succ0 as usize < nb {
                    out_s = buf.sp_in[bk.succ0 as usize];
                } else {
                    out_s = ~0u64;
                }
            } else if bk.term == TERM_COND {
                if b + 1 < nb {
                    out_s |= buf.sp_in[b + 1];
                }
                if bk.succ0 == NONE {
                    // ret / exit: no spill slots live out
                } else if bk.succ0 as usize < nb {
                    out_s |= buf.sp_in[bk.succ0 as usize];
                } else {
                    out_s = ~0u64;
                }
            } else if bk.term == TERM_RET || bk.term == TERM_NORET {
                out_s = 0;
            } else if bk.term == TERM_IND {
                if bk.succ0 == NONE {
                    out_s = ~0u64;
                } else {
                    for j in bk.succ0..bk.succ1 {
                        let t = buf.ind_succs[j as usize];
                        if t == NONE {
                            // exit
                        } else if t as usize < nb {
                            out_s |= buf.sp_in[t as usize];
                        } else {
                            out_s = ~0u64;
                        }
                    }
                }
            }
            let mut cur = out_s;
            let mut k = bk.hi as usize;
            while k > bk.lo as usize {
                k -= 1;
                let op = buf.ops[k];
                if (op.fl & RF_DEAD) != 0 {
                    continue;
                }
                if (op.fl & (RF_RET | RF_NORET)) != 0 {
                    cur = 0;
                    continue;
                }
                if (op.fl & RF_UNKNOWN_MEM) != 0 {
                    cur = ~0u64;
                    continue;
                }
                if (op.fl & RF_CALL) != 0 && cfg.call_bad != 0 {
                    cur |= cfg.call_bad;
                }
                if (op.fl & RF_SPILL_LD) != 0 {
                    cur |= op.smask;
                } else if (op.fl & RF_SPILL_ST) != 0 && (op.smask & cfg.bad_slots) == 0 && op.slot >= 0 {
                    cur &= ~op.smask;
                }
            }
            if out_s != buf.sp_out[b] || cur != buf.sp_in[b] {
                buf.sp_out.set(b, out_s);
                buf.sp_in.set(b, cur);
                any = true;
            }
        }
        if !any {
            converged = true;
            break;
        }
    }
    if !converged {
        return (false, false);
    }

    let mut changed = false;
    for b in 0..nb {
        let bk = buf.blocks[b];
        let mut cur = buf.sp_out[b];
        let mut k = bk.hi as usize;
        while k > bk.lo as usize {
            k -= 1;
            let op = buf.ops[k];
            if (op.fl & RF_DEAD) != 0 {
                continue;
            }
            if (op.fl & (RF_RET | RF_NORET)) != 0 {
                cur = 0;
                continue;
            }
            if (op.fl & RF_UNKNOWN_MEM) != 0 {
                cur = ~0u64;
                continue;
            }
            if (op.fl & RF_CALL) != 0 && cfg.call_bad != 0 {
                cur |= cfg.call_bad;
            }
            if (op.fl & RF_SPILL_LD) != 0 {
                cur |= op.smask;
                continue;
            }
            if (op.fl & RF_SPILL_ST) == 0 || (op.fl & RF_PIN) != 0 || (op.smask & cfg.bad_slots) != 0 || op.slot < 0 {
                continue;
            }
            if (op.fl & RF_PAIR) != 0 {
                let s = op.slot as u64;
                let m1 = 1u64 << s;
                let m2 = 1u64 << s + 1;
                let live1 = (cur & m1) != 0;
                let live2 = (cur & m2) != 0;
                if !live1 && !live2 {
                    buf.act.set(k, ACT_DEL);
                    buf.ops.index_mut(k).fl |= RF_DEAD;
                    buf.dead_store += 1;
                    changed = true;
                } else if !live2 {
                    buf.act.set(k, ACT_HALF_ST1);
                    buf.ops.index_mut(k).fl &= ~RF_PAIR;
                    buf.ops.index_mut(k).smask = m1;
                    buf.dead_store += 1;
                    changed = true;
                    cur &= ~m1;
                } else if !live1 {
                    buf.act.set(k, ACT_HALF_ST2);
                    buf.ops.index_mut(k).fl &= ~RF_PAIR;
                    buf.ops.index_mut(k).smask = m2;
                    buf.ops.index_mut(k).slot = op.slot + 1;
                    buf.ops.index_mut(k).reg = op.src;
                    buf.dead_store += 1;
                    changed = true;
                    cur &= ~m2;
                } else {
                    cur &= ~op.smask;
                }
            } else if (cur & op.smask) == 0 {
                buf.act.set(k, ACT_DEL);
                buf.ops.index_mut(k).fl |= RF_DEAD;
                buf.dead_store += 1;
                changed = true;
            } else {
                cur &= ~op.smask;
            }
        }
    }
    return (changed, true);
}

// Promote spill slots into physical registers proven completely dead across the slot's live range,
// processing the hottest slots (most blocks/loop weight and memory accesses) first.
fn promote_spills(buf: &mut PostBuf, cfg: Cfg, used_regs: &mut u64, allow_new_csr: bool) bool {
    let nb = buf.blocks.len();
    if nb == 0 || cfg.gp_promo_pool == 0 && cfg.fp_promo_pool == 0 {
        return false;
    }
    buf.blk_sp_touch.truncate(0);
    buf.blk_sp_touch.resize_default(nb);
    let mut cand_slots: u64 = 0;
    let mut bad: u64 = cfg.bad_slots | cfg.call_bad | buf.sp_in[0];
    let mut slot_w: [u8; 64] = [0; 64];
    let mut slot_fp: [u8; 64] = [0; 64];
    let mut slot_wide: [u8; 64] = [0; 64];
    let mut slot_st: [u16; 64] = [0; 64];
    let mut slot_ld: [u16; 64] = [0; 64];
    let mut slot_blks: [u16; 64] = [0; 64];

    for b in 0..nb {
        let bk = buf.blocks[b];
        let mut touch: u64 = 0;
        let mut has_unk = bk.term == TERM_IND && bk.succ0 == NONE;
        let is_self_loop = (bk.term == TERM_JMP || bk.term == TERM_COND) && bk.succ0 == b as u32;
        for i in bk.lo as usize..bk.hi as usize {
            let op = buf.ops[i];
            if (op.fl & RF_DEAD) != 0 {
                continue;
            }
            if (op.fl & RF_UNKNOWN_MEM) != 0 {
                has_unk = true;
                continue;
            }
            if (op.fl & (RF_SPILL_LD | RF_SPILL_ST)) == 0 {
                continue;
            }
            touch |= op.smask;
            let is_single = op.slot >= 0 && op.slot < 64 && op.smask == 1u64 << op.slot as u64;
            let is_wide16 = (op.fl & RF_FP) != 0 && op.slot >= 0 && op.slot < 63 && op.smask == 3u64 << op.slot as u64;
            if (op.fl & (RF_PIN | RF_PAIR)) != 0 || (op.fl & RF_PROMOTE_OK) == 0 || !is_single && !is_wide16 {
                bad |= op.smask;
                continue;
            }
            let s = op.slot as usize;
            let sm = op.smask;
            if (bad & sm) != 0 {
                continue;
            }
            let fp = ((op.fl & RF_FP) != 0) as u8;
            let wide = is_wide16 as u8;
            if slot_st[s] == 0 && slot_ld[s] == 0 {
                slot_w[s] = op.width;
                slot_fp[s] = fp;
                slot_wide[s] = wide;
            } else if slot_w[s] != op.width || slot_fp[s] != fp || slot_wide[s] != wide {
                bad |= sm | ast::pick(slot_wide[s] != 0, 3u64 << s as u64, 1u64 << s as u64);
                continue;
            }
            if (op.fl & RF_SPILL_ST) != 0 {
                slot_st[s] = (slot_st[s] + 1).min(65000);
            } else {
                slot_ld[s] = (slot_ld[s] + 1).min(65000);
            }
            cand_slots |= 1u64 << s as u64;
        }
        buf.blk_sp_touch.set(b, touch);
        let mut bm = buf.sp_in[b] | buf.sp_out[b] | touch;
        let bump: u16 = ast::pick(is_self_loop, 2u16, 1u16);
        while bm != 0 {
            let s = bm.trailing_zeros();
            bm &= bm - 1;
            slot_blks[s] = (slot_blks[s] + bump).min(65000);
        }
        if has_unk {
            bad |= buf.sp_in[b] | buf.sp_out[b] | touch;
        }
    }
    // Reject any 16-byte candidate whose high half `s + 1` is also touched directly or marked bad.
    for s in 0..63usize {
        if slot_wide[s] != 0 && ((bad & 3u64 << s as u64) != 0 || slot_st[s + 1] != 0 || slot_ld[s + 1] != 0) {
            bad |= 3u64 << s as u64;
        }
    }
    cand_slots &= ~bad;
    if cand_slots == 0 {
        return false;
    }

    let mut changed = false;
    let mut saved_csr = cfg.saved_csr;
    let mut rem = cand_slots;
    while rem != 0 {
        // Pick the hottest remaining candidate slot (blocks/loop weight, then total accesses).
        let mut scan = rem;
        let mut s: usize = 64;
        let mut best_score: u32 = 0;
        while scan != 0 {
            let k = scan.trailing_zeros();
            scan &= scan - 1;
            let score = slot_blks[k] as u32 * 4 + slot_ld[k] as u32 + slot_st[k] as u32;
            if s == 64 || score > best_score {
                s = k;
                best_score = score;
            }
        }
        let is_wide = slot_wide[s] != 0;
        let bit_s = ast::pick(is_wide, 3u64 << s as u64, 1u64 << s as u64);
        rem &= ~(1u64 << s as u64);
        if slot_st[s] == 0 || slot_ld[s] == 0 || (bad & bit_s) != 0 {
            continue;
        }
        let pool = ast::pick(slot_fp[s] != 0, cfg.fp_promo_pool, cfg.gp_promo_pool);
        if pool == 0 {
            continue;
        }
        // Collect every physical register live, read, written, or clobbered while slot `s` is live.
        let mut conflict: u64 = 0;
        let mut ok = true;
        for b in 0..nb {
            if ((buf.sp_in[b] | buf.sp_out[b] | buf.blk_sp_touch[b]) & bit_s) == 0 {
                continue;
            }
            let bk = buf.blocks[b];
            if (buf.sp_in[b] & bit_s) != 0 {
                conflict |= buf.l_in[b];
            }
            if (buf.sp_out[b] & bit_s) != 0 {
                conflict |= buf.l_out[b];
            }
            let mut cur_r = buf.l_out[b];
            let mut cur_s = (buf.sp_out[b] & bit_s) != 0;
            let mut k = bk.hi as usize;
            while k > bk.lo as usize {
                k -= 1;
                let op = buf.ops[k];
                if (op.fl & RF_DEAD) != 0 {
                    continue;
                }
                if (op.fl & RF_NORET) != 0 {
                    cur_r = op.rd & cfg.all_regs;
                    cur_s = false;
                    continue;
                }
                if (op.fl & RF_RET) != 0 {
                    cur_r = (cfg.ret_live | op.rd) & cfg.all_regs;
                    cur_s = false;
                    continue;
                }
                if (op.fl & RF_SPILL_ST) != 0 && op.slot == s as i16 && op.smask == bit_s {
                    // `str reg, [sp+s]` -> `mov rK, reg`: `rK` cannot be live immediately after `k`.
                    conflict |= cur_r;
                    cur_s = false;
                } else if (op.fl & RF_SPILL_LD) != 0 && op.slot == s as i16 && op.smask == bit_s {
                    // `ldr reg, [sp+s]` -> `mov reg, rK`: `rK` becomes live before `k`.
                    if cur_s {
                        conflict |= cur_r | op.wr | op.clob;
                    }
                    cur_s = true;
                } else if cur_s {
                    conflict |= cur_r | op.rd | op.wr | op.clob;
                    if is_wide && (op.fl & RF_CALL) != 0 {
                        conflict |= cfg.fp16_call_clob;
                    }
                }
                let kill = (op.wr | op.clob) & cfg.all_regs;
                cur_r = op.rd & cfg.all_regs | cur_r & ~kill;
                if (pool & ~conflict) == 0 {
                    ok = false;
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
        let avail = pool & ~conflict;
        // Prioritize free caller-saved regs (zero prologue cost), then already-saved CSRs, and only
        // allocate a brand-new unused CSR (when caller permits) for hot spills.
        let free_regs = avail & (cfg.caller_saved | saved_csr);
        let chosen_mask = if free_regs != 0 {
            let p1 = free_regs & cfg.caller_saved & *used_regs & ~cfg.avoid_mask;
            let p2 = free_regs & cfg.caller_saved & ~cfg.avoid_mask;
            let p3 = free_regs & saved_csr & *used_regs;
            let p4 = free_regs & saved_csr;
            let p5 = free_regs & cfg.caller_saved;
            if p1 != 0 {
                p1
            } else if p2 != 0 {
                p2
            } else if p3 != 0 {
                p3
            } else if p4 != 0 {
                p4
            } else if p5 != 0 {
                p5
            } else {
                free_regs
            }
        } else if allow_new_csr && (slot_blks[s] >= 2 || slot_st[s] + slot_ld[s] >= 3) {
            let new_csr = avail & ~(cfg.caller_saved | saved_csr);
            if new_csr == 0 {
                continue;
            }
            let p1 = new_csr & ~cfg.avoid_mask;
            ast::pick(p1 != 0, p1, new_csr)
        } else {
            continue;
        };
        let rk = chosen_mask.trailing_zeros() as u8;
        let rk_bit = 1u64 << rk as u64;
        *used_regs |= rk_bit;
        if (rk_bit & cfg.caller_saved) == 0 {
            saved_csr |= rk_bit;
        }
        // Rewrite every access to slot `s` and mark `rk` live across `s`'s live blocks.
        for b in 0..nb {
            if (buf.sp_in[b] & bit_s) != 0 {
                buf.l_in.set(b, buf.l_in[b] | rk_bit);
                buf.sp_in.set(b, buf.sp_in[b] & ~bit_s);
            }
            if (buf.sp_out[b] & bit_s) != 0 {
                buf.l_out.set(b, buf.l_out[b] | rk_bit);
                buf.sp_out.set(b, buf.sp_out[b] & ~bit_s);
            }
            if (buf.blk_sp_touch[b] & bit_s) == 0 {
                continue;
            }
            let bk = buf.blocks[b];
            for i in bk.lo as usize..bk.hi as usize {
                let op = buf.ops[i];
                if (op.fl & RF_DEAD) != 0 || op.slot != s as i16 || op.smask != bit_s {
                    continue;
                }
                if (op.fl & RF_SPILL_ST) != 0 {
                    buf.act.set(i, ACT_PROMO_ST);
                    buf.act_reg.set(i, rk);
                    let mut nop = op;
                    nop.fl = nop.fl & ~RF_SPILL_ST | RF_COPY | RF_PURE | ast::pick(is_wide, RF_FULL_COPY, 0u16);
                    nop.wr = rk_bit;
                    nop.rd = if op.reg < 64 && (op.rd >> op.reg as u64 & 1) != 0 {
                        1u64 << op.reg as u64
                    } else {
                        0u64
                    };
                    nop.smask = 0;
                    nop.slot = NO_SLOT;
                    nop.src = op.reg;
                    nop.reg = rk;
                    buf.ops.set(i, nop);
                } else if (op.fl & RF_SPILL_LD) != 0 {
                    buf.act.set(i, ACT_PROMO_LD);
                    buf.act_reg.set(i, rk);
                    let mut nop = op;
                    nop.fl = nop.fl & ~RF_SPILL_LD | RF_COPY | RF_PURE | ast::pick(is_wide, RF_FULL_COPY, 0u16);
                    nop.rd = rk_bit;
                    nop.smask = 0;
                    nop.slot = NO_SLOT;
                    nop.src = rk;
                    buf.ops.set(i, nop);
                }
            }
        }
        buf.promoted += 1;
        changed = true;
        if rem != 0 {
            compute_reg_liveness(buf, cfg.all_regs, cfg.ret_live);
        }
    }
    return changed;
}

@always_inline
const fn clear_eq(eq: &mut [u8; 64], eq_full: &mut [u8; 64], active_eq: &mut u64) {
    let mut m = *active_eq;
    while m != 0 {
        let k = m.trailing_zeros();
        m &= m - 1;
        eq[k] = NO_REG;
        eq_full[k] = 0;
    }
    *active_eq = 0;
}

@always_inline
const fn kill_eq(eq: &mut [u8; 64], eq_full: &mut [u8; 64], active_eq: &mut u64, kill: u64) {
    let mut m = *active_eq;
    while m != 0 {
        let k = m.trailing_zeros();
        m &= m - 1;
        if (kill >> k as u64 & 1) != 0 || (kill >> eq[k] as u64 & 1) != 0 {
            eq[k] = NO_REG;
            eq_full[k] = 0;
            *active_eq &= ~(1u64 << k as u64);
        }
    }
}

// Helper: run one block's copy-equivalence transfer on `(eq, eq_w, eq_full, active_eq)` without mutating `buf`.
// Strictly monotonic over the flat lattice `(NO_REG = bottom, reg = value)`: `eq[d]` only ever receives
// `op.src` directly (never branches on `eq[s]`), guaranteeing fixed-point convergence across loops.
@always_inline
const fn copy_eq_step(
    ops: []RegOp,
    lo: usize,
    hi: usize,
    eq: &mut [u8; 64],
    eq_w: &mut [u8; 64],
    eq_full: &mut [u8; 64],
    active_eq: &mut u64,
) {
    for i in lo..hi {
        let op = ops[i];
        if (op.fl & RF_DEAD) != 0 {
            continue;
        }
        if (op.fl & (RF_CALL | RF_RET | RF_NORET | RF_UNKNOWN_MEM)) != 0 {
            let kill = op.wr | op.clob;
            if (op.fl & (RF_RET | RF_NORET | RF_UNKNOWN_MEM)) != 0 || kill == ~0u64 {
                if *active_eq != 0 {
                    clear_eq(eq, eq_full, active_eq);
                }
            } else if kill != 0 && *active_eq != 0 {
                kill_eq(eq, eq_full, active_eq, kill);
            }
            continue;
        }
        if (op.fl & (RF_COPY | RF_PURE)) == (RF_COPY | RF_PURE) && (op.fl & RF_PIN) == 0 && op.reg < 64 && op.src < 64 {
            let d = op.reg as usize;
            let s = op.src as usize;
            let w = op.width;
            let full = (op.fl & RF_FULL_COPY) != 0;
            let red = d == s || eq[d] == op.src && eq_w[d] == w || full && eq_full[s] != 0 && eq[s] == op.reg && eq_w[s] == w || full && eq_full[d] != 0 && eq_full[s] != 0 && eq[d] < 64 && eq[d] == eq[s] && eq_w[d] == w && eq_w[s] == w;
            if red {
                continue;
            }
            let kill = op.wr | op.clob | 1u64 << d as u64;
            if *active_eq != 0 {
                kill_eq(eq, eq_full, active_eq, kill);
            }
            eq[d] = op.src;
            eq_w[d] = w;
            eq_full[d] = ast::pick(full, 1u8, 0u8);
            *active_eq |= 1u64 << d as u64;
            continue;
        }
        let kill = op.wr | op.clob;
        if kill != 0 && *active_eq != 0 {
            kill_eq(eq, eq_full, active_eq, kill);
        }
    }
}

// CFG-wide forward redundant-copy and back-copy elimination (`mov A, B; ...; mov B, A`,
// `mov A, X; mov B, X; ...; mov A, B`, and duplicate fallthrough edge moves across `jcc L; mov`).
fn elim_red_copies(buf: &mut PostBuf) bool {
    let nb = buf.blocks.len();
    if nb == 0 {
        return false;
    }
    let mut changed = false;
    // Count incoming edges per block and mark blocks with indirect/external entry.
    buf.eq_pred_cnt.truncate(0);
    buf.eq_sole_pred.truncate(0);
    buf.eq_bad_in.truncate(0);
    buf.eq_pred_cnt.resize_default(nb);
    buf.eq_sole_pred.resize_default(nb);
    buf.eq_bad_in.resize_default(nb);
    buf.eq_bad_in.set(0, true);
    let mut n_edges: usize = 0;
    for b in 0..nb {
        let bk = buf.blocks[b];
        if bk.ind_entry {
            buf.eq_bad_in.set(b, true);
        }
        if bk.term == TERM_FALL || bk.term == TERM_COND {
            if b + 1 < nb {
                buf.eq_pred_cnt.set(b + 1, buf.eq_pred_cnt[b + 1] + 1);
                buf.eq_sole_pred.set(b + 1, b as u32);
                n_edges += 1;
            }
        }
        if bk.term == TERM_JMP || bk.term == TERM_COND {
            if bk.succ0 != NONE && bk.succ0 as usize < nb {
                let s = bk.succ0 as usize;
                buf.eq_pred_cnt.set(s, buf.eq_pred_cnt[s] + 1);
                buf.eq_sole_pred.set(s, b as u32);
                n_edges += 1;
            }
        } else if bk.term == TERM_IND && bk.succ0 != NONE {
            for j in bk.succ0..bk.succ1 {
                let t = buf.ind_succs[j as usize];
                if t != NONE && t as usize < nb {
                    buf.eq_bad_in.set(t as usize, true);
                }
            }
        }
    }
    // For multi-block CFGs within budget (`1 < nb <= 512`), run bounded monotonic CFG forward intersection;
    // single-block bodies and CFGs above 512 blocks use the O(N) linear pass directly.
    let mut use_cfg = nb > 1 && nb <= 512;
    if use_cfg {
        buf.eq_pred_off.truncate(0);
        buf.eq_pred_off.resize_default(nb + 1);
        for b in 0..nb {
            buf.eq_pred_off.set(b + 1, buf.eq_pred_off[b] + buf.eq_pred_cnt[b]);
        }
        buf.eq_preds.truncate(0);
        buf.eq_pred_cur.truncate(0);
        buf.eq_preds.resize_default(n_edges);
        buf.eq_pred_cur.resize_default(nb);
        for b in 0..nb {
            buf.eq_pred_cur.set(b, buf.eq_pred_off[b]);
        }
        for b in 0..nb {
            let bk = buf.blocks[b];
            if (bk.term == TERM_FALL || bk.term == TERM_COND) && b + 1 < nb {
                let pos = buf.eq_pred_cur[b + 1] as usize;
                buf.eq_preds.set(pos, b as u32);
                buf.eq_pred_cur.set(b + 1, pos as u32 + 1);
            }
            if (bk.term == TERM_JMP || bk.term == TERM_COND) && bk.succ0 != NONE && bk.succ0 as usize < nb {
                let s = bk.succ0 as usize;
                let pos = buf.eq_pred_cur[s] as usize;
                buf.eq_preds.set(pos, b as u32);
                buf.eq_pred_cur.set(s, pos as u32 + 1);
            }
        }
        let tot = nb * 64;
        if buf.sp_reg.len() < tot {
            buf.sp_reg.resize_default(tot);
            buf.sp_w.resize_default(tot);
            buf.sp_from.resize_default(tot);
        }
        if buf.eq_out_reg.len() < tot {
            buf.eq_out_reg.resize_default(tot);
            buf.eq_out_w.resize_default(tot);
            buf.eq_out_full.resize_default(tot);
        }
        buf.eq_in_mask.truncate(0);
        buf.eq_out_mask.truncate(0);
        buf.blk_reach.truncate(0);
        buf.eq_in_mask.resize_default(nb);
        buf.eq_out_mask.resize_default(nb);
        buf.blk_reach.resize_default(nb);
        let mut converged = false;
        let mut eq: [u8; 64] = [NO_REG; 64];
        let mut eq_w: [u8; 64] = [0; 64];
        let mut eq_full: [u8; 64] = [0; 64];
        let mut active_eq: u64 = 0;
        for _iter in 0..6usize {
            let mut df_changed = false;
            for b in 0..nb {
                let base = b * 64;
                if active_eq != 0 {
                    clear_eq(&mut eq, &mut eq_full, &mut active_eq);
                }
                if !buf.eq_bad_in[b] && buf.eq_pred_cnt[b] != 0 {
                    let p0 = buf.eq_pred_off[b] as usize;
                    let p1 = buf.eq_pred_off[b + 1] as usize;
                    let mut have = false;
                    for pi in p0..p1 {
                        let p = buf.eq_preds[pi] as usize;
                        if !buf.blk_reach[p] {
                            continue;
                        }
                        let pb = p * 64;
                        let pm = buf.eq_out_mask[p];
                        if !have {
                            have = true;
                            active_eq = pm;
                            let mut m = pm;
                            while m != 0 {
                                let k = m.trailing_zeros();
                                m &= m - 1;
                                eq[k] = buf.eq_out_reg[pb + k];
                                eq_w[k] = buf.eq_out_w[pb + k];
                                eq_full[k] = buf.eq_out_full[pb + k];
                            }
                        } else {
                            let mut drop = active_eq & ~pm;
                            while drop != 0 {
                                let k = drop.trailing_zeros();
                                drop &= drop - 1;
                                eq[k] = NO_REG;
                                eq_full[k] = 0;
                            }
                            active_eq &= pm;
                            let mut m = active_eq;
                            while m != 0 {
                                let k = m.trailing_zeros();
                                m &= m - 1;
                                if buf.eq_out_reg[pb + k] != eq[k] || buf.eq_out_w[pb + k] != eq_w[k] {
                                    eq[k] = NO_REG;
                                    eq_full[k] = 0;
                                    active_eq &= ~(1u64 << k as u64);
                                } else if buf.eq_out_full[pb + k] == 0 {
                                    eq_full[k] = 0;
                                }
                            }
                        }
                    }
                }
                buf.eq_in_mask.set(b, active_eq);
                let mut im = active_eq;
                while im != 0 {
                    let k = im.trailing_zeros();
                    im &= im - 1;
                    buf.sp_reg.set(base + k, eq[k]);
                    buf.sp_w.set(base + k, eq_w[k]);
                    buf.sp_from.set(base + k, eq_full[k]);
                }
                let bk = buf.blocks[b];
                copy_eq_step(&buf.ops, bk.lo as usize, bk.hi as usize, &mut eq, &mut eq_w, &mut eq_full, &mut active_eq);
                if !buf.blk_reach[b] {
                    buf.blk_reach.set(b, true);
                    df_changed = true;
                }
                if buf.eq_out_mask[b] != active_eq {
                    buf.eq_out_mask.set(b, active_eq);
                    df_changed = true;
                }
                let mut om = active_eq;
                while om != 0 {
                    let k = om.trailing_zeros();
                    om &= om - 1;
                    if buf.eq_out_reg[base + k] != eq[k] || buf.eq_out_w[base + k] != eq_w[k] || buf.eq_out_full[base + k] != eq_full[k] {
                        buf.eq_out_reg.set(base + k, eq[k]);
                        buf.eq_out_w.set(base + k, eq_w[k]);
                        buf.eq_out_full.set(base + k, eq_full[k]);
                        df_changed = true;
                    }
                }
            }
            if !df_changed {
                converged = true;
                break;
            }
        }
        if !converged {
            use_cfg = false;
        }
    }
    let mut eq: [u8; 64] = [NO_REG; 64];
    let mut eq_w: [u8; 64] = [0; 64];
    let mut eq_full: [u8; 64] = [0; 64];
    let mut active_eq: u64 = 0;
    for b in 0..nb {
        let bk = buf.blocks[b];
        if use_cfg {
            if active_eq != 0 {
                clear_eq(&mut eq, &mut eq_full, &mut active_eq);
            }
            let base = b * 64;
            let mut im = buf.eq_in_mask[b];
            active_eq = im;
            while im != 0 {
                let k = im.trailing_zeros();
                im &= im - 1;
                eq[k] = buf.sp_reg[base + k];
                eq_w[k] = buf.sp_w[base + k];
                eq_full[k] = buf.sp_from[base + k];
            }
        } else {
            let keep = b > 0 && !buf.eq_bad_in[b] && buf.eq_pred_cnt[b] == 1 && buf.eq_sole_pred[b] == (b - 1) as u32;
            if !keep && active_eq != 0 {
                clear_eq(&mut eq, &mut eq_full, &mut active_eq);
            }
        }
        for i in bk.lo as usize..bk.hi as usize {
            let op = buf.ops[i];
            if (op.fl & RF_DEAD) != 0 {
                continue;
            }
            if (op.fl & (RF_CALL | RF_RET | RF_NORET | RF_UNKNOWN_MEM)) != 0 {
                let kill = op.wr | op.clob;
                if (op.fl & (RF_RET | RF_NORET | RF_UNKNOWN_MEM)) != 0 || kill == ~0u64 {
                    if active_eq != 0 {
                        clear_eq(&mut eq, &mut eq_full, &mut active_eq);
                    }
                } else if kill != 0 && active_eq != 0 {
                    kill_eq(&mut eq, &mut eq_full, &mut active_eq, kill);
                }
                continue;
            }
            if (op.fl & (RF_COPY | RF_PURE)) == (RF_COPY | RF_PURE) && (op.fl & RF_PIN) == 0 && op.reg < 64 && op.src < 64 {
                let d = op.reg as usize;
                let s = op.src as usize;
                let w = op.width;
                let full = (op.fl & RF_FULL_COPY) != 0;
                let mut red = d == s || eq[d] == op.src && eq_w[d] == w || full && eq_full[s] != 0 && eq[s] == op.reg && eq_w[s] == w || full && eq_full[d] != 0 && eq_full[s] != 0 && eq[d] < 64 && eq[d] == eq[s] && eq_w[d] == w && eq_w[s] == w;
                if !red && full && eq_full[s] != 0 && eq[s] < 64 && eq_w[s] == w {
                    let s2 = eq[s] as usize;
                    if eq_full[s2] != 0 && eq[s2] == op.reg && eq_w[s2] == w {
                        red = true;
                    }
                }
                if red {
                    buf.act.set(i, ACT_DEL);
                    buf.ops.index_mut(i).fl |= RF_DEAD;
                    buf.dead_copy += 1;
                    changed = true;
                    continue;
                }
                let kill = op.wr | op.clob | 1u64 << d as u64;
                if active_eq != 0 {
                    kill_eq(&mut eq, &mut eq_full, &mut active_eq, kill);
                }
                eq[d] = op.src;
                eq_w[d] = w;
                eq_full[d] = ast::pick(full, 1u8, 0u8);
                active_eq |= 1u64 << d as u64;
                continue;
            }
            let kill = op.wr | op.clob;
            if kill != 0 && active_eq != 0 {
                kill_eq(&mut eq, &mut eq_full, &mut active_eq, kill);
            }
        }
    }
    return changed;
}

// Dead pure copy and dead pure write elimination using exact CFG liveness (`l_in`, `l_out`).
// Returns `(changed, killed_spill_ld)`.
fn elim_dead_pure(buf: &mut PostBuf, cfg: Cfg) (bool, bool) {
    let nb = buf.blocks.len();
    let mut changed = false;
    let mut killed_ld = false;
    for b in 0..nb {
        let bk = buf.blocks[b];
        let mut live = buf.l_out[b];
        let mut k = bk.hi as usize;
        while k > bk.lo as usize {
            k -= 1;
            let op = buf.ops[k];
            if (op.fl & RF_DEAD) != 0 {
                continue;
            }
            if (op.fl & RF_NORET) != 0 {
                live = op.rd & cfg.all_regs;
                continue;
            }
            if (op.fl & RF_RET) != 0 {
                live = (cfg.ret_live | op.rd) & cfg.all_regs;
                continue;
            }
            if (op.fl & RF_PIN) == 0 {
                if (op.fl & RF_COPY) != 0 && (op.reg == op.src && (op.fl & RF_PURE) != 0 || op.reg < 64 && (live >> op.reg as u64 & 1) == 0) {
                    buf.act.set(k, ACT_DEL);
                    buf.ops.index_mut(k).fl |= RF_DEAD;
                    buf.dead_copy += 1;
                    changed = true;
                    continue;
                }
                if (op.fl & RF_PURE) != 0 && op.wr != 0 && (op.wr & live) == 0 {
                    buf.act.set(k, ACT_DEL);
                    buf.ops.index_mut(k).fl |= RF_DEAD;
                    if (op.fl & RF_SPILL_LD) != 0 {
                        killed_ld = true;
                    }
                    buf.dead_copy += 1;
                    changed = true;
                    continue;
                }
            }
            let kill = (op.wr | op.clob) & cfg.all_regs;
            live = op.rd & cfg.all_regs | live & ~kill;
        }
    }
    return (changed, killed_ld);
}

// Post-RA constant and symbol-address materialization CSE (`RF_MAT`).
// Reuses physical registers proven to hold an identical `mat_key` across all incoming paths:
//   - Same register (`d` already holds `key`): deletes all `span` ops (`ACT_DEL`), even at `cost == 1`.
//   - Different register in same bank (`cost >= 2`, multi-inst `movz+movk`/`adrp+add` or 10B `movabs`/
//     `lea [rip+sym]`): replaces chain head with `mov d, r` (`ACT_CSE_MAT`) and deletes tail ops.
// Never invents a spill and never allocates a new callee-saved register.
fn cse_mats(buf: &mut PostBuf, cfg: Cfg) bool {
    let n = buf.ops.len();
    let nb = buf.blocks.len();
    if !cfg.has_mats || buf.mat_key.len() != n || buf.mat_cost.len() != n || buf.mat_span.len() != n {
        return false;
    }
    let mut n_mats: u32 = 0;
    for i in 0..n {
        let op = buf.ops[i];
        if (op.fl & (RF_DEAD | RF_PIN | RF_MAT)) == RF_MAT && op.reg < 64 && buf.mat_key[i] != 0 {
            n_mats += 1;
            if n_mats >= 2 {
                break;
            }
        }
    }
    if n_mats < 2 {
        return false;
    }
    let use_cfg = nb > 1 && nb <= 256;
    let mut converged = false;
    if use_cfg {
        // Build predecessor adjacency list reusing `eq_pred_*` scratch (same `CfgBlock` edge
        // convention as `elim_red_copies`: implicit fallthrough `b -> b + 1` on `TERM_FALL`/`TERM_COND`,
        // explicit branch `b -> succ0` on `TERM_JMP`/`TERM_COND`, indirect targets marked `eq_bad_in`).
        buf.eq_pred_cnt.truncate(0);
        buf.eq_sole_pred.truncate(0);
        buf.eq_bad_in.truncate(0);
        buf.eq_pred_cnt.resize_default(nb);
        buf.eq_sole_pred.resize_default(nb);
        buf.eq_bad_in.resize_default(nb);
        buf.eq_bad_in.set(0, true);
        let mut n_edges: usize = 0;
        for b in 0..nb {
            let bk = buf.blocks[b];
            if bk.ind_entry {
                buf.eq_bad_in.set(b, true);
            }
            if (bk.term == TERM_FALL || bk.term == TERM_COND) && b + 1 < nb {
                buf.eq_pred_cnt.set(b + 1, buf.eq_pred_cnt[b + 1] + 1);
                buf.eq_sole_pred.set(b + 1, b as u32);
                n_edges += 1;
            }
            if (bk.term == TERM_JMP || bk.term == TERM_COND) && bk.succ0 != NONE && bk.succ0 as usize < nb {
                let s = bk.succ0 as usize;
                buf.eq_pred_cnt.set(s, buf.eq_pred_cnt[s] + 1);
                buf.eq_sole_pred.set(s, b as u32);
                n_edges += 1;
            } else if bk.term == TERM_IND && bk.succ0 != NONE {
                for j in bk.succ0..bk.succ1 {
                    let t = buf.ind_succs[j as usize];
                    if t != NONE && t as usize < nb {
                        buf.eq_bad_in.set(t as usize, true);
                    }
                }
            }
        }
        buf.eq_pred_off.truncate(0);
        buf.eq_pred_off.resize_default(nb + 1);
        for b in 0..nb {
            buf.eq_pred_off.set(b + 1, buf.eq_pred_off[b] + buf.eq_pred_cnt[b]);
        }
        buf.eq_preds.truncate(0);
        buf.eq_pred_cur.truncate(0);
        buf.eq_preds.resize_default(n_edges);
        buf.eq_pred_cur.resize_default(nb);
        for b in 0..nb {
            buf.eq_pred_cur.set(b, buf.eq_pred_off[b]);
        }
        for b in 0..nb {
            let bk = buf.blocks[b];
            if (bk.term == TERM_FALL || bk.term == TERM_COND) && b + 1 < nb {
                let p = buf.eq_pred_cur[b + 1] as usize;
                buf.eq_preds.set(p, b as u32);
                buf.eq_pred_cur.set(b + 1, p as u32 + 1);
            }
            if (bk.term == TERM_JMP || bk.term == TERM_COND) && bk.succ0 != NONE && bk.succ0 as usize < nb {
                let s = bk.succ0 as usize;
                let p = buf.eq_pred_cur[s] as usize;
                buf.eq_preds.set(p, b as u32);
                buf.eq_pred_cur.set(s, p as u32 + 1);
            }
        }
        buf.mc_in_mask.truncate(0);
        buf.mc_out_mask.truncate(0);
        buf.mc_in_key.truncate(0);
        buf.mc_out_key.truncate(0);
        buf.mc_inited.truncate(0);
        buf.mc_in_mask.resize_default(nb);
        buf.mc_out_mask.resize_default(nb);
        buf.mc_in_key.resize_default(nb * 64);
        buf.mc_out_key.resize_default(nb * 64);
        buf.mc_inited.resize_default(nb);
        let mut cur_key: [u64; 64] = [0; 64];
        for _ in 0..6u32 {
            let mut fp_ch = false;
            for b in 0..nb {
                let bk = buf.blocks[b];
                let mut cur_mask: u64 = 0;
                if buf.eq_bad_in[b] || buf.eq_pred_cnt[b] == 0 {
                    cur_mask = 0;
                } else {
                    let p_lo = buf.eq_pred_off[b] as usize;
                    let p_hi = buf.eq_pred_off[b + 1] as usize;
                    let mut have_any = false;
                    for pi in p_lo..p_hi {
                        let p = buf.eq_preds[pi] as usize;
                        if !buf.mc_inited[p] {
                            continue;
                        }
                        let pm = buf.mc_out_mask[p];
                        let pbase = p * 64;
                        if pbase + 64 <= buf.mc_out_key.len() {
                            if !have_any {
                                have_any = true;
                                cur_mask = pm;
                                let mut m = pm;
                                while m != 0 {
                                    let r = m.trailing_zeros() & 63;
                                    cur_key[r] = buf.mc_out_key[pbase + r];
                                    m &= m - 1;
                                }
                            } else {
                                cur_mask &= pm;
                                let mut m = cur_mask;
                                while m != 0 {
                                    let r = m.trailing_zeros() & 63;
                                    if buf.mc_out_key[pbase + r] != cur_key[r] {
                                        cur_mask &= ~(1u64 << r as u64);
                                    }
                                    m &= m - 1;
                                }
                            }
                        }
                    }
                    if !have_any {
                        continue;
                    }
                }
                let ibase = b * 64;
                buf.mc_in_mask[b] = cur_mask;
                if ibase + 64 <= buf.mc_in_key.len() {
                    let mut im = cur_mask;
                    while im != 0 {
                        let r = im.trailing_zeros() & 63;
                        buf.mc_in_key[ibase + r] = cur_key[r];
                        im &= im - 1;
                    }
                }
                let mut i = bk.lo as usize;
                let hi = bk.hi as usize;
                while i < hi {
                    let op = buf.ops[i];
                    if (op.fl & RF_DEAD) != 0 {
                        i += 1;
                        continue;
                    }
                    if (op.fl & (RF_UNKNOWN_MEM | RF_RET | RF_NORET)) != 0 {
                        cur_mask = 0;
                        i += 1;
                        continue;
                    }
                    if (op.fl & (RF_PIN | RF_MAT)) == RF_MAT && op.reg < 64 && buf.mat_key[i] != 0 {
                        let sp = (buf.mat_span[i] as usize).max(1).min(hi - i);
                        let mut kill: u64 = 0;
                        for k in i..i + sp {
                            kill |= buf.ops[k].wr | buf.ops[k].clob;
                        }
                        cur_mask &= ~kill;
                        let d = op.reg as usize;
                        cur_key[d] = buf.mat_key[i];
                        cur_mask |= 1u64 << d as u64;
                        i += sp;
                        continue;
                    }
                    if (op.fl & (RF_COPY | RF_FULL_COPY)) == (RF_COPY | RF_FULL_COPY) && op.reg < 64 && op.src < 64 {
                        let d = op.reg as usize;
                        let s = op.src as usize;
                        let had = (cur_mask >> s as u64 & 1) != 0;
                        let sk = cur_key[s];
                        cur_mask &= ~(op.wr | op.clob);
                        if had {
                            cur_key[d] = sk;
                            cur_mask |= 1u64 << d as u64;
                        }
                        i += 1;
                        continue;
                    }
                    cur_mask &= ~(op.wr | op.clob);
                    i += 1;
                }
                let mut diff = !buf.mc_inited[b] || buf.mc_out_mask[b] != cur_mask;
                if !diff && ibase + 64 <= buf.mc_out_key.len() {
                    let mut m = cur_mask;
                    while m != 0 {
                        let r = m.trailing_zeros() & 63;
                        if buf.mc_out_key[ibase + r] != cur_key[r] {
                            diff = true;
                            break;
                        }
                        m &= m - 1;
                    }
                }
                if diff {
                    buf.mc_inited[b] = true;
                    buf.mc_out_mask[b] = cur_mask;
                    if ibase + 64 <= buf.mc_out_key.len() {
                        let mut m = cur_mask;
                        while m != 0 {
                            let r = m.trailing_zeros() & 63;
                            buf.mc_out_key[ibase + r] = cur_key[r];
                            m &= m - 1;
                        }
                    }
                    fp_ch = true;
                }
            }
            if !fp_ch {
                converged = true;
                break;
            }
        }
    }

    // Phase 2: Rewrite redundant materializations using converged CFG entry facts (or block-local if large/unconverged).
    let mut changed = false;
    let mut cur_key: [u64; 64] = [0; 64];
    for b in 0..nb {
        let bk = buf.blocks[b];
        let mut cur_mask: u64 = 0;
        if use_cfg && converged && buf.mc_inited[b] {
            cur_mask = buf.mc_in_mask[b];
            let ibase = b * 64;
            if ibase + 64 <= buf.mc_in_key.len() {
                let mut m = cur_mask;
                while m != 0 {
                    let r = m.trailing_zeros() & 63;
                    cur_key[r] = buf.mc_in_key[ibase + r];
                    m &= m - 1;
                }
            }
        }
        let mut i = bk.lo as usize;
        let hi = bk.hi as usize;
        while i < hi {
            let op = buf.ops[i];
            if (op.fl & RF_DEAD) != 0 {
                i += 1;
                continue;
            }
            if (op.fl & (RF_UNKNOWN_MEM | RF_RET | RF_NORET)) != 0 {
                cur_mask = 0;
                i += 1;
                continue;
            }
            if (op.fl & (RF_PIN | RF_MAT)) == RF_MAT && op.reg < 64 && buf.mat_key[i] != 0 {
                let sp = (buf.mat_span[i] as usize).max(1).min(hi - i);
                let d = op.reg as usize;
                let key = buf.mat_key[i];
                let cost = buf.mat_cost[i];
                if (cur_mask >> d as u64 & 1) != 0 && cur_key[d] == key {
                    for k in i..i + sp {
                        buf.act.set(k, ACT_DEL);
                        buf.ops.index_mut(k).fl |= RF_DEAD;
                    }
                    buf.mat_cse += 1;
                    changed = true;
                    i += sp;
                    continue;
                }
                if cost >= 2 {
                    let bank_mask = if d < 32 {
                        0xFFFFFFFFu64
                    } else {
                        ~0xFFFFFFFFu64
                    };
                    let mut best_r: usize = 64;
                    let mut m = cur_mask & bank_mask;
                    while m != 0 {
                        let r = m.trailing_zeros() & 63;
                        if cur_key[r] == key {
                            if best_r == 64 || (cfg.avoid_mask >> best_r as u64 & 1) != 0 && (cfg.avoid_mask >> r as u64 & 1) == 0 {
                                best_r = r;
                                if (cfg.avoid_mask >> r as u64 & 1) == 0 {
                                    break;
                                }
                            }
                        }
                        m &= m - 1;
                    }
                    if best_r < 64 {
                        buf.act.set(i, ACT_CSE_MAT);
                        buf.act_reg.set(i, best_r as u8);
                        let p = buf.ops.index_mut(i);
                        p.rd = 1u64 << best_r as u64;
                        p.wr = 1u64 << d as u64;
                        p.clob = 0;
                        p.fl = RF_COPY | RF_FULL_COPY | RF_PURE | ast::pick(d >= 32, RF_FP, 0u16);
                        p.src = best_r as u8;
                        for k in i + 1..i + sp {
                            buf.act.set(k, ACT_DEL);
                            buf.ops.index_mut(k).fl |= RF_DEAD;
                        }
                        cur_key[d] = key;
                        cur_mask |= 1u64 << d as u64;
                        buf.mat_cse += 1;
                        changed = true;
                        i += sp;
                        continue;
                    }
                }
                let mut kill: u64 = 0;
                for k in i..i + sp {
                    kill |= buf.ops[k].wr | buf.ops[k].clob;
                }
                cur_mask &= ~kill;
                cur_key[d] = key;
                cur_mask |= 1u64 << d as u64;
                i += sp;
                continue;
            }
            if (op.fl & (RF_COPY | RF_FULL_COPY)) == (RF_COPY | RF_FULL_COPY) && op.reg < 64 && op.src < 64 {
                let d = op.reg as usize;
                let s = op.src as usize;
                let had = (cur_mask >> s as u64 & 1) != 0;
                let sk = cur_key[s];
                cur_mask &= ~(op.wr | op.clob);
                if had {
                    cur_key[d] = sk;
                    cur_mask |= 1u64 << d as u64;
                }
                i += 1;
                continue;
            }
            cur_mask &= ~(op.wr | op.clob);
            i += 1;
        }
    }
    return changed;
}

/// Run the shared post-RA CFG register & spill-slot solver on `buf` (zero-prologue-cost CSR mode).
/// Populates `buf.act`/`buf.act_reg`, `buf.l_in`/`buf.l_out`, `buf.used_regs`, and `buf.live_slots`.
pub(package) fn solve(buf: &mut PostBuf, cfg: Cfg) bool {
    return solve_with_new_csr(buf, cfg, false);
}

/// Run the shared post-RA CFG register & spill-slot solver on `buf`, optionally allowing `promote_spills`
/// to allocate a brand-new unused CSR for hot spills (`allow_new_csr`, caller must update its prologue CSR mask).
pub(package) fn solve_with_new_csr(buf: &mut PostBuf, cfg0: Cfg, allow_new_csr: bool) bool {
    let mut cfg = cfg0;
    let n = buf.ops.len();
    let nb = buf.blocks.len();
    buf.act.truncate(0);
    buf.act_reg.truncate(0);
    buf.changed = false;
    buf.st_ld_fwd = 0;
    buf.dead_store = 0;
    buf.promoted = 0;
    buf.dead_copy = 0;
    buf.mat_cse = 0;
    if n == 0 || nb == 0 {
        buf.used_regs = 0;
        buf.live_slots = 0;
        return false;
    }
    // O(1) fast-path skip when neither liveness nor spills/copies/mats are present.
    if !cfg.want_liveness && !cfg.has_spills && !cfg.has_copies && !cfg.has_mats {
        return false;
    }
    buf.act.resize_default(n);
    buf.act_reg.resize_default(n);

    compute_reg_liveness(buf, cfg.all_regs, cfg.ret_live);

    let mut changed = false;
    // Delete dead pure spill loads/writes up front so `backward_spills` frees their matching stores too.
    if cfg.allow_dead_pure && (cfg.has_copies || cfg.has_spills) {
        let (dch, _) = elim_dead_pure(buf, cfg);
        if dch {
            changed = true;
            compute_reg_liveness(buf, cfg.all_regs, cfg.ret_live);
        }
    }

    let mut used: u64 = 0;
    for i in 0..n {
        let op = buf.ops[i];
        if (op.fl & RF_DEAD) == 0 {
            used |= op.rd | op.wr | op.clob;
        }
    }

    if cfg.has_spills {
        // Any slot accessed at mixed widths (or with unmodeled `width == 0`) cannot have a narrower
        // store kill a wider load/store on the same 8-byte slot bit.
        let mut slot_w: [u8; 64] = [0; 64];
        for i in 0..n {
            let op = buf.ops[i];
            if (op.fl & RF_DEAD) != 0 || (op.fl & (RF_SPILL_LD | RF_SPILL_ST)) == 0 {
                continue;
            }
            if op.width == 0 {
                cfg.bad_slots |= op.smask;
                continue;
            }
            let mut m = op.smask;
            while m != 0 {
                let s = m.trailing_zeros();
                m &= m - 1;
                if slot_w[s] == 0 {
                    slot_w[s] = op.width;
                } else if slot_w[s] != op.width {
                    cfg.bad_slots |= op.smask;
                }
            }
        }
        cfg.call_bad &= ~cfg.bad_slots;
        if forward_spills(buf, cfg) {
            changed = true;
        }
        let (bch, conv) = backward_spills(buf, cfg);
        if bch {
            changed = true;
        }
        if conv && cfg.allow_promote {
            if changed {
                compute_reg_liveness(buf, cfg.all_regs, cfg.ret_live);
            }
            if promote_spills(buf, cfg, &mut used, allow_new_csr) {
                changed = true;
            }
        }
    }
    if cfg.has_mats {
        if cse_mats(buf, cfg) {
            changed = true;
            compute_reg_liveness(buf, cfg.all_regs, cfg.ret_live);
        }
    }
    if cfg.allow_dead_pure && (cfg.has_copies || changed) {
        if elim_red_copies(buf) {
            changed = true;
        }
        if changed {
            compute_reg_liveness(buf, cfg.all_regs, cfg.ret_live);
        }
        let (dch2, killed_ld2) = elim_dead_pure(buf, cfg);
        if dch2 {
            changed = true;
        }
        if killed_ld2 && cfg.has_spills {
            let (bch2, _) = backward_spills(buf, cfg);
            if bch2 {
                changed = true;
            }
        }
    }
    if changed {
        compute_reg_liveness(buf, cfg.all_regs, cfg.ret_live);
    }

    let mut final_used: u64 = 0;
    let mut final_slots: u64 = 0;
    for i in 0..n {
        let op = buf.ops[i];
        if (op.fl & RF_DEAD) == 0 {
            final_used |= op.rd | op.wr | op.clob;
            if (op.fl & (RF_SPILL_LD | RF_SPILL_ST)) != 0 {
                final_slots |= op.smask;
            }
        }
    }
    buf.used_regs = final_used;
    buf.live_slots = final_slots;
    buf.changed = changed;
    return changed;
}

/// Plan dense contiguous spill-slot compaction for surviving spill bits `live_sp = live_slots & spill_mask`.
/// Groups overlapping multi-slot accesses via `link_next` (bit `s` links `s` and `s + 1`), preserves
/// 16-byte alignment for every bit in `align16`, and guarantees `spill_lo <= remap[s] <= old_off` for
/// every live slot so ISA displacements never grow past existing encoding widths (`disp8`, `imm12`, `imm7`).
/// Returns `(shrinks, new_spill_top)` and writes each live slot's new byte offset into `remap[s]` (`-1` if dead).
pub(package) const fn plan_spill_compact(
    live_sp: u64,
    link_next: u64,
    align16: u64,
    lo: i32,
    spill_lo: i32,
    spill_top: u32,
    remap: &mut [i32; 64],
) (bool, u32) {
    for k in 0..64usize {
        remap[k] = -1;
    }
    if live_sp == 0 || spill_top == 0 || spill_lo < lo || (spill_lo - lo & 7) != 0 {
        return (false, spill_top);
    }
    let base_slot = (spill_lo - lo >> 3) as usize;
    let end_i = spill_lo + spill_top as i32 - lo + 7 >> 3;
    if base_slot >= 64 || end_i <= base_slot as i32 || end_i > 64 {
        return (false, spill_top);
    }
    let end_slot = end_i as usize;
    let mut cur_off = spill_lo;
    let mut gap8_off: i32 = -1;
    let mut s = base_slot;
    while s < end_slot {
        if (live_sp >> s as u64 & 1) == 0 {
            s += 1;
            continue;
        }
        let g_lo = s;
        let mut g_hi = s;
        while g_hi + 1 < end_slot && (link_next >> g_hi as u64 & 1) != 0 && (live_sp >> (g_hi + 1) as u64 & 1) != 0 {
            g_hi += 1;
        }
        let mut req_mod: i32 = -1;
        for k in g_lo..g_hi + 1 {
            if (align16 >> k as u64 & 1) != 0 {
                let want: i32 = if (k - g_lo & 1) == 0 {
                    0
                } else {
                    8
                };
                if req_mod != -1 && req_mod != want {
                    return (false, spill_top);
                }
                req_mod = want;
            }
        }
        let g_len = (g_hi - g_lo + 1) as i32;
        let g_bytes = g_len * 8;
        let old_lo = lo + g_lo as i32 * 8;
        let new_lo = if g_len == 1 && req_mod == -1 && gap8_off >= 0 && gap8_off < old_lo {
            let g = gap8_off;
            gap8_off = -1;
            g
        } else {
            let mut cand = cur_off;
            if req_mod != -1 && (cand & 15) != req_mod {
                if gap8_off < 0 {
                    gap8_off = cand;
                }
                cand += 8;
            }
            cur_off = cand + g_bytes;
            cand
        };
        if new_lo < spill_lo || new_lo > old_lo {
            return (false, spill_top);
        }
        for k in g_lo..g_hi + 1 {
            remap[k] = new_lo + (k - g_lo) as i32 * 8;
        }
        s = g_hi + 1;
    }
    let new_top = (cur_off - spill_lo).max(0) as u32;
    return (new_top < spill_top, new_top);
}
