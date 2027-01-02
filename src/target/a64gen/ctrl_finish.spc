// ARM64 call/branch/switch lowering, prologue/epilogue emission, unwind rules, and data output.
import target::a64gen::core as *;
import target::a64gen::scalar as *;
import target::a64gen::opt as *;
import target::a64gen::simd as *;
import lir::ir as *;
import codegen::live as lv;
import lir::switches as sws;
import codegen::place;
import codegen::place as *;
import codegen::gen_core as gc;
import codegen::obj as ob;
import codegen::dwarf as dw;
import target::a64 as a;
import target::a64mir as mir;
import target::aapcs64 as cc;
import codegen::abi as ab;
import target::assembler as asmr;
import target::table as tgt;
import ast::ast as ast;

pub(module) const T_CC: u8 = 0;
pub(module) const T_CBZ: u8 = 1;
pub(module) const T_CBNZ: u8 = 2;
const T_TBZ: u8 = 3;
const T_TBNZ: u8 = 4;

const ADJOIN_SPAN: u32 = 32;
const NOT_MOVE: u64 = u64::MAX;

const fn xbit(r: u32) u64 {
    return ast::pick(r == 31, 0u64, 1u64 << r as u64);
}

const fn vbit(r: u32) u64 {
    return 1u64 << (32 + r) as u64;
}

const fn move_writes(x: u32) u64 {
    let rd = x & 31;
    let sp = rd == 31;
    if (x & 0x1F800000) == 0x12800000 || (x & 0x1F000000) == 0x0A000000 && (x >> 29 & 3) != 3 || (x & 0x1F800000) == 0x13000000 {
        return xbit(rd);
    }
    if (x & 0x1F800000) == 0x12000000 && (x >> 29 & 3) != 3 || (x & 0x1F000000) == 0x11000000 && (x >> 29 & 1) == 0 {
        return ast::pick(sp, NOT_MOVE, xbit(rd));
    }
    if (x & 0x1F000000) == 0x0B000000 && (x >> 29 & 1) == 0 {
        return ast::pick(sp && (x >> 21 & 1) == 1, NOT_MOVE, xbit(rd));
    }
    let v = (x >> 26 & 1) == 1;
    if (x & 0x3B000000) == 0x39000000 || (x & 0x3B200C00) == 0x38200800 || (x & 0x3B200C00) == 0x38000000 {
        let opc = x >> 22 & 3;
        if opc == 0 || v && opc == 2 || !v && opc == 2 && x >> 30 == 3 {
            return 0;
        }
        return ast::pick(v, vbit(rd), xbit(rd));
    }
    if (x & 0x3B800000) == 0x29000000 {
        if (x >> 22 & 1) == 0 {
            return 0;
        }
        let r2 = x >> 10 & 31;
        return ast::pick(v, vbit(rd) | vbit(r2), xbit(rd) | xbit(r2));
    }
    if (x & 0x7F3FFC00) == 0x1E260000 {
        return xbit(rd);
    }
    if (x & 0x7F3FFC00) == 0x1E270000 || (x & 0xFF3FFC00) == 0x1E204000 || (x & 0xBFE0FC00) == 0x0EA01C00 || (x & 0x9FF80400) == 0x0F000400 || (x & 0xBFE0FC00) == 0x0E000C00 {
        return vbit(rd);
    }
    return NOT_MOVE;
}

const fn cmp_reads(x: u32) u64 {
    let rn = xbit(x >> 5 & 31);
    let rm = xbit(x >> 16 & 31);
    let zd = (x & 31) == 31;
    if zd && (x & 0x1F000000) == 0x11000000 && (x >> 29 & 1) == 1 || zd && (x & 0x1F800000) == 0x12000000 && (x >> 29 & 3) == 3 {
        return rn;
    }
    if zd && (x & 0x1F000000) == 0x0B000000 && (x >> 29 & 1) == 1 || zd && (x & 0x1F000000) == 0x0A000000 && (x >> 29 & 3) == 3 {
        return rn | rm;
    }
    if (x & 0x3FE00410) == 0x3A400000 {
        return rn | ast::pick((x >> 11 & 1) == 0, rm, 0u64);
    }
    let vn = vbit(x >> 5 & 31);
    let vm = vbit(x >> 16 & 31);
    if (x & 0xFF20FC07) == 0x1E202000 {
        return vn | ast::pick((x >> 3 & 1) == 0, vm, 0u64);
    }
    if (x & 0xFF200C00) == 0x1E200400 {
        return vn | vm;
    }
    return NOT_MOVE;
}

pub(module) const fn invert_test(t: gc::BTest) gc::BTest {
    if t.kind == T_CC {
        return gc::BTest { kind: T_CC, cc: a::invert(t.cc), reg: 0 };
    }
    return gc::BTest { kind: (t.kind - 1 ^ 1) + 1, cc: t.cc, reg: t.reg };
}

extend Gen {
    fn late_away(self: &mut Self, late: &Vector<u32>, wr: u64) {
        for q in 0..late.len() {
            let x = late[q];
            let va = self.cr.va[x as usize];
            if va.home != H_FIXED || va.reg == NOREG || va.reg >= V0 || (wr & bit(va.reg)) == 0 {
                continue;
            }
            self.lwas.push(x);
            self.lva.push(va);
            self.lreg |= bit(va.reg);
            let free = XSCR & ~(self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy | self.llock);
            if free != 0 {
                let f = free.trailing_zeros() as u8;
                self.emit(a::mov_reg(true, f, va.reg));
                self.llock |= bit(f);
                self.cr.va.index_mut(x as usize).reg = f;
            } else {
                let off = self.cr.slot_alloc(8, 8);
                self.mem(a::M_X, false, va.reg, a::SP, off);
                let w = self.cr.va.index_mut(x as usize);
                w.reg = NOREG;
                w.home = H_SLOT;
                w.off = off as i32;
            }
        }
    }

    fn late_back(self: &mut Self) {
        for q in 0..self.lwas.len() {
            let x = self.lwas[q] as usize;
            if self.cr.va[x].home == H_SLOT {
                self.cr.free_slots.push(8u64 << 32 | (self.cr.va[x].off as u32) as u64);
            }
            *self.cr.va.index_mut(x) = self.lva[q];
        }
        self.lwas.truncate(0);
        self.lva.truncate(0);
        self.llock = 0;
        self.lreg = 0;
    }

    // Emit direct, indirect, and tail calls under AAPCS64 (Darwin/ELF) and
    // Super-C wide-return conventions: folds pure constant calls, marshals stack
    // and register arguments (respecting live argument cycles), emits `bl`/`blr`/`b`,
    // records IPRA call metadata, and unpacks scalar/HFA/aggregate return values.
    pub(module) fn call(self: &mut Self, i: u32, t: Inst) bool {
        let b = self.cr.b();
        let sig = t.b;
        let np = b.pool[sig as usize];
        let rt = b.pool[sig as usize + 2];
        if self.const_call(i, t) {
            return true;
        }
        if self.cr.tick[i as usize] != 0 {
            return gc::tick_call(self, i);
        }
        self.call_layout(t);
        self.cr.clob = self.call_clob(t);
        let tpl = if t.op == O_CALL {
            self.cr.intrinsic(t.a)
        } else {
            ""
        };
        let mut text = String::new();
        if !gc::call_expand(&mut self.cr, t, tpl, &mut text) {
            return false;
        }
        let sel = if tpl.len() != 0 && np == 3 {
            self.select_over(i, t, &text)
        } else {
            0u32
        };
        if sel != 0 {
            text = select_form(&text, sel);
        }
        let rreg = if sel != 0 {
            self.cr.lay.parts[self.cr.lay.locs[sel as usize].p0 as usize].reg as u32
        } else if self.cr.lay.ret.kind == ab::L_REG {
            self.cr.lay.parts[self.cr.lay.ret.p0 as usize].reg as u32
        } else {
            NONE
        };
        if tpl.len() != 0 {
            self.cr.clob = 0;
            let na = self.cr.lay.nargs();
            for q in 0..self.cr.lay.parts.len() {
                let pa = self.cr.lay.parts[q];
                if pa.v || q >= na {
                    self.cr.clob |= 1u64 << preg(pa) as u64;
                }
            }
            let tx = text.as_str();
            let mut j: usize = 0;
            while j < tx.len() {
                let st = j;
                while j < tx.len() {
                    let ch = tx.byte_at(j);
                    if !(ch >= b'a' && ch <= b'z' || ch >= b'0' && ch <= b'9') {
                        break;
                    }
                    j += 1;
                }
                if j > st {
                    let r = clobber_reg(tx.slice(st, j));
                    if r != NOREG {
                        self.cr.clob |= 1u64 << r as u64;
                    }
                } else {
                    j += 1;
                }
            }
        }
        let (rres, rmov, stepped, chained, to_mask) = gc::call_vrename(self, i, t, tpl, &mut text, true, rreg, valloc());
        let mut late = replace(&mut self.clate, Vector::<u32>::new());
        let mut keep = replace(&mut self.ckeep, Vector::<u32>::new());
        let mut crefmv = replace(&mut self.crefmv, Vector::<bool>::new());
        let resmv = gc::call_collect_keep(self, i, t, tpl.len(), true, &mut late, &mut keep, &mut crefmv);
        let mut args: u64 = bit(8) | bit(a::IP0 as u8) | bit(a::IP1 as u8);
        for k in 0..np {
            let loc = self.cr.lay.locs[k as usize];
            if loc.kind == ab::L_REG || loc.kind == ab::L_REF_REG {
                for q in 0..loc.n as u32 {
                    let pa = self.cr.lay.parts[(loc.p0 + q) as usize];
                    if !pa.v {
                        args |= bit(pa.reg);
                    }
                }
            }
        }
        let nops = np + ((rt & AGG) != 0) as u32;
        let mut target = NOREG;
        let mut tmov = NONE;
        if t.op == O_CALLIND {
            let x = self.cr.vx(t.a);
            let r = self.cr.va[x as usize].reg;
            let mut arg = false;
            for k in 0..nops {
                arg = arg || self.cr.vx(b.pool[(t.c + k) as usize]) == x;
            }
            let free = XSCR & ~(self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy);
            if r != NOREG && r < V0 && !arg && !self.cr.live_on(x) && self.cr.va[x as usize].home != H_FIXED && ((args & bit(
                r,
            )) == 0 || free != 0) {
                target = if (args & bit(r)) == 0 {
                    r
                } else {
                    free.trailing_zeros() as u8
                };
                if target != r {
                    tmov = self.code.len() as u32;
                    self.emit(a::mov_reg(true, target, r));
                    self.cr.set_owner(r, NONE);
                    self.cr.set_owner(target, x);
                    self.cr.va.index_mut(x as usize).reg = target;
                }
                keep.push(x);
            }
        }
        self.late_away(&late, args);
        let cr = if t.op == O_CALLIND {
            self.cr.va[self.cr.vx(t.a) as usize].reg
        } else {
            NOREG
        };
        if target == NOREG && cr != NOREG && cr < V0 && (self.llock & bit(cr)) != 0 {
            target = cr;
        }
        let back = !gc::sib_shape(self, i, t, false);
        self.spill_around_call(&keep, back);
        self.ckeep = keep;
        self.cr.lock |= self.llock | to_mask;
        let lk0 = self.cr.lock;
        let tm0 = self.cr.tmps;
        let mut paired = false;
        for k in 0..np {
            if paired {
                paired = false;
                continue;
            }
            let loc = self.cr.lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            let pt = b.pool[(sig + 3 + k) as usize];
            let agg = (pt & AGG) != 0;
            let vty = self.cr.vt(v);
            if loc.kind == ab::L_STACK {
                if agg {
                    let rp = self.tmp(false);
                    self.materialize(v, rp);
                    self.copy_mem(a::SP, loc.off, rp, 0, loc.size);
                } else if in_mem(vty) {
                    let (base, off) = self.mloc(v);
                    self.copy_mem(a::SP, loc.off, base, off, loc.size);
                } else {
                    let r = self.stack_arg_reg(v);
                    let nl = if k + 1 < np {
                        self.cr.lay.locs[k as usize + 1]
                    } else {
                        loc
                    };
                    let w = if k + 1 < np {
                        b.pool[(t.c + k + 1) as usize]
                    } else {
                        v
                    };
                    let both = r < V0 && type_bytes(vty, self.cr.ptr) == 8 && k + 1 < np && nl.kind == ab::L_STACK && (b.pool[(sig + 4 + k) as usize] & AGG) == 0 && !is_v(
                        self.cr.vt(w),
                    ) && !in_mem(self.cr.vt(w)) && type_bytes(self.cr.vt(w), self.cr.ptr) == 8;
                    if both && nl.off == loc.off + 8 && loc.off % 8 == 0 && loc.off < 504 {
                        let r2 = self.stack_arg_reg(w);
                        self.emit(a::ldstp(a::M_X, false, 2, r, r2, a::SP, loc.off as i32));
                        paired = true;
                    } else {
                        self.mem(mkind(vty, false), false, r, a::SP, loc.off);
                    }
                }
            } else if loc.kind == ab::L_REF_STACK {
                let r = self.tmp(false);
                self.ref_arg(v, agg, r);
                self.mem(a::M_X, false, r, a::SP, loc.off);
            }
            self.cr.lock = lk0;
            self.cr.tmps = tm0;
        }
        gc::call_reg_moves(self, i, t, tpl.len(), true, rmov, rres, resmv, 8, NOREG, &late, &crefmv);
        self.clate = late;
        self.crefmv = crefmv;
        gc::call_post_args(self, i, t, rmov, rres, resmv, 8, a::IP1 as u8);
        if t.op == O_CALLIND && target == NOREG {
            self.materialize(t.a, a::IP0 as u8);
            target = a::IP0 as u8;
        }
        self.late_back();
        if t.op == O_CALL {
            if tpl.len() != 0 {
                let mut rels = Vector::<asmr::InlRel>::new();
                let mut e = String::new();
                if !asmr::Asm::inline_a64(&text, self.apple, &mut self.code, &mut rels, &mut e) {
                    self.cr.err.format_into("intrinsic: {}", e.as_str());
                    return false;
                }
                assert(rels.len() == 0, "a64: an intrinsic's instructions name no symbol");
            } else if self.elf && self.cr.p().no_plt && self.cr.p().syms[b.syms[t.a as usize] as usize].ext {
                let os = self.cr.osym_of(t.a);
                self.reloc(a::R_GOT_PAGE21, os, 0);
                self.emit(a::adr(true, a::IP0 as u8, 0));
                self.reloc(a::R_GOT_PAGEOFF12, os, 0);
                self.emit(a::ldst_uimm(a::M_X, true, a::IP0 as u8, a::IP0 as u8, 0));
                if self.sibling(i, t) {
                    self.cr.tails.push(self.code.len() as u64 << 32 | NONE as u64);
                    self.emit(a::b(0));
                    return true;
                }
                if b.tail_call && gc::is_lir_tail_ret(b, b.blocks[self.cr.lv.def_blk[i as usize] as usize], i, t) {
                    return self.cr.refuse("tail call in '@tail_call' function cannot lower to a sibling jump");
                }
                self.record_call_rw(t);
                self.emit(a::blr(a::IP0));
            } else if self.sibling(i, t) {
                let os = self.cr.osym_of(t.a);
                self.cr.tails.push(self.code.len() as u64 << 32 | os as u64);
                self.emit(a::b(0));
                return true;
            } else {
                if b.tail_call && gc::is_lir_tail_ret(b, b.blocks[self.cr.lv.def_blk[i as usize] as usize], i, t) {
                    return self.cr.refuse("tail call in '@tail_call' function cannot lower to a sibling jump");
                }
                let os = self.cr.osym_of(t.a);
                if lv::dead_end(self.cr.p(), b, &self.cr.lv, i as usize, &mut self.cr.uses) {
                    let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
                    let p = self.cr.p();
                    let term_nr = i + 1 == bk.start + bk.len - 1 && b.insts[(i + 1) as usize].op == O_UNREACHABLE || is_noret_name(
                        p.spell(p.syms[b.syms[t.a as usize] as usize].name),
                    );
                    self.noret_rels.push(self.cr.rels.len() as u32 | ast::pick(term_nr, NORET_TERM, 0u32));
                }
                self.reloc(a::R_BRANCH26, os, 0);
                self.record_call_rw(t);
                self.emit(a::bl(0));
            }
        } else {
            if self.sibling(i, t) {
                let n = self.code.len();
                let blk = self.cr.lv.def_blk[i as usize] as usize;
                let ld = if target != a::IP0 as u8 && self.cr.blk_at[blk] != NONE {
                    self.target_load(target, self.cr.blk_at[blk] as usize, n)
                } else {
                    NONE
                };
                if ld != NONE {
                    self.code[ld as usize] = self.code[ld as usize] & ~0x1Fu32 | a::IP0;
                } else if tmov != NONE && !touches_r_or_x16(&self.code, tmov as usize + 1, n, target) {
                    self.code[tmov as usize] = self.code[tmov as usize] & ~0x1Fu32 | a::IP0;
                } else if target != a::IP0 as u8 {
                    self.emit(a::mov_reg(true, a::IP0 as u8, target));
                }
                self.cr.tails.push(self.code.len() as u64 << 32 | NONE as u64);
                self.emit(a::b(0));
                return true;
            }
            if b.tail_call && gc::is_lir_tail_ret(b, b.blocks[self.cr.lv.def_blk[i as usize] as usize], i, t) {
                return self.cr.refuse("indirect tail call in '@tail_call' function cannot lower to a sibling jump");
            }
            self.record_call_rw(t);
            self.emit(a::blr(target));
        }
        gc::call_result(self, i, t, true, rreg, rres, stepped, chained, a::IP1 as u8);
        if t.op == O_CALL && tpl.len() == 0 && stepped == NONE && !chained && (t.ty == T_I8 || t.ty == T_I16) {
            let rt = b.pool[t.b as usize + 2];
            let cs = b.syms[t.a as usize];
            let pk = self.cr.p();
            let sy = pk.syms[cs as usize];
            let my = pk.syms[self.self_sym as usize];
            let same_piece = if self.ipra_owner != null {
                // Safety: `cs` is a valid package symbol index within `ipra_owner` (`set_ipra` covers `pk.syms`).
                unsafe self.ipra_owner[cs as usize] == self.ipra_piece
            } else {
                sy.unit == my.unit && sy.own == my.own
            };
            if same_piece && self.cr.lay.ret.kind == ab::L_REG && (rt & AGG) == 0 && (rt & SIG_SEXT) == 0 && sy.def != NONE && !sy.ext && self.cr.va[i as usize].reg != NOREG {
                let cb = &pk.bodies[sy.def as usize];
                if !cb.naked {
                    let mut clean_ret = true;
                    for q in 0..cb.blocks.len() {
                        let cbk = cb.blocks[q];
                        if cbk.len >= 2 && cb.insts[(cbk.start + cbk.len - 1) as usize].op == O_RET {
                            let pt = cb.insts[(cbk.start + cbk.len - 2) as usize];
                            if pt.op == O_CALLIND {
                                clean_ret = false;
                                break;
                            }
                            if pt.op == O_CALL && cb.syms[pt.a as usize] != cs && cb.insts[(cbk.start + cbk.len - 1) as usize].a == cbk.start + cbk.len - 2 {
                                clean_ret = false;
                                break;
                            }
                        }
                    }
                    if clean_ret {
                        self.cr.va.index_mut(i as usize).clean = true;
                    }
                }
            }
        }
        return true;
    }

    fn record_call_rw(self: &mut Self, t: Inst) {
        let b = self.cr.b();
        let mut rd: u64 = 0x60070000u64 | ast::pick(self.cr.lay.ret.kind == ab::L_SRET, 1u64 << 8, 0u64);
        if self.cr.lay.unknown || (b.pool[t.b as usize + 1] & SIG_VARIADIC) != 0 {
            rd |= 0x1FFu64 | 0xFFu64 << 32;
        } else {
            for k in 0..self.cr.lay.locs.len() {
                let al = self.cr.lay.locs[k];
                if al.kind == ab::L_REG || al.kind == ab::L_REF_REG {
                    for q in 0..al.n as u32 {
                        let pa = self.cr.lay.parts[(al.p0 + q) as usize];
                        if pa.v {
                            if pa.reg < 32 {
                                rd |= 1u64 << (32 + pa.reg) as u64;
                            }
                        } else if pa.reg < 31 {
                            rd |= 1u64 << pa.reg as u64;
                        }
                    }
                }
            }
        }
        let clob = self.call_clob(t) & (0x3FFFFu64 | self.x18_bit() | 0xFFFF00FFu64 << 32);
        self.call_at.push(self.code.len() as u32);
        self.call_rd.push(rd);
        self.call_clob.push(clob);
    }

    fn sibling(self: &mut Self, i: u32, t: Inst) bool {
        if self.pm && !self.is_pm_call(t) {
            return false;
        }
        if !gc::sib_shape(self, i, t, false) {
            return false;
        }
        if self.pm && (self.pm_clob() & XSCR_RARE) != 0 {
            return false;
        }
        self.cr.tail_ret = i + 1;
        return true;
    }

    fn select_over(self: &mut Self, i: u32, t: Inst, tx: str) u32 {
        if !tx.starts_with("bsl ") || tx.find("\n") >= 0 {
            return 0;
        }
        let b = self.cr.b();
        let mut xs = Vector::<u32>::with_capacity(3);
        for k in 0usize..3 {
            let v = b.pool[t.c as usize + k];
            if (v & VFLAG) != 0 || !self.cr.lay.whole_vreg(self.cr.lay.locs[k], self.cr.vt(v)) {
                return 0;
            }
            xs.push(self.cr.vx(v));
        }
        if xs[0] == xs[1] || xs[0] == xs[2] || xs[1] == xs[2] {
            return 0;
        }
        let px = self.step_param(i);
        let pr = if px != NONE {
            self.cr.va[px as usize].reg
        } else {
            NOREG
        };
        let mut best: u32 = 0;
        let mut top: u32 = 0;
        for k in 0u32..3 {
            let x = xs[k as usize];
            let vr = self.cr.va[x as usize].reg;
            let sc = if vr == NOREG || vr < V0 {
                0u32
            } else if x == px {
                5
            } else if !self.cr.dies(x) {
                0
            } else if vr == pr {
                4
            } else {
                3 - k
            };
            if sc > top {
                top = sc;
                best = k;
            }
        }
        return best;
    }

    pub(module) fn chain_home(self: &mut Self, i: u32) u32 {
        return gc::chain_home_param(self, i, true, false);
    }

    fn stack_arg_reg(self: &mut Self, v: Value) u8 {
        let r = self.cr.va[self.cr.vx(v) as usize].reg;
        if r != NOREG {
            self.cr.lock |= bit(r);
            return r;
        }
        let mut k: u64 = 0;
        if !is_v(self.cr.vt(v)) && self.cr.const_of(v, &mut k) && k == 0 {
            return a::ZR as u8;
        }
        let rt = self.tmp(is_v(self.cr.vt(v)));
        self.materialize(v, rt);
        return rt;
    }

    pub(module) fn ref_arg(self: &mut Self, v: Value, agg: bool, r: u8) {
        if agg {
            self.materialize(v, r);
            return;
        }
        let x = self.cr.vx(v);
        if self.cr.lends_home(x, v, self.cr.cur, &self.cr.slot_off) {
            self.add_off(r, a::SP, self.cr.va[x as usize].off);
            return;
        }
        let sz = type_bytes(self.cr.vt(v), self.cr.ptr);
        let (base, off) = self.mloc(v);
        let c = self.cr.slot_alloc(sz, 16);
        self.copy_mem(a::SP, c, base, off, sz);
        self.add_off(r, a::SP, c);
    }

    pub(module) fn rt_call(self: &mut Self, i: u32, name: str, vs: []Value, rty: u8) bool {
        let _ = i;
        let _ = rty;
        self.rt_args(vs);
        let os = self.cr.obj().sym(name);
        self.reloc(a::R_BRANCH26, os, 0);
        self.emit(a::bl(0));
        return true;
    }

    pub(module) fn rt_args(self: &mut Self, vs: []Value) {
        let rs: [u8; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
        gc::rt_args(self, vs, rs[0..vs.len()], true);
    }

    pub(module) fn rt_call128(self: &mut Self, i: u32, name: str, x: Value, y: Value) bool {
        gc::spill_for_call(self);
        return gc::rt_call128(self, i, name, x, y, a64_gp_arg, 0, 1, true);
    }

    pub(module) const fn val_clean(self: &Self, v: Value, r: u32, bits: u32) bool {
        if r == a::ZR || (v & VFLAG) != 0 {
            return true;
        }
        let mut k: u64 = 0;
        if self.cr.const_of(v, &mut k) {
            return (k & ~mask_of(bits)) == 0;
        }
        let x = self.cr.vx(v) as usize;
        if self.cr.is_clean_z(v, false) && type_bits(self.cr.vt(v), self.cr.ptr) <= bits {
            return true;
        }
        return self.cr.va[x].clean && !self.cr.narrow(v) && type_bits(self.cr.vt(v), self.cr.ptr) <= bits;
    }

    pub(module) fn cond_test(self: &mut Self, cx: u32, v: Value) gc::BTest {
        let zt = self.zero_test(v);
        if zt.kind != T_CC {
            return zt;
        }
        let fc = self.folded_cmp(v);
        if fc != NONE {
            return gc::BTest { kind: T_CC, cc: fc, reg: 0 };
        }
        if self.cr.pend.inst == cx && self.cr.pend.inst != NONE {
            return gc::BTest { kind: T_CC, cc: self.cr.pend.cc, reg: 0 };
        }
        if self.cr.btest_x == cx && self.flags_kept(self.btest_at, self.btest_w) {
            return gc::BTest { kind: T_CC, cc: self.cr.btest_cc, reg: 0 };
        }
        let nx = self.not_bool_src(v);
        if nx != VNONE {
            let nxx = self.cr.vx(nx);
            if self.cr.pend.inst == nxx && self.cr.pend.inst != NONE {
                return gc::BTest { kind: T_CC, cc: a::invert(self.cr.pend.cc), reg: 0 };
            }
            if self.cr.btest_x == nxx && self.flags_kept(self.btest_at, self.btest_w) {
                return gc::BTest { kind: T_CC, cc: a::invert(self.cr.btest_cc), reg: 0 };
            }
        }
        let r = self.reg(self.cr.narrow_src(v)) as u32;
        if self.cr.va[cx as usize].clean && !self.cr.narrow(v) || self.track_ok() && r < 31 && self.tr.zbits[r as usize] != 0 && self.tr.zbits[r as usize] <= 8 || self.cr.arrived_ext(
            v,
            false,
        ) || self.cr.is_clean_z(v, false) {
            return gc::BTest { kind: T_CBNZ, cc: 0, reg: r };
        }
        if self.is_bool_val(v, ZO_DEPTH) {
            return gc::BTest { kind: T_TBNZ, cc: 0, reg: r };
        }
        self.emit(a::logic_imm(false, 3, a::ZR, r, a::logical_imm(0xFF, false)));
        return gc::BTest { kind: T_CC, cc: a::NE, reg: 0 };
    }

    fn zero_test(self: &mut Self, v: Value) gc::BTest {
        let none = gc::BTest { kind: T_CC, cc: 0, reg: 0 };
        if (v & (VPARAM | VFLAG)) != 0 || !self.cr.lv.pfold[v as usize] {
            return none;
        }
        let t = self.cr.b().insts[v as usize];
        let small_fn = self.cr.b().insts.len() < 3000;
        if t.op == O_AND && self.cr.lv.conj[v as usize] == 0 {
            if !small_fn || (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] {
                return none;
            }
            let bits = type_bits(t.ty, self.cr.ptr);
            let mut m: u64 = 0;
            if self.cr.const_of(t.b, &mut m) {
                m &= mask_of(bits);
                if m != 0 && (m & m - 1) == 0 {
                    let ra = self.reg(t.a) as u32;
                    return gc::BTest { kind: T_TBNZ, cc: m.trailing_zeros() as u32, reg: ra };
                }
            }
            return none;
        }
        let mut k: u64 = 1;
        if t.op != O_ICMP || !self.cr.const_of(t.b, &mut k) {
            return none;
        }
        let bits = type_bits(self.cr.vt(t.a), self.cr.ptr);
        if k == 1 && (t.aux == C_EQ || t.aux == C_NE) && (self.is_bool_val(t.a, ZO_DEPTH) || lv::ones_of(
            self.cr.b(),
            t.a,
            bits,
            4,
        ) <= 1) {
            let eq = t.aux == C_EQ;
            let ns = self.cr.narrow_src(t.a);
            let r = self.reg(ns) as u32;
            let clean = bits >= 32 || self.val_clean(t.a, r, bits) || self.track_ok() && r < 31 && self.tr.zbits[r as usize] != 0 && self.tr.zbits[r as usize] <= bits || self.cr.arrived_ext(
                t.a,
                false,
            );
            if clean {
                let kz = ast::pick(eq, T_CBNZ, T_CBZ);
                let w: u32 = ast::pick(bits == 64, 64, 32);
                return gc::BTest { kind: kz, cc: w, reg: r };
            }
            if small_fn {
                let kt = ast::pick(eq, T_TBNZ, T_TBZ);
                return gc::BTest { kind: kt, cc: 0, reg: r };
            }
            return none;
        }
        if k != 0 {
            return none;
        }
        if t.aux == C_SLT || t.aux == C_SGE {
            if small_fn && ((t.a & (VPARAM | VFLAG)) != 0 || !self.cr.lv.pfold[t.a as usize]) && (bits == 8 || bits == 16 || bits == 32 || bits == 64) {
                let ra = self.reg(t.a) as u32;
                let kt = ast::pick(t.aux == C_SLT, T_TBNZ, T_TBZ);
                return gc::BTest { kind: kt, cc: bits - 1, reg: ra };
            }
            return none;
        }
        if t.aux != C_EQ && t.aux != C_NE {
            return none;
        }
        let eq = t.aux == C_EQ;
        if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op != O_TRUNC {
            let n = self.cr.b().insts[t.a as usize];
            if n.op != O_AND || !small_fn {
                return none;
            }
            let mut m: u64 = 0;
            if !self.cr.const_of(n.b, &mut m) {
                return none;
            }
            m &= mask_of(bits);
            if m == 0 || (m & m - 1) != 0 {
                return none;
            }
            let ra = self.reg(n.a) as u32;
            let kt = ast::pick(eq, T_TBZ, T_TBNZ);
            return gc::BTest { kind: kt, cc: m.trailing_zeros() as u32, reg: ra };
        }
        if bits < 32 {
            let ns = self.cr.narrow_src(t.a);
            let r0 = self.reg(ns);
            let clean = self.val_clean(t.a, r0, bits) || self.track_ok() && r0 < 31 && self.tr.zbits[r0 as usize] != 0 && self.tr.zbits[r0 as usize] <= bits || self.cr.arrived_ext(
                t.a,
                false,
            );
            if clean {
                return gc::BTest { kind: ast::pick(eq, T_CBZ, T_CBNZ), cc: 32, reg: r0 };
            }
            if small_fn && bits == 8 && (self.is_bool_val(t.a, ZO_DEPTH) || lv::ones_of(self.cr.b(), t.a, 8, 4) <= 1) {
                return gc::BTest { kind: ast::pick(eq, T_TBZ, T_TBNZ), cc: 0, reg: r0 };
            }
            let r = self.ext(t.a, false, bits);
            return gc::BTest { kind: ast::pick(eq, T_CBZ, T_CBNZ), cc: 32, reg: r };
        }
        let r = self.reg(t.a);
        let kz = ast::pick(eq, T_CBZ, T_CBNZ);
        let w: u32 = ast::pick(bits == 64, 64, 32);
        return gc::BTest { kind: kz, cc: w, reg: r };
    }

    pub(module) fn cbranch(self: &mut Self, test: gc::BTest, k: u32) {
        self.cr.join_note(k);
        if test.kind == T_CC {
            self.adjoin();
        }
        if test.kind == T_CBZ && k as usize < self.zin.len() && self.cr.lv.npred[k as usize] == 1 && self.cr.b().blocks[k as usize].param_len == 0 {
            self.zin[k as usize] = test.reg + 1 + ast::pick(test.cc == 64, 256u32, 0);
        }
        if self.far {
            let w = self.code.len() as u32;
            self.emit_test(invert_test(test));
            self.cr.fix.push(self.code.len() as u64 << 32 | k as u64);
            self.emit(a::b(0));
            self.here(w);
            return;
        }
        self.cr.fix.push(self.code.len() as u64 << 32 | k as u64);
        self.emit_test(test);
    }

    pub(module) const fn adjoin(self: &mut Self) {
        let n = self.code.len() as u32;
        let mut s = n;
        let mut wr: u64 = 0;
        let mut found = false;
        while s > self.cr.ist && n - s <= ADJOIN_SPAN {
            s -= 1;
            let m = move_writes(self.code[s as usize]);
            if m == NOT_MOVE {
                found = true;
                break;
            }
            wr |= m;
        }
        if !found || s + 1 == n || self.landed != NONE && self.landed > s && self.landed <= n {
            return;
        }
        let rd = cmp_reads(self.code[s as usize]);
        let nr = self.cr.rels.len();
        let nf = self.cr.fix.len();
        if rd == NOT_MOVE || (rd & wr) != 0 || nr != 0 && self.cr.rels[nr - 1].at > s || nf != 0 && (self.cr.fix[nf - 1] >> 32) as u32 > s {
            return;
        }
        let w = self.code[s as usize];
        for q in s..n - 1 {
            self.code[q as usize] = self.code[q as usize + 1];
        }
        self.code[n as usize - 1] = w;
        if self.btest_at == s {
            self.btest_at = n - 1;
        }
    }

    pub(module) fn emit_test(self: &mut Self, test: gc::BTest) {
        if test.kind == T_CC {
            self.emit(a::bcond(test.cc, 0));
        } else if test.kind == T_TBZ || test.kind == T_TBNZ {
            self.emit(a::tbz(test.kind == T_TBNZ, test.reg, test.cc, 0));
        } else {
            self.emit(a::cbz(test.cc == 64, test.kind == T_CBNZ, test.reg, 0));
        }
    }

    pub(module) const fn here(self: &mut Self, w: u32) {
        let off = ((self.code.len() as u32 - w) * 4) as i32;
        self.code[w as usize] = a::repatch(self.code[w as usize], off);
        self.landed = self.code.len() as u32;
        self.reset_track();
    }

    fn switch_index(self: &mut Self, r: u32, bits: u32, min: u64, span: u32) {
        let sf = bits == 64;
        if min == 0 {
            self.emit(a::mov_reg(sf, a::IP1, r));
        } else if min < 4096 {
            self.emit(a::sub_imm(sf, a::IP1, r, min as u32));
        } else {
            self.mov_imm(a::IP1 as u8, min, sf);
            self.emit(a::addsub_reg(sf, 1, false, a::IP1, r, a::IP1, 0, 0));
        }
        if bits < 32 && min != 0 && min + span as u64 > 1u64 << bits as u64 {
            self.emit(a::logic_imm(false, 0, a::IP1, a::IP1, bits - 1));
        }
    }

    fn to_default(self: &mut Self, word: u32, test: gc::BTest, d: u32, stubs: &mut Vector<u32>) {
        if self.cr.moves_needed(d) {
            stubs.push(self.code.len() as u32);
            self.emit(word);
        } else {
            self.cbranch(test, self.cr.b().edge_target(d));
        }
    }

    pub(module) fn lookup(self: &mut Self, t: Inst, r: u32, bits: u32) bool {
        let b = self.cr.b();
        let mut lk = sws::Lookup::new();
        if !sws::switch_lookup(b, t, bits, self.cr.ptr, false, &mut lk) || self.cr.seg_enters(b.switch_edge(t, 0)) {
            return false;
        }
        let d = b.switch_edge(t, t.aux);
        let to = b.edge_target(b.switch_edge(t, 0));
        let direct = lk.min == 0 && b.blocks[to as usize].param_len == 1;
        let ix = if direct {
            r
        } else {
            self.switch_index(r, bits, lk.min, lk.span);
            a::IP1
        };
        let ext: u32 = ast::pick(bits == 64 || !direct, 3, 2);
        let mut stubs = Vector::<u32>::new();
        if !sws::default_unreachable(b, t) {
            self.emit(a::cmp_imm(bits == 64, ix, lk.span - 1));
            self.to_default(a::bcond(a::HI, 0), gc::BTest { kind: T_CC, cc: a::HI, reg: 0 }, d, &mut stubs);
        }
        if lk.holes != 0 {
            self.mov_imm(a::IP0 as u8, lk.holes, true);
            self.emit(a::dp2(true, a::DP2_LSRV, a::IP0, a::IP0, ix));
            self.to_default(a::tbz(true, a::IP0, 0, 0), gc::BTest { kind: T_TBNZ, cc: 0, reg: a::IP0 }, d, &mut stubs);
        }
        let k = gc::table_sym(&mut self.cr, &lk);
        self.reloc(a::R_PAGE21, k, 0);
        self.emit(a::adr(true, a::IP0, 0));
        self.reloc(a::R_PAGEOFF12, k, 0);
        self.emit(a::add_imm(true, a::IP0, a::IP0, 0));
        let tb = b.blocks[to as usize];
        let ni = b.insts.len() as u32;
        let mut cur: u32 = 0;
        for q in 0..tb.param_len as u32 {
            let px = ni + tb.param_start + q;
            place::param_home(self, px);
            let ty = self.cr.xty(px);
            let e = type_bytes(ty, self.cr.ptr);
            let pva = self.cr.pva(px);
            let off = lk.off[q as usize];
            if off != cur {
                self.add_off(a::IP0 as u8, a::IP0, off - cur);
                cur = off;
            }
            if pva.home == H_FIXED {
                let rt = if pva.reg >= V0 {
                    (pva.reg - V0) as u32
                } else {
                    pva.reg as u32
                };
                self.emit(a::ldst_ext(mkind(ty, true), true, rt, a::IP0, ix, true, ext));
            } else {
                let m = a::M_VB + e.trailing_zeros() as u32;
                self.emit(a::ldst_ext(m, true, 30, a::IP0, ix, true, ext));
                self.mem(m, false, V0 + 30, a::SP as u8, pva.off);
            }
        }
        gc::lookup_end(self, to, d, &stubs);
        return true;
    }

    pub(module) fn jump_table(self: &mut Self, t: Inst, r: u32, bits: u32) bool {
        let b = self.cr.b();
        let d = b.switch_edge(t, t.aux);
        let mut es = Vector::<u32>::new();
        let (ok, min, span, cover) = gc::jump_table_plan(b, t, bits, &mut es);
        if !ok {
            return false;
        }
        let ix = if min == 0 {
            r
        } else {
            self.switch_index(r, bits, min, span);
            a::IP1
        };
        let mut ds = Vector::<u32>::new();
        if cover == 0 {
            self.emit(a::cmp_imm(bits == 64, ix, span - 1));
            self.to_default(a::bcond(a::HI, 0), gc::BTest { kind: T_CC, cc: a::HI, reg: 0 }, d, &mut ds);
        }
        if !self.wide_jt && !self.far && span >= 16 && span <= 256 && b.insts.len() <= 240 {
            let mut zs = Vector::<u8>::new();
            zs.resize_default(span as usize);
            let tk = self.cr.rodata_sym("__sc_tab.", &zs, 0);
            let ro_off = self.cr.obj().syms[tk as usize].off as u32;
            let ext: u32 = ast::pick(bits == 64, 3, 2);
            self.reloc(a::R_PAGE21, tk, 0);
            self.emit(a::adr(true, a::IP0, 0));
            self.reloc(a::R_PAGEOFF12, tk, 0);
            self.emit(a::add_imm(true, a::IP0, a::IP0, 0));
            self.emit(a::ldst_ext(a::M_B, true, a::IP1, a::IP0, ix, false, ext));
            let adr_w = self.code.len() as u32;
            self.emit(a::adr(false, a::IP0, 0));
            self.emit(a::addsub_ext(true, 0, false, a::IP0, a::IP0, a::IP1, 2, 2));
            self.emit(0xD61F0000u32 | a::IP0 << 5);
            let ent_start = self.cjt_ent.len() as u32;
            self.cjt_hdr.push(adr_w as u64 << 32 | ro_off as u64);
            self.cjt_meta.push(ent_start as u64 << 32 | span as u64);
            let mut cs_edges = Vector::<u32>::new();
            let mut cs_xs = Vector::<u64>::new();
            let mut dx = Vector::<u32>::new();
            for x in 0..span {
                let e = es[x as usize];
                if !self.cr.moves_needed(e) {
                    self.cr.join_note(b.edge_target(e));
                    self.cjt_ent.push(b.edge_target(e));
                } else if e == d {
                    dx.push(x);
                    self.cjt_ent.push(0);
                } else {
                    let mut idx = cs_edges.len();
                    for k in 0..cs_edges.len() {
                        if cs_edges[k] == e {
                            idx = k;
                            break;
                        }
                    }
                    if idx == cs_edges.len() {
                        cs_edges.push(e);
                    }
                    cs_xs.push(x as u64 << 32 | idx as u64);
                    self.cjt_ent.push(0);
                }
            }
            let total = cs_edges.len() + ast::pick(ds.len() + dx.len() != 0, 1usize, 0);
            let mut done: usize = 0;
            if ds.len() + dx.len() != 0 {
                let at = self.code.len() as u32;
                self.landed = at;
                self.reset_track();
                for q in 0..ds.len() {
                    self.here(ds[q]);
                }
                for q in 0..dx.len() {
                    self.cjt_ent[(ent_start + dx[q]) as usize] = CJT_CODE | at;
                }
                done += 1;
                gc::edge_jump(self, d, done < total);
            }
            for k in 0..cs_edges.len() {
                let at = self.code.len() as u32;
                self.landed = at;
                self.reset_track();
                for q in 0..cs_xs.len() {
                    if (cs_xs[q] & 0xFFFFFFFF) as usize == k {
                        let x = (cs_xs[q] >> 32) as u32;
                        self.cjt_ent[(ent_start + x) as usize] = CJT_CODE | at;
                    }
                }
                done += 1;
                gc::edge_jump(self, cs_edges[k], done < total);
            }
            return true;
        }
        self.emit(a::adr(false, a::IP0, 12));
        self.emit(a::addsub_ext(true, 0, false, a::IP0, a::IP0, ix, 2 | (bits == 64) as u32, 2));
        self.emit(0xD61F0000u32 | a::IP0 << 5);
        let mut cs = Vector::<u64>::new();
        for x in 0..span {
            let e = es[x as usize];
            let w = self.code.len() as u32;
            if !self.cr.moves_needed(e) {
                self.cr.join_note(b.edge_target(e));
                self.cr.fix.push(w as u64 << 32 | b.edge_target(e) as u64);
            } else if e == d {
                ds.push(w);
            } else {
                cs.push(w as u64 << 32 | e as u64);
            }
            self.emit(a::b(0));
        }
        let total = cs.len() + ast::pick(ds.len() != 0, 1usize, 0);
        let mut done: usize = 0;
        if ds.len() != 0 {
            for q in 0..ds.len() {
                self.here(ds[q]);
            }
            done += 1;
            gc::edge_jump(self, d, done < total);
        }
        for q in 0..cs.len() {
            self.here((cs[q] >> 32) as u32);
            let e = cs[q] as u32;
            done += 1;
            gc::edge_jump(self, e, done < total);
        }
        return true;
    }

    pub(module) fn early_moves(self: &Self, test: gc::BTest, e: u32, o: u32) bool {
        if !self.keeps_test(test, e) {
            return false;
        }
        let b = self.cr.b();
        let tb = b.blocks[b.edge_target(e) as usize];
        let ni = b.insts.len() as u32;
        for q in 0..b.edge_nargs(e) {
            let px = ni + tb.param_start + q;
            let ax = self.cr.vx(b.edge_arg(e, q));
            let pva = self.cr.pva(px);
            if ax == px && !self.cr.seg_moved(px) || ax != px && pva.home == H_FIXED && self.cr.va[ax as usize].reg == pva.reg {
                continue;
            }
            if !self.cr.home_dead_on(o, px) {
                return false;
            }
        }
        return self.cr.args_apart(e, o, a::SP as u8, self.arg_base() as u8);
    }

    pub(module) const fn keeps_test(self: &Self, test: gc::BTest, e: u32) bool {
        if self.cr.seg_enters(e) {
            return false;
        }
        let b = self.cr.b();
        let tb = b.blocks[b.edge_target(e) as usize];
        let ni = b.insts.len() as u32;
        for q in 0..b.edge_nargs(e) {
            let px = ni + tb.param_start + q;
            let pva = self.cr.pva(px);
            let ax = self.cr.vx(b.edge_arg(e, q));
            if ax == px && !self.cr.seg_moved(px) || ax != px && pva.home == H_FIXED && self.cr.va[ax as usize].reg == pva.reg {
                continue;
            }
            if pva.home != H_FIXED || test.kind != T_CC && pva.reg as u32 == test.reg {
                return false;
            }
        }
        return true;
    }

    pub(module) fn early_ok(self: &Self, test: gc::BTest, e: u32, o: u32) bool {
        if self.early_moves(test, e, o) {
            return true;
        }
        if !self.keeps_test(test, e) {
            return false;
        }
        return self.homes_free(e, o, false);
    }

    const fn homes_free(self: &Self, e: u32, o: u32, within: bool) bool {
        return self.cr.homes_free(e, o, within, a::SP as u8, self.arg_base() as u8);
    }

    pub(module) fn moves_before(self: &mut Self, test: gc::BTest, e: u32) {
        let saved = self.cr.lock;
        if test.kind != T_CC {
            self.cr.lock |= bit(test.reg as u8);
        }
        self.edge_moves(e);
        self.cr.lock = saved;
    }

    pub(module) fn branch_over(self: &mut Self, test: gc::BTest, k: u32, e: u32) {
        let w = self.code.len() as u32;
        let nf = self.cr.fix.len();
        self.cbranch(test, k);
        self.edge_moves(e);
        let te = self.cr.b().edge_target(e);
        let q = self.cr.pos as usize + 1;
        let k_next = q < self.cr.lv.order.len() && self.cr.lv.order[q] == k && !self.cr.crosses(k);
        if k_next && !self.far && self.code.len() as u32 == w + 1 {
            let _ = self.code.pop();
            self.cr.fix.truncate(nf);
            self.cbranch(invert_test(test), te);
            self.goto(k, false);
        } else {
            self.goto(te, false);
        }
    }

    pub(module) const fn dit_on(self: &Self) bool {
        let b = self.cr.b();
        return self.cr.p().dit != tgt::DIT_NONE && b.ct && !b.naked;
    }

    fn dit_supported(self: &mut Self) u32 {
        if self.cr.p().dit != tgt::DIT_HWCAP {
            return NONE;
        }
        let os = self.cr.obj().sym("__sc_dit");
        self.reloc(a::R_GOT_PAGE21, os, 0);
        self.emit(a::adr(true, a::IP0, 0));
        self.reloc(a::R_GOT_PAGEOFF12, os, 0);
        self.emit(a::ldst_uimm(a::M_X, true, a::IP0, a::IP0, 0));
        self.emit(a::ldst_uimm(a::M_B, true, a::IP0, a::IP0, 0));
        self.emit(0);
        return self.code.len() as u32 - 1;
    }

    const fn dit_patch(self: &mut Self, at: u32) {
        if at != NONE {
            self.code[at as usize] = a::cbz(false, false, a::IP0, 4 * (self.code.len() as u32 - at) as i32);
        }
    }

    fn guard(self: &mut Self, r: u8) {
        let os = self.cr.obj().sym("__stack_chk_guard");
        self.reloc(a::R_GOT_PAGE21, os, 0);
        self.emit(a::adr(true, r, 0));
        self.reloc(a::R_GOT_PAGEOFF12, os, 0);
        self.emit(a::ldst_uimm(a::M_X, true, r, r, 0));
        self.emit(a::ldst_uimm(a::M_X, true, r, r, 0));
    }

    pub(module) fn panic_text(self: &mut Self, text: str) {
        let th = self.panic_thunk(text);
        self.noret_rels.push(self.cr.rels.len() as u32 | NORET_TERM);
        self.reloc(a::R_BRANCH26, th, 0);
        self.emit(a::bl(0));
    }

    fn const_call(self: &mut Self, i: u32, t: Inst) bool {
        let p = self.cr.p();
        let mut key = String::new();
        if !place::const_call_key(&mut self.cr, i, t, 8, self.elf && p.pic, &mut key) {
            return false;
        }
        let th = self.const_thunk(t, &key);
        self.call_layout(t);
        let clob = self.call_clob(t);
        if clob != ~0u64 {
            self.cr.clob = clob;
            let none = Vector::<u32>::new();
            self.spill_around_call(&none, true);
        } else {
            gc::spill_for_call(self);
        }
        let b = self.cr.b();
        let csym = b.syms[t.a as usize];
        let known_nr = is_noret_name(p.spell(p.syms[csym as usize].name));
        if lv::dead_end(p, b, &self.cr.lv, i as usize, &mut self.cr.uses) || known_nr {
            let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
            let term_nr = known_nr || i + 1 == bk.start + bk.len - 1 && b.insts[(i + 1) as usize].op == O_UNREACHABLE;
            self.noret_rels.push(self.cr.rels.len() as u32 | ast::pick(term_nr, NORET_TERM, 0u32));
        } else {
            let np = self.cr.b().pool[t.b as usize];
            let argm = if np == 0 {
                0u64
            } else {
                (1u64 << np as u64) - 1
            };
            self.const_rels.push(self.cr.rels.len() as u64 << 32 | csym as u64);
            self.const_argm.push(argm);
        }
        self.reloc(a::R_BRANCH26, th, 0);
        self.emit(a::bl(0));
        return true;
    }

    fn const_thunk(self: &mut Self, t: Inst, nm: &String) u32 {
        let have = self.cr.obj().sym(nm.as_str());
        if self.cr.obj().syms[have as usize].sec != ob::NOSEC {
            return have;
        }
        let b = self.cr.b();
        let np = b.pool[t.b as usize];
        let callee = self.cr.osym_of(t.a);
        let mut ws = Vector::<u32>::new();
        let mut rl = Vector::<CRel>::new();
        for k in 0..np {
            let pt = b.pool[(t.b + 3 + k) as usize] as u8;
            let v = b.pool[(t.c + k) as usize];
            let mut u: u64 = 0;
            if self.cr.const_of(v, &mut u) {
                let x = u & mask_of(type_bits(pt, 8));
                ws.push(a::movw(true, 2, k, (x & 0xFFFF) as u32, 0));
                for h in 1..4u32 {
                    let part = x >> (16 * h) as u64 & 0xFFFF;
                    if part != 0 {
                        ws.push(a::movw(true, 3, k, part as u32, h));
                    }
                }
                continue;
            }
            let st = b.insts[v as usize];
            let os = self.cr.osym_of(st.a);
            let add = (st.b as i32) as i64;
            if !self.elf && (add < -0x800000 || add > 0x7FFFFF) {
                rl.push(CRel { at: ws.len() as u32, kind: a::R_PAGE21, sym: os, addend: 0 });
                ws.push(a::adr(true, k as u8, 0));
                rl.push(CRel { at: ws.len() as u32, kind: a::R_PAGEOFF12, sym: os, addend: 0 });
                ws.push(a::add_imm(true, k as u8, k as u8, 0));
                let x = add as u64;
                ws.push(a::movw(true, 2, a::IP1, (x & 0xFFFF) as u32, 0));
                for h in 1..4u32 {
                    let part = x >> (16 * h) as u64 & 0xFFFF;
                    if part != 0 {
                        ws.push(a::movw(true, 3, a::IP1, part as u32, h));
                    }
                }
                ws.push(a::addsub_ext(true, 0, false, k, k, a::IP1, 3, 0));
            } else {
                rl.push(CRel { at: ws.len() as u32, kind: a::R_PAGE21, sym: os, addend: add });
                ws.push(a::adr(true, k as u8, 0));
                rl.push(CRel { at: ws.len() as u32, kind: a::R_PAGEOFF12, sym: os, addend: add });
                ws.push(a::add_imm(true, k as u8, k as u8, 0));
            }
        }
        rl.push(CRel { at: ws.len() as u32, kind: a::R_BRANCH26, sym: callee, addend: 0 });
        ws.push(a::b(0));
        let sec = self.cr.cold_sec(self.cold_text());
        let o = self.cr.obj();
        let size = 4 * ws.len() as u32;
        let at = o.define(have, sec, 2, size, ob::SF_FUNC);
        o.put_words(sec, &ws);
        for q in 0..rl.len() {
            o.reloc(sec, rl[q].kind, at as u32 + 4 * rl[q].at, rl[q].sym, rl[q].addend);
        }
        if self.elf {
            let none = Vector::<u32>::new();
            leaf_rules(o, have, size, &none, &none, 0, 0);
        } else {
            o.frames.push(ob::OFrame { sym: have, size: size, cfi_at: 0, cfi_len: 0, compact: 0x02000000, off: 0 });
        }
        return have;
    }

    /// Emit shared safepoint tick thunks (`__sc_tk.*`) into the object defining `__sc_preempt_check`.
    pub(package) fn tick_thunks(self: &mut Self) {
        let elf = self.elf;
        let cold = self.cold_text();
        gc::tick_thunks(self.cr.obj(), elf, cold, tick_thunk);
    }

    fn panic_thunk(self: &mut Self, text: str) u32 {
        let os = self.cr.cstr(text);
        let weak_comdat = (self.cr.p().split & ob::SPLIT_FUNCS) != 0;
        let nm = if weak_comdat {
            place::panic_thunk_name("__sc_pk.", text)
        } else {
            format("__sc_pk.{}", os)
        };
        let cold = self.cold_text();
        let k = self.cr.obj().sym(&nm);
        if self.cr.obj().syms[k as usize].sec != ob::NOSEC {
            return k;
        }
        let sec = self.cr.cold_sec(cold);
        let o = self.cr.obj();
        let sflags = if weak_comdat {
            ob::SF_FUNC | ob::SF_GLOBAL | ob::SF_HIDDEN | ob::SF_WEAK
        } else {
            ob::SF_FUNC
        };
        let at = o.define(k, sec, 2, 12, sflags);
        let ps = o.sym("__sc_panic");
        let ws: [u32; 3] = [a::adr(true, 0, 0), a::add_imm(true, 0, 0, 0), a::b(0)];
        o.put_words(sec, ws);
        o.reloc(sec, a::R_PAGE21, at as u32, os, 0);
        o.reloc(sec, a::R_PAGEOFF12, at as u32 + 4, os, 0);
        o.reloc(sec, a::R_BRANCH26, at as u32 + 8, ps, 0);
        if self.elf {
            let none = Vector::<u32>::new();
            leaf_rules(o, k, 12, &none, &none, 0, 0);
        } else {
            o.frames.push(ob::OFrame { sym: k, size: 12, cfi_at: 0, cfi_len: 0, compact: 0x02000000, off: 0 });
        }
        return k;
    }

    fn level_entry(self: &mut Self, o: &mut ob::Obj, sec: u8, nm: str, fl: u8, base: u32) {
        let p = self.cr.p();
        let use_disp = self.disp_os.len() != 0;
        let lv = if use_disp {
            self.disp_lo
        } else {
            o.sym("__sc_simd_lv")
        };
        let direct = use_disp && self.disp_direct;
        let mut w = Vector::<u32>::new();
        let mut rl = Vector::<CRel>::new();
        if self.elf && p.pic && !direct {
            rl.push(CRel { at: 0, kind: a::R_GOT_PAGE21, sym: lv, addend: 0 });
            w.push(a::adr(true, a::IP0, 0));
            rl.push(CRel { at: 1, kind: a::R_GOT_PAGEOFF12, sym: lv, addend: 0 });
            w.push(a::ldst_uimm(a::M_X, true, a::IP0, a::IP0, 0));
        } else {
            rl.push(CRel { at: 0, kind: a::R_PAGE21, sym: lv, addend: 0 });
            w.push(a::adr(true, a::IP0, 0));
            rl.push(CRel { at: 1, kind: a::R_PAGEOFF12, sym: lv, addend: 0 });
            w.push(a::add_imm(true, a::IP0, a::IP0, 0));
        }
        w.push(a::ldst_uimm(a::M_B, true, a::IP0, a::IP0, 0));
        if use_disp {
            for q in 0..self.disp_os.len() {
                let d = self.disp_os[q];
                let k = (d >> 32 & 0xFF) as u32;
                let cond = ast::pick((d >> 40 & 1) != 0, a::NE, a::LO);
                let cp = d as u32;
                w.push(a::cmp_imm(false, a::IP0, k));
                w.push(a::bcond(cond, 8));
                rl.push(CRel { at: w.len() as u32, kind: a::R_BRANCH26, sym: cp, addend: 0 });
                w.push(a::b(0));
            }
        } else {
            let mut q = self.stub_levels.len();
            while q > 0 {
                q -= 1;
                let k = self.stub_levels[q];
                let cp = o.sym(format("{}.l{}", nm, k).as_str());
                w.push(a::cmp_imm(false, a::IP0, k));
                w.push(a::bcond(a::LO, 8));
                rl.push(CRel { at: w.len() as u32, kind: a::R_BRANCH26, sym: cp, addend: 0 });
                w.push(a::b(0));
            }
        }
        rl.push(CRel { at: w.len() as u32, kind: a::R_BRANCH26, sym: base, addend: 0 });
        w.push(a::b(0));
        let k_nm = o.sym(nm);
        let sz = w.len() as u64 * 4;
        let at = o.define(k_nm, sec, 2, sz, fl);
        o.put_words(sec, &w);
        for r in 0..rl.len() {
            o.reloc(sec, rl[r].kind, at as u32 + rl[r].at * 4, rl[r].sym, rl[r].addend);
        }
        if self.elf {
            o.frames.push(ob::OFrame { sym: k_nm, size: sz as u32, cfi_at: o.cfi.len() as u32, cfi_len: 0 });
        } else {
            o.frames.push(ob::OFrame { sym: k_nm, size: sz as u32, cfi_at: 0, cfi_len: 0, compact: 0x02000000, off: 0 });
        }
    }

    pub(module) fn finish(self: &mut Self, s: u32) bool {
        let mut pro = replace(&mut self.fin_pro, Vector::<u32>::new());
        let mut xs = replace(&mut self.fin_xs, Vector::<u32>::new());
        let mut vs = replace(&mut self.fin_vs, Vector::<u32>::new());
        let mut pro_warm = replace(&mut self.fin_pro_w, Vector::<u32>::new());
        let mut epi_warm = replace(&mut self.fin_epi_w, Vector::<u32>::new());
        let mut pro_csr = replace(&mut self.fin_pro_c, Vector::<u32>::new());
        let mut epi = replace(&mut self.fin_epi, Vector::<u32>::new());
        let mut stubs = replace(&mut self.fin_stubs, Vector::<u32>::new());
        let mut thru = replace(&mut self.fin_thru, Map::<u32, u32>::new());
        let mut enter = replace(&mut self.fin_enter, Map::<u32, u32>::new());
        let mut leave = replace(&mut self.fin_leave, Map::<u32, u32>::new());
        let mut tail_stub_k = replace(&mut self.fin_tsk, Vector::<u8>::new());
        let mut tail_stub_os = replace(&mut self.fin_tsos, Vector::<u32>::new());
        let mut tail_stub_at = replace(&mut self.fin_tsat, Vector::<u32>::new());
        pro.truncate(0);
        xs.truncate(0);
        vs.truncate(0);
        pro_warm.truncate(0);
        epi_warm.truncate(0);
        pro_csr.truncate(0);
        epi.truncate(0);
        stubs.truncate(0);
        thru.clear();
        enter.clear();
        leave.clear();
        tail_stub_k.truncate(0);
        tail_stub_os.truncate(0);
        tail_stub_at.truncate(0);
        let ok = self.finish_in(
            s,
            &mut pro,
            &mut xs,
            &mut vs,
            &mut pro_warm,
            &mut epi_warm,
            &mut pro_csr,
            &mut epi,
            &mut stubs,
            &mut thru,
            &mut enter,
            &mut leave,
            &mut tail_stub_k,
            &mut tail_stub_os,
            &mut tail_stub_at,
        );
        self.fin_pro = pro;
        self.fin_xs = xs;
        self.fin_vs = vs;
        self.fin_pro_w = pro_warm;
        self.fin_epi_w = epi_warm;
        self.fin_pro_c = pro_csr;
        self.fin_epi = epi;
        self.fin_stubs = stubs;
        self.fin_thru = thru;
        self.fin_enter = enter;
        self.fin_leave = leave;
        self.fin_tsk = tail_stub_k;
        self.fin_tsos = tail_stub_os;
        self.fin_tsat = tail_stub_at;
        return ok;
    }

    // Finalize an emitted ARM64 function into its object section: compute CSR
    // save pairs in libunwind order (`x19/x20..x27/x28`, `d8/d9..d14/d15`),
    // synthesize prologue/epilogue (including shrink-wrap split stubs, `DIT`
    // save/restore, stack-clash probes, canary check, and cross-function epilogue
    // outlining), resolve branch fixups and compact jump tables, emit object
    // bytes/relocations/DWARF lines, compute IPRA clobbers, and emit Darwin
    // compact unwind or ELF DWARF CFI frames.
    fn finish_in(
        self: &mut Self,
        s: u32,
        pro: &mut Vector<u32>,
        xs: &mut Vector<u32>,
        vs: &mut Vector<u32>,
        pro_warm: &mut Vector<u32>,
        epi_warm: &mut Vector<u32>,
        pro_csr: &mut Vector<u32>,
        epi: &mut Vector<u32>,
        stubs: &mut Vector<u32>,
        thru: &mut Map<u32, u32>,
        enter: &mut Map<u32, u32>,
        leave: &mut Map<u32, u32>,
        tail_stub_k: &mut Vector<u8>,
        tail_stub_os: &mut Vector<u32>,
        tail_stub_at: &mut Vector<u32>,
    ) bool {
        if self.cr.epi.len() > 1 {
            self.cr.epi.sort();
        }
        let old_code_n = self.code.len() as u32;
        let mut keep_cold_epi = false;
        if self.cr.epi.len() >= 2 && self.cr.epi[self.cr.epi.len() - 1] + 1 == old_code_n && self.cjt_hdr.len() == 0 && self.cr.canary < 0 && self.dit < 0 && !self.pm && self.cr.tails.len() == 0 {
            let mut m = self.cr.lv.order.len();
            while m > 0 && self.cr.lv.rare[self.cr.lv.order[m - 1] as usize] {
                m -= 1;
            }
            if m < self.cr.lv.order.len() {
                let mut cold_at = NONE;
                for j2 in m..self.cr.lv.order.len() {
                    let at2 = self.cr.blk_at[self.cr.lv.order[j2] as usize];
                    if at2 != NONE && at2 < old_code_n {
                        cold_at = at2;
                        break;
                    }
                }
                let ra0 = if self.cr.shrink {
                    self.cr.rare_at(old_code_n)
                } else {
                    0u32
                };
                if cold_at != NONE && cold_at > 0 && (!self.cr.shrink || cold_at > ra0) && (self.code[cold_at as usize - 1] & 0xFC000000) == 0x14000000 {
                    for q in 0..self.cr.epi.len() {
                        if self.cr.epi[q] == cold_at - 1 {
                            keep_cold_epi = true;
                            break;
                        }
                    }
                }
            }
        }
        let mut popped = false;
        while !keep_cold_epi && self.cr.epi.len() != 0 && self.cr.epi[self.cr.epi.len() - 1] + 1 == self.code.len() as u32 {
            let _ = self.cr.epi.pop();
            let _ = self.code.pop();
            popped = true;
        }
        if popped {
            let new_n = self.code.len() as u32;
            self.rebuild_mir_meta(new_n as usize);
            for q in 0..self.p_ibr.len() {
                let (w, tgt) = self.p_ibr[q];
                if tgt > new_n as i64 && tgt <= old_code_n as i64 {
                    let off = (new_n as i64 - w as i64) * 4;
                    if !a::reaches(self.code[w as usize], off) {
                        return self.far && self.cr.refuse("a branch out of range");
                    }
                    self.code[w as usize] = a::repatch(self.code[w as usize], off as i32);
                }
            }
        }
        let mut local = self.cr.spill_base + self.cr.spill_top + 15 & ~15u32;
        if self.cr.max_align > 16 {
            local = local + self.cr.max_align - 1 & ~(self.cr.max_align - 1);
        }
        let mut sw = self.cr.shrink;
        let mut csr_sw = sw && self.warm_sp;
        let has_calls = self.calls_before(self.code.len() as u32);
        let mut pm_pairs = StaticVector::<u32, 7>::new();
        if self.pm {
            let mut pm_wr: u64 = XSCR_RARE;
            if !has_calls && (self.cr.opf & lv::OP_ASM) == 0 {
                pm_wr = 0;
                for k in 0..self.code.len() {
                    let mi = mir::decode_minst(self.code[k], k as u32, false);
                    if mi.op == mir::MO_OTHER && (mi.fl & 1) != 0 {
                        pm_wr = XSCR_RARE;
                        break;
                    }
                    pm_wr |= mi.wr & XSCR_RARE;
                }
            }
            for q in 0..7u32 {
                if (pm_wr >> (2 + 2 * q) as u64 & 3) != 0 {
                    pm_pairs.push(2 + 2 * q);
                }
            }
        }
        let pm_bytes: u32 = 16 * pm_pairs.len() as u32;
        let has_csr = (self.cr.csr & (0x3FFu64 << 19 | 0xFFu64 << 40)) != 0;
        // Phase 1: determine leaf/frame-record policy, CSR save layout, and synthesize prologue/epilogue.
        // Darwin `UNWIND_ARM64_MODE_FRAMELESS` cannot encode saved CSRs, so any saved CSR forces a frame record on Mach-O.
        let leaf = !csr_sw && self.frameless && !self.used_fp_retaddr && local + pm_bytes <= 32768 && self.cr.canary < 0 && !has_calls && (self.elf || !has_csr && pm_bytes == 0);
        // Save CSR pairs in libunwind order (`x19/x20..x27/x28`, `d8/d9..d14/d15`), lower register 8 bytes higher (`x19` at `x29 - 8`).
        let mut enc: u32 = ast::pick(leaf, 0x02000000, 0x04000000);
        for q in 0..5u32 {
            if (self.cr.csr >> (19 + 2 * q) as u64 & 3) != 0 {
                xs.push(19 + 2 * q);
                enc |= 1u32 << q;
            }
        }
        for q in 0..4u32 {
            if (self.cr.csr >> (40 + 2 * q) as u64 & 3) != 0 {
                vs.push(8 + 2 * q);
                enc |= 0x100u32 << q;
            }
        }
        let np = (xs.len() + vs.len()) as u32;
        let csr_bytes = 16 * np;
        let top = if leaf {
            csr_bytes
        } else {
            csr_bytes + 16
        };
        let mut j = np;
        while j > 0 {
            j -= 1;
            let (m, r) = pair_at(xs, vs, j);
            let (mode, off) = if j + 1 == np {
                (3u32, -(top as i32))
            } else {
                (2u32, (csr_bytes - 16 * (j + 1)) as i32)
            };
            pro.push(a::ldstp(m, false, mode, r + 1, r, a::SP, off));
        }
        if !leaf && np == 0 {
            pro.push(a::ldstp(a::M_X, false, 3, a::FP, a::LR, a::SP, -16));
        } else if !leaf {
            pro.push(a::ldstp(a::M_X, false, 2, a::FP, a::LR, a::SP, csr_bytes as i32));
        }
        if !leaf {
            pro.push(a::add_imm(true, a::FP, a::SP, csr_bytes));
        }
        if leaf {
            enc |= (csr_bytes + pm_bytes + local) / 16 << 12;
        }
        if pm_bytes != 0 {
            pro.push(a::sub_imm(true, a::SP, a::SP, pm_bytes));
            for q in 0..pm_pairs.len() {
                let r = pm_pairs[q];
                pro.push(a::ldstp(a::M_X, false, 2, r, r + 1, a::SP, 16 * q as i32));
            }
        }
        let mut left = local;
        while left >= 4096 {
            pro.push(a::addsub_imm(true, 1, false, a::SP, a::SP, 1, true));
            pro.push(a::ldst_uimm(a::M_X, false, a::ZR, a::SP, 0));
            left -= 4096;
        }
        if left != 0 {
            pro.push(a::sub_imm(true, a::SP, a::SP, left));
        }
        if self.cr.max_align > 16 {
            pro.push(a::mov_sp(a::IP1, a::SP));
            pro.push(a::logic_imm(true, 0, a::SP, a::IP1, a::logical_imm(~(self.cr.max_align as u64 - 1), true)));
        }
        let total = local + top;
        if csr_sw {
            let mut wleft = total;
            while wleft >= 4096 {
                pro_warm.push(a::addsub_imm(true, 1, false, a::SP, a::SP, 1, true));
                pro_warm.push(a::ldst_uimm(a::M_X, false, a::ZR, a::SP, 0));
                wleft -= 4096;
            }
            if wleft != 0 {
                pro_warm.push(a::sub_imm(true, a::SP, a::SP, wleft));
            }
            if total >= 4096 {
                epi_warm.push(a::addsub_imm(true, 0, false, a::SP, a::SP, total >> 12, true));
            }
            if (total & 0xFFF) != 0 {
                epi_warm.push(a::add_imm(true, a::SP, a::SP, total & 0xFFF));
            }
            epi_warm.push(a::RET);
            let (base, boff) = if local + csr_bytes <= 504 {
                (a::SP, local)
            } else {
                if local >= 4096 {
                    pro_csr.push(a::addsub_imm(true, 0, false, a::IP0, a::SP, local >> 12, true));
                    if (local & 0xFFF) != 0 {
                        pro_csr.push(a::add_imm(true, a::IP0, a::IP0, local & 0xFFF));
                    }
                } else {
                    pro_csr.push(a::add_imm(true, a::IP0, a::SP, local));
                }
                (a::IP0, 0u32)
            };
            let mut j2 = np;
            while j2 > 0 {
                j2 -= 1;
                let (m, r) = pair_at(xs, vs, j2);
                pro_csr.push(a::ldstp(m, false, 2, r + 1, r, base, (boff + csr_bytes - 16 * (j2 + 1)) as i32));
            }
            pro_csr.push(a::ldstp(a::M_X, false, 2, a::FP, a::LR, base, (boff + csr_bytes) as i32));
            pro_csr.push(a::add_imm(true, a::FP, base, boff + csr_bytes));
        }
        let mut ra = if sw {
            self.cr.rare_at(self.code.len() as u32)
        } else {
            0u32
        };
        let mut pl = if !sw {
            pro.len() as u32
        } else if csr_sw {
            pro_warm.len() as u32
        } else {
            0u32
        };
        let mut body_n = self.code.len() as u32;
        if self.dit >= 0 {
            let skip = self.dit_supported();
            self.mem(a::M_X, true, a::IP0 as u8, a::SP, self.dit);
            self.emit(a::tbz(true, a::IP0, 24, 8));
            self.emit(MSR_DIT_0);
            self.dit_patch(skip);
        }
        if self.cr.canary >= 0 {
            self.mem(a::M_X, true, a::IP0 as u8, a::SP, self.cr.canary);
            self.guard((a::IP0 + 1) as u8);
            self.emit(a::addsub_reg(true, 1, true, 31, a::IP0, a::IP0 + 1, 0, 0));
            self.emit(a::bcond(a::EQ, 8));
            let fs = self.cr.obj().sym("__stack_chk_fail");
            self.noret_rels.push(self.cr.rels.len() as u32 | NORET_TERM);
            self.reloc(a::R_BRANCH26, fs, 0);
            self.emit(a::bl(0));
        }
        if leaf {
            let mut back = local;
            while back >= 4096 {
                let pages = (back >> 12).min(4095);
                epi.push(a::addsub_imm(true, 0, false, a::SP, a::SP, pages, true));
                back -= pages << 12;
            }
            if back != 0 {
                epi.push(a::add_imm(true, a::SP, a::SP, back));
            }
            if pm_bytes != 0 {
                for q in 0..pm_pairs.len() {
                    let r = pm_pairs[q];
                    epi.push(a::ldstp(a::M_X, true, 2, r, r + 1, a::SP, 16 * q as i32));
                }
                epi.push(a::add_imm(true, a::SP, a::SP, pm_bytes));
            }
        } else if pm_bytes != 0 {
            epi.push(a::sub_imm(true, a::SP, a::FP, csr_bytes + pm_bytes));
            for q in 0..pm_pairs.len() {
                let r = pm_pairs[q];
                epi.push(a::ldstp(a::M_X, true, 2, r, r + 1, a::SP, 16 * q as i32));
            }
            epi.push(a::add_imm(true, a::SP, a::SP, pm_bytes));
        } else if local != 0 || self.cr.max_align > 16 || (self.cr.opf & lv::OP_ASM) != 0 {
            epi.push(a::sub_imm(true, a::SP, a::FP, csr_bytes));
        }
        if !leaf && np == 0 {
            epi.push(a::ldstp(a::M_X, true, 1, a::FP, a::LR, a::SP, 16));
        } else if !leaf {
            epi.push(a::ldstp(a::M_X, true, 2, a::FP, a::LR, a::SP, csr_bytes as i32));
        }
        for j in 0..np {
            let (m, r) = pair_at(xs, vs, j);
            let (mode, off) = if j + 1 == np {
                (1u32, top as i32)
            } else {
                (2u32, (csr_bytes - 16 * (j + 1)) as i32)
            };
            epi.push(a::ldstp(m, true, mode, r + 1, r, a::SP, off));
        }
        epi.push(a::RET);
        for q in 0..self.cr.fix.len() {
            let w = (self.cr.fix[q] >> 32) as u32;
            if (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                thru.insert(w, self.cr.blk_at[(self.cr.fix[q] as u32) as usize]);
            }
        }
        for q in 0..self.cr.epi.len() {
            let w = self.cr.epi[q];
            if (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                thru.insert(w, body_n);
            }
        }
        let lone = epi.len() == 1 && self.code.len() as u32 == body_n;
        // Phase 2: try epilogue outlining, shrink-wrap entry/exit stubs, and inline tiny epilogues.
        let mut used = !sw || popped;
        for q in 0..self.cr.epi.len() {
            used = used || self.cr.epi[q] >= ra;
        }
        // Cap shrink-wrap stub explosion when duplicate entry/exit stubs outweigh a single normal prologue+epilogue.
        if sw {
            let enter_w = if csr_sw {
                pro_csr.len() as u32
            } else {
                pro.len() as u32
            };
            let leave_w = if csr_sw {
                np + 1
            } else if epi.len() > 1 {
                epi.len() as u32 - 1
            } else {
                0u32
            };
            let can_inline_lv = leave_w >= 1 && leave_w <= 2 && self.cjt_hdr.len() == 0 && self.cr.canary < 0 && self.dit < 0 && !self.pm && body_n < 4096;
            let mut ent_tgts = Vector::<u32>::new();
            let mut lv_tgts = Vector::<u32>::new();
            let mut inl_lv_cost: u32 = 0;
            for q in 0..self.cr.fix.len() {
                let w = (self.cr.fix[q] >> 32) as u32;
                let mut to = self.cr.blk_at[(self.cr.fix[q] as u32) as usize];
                for _ in 0..8 {
                    switch thru.get(&to) {
                        Some(x) => {
                            to = *x;
                        },
                        None => {
                            break;
                        },
                    }
                }
                if to > body_n {
                    to = body_n;
                }
                if w < ra && to >= ra && to < body_n {
                    if !is_noret_trap_tgt(
                        self.code[0..body_n as usize],
                        self.cr.rels[0..self.cr.rels.len()],
                        self.noret_rels[0..self.noret_rels.len()],
                        to,
                        body_n,
                    ) {
                        let mut seen = false;
                        for ei in 0..ent_tgts.len() {
                            if ent_tgts[ei] == to {
                                seen = true;
                                break;
                            }
                        }
                        if !seen {
                            ent_tgts.push(to);
                        }
                    }
                } else if w >= ra && to < ra {
                    if can_inline_lv && (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                        inl_lv_cost += leave_w;
                    } else {
                        let mut seen = false;
                        for li in 0..lv_tgts.len() {
                            if lv_tgts[li] == to {
                                seen = true;
                                break;
                            }
                        }
                        if !seen {
                            lv_tgts.push(to);
                        }
                    }
                }
            }
            for ci in 0..self.cjt_hdr.len() {
                let adr_w = (self.cjt_hdr[ci] >> 32) as u32;
                let ent_start = (self.cjt_meta[ci] >> 32) as usize;
                let span = (self.cjt_meta[ci] & 0xFFFFFFFF) as usize;
                for x in 0..span {
                    let raw = self.cjt_ent[ent_start + x];
                    let mut to = if (raw & CJT_CODE) != 0 {
                        raw & ~CJT_CODE
                    } else {
                        self.cr.blk_at[raw as usize]
                    };
                    for _ in 0..8 {
                        switch thru.get(&to) {
                            Some(nx) => {
                                to = *nx;
                            },
                            None => {
                                break;
                            },
                        }
                    }
                    if to > body_n {
                        to = body_n;
                    }
                    if adr_w < ra && to >= ra && to < body_n {
                        if !is_noret_trap_tgt(
                            self.code[0..body_n as usize],
                            self.cr.rels[0..self.cr.rels.len()],
                            self.noret_rels[0..self.noret_rels.len()],
                            to,
                            body_n,
                        ) {
                            let mut seen = false;
                            for ei in 0..ent_tgts.len() {
                                if ent_tgts[ei] == to {
                                    seen = true;
                                    break;
                                }
                            }
                            if !seen {
                                ent_tgts.push(to);
                            }
                        }
                    } else if adr_w >= ra && to < ra {
                        let mut seen = false;
                        for li in 0..lv_tgts.len() {
                            if lv_tgts[li] == to {
                                seen = true;
                                break;
                            }
                        }
                        if !seen {
                            lv_tgts.push(to);
                        }
                    }
                }
            }
            let n_ent = ent_tgts.len() as u32;
            let n_lv = lv_tgts.len() as u32;
            let est_stubs = n_ent * (enter_w + 1) + n_lv * (leave_w + 1) + inl_lv_cost;
            let norm_words = pro.len() as u32 + epi.len() as u32;
            if n_ent + n_lv >= 6 && est_stubs > norm_words * 3 {
                sw = false;
                csr_sw = false;
                ra = 0;
                pl = pro.len() as u32;
                used = true;
            }
        }
        let epi_out_sym = NONE;
        let p_fin = self.cr.p();
        let mut per_csr_sw = false;
        let mut per_csr_plan = mir::analyze_per_csr_shrink(self.code[0..0], 0, 0);
        if self.cjt_hdr.len() == 0 && p_fin.tail && !sw && !leaf && !self.pm && np >= 2 && self.cr.canary < 0 && self.dit < 0 && self.cr.max_align <= 16 && (self.cr.opf & (lv::OP_RETADDR | lv::OP_VASTART | lv::OP_ASM)) == 0 && !self.stub && self.cr.copy_k == 0 && self.cr.tails.len() == 0 && self.code.len() as u32 == body_n {
            let (ok_p, split_ra, plan_p) = self.choose_per_csr_split(body_n, thru);
            if ok_p {
                per_csr_sw = true;
                per_csr_plan = plan_p;
                ra = split_ra;
                pro.truncate(0);
                pro.push(a::sub_imm(true, a::SP, a::SP, top));
                pro.push(a::ldstp(a::M_X, false, 2, a::FP, a::LR, a::SP, csr_bytes as i32));
                pro.push(a::add_imm(true, a::FP, a::SP, csr_bytes));
                per_csr_plan.emit_fp_warm_save(pro);
                let mut left2 = local;
                while left2 >= 4096 {
                    pro.push(a::addsub_imm(true, 1, false, a::SP, a::SP, 1, true));
                    pro.push(a::ldst_uimm(a::M_X, false, a::ZR, a::SP, 0));
                    left2 -= 4096;
                }
                if left2 != 0 {
                    pro.push(a::sub_imm(true, a::SP, a::SP, left2));
                }
                pl = pro.len() as u32;
                epi_warm.truncate(0);
                per_csr_plan.emit_fp_warm_restore(epi_warm);
                epi_warm.push(a::mov_sp(a::SP, a::FP));
                epi_warm.push(a::ldstp(a::M_X, true, 1, a::FP, a::LR, a::SP, 16));
                epi_warm.push(a::RET);
                pro_csr.truncate(0);
                per_csr_plan.emit_fp_cold_save(pro_csr);
            }
        }
        let mut ra_is_noret = false;
        if sw && !per_csr_sw && ra < body_n {
            for q in 0..self.noret_rels.len() {
                let raw = self.noret_rels[q];
                if (raw & NORET_TERM) != 0 {
                    let ridx = (raw & ~NORET_TERM) as usize;
                    if ridx < self.cr.rels.len() && self.cr.rels[ridx].at == ra {
                        ra_is_noret = true;
                        break;
                    }
                }
            }
        }
        let mut inlined_pro = false;
        let mut ins_ra = ra;
        if !ra_is_noret && self.cjt_hdr.len() == 0 && (sw || per_csr_sw) && ra > 0 && ra < body_n && self.code.len() as u32 == body_n && self.cr.canary < 0 && self.dit < 0 && p_fin.tail {
            let in_pro_len = if csr_sw || per_csr_sw {
                pro_csr.len()
            } else {
                pro.len()
            };
            if in_pro_len != 0 {
                let mut can_inline = true;
                let mut warm_to_ra = false;
                let mut q_drop = NONE;
                for q in 0..self.cr.fix.len() {
                    let w = (self.cr.fix[q] >> 32) as u32;
                    let mut to = self.cr.blk_at[(self.cr.fix[q] as u32) as usize];
                    for _ in 0..8 {
                        switch thru.get(&to) {
                            Some(x) => {
                                to = *x;
                            },
                            None => {
                                break;
                            },
                        }
                    }
                    if to > body_n {
                        to = body_n;
                    }
                    if to == ra {
                        if w >= ra {
                            can_inline = false;
                            break;
                        }
                        warm_to_ra = true;
                        if w + 1 == ra && (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                            q_drop = q as u32;
                        }
                    }
                }
                if can_inline && warm_to_ra {
                    self.rebuild_mir_meta(body_n as usize);
                    for q in 0..self.p_ibr.len() {
                        let (bi, bt) = self.p_ibr[q];
                        if bt < 0 || bt > body_n as i64 || bi < ra != bt < ra as i64 {
                            can_inline = false;
                            break;
                        }
                    }
                    if can_inline {
                        for q in 0..self.p_iadr.len() {
                            let (ai, tgt, _) = self.p_iadr[q];
                            if tgt < 0 || tgt > body_n as i64 || ai < ra != tgt < ra as i64 {
                                can_inline = false;
                                break;
                            }
                        }
                    }
                }
                if can_inline && warm_to_ra {
                    let old_n = body_n as usize;
                    let drop_b = q_drop != NONE;
                    ins_ra = if drop_b {
                        ra - 1
                    } else {
                        ra
                    };
                    if drop_b {
                        let mut nf: usize = 0;
                        for q in 0..self.cr.fix.len() {
                            if q as u32 != q_drop {
                                self.cr.fix[nf] = self.cr.fix[q];
                                nf += 1;
                            }
                        }
                        self.cr.fix.truncate(nf);
                    }
                    self.p_out.truncate(0);
                    for i in 0..ins_ra as usize {
                        self.p_remap[i] = i as u32;
                        self.p_out.push(self.code[i]);
                    }
                    if drop_b {
                        self.p_remap[ins_ra as usize] = ins_ra;
                    }
                    if csr_sw || per_csr_sw {
                        for k in 0..pro_csr.len() {
                            self.p_out.push(pro_csr[k]);
                        }
                    } else {
                        for k in 0..pro.len() {
                            self.p_out.push(pro[k]);
                        }
                    }
                    for i in ra as usize..old_n {
                        self.p_remap[i] = self.p_out.len() as u32;
                        self.p_out.push(self.code[i]);
                    }
                    for k in 0..self.cr.blk_at.len() {
                        if self.cr.blk_at[k] != NONE && self.cr.blk_at[k] > body_n {
                            self.cr.blk_at[k] = body_n;
                        }
                    }
                    self.apply_code_remap(old_n);
                    body_n = self.code.len() as u32;
                    ra = ins_ra + in_pro_len as u32;
                    inlined_pro = true;
                    thru.clear();
                    for q in 0..self.cr.fix.len() {
                        let w = (self.cr.fix[q] >> 32) as u32;
                        if (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                            thru.insert(w, self.cr.blk_at[(self.cr.fix[q] as u32) as usize]);
                        }
                    }
                    for q in 0..self.cr.epi.len() {
                        thru.insert(self.cr.epi[q], body_n);
                    }
                }
            }
        }
        let mut epi_target = body_n;
        if self.cjt_hdr.len() == 0 && used && !popped && !lone && epi.len() > 1 && epi_out_sym == NONE && self.cr.canary < 0 && self.dit < 0 && !self.pm && self.cr.tails.len() == 0 && self.code.len() as u32 == body_n {
            let mut m = self.cr.lv.order.len();
            while m > 0 && self.cr.lv.rare[self.cr.lv.order[m - 1] as usize] {
                m -= 1;
            }
            if m < self.cr.lv.order.len() {
                let mut cold_at = NONE;
                for j2 in m..self.cr.lv.order.len() {
                    let at2 = self.cr.blk_at[self.cr.lv.order[j2] as usize];
                    if at2 != NONE && at2 < body_n {
                        cold_at = at2;
                        break;
                    }
                }
                if cold_at != NONE && cold_at > 0 && (!sw && !per_csr_sw || cold_at > ra) && (self.code[cold_at as usize - 1] & 0xFC000000) == 0x14000000 {
                    let mut eq = NONE;
                    for q in 0..self.cr.epi.len() {
                        if self.cr.epi[q] == cold_at - 1 {
                            eq = q as u32;
                            break;
                        }
                    }
                    if eq != NONE {
                        let mut ok_epi = true;
                        let lw = self.code[body_n as usize - 1];
                        let last_uncond = (lw & 0xFC000000) == 0x14000000 || lw == a::RET || (lw & 0xFFFFFC1F) == 0xD61F0000 || (lw & 0xFFE0001F) == 0xD4200000;
                        if !last_uncond {
                            let last_b = self.cr.lv.order[self.cr.lv.order.len() - 1] as usize;
                            let bk = self.cr.b().blocks[last_b];
                            let is_noret_bl = (lw & 0xFC000000) == 0x94000000 && bk.len != 0 && self.cr.b().insts[(bk.start + bk.len - 1) as usize].op != O_RET;
                            if !is_noret_bl {
                                ok_epi = false;
                            }
                        }
                        if ok_epi {
                            for j2 in m..self.cr.lv.order.len() {
                                let at2 = self.cr.blk_at[self.cr.lv.order[j2] as usize];
                                if at2 == NONE || at2 >= body_n {
                                    ok_epi = false;
                                    break;
                                }
                            }
                        }
                        if ok_epi {
                            for q in 0..self.cr.fix.len() {
                                if self.cr.blk_at[(self.cr.fix[q] as u32) as usize] >= body_n {
                                    ok_epi = false;
                                    break;
                                }
                            }
                        }
                        if ok_epi {
                            self.rebuild_mir_meta(body_n as usize);
                        }
                        let cut = cold_at - 1;
                        if ok_epi {
                            for q in 0..self.p_ibr.len() {
                                let (bi, bt) = self.p_ibr[q];
                                if bt < 0 || bt > body_n as i64 || bi < cut != bt < cut as i64 {
                                    ok_epi = false;
                                    break;
                                }
                            }
                        }
                        if ok_epi {
                            for q in 0..self.p_iadr.len() {
                                let (ai, tgt, _) = self.p_iadr[q];
                                if tgt < 0 || tgt > body_n as i64 || ai < cut != tgt < cut as i64 {
                                    ok_epi = false;
                                    break;
                                }
                            }
                        }
                        if ok_epi {
                            let old_n = body_n as usize;
                            let mut ne: usize = 0;
                            for q in 0..self.cr.epi.len() {
                                if q as u32 != eq {
                                    self.cr.epi[ne] = self.cr.epi[q];
                                    ne += 1;
                                }
                            }
                            self.cr.epi.truncate(ne);
                            self.p_out.truncate(0);
                            for i in 0..cut as usize {
                                self.p_remap[i] = i as u32;
                                self.p_out.push(self.code[i]);
                            }
                            self.p_remap[cut as usize] = cut;
                            for k in 0..epi.len() {
                                self.p_out.push(epi[k]);
                            }
                            for i in cold_at as usize..old_n {
                                self.p_remap[i] = self.p_out.len() as u32;
                                self.p_out.push(self.code[i]);
                            }
                            for k in 0..self.cr.blk_at.len() {
                                if self.cr.blk_at[k] != NONE && self.cr.blk_at[k] > body_n {
                                    self.cr.blk_at[k] = body_n;
                                }
                            }
                            self.apply_code_remap(old_n);
                            body_n = self.code.len() as u32;
                            epi_target = cut;
                            used = false;
                            thru.clear();
                            for q in 0..self.cr.fix.len() {
                                let w = (self.cr.fix[q] >> 32) as u32;
                                if (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                                    thru.insert(w, self.cr.blk_at[(self.cr.fix[q] as u32) as usize]);
                                }
                            }
                            for q in 0..self.cr.epi.len() {
                                let w = self.cr.epi[q];
                                if (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                                    thru.insert(w, epi_target);
                                }
                            }
                        }
                    }
                }
            }
        }
        // Inline short (<= 2-insn) warm exits and cold `leave`/exit epilogues before `b to` / `ret`.
        let mut inline_leaves = Vector::<u32>::new();
        if (sw || per_csr_sw) && self.cjt_hdr.len() == 0 && self.cr.canary < 0 && self.dit < 0 && !self.pm && self.code.len() as u32 == body_n && body_n < 4096 {
            self.rebuild_mir_meta(body_n as usize);
            if self.p_iadr.len() == 0 {
                let mut leave_seq = Vector::<u32>::new();
                if per_csr_sw {
                    per_csr_plan.emit_fp_cold_restore(&mut leave_seq);
                } else if csr_sw {
                    for j2 in 0..np {
                        let (m, r) = pair_at(xs, vs, j2);
                        leave_seq.push(a::ldstp(m, true, 2, r + 1, r, a::FP, -(16 * (j2 + 1) as i32)));
                    }
                    leave_seq.push(a::ldstp(a::M_X, true, 2, a::FP, a::LR, a::FP, 0));
                } else if epi.len() > 1 {
                    for e in 0..epi.len() - 1 {
                        leave_seq.push(epi[e]);
                    }
                }
                let mut warm_tgt = Vector::<bool>::new();
                warm_tgt.resize_default(body_n as usize + 1);
                for q in 0..self.cr.fix.len() {
                    let w = (self.cr.fix[q] >> 32) as u32;
                    if w < ra {
                        let raw_t = self.cr.blk_at[(self.cr.fix[q] as u32) as usize];
                        if raw_t <= body_n {
                            warm_tgt[raw_t as usize] = true;
                        }
                        let mut t = raw_t;
                        for _ in 0..8 {
                            switch thru.get(&t) {
                                Some(nx) => {
                                    t = *nx;
                                },
                                None => {
                                    break;
                                },
                            }
                        }
                        if t > body_n {
                            t = body_n;
                        }
                        warm_tgt[t as usize] = true;
                    }
                }
                for q in 0..self.p_ibr.len() {
                    let (bi, bt) = self.p_ibr[q];
                    if bi < ra && bt >= 0 && bt <= body_n as i64 {
                        warm_tgt[bt as usize] = true;
                    }
                }
                let mut act = Vector::<u8>::new();
                let mut act_tgt = Vector::<u32>::new();
                let mut fix_rm = Vector::<bool>::new();
                let mut epi_rm = Vector::<bool>::new();
                act.resize_default(body_n as usize);
                act_tgt.resize_default(body_n as usize);
                fix_rm.resize_default(self.cr.fix.len());
                epi_rm.resize_default(self.cr.epi.len());
                let mut any_inl = false;
                for q in 0..self.cr.fix.len() {
                    let w = (self.cr.fix[q] >> 32) as u32;
                    if w >= body_n || (self.code[w as usize] & 0xFC000000) != 0x14000000 {
                        continue;
                    }
                    let mut to = self.cr.blk_at[(self.cr.fix[q] as u32) as usize];
                    for _ in 0..8 {
                        switch thru.get(&to) {
                            Some(nx) => {
                                to = *nx;
                            },
                            None => {
                                break;
                            },
                        }
                    }
                    if to > body_n {
                        to = body_n;
                    }
                    if w < ra && (to >= body_n || epi_target != body_n && to == epi_target) {
                        if !csr_sw && !per_csr_sw {
                            act[w as usize] = 1;
                            fix_rm[q] = true;
                            any_inl = true;
                        } else if epi_warm.len() <= 2 {
                            act[w as usize] = 2;
                            fix_rm[q] = true;
                            any_inl = true;
                        }
                    } else if sw && !per_csr_sw && w >= ra && to >= body_n && !used && epi_target == body_n && epi.len() <= 2 && !warm_tgt[w as usize] {
                        act[w as usize] = 3;
                        fix_rm[q] = true;
                        any_inl = true;
                    } else if (sw || per_csr_sw) && w >= ra && to < ra && leave_seq.len() >= 1 && leave_seq.len() <= 2 && !warm_tgt[w as usize] {
                        act[w as usize] = 4;
                        act_tgt[w as usize] = to;
                        fix_rm[q] = true;
                        any_inl = true;
                    }
                }
                if (csr_sw || per_csr_sw) && epi_warm.len() <= 2 {
                    for q in 0..self.cr.epi.len() {
                        let w = self.cr.epi[q];
                        if w < ra && (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                            act[w as usize] = 2;
                            epi_rm[q] = true;
                            any_inl = true;
                        }
                    }
                }
                if any_inl {
                    let old_n = body_n as usize;
                    let mut nf: usize = 0;
                    for q in 0..self.cr.fix.len() {
                        if !fix_rm[q] {
                            self.cr.fix[nf] = self.cr.fix[q];
                            nf += 1;
                        }
                    }
                    self.cr.fix.truncate(nf);
                    let mut ne: usize = 0;
                    for q in 0..self.cr.epi.len() {
                        if !epi_rm[q] {
                            self.cr.epi[ne] = self.cr.epi[q];
                            ne += 1;
                        }
                    }
                    self.cr.epi.truncate(ne);
                    let mut leave_brs = Vector::<(u32, u32)>::new();
                    self.p_out.truncate(0);
                    for i in 0..old_n {
                        self.p_remap[i] = self.p_out.len() as u32;
                        let a_kind = act[i];
                        if a_kind == 1 {
                            self.p_out.push(a::RET);
                        } else if a_kind == 2 {
                            for k in 0..epi_warm.len() {
                                self.p_out.push(epi_warm[k]);
                            }
                        } else if a_kind == 3 {
                            for k in 0..epi.len() {
                                self.p_out.push(epi[k]);
                            }
                            inline_leaves.push(self.p_out.len() as u32 - 1);
                        } else if a_kind == 4 {
                            for k in 0..leave_seq.len() {
                                self.p_out.push(leave_seq[k]);
                            }
                            let nb = self.p_out.len() as u32;
                            self.p_out.push(a::b(0));
                            leave_brs.push((nb, act_tgt[i]));
                            inline_leaves.push(nb);
                        } else {
                            self.p_out.push(self.code[i]);
                        }
                    }
                    for k in 0..self.cr.blk_at.len() {
                        if self.cr.blk_at[k] != NONE && self.cr.blk_at[k] > body_n {
                            self.cr.blk_at[k] = body_n;
                        }
                    }
                    self.apply_code_remap(old_n);
                    body_n = self.code.len() as u32;
                    ra = self.p_remap[ra as usize];
                    if inlined_pro {
                        ins_ra = self.p_remap[ins_ra as usize];
                    }
                    if epi_target < old_n as u32 {
                        epi_target = self.p_remap[epi_target as usize];
                    } else {
                        epi_target = body_n;
                    }
                    for lbi in 0..leave_brs.len() {
                        let (nb, old_to) = leave_brs[lbi];
                        let new_to = self.p_remap[old_to as usize];
                        self.code[nb as usize] = a::b(((new_to as i64 - nb as i64) * 4) as i32);
                    }
                    thru.clear();
                    for q in 0..self.cr.fix.len() {
                        let w = (self.cr.fix[q] >> 32) as u32;
                        if (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                            thru.insert(w, self.cr.blk_at[(self.cr.fix[q] as u32) as usize]);
                        }
                    }
                    for q in 0..self.cr.epi.len() {
                        let w = self.cr.epi[q];
                        if (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                            thru.insert(w, epi_target);
                        }
                    }
                }
            }
        }
        // Extract contiguous tail warm-only pure `noreturn` panic/trap blocks out of `self.code`
        // AFTER `inlined_pro` and `epi_target` (so no `apply_code_remap` ever shifts extracted offsets).
        let old_body_n = body_n;
        let mut noret_at = body_n;
        let mut nr_lo = Vector::<u32>::new();
        let mut nr_hi = Vector::<u32>::new();
        let mut nr_words = Vector::<u32>::new();
        let mut nr_rels = Vector::<u64>::new();
        let mut nr_rows = Vector::<u64>::new();
        let mut nr_entry = Vector::<u32>::new();
        let mut pro_noret = Vector::<u32>::new();
        if sw && !per_csr_sw && self.cjt_hdr.len() == 0 && self.cr.canary < 0 && self.dit < 0 && !self.pm && self.code.len() as u32 == body_n && ra > 0 && ra < body_n {
            let mut noret_bl = Vector::<u32>::new();
            for q in 0..self.noret_rels.len() {
                let raw = self.noret_rels[q];
                if (raw & NORET_TERM) == 0 {
                    continue;
                }
                let ridx = (raw & ~NORET_TERM) as usize;
                if ridx < self.cr.rels.len() {
                    let r = self.cr.rels[ridx];
                    if r.kind == a::R_BRANCH26 && r.at >= ra && r.at < body_n && (self.code[r.at as usize] & 0xFC000000) == 0x94000000 {
                        noret_bl.push(r.at);
                    }
                }
            }
            if noret_bl.len() != 0 {
                let mut starts = Vector::<u32>::new();
                for q in 0..self.cr.fix.len() {
                    let mut to = self.cr.blk_at[(self.cr.fix[q] as u32) as usize];
                    for _ in 0..8 {
                        switch thru.get(&to) {
                            Some(x) => {
                                to = *x;
                            },
                            None => {
                                break;
                            },
                        }
                    }
                    if to >= ra && to < body_n {
                        starts.push(to);
                    }
                }
                starts.sort();
                let mut us: usize = 0;
                for i in 0..starts.len() {
                    if us == 0 || starts[i] != starts[us - 1] {
                        starts[us] = starts[i];
                        us += 1;
                    }
                }
                starts.truncate(us);
                let csr_fp_sp_mask: u64 = 0xFFFFFFFF00000000u64 | 0x3FFu64 << 19 | 1u64 << 29 | 1u64 << 30 | 1u64 << 31;
                let mut tail_lo = Vector::<u32>::new();
                let mut tail_hi = Vector::<u32>::new();
                let mut cur_hi = body_n;
                let mut si = us;
                while si > 0 {
                    si -= 1;
                    let lo = starts[si];
                    if lo >= cur_hi || cur_hi - lo > 6 || inlined_pro && lo == ra {
                        break;
                    }
                    let last_w = cur_hi - 1;
                    let mut is_nr_bl = false;
                    for ni in 0..noret_bl.len() {
                        if noret_bl[ni] == last_w {
                            is_nr_bl = true;
                            break;
                        }
                    }
                    if !is_nr_bl {
                        break;
                    }
                    let mut pure_ok = true;
                    for w in lo..last_w {
                        let mi = mir::decode_minst(self.code[w as usize], w, false);
                        let is_mem_or_fp = mi.op == mir::MO_LDR || mi.op == mir::MO_STR || mi.op == mir::MO_LDP || mi.op == mir::MO_STP || mi.op == mir::MO_FP || mi.op == mir::MO_BR || mi.op == mir::MO_SYS;
                        if mi.op == mir::MO_OTHER || is_mem_or_fp || (mi.fl & (mir::MF_CALL | mir::MF_BRANCH | mir::MF_VOL)) != 0 || ((mi.rd | mi.wr) & csr_fp_sp_mask) != 0 {
                            pure_ok = false;
                            break;
                        }
                    }
                    if !pure_ok {
                        break;
                    }
                    let mut has_warm = false;
                    let mut has_framed = false;
                    for q in 0..self.cr.fix.len() {
                        let src_w = (self.cr.fix[q] >> 32) as u32;
                        let mut to = self.cr.blk_at[(self.cr.fix[q] as u32) as usize];
                        for _ in 0..8 {
                            switch thru.get(&to) {
                                Some(x) => {
                                    to = *x;
                                },
                                None => {
                                    break;
                                },
                            }
                        }
                        if to >= lo && to < cur_hi {
                            if src_w >= ra || to != lo {
                                has_framed = true;
                                break;
                            }
                            has_warm = true;
                        }
                    }
                    if !has_warm || has_framed {
                        break;
                    }
                    tail_lo.push(lo);
                    tail_hi.push(cur_hi);
                    cur_hi = lo;
                }
                if tail_lo.len() != 0 {
                    let cand_at = cur_hi;
                    let mut valid_nr = true;
                    let pw = self.code[cand_at as usize - 1];
                    let prev_uncond = (pw & 0xFC000000) == 0x14000000 || pw == a::RET || (pw & 0xFFFFFC1F) == 0xD61F0000 || (pw & 0xFFE0001F) == 0xD4200000;
                    let mut prev_nr_bl = false;
                    if !prev_uncond && cand_at > ra {
                        for ni in 0..noret_bl.len() {
                            if noret_bl[ni] == cand_at - 1 {
                                prev_nr_bl = true;
                                break;
                            }
                        }
                    }
                    if !prev_uncond && !prev_nr_bl {
                        valid_nr = false;
                    }
                    if valid_nr {
                        for q in 0..self.cr.epi.len() {
                            if self.cr.epi[q] >= cand_at {
                                valid_nr = false;
                                break;
                            }
                        }
                    }
                    if valid_nr {
                        for q in 0..self.cr.tails.len() {
                            if (self.cr.tails[q] >> 32) as u32 >= cand_at {
                                valid_nr = false;
                                break;
                            }
                        }
                    }
                    if valid_nr {
                        self.rebuild_mir_meta(body_n as usize);
                        for q in 0..self.p_ibr.len() {
                            let (bi, bt) = self.p_ibr[q];
                            if bi >= cand_at || bt >= cand_at as i64 && bi >= ra {
                                valid_nr = false;
                                break;
                            }
                            if bt >= cand_at as i64 && bt < body_n as i64 {
                                let mut match_lo = false;
                                for tk in 0..tail_lo.len() {
                                    if bt == tail_lo[tk] as i64 {
                                        match_lo = true;
                                        break;
                                    }
                                }
                                if !match_lo {
                                    valid_nr = false;
                                    break;
                                }
                            }
                        }
                    }
                    if valid_nr {
                        for q in 0..self.p_iadr.len() {
                            let (ai, tgt, _) = self.p_iadr[q];
                            if ai >= cand_at || tgt >= cand_at as i64 {
                                valid_nr = false;
                                break;
                            }
                        }
                    }
                    if valid_nr {
                        noret_at = cand_at;
                        let mut tk = tail_lo.len();
                        while tk > 0 {
                            tk -= 1;
                            nr_lo.push(tail_lo[tk]);
                            nr_hi.push(tail_hi[tk]);
                            nr_entry.push(NONE);
                        }
                        for w in noret_at..body_n {
                            nr_words.push(self.code[w as usize]);
                        }
                        for q in 0..self.cr.rels.len() {
                            if self.cr.rels[q].at >= noret_at && self.cr.rels[q].at < body_n {
                                nr_rels.push(q as u64 << 32 | (self.cr.rels[q].at - noret_at) as u64);
                            }
                        }
                        for q in 0..self.cr.rows.len() {
                            let rat = (self.cr.rows[q] >> 32) as u32;
                            if rat >= noret_at && rat < body_n {
                                nr_rows.push(q as u64 << 32 | (rat - noret_at) as u64);
                            }
                        }
                        if csr_sw {
                            let fp_off = local + csr_bytes;
                            if fp_off <= 504 {
                                pro_noret.push(a::ldstp(a::M_X, false, 2, a::FP, a::LR, a::SP, fp_off as i32));
                                pro_noret.push(a::add_imm(true, a::FP, a::SP, fp_off));
                            } else {
                                if local >= 4096 {
                                    pro_noret.push(a::addsub_imm(true, 0, false, a::IP0, a::SP, local >> 12, true));
                                    if (local & 0xFFF) != 0 {
                                        pro_noret.push(a::add_imm(true, a::IP0, a::IP0, local & 0xFFF));
                                    }
                                } else {
                                    pro_noret.push(a::add_imm(true, a::IP0, a::SP, local));
                                }
                                pro_noret.push(a::ldstp(a::M_X, false, 2, a::FP, a::LR, a::IP0, csr_bytes as i32));
                                pro_noret.push(a::add_imm(true, a::FP, a::IP0, csr_bytes));
                            }
                        } else {
                            pro_noret.push(a::ldstp(a::M_X, false, 3, a::FP, a::LR, a::SP, -16));
                            pro_noret.push(a::add_imm(true, a::FP, a::SP, 0));
                        }
                        self.code.truncate(noret_at as usize);
                        body_n = noret_at;
                        if epi_target == old_body_n {
                            epi_target = body_n;
                        }
                        if epi_target == body_n {
                            used = !sw || popped;
                            for q in 0..self.cr.epi.len() {
                                used = used || self.cr.epi[q] >= ra && self.cr.epi[q] < body_n;
                            }
                        }
                    }
                }
            }
        }
        let nr_n = nr_lo.len();
        let noret_pro_w = pro_noret.len() as u32;
        let elen = if used {
            epi.len() as u32
        } else {
            0u32
        };
        let mut wret = NONE;
        let mut fret = NONE;
        let mut stub_spans = Vector::<u64>::new();
        // Phase 3: patch all branch fixups, jump-table entries, and epilogue/tail-call jumps.
        for q in 0..self.cr.fix.len() {
            let w = (self.cr.fix[q] >> 32) as u32;
            let mut to = self.cr.blk_at[(self.cr.fix[q] as u32) as usize];
            for _ in 0..8 {
                switch thru.get(&to) {
                    Some(x) => {
                        to = *x;
                    },
                    None => {
                        break;
                    },
                }
            }
            if to == old_body_n {
                to = body_n;
            } else if nr_n > 0 && to >= noret_at && to < old_body_n {
                let mut nidx: usize = nr_n;
                for ni in 0..nr_n {
                    if nr_lo[ni] == to {
                        nidx = ni;
                        break;
                    }
                }
                if nidx < nr_n {
                    if nr_entry[nidx] == NONE {
                        let base = body_n + elen;
                        let s0 = stubs.len() as u32;
                        let at = base + s0;
                        stubs.extend_copy(&pro_noret);
                        let bl = (nr_lo[nidx] - noret_at) as usize;
                        let bh = (nr_hi[nidx] - noret_at) as usize;
                        for wi in bl..bh {
                            stubs.push(nr_words[wi]);
                        }
                        for rq in 0..nr_rels.len() {
                            let ridx = (nr_rels[rq] >> 32) as usize;
                            let roff = nr_rels[rq] as u32;
                            if roff >= bl as u32 && roff < bh as u32 {
                                self.cr.rels.index_mut(ridx).at = at + noret_pro_w + (roff - bl as u32);
                            }
                        }
                        for rq in 0..nr_rows.len() {
                            let ridx = (nr_rows[rq] >> 32) as usize;
                            let roff = nr_rows[rq] as u32;
                            if roff >= bl as u32 && roff < bh as u32 {
                                self.cr.rows[ridx] = (at + noret_pro_w + (roff - bl as u32)) as u64 << 32 | self.cr.rows[ridx] & 0xFFFFFFFF;
                            }
                        }
                        stub_spans.push(at as u64 << 32 | (stubs.len() as u32 - s0) as u64 << 8 | 4u64);
                        nr_entry[nidx] = at;
                    }
                    to = nr_entry[nidx];
                    let off = (to as i64 - w as i64) * 4;
                    if !a::reaches(self.code[w as usize], off) {
                        return self.far && self.cr.refuse("a branch out of range");
                    }
                    self.code[w as usize] = a::repatch(self.code[w as usize], off as i32);
                    continue;
                }
            }
            if to > body_n {
                to = body_n;
            }
            if lone && to == body_n && (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                self.code[w as usize] = a::RET;
                continue;
            }
            if !sw && !per_csr_sw && (self.code[w as usize] & 0xFC000000) == 0x14000000 && to as usize < self.code.len() && self.code[to as usize] == a::RET {
                self.code[w as usize] = a::RET;
                continue;
            }
            if sw && !csr_sw && !per_csr_sw && w < ra && (to >= body_n || epi_target != body_n && to == epi_target) && (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                self.code[w as usize] = a::RET;
                continue;
            }
            to = resolve_sw_target(
                w,
                to,
                sw,
                csr_sw,
                per_csr_sw,
                inlined_pro,
                used,
                ra,
                ins_ra,
                body_n,
                elen,
                epi_target,
                np,
                &mut wret,
                &mut fret,
                enter,
                leave,
                stubs,
                &mut stub_spans,
                pro,
                pro_csr,
                epi,
                epi_warm,
                &per_csr_plan,
                xs,
                vs,
            );
            let off = (to as i64 - w as i64) * 4;
            if !a::reaches(self.code[w as usize], off) {
                return self.far && self.cr.refuse("a branch out of range");
            }
            self.code[w as usize] = a::repatch(self.code[w as usize], off as i32);
        }
        for ci in 0..self.cjt_hdr.len() {
            let adr_w = (self.cjt_hdr[ci] >> 32) as u32;
            let ro_off = self.cjt_hdr[ci] as u32;
            let ent_start = (self.cjt_meta[ci] >> 32) as usize;
            let span = (self.cjt_meta[ci] & 0xFFFFFFFF) as usize;
            let mut resolved = Vector::<u32>::new();
            let mut min_w = NONE;
            let mut max_w = 0u32;
            for x in 0..span {
                let raw = self.cjt_ent[ent_start + x];
                let mut to = if (raw & CJT_CODE) != 0 {
                    raw & ~CJT_CODE
                } else {
                    self.cr.blk_at[raw as usize]
                };
                for _ in 0..8 {
                    switch thru.get(&to) {
                        Some(nx) => {
                            to = *nx;
                        },
                        None => {
                            break;
                        },
                    }
                }
                if to > body_n {
                    to = body_n;
                }
                to = resolve_sw_target(
                    adr_w,
                    to,
                    sw,
                    csr_sw,
                    per_csr_sw,
                    inlined_pro,
                    used,
                    ra,
                    ins_ra,
                    body_n,
                    elen,
                    epi_target,
                    np,
                    &mut wret,
                    &mut fret,
                    enter,
                    leave,
                    stubs,
                    &mut stub_spans,
                    pro,
                    pro_csr,
                    epi,
                    epi_warm,
                    &per_csr_plan,
                    xs,
                    vs,
                );
                if to < min_w {
                    min_w = to;
                }
                if to > max_w {
                    max_w = to;
                }
                resolved.push(to);
            }
            let adr_off = (min_w as i64 - adr_w as i64) * 4;
            if max_w - min_w > 255 || adr_off < -(1i64 << 20) || adr_off >= 1i64 << 20 {
                self.wide_jt = true;
                return false;
            }
            self.code[adr_w as usize] = a::adr(false, a::IP0, adr_off as i32);
            let o_cjt = self.cr.obj();
            let ro = o_cjt.secs.index_mut(ob::S_RODATA as usize);
            for x in 0..span {
                ro.bytes[ro_off as usize + x] = (resolved[x] - min_w) as u8;
            }
        }
        for q in 0..self.cr.epi.len() {
            let w = self.cr.epi[q];
            let is_uncond = (self.code[w as usize] & 0xFC000000) == 0x14000000;
            if (csr_sw || per_csr_sw) && w < ra {
                if wret == NONE {
                    let s0 = stubs.len() as u32;
                    wret = body_n + elen + s0;
                    stubs.extend_copy(epi_warm);
                    stub_spans.push(wret as u64 << 32 | (stubs.len() as u32 - s0) as u64 << 8 | 0u64);
                }
                let off = (wret as i64 - w as i64) * 4;
                if !a::reaches(self.code[w as usize], off) {
                    return self.far && self.cr.refuse("a branch out of range");
                }
                self.code[w as usize] = a::repatch(self.code[w as usize], off as i32);
            } else if is_uncond && (lone || sw && w < ra) {
                self.code[w as usize] = a::RET;
            } else {
                let off = (epi_target as i64 - w as i64) * 4;
                if !a::reaches(self.code[w as usize], off) {
                    return self.far && self.cr.refuse("a branch out of range");
                }
                self.code[w as usize] = a::repatch(self.code[w as usize], off as i32);
            }
        }
        if per_csr_sw {
            self.outliner.per_csr_funcs += 1;
            self.outliner.per_csr_pairs += per_csr_plan.cold_pairs();
        }
        let nt = self.cr.tails.len();
        let mut ind_tail = false;
        for q in 0..nt {
            if (self.cr.tails[q] & 0xFFFFFFFF) as u32 == NONE {
                ind_tail = true;
                break;
            }
        }
        let mut reached = false;
        for q in 0..self.cr.fix.len() {
            reached = reached || self.cr.blk_at[(self.cr.fix[q] as u32) as usize] >= body_n;
        }
        let mut epi_tail_os = NONE;
        if self.cjt_hdr.len() == 0 && !sw && nt != 0 && !reached && self.cr.epi.len() == 0 && self.code.len() as u32 == body_n && (self.cr.tails[nt - 1] >> 32) as u32 + 1 == body_n {
            let os = self.cr.tails[nt - 1] as u32;
            epi_tail_os = os;
            let _ = self.cr.tails.pop();
            let _ = self.code.pop();
            let _ = epi.pop();
            if os == NONE {
                epi.push(0xD61F0000u32 | a::IP0 << 5);
            } else {
                self.cr.rels.push(
                    CRel { at: self.code.len() as u32 + epi.len() as u32, kind: a::R_BRANCH26, sym: os, addend: 0 },
                );
                epi.push(a::b(0));
            }
        }
        if epi_tail_os != NONE && epi.len() > 1 {
            tail_stub_k.push(0);
            tail_stub_os.push(epi_tail_os);
            tail_stub_at.push(self.code.len() as u32);
        }
        for q in 0..self.cr.tails.len() {
            let w = (self.cr.tails[q] >> 32) as u32;
            let os = self.cr.tails[q] as u32;
            let mut at = w;
            let is_warm = csr_sw && w < ra;
            let need_stub = is_warm || epi.len() > 1 && !(sw && w < ra);
            if need_stub {
                let tk: u8 = ast::pick(is_warm, 1u8, 0u8);
                let mut found_at = NONE;
                for si in 0..tail_stub_at.len() {
                    if tail_stub_k[si] == tk && tail_stub_os[si] == os {
                        found_at = tail_stub_at[si];
                        break;
                    }
                }
                if found_at != NONE {
                    self.code[w as usize] = a::repatch(self.code[w as usize], ((found_at as i64 - w as i64) * 4) as i32);
                    continue;
                }
                let s0 = stubs.len() as u32;
                let stub_start = self.code.len() as u32 + elen + s0;
                tail_stub_k.push(tk);
                tail_stub_os.push(os);
                tail_stub_at.push(stub_start);
                self.code[w as usize] = a::repatch(self.code[w as usize], ((stub_start - w) * 4) as i32);
                if is_warm {
                    for k in 0..epi_warm.len() - 1 {
                        stubs.push(epi_warm[k]);
                    }
                    at = stub_start + epi_warm.len() as u32 - 1;
                } else {
                    for k in 0..epi.len() - 1 {
                        stubs.push(epi[k]);
                    }
                    at = stub_start + epi.len() as u32 - 1;
                }
            }
            let word = if os == NONE {
                0xD61F0000u32 | a::IP0 << 5
            } else {
                self.cr.rels.push(CRel { at: at, kind: a::R_BRANCH26, sym: os, addend: 0 });
                a::b(0)
            };
            if at == w {
                self.code[w as usize] = word;
            } else {
                stubs.push(word);
                if sw || per_csr_sw {
                    let slen = if is_warm {
                        epi_warm.len() as u32
                    } else {
                        epi.len() as u32
                    };
                    let stub_start = self.code.len() as u32 + elen + stubs.len() as u32 - slen;
                    let sk: u64 = ast::pick(is_warm, 0u64, 3u64);
                    stub_spans.push(stub_start as u64 << 32 | slen as u64 << 8 | sk);
                }
            }
        }
        self.last_ipra = self.compute_ipra(s, ind_tail);
        let p = self.cr.p();
        let ps = p.syms[s as usize];
        let o = self.cr.obj();
        let nm = p.spell(ps.name);
        let k2 = if self.cr.copy_k != 0 {
            o.sym(format("{}.l{}", nm, self.cr.copy_k).as_str())
        } else if self.stub {
            o.sym(format("{}.base", nm).as_str())
        } else {
            o.sym(nm)
        };
        let size = (pl + self.code.len() as u32 + elen + stubs.len() as u32) * 4;
        let sec = place::text_section(o, p, ps, self.cold_text());
        if sec == ob::NOSEC {
            return self.cr.refuse("too many sections");
        }
        // Phase 4: define symbol, write prologue+body bytes, relocs, DWARF lines, IPRA, and unwind frame.
        let fl = place::func_flags(ps, !self.cr.local && self.cr.copy_k == 0 && !self.stub, true);
        if self.stub {
            self.level_entry(o, sec, nm, place::func_flags(ps, !self.cr.local, true), k2);
        }
        let at = o.define(k2, sec, 2, size, fl);
        if !sw {
            o.put_words(sec, pro[0..pro.len()]);
        } else if csr_sw {
            o.put_words(sec, pro_warm[0..pro_warm.len()]);
        }
        o.put_words(sec, &self.code);
        if used {
            o.put_words(sec, epi[0..epi.len()]);
        }
        o.put_words(sec, stubs[0..stubs.len()]);
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            o.reloc(sec, r.kind, at as u32 + (pl + r.at) * 4, r.sym, r.addend);
        }
        if epi_out_sym != NONE {
            o.reloc(sec, a::R_BRANCH26, at as u32 + (pl + body_n) * 4, epi_out_sym, 0);
        }
        if (p.split & ob::SPLIT_FUNCS) != 0 {
            place::calls_of(
                &mut o.calls,
                &self.cr.lv,
                &self.cr.blk_at,
                &self.cr.rels,
                a::R_BRANCH26,
                body_n,
                k2,
                &mut self.cr.ctmp,
            );
        }
        let pro_fp_w: u32 = if csr_sw || per_csr_sw {
            pro_csr.len() as u32
        } else {
            np + 2
        };
        if sw && self.elf {
            shrink_rules(
                o,
                k2,
                size,
                pl,
                ra,
                body_n + elen,
                inlined_pro,
                ins_ra,
                pro_fp_w,
                noret_pro_w,
                ast::pick(csr_sw, total, 0u32),
                xs,
                vs,
                &inline_leaves,
                &stub_spans,
            );
        } else if sw {
            let warm_enc = if csr_sw {
                0x02000000u32 | total / 16 << 12
            } else {
                0x02000000u32
            };
            let warm_end_w = if inlined_pro {
                ins_ra + pro_fp_w
            } else {
                ra
            };
            let body_end_w = pl + body_n + elen;
            push_cu_span(o, k2, 0, pl + warm_end_w, warm_enc);
            let mut cu_cur = pl + warm_end_w;
            for iq in 0..inline_leaves.len() {
                let b_off = pl + inline_leaves[iq];
                if b_off > cu_cur {
                    push_cu_span(o, k2, cu_cur, b_off - cu_cur, enc);
                }
                push_cu_span(o, k2, b_off, 1, warm_enc);
                cu_cur = b_off + 1;
            }
            if body_end_w > cu_cur {
                push_cu_span(o, k2, cu_cur, body_end_w - cu_cur, enc);
            }
            emit_stub_cu_spans(o, k2, pl, pro_fp_w, noret_pro_w, warm_enc, enc, &stub_spans);
        } else if per_csr_sw && self.elf {
            per_csr_rules(
                o,
                k2,
                size,
                pl,
                ra,
                body_n + elen,
                inlined_pro,
                ins_ra,
                top,
                xs,
                vs,
                per_csr_plan.warm_pairs(),
                &inline_leaves,
                &stub_spans,
            );
        } else if per_csr_sw {
            let body_end_w = pl + body_n + elen;
            push_cu_span(o, k2, 0, pl + ra, per_csr_plan.warm_enc);
            let mut cu_cur = pl + ra;
            for iq in 0..inline_leaves.len() {
                let b_off = pl + inline_leaves[iq];
                if b_off > cu_cur {
                    push_cu_span(o, k2, cu_cur, b_off - cu_cur, enc);
                }
                push_cu_span(o, k2, b_off, 1, per_csr_plan.warm_enc);
                cu_cur = b_off + 1;
            }
            if body_end_w > cu_cur {
                push_cu_span(o, k2, cu_cur, body_end_w - cu_cur, enc);
            }
            emit_stub_cu_spans(o, k2, pl, pro_fp_w, 0, per_csr_plan.warm_enc, enc, &stub_spans);
        } else if self.elf && leaf {
            leaf_rules(o, k2, size, xs, vs, pl, local + pm_bytes);
        } else if self.elf {
            frame_rules(o, k2, size, xs, vs);
        } else {
            o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: 0, cfi_len: 0, compact: enc, off: 0 });
        }
        if p.debug {
            let b = self.cr.b();
            let nocall = self.pm || self.sc_wide_self && b.sig != NONE && cc::sc_differs(
                b,
                b.sig,
                self.cr.ptr,
                self.apple,
                self.cr.vregs,
            );
            dw::rows(o, b, k2, size, pl * 4, &self.cr.rows, body_n, 4, nocall);
        }
        return true;
    }

    const fn target_load(self: &Self, r: u8, from: usize, to: usize) u32 {
        let rbit = 1u64 << r as u64;
        let mut k = to;
        while k > from {
            k -= 1;
            let w = self.code[k];
            if (w & 0xFFC0001F) == (0xF9400000 | r as u32) {
                return ast::pick(writes_x16(&self.code, k + 1, to), NONE, k as u32);
            }
            let mi = mir::decode_minst(w, 0, false);
            if (mi.fl & (mir::MF_CALL | mir::MF_BRANCH | mir::MF_VOL)) != 0 || mi.op == mir::MO_OTHER || ((mi.rd | mi.wr) & rbit) != 0 {
                return NONE;
            }
        }
        return NONE;
    }

    pub(package) fn data(self: &mut Self, s: u32, local: bool) bool {
        return self.cr.data(self.cr.p(), s, local, false, a::R_ABS64);
    }
}

pub(module) const fn qpair_fits(off: i64) bool {
    return off % 16 == 0 && off >= -1024 && off <= 1008;
}

pub(module) const fn xpair_fits(off: i64) bool {
    return off % 8 == 0 && off >= -512 && off <= 504;
}

const fn pair_at(xs: &Vector<u32>, vs: &Vector<u32>, j: u32) (u32, u32) {
    let nx = xs.len() as u32;
    return if j < nx {
        (a::M_X, xs[j as usize])
    } else {
        (a::M_VD, vs[(j - nx) as usize])
    };
}

// Emit a hidden cold-text safepoint tick thunk saving `x0..x15` (plus `x18` on ELF and `q0..q31` unless `gp_only`)
// and returning callee results in `w16`/`w17`, so callers only lose `x16`, `x17`, `x30` (and vectors if `gp_only`).
fn tick_thunk(o: &mut ob::Obj, elf: bool, cold: str, nm: str, callees: []str, gp_only: bool) {
    let k = o.sym(nm);
    let both = callees.len() > 1;
    let save_bytes: u32 = ast::pick(gp_only, 128u32, 640u32);
    let room = save_bytes + ast::pick(both || elf, 16u32, 0u32);
    let r0_off = save_bytes + ast::pick(elf, 8u32, 0u32);
    let mut ws = Vector::<u32>::new();
    let mut rl = Vector::<CRel>::new();
    ws.push(a::ldstp(a::M_X, false, 3, a::FP, a::LR, a::SP, -16));
    ws.push(a::mov_sp(a::FP, a::SP));
    ws.push(a::sub_imm(true, a::SP, a::SP, room));
    for q in 0..8u32 {
        ws.push(a::ldstp(a::M_X, false, 2, 2 * q, 2 * q + 1, a::SP, 16 * q as i32));
    }
    if elf {
        ws.push(a::ldst_uimm(a::M_X, false, 18, a::SP, save_bytes));
    }
    if !gp_only {
        for q in 0..16u32 {
            ws.push(a::ldstp(a::M_VQ, false, 2, 2 * q, 2 * q + 1, a::SP, 128 + 32 * q as i32));
        }
    }
    for c in 0..callees.len() {
        rl.push(CRel { at: ws.len() as u32, kind: a::R_BRANCH26, sym: o.sym(callees[c]), addend: 0 });
        ws.push(a::bl(0));
        if both && c == 0 {
            ws.push(a::ldst_uimm(a::M_W, false, 0, a::SP, r0_off));
        }
    }
    ws.push(a::mov_reg(false, a::IP0, 0));
    if both {
        ws.push(a::ldst_uimm(a::M_W, true, a::IP1, a::SP, r0_off));
    }
    if !gp_only {
        for q in 0..16u32 {
            ws.push(a::ldstp(a::M_VQ, true, 2, 2 * q, 2 * q + 1, a::SP, 128 + 32 * q as i32));
        }
    }
    if elf {
        ws.push(a::ldst_uimm(a::M_X, true, 18, a::SP, save_bytes));
    }
    for q in 0..8u32 {
        ws.push(a::ldstp(a::M_X, true, 2, 2 * q, 2 * q + 1, a::SP, 16 * q as i32));
    }
    ws.push(a::mov_sp(a::SP, a::FP));
    ws.push(a::ldstp(a::M_X, true, 1, a::FP, a::LR, a::SP, 16));
    ws.push(a::RET);
    let named = o.named(cold, true);
    let sec = ast::pick(named == ob::NOSEC, ob::S_TEXT, named);
    let size = 4 * ws.len() as u32;
    let at = o.define(k, sec, 2, size, ob::SF_FUNC | ob::SF_GLOBAL | ob::SF_HIDDEN);
    o.put_words(sec, &ws);
    for q in 0..rl.len() {
        o.reloc(sec, rl[q].kind, at as u32 + 4 * rl[q].at, rl[q].sym, rl[q].addend);
    }
    if elf {
        let none = Vector::<u32>::new();
        frame_rules(o, k, size, &none, &none);
    } else {
        o.frames.push(ob::OFrame { sym: k, size: size, cfi_at: 0, cfi_len: 0, compact: 0x04000000, off: 0 });
    }
}

const fn is_noret_trap_tgt(code: []u32, rels: []CRel, noret_rels: []u32, to: u32, body_n: u32) bool {
    let end = (to + 8).min(body_n);
    for w in to..end {
        let ins = code[w as usize];
        if (ins & 0xFFE0001F) == 0xD4200000 {
            return true;
        }
        if (ins & 0xFC000000) == 0x94000000 {
            for q in 0..noret_rels.len() {
                let raw = noret_rels[q];
                if (raw & NORET_TERM) != 0 {
                    let ridx = (raw & ~NORET_TERM) as usize;
                    if ridx < rels.len() && rels[ridx].at == w {
                        return true;
                    }
                }
            }
            return false;
        }
        if (ins & 0x1C000000) == 0x14000000 {
            return false;
        }
    }
    return false;
}

// Emit `.eh_frame` DWARF rules (code align 4, data align -8): `x29` at CFA-16, `x30` at CFA-8, CSR pairs below `x29`.
pub(module) fn frame_rules(o: &mut ob::Obj, sym: u32, size: u32, xs: &Vector<u32>, vs: &Vector<u32>) {
    let c0 = o.cfi.len() as u32;
    let nx = xs.len() as u32;
    let npush = nx + vs.len() as u32;
    o.cfi.push(0x40 | 1);
    o.cfi.push(0x0E);
    ob::uleb(&mut o.cfi, 16 + 16 * npush);
    if npush != 0 {
        o.cfi.push(0x40 | npush as u8);
    }
    o.cfi.push(0x80 | a::FP as u8);
    o.cfi.push(2);
    o.cfi.push(0x80 | a::LR as u8);
    o.cfi.push(1);
    pair_rules(o, xs, vs);
    o.cfi.push(0x40 | 1);
    o.cfi.push(0x0C);
    o.cfi.push(a::FP as u8);
    o.cfi.push(16);
    o.frames.push(ob::OFrame { sym: sym, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, compact: 0 });
}

pub(module) const fn stp_fwd_word(tr: &RegTrack, sm: u32, srt: u32, dst: u32) u32 {
    if sm == a::M_X {
        return ast::pick(srt == dst, 0u32, a::mov_reg(true, dst, srt));
    }
    if sm == a::M_W {
        if srt == 31 {
            return a::mov_reg(false, dst, a::ZR);
        }
        if srt == dst && tr.zbits[srt as usize] != 0 && tr.zbits[srt as usize] <= 32 {
            return 0u32;
        }
        return a::mov_reg(false, dst, srt);
    }
    if sm == a::M_VQ {
        return ast::pick(srt == dst, 0u32, a::vmov(true, dst, srt));
    }
    if sm == a::M_VD {
        return ast::pick(srt == dst, 0u32, a::fmov(true, dst, srt));
    }
    if sm == a::M_VS {
        return ast::pick(srt == dst, 0u32, a::fmov(false, dst, srt));
    }
    return NONE;
}

fn resolve_sw_target(
    src_w: u32,
    mut to: u32,
    sw: bool,
    csr_sw: bool,
    per_csr_sw: bool,
    inlined_pro: bool,
    used: bool,
    ra: u32,
    ins_ra: u32,
    body_n: u32,
    elen: u32,
    epi_target: u32,
    np: u32,
    wret: &mut u32,
    fret: &mut u32,
    enter: &mut Map<u32, u32>,
    leave: &mut Map<u32, u32>,
    stubs: &mut Vector<u32>,
    stub_spans: &mut Vector<u64>,
    pro: &Vector<u32>,
    pro_csr: &Vector<u32>,
    epi: &Vector<u32>,
    epi_warm: &Vector<u32>,
    per_csr_plan: &mir::PerCsrPlan,
    xs: &Vector<u32>,
    vs: &Vector<u32>,
) u32 {
    if (sw || per_csr_sw) && src_w < ra && to >= ra {
        let base = body_n + elen;
        to = if to >= body_n || epi_target != body_n && to == epi_target {
            if *wret == NONE {
                let s0 = stubs.len() as u32;
                *wret = base + s0;
                if csr_sw || per_csr_sw {
                    stubs.extend_copy(epi_warm);
                } else {
                    stubs.push(a::RET);
                }
                stub_spans.push((*wret) as u64 << 32 | (stubs.len() as u32 - s0) as u64 << 8 | 0u64);
            }
            *wret
        } else if inlined_pro && to == ra {
            ins_ra
        } else {
            switch enter.get(&to) {
                Some(nx) => *nx,
                None => {
                    let s0 = stubs.len() as u32;
                    let at = base + s0;
                    if csr_sw || per_csr_sw {
                        stubs.extend_copy(pro_csr);
                    } else {
                        stubs.extend_copy(pro);
                    }
                    let bw = base + stubs.len() as u32;
                    stubs.push(a::b(((to as i64 - bw as i64) * 4) as i32));
                    stub_spans.push(at as u64 << 32 | (stubs.len() as u32 - s0) as u64 << 8 | 1u64);
                    enter.insert(to, at);
                    at
                },
            }
        };
    } else if sw && src_w >= ra && to >= body_n && !used && epi_target == body_n {
        if *fret == NONE {
            let s0 = stubs.len() as u32;
            *fret = body_n + elen + s0;
            stubs.extend_copy(epi);
            stub_spans.push((*fret) as u64 << 32 | (stubs.len() as u32 - s0) as u64 << 8 | 3u64);
        }
        to = *fret;
    } else if (sw || per_csr_sw) && src_w >= ra && to < ra {
        let base = body_n + elen;
        to = (switch leave.get(&to) {
            Some(nx) => *nx,
            None => {
                let s0 = stubs.len() as u32;
                let at = base + s0;
                if per_csr_sw {
                    per_csr_plan.emit_fp_cold_restore(stubs);
                } else if csr_sw {
                    for j2 in 0..np {
                        let (m, r) = pair_at(xs, vs, j2);
                        stubs.push(a::ldstp(m, true, 2, r + 1, r, a::FP, -(16 * (j2 + 1) as i32)));
                    }
                    stubs.push(a::ldstp(a::M_X, true, 2, a::FP, a::LR, a::FP, 0));
                } else {
                    for e in 0..epi.len() - 1 {
                        stubs.push(epi[e]);
                    }
                }
                let bw = base + stubs.len() as u32;
                stubs.push(a::b(((to as i64 - bw as i64) * 4) as i32));
                stub_spans.push(at as u64 << 32 | (stubs.len() as u32 - s0) as u64 << 8 | 2u64);
                leave.insert(to, at);
                at
            },
        });
    }
    return to;
}

fn pair_rules_range(o: &mut ob::Obj, xs: &Vector<u32>, vs: &Vector<u32>, start: u32, end: u32) {
    let nx = xs.len() as u32;
    for k in start..end {
        let lo = if k < nx {
            xs[k as usize]
        } else {
            64 + vs[(k - nx) as usize]
        };
        o.cfi.push(0x05);
        ob::uleb(&mut o.cfi, lo);
        ob::uleb(&mut o.cfi, 3 + 2 * k);
        o.cfi.push(0x05);
        ob::uleb(&mut o.cfi, lo + 1);
        ob::uleb(&mut o.cfi, 4 + 2 * k);
    }
}

fn pair_rules(o: &mut ob::Obj, xs: &Vector<u32>, vs: &Vector<u32>) {
    pair_rules_range(o, xs, vs, 0, xs.len() as u32 + vs.len() as u32);
}

fn push_cu_span(o: &mut ob::Obj, sym: u32, off_w: u32, len_w: u32, compact: u32) {
    if len_w == 0 {
        return;
    }
    let off = off_w * 4;
    let sz = len_w * 4;
    let n = o.frames.len();
    if n != 0 {
        let prev = o.frames[n - 1];
        if prev.sym == sym && prev.compact == compact && prev.off + prev.size == off {
            o.frames.index_mut(n - 1).size += sz;
            return;
        }
    }
    o.frames.push(ob::OFrame { sym: sym, size: sz, cfi_at: 0, cfi_len: 0, compact: compact, off: off });
}

fn emit_stub_cu_spans(
    o: &mut ob::Obj,
    sym: u32,
    pl: u32,
    pro_fp_w: u32,
    noret_pro_w: u32,
    warm_enc: u32,
    enc: u32,
    stub_spans: &Vector<u64>,
) {
    for q in 0..stub_spans.len() {
        let sp = stub_spans[q];
        let off_w = pl + (sp >> 32) as u32;
        let len_w = (sp >> 8 & 0xFFFFFF) as u32;
        let kind = sp & 0xFF;
        if kind == 0 {
            push_cu_span(o, sym, off_w, len_w, warm_enc);
        } else if kind == 1 {
            let w0 = pro_fp_w.min(len_w);
            push_cu_span(o, sym, off_w, w0, warm_enc);
            push_cu_span(o, sym, off_w + w0, len_w - w0, enc);
        } else if kind == 2 {
            let c0 = ast::pick(len_w > 1, len_w - 1, 0u32);
            push_cu_span(o, sym, off_w, c0, enc);
            push_cu_span(o, sym, off_w + c0, len_w - c0, warm_enc);
        } else if kind == 4 {
            let w0 = noret_pro_w.min(len_w);
            push_cu_span(o, sym, off_w, w0, warm_enc);
            push_cu_span(o, sym, off_w + w0, len_w - w0, 0x04000000u32);
        } else {
            push_cu_span(o, sym, off_w, len_w, enc);
        }
    }
}

fn cfa_adv(cfi: &mut Vector<u8>, cur_w: &mut u32, target_w: u32) {
    if target_w <= *cur_w {
        return;
    }
    let d = target_w - *cur_w;
    if d < 64 {
        cfi.push((0x40 | d) as u8);
    } else {
        cfi.push(0x04);
        ob::w32(cfi, d);
    }
    *cur_w = target_w;
}

fn emit_sw_warm_cfa(o: &mut ob::Obj, total: u32, xs: &Vector<u32>, vs: &Vector<u32>) {
    o.cfi.push(0x0C);
    o.cfi.push(a::SP as u8);
    ob::uleb(&mut o.cfi, total);
    o.cfi.push(0x08);
    o.cfi.push(a::FP as u8);
    o.cfi.push(0x08);
    o.cfi.push(a::LR as u8);
    let nx = xs.len() as u32;
    for k in 0..nx + vs.len() as u32 {
        let lo = if k < nx {
            xs[k as usize]
        } else {
            64 + vs[(k - nx) as usize]
        };
        o.cfi.push(0x08);
        ob::uleb(&mut o.cfi, lo);
        o.cfi.push(0x08);
        ob::uleb(&mut o.cfi, lo + 1);
    }
}

fn emit_sw_framed_cfa(o: &mut ob::Obj, xs: &Vector<u32>, vs: &Vector<u32>) {
    o.cfi.push(0x0C);
    o.cfi.push(a::FP as u8);
    o.cfi.push(16);
    o.cfi.push(0x80 | a::FP as u8);
    o.cfi.push(2);
    o.cfi.push(0x80 | a::LR as u8);
    o.cfi.push(1);
    pair_rules(o, xs, vs);
}

fn emit_sw_pro_cfa(
    o: &mut ob::Obj,
    cur_w: &mut u32,
    start_w: u32,
    pro_fp_w: u32,
    total: u32,
    xs: &Vector<u32>,
    vs: &Vector<u32>,
) {
    if total == 0 {
        let npush = (xs.len() + vs.len()) as u32;
        cfa_adv(&mut o.cfi, cur_w, start_w + 1);
        o.cfi.push(0x0E);
        ob::uleb(&mut o.cfi, 16 + 16 * npush);
        if npush != 0 {
            cfa_adv(&mut o.cfi, cur_w, start_w + 1 + npush);
        }
        o.cfi.push(0x80 | a::FP as u8);
        o.cfi.push(2);
        o.cfi.push(0x80 | a::LR as u8);
        o.cfi.push(1);
        pair_rules(o, xs, vs);
        cfa_adv(&mut o.cfi, cur_w, start_w + pro_fp_w);
        o.cfi.push(0x0C);
        o.cfi.push(a::FP as u8);
        o.cfi.push(16);
    } else {
        cfa_adv(&mut o.cfi, cur_w, start_w + pro_fp_w);
        emit_sw_framed_cfa(o, xs, vs);
    }
}

fn shrink_rules(
    o: &mut ob::Obj,
    sym: u32,
    size: u32,
    pl: u32,
    ra: u32,
    end_w: u32,
    inlined_pro: bool,
    ins_ra: u32,
    pro_fp_w: u32,
    noret_pro_w: u32,
    total: u32,
    xs: &Vector<u32>,
    vs: &Vector<u32>,
    inline_leaves: &Vector<u32>,
    stub_spans: &Vector<u64>,
) {
    let c0 = o.cfi.len() as u32;
    let empty_u32 = Vector::<u32>::new();
    let mut cur_w: u32 = 0;
    if pl != 0 {
        cfa_adv(&mut o.cfi, &mut cur_w, pl);
        o.cfi.push(0x0E);
        ob::uleb(&mut o.cfi, total);
    }
    let mut state: u8 = 0; // 0 = warm, 1 = full framed (with CSRs), 2 = noret framed (FP/LR only)
    if inlined_pro {
        emit_sw_pro_cfa(o, &mut cur_w, pl + ins_ra, pro_fp_w, total, xs, vs);
        state = 1;
    } else if end_w > ra {
        cfa_adv(&mut o.cfi, &mut cur_w, pl + ra);
        emit_sw_framed_cfa(o, xs, vs);
        state = 1;
    }
    for iq in 0..inline_leaves.len() {
        let b_at = inline_leaves[iq];
        let off_w = pl + b_at;
        if state != 1 {
            cfa_adv(&mut o.cfi, &mut cur_w, off_w);
            emit_sw_framed_cfa(o, xs, vs);
        }
        cfa_adv(&mut o.cfi, &mut cur_w, off_w);
        emit_sw_warm_cfa(o, total, xs, vs);
        state = 0;
        if b_at + 1 < end_w {
            cfa_adv(&mut o.cfi, &mut cur_w, off_w + 1);
            emit_sw_framed_cfa(o, xs, vs);
            state = 1;
        }
    }
    for q in 0..stub_spans.len() {
        let sp = stub_spans[q];
        let off_w = pl + (sp >> 32) as u32;
        let len_w = (sp >> 8 & 0xFFFFFF) as u32;
        let kind = sp & 0xFF;
        if kind == 0 {
            if state != 0 {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w);
                emit_sw_warm_cfa(o, total, xs, vs);
                state = 0;
            }
        } else if kind == 1 {
            if state != 0 {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w);
                emit_sw_warm_cfa(o, total, xs, vs);
            }
            emit_sw_pro_cfa(o, &mut cur_w, off_w, pro_fp_w.min(len_w), total, xs, vs);
            state = 1;
        } else if kind == 2 {
            if state != 1 {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w);
                emit_sw_framed_cfa(o, xs, vs);
            }
            if len_w > 1 {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w + len_w - 1);
            } else {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w);
            }
            emit_sw_warm_cfa(o, total, xs, vs);
            state = 0;
        } else if kind == 4 {
            if state != 0 {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w);
                emit_sw_warm_cfa(o, total, xs, vs);
            }
            emit_sw_pro_cfa(o, &mut cur_w, off_w, noret_pro_w.min(len_w), total, &empty_u32, &empty_u32);
            state = 2;
        } else if state != 1 {
            cfa_adv(&mut o.cfi, &mut cur_w, off_w);
            emit_sw_framed_cfa(o, xs, vs);
            state = 1;
        }
    }
    o.frames.push(ob::OFrame { sym: sym, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, compact: 0, off: 0 });
}

fn emit_per_csr_cold_same(o: &mut ob::Obj, xs: &Vector<u32>, vs: &Vector<u32>, w_np: u32) {
    let nx = xs.len() as u32;
    let np = nx + vs.len() as u32;
    for k in w_np..np {
        let lo = if k < nx {
            xs[k as usize]
        } else {
            64 + vs[(k - nx) as usize]
        };
        o.cfi.push(0x08);
        ob::uleb(&mut o.cfi, lo);
        o.cfi.push(0x08);
        ob::uleb(&mut o.cfi, lo + 1);
    }
}

fn emit_per_csr_cold_save(o: &mut ob::Obj, xs: &Vector<u32>, vs: &Vector<u32>, w_np: u32) {
    let nx = xs.len() as u32;
    let np = nx + vs.len() as u32;
    for k in w_np..np {
        let lo = if k < nx {
            xs[k as usize]
        } else {
            64 + vs[(k - nx) as usize]
        };
        o.cfi.push(0x05);
        ob::uleb(&mut o.cfi, lo);
        ob::uleb(&mut o.cfi, 3 + 2 * k);
        o.cfi.push(0x05);
        ob::uleb(&mut o.cfi, lo + 1);
        ob::uleb(&mut o.cfi, 4 + 2 * k);
    }
}

fn per_csr_rules(
    o: &mut ob::Obj,
    sym: u32,
    size: u32,
    pl: u32,
    ra: u32,
    end_w: u32,
    inlined_pro: bool,
    ins_ra: u32,
    top: u32,
    xs: &Vector<u32>,
    vs: &Vector<u32>,
    w_np: u32,
    inline_leaves: &Vector<u32>,
    stub_spans: &Vector<u64>,
) {
    let c0 = o.cfi.len() as u32;
    let nx = xs.len() as u32;
    let np = nx + vs.len() as u32;
    let mut cur_w: u32 = 0;
    cfa_adv(&mut o.cfi, &mut cur_w, 1);
    o.cfi.push(0x0E);
    ob::uleb(&mut o.cfi, top);
    cfa_adv(&mut o.cfi, &mut cur_w, 2);
    o.cfi.push(0x80 | a::FP as u8);
    o.cfi.push(2);
    o.cfi.push(0x80 | a::LR as u8);
    o.cfi.push(1);
    cfa_adv(&mut o.cfi, &mut cur_w, 3);
    o.cfi.push(0x0C);
    o.cfi.push(a::FP as u8);
    o.cfi.push(16);
    if w_np != 0 {
        cfa_adv(&mut o.cfi, &mut cur_w, 3 + w_np);
        pair_rules_range(o, xs, vs, 0, w_np);
    }
    if inlined_pro {
        for k in w_np..np {
            cfa_adv(&mut o.cfi, &mut cur_w, pl + ins_ra + (k - w_np) + 1);
            let lo = if k < nx {
                xs[k as usize]
            } else {
                64 + vs[(k - nx) as usize]
            };
            o.cfi.push(0x05);
            ob::uleb(&mut o.cfi, lo);
            ob::uleb(&mut o.cfi, 3 + 2 * k);
            o.cfi.push(0x05);
            ob::uleb(&mut o.cfi, lo + 1);
            ob::uleb(&mut o.cfi, 4 + 2 * k);
        }
    } else {
        cfa_adv(&mut o.cfi, &mut cur_w, pl + ra);
        emit_per_csr_cold_save(o, xs, vs, w_np);
    }
    let mut in_cold = true;
    for iq in 0..inline_leaves.len() {
        let b_at = inline_leaves[iq];
        let off_w = pl + b_at;
        if !in_cold {
            cfa_adv(&mut o.cfi, &mut cur_w, off_w);
            emit_per_csr_cold_save(o, xs, vs, w_np);
        }
        cfa_adv(&mut o.cfi, &mut cur_w, off_w);
        emit_per_csr_cold_same(o, xs, vs, w_np);
        in_cold = false;
        if b_at + 1 < end_w {
            cfa_adv(&mut o.cfi, &mut cur_w, off_w + 1);
            emit_per_csr_cold_save(o, xs, vs, w_np);
            in_cold = true;
        }
    }
    for q in 0..stub_spans.len() {
        let sp = stub_spans[q];
        let off_w = pl + (sp >> 32) as u32;
        let len_w = (sp >> 8 & 0xFFFFFF) as u32;
        let kind = sp & 0xFF;
        if kind == 0 {
            if in_cold {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w);
                emit_per_csr_cold_same(o, xs, vs, w_np);
                in_cold = false;
            }
        } else if kind == 1 {
            if in_cold {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w);
                emit_per_csr_cold_same(o, xs, vs, w_np);
            }
            for k in w_np..np {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w + (k - w_np) + 1);
                let lo = if k < nx {
                    xs[k as usize]
                } else {
                    64 + vs[(k - nx) as usize]
                };
                o.cfi.push(0x05);
                ob::uleb(&mut o.cfi, lo);
                ob::uleb(&mut o.cfi, 3 + 2 * k);
                o.cfi.push(0x05);
                ob::uleb(&mut o.cfi, lo + 1);
                ob::uleb(&mut o.cfi, 4 + 2 * k);
            }
            in_cold = true;
        } else if kind == 2 {
            if !in_cold {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w);
                emit_per_csr_cold_save(o, xs, vs, w_np);
            }
            cfa_adv(&mut o.cfi, &mut cur_w, off_w + ast::pick(len_w > 1, len_w - 1, 0u32));
            emit_per_csr_cold_same(o, xs, vs, w_np);
            in_cold = false;
        } else if !in_cold {
            cfa_adv(&mut o.cfi, &mut cur_w, off_w);
            emit_per_csr_cold_save(o, xs, vs, w_np);
            in_cold = true;
        }
    }
    o.frames.push(ob::OFrame { sym: sym, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, compact: 0, off: 0 });
}

const fn writes_x16(code: &Vector<u32>, from: usize, to: usize) bool {
    let x16 = 1u64 << a::IP0 as u64;
    for k in from..to {
        let mi = mir::decode_minst(code[k], 0, false);
        if (mi.fl & (mir::MF_CALL | mir::MF_BRANCH | mir::MF_VOL)) != 0 || mi.op == mir::MO_OTHER || (mi.wr & x16) != 0 {
            return true;
        }
    }
    return false;
}

const fn touches_r_or_x16(code: &Vector<u32>, from: usize, to: usize, r: u8) bool {
    let x16 = 1u64 << a::IP0 as u64;
    let rbit = 1u64 << r as u64;
    for k in from..to {
        let mi = mir::decode_minst(code[k], 0, false);
        if (mi.fl & (mir::MF_CALL | mir::MF_BRANCH | mir::MF_VOL)) != 0 || mi.op == mir::MO_OTHER || (mi.wr & x16) != 0 || ((mi.rd | mi.wr) & rbit) != 0 {
            return true;
        }
    }
    return false;
}

pub(module) fn leaf_rules(o: &mut ob::Obj, sym: u32, size: u32, xs: &Vector<u32>, vs: &Vector<u32>, pl: u32, local: u32) {
    let c0 = o.cfi.len() as u32;
    let nx = xs.len() as u32;
    let npush = nx + vs.len() as u32;
    if npush != 0 {
        o.cfi.push(0x40 | 1);
        o.cfi.push(0x0E);
        ob::uleb(&mut o.cfi, 16 * npush);
        if npush > 1 {
            o.cfi.push((0x40 | npush - 1) as u8);
        }
    }
    for k in 0..npush {
        let lo = if k < nx {
            xs[k as usize]
        } else {
            64 + vs[(k - nx) as usize]
        };
        o.cfi.push(0x05);
        ob::uleb(&mut o.cfi, lo);
        ob::uleb(&mut o.cfi, 2 * k + 1);
        o.cfi.push(0x05);
        ob::uleb(&mut o.cfi, lo + 1);
        ob::uleb(&mut o.cfi, 2 * k + 2);
    }
    if local != 0 {
        let d = pl - npush;
        if d < 64 {
            o.cfi.push((0x40 | d) as u8);
        } else {
            o.cfi.push(0x02);
            o.cfi.push(d as u8);
        }
        o.cfi.push(0x0E);
        ob::uleb(&mut o.cfi, 16 * npush + local);
    }
    o.frames.push(ob::OFrame { sym: sym, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, compact: 0 });
}
