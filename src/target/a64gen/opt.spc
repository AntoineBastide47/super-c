// ARM64 codegen post-emission peepholes, MIR driver, block layout, tail merging, and outlining.
import target::a64gen::core as *;
import target::a64gen::scalar as *;
import target::a64gen::ctrl_finish as *;
import lir::ir as *;
import codegen::live as lv;
import codegen::postcfg as pcfg;
import codegen::postreg as pr;
import codegen::place;
import codegen::place as *;
import codegen::gen_core as gc;
import codegen::obj as ob;
import target::a64 as a;
import target::a64mir as mir;
import target::a64tab as atab;
import codegen::abi as ab;
import ast::ast as ast;

// Intra-block physical-register value tracker used during ARM64 emission to
// elide redundant `mov`, immediate materializations, `adrp`+`add` symbol loads,
// and upper-bit zero-extensions. Reset at every branch target or barrier.
pub(module) struct RegTrack {
    pub(module) eq_mask: u32, // Bitmask of GP regs (`x0..x30`) known equal to another reg (`eq_src`)
    pub(module) k_mask: u32, // Bitmask of GP regs holding a known 64-bit constant (`k_val`)
    pub(module) sym_mask: u32, // Bitmask of GP regs holding a known symbol+addend address
    pub(module) zbits: [u8; 32], // Guaranteed-zero upper bit width (e.g., 32 after 32-bit W-reg write)
    pub(module) eq_src: [u8; 32], // Canonical source GP register when `eq_mask` bit is set
    pub(module) k_val: [u64; 31], // Known constant value per GP register
    pub(module) sym_id: [u32; 31], // Object symbol index when `sym_mask` bit is set
    pub(module) sym_add: [i64; 31], // Signed addend paired with `sym_id`
}

extend RegTrack {
    pub(module) const fn reset(self: &mut Self) {
        self.eq_mask = 0;
        self.k_mask = 0;
        self.sym_mask = 0;
        self.zbits = [0; 32];
    }

    const fn kill_reg(self: &mut Self, r: u32) {
        if r >= 31 {
            return;
        }
        let b = 1u32 << r;
        self.eq_mask &= ~b;
        self.k_mask &= ~b;
        self.sym_mask &= ~b;
        self.zbits[r as usize] = 0;
        let mut m = self.eq_mask;
        while m != 0 {
            let j = m.trailing_zeros();
            m &= m - 1;
            if self.eq_src[j] as u32 == r {
                self.eq_mask &= ~(1u32 << j as u32);
            }
        }
    }

    pub(module) const fn regs_equal(self: &Self, a: u8, b: u8) bool {
        if a == b {
            return true;
        }
        let am = (self.eq_mask & 1u32 << a as u32) != 0;
        let bm = (self.eq_mask & 1u32 << b as u32) != 0;
        if am && self.eq_src[a as usize] == b || bm && self.eq_src[b as usize] == a || am && bm && self.eq_src[a as usize] == self.eq_src[b as usize] {
            return true;
        }
        return (self.k_mask & 1u32 << a as u32) != 0 && (self.k_mask & 1u32 << b as u32) != 0 && self.k_val[a as usize] == self.k_val[b as usize];
    }

    // Advance `RegTrack` state across one emitted ARM64 instruction word `w`:
    // updates known register equalities, constants, zero-extended upper widths,
    // and invalidates clobbered registers (preserving CSRs across direct `bl`).
    pub(module) const fn step(self: &mut Self, w: u32) {
        // Branches and calls: conditional branches leave state untouched; `bl` kills caller-saved regs.
        if (w & 0x1C000000) == 0x14000000 {
            if (w & 0xFF000010) == 0x54000000 || (w & 0x7E000000) == 0x34000000 || (w & 0x7E000000) == 0x36000000 {
                return;
            }
            if (w & 0xFC000000) == 0x94000000 {
                let csr_keep: u32 = 0x1FF80000u32;
                self.k_mask &= csr_keep;
                self.sym_mask &= csr_keep;
                self.eq_mask &= csr_keep;
                let mut m = self.eq_mask;
                while m != 0 {
                    let j = m.trailing_zeros();
                    m &= m - 1;
                    let s = self.eq_src[j] as u32;
                    if s < 19 || s > 28 {
                        self.eq_mask &= ~(1u32 << j as u32);
                    }
                }
                for r in 0..19usize {
                    self.zbits[r] = 0;
                }
                self.zbits[29] = 0;
                self.zbits[30] = 0;
                self.zbits[31] = 0;
                return;
            }
            self.reset();
            return;
        }
        if (w & 0x1FE00410) == 0x1A400000 {
            return;
        }
        // Loads and stores: update `zbits` for sub-word unsigned loads, kill destination registers.
        if (w & 0x0A000000) == 0x08000000 {
            if (w & 0x3BC00000) == 0x39000000 || (w & 0x3BE00C00) == 0x38000000 || (w & 0x3BE00C00) == 0x38200800 || (w & 0x3BC00000) == 0x29000000 {
                return;
            }
            if (w & 0x38000000) == 0x28000000 {
                if (w & 0x01800000) != 0x01000000 && (w & 0x01800000) != 0 {
                    self.kill_reg(w >> 5 & 31);
                }
                if (w & 0x00400000) != 0 && (w & 0x04000000) == 0 {
                    let rt = w & 31;
                    let rt2 = w >> 10 & 31;
                    self.kill_reg(rt);
                    self.kill_reg(rt2);
                    if w >> 30 == 0 {
                        if rt < 31 {
                            self.zbits[rt as usize] = 32;
                        }
                        if rt2 < 31 {
                            self.zbits[rt2 as usize] = 32;
                        }
                    }
                }
                return;
            }
            if (w & 0x3B000000) == 0x39000000 || (w & 0x3B200C00) == 0x38000000 || (w & 0x3B200C00) == 0x38200800 || (w & 0x3B200400) == 0x38000400 {
                if (w & 0x3B200400) == 0x38000400 {
                    self.kill_reg(w >> 5 & 31);
                }
                if (w & 0x04000000) == 0 {
                    let opc = w >> 22 & 3;
                    if opc != 0 {
                        let rd = w & 31;
                        self.kill_reg(rd);
                        if rd < 31 && opc == 1 {
                            let sz = w >> 30;
                            if sz == 0 {
                                self.zbits[rd as usize] = 8;
                            } else if sz == 1 {
                                self.zbits[rd as usize] = 16;
                            } else if sz == 2 {
                                self.zbits[rd as usize] = 32;
                            }
                        }
                    }
                }
                return;
            }
            if (w & 0x3FFFFC00) == 0x089FFC00 {
                return;
            }
            if (w & 0x3FFFFC00) == 0x38BFC000 || (w & 0x3FFFFC00) == 0x08DFFC00 {
                let rd = w & 31;
                self.kill_reg(rd);
                if rd < 31 {
                    let sz = w >> 30;
                    if sz == 0 {
                        self.zbits[rd as usize] = 8;
                    } else if sz == 1 {
                        self.zbits[rd as usize] = 16;
                    } else if sz == 2 {
                        self.zbits[rd as usize] = 32;
                    }
                }
                return;
            }
            self.reset();
            return;
        }
        // Immediate data-processing (`add`/`sub`, `movz`/`movn`/`movk`, `adrp`, bitfield): fold constants and `zbits`.
        if (w & 0x1C000000) == 0x10000000 {
            if (w & 0x1F000000) == 0x10000000 {
                self.kill_reg(w & 31);
                return;
            }
            if (w & 0x1F800000) == 0x12800000 {
                let sf = (w & 0x80000000) != 0;
                let opc = w >> 29 & 3;
                let hw = w >> 21 & 3;
                let imm16 = w >> 5 & 0xFFFF;
                let rd = w & 31;
                let old_z = if rd < 31 {
                    self.zbits[rd as usize]
                } else {
                    0u8
                };
                let old_k = rd < 31 && (self.k_mask & 1u32 << rd) != 0;
                let old_v = if old_k {
                    self.k_val[rd as usize]
                } else {
                    0u64
                };
                self.kill_reg(rd);
                if rd < 31 {
                    let shift = (hw * 16) as u64;
                    if opc == 2 {
                        let val = imm16 as u64 << shift;
                        self.k_mask |= 1u32 << rd;
                        self.k_val[rd as usize] = val;
                        self.zbits[rd as usize] = bits_width(val);
                    } else if opc == 0 {
                        let mut val = ~(imm16 as u64 << shift);
                        if !sf {
                            val &= 0xFFFFFFFF;
                        }
                        self.k_mask |= 1u32 << rd;
                        self.k_val[rd as usize] = val;
                        self.zbits[rd as usize] = bits_width(val);
                    } else if opc == 3 {
                        if old_k {
                            let mut val = old_v & ~(0xFFFFu64 << shift) | imm16 as u64 << shift;
                            if !sf {
                                val &= 0xFFFFFFFF;
                            }
                            self.k_mask |= 1u32 << rd;
                            self.k_val[rd as usize] = val;
                            self.zbits[rd as usize] = bits_width(val);
                        } else {
                            let kw = bits_width(imm16 as u64 << shift);
                            self.zbits[rd as usize] = if sf {
                                zbits_max(old_z, kw)
                            } else {
                                zbits_max(zbits_clamp32(old_z), kw)
                            };
                        }
                    }
                }
                return;
            }
            if (w & 0x1F800000) == 0x12000000 {
                let sf = (w & 0x80000000) != 0;
                let opc = w >> 29 & 3;
                let nrs = w >> 10 & 0x1FFF;
                let rn = w >> 5 & 31;
                let rd = w & 31;
                let zn = if rn < 31 {
                    self.zbits[rn as usize]
                } else {
                    1u8
                };
                self.kill_reg(rd);
                if rd < 31 {
                    switch atab::bitmask_value(nrs, sf) {
                        Some(imm) => {
                            let iw = bits_width(imm);
                            if opc == 0 || opc == 3 {
                                self.zbits[rd as usize] = zbits_min(zn, iw);
                            } else if rn == 31 {
                                self.k_mask |= 1u32 << rd;
                                self.k_val[rd as usize] = imm;
                                self.zbits[rd as usize] = iw;
                            } else {
                                self.zbits[rd as usize] = if sf {
                                    zbits_max(zn, iw)
                                } else {
                                    zbits_max(zbits_clamp32(zn), iw)
                                };
                            }
                        },
                        None => {
                            if !sf {
                                self.zbits[rd as usize] = 32;
                            }
                        },
                    }
                }
                return;
            }
            if (w & 0x1F800000) == 0x13000000 {
                let sf = (w & 0x80000000) != 0;
                let opc = w >> 29 & 3;
                let immr = w >> 16 & 0x3F;
                let imms = w >> 10 & 0x3F;
                let rn = w >> 5 & 31;
                let rd = w & 31;
                let zn = if rn < 31 {
                    self.zbits[rn as usize]
                } else {
                    1u8
                };
                self.kill_reg(rd);
                if rd < 31 {
                    let regsize: u32 = ast::pick(sf, 64u32, 32u32);
                    if opc == 2 && immr < regsize && imms < regsize {
                        if imms >= immr {
                            let mut ew = imms - immr + 1;
                            if zn != 0 {
                                let nw = if immr >= zn as u32 {
                                    1u32
                                } else {
                                    zn as u32 - immr
                                };
                                if nw < ew {
                                    ew = nw;
                                }
                            }
                            self.zbits[rd as usize] = if ew >= 64 {
                                0u8
                            } else {
                                ew as u8
                            };
                        } else {
                            let mut src_w = imms + 1;
                            if zn != 0 && zn < src_w {
                                src_w = zn;
                            }
                            let ew = regsize - immr + src_w;
                            let ew2 = ast::pick(ew > regsize, regsize, ew);
                            self.zbits[rd as usize] = if ew2 >= 64 {
                                0u8
                            } else {
                                ew2 as u8
                            };
                        }
                    } else if !sf {
                        self.zbits[rd as usize] = 32;
                    }
                }
                return;
            }
            let rd = w & 31;
            self.kill_reg(rd);
            if rd < 31 && (w & 0x80000000) == 0 {
                self.zbits[rd as usize] = 32;
            }
            return;
        }
        // Register data-processing (`mov`, ALU, shifts, `csel`, mul/div): track equalities and `zbits`.
        if (w & 0x0E000000) == 0x0A000000 {
            if (w & 0xFFE0FFE0) == 0xAA0003E0 {
                let rd = w & 31;
                let rm = w >> 16 & 31;
                if rd < 31 {
                    if rm == 31 {
                        self.kill_reg(rd);
                        self.k_mask |= 1u32 << rd;
                        self.k_val[rd as usize] = 0;
                        self.zbits[rd as usize] = 1;
                    } else if rd != rm {
                        let km = (self.k_mask & 1u32 << rm) != 0;
                        let kv = self.k_val[rm as usize];
                        let sm = (self.sym_mask & 1u32 << rm) != 0;
                        let sid = self.sym_id[rm as usize];
                        let sadd = self.sym_add[rm as usize];
                        let zb = self.zbits[rm as usize];
                        self.kill_reg(rd);
                        self.eq_mask |= 1u32 << rd;
                        self.eq_src[rd as usize] = rm as u8;
                        if km {
                            self.k_mask |= 1u32 << rd;
                            self.k_val[rd as usize] = kv;
                        }
                        if sm {
                            self.sym_mask |= 1u32 << rd;
                            self.sym_id[rd as usize] = sid;
                            self.sym_add[rd as usize] = sadd;
                        }
                        self.zbits[rd as usize] = zb;
                    }
                }
                return;
            }
            if (w & 0xFFE0FFE0) == 0x2A0003E0 {
                let rd = w & 31;
                let rm = w >> 16 & 31;
                if rd < 31 {
                    if rm == 31 {
                        self.kill_reg(rd);
                        self.k_mask |= 1u32 << rd;
                        self.k_val[rd as usize] = 0;
                        self.zbits[rd as usize] = 1;
                    } else {
                        let zm = self.zbits[rm as usize];
                        if zm != 0 && zm <= 32 {
                            if rd != rm {
                                let km = (self.k_mask & 1u32 << rm) != 0;
                                let kv = self.k_val[rm as usize];
                                self.kill_reg(rd);
                                self.eq_mask |= 1u32 << rd;
                                self.eq_src[rd as usize] = rm as u8;
                                if km {
                                    self.k_mask |= 1u32 << rd;
                                    self.k_val[rd as usize] = kv;
                                }
                                self.zbits[rd as usize] = zm;
                            }
                        } else {
                            self.kill_reg(rd);
                            self.zbits[rd as usize] = 32;
                        }
                    }
                }
                return;
            }
            if (w & 0x7FFF0FE0) == 0x1A9F07E0 {
                let rd = w & 31;
                self.kill_reg(rd);
                if rd < 31 {
                    self.zbits[rd as usize] = 1;
                }
                return;
            }
            if (w & 0x7FE00C00) == 0x1A800000 {
                let sf = (w & 0x80000000) != 0;
                let rd = w & 31;
                let rn = w >> 5 & 31;
                let rm = w >> 16 & 31;
                let zn = if rn < 31 {
                    self.zbits[rn as usize]
                } else {
                    1u8
                };
                let zm = if rm < 31 {
                    self.zbits[rm as usize]
                } else {
                    1u8
                };
                self.kill_reg(rd);
                if rd < 31 {
                    let z = zbits_max(zn, zm);
                    self.zbits[rd as usize] = if sf {
                        z
                    } else {
                        zbits_clamp32(z)
                    };
                }
                return;
            }
            if (w & 0x1FE0FC00) == 0x0A000000 {
                let sf = (w & 0x80000000) != 0;
                let opc = w >> 29 & 3;
                let rd = w & 31;
                let rn = w >> 5 & 31;
                let rm = w >> 16 & 31;
                let zn = if rn < 31 {
                    self.zbits[rn as usize]
                } else {
                    1u8
                };
                let zm = if rm < 31 {
                    self.zbits[rm as usize]
                } else {
                    1u8
                };
                self.kill_reg(rd);
                if rd < 31 {
                    let z = if opc == 0 || opc == 3 {
                        zbits_min(zn, zm)
                    } else {
                        zbits_max(zn, zm)
                    };
                    self.zbits[rd as usize] = if sf {
                        z
                    } else {
                        zbits_clamp32(z)
                    };
                }
                return;
            }
            let rd = w & 31;
            self.kill_reg(rd);
            if rd < 31 && (w & 0x80000000) == 0 {
                self.zbits[rd as usize] = 32;
            }
            return;
        }
        self.kill_reg(w & 31);
    }
}

const fn decode_ldst(w: u32) (bool, u32, bool, u32, u32, i32) {
    let uimm = (w & 0x3B000000) == 0x39000000;
    let unsc = (w & 0x3B200C00) == 0x38000000;
    if !uimm && !unsc {
        return (false, 0, false, 0, 0, 0);
    }
    let sz = w >> 30;
    let v = (w & 0x04000000) != 0;
    let opc = w >> 22 & 3;
    let rn = w >> 5 & 31;
    let rt = w & 31;
    let mut kind: u32 = 0;
    let mut load = false;
    let mut shift: u32 = sz;
    if !v {
        if opc == 0 {
            kind = sz;
            load = false;
        } else if opc == 1 {
            kind = sz;
            load = true;
        } else {
            return (false, 0, false, 0, 0, 0);
        }
    } else if sz == 0 && (opc == 2 || opc == 3) {
        kind = a::M_VQ;
        load = opc == 3;
        shift = 4;
    } else if opc == 0 || opc == 1 {
        kind = a::M_VB + sz;
        load = opc == 1;
    } else {
        return (false, 0, false, 0, 0, 0);
    }
    let off = if uimm {
        ((w >> 10 & 0xFFF) << shift) as i32
    } else {
        sext_bits(w >> 12 & 0x1FF, 9)
    };
    return (true, kind, load, rt, rn, off);
}

const fn decode_stp_signed(w: u32) (bool, u32, u32, u32, u32, i32) {
    if (w & 0x3BC00000) != 0x29000000 {
        return (false, 0, 0, 0, 0, 0);
    }
    let opc = w >> 30;
    let v = (w & 0x04000000) != 0;
    let kind = if !v && opc == 0 {
        a::M_W
    } else if !v && opc == 2 {
        a::M_X
    } else if v && opc == 0 {
        a::M_VS
    } else if v && opc == 1 {
        a::M_VD
    } else if v && opc == 2 {
        a::M_VQ
    } else {
        return (false, 0, 0, 0, 0, 0);
    };
    let imm7 = sext_bits(w >> 15 & 0x7F, 7);
    let off = imm7 << a::msize(kind) as i32;
    return (true, kind, w & 31, w >> 10 & 31, w >> 5 & 31, off);
}

const fn pairable_kind(m: u32) bool {
    return m == a::M_W || m == a::M_X || m == a::M_VS || m == a::M_VD || m == a::M_VQ;
}

// Suppress `ldp` across a narrower overlapping store to avoid ~15-cycle partial store-to-load forwarding stalls.
const fn peep_store_fwd_hazard(out: []u32, seg_start: usize, last: usize, rn: u32, lo: i32, pair_size: i32) bool {
    let hi = lo + pair_size;
    let mut k = last;
    let mut budget: u32 = 16;
    while k > seg_start && budget != 0 {
        k -= 1;
        budget -= 1;
        let pw = out[k];
        let (ok, pm, pload, _, prn, poff) = decode_ldst(pw);
        if ok && !pload {
            if prn == rn {
                let psize = 1i32 << a::msize(pm) as i32;
                if poff < hi && lo < poff + psize {
                    return !(poff == lo && psize == pair_size);
                }
            }
            continue;
        }
        let (sp_ok, sm, _, _, srn, soff) = decode_stp_signed(pw);
        if sp_ok {
            if srn == rn {
                let ssize = 2 * (1i32 << a::msize(sm) as i32);
                if soff < hi && lo < soff + ssize {
                    return !(soff == lo && ssize == pair_size);
                }
            }
            continue;
        }
        if (pw & 0xFC000000) == 0x94000000 || (pw & 0xFFFFFC1F) == 0xD63F0000 {
            return false;
        }
        if rn == 31 {
            if (pw & 0x7F80001F) == 0x1100001F || (pw & 0x7F80001F) == 0x5100001F {
                return false;
            }
        } else if (pw & 31) == rn && (is_pure_gp_alu(pw) || ok && pload || (pw & 0x3BC00000) == 0x29400000) {
            return false;
        }
    }
    return false;
}

const fn is_pure_gp_alu(w: u32) bool {
    if (w & 31) >= 31 {
        return false;
    }
    return (w & 0x1F800000) == 0x11000000 || (w & 0x1F800000) == 0x12000000 || (w & 0x1F800000) == 0x12800000 || (w & 0x1F800000) == 0x13000000 || (w & 0x1F000000) == 0x0A000000 || (w & 0x1F000000) == 0x0B000000;
}

const fn overwrites_without_reading(w: u32, r: u32) bool {
    if (w & 31) != r {
        return false;
    }
    if (w & 0x7FE0FFE0) == 0x2A0003E0 {
        return (w >> 16 & 31) != r;
    }
    if (w & 0x3F800000) == 0x12800000 {
        return true;
    }
    if (w & 0x1F800000) == 0x11000000 || (w & 0x1F800000) == 0x12000000 {
        return (w >> 5 & 31) != r;
    }
    if (w & 0x1F800000) == 0x13000000 && (w >> 29 & 3) != 1 {
        return (w >> 5 & 31) != r;
    }
    if (w & 0x1F000000) == 0x0A000000 || (w & 0x1F000000) == 0x0B000000 || (w & 0x1FE00000) == 0x1A800000 {
        return (w >> 5 & 31) != r && (w >> 16 & 31) != r;
    }
    if ((w & 0x3B000000) == 0x39000000 || (w & 0x3B200C00) == 0x38000000) && (w & 0x04000000) == 0 && (w & 0x00C00000) != 0 && (w & 0xC0C00000) != 0xC0C00000 {
        return (w >> 5 & 31) != r;
    }
    return false;
}
extend Gen {
    const fn is_redundant_op(tr: &RegTrack, w: u32) bool {
        let rd = w & 31;
        if rd < 31 {
            let zb = tr.zbits[rd as usize];
            let rn = w >> 5 & 31;
            if rd == rn && ((w & 0xFFFFFC00) == 0x53001C00 && zb != 0 && zb <= 8 || (w & 0xFFFFFC00) == 0x53003C00 && zb != 0 && zb <= 16) {
                return true;
            }
            let rm = w >> 16 & 31;
            if (w & 0xFFE0FFE0) == 0xAA0003E0 && (rd == rm || rm < 31 && tr.regs_equal(rd as u8, rm as u8)) {
                return true;
            }
            if (w & 0xFFE0FFE0) == 0x2A0003E0 && (rd == rm || rm < 31 && tr.regs_equal(rd as u8, rm as u8)) && zb != 0 && zb <= 32 {
                return true;
            }
        }
        if (w & 0xFFE0FC00) == 0x4EA01C00 {
            let rn = w >> 5 & 31;
            let rm = w >> 16 & 31;
            if rd == rn && rd == rm {
                return true;
            }
        }
        return false;
    }

    // Fast pre-MIR linear peephole over `self.code`: marks branch targets and
    // pinned words (`rels`, `fix`, `epi`, `tails`, `vol_ranges`, jump tables),
    // eliminates redundant `mov`/zero-ext/duplicate-compare patterns, and compacts
    // surviving words via `apply_code_remap`.
    pub(module) fn peephole(self: &mut Self) {
        // Phase 1: classify branch targets, fixups, relocations, and pinned words.
        let n = self.code.len();
        if n < 2 || (self.cr.opf & lv::OP_ASM) != 0 {
            return;
        }
        fill(&mut self.p_flags, n, 0u8);
        fill(&mut self.p_remap, n + 1, 0u32);
        self.p_out.truncate(0);
        self.p_pin.truncate(0);
        self.p_src.truncate(0);
        self.p_ibr.truncate(0);
        self.p_iadr.truncate(0);

        for k in 0..self.cr.blk_at.len() {
            let at = self.cr.blk_at[k];
            if at != NONE && at as usize < n {
                self.p_flags[at as usize] |= PF_TARGET;
            }
        }
        if self.cr.fat != NONE && self.cr.fat as usize < n {
            self.p_flags[self.cr.fat as usize] |= PF_TARGET;
        }
        for q in 0..self.cr.rels.len() {
            let at = self.cr.rels[q].at as usize;
            if at < n {
                self.p_flags[at] |= PF_PIN;
            }
        }
        for q in 0..self.cr.fix.len() {
            let w = (self.cr.fix[q] >> 32) as usize;
            if w < n {
                self.p_flags[w] |= PF_PIN | PF_FIXUP;
            }
        }
        for q in 0..self.cr.epi.len() {
            let w = self.cr.epi[q] as usize;
            if w < n {
                self.p_flags[w] |= PF_PIN | PF_FIXUP;
            }
        }
        for q in 0..self.cr.tails.len() {
            let w = (self.cr.tails[q] >> 32) as usize;
            if w < n {
                self.p_flags[w] |= PF_PIN | PF_FIXUP;
            }
        }
        for q in 0..self.vol_ranges.len() {
            let r = self.vol_ranges[q];
            let lo = (r >> 32) as usize;
            let hi = (r & 0xFFFFFFFF) as usize;
            let mut j = lo;
            while j < hi && j < n {
                self.p_flags[j] |= PF_PIN | PF_VOL;
                j += 1;
            }
        }
        for q in 0..self.no_ldp.len() {
            let w = self.no_ldp[q] as usize;
            if w < n {
                self.p_flags[w] |= PF_NO_LDP;
            }
        }
        for q in 0..self.cjt_hdr.len() {
            let aw = (self.cjt_hdr[q] >> 32) as usize;
            if aw < n {
                self.p_flags[aw] |= PF_PIN | PF_FIXUP;
            }
            if aw + 1 < n {
                self.p_flags[aw + 1] |= PF_PIN;
            }
        }
        for q in 0..self.cjt_ent.len() {
            let e = self.cjt_ent[q];
            if (e & CJT_CODE) != 0 {
                let tw = (e & ~CJT_CODE) as usize;
                if tw < n {
                    self.p_flags[tw] |= PF_TARGET;
                }
            } else if e as usize < self.cr.blk_at.len() {
                let at = self.cr.blk_at[e as usize];
                if at != NONE && at as usize < n {
                    self.p_flags[at as usize] |= PF_TARGET;
                }
            }
        }
        for i in 0..n {
            let fl = self.p_flags[i];
            if (fl & PF_FIXUP) != 0 {
                continue;
            }
            let w = self.code[i];
            if (w & 0xFC000000) == 0x14000000 && (fl & PF_PIN) == 0 {
                let tgt = i as i64 + sext_bits(w & 0x3FFFFFF, 26) as i64;
                self.p_flags[i] |= PF_PIN;
                if tgt >= 0 && tgt < n as i64 {
                    self.p_flags[tgt as usize] |= PF_TARGET;
                }
                self.p_ibr.push((i as u32, tgt));
            } else if (w & 0xFF000010) == 0x54000000 || (w & 0x7E000000) == 0x34000000 {
                let tgt = i as i64 + sext_bits(w >> 5 & 0x7FFFF, 19) as i64;
                self.p_flags[i] |= PF_PIN;
                if tgt >= 0 && tgt < n as i64 {
                    self.p_flags[tgt as usize] |= PF_TARGET;
                }
                self.p_ibr.push((i as u32, tgt));
            } else if (w & 0x7E000000) == 0x36000000 {
                let tgt = i as i64 + sext_bits(w >> 5 & 0x3FFF, 14) as i64;
                self.p_flags[i] |= PF_PIN;
                if tgt >= 0 && tgt < n as i64 {
                    self.p_flags[tgt as usize] |= PF_TARGET;
                }
                self.p_ibr.push((i as u32, tgt));
            } else if (w & 0x9F000000) == 0x10000000 && (fl & PF_PIN) == 0 {
                let imm21 = sext_bits((w >> 5 & 0x7FFFF) << 2 | w >> 29 & 3, 21);
                let tgt = i as i64 + (imm21 >> 2) as i64;
                let rem = imm21 & 3;
                self.p_flags[i] |= PF_PIN;
                if tgt >= 0 && tgt < n as i64 {
                    self.p_flags[tgt as usize] |= PF_TARGET;
                }
                self.p_iadr.push((i as u32, tgt, rem));
            } else if (w & 0x1C000000) == 0x14000000 {
                self.p_flags[i] |= PF_PIN;
            }
        }

        let mut tr = RegTrack {
            eq_mask: 0,
            k_mask: 0,
            sym_mask: 0,
            zbits: [0; 32],
            eq_src: [0; 32],
            k_val: [0; 31],
            sym_id: [0; 31],
            sym_add: [0; 31],
        };
        let mut seg_start: usize = 0;
        let mut changed = false;

        // Phase 2: scan linear instruction stream for local peephole deletions/fusions.
        for i in 0..n {
            let fl = self.p_flags[i];
            let target = (fl & PF_TARGET) != 0;
            let pinned = (fl & PF_PIN) != 0;
            if target {
                tr.reset();
                seg_start = self.p_out.len();
            }
            let mut w = self.code[i];

            if !pinned {
                if Gen::is_redundant_op(&tr, w) {
                    self.p_remap[i] = self.p_out.len() as u32;
                    changed = true;
                    continue;
                }

                let (ld_ok, m2, load2, r2, rn2, off2) = decode_ldst(w);

                if ld_ok && load2 && self.p_out.len() > seg_start && (self.p_pin[self.p_out.len() - 1] & 1) == 0 {
                    let prev = self.p_out[self.p_out.len() - 1];
                    let mut fwd_hit = false;
                    let mut src_r: u32 = 0;
                    let (p_ok, m1, load1, r1, rn1, off1) = decode_ldst(prev);
                    if p_ok && !load1 && m1 == m2 && rn1 == rn2 && off1 == off2 {
                        fwd_hit = true;
                        src_r = r1;
                    } else {
                        let (sp_ok, sm, srt1, srt2, srn, soff) = decode_stp_signed(prev);
                        if sp_ok && sm == m2 && srn == rn2 {
                            let scale = 1i32 << a::msize(sm) as i32;
                            if off2 == soff {
                                fwd_hit = true;
                                src_r = srt1;
                            } else if off2 == soff + scale {
                                fwd_hit = true;
                                src_r = srt2;
                            }
                        }
                    }
                    if fwd_hit {
                        let mut fw = NONE;
                        if m2 == a::M_X && r2 < 31 {
                            fw = if src_r == r2 {
                                0u32
                            } else {
                                a::mov_reg(true, r2, src_r)
                            };
                        } else if m2 == a::M_W && r2 < 31 {
                            if src_r == 31 {
                                fw = a::mov_reg(false, r2, a::ZR);
                            } else if src_r == r2 && tr.zbits[src_r as usize] != 0 && tr.zbits[src_r as usize] <= 32 {
                                fw = 0u32;
                            } else {
                                fw = a::mov_reg(false, r2, src_r);
                            }
                        } else if m2 == a::M_H && r2 < 31 {
                            if src_r == 31 {
                                fw = a::mov_reg(false, r2, a::ZR);
                            } else if tr.zbits[src_r as usize] != 0 && tr.zbits[src_r as usize] <= 16 {
                                fw = if src_r == r2 {
                                    0u32
                                } else {
                                    a::mov_reg(true, r2, src_r)
                                };
                            } else {
                                fw = a::uxt(r2, src_r, 16);
                            }
                        } else if m2 == a::M_B && r2 < 31 {
                            if src_r == 31 {
                                fw = a::mov_reg(false, r2, a::ZR);
                            } else if tr.zbits[src_r as usize] != 0 && tr.zbits[src_r as usize] <= 8 {
                                fw = if src_r == r2 {
                                    0u32
                                } else {
                                    a::mov_reg(true, r2, src_r)
                                };
                            } else {
                                fw = a::uxt(r2, src_r, 8);
                            }
                        } else if m2 == a::M_VQ {
                            fw = if src_r == r2 {
                                0u32
                            } else {
                                a::vmov(true, r2, src_r)
                            };
                        } else if m2 == a::M_VD {
                            fw = ast::pick(src_r == r2, 0u32, a::fmov(true, r2, src_r));
                        } else if m2 == a::M_VS {
                            fw = ast::pick(src_r == r2, 0u32, a::fmov(false, r2, src_r));
                        }
                        if fw == 0 {
                            self.p_remap[i] = self.p_out.len() as u32;
                            changed = true;
                            continue;
                        }
                        if fw != NONE {
                            w = fw;
                            changed = true;
                            if Gen::is_redundant_op(&tr, w) {
                                self.p_remap[i] = self.p_out.len() as u32;
                                continue;
                            }
                        }
                    }
                }

                if !ld_ok && self.p_out.len() > seg_start && (self.p_pin[self.p_out.len() - 1] & 1) == 0 && (w & 0x3BC00000) == 0x29400000 {
                    let prev = self.p_out[self.p_out.len() - 1];
                    let (sp_ok, sm, srt1, srt2, srn, soff) = decode_stp_signed(prev);
                    if sp_ok && prev >> 30 == w >> 30 && (prev & 0x04000000) == (w & 0x04000000) && (w >> 5 & 31) == srn {
                        let loff = sext_bits(w >> 15 & 0x7F, 7) << a::msize(sm) as i32;
                        let d1 = w & 31;
                        let d2 = w >> 10 & 31;
                        if loff == soff && d1 != d2 && (sm >= a::M_VB || d1 < 31 && d2 < 31) {
                            let fw1 = stp_fwd_word(&tr, sm, srt1, d1);
                            let fw2 = stp_fwd_word(&tr, sm, srt2, d2);
                            if fw1 == 0 && fw2 == 0 {
                                self.p_remap[i] = self.p_out.len() as u32;
                                changed = true;
                                continue;
                            }
                            if fw1 == 0 && fw2 != NONE || fw2 == 0 && fw1 != NONE {
                                w = ast::pick(fw1 == 0, fw2, fw1);
                                changed = true;
                                if Gen::is_redundant_op(&tr, w) {
                                    self.p_remap[i] = self.p_out.len() as u32;
                                    continue;
                                }
                            }
                        }
                    }
                }

                if ld_ok && w == self.code[i] && pairable_kind(m2) && self.p_out.len() > seg_start {
                    let scale = 1i32 << a::msize(m2) as i32;
                    let last = self.p_out.len() - 1;
                    let mut paired = false;
                    if (self.p_pin[last] & 1) == 0 {
                        let (p_ok, m1, load1, r1, rn1, off1) = decode_ldst(self.p_out[last]);
                        if p_ok && m1 == m2 && load1 == load2 && rn1 == rn2 && (off2 == off1 + scale || off2 == off1 - scale) {
                            let lo = ast::pick(off1 < off2, off1, off2);
                            let load_ok = !load1 || (self.p_pin[last] & 2) == 0 && (fl & PF_NO_LDP) == 0 && r1 != r2 && (m1 >= a::M_VB || r1 != rn1 && r1 < 31 && r2 < 31) && !peep_store_fwd_hazard(
                                &self.p_out,
                                seg_start,
                                last,
                                rn1,
                                lo,
                                2 * scale,
                            );
                            if load_ok && lo % scale == 0 && lo >= -64 * scale && lo <= 63 * scale {
                                let (rt1, rt2) = if off1 < off2 {
                                    (r1, r2)
                                } else {
                                    (r2, r1)
                                };
                                self.p_out[last] = a::ldstp(m1, load1, 2, rt1, rt2, rn1, lo);
                                let mut u = self.p_src[last] as usize;
                                while u <= i {
                                    self.p_remap[u] = last as u32;
                                    u += 1;
                                }
                                tr.step(w);
                                changed = true;
                                paired = true;
                            }
                        }
                    }
                    if !paired && !load2 && self.p_out.len() >= seg_start + 2 && (self.p_pin[last] & 1) == 0 && (self.p_pin[last - 1] & 1) == 0 {
                        let mid = self.p_out[last];
                        if is_pure_gp_alu(mid) {
                            let (p_ok, m1, load1, r1, rn1, off1) = decode_ldst(self.p_out[last - 1]);
                            let md = mid & 31;
                            if p_ok && !load1 && m1 == m2 && rn1 == rn2 && md != rn1 && (m1 >= a::M_VB || md != r1) && (off2 == off1 + scale || off2 == off1 - scale) {
                                let lo = ast::pick(off1 < off2, off1, off2);
                                if lo % scale == 0 && lo >= -64 * scale && lo <= 63 * scale {
                                    let (rt1, rt2) = if off1 < off2 {
                                        (r1, r2)
                                    } else {
                                        (r2, r1)
                                    };
                                    let st1_src = self.p_src[last - 1];
                                    self.p_out[last - 1] = mid;
                                    self.p_out[last] = a::ldstp(m1, false, 2, rt1, rt2, rn1, lo);
                                    self.p_src[last] = i as u32;
                                    let mut u = st1_src as usize;
                                    while u < i {
                                        self.p_remap[u] = (last - 1) as u32;
                                        u += 1;
                                    }
                                    self.p_remap[i] = last as u32;
                                    changed = true;
                                    paired = true;
                                }
                            }
                        }
                    }
                    if paired {
                        continue;
                    }
                }

                if self.p_out.len() > seg_start && (self.p_pin[self.p_out.len() - 1] & 1) == 0 {
                    let last = self.p_out.len() - 1;
                    let prev = self.p_out[last];
                    if (prev & 0x7FE0FFE0) == 0x2A0003E0 {
                        let rb = prev & 31;
                        if rb < 31 && overwrites_without_reading(w, rb) {
                            self.p_out[last] = w;
                            let mut u = self.p_src[last] as usize;
                            while u <= i {
                                self.p_remap[u] = last as u32;
                                u += 1;
                            }
                            tr.step(w);
                            changed = true;
                            continue;
                        }
                    }
                }
            }

            self.p_remap[i] = self.p_out.len() as u32;
            self.p_out.push(w);
            self.p_pin.push(ast::pick(pinned, 1u8, 0u8) | ast::pick((fl & PF_NO_LDP) != 0, 2u8, 0u8));
            self.p_src.push(i as u32);
            if (w & 0x1C000000) == 0x14000000 {
                tr.reset();
                seg_start = self.p_out.len();
            } else {
                tr.step(w);
            }
        }

        if !changed {
            return;
        }
        self.apply_code_remap(n);
    }

    // Recompute per-word barrier/pin/target flags (`p_flags`), fixup target map
    // (`mir_buf.fix_tgt`), internal PC-relative branches (`p_ibr`), and `adr`
    // anchors (`p_iadr`) over `self.code[0..n]` before MIR or CFG passes.
    pub(module) fn rebuild_mir_meta(self: &mut Self, n: usize) {
        fill(&mut self.p_flags, n, 0u8);
        fill(&mut self.p_remap, n + 1, 0u32);
        fill(&mut self.mir_buf.fix_tgt, n, NONE);
        self.p_ibr.truncate(0);
        self.p_iadr.truncate(0);
        if n != 0 {
            self.p_flags[0] |= PF_TARGET;
        }
        if self.cr.fat != NONE && self.cr.fat as usize < n {
            self.p_flags[self.cr.fat as usize] |= PF_TARGET;
        }
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            let at = r.at as usize;
            if at < n {
                self.p_flags[at] |= PF_PIN;
                if r.kind == a::R_BRANCH26 && self.cr.obj().name_of(r.sym).starts_with("__sc_pk.") {
                    self.p_flags[at] |= PF_NORET;
                }
            }
        }
        for q in 0..self.noret_rels.len() {
            let raw = self.noret_rels[q];
            if (raw & NORET_TERM) == 0 {
                continue;
            }
            let rq = (raw & ~NORET_TERM) as usize;
            if rq < self.cr.rels.len() {
                let r = self.cr.rels[rq];
                let at = r.at as usize;
                if at < n && r.kind == a::R_BRANCH26 && self.cr.obj().name_of(r.sym).starts_with("__sc_ct.") {
                    self.p_flags[at] |= PF_NORET;
                }
            }
        }
        let nb = self.cr.b().blocks.len();
        for k in 0..nb {
            let bk = self.cr.b().blocks[k];
            if bk.param_len == 0 && bk.len == 2 {
                let c0 = self.cr.b().insts[bk.start as usize];
                let c1 = self.cr.b().insts[(bk.start + 1) as usize];
                if c0.op == O_CALL && c1.op == O_UNREACHABLE && self.cr.b().pool[c0.b as usize] == 0 {
                    let at = self.cr.blk_at[k];
                    if at != NONE && at as usize < n && (self.code[at as usize] & 0xFC000000) == 0x94000000 {
                        self.p_flags[at as usize] |= PF_NORET;
                    }
                }
            }
        }
        for q in 0..self.cr.fix.len() {
            let f = self.cr.fix[q];
            let w = (f >> 32) as usize;
            let k = (f & 0xFFFFFFFF) as usize;
            if w < n {
                self.p_flags[w] |= PF_PIN | PF_FIXUP;
                if k < self.cr.blk_at.len() && self.cr.blk_at[k] != NONE && self.cr.blk_at[k] as usize <= n {
                    let at = self.cr.blk_at[k];
                    self.mir_buf.fix_tgt[w] = at;
                    if at as usize < n {
                        self.p_flags[at as usize] |= PF_TARGET;
                    }
                }
            }
        }
        for q in 0..self.cr.epi.len() {
            let w = self.cr.epi[q] as usize;
            if w < n {
                self.p_flags[w] |= PF_PIN | PF_FIXUP;
                self.mir_buf.fix_tgt[w] = n as u32;
            }
        }
        for q in 0..self.cr.tails.len() {
            let w = (self.cr.tails[q] >> 32) as usize;
            if w < n {
                self.p_flags[w] |= PF_PIN | PF_FIXUP;
            }
        }
        for q in 0..self.vol_ranges.len() {
            let r = self.vol_ranges[q];
            let lo = (r >> 32) as usize;
            let hi = (r & 0xFFFFFFFF) as usize;
            let mut j = lo;
            while j < hi && j < n {
                self.p_flags[j] |= PF_PIN | PF_VOL;
                j += 1;
            }
        }
        for q in 0..self.no_ldp.len() {
            let w = self.no_ldp[q] as usize;
            if w < n {
                self.p_flags[w] |= PF_NO_LDP;
            }
        }
        for q in 0..self.cjt_hdr.len() {
            let aw = (self.cjt_hdr[q] >> 32) as usize;
            if aw < n {
                self.p_flags[aw] |= PF_PIN | PF_FIXUP;
            }
            if aw + 1 < n {
                self.p_flags[aw + 1] |= PF_PIN;
            }
        }
        for q in 0..self.cjt_ent.len() {
            let e = self.cjt_ent[q];
            if (e & CJT_CODE) != 0 {
                let tw = (e & ~CJT_CODE) as usize;
                if tw < n {
                    self.p_flags[tw] |= PF_TARGET;
                }
            } else if e as usize < self.cr.blk_at.len() {
                let at = self.cr.blk_at[e as usize];
                if at != NONE && at as usize < n {
                    self.p_flags[at as usize] |= PF_TARGET;
                }
            }
        }
        for i in 0..n {
            let fl = self.p_flags[i];
            if (fl & PF_FIXUP) != 0 {
                continue;
            }
            let w = self.code[i];
            if (w & 0xFFE0001F) == 0xD4200000 {
                self.p_flags[i] |= PF_PIN | PF_NORET;
                continue;
            }
            if (w & 0xFC000000) == 0x14000000 && (fl & PF_PIN) == 0 {
                let tgt = i as i64 + sext_bits(w & 0x3FFFFFF, 26) as i64;
                self.p_flags[i] |= PF_PIN;
                if tgt >= 0 && tgt < n as i64 {
                    self.p_flags[tgt as usize] |= PF_TARGET;
                }
                self.p_ibr.push((i as u32, tgt));
            } else if (w & 0xFF000010) == 0x54000000 || (w & 0x7E000000) == 0x34000000 {
                let tgt = i as i64 + sext_bits(w >> 5 & 0x7FFFF, 19) as i64;
                self.p_flags[i] |= PF_PIN;
                if tgt >= 0 && tgt < n as i64 {
                    self.p_flags[tgt as usize] |= PF_TARGET;
                }
                self.p_ibr.push((i as u32, tgt));
            } else if (w & 0x7E000000) == 0x36000000 {
                let tgt = i as i64 + sext_bits(w >> 5 & 0x3FFF, 14) as i64;
                self.p_flags[i] |= PF_PIN;
                if tgt >= 0 && tgt < n as i64 {
                    self.p_flags[tgt as usize] |= PF_TARGET;
                }
                self.p_ibr.push((i as u32, tgt));
            } else if (w & 0x9F000000) == 0x10000000 && (fl & PF_PIN) == 0 {
                let imm21 = sext_bits((w >> 5 & 0x7FFFF) << 2 | w >> 29 & 3, 21);
                let tgt = i as i64 + (imm21 >> 2) as i64;
                let rem = imm21 & 3;
                self.p_flags[i] |= PF_PIN;
                if tgt >= 0 && tgt < n as i64 {
                    self.p_flags[tgt as usize] |= PF_TARGET;
                }
                self.p_iadr.push((i as u32, tgt, rem));
            } else if (w & 0x1C000000) == 0x14000000 {
                self.p_flags[i] |= PF_PIN;
            }
        }
    }

    // Invoke `a64mir::optimize` on `self.code` after populating `mir_buf` frame/
    // spill-window bounds, live return-register masks, and call-site IPRA clobbers,
    // then apply the resulting compaction map (`apply_code_remap`).
    pub(module) fn mir_opt(self: &mut Self) {
        let mut n = self.code.len();
        if n < 2 || (self.cr.opf & lv::OP_ASM) != 0 {
            return;
        }
        let rl = self.cr.self_lay.ret;
        let mut ret_gp: u64 = 0;
        let mut ret_fp: u64 = 0;
        if rl.kind == ab::L_REG {
            for q in 0..rl.n as u32 {
                let pa = self.cr.self_lay.parts[(rl.p0 + q) as usize];
                if pa.v {
                    if pa.reg < 32 {
                        ret_fp |= 1u64 << (32 + pa.reg) as u64;
                    }
                } else if pa.reg < 31 {
                    ret_gp |= 1u64 << pa.reg as u64;
                }
            }
        } else if rl.kind != ab::L_NONE {
            ret_gp = 0xFu64;
            ret_fp = 0xFu64 << 32;
        }
        self.mir_buf.dead_at_ret = (0x3FFFFu64 | self.x18_bit()) & ~ret_gp | 0xFFFF00FFu64 << 32 & ~ret_fp;
        self.mir_buf.is_pm = self.pm;
        self.mir_buf.is_linux_x18 = self.elf;
        let canary_ok = self.cr.canary < 0 || self.cr.canary < self.cr.spill_base as i64 || self.cr.canary >= (self.cr.spill_base + self.cr.spill_top) as i64;
        if !self.cr.shrink && (self.cr.opf & (lv::OP_ASM | lv::OP_VASTART)) == 0 && self.va_save == NONE && canary_ok {
            if self.cr.spill_top != 0 {
                self.mir_buf.spill_lo = self.cr.spill_base as i32;
                self.mir_buf.spill_hi = (self.cr.spill_base + self.cr.spill_top) as i32;
            } else {
                self.mir_buf.spill_lo = 0;
                self.mir_buf.spill_hi = 0;
            }
            let (wlo, whi, wbad, wcbad) = gc::postreg_slot_window(
                self,
                self.out_size,
                self.cr.canary,
                self.dit,
                self.cr.sret_off,
            );
            self.mir_buf.local_lo = wlo;
            self.mir_buf.local_hi = whi;
            self.mir_buf.local_bad = wbad;
            self.mir_buf.local_call_bad = wcbad;
        } else {
            self.mir_buf.spill_lo = 0;
            self.mir_buf.spill_hi = 0;
            self.mir_buf.local_lo = 0;
            self.mir_buf.local_hi = 0;
            self.mir_buf.local_bad = ~0u64;
            self.mir_buf.local_call_bad = 0u64;
        }
        let local_sz = self.cr.spill_base + self.cr.spill_top + 15 & ~15u32;
        let mut fp_np: u32 = 0;
        for q in 0..5u32 {
            if (self.cr.csr >> (19 + 2 * q) as u64 & 3) != 0 {
                fp_np += 1;
            }
        }
        for q in 0..4u32 {
            if (self.cr.csr >> (40 + 2 * q) as u64 & 3) != 0 {
                fp_np += 1;
            }
        }
        let fp_csr = 16 * fp_np;
        let fp_leaf = !self.pm && self.frameless && !self.used_fp_retaddr && local_sz <= 32768 && self.cr.canary < 0 && !self.calls_before(
            self.code.len() as u32,
        );
        let can_fp = !fp_leaf && !self.cr.shrink && !self.pm && self.cr.max_align <= 16 && (self.cr.opf & lv::OP_ASM) == 0 && local_sz > 252 && local_sz + fp_csr <= 0x7FFFFFFFu32;
        self.mir_buf.fp_delta = if can_fp {
            (local_sz + fp_csr) as i32
        } else {
            0i32
        };
        self.mir_buf.used_fp_frame = false;
        self.mir_buf.saved_csr = self.cr.csr;
        self.mir_buf.avoid_mask = self.cr.lv.avoid;
        if self.cjt_hdr.len() == 0 {
            self.cleanup_branches();
        }
        n = self.code.len();
        if n < 2 {
            return;
        }
        self.rebuild_mir_meta(n);
        fill(&mut self.mir_buf.call_rd, n, 0x600701FFu64 | 0xFFu64 << 32);
        fill(&mut self.mir_buf.call_clob, n, 0u64);
        let full_cclob = 0x3FFFFu64 | self.x18_bit() | 0xFFFF00FFu64 << 32;
        for q in 0..self.call_at.len() {
            let at = self.call_at[q] as usize;
            if at < n {
                self.mir_buf.call_rd[at] = self.call_rd[q];
                self.mir_buf.call_clob[at] = self.call_clob[q];
            }
        }
        self.mir_buf.sym_mat_key.truncate(0);
        let mut n_page21: u32 = 0;
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            let at = r.at as usize;
            if at < n && r.kind == a::R_PAGE21 {
                n_page21 += 1;
            }
            if at < n && r.kind == a::R_BRANCH26 {
                let nm = self.cr.obj().name_of(r.sym);
                if nm == place::TK_PRE_GP_SYM || nm == place::TK_BOTH_GP_SYM {
                    self.mir_buf.call_rd[at] = 0x60000000u64;
                    self.mir_buf.call_clob[at] = 0x30000u64 | 0xFFFFFFFFu64 << 32;
                } else if nm.starts_with("__sc_tk.") {
                    self.mir_buf.call_rd[at] = 0x60000000u64;
                    self.mir_buf.call_clob[at] = 0x30000u64;
                } else if nm.starts_with("__sc_pk.") {
                    self.mir_buf.call_rd[at] = 0x60000000u64;
                    self.mir_buf.call_clob[at] = full_cclob;
                } else if nm.starts_with("__sc_ct.") {
                    self.mir_buf.call_rd[at] = 0x60000000u64;
                    if (self.p_flags[at] & PF_NORET) != 0 {
                        self.mir_buf.call_clob[at] = full_cclob;
                    }
                } else if self.mir_buf.call_clob[at] == 0 && (nm == "__sc_out.mset0" || nm == "___sc_out.mset0") {
                    self.mir_buf.call_rd[at] = 0x60000005u64;
                    self.mir_buf.call_clob[at] = self.mset0_clob();
                } else if self.mir_buf.call_clob[at] == 0 && (nm == "memcpy" || nm == "memset" || nm == "memmove" || nm == "memcmp" || nm == "_memcpy" || nm == "_memset" || nm == "_memmove" || nm == "_memcmp" || nm.starts_with(
                    "__sc_out.m",
                ) || nm.starts_with("___sc_out.m")) {
                    if nm.starts_with("__sc_out.m") || nm.starts_with("___sc_out.m") {
                        self.mir_buf.call_rd[at] = 0x60000007u64;
                    }
                    self.mir_buf.call_clob[at] = full_cclob;
                }
            }
        }
        if n_page21 >= 2 {
            self.mir_buf.sym_mat_key.resize_default(n);
            let nrels = self.cr.rels.len();
            for q0 in 0..nrels {
                let r0 = self.cr.rels[q0];
                let at = r0.at as usize;
                if r0.kind != a::R_PAGE21 || at + 1 >= n || (self.p_flags[at + 1] & 1) != 0 {
                    continue;
                }
                let w0 = self.code[at];
                let w1 = self.code[at + 1];
                let rd = w0 & 31;
                if rd >= 31 || (w0 & 0x9F000000) != 0x90000000 || (w1 & 0xFFC00000) != 0x91000000 || (w1 & 31) != rd || (w1 >> 5 & 31) != rd {
                    continue;
                }
                let mut hit_off = false;
                let mut conflict = false;
                for q1 in 0..nrels {
                    if q1 == q0 {
                        continue;
                    }
                    let r1 = self.cr.rels[q1];
                    if r1.at as usize == at {
                        conflict = true;
                        break;
                    }
                    if r1.at as usize == at + 1 {
                        if !hit_off && r1.kind == a::R_PAGEOFF12 && r1.sym == r0.sym && r1.addend == r0.addend {
                            hit_off = true;
                        } else {
                            conflict = true;
                            break;
                        }
                    }
                }
                if hit_off && !conflict {
                    self.mir_buf.sym_mat_key[at] = pr::mat_sym_key(r0.sym, r0.addend);
                }
            }
        }
        if mir::optimize(&mut self.mir_buf, self.code[0..n], self.p_flags[0..n], &mut self.p_out, &mut self.p_remap) {
            if self.mir_buf.used_fp_frame {
                self.used_fp_retaddr = true;
            }
            self.apply_code_remap(n);
        }
        if !self.cr.shrink && !self.mir_buf.used_fp_frame && (self.cr.opf & (lv::OP_ASM | lv::OP_VASTART)) == 0 {
            if self.mir_buf.used_regs != ~0u64 {
                self.cr.csr &= self.mir_buf.used_regs & (XFIX | vfix());
            }
            if !self.pm && self.cr.canary < 0 && self.cr.spill_top != 0 {
                if self.mir_buf.spill_cleared {
                    self.cr.spill_top = 0;
                } else if self.mir_buf.new_spill_top != NONE && self.mir_buf.new_spill_top < self.cr.spill_top {
                    self.cr.spill_top = self.mir_buf.new_spill_top;
                }
            }
        }
        self.fold_pageoff();
        if self.cjt_hdr.len() == 0 {
            self.outline_tick_stubs();
            self.outline_cold_seqs();
            self.relocate_tick_blocks();
            self.cleanup_branches();
            if self.reorder_blocks() {
                self.cleanup_branches();
            }
            if self.rotate_latches() {
                self.cleanup_branches();
            }
            if self.merge_tails() {
                self.cleanup_branches();
            }
        }
    }

    fn apply_perm_remap(self: &mut Self, n: usize) {
        let new_n = self.p_out.len();
        self.p_remap[n] = new_n as u32;
        for k in 0..self.cr.blk_at.len() {
            let at = self.cr.blk_at[k];
            if at != NONE && at as usize <= n {
                self.cr.blk_at[k] = self.p_remap[at as usize];
            }
        }
        if self.cr.fat != NONE && self.cr.fat as usize <= n {
            self.cr.fat = self.p_remap[self.cr.fat as usize];
        }
        for q in 0..self.cr.fix.len() {
            let f = self.cr.fix[q];
            let ow = (f >> 32) as usize;
            if ow <= n {
                self.cr.fix[q] = self.p_remap[ow] as u64 << 32 | f & 0xFFFFFFFF;
            }
        }
        for q in 0..self.cr.epi.len() {
            let ow = self.cr.epi[q] as usize;
            if ow <= n {
                self.cr.epi[q] = self.p_remap[ow];
            }
        }
        if self.cr.epi.len() > 1 {
            self.cr.epi.sort();
        }
        for q in 0..self.cr.tails.len() {
            let t = self.cr.tails[q];
            let ow = (t >> 32) as usize;
            if ow <= n {
                self.cr.tails[q] = self.p_remap[ow] as u64 << 32 | t & 0xFFFFFFFF;
            }
        }
        for q in 0..self.cr.rels.len() {
            let ow = self.cr.rels[q].at as usize;
            if ow <= n {
                self.cr.rels.index_mut(q).at = self.p_remap[ow];
            }
        }
        for q in 0..self.call_at.len() {
            let ow = self.call_at[q] as usize;
            if ow <= n {
                self.call_at[q] = self.p_remap[ow];
            }
        }
        for q in 0..self.p_ibr.len() {
            let (ow, ot) = self.p_ibr[q];
            let nw = self.p_remap[ow as usize] as usize;
            let nt = if ot >= 0 && ot <= n as i64 {
                self.p_remap[ot as usize] as i64
            } else {
                nw as i64 + (ot - ow as i64)
            };
            let off = ((nt - nw as i64) * 4) as i32;
            self.p_out[nw] = a::repatch(self.p_out[nw], off);
        }
        for q in 0..self.p_iadr.len() {
            let (ow, ot, rem) = self.p_iadr[q];
            let nw = self.p_remap[ow as usize] as usize;
            let nt = if ot >= 0 && ot <= n as i64 {
                self.p_remap[ot as usize] as i64
            } else {
                nw as i64 + (ot - ow as i64)
            };
            let off = ((nt - nw as i64) * 4 + rem as i64) as i32;
            self.p_out[nw] = a::adr(false, self.p_out[nw] & 31, off);
        }
        let old = replace(&mut self.code, replace(&mut self.p_out, Vector::<u32>::new()));
        self.p_out = old;
    }

    // Relocate cold runtime-tick blocks (calling yield/preemption helpers) to
    // the end of the function body so hot loops stay compact and contiguous in
    // instruction cache, remapping all internal branches and metadata.
    fn relocate_tick_blocks(self: &mut Self) {
        let p_rt = self.cr.p();
        let n = self.code.len();
        if !p_rt.tail || p_rt.debug || n < 8 || n > 200000 || self.vol_ranges.len() != 0 || self.cr.rels.len() == 0 {
            return;
        }
        let ra = self.cr.fat;
        let min_i: usize = if ra == NONE {
            1
        } else {
            (ra as usize).max(1)
        };
        if min_i + 3 >= n {
            return;
        }
        let mut any_tk = false;
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            if r.kind == a::R_BRANCH26 && r.at as usize >= min_i && r.at as usize + 2 < n && self.code[r.at as usize] == a::bl(
                0,
            ) {
                let nm = self.cr.obj().name_of(r.sym);
                if nm.starts_with("__sc_out.tk.") || nm == place::TK_PRE_SYM || nm == place::TK_BOTH_SYM || nm == place::TK_PRE_GP_SYM || nm == place::TK_BOTH_GP_SYM {
                    any_tk = true;
                    break;
                }
            }
        }
        if !any_tk {
            return;
        }
        self.rebuild_mir_meta(n);
        let mut is_tk = replace(&mut self.tk_b0, Vector::<bool>::new());
        let mut has_rel = replace(&mut self.tk_b1, Vector::<bool>::new());
        let mut has_tail = replace(&mut self.tk_b2, Vector::<bool>::new());
        let mut is_jt = replace(&mut self.tk_b3, Vector::<bool>::new());
        let mut has_tbz_in = replace(&mut self.tk_b4, Vector::<bool>::new());
        let mut moved = replace(&mut self.tk_b5, Vector::<bool>::new());
        defer {
            self.tk_b0 = is_tk;
            self.tk_b1 = has_rel;
            self.tk_b2 = has_tail;
            self.tk_b3 = is_jt;
            self.tk_b4 = has_tbz_in;
            self.tk_b5 = moved;
        }
        fill(&mut is_tk, n, false);
        fill(&mut has_rel, n, false);
        fill(&mut has_tail, n, false);
        fill(&mut is_jt, n, false);
        fill(&mut has_tbz_in, n, false);
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            let at = r.at as usize;
            if at < n {
                has_rel[at] = true;
                if r.kind == a::R_BRANCH26 && self.code[at] == a::bl(0) {
                    let nm = self.cr.obj().name_of(r.sym);
                    if nm.starts_with("__sc_out.tk.") || nm == place::TK_PRE_SYM || nm == place::TK_BOTH_SYM || nm == place::TK_PRE_GP_SYM || nm == place::TK_BOTH_GP_SYM {
                        is_tk[at] = true;
                    }
                }
            }
        }
        for q in 0..self.cr.tails.len() {
            let at = (self.cr.tails[q] >> 32) as usize;
            if at < n {
                has_tail[at] = true;
            }
        }
        for q in 0..self.p_iadr.len() {
            let (ai, tgt, _) = self.p_iadr[q];
            if tgt >= 0 && tgt < n as i64 {
                let mut k = tgt as usize;
                while k < n && (self.code[k] & 0xFC000000) == 0x14000000 && !has_rel[k] && !has_tail[k] {
                    is_jt[k] = true;
                    k += 1;
                }
            }
            if ai as usize < n {
                is_jt[ai as usize] = true;
            }
        }
        if n > 7000 {
            for q in 0..self.cr.fix.len() {
                let w = (self.cr.fix[q] >> 32) as usize;
                if w < n && (self.code[w] & 0x7E000000) == 0x36000000 {
                    let tgt = self.mir_buf.fix_tgt[w] as usize;
                    if tgt < n {
                        has_tbz_in[tgt] = true;
                    }
                }
            }
            for q in 0..self.p_ibr.len() {
                let (ow, ot) = self.p_ibr[q];
                if ow as usize < n && (self.code[ow as usize] & 0x7E000000) == 0x36000000 && ot >= 0 && ot < n as i64 {
                    has_tbz_in[ot as usize] = true;
                }
            }
        }

        fill(&mut moved, n, false);
        let mut any_moved = false;
        let mut i: usize = min_i;
        while i + 2 < n {
            if !is_tk[i] || is_jt[i] || has_tail[i] || n > 7000 && has_tbz_in[i] {
                i += 1;
                continue;
            }
            if ra != NONE && i == ra as usize {
                i += 1;
                continue;
            }
            let pw = self.code[i - 1];
            let prev_uncond = (pw & 0xFC000000) == 0x14000000 && !has_rel[i - 1] && !has_tail[i - 1] || pw == a::RET || (pw & 0xFFFFFC1F) == 0xD61F0000 || (pw & 0xFFE0001F) == 0xD4200000 || (self.p_flags[i - 1] & PF_NORET) != 0;
            if !prev_uncond {
                i += 1;
                continue;
            }
            let lim = (i + 7).min(n - 1);
            let mut end: usize = NONE as usize;
            let mut ok = true;
            for k in i + 1..lim {
                if (self.p_flags[k] & PF_TARGET) != 0 || is_jt[k] || has_tail[k] {
                    ok = false;
                    break;
                }
                let kw = self.code[k];
                if n > 7000 && (kw & 0x7E000000) == 0x36000000 {
                    ok = false;
                    break;
                }
                if (kw & 0xFC000000) == 0x14000000 && !has_rel[k] || kw == a::RET {
                    end = k;
                    break;
                }
            }
            if ok && end != NONE as usize && end + 1 < n {
                for k in i..=end {
                    moved[k] = true;
                }
                any_moved = true;
                i = end + 1;
            } else {
                i += 1;
            }
        }
        if !any_moved {
            return;
        }
        self.p_out.truncate(0);
        self.p_out.reserve(n);
        for k in 0..n {
            if !moved[k] {
                self.p_remap[k] = self.p_out.len() as u32;
                self.p_out.push(self.code[k]);
            }
        }
        for k in 0..n {
            if moved[k] {
                self.p_remap[k] = self.p_out.len() as u32;
                self.p_out.push(self.code[k]);
            }
        }
        self.apply_perm_remap(n);
    }

    // Reorder emitted ARM64 basic-block chains using `postcfg::plan_order` to
    // eliminate unconditional jumps on hot paths and cluster cold blocks after
    // `ra`, verifying branch-range limits and remapping all offsets.
    fn reorder_blocks(self: &mut Self) bool {
        let p_rl = self.cr.p();
        let n = self.code.len();
        if !p_rl.tail || p_rl.debug || n < 4 || n > 128000 || self.vol_ranges.len() != 0 || self.far {
            return false;
        }
        self.rebuild_mir_meta(n);
        let mut has_rel = replace(&mut self.tk_b0, Vector::<bool>::new());
        let mut has_tail = replace(&mut self.tk_b1, Vector::<bool>::new());
        let mut is_epi = replace(&mut self.tk_b2, Vector::<bool>::new());
        let mut in_jt = replace(&mut self.tk_b3, Vector::<bool>::new());
        let mut has_pred2 = replace(&mut self.tk_b4, Vector::<bool>::new());
        let mut placed = replace(&mut self.tk_b5, Vector::<bool>::new());
        let mut br_tgt = replace(&mut self.tk_u0, Vector::<u32>::new());
        let mut c_lo = replace(&mut self.tk_u1, Vector::<u32>::new());
        let mut c_hi = replace(&mut self.tk_u2, Vector::<u32>::new());
        let mut word_chain = replace(&mut self.tk_u3, Vector::<u32>::new());
        let mut succ1 = replace(&mut self.tk_u4, Vector::<u32>::new());
        let mut succ2 = replace(&mut self.tk_u5, Vector::<u32>::new());
        let mut in_deg0 = replace(&mut self.tk_u6, Vector::<u32>::new());
        let mut in_deg = replace(&mut self.tk_u7, Vector::<u32>::new());
        let mut order = replace(&mut self.tk_u8, Vector::<u32>::new());
        let mut c_zone = replace(&mut self.tk_u8_0, Vector::<u8>::new());
        defer {
            self.tk_b0 = has_rel;
            self.tk_b1 = has_tail;
            self.tk_b2 = is_epi;
            self.tk_b3 = in_jt;
            self.tk_b4 = has_pred2;
            self.tk_b5 = placed;
            self.tk_u0 = br_tgt;
            self.tk_u1 = c_lo;
            self.tk_u2 = c_hi;
            self.tk_u3 = word_chain;
            self.tk_u4 = succ1;
            self.tk_u5 = succ2;
            self.tk_u6 = in_deg0;
            self.tk_u7 = in_deg;
            self.tk_u8 = order;
            self.tk_u8_0 = c_zone;
        }
        fill(&mut has_rel, n, false);
        fill(&mut has_tail, n, false);
        fill(&mut is_epi, n, false);
        fill(&mut in_jt, n, false);
        for q in 0..self.cr.rels.len() {
            let at = self.cr.rels[q].at as usize;
            if at < n {
                has_rel[at] = true;
            }
        }
        for q in 0..self.cr.tails.len() {
            let at = (self.cr.tails[q] >> 32) as usize;
            if at < n {
                has_tail[at] = true;
            }
        }
        for q in 0..self.cr.epi.len() {
            let w = self.cr.epi[q] as usize;
            if w < n {
                is_epi[w] = true;
            }
        }
        for q in 0..self.p_iadr.len() {
            let (_, tgt, _) = self.p_iadr[q];
            if tgt >= 0 && tgt < n as i64 {
                let mut k = tgt as usize;
                while k < n && (self.code[k] & 0xFC000000) == 0x14000000 && !has_rel[k] && !has_tail[k] {
                    in_jt[k] = true;
                    k += 1;
                }
            }
        }
        fill(&mut br_tgt, n, NONE);
        for q in 0..self.cr.fix.len() {
            let w = (self.cr.fix[q] >> 32) as usize;
            if w < n && self.mir_buf.fix_tgt[w] as usize <= n {
                br_tgt[w] = self.mir_buf.fix_tgt[w];
            }
        }
        for q in 0..self.p_ibr.len() {
            let (ow, ot) = self.p_ibr[q];
            if ow as usize < n && ot >= 0 && ot <= n as i64 {
                br_tgt[ow as usize] = ot as u32;
            }
        }
        let fat = if self.cr.fat != NONE && self.cr.fat as usize < n {
            self.cr.fat as usize
        } else {
            0usize
        };
        let out_lo = if self.outlined_lo != NONE && self.outlined_lo as usize < n {
            self.outlined_lo as usize
        } else {
            n
        };
        if fat > out_lo {
            return false;
        }
        c_lo.truncate(0);
        c_hi.truncate(0);
        fill(&mut word_chain, n, NONE);
        let mut start: usize = 0;
        for i in 0..n {
            let w = self.code[i];
            let uncond = (w & 0xFC000000) == 0x14000000 || w == a::RET || (w & 0xFFFFFC1F) == 0xD61F0000 || (w & 0xFFE0001F) == 0xD4200000 || (self.p_flags[i] & PF_NORET) != 0;
            let split_jt = in_jt[i] && i + 1 < n && in_jt[i + 1];
            let split_now = !split_jt && (uncond || i + 1 == n);
            if split_now {
                let cid = c_lo.len() as u32;
                c_lo.push(start as u32);
                c_hi.push((i + 1) as u32);
                word_chain[start] = cid;
                start = i + 1;
            }
        }
        let nc = c_lo.len();
        if nc < 3 {
            return false;
        }
        c_zone.truncate(0);
        c_zone.reserve(nc);
        for c in 0..nc {
            let lo = c_lo[c] as usize;
            let hi = c_hi[c] as usize;
            if fat != 0 && lo < fat && hi > fat || lo < out_lo && hi > out_lo {
                return false;
            }
            let z: u8 = if fat != 0 && lo < fat {
                0
            } else if lo < out_lo {
                1
            } else {
                2
            };
            c_zone.push(z);
        }
        let last_w = self.code[n - 1];
        let last_uncond = (last_w & 0xFC000000) == 0x14000000 || last_w == a::RET || (last_w & 0xFFFFFC1F) == 0xD61F0000 || (last_w & 0xFFE0001F) == 0xD4200000 || (self.p_flags[n - 1] & PF_NORET) != 0;
        let mut pin_last_c: usize = nc;
        if !last_uncond {
            pin_last_c = nc - 1;
        } else if fat == 0 && out_lo == n {
            for c in 1..nc {
                let last = c_hi[c] as usize - 1;
                if is_epi[last] && (self.code[last] & 0xFC000000) == 0x14000000 && !in_jt[last] {
                    pin_last_c = c;
                    break;
                }
            }
        }
        let fat_chain = if fat != 0 {
            word_chain[fat]
        } else {
            NONE
        };
        fill(&mut succ1, nc, NONE);
        fill(&mut succ2, nc, NONE);
        fill(&mut in_deg0, nc, 0);
        fill(&mut has_pred2, nc, false);
        let allow_cond_epi = !self.cr.shrink && !self.pm && fat == 0;
        for c in 0..nc {
            let lo = c_lo[c] as usize;
            let last = c_hi[c] as usize - 1;
            if in_jt[last] {
                continue;
            }
            let lw = self.code[last];
            if (lw & 0xFC000000) == 0x14000000 && !has_rel[last] && !has_tail[last] {
                if !is_epi[last] {
                    let t2 = br_tgt[last];
                    if t2 != NONE && t2 as usize < n {
                        let tc = word_chain[t2 as usize];
                        if tc != NONE && tc != c as u32 && tc != 0 && tc != fat_chain && tc as usize != pin_last_c && c_zone[tc as usize] == c_zone[c] {
                            succ1[c] = tc;
                            in_deg0[tc as usize] += 1;
                        }
                    }
                }
                if (!is_epi[last] || allow_cond_epi) && last > lo && (self.p_flags[last] & PF_TARGET) == 0 && !has_rel[last - 1] && !has_tail[last - 1] && !is_epi[last - 1] {
                    let pw = self.code[last - 1];
                    let is_cond = (pw & 0xFF000010) == 0x54000000 || (pw & 0x7E000000) == 0x34000000 || (pw & 0x7E000000) == 0x36000000;
                    if is_cond {
                        let t1 = br_tgt[last - 1];
                        if t1 != NONE && t1 as usize < n {
                            let tc1 = word_chain[t1 as usize];
                            if tc1 != NONE && tc1 != c as u32 && tc1 != 0 && tc1 != fat_chain && tc1 as usize != pin_last_c && c_zone[tc1 as usize] == c_zone[c] {
                                succ2[c] = tc1;
                                has_pred2[tc1 as usize] = true;
                            }
                        }
                    }
                }
            }
        }
        order.reserve(nc);
        for attempt in 0..2u32 {
            if attempt == 1 && n <= 7000 {
                return false;
            }
            let max_jump: i64 = if attempt == 0 {
                1i64 << 30
            } else {
                3500
            };
            let pin_z1 = if fat != 0 {
                fat_chain
            } else {
                pcfg::NONE
            };
            if !pcfg::plan_order(
                nc,
                &c_lo,
                &c_zone,
                &succ1,
                &succ2,
                &in_deg0,
                &has_pred2,
                pin_z1,
                pin_last_c,
                max_jump,
                &mut placed,
                &mut in_deg,
                &mut order,
            ) {
                return false;
            }
            self.p_out.truncate(0);
            self.p_out.reserve(n);
            for oi in 0..nc {
                let c = order[oi] as usize;
                for k in c_lo[c] as usize..c_hi[c] as usize {
                    self.p_remap[k] = self.p_out.len() as u32;
                    self.p_out.push(self.code[k]);
                }
            }
            self.p_remap[n] = n as u32;
            let mut ok = true;
            for q in 0..self.cr.fix.len() {
                let ow = (self.cr.fix[q] >> 32) as usize;
                if ow >= n {
                    continue;
                }
                let ot = self.mir_buf.fix_tgt[ow] as usize;
                if ot > n {
                    continue;
                }
                let nw = self.p_remap[ow] as i64;
                let nt = self.p_remap[ot] as i64;
                let w = self.code[ow];
                let dist_w = nt - nw;
                let is_tbz = (w & 0x7E000000) == 0x36000000;
                if !a::reaches(w, dist_w * 4) || is_tbz && (dist_w > 7500 || dist_w < -7500) {
                    ok = false;
                    break;
                }
            }
            if ok {
                for q in 0..self.p_ibr.len() {
                    let (ow_u, ot_i) = self.p_ibr[q];
                    let ow = ow_u as usize;
                    if ow >= n || ot_i < 0 || ot_i > n as i64 {
                        continue;
                    }
                    let nw = self.p_remap[ow] as i64;
                    let nt = self.p_remap[ot_i as usize] as i64;
                    let w = self.code[ow];
                    let dist_w = nt - nw;
                    let is_tbz = (w & 0x7E000000) == 0x36000000;
                    if !a::reaches(w, dist_w * 4) || is_tbz && (dist_w > 7500 || dist_w < -7500) {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                for q in 0..self.p_iadr.len() {
                    let (ow_u, ot_i, _) = self.p_iadr[q];
                    let ow = ow_u as usize;
                    if ow >= n || ot_i < 0 || ot_i > n as i64 {
                        continue;
                    }
                    let nw = self.p_remap[ow] as i64;
                    let nt = self.p_remap[ot_i as usize] as i64;
                    let dist_b = (nt - nw) * 4;
                    if dist_b < -1048576 || dist_b > 1048575 {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                self.apply_perm_remap(n);
                return true;
            }
        }
        return false;
    }

    // Rotate hot single-latch ARM64 loops whose latch terminates in an
    // unconditional `b` back to the header so the latch falls through directly
    // into the header, keeping all PC-relative branches within range.
    fn rotate_latches(self: &mut Self) bool {
        let p_rl = self.cr.p();
        let n = self.code.len();
        if !p_rl.tail || p_rl.debug || n < 8 || n > 7000 || self.vol_ranges.len() != 0 || self.far {
            return false;
        }
        let mut has_back = false;
        for q in 0..self.cr.fix.len() {
            let f = self.cr.fix[q];
            let w = (f >> 32) as usize;
            let k = (f & 0xFFFFFFFF) as usize;
            if w >= 2 && w < n - 1 && k < self.cr.blk_at.len() && self.cr.blk_at[k] != NONE && self.cr.blk_at[k] as usize < w {
                let cw = self.code[w];
                if (cw & 0xFF000010) == 0x54000000 || (cw & 0x7E000000) == 0x34000000 || (cw & 0x7E000000) == 0x36000000 {
                    has_back = true;
                    break;
                }
            }
        }
        if !has_back {
            for i in 2..n - 1 {
                let cw = self.code[i];
                if ((cw & 0xFF000010) == 0x54000000 || (cw & 0x7E000000) == 0x34000000) && (cw & 0x00800000) != 0 || (cw & 0x7E000000) == 0x36000000 && (cw & 0x00040000) != 0 {
                    has_back = true;
                    break;
                }
            }
        }
        if !has_back {
            return false;
        }
        self.rebuild_mir_meta(n);
        let mut fix_at = replace(&mut self.tk_u0, Vector::<u32>::new());
        let mut epi_at = replace(&mut self.tk_u1, Vector::<u32>::new());
        let mut ibr_at = replace(&mut self.tk_u2, Vector::<u32>::new());
        let mut has_rel = replace(&mut self.tk_b1, Vector::<bool>::new());
        let mut has_tail = replace(&mut self.tk_b2, Vector::<bool>::new());
        let mut is_jt = replace(&mut self.tk_b3, Vector::<bool>::new());
        defer {
            self.tk_u0 = fix_at;
            self.tk_u1 = epi_at;
            self.tk_u2 = ibr_at;
            self.tk_b1 = has_rel;
            self.tk_b2 = has_tail;
            self.tk_b3 = is_jt;
        }
        fill(&mut fix_at, n, NONE);
        fill(&mut epi_at, n, NONE);
        fill(&mut ibr_at, n, NONE);
        fill(&mut has_rel, n, false);
        fill(&mut has_tail, n, false);
        fill(&mut is_jt, n, false);

        for q in 0..self.cr.rels.len() {
            let at = self.cr.rels[q].at as usize;
            if at < n {
                has_rel[at] = true;
            }
        }
        for q in 0..self.cr.tails.len() {
            let at = (self.cr.tails[q] >> 32) as usize;
            if at < n {
                has_tail[at] = true;
            }
        }
        for q in 0..self.cr.fix.len() {
            let w = (self.cr.fix[q] >> 32) as usize;
            if w < n {
                fix_at[w] = q as u32;
            }
        }
        for q in 0..self.cr.epi.len() {
            let w = self.cr.epi[q] as usize;
            if w < n {
                epi_at[w] = q as u32;
            }
        }
        for q in 0..self.p_ibr.len() {
            let w = self.p_ibr[q].0 as usize;
            if w < n {
                ibr_at[w] = q as u32;
            }
        }
        for q in 0..self.p_iadr.len() {
            let (ai, tgt, _) = self.p_iadr[q];
            if tgt >= 0 && tgt < n as i64 {
                let mut k = tgt as usize;
                while k < n && (self.code[k] & 0xFC000000) == 0x14000000 && !has_rel[k] && !has_tail[k] {
                    is_jt[k] = true;
                    k += 1;
                }
            }
            if ai as usize < n {
                is_jt[ai as usize] = true;
            }
        }

        let mut br_tgt = replace(&mut self.tk_u3, Vector::<u32>::new());
        let mut rot_at_h = replace(&mut self.tk_u4, Vector::<u32>::new());
        let mut ft_at_ls = replace(&mut self.tk_u5, Vector::<u32>::new());
        let mut in_latch = replace(&mut self.tk_b4, Vector::<bool>::new());
        let mut used = replace(&mut self.tk_b5, Vector::<bool>::new());
        let mut fix_dead = replace(&mut self.tk_b6, Vector::<bool>::new());
        let mut ibr_dead = replace(&mut self.tk_b7, Vector::<bool>::new());
        let mut cands = replace(&mut self.tk_rl_cands, Vector::<(u32, u32, u32, bool, bool)>::new());
        defer {
            self.tk_u3 = br_tgt;
            self.tk_u4 = rot_at_h;
            self.tk_u5 = ft_at_ls;
            self.tk_b4 = in_latch;
            self.tk_b5 = used;
            self.tk_b6 = fix_dead;
            self.tk_b7 = ibr_dead;
            self.tk_rl_cands = cands;
        }
        fill(&mut br_tgt, n, NONE);
        for q in 0..self.cr.fix.len() {
            let w = (self.cr.fix[q] >> 32) as usize;
            if w < n && self.mir_buf.fix_tgt[w] as usize <= n {
                br_tgt[w] = self.mir_buf.fix_tgt[w];
            }
        }
        for q in 0..self.p_ibr.len() {
            let (ow, ot) = self.p_ibr[q];
            if ow as usize < n && ot >= 0 && ot <= n as i64 {
                br_tgt[ow as usize] = ot as u32;
            }
        }

        fill(&mut rot_at_h, n, NONE);
        fill(&mut in_latch, n, false);
        fill(&mut used, n, false);
        cands.clear();

        for l_end in 2..n - 1 {
            if used[l_end] || is_jt[l_end] || has_rel[l_end] || has_tail[l_end] || epi_at[l_end] != NONE {
                continue;
            }
            let w = self.code[l_end];
            let is_cond = (w & 0xFF000010) == 0x54000000 || (w & 0x7E000000) == 0x34000000 || (w & 0x7E000000) == 0x36000000;
            if !is_cond {
                continue;
            }
            let h_u32 = br_tgt[l_end];
            if h_u32 == NONE || h_u32 == 0 || h_u32 as usize >= l_end || l_end - h_u32 as usize > 400 {
                continue;
            }
            let h = h_u32 as usize;
            if is_jt[h] || used[h] || used[l_end + 1] {
                continue;
            }
            if self.cr.fat != NONE && !(l_end + 1 < self.cr.fat as usize || h > self.cr.fat as usize) {
                continue;
            }
            let mut l_start = l_end;
            while l_start > h && l_end - l_start < 12 && (self.p_flags[l_start] & PF_TARGET) == 0 {
                l_start -= 1;
            }
            if l_start <= h || (self.p_flags[l_start] & PF_TARGET) == 0 {
                continue;
            }
            let mut clean = true;
            for k in l_start..=l_end {
                if used[k] || is_jt[k] || has_rel[k] || has_tail[k] {
                    clean = false;
                    break;
                }
                if k < l_end && (self.code[k] & 0x1C000000) == 0x14000000 {
                    clean = false;
                    break;
                }
            }
            if !clean {
                continue;
            }
            let mut int_jumps: u32 = 0;
            for k in h..l_start {
                if br_tgt[k] == l_start as u32 {
                    int_jumps += 1;
                }
            }
            let pw_l = self.code[l_start - 1];
            let l_prev_uncond = (pw_l & 0xFC000000) == 0x14000000 && !has_rel[l_start - 1] && !has_tail[l_start - 1] || pw_l == a::RET || (pw_l & 0xFFFFFC1F) == 0xD61F0000 || (pw_l & 0xFFE0001F) == 0xD4200000 || (self.p_flags[l_start - 1] & PF_NORET) != 0;
            let pw_h = self.code[h - 1];
            let h_prev_uncond = (pw_h & 0xFC000000) == 0x14000000 && !has_rel[h - 1] && !has_tail[h - 1] || pw_h == a::RET || (pw_h & 0xFFFFFC1F) == 0xD61F0000 || (pw_h & 0xFFE0001F) == 0xD4200000 || (self.p_flags[h - 1] & PF_NORET) != 0;
            let need_pre_b = !h_prev_uncond;
            if l_prev_uncond && (int_jumps < 1 || int_jumps < 2 && need_pre_b) || !l_prev_uncond && int_jumps < 3 {
                continue;
            }
            let need_ft_b = !l_prev_uncond;

            let cid = cands.len() as u32;
            cands.push((h as u32, l_start as u32, l_end as u32, need_pre_b, need_ft_b));
            rot_at_h[h] = cid;
            used[h] = true;
            for k in l_start..=l_end {
                used[k] = true;
                in_latch[k] = true;
            }
            used[l_end + 1] = true;
        }
        if cands.len() == 0 {
            return false;
        }

        fill(&mut ft_at_ls, n, NONE);
        fill(&mut fix_dead, self.cr.fix.len(), false);
        fill(&mut ibr_dead, self.p_ibr.len(), false);
        for c in 0..cands.len() {
            let (_, ls, le, _, need_ft_b) = cands[c];
            if need_ft_b {
                ft_at_ls[ls as usize] = c as u32;
            }
            if fix_at[le as usize] != NONE {
                fix_dead[fix_at[le as usize] as usize] = true;
            } else if ibr_at[le as usize] != NONE {
                ibr_dead[ibr_at[le as usize] as usize] = true;
            }
        }
        let mut nf: usize = 0;
        for q in 0..self.cr.fix.len() {
            if !fix_dead[q] {
                self.cr.fix[nf] = self.cr.fix[q];
                nf += 1;
            }
        }
        self.cr.fix.truncate(nf);
        let mut nib: usize = 0;
        for q in 0..self.p_ibr.len() {
            if !ibr_dead[q] {
                self.p_ibr[nib] = self.p_ibr[q];
                nib += 1;
            }
        }
        self.p_ibr.truncate(nib);

        let mut new_brs = Vector::<(u32, u32)>::new();
        self.p_out.truncate(0);
        self.p_out.reserve(n + cands.len() * 2);
        for i in 0..n {
            if rot_at_h[i] != NONE {
                let (h, ls, le, need_pre_b, _) = cands[rot_at_h[i] as usize];
                if need_pre_b {
                    new_brs.push((self.p_out.len() as u32, h));
                    self.p_out.push(a::b(0));
                }
                for k in ls as usize..le as usize {
                    self.p_remap[k] = self.p_out.len() as u32;
                    self.p_out.push(self.code[k]);
                }
                let inv_pos = self.p_out.len() as u32;
                self.p_remap[le as usize] = inv_pos;
                let w0 = self.code[le as usize];
                let inv = if (w0 & 0xFF000010) == 0x54000000 {
                    w0 ^ 1u32
                } else {
                    w0 ^ 0x01000000u32
                };
                self.p_out.push(a::repatch(inv, 0));
                new_brs.push((inv_pos, le + 1));
                self.p_remap[i] = self.p_out.len() as u32;
                self.p_out.push(self.code[i]);
            } else if in_latch[i] {
                if ft_at_ls[i] != NONE {
                    new_brs.push((self.p_out.len() as u32, i as u32));
                    self.p_out.push(a::b(0));
                }
            } else {
                self.p_remap[i] = self.p_out.len() as u32;
                self.p_out.push(self.code[i]);
            }
        }
        let new_n = self.p_out.len();
        self.p_remap[n] = new_n as u32;
        for q in 0..new_brs.len() {
            let (nw, ot) = new_brs[q];
            let nt = self.p_remap[ot as usize];
            let off = ((nt as i64 - nw as i64) * 4) as i32;
            self.p_out[nw as usize] = a::repatch(self.p_out[nw as usize], off);
        }
        self.apply_perm_remap(n);
        return true;
    }

    // Two-pass post-layout branch cleanup over `self.code`: removes fall-through
    // `b .+4` jumps, threads jump-to-jump chains, inverts `b.cond + b` triangles
    // to eliminate unconditional branches, and folds adjacent `cbz`/`b.cond` edges.
    fn cleanup_branches(self: &mut Self) {
        const BF_REL_TAIL: u8 = 1;
        const BF_VOL: u8 = 2;
        const BF_PROT: u8 = BF_REL_TAIL | BF_VOL;
        const BF_JT: u8 = 4;
        const BF_FIX: u8 = 8;
        const BF_IBR: u8 = 16;
        const BF_EPI: u8 = 32;
        let mut fix_at = replace(&mut self.tk_u3, Vector::<u32>::new());
        let mut epi_at = replace(&mut self.tk_u4, Vector::<u32>::new());
        let mut ibr_at = replace(&mut self.tk_u5, Vector::<u32>::new());
        let mut bflags = replace(&mut self.tk_u8_0, Vector::<u8>::new());
        let mut epi_dead = replace(&mut self.tk_b3, Vector::<bool>::new());
        let mut fix_dead = replace(&mut self.tk_b8, Vector::<bool>::new());
        let mut ibr_dead = replace(&mut self.tk_b9, Vector::<bool>::new());
        for _ in 0..2u32 {
            let n = self.code.len();
            if n < 2 {
                break;
            }
            self.rebuild_mir_meta(n);
            if self.cr.fix.len() + self.p_ibr.len() == 0 {
                break;
            }
            let ra = self.cr.fat;
            if fix_at.len() < n {
                fix_at.resize_default(n);
            }
            if epi_at.len() < n {
                epi_at.resize_default(n);
            }
            if ibr_at.len() < n {
                ibr_at.resize_default(n);
            }
            fill(&mut bflags, n, 0u8);

            {
                let bf = bflags.index_range_mut(0..n);
                let fixp = fix_at.index_range_mut(0..n);
                let epip = epi_at.index_range_mut(0..n);
                let ibrp = ibr_at.index_range_mut(0..n);
                let code = self.code[0..n];
                for q in 0..self.cr.rels.len() {
                    let at = self.cr.rels[q].at as usize;
                    if at < n {
                        bf[at] |= BF_REL_TAIL;
                    }
                }
                for q in 0..self.cr.tails.len() {
                    let at = (self.cr.tails[q] >> 32) as usize;
                    if at < n {
                        bf[at] |= BF_REL_TAIL;
                    }
                }
                for q in 0..self.vol_ranges.len() {
                    let r = self.vol_ranges[q];
                    let mut j = (r >> 32) as usize;
                    let hi = ((r & 0xFFFFFFFF) as usize).min(n);
                    while j < hi {
                        bf[j] |= BF_VOL;
                        j += 1;
                    }
                }
                for q in 0..self.cr.fix.len() {
                    let w = (self.cr.fix[q] >> 32) as usize;
                    if w < n {
                        fixp[w] = q as u32;
                        bf[w] |= BF_FIX;
                    }
                }
                for q in 0..self.cr.epi.len() {
                    let w = self.cr.epi[q] as usize;
                    if w < n {
                        epip[w] = q as u32;
                        bf[w] |= BF_EPI;
                    }
                }
                for q in 0..self.p_ibr.len() {
                    let w = self.p_ibr[q].0 as usize;
                    if w < n {
                        ibrp[w] = q as u32;
                        bf[w] |= BF_IBR;
                    }
                }
                for q in 0..self.p_iadr.len() {
                    let (ai, tgt, _) = self.p_iadr[q];
                    if tgt >= 0 && tgt < n as i64 {
                        let mut k = tgt as usize;
                        while k < n && (code[k] & 0xFC000000) == 0x14000000 && (bf[k] & BF_REL_TAIL) == 0 {
                            bf[k] |= BF_JT;
                            k += 1;
                        }
                    }
                    if ai as usize < n {
                        bf[ai as usize] |= BF_JT;
                    }
                }
            }

            fill(&mut fix_dead, self.cr.fix.len(), false);
            fill(&mut ibr_dead, self.p_ibr.len(), false);
            fill(&mut epi_dead, self.cr.epi.len(), false);
            let allow_cond_epi = !self.cr.shrink && !self.pm && ra == NONE;
            let mut pass_changed = false;
            let mut any_dead = false;

            for i in 0..n {
                let bfi = bflags[i];
                if (bfi & (BF_FIX | BF_IBR)) == 0 || (bfi & (BF_PROT | BF_EPI)) != 0 {
                    continue;
                }
                let w = self.code[i];
                let uncond = (w & 0xFC000000) == 0x14000000;
                let cond = (w & 0xFF000010) == 0x54000000 || (w & 0x7E000000) == 0x34000000 || (w & 0x7E000000) == 0x36000000;
                if !uncond && !cond {
                    continue;
                }
                let mut mid: u32 = NONE;
                if (bfi & BF_FIX) != 0 {
                    mid = self.mir_buf.fix_tgt[i];
                } else {
                    let t = self.p_ibr[ibr_at[i] as usize].1;
                    if t >= 0 && t <= n as i64 {
                        mid = t as u32;
                    }
                }
                if mid == NONE || mid as usize >= n {
                    continue;
                }
                let mut best_tgt: u32 = NONE;
                let mut best_fix_k: u32 = NONE;
                let mut best_to_epi = false;
                let mut cur = mid;
                for _ in 0..8u32 {
                    if cur as usize >= n {
                        break;
                    }
                    let cbf = bflags[cur as usize];
                    let cw = self.code[cur as usize];
                    if (cw & 0xFC000000) != 0x14000000 || (cbf & BF_PROT) != 0 {
                        break;
                    }
                    if ra != NONE && i as u32 < ra != cur < ra {
                        break;
                    }
                    if (cbf & BF_EPI) != 0 {
                        if (uncond || allow_cond_epi) && (ra == NONE || cur < ra == n as u32 < ra) {
                            best_tgt = n as u32;
                            best_fix_k = NONE;
                            best_to_epi = true;
                        }
                        break;
                    }
                    let mut nxt: u32 = NONE;
                    let mut nxt_k: u32 = NONE;
                    if (cbf & BF_FIX) != 0 && !fix_dead[fix_at[cur as usize] as usize] {
                        nxt = self.mir_buf.fix_tgt[cur as usize];
                        nxt_k = (self.cr.fix[fix_at[cur as usize] as usize] & 0xFFFFFFFF) as u32;
                    } else if (cbf & BF_IBR) != 0 && !ibr_dead[ibr_at[cur as usize] as usize] {
                        let t = self.p_ibr[ibr_at[cur as usize] as usize].1;
                        if t >= 0 && t <= n as i64 {
                            nxt = t as u32;
                        }
                    }
                    if nxt == NONE || nxt == cur || nxt == i as u32 {
                        break;
                    }
                    if ra != NONE && cur < ra != nxt < ra {
                        break;
                    }
                    best_tgt = nxt;
                    best_fix_k = nxt_k;
                    best_to_epi = false;
                    cur = nxt;
                }
                if best_tgt == NONE {
                    if uncond && (bfi & BF_JT) == 0 && self.code[mid as usize] == a::RET && (bflags[mid as usize] & BF_PROT) == 0 && (ra == NONE || i as u32 < ra == mid < ra) {
                        if (bfi & BF_FIX) != 0 {
                            fix_dead[fix_at[i] as usize] = true;
                            bflags[i] &= ~BF_FIX;
                        } else if (bfi & BF_IBR) != 0 {
                            ibr_dead[ibr_at[i] as usize] = true;
                            bflags[i] &= ~BF_IBR;
                        }
                        self.code[i] = a::RET;
                        pass_changed = true;
                    }
                    continue;
                }
                let dist_w = best_tgt as i64 - i as i64;
                let is_tbz = (w & 0x7E000000) == 0x36000000;
                let chk_w = if best_to_epi && !uncond {
                    dist_w + 64
                } else {
                    dist_w
                };
                if !a::reaches(w, chk_w * 4) || is_tbz && (dist_w > 7000 || dist_w < -7000) {
                    continue;
                }
                if best_to_epi {
                    if (bfi & BF_FIX) != 0 {
                        fix_dead[fix_at[i] as usize] = true;
                        bflags[i] &= ~BF_FIX;
                    } else if (bfi & BF_IBR) != 0 {
                        ibr_dead[ibr_at[i] as usize] = true;
                        bflags[i] &= ~BF_IBR;
                    }
                    epi_at[i] = self.cr.epi.len() as u32;
                    bflags[i] |= BF_EPI;
                    self.cr.epi.push(i as u32);
                    epi_dead.push(false);
                    self.code[i] = a::repatch(w, 0);
                    pass_changed = true;
                } else if best_fix_k != NONE && (bfi & BF_FIX) != 0 {
                    let fq = fix_at[i] as usize;
                    self.cr.fix[fq] = i as u64 << 32 | best_fix_k as u64;
                    self.mir_buf.fix_tgt[i] = best_tgt;
                    pass_changed = true;
                } else if (bfi & BF_IBR) != 0 && best_tgt < n as u32 {
                    let iq = ibr_at[i] as usize;
                    self.p_ibr[iq] = (i as u32, best_tgt as i64);
                    self.code[i] = a::repatch(w, (dist_w * 4) as i32);
                    pass_changed = true;
                } else if (bfi & BF_FIX) != 0 && best_fix_k == NONE && best_tgt < n as u32 && ra == NONE {
                    fix_dead[fix_at[i] as usize] = true;
                    bflags[i] = bflags[i] & ~BF_FIX | BF_IBR;
                    ibr_at[i] = self.p_ibr.len() as u32;
                    self.p_ibr.push((i as u32, best_tgt as i64));
                    ibr_dead.push(false);
                    self.code[i] = a::repatch(w, (dist_w * 4) as i32);
                    pass_changed = true;
                }
            }

            for i in 0..n - 1 {
                if self.far {
                    break;
                }
                let bf0 = bflags[i];
                if (bf0 & (BF_FIX | BF_IBR)) == 0 || (bf0 & (BF_PROT | BF_JT | BF_EPI)) != 0 {
                    continue;
                }
                let bf1 = bflags[i + 1];
                if (bf1 & (BF_FIX | BF_IBR | BF_EPI)) == 0 || (bf1 & (BF_PROT | BF_JT)) != 0 {
                    continue;
                }
                if (self.p_flags[i] & 16) != 0 || (self.p_flags[i + 1] & (16 | PF_TARGET)) != 0 || (bf1 & BF_EPI) != 0 && !allow_cond_epi {
                    continue;
                }
                let w0 = self.code[i];
                let w1 = self.code[i + 1];
                let is_cond = (w0 & 0xFF000010) == 0x54000000 || (w0 & 0x7E000000) == 0x34000000 || (w0 & 0x7E000000) == 0x36000000;
                if !is_cond || (w1 & 0xFC000000) != 0x14000000 {
                    continue;
                }
                let mut t0: u32 = NONE;
                if (bf0 & BF_FIX) != 0 && !fix_dead[fix_at[i] as usize] {
                    t0 = self.mir_buf.fix_tgt[i];
                } else if (bf0 & BF_IBR) != 0 && !ibr_dead[ibr_at[i] as usize] {
                    let t = self.p_ibr[ibr_at[i] as usize].1;
                    if t >= 0 && t <= n as i64 {
                        t0 = t as u32;
                    }
                }
                if t0 != (i + 2) as u32 || ra != NONE && i as u32 < ra != t0 < ra {
                    continue;
                }
                let is_epi1 = (bf1 & BF_EPI) != 0 && !epi_dead[epi_at[i + 1] as usize];
                let mut t1: u32 = NONE;
                let mut k1: u32 = NONE;
                if is_epi1 {
                    t1 = n as u32;
                } else if (bf1 & BF_FIX) != 0 && !fix_dead[fix_at[i + 1] as usize] {
                    t1 = self.mir_buf.fix_tgt[i + 1];
                    k1 = (self.cr.fix[fix_at[i + 1] as usize] & 0xFFFFFFFF) as u32;
                } else if (bf1 & BF_IBR) != 0 && !ibr_dead[ibr_at[i + 1] as usize] {
                    let t = self.p_ibr[ibr_at[i + 1] as usize].1;
                    if t >= 0 && t <= n as i64 {
                        t1 = t as u32;
                    }
                }
                if t1 == NONE || t1 as usize > n || ra != NONE && (i as u32 < ra != t0 < ra || i as u32 < ra != t1 < ra) {
                    continue;
                }
                let inv = if (w0 & 0xFF000010) == 0x54000000 {
                    w0 ^ 1u32
                } else {
                    w0 ^ 0x01000000u32
                };
                let dist_w = t1 as i64 - i as i64;
                let is_tbz = (inv & 0x7E000000) == 0x36000000;
                let chk_w = if is_epi1 {
                    dist_w + 64
                } else {
                    dist_w
                };
                if !a::reaches(inv, chk_w * 4) || is_tbz && (dist_w > 7000 || dist_w < -7000) {
                    continue;
                }
                if (bf0 & BF_FIX) != 0 {
                    fix_dead[fix_at[i] as usize] = true;
                    bflags[i] &= ~BF_FIX;
                } else if (bf0 & BF_IBR) != 0 {
                    ibr_dead[ibr_at[i] as usize] = true;
                    bflags[i] &= ~BF_IBR;
                }
                if is_epi1 {
                    let eq = epi_at[i + 1] as usize;
                    self.cr.epi[eq] = i as u32;
                    epi_at[i] = eq as u32;
                    bflags[i] |= BF_EPI;
                    bflags[i + 1] &= ~BF_EPI;
                    self.code[i] = a::repatch(inv, 0);
                } else if k1 != NONE {
                    let fq = fix_at[i + 1] as usize;
                    self.cr.fix[fq] = i as u64 << 32 | k1 as u64;
                    fix_at[i] = fq as u32;
                    bflags[i] |= BF_FIX;
                    bflags[i + 1] &= ~BF_FIX;
                    self.mir_buf.fix_tgt[i] = t1;
                    self.code[i] = a::repatch(inv, 0);
                } else {
                    let iq = ibr_at[i + 1] as usize;
                    self.p_ibr[iq] = (i as u32, t1 as i64);
                    ibr_at[i] = iq as u32;
                    bflags[i] |= BF_IBR;
                    bflags[i + 1] &= ~BF_IBR;
                    self.code[i] = a::repatch(inv, (dist_w * 4) as i32);
                }
                self.p_flags[i + 1] |= 16;
                pass_changed = true;
                any_dead = true;
            }

            let mut prev_uncond = false;
            {
                let code = self.code[0..n];
                let pflags = self.p_flags.index_range_mut(0..n);
                let bf = bflags.index_range_mut(0..n);
                let fixp = fix_at[0..n];
                let epip = epi_at[0..n];
                let ibrp = ibr_at[0..n];
                for i in 0..n {
                    let pfi = pflags[i];
                    if (pfi & 16) != 0 {
                        continue;
                    }
                    let w = code[i];
                    let uncond_b = (w & 0xFC000000) == 0x14000000;
                    let bfi = bf[i];
                    if uncond_b && (bfi & (BF_PROT | BF_JT)) == 0 {
                        if prev_uncond && (pfi & PF_TARGET) == 0 {
                            if (bfi & BF_EPI) != 0 {
                                epi_dead[epip[i] as usize] = true;
                                bf[i] &= ~BF_EPI;
                            } else if (bfi & BF_FIX) != 0 {
                                fix_dead[fixp[i] as usize] = true;
                                bf[i] &= ~BF_FIX;
                            } else if (bfi & BF_IBR) != 0 {
                                ibr_dead[ibrp[i] as usize] = true;
                                bf[i] &= ~BF_IBR;
                            }
                            pflags[i] = pfi | 16;
                            pass_changed = true;
                            any_dead = true;
                            continue;
                        }
                        if (bfi & BF_EPI) != 0 {
                            prev_uncond = true;
                            continue;
                        }
                        let mut nxt_live = i + 1;
                        while nxt_live < n && (pflags[nxt_live] & 16) != 0 {
                            nxt_live += 1;
                        }
                        let mut tgt: u32 = NONE;
                        if (bfi & BF_FIX) != 0 && !fix_dead[fixp[i] as usize] {
                            tgt = self.mir_buf.fix_tgt[i];
                        } else if (bfi & BF_IBR) != 0 && !ibr_dead[ibrp[i] as usize] {
                            let t = self.p_ibr[ibrp[i] as usize].1;
                            if t >= 0 && t <= n as i64 {
                                tgt = t as u32;
                            }
                        }
                        if nxt_live < n && tgt == nxt_live as u32 && (ra == NONE || i as u32 < ra == tgt < ra) {
                            if (bfi & BF_FIX) != 0 {
                                fix_dead[fixp[i] as usize] = true;
                                bf[i] &= ~BF_FIX;
                            } else if (bfi & BF_IBR) != 0 {
                                ibr_dead[ibrp[i] as usize] = true;
                                bf[i] &= ~BF_IBR;
                            }
                            pflags[i] = pfi | 16;
                            pass_changed = true;
                            any_dead = true;
                            continue;
                        }
                    }
                    prev_uncond = uncond_b || w == a::RET || (w & 0xFFFFFC1F) == 0xD61F0000 || (w & 0xFFE0001F) == 0xD4200000;
                }
            }

            if !pass_changed {
                break;
            }
            let mut nf: usize = 0;
            for q in 0..self.cr.fix.len() {
                if !fix_dead[q] {
                    self.cr.fix[nf] = self.cr.fix[q];
                    nf += 1;
                }
            }
            self.cr.fix.truncate(nf);
            let mut ni_br: usize = 0;
            for q in 0..self.p_ibr.len() {
                if !ibr_dead[q] {
                    self.p_ibr[ni_br] = self.p_ibr[q];
                    ni_br += 1;
                }
            }
            self.p_ibr.truncate(ni_br);
            let mut ne: usize = 0;
            for q in 0..self.cr.epi.len() {
                if !epi_dead[q] {
                    self.cr.epi[ne] = self.cr.epi[q];
                    ne += 1;
                }
            }
            self.cr.epi.truncate(ne);

            if any_dead {
                self.p_out.truncate(0);
                self.p_out.reserve(n);
                for i in 0..n {
                    self.p_remap[i] = self.p_out.len() as u32;
                    if (self.p_flags[i] & 16) == 0 {
                        self.p_out.push(self.code[i]);
                    }
                }
                self.apply_code_remap(n);
            }
        }
        self.tk_u3 = fix_at;
        self.tk_u4 = epi_at;
        self.tk_u5 = ibr_at;
        self.tk_u8_0 = bflags;
        self.tk_b3 = epi_dead;
        self.tk_b8 = fix_dead;
        self.tk_b9 = ibr_dead;
    }

    const fn tail_match_len(self: &Self, i: usize, bend: usize, kind: &Vector<u8>, rel_at: &Vector<u32>) usize {
        let multi_rel = NONE - 1;
        let z0 = kind[i] >> 4 & 3;
        let mut len: usize = 0;
        let mut ia = i;
        let mut ib = bend;
        while ia > 0 && ib > 0 && len < 64 {
            ia -= 1;
            ib -= 1;
            if ia == ib || i < bend && ib <= i || bend < i && ia <= bend {
                break;
            }
            if (kind[ia] & 4) != 0 || (self.p_flags[ia] & 16) != 0 || (self.p_flags[ib] & 16) != 0 {
                break;
            }
            if len != 0 && (self.p_flags[ia + 1] & PF_TARGET) != 0 {
                break;
            }
            if (kind[ia] >> 4 & 3) != z0 || (kind[ib] >> 4 & 3) != z0 {
                break;
            }
            if (kind[ia] & 9) != 0 || (kind[ib] & 9) != 0 {
                break;
            }
            let wa = self.code[ia];
            if wa != self.code[ib] {
                break;
            }
            if (wa & 0xFC000000) == 0x14000000 || (wa & 0xFF000010) == 0x54000000 || (wa & 0x7E000000) == 0x34000000 || (wa & 0x7E000000) == 0x36000000 || (wa & 0x9F000000) == 0x10000000 || wa == a::RET || (wa & 0xFFFFFC1F) == 0xD61F0000 || (wa & 0xFFE0001F) == 0xD4200000 {
                break;
            }
            let rqa = rel_at[ia];
            let rqb = rel_at[ib];
            if rqa == multi_rel || rqb == multi_rel || rqa == NONE != (rqb == NONE) {
                break;
            }
            if rqa == NONE {
                if (wa & 0xFC000000) == 0x94000000 || (wa & 0x9F000000) == 0x90000000 {
                    break;
                }
            } else {
                let ra_r = self.cr.rels[rqa as usize];
                let rb_r = self.cr.rels[rqb as usize];
                let ok_k = ra_r.kind == a::R_BRANCH26 || ra_r.kind == a::R_PAGE21 || ra_r.kind == a::R_PAGEOFF12 || ra_r.kind == a::R_GOT_PAGE21 || ra_r.kind == a::R_GOT_PAGEOFF12;
                if !ok_k || ra_r.kind != rb_r.kind || ra_r.sym != rb_r.sym || ra_r.addend != rb_r.addend {
                    break;
                }
            }
            len += 1;
        }
        return len;
    }

    // Deduplicate identical trailing ARM64 instruction suffixes across blocks
    // converging on the same successor (`b`, `ret`, or epilogue) by hashing
    // suffix windows and redirecting duplicate tails to a single shared suffix.
    fn merge_tails(self: &mut Self) bool {
        // Phase 1: mark pinned instructions (relocs, noreturn, fixups, `adr`, epilogues).
        let p_rl = self.cr.p();
        let n = self.code.len();
        if !p_rl.tail || p_rl.debug || n < 6 || self.vol_ranges.len() != 0 || self.far {
            return false;
        }
        self.rebuild_mir_meta(n);
        let ra = if self.cr.shrink {
            self.cr.rare_at(n as u32)
        } else {
            NONE
        };
        let out_lo = if self.outlined_lo != NONE && self.outlined_lo as usize < n {
            self.outlined_lo as usize
        } else {
            n
        };
        let mut kind = replace(&mut self.tk_u8_0, Vector::<u8>::new());
        let mut rec = replace(&mut self.tk_u0, Vector::<u32>::new());
        let mut rel_at = replace(&mut self.tk_u1, Vector::<u32>::new());
        let mut br_tgt = replace(&mut self.tk_u2, Vector::<u32>::new());
        let mut rel_remap = replace(&mut self.tk_u3, Vector::<u32>::new());
        let mut c_info = replace(&mut self.tk_u64_0, Vector::<u64>::new());
        let mut c_tkey = replace(&mut self.tk_u64_1, Vector::<u64>::new());
        let mut buckets = replace(&mut self.tk_mt_buckets, Map::<u64, u32>::new());
        let mut rel_dead = replace(&mut self.tk_b0, Vector::<bool>::new());
        defer {
            self.tk_u8_0 = kind;
            self.tk_u0 = rec;
            self.tk_u1 = rel_at;
            self.tk_u2 = br_tgt;
            self.tk_u3 = rel_remap;
            self.tk_u64_0 = c_info;
            self.tk_u64_1 = c_tkey;
            self.tk_mt_buckets = buckets;
            self.tk_b0 = rel_dead;
        }
        kind.truncate(0);
        kind.reserve(n);
        for i in 0..n {
            let z: u8 = if ra != NONE && i < ra as usize {
                0
            } else if i < out_lo {
                1
            } else {
                2
            };
            kind.push(z << 4 | ast::pick((self.p_flags[i] & PF_NORET) != 0, 2u8, 0u8));
        }
        fill(&mut rec, n, NONE);
        fill(&mut rel_at, n, NONE);
        fill(&mut br_tgt, n, NONE);
        let multi_rel = NONE - 1;
        for q in 0..self.cr.rels.len() {
            let at = self.cr.rels[q].at as usize;
            if at < n {
                rel_at[at] = if rel_at[at] == NONE {
                    q as u32
                } else {
                    multi_rel
                };
            }
        }
        for q in 0..self.noret_rels.len() {
            let raw = self.noret_rels[q];
            if (raw & NORET_TERM) == 0 {
                continue;
            }
            let rq = (raw & ~NORET_TERM) as usize;
            if rq < self.cr.rels.len() {
                let r = self.cr.rels[rq];
                if r.at as usize < n && r.kind == a::R_BRANCH26 {
                    kind[r.at as usize] |= 2;
                }
            }
        }
        for q in 0..self.cr.fix.len() {
            let w = (self.cr.fix[q] >> 32) as usize;
            if w < n {
                rec[w] = q as u32;
                kind[w] |= 8;
                if self.mir_buf.fix_tgt[w] as usize <= n {
                    br_tgt[w] = self.mir_buf.fix_tgt[w];
                }
            }
        }
        for q in 0..self.p_ibr.len() {
            let (ow, ot) = self.p_ibr[q];
            let w = ow as usize;
            if w < n {
                rec[w] = q as u32;
                kind[w] = kind[w] & 0x3F | 0x48;
                if ot >= 0 && ot <= n as i64 {
                    br_tgt[w] = ot as u32;
                }
            }
        }
        for q in 0..self.cr.epi.len() {
            let w = self.cr.epi[q] as usize;
            if w < n {
                rec[w] = q as u32;
                kind[w] = kind[w] & 0x3F | 0x88;
            }
        }
        for q in 0..self.cr.tails.len() {
            let w = (self.cr.tails[q] >> 32) as usize;
            if w < n {
                rec[w] = q as u32;
                kind[w] = kind[w] & 0x3F | 0xC8;
            }
        }
        for q in 0..self.p_iadr.len() {
            let (ai, tgt, _) = self.p_iadr[q];
            if tgt >= 0 && tgt < n as i64 {
                let mut k = tgt as usize;
                while k < n && (self.code[k] & 0xFC000000) == 0x14000000 && rel_at[k] == NONE && (kind[k] & 0xC8) != 0xC8 {
                    kind[k] |= 1;
                    k += 1;
                }
            }
            if ai as usize < n {
                kind[ai as usize] |= 1;
            }
        }

        c_info.truncate(0);
        c_tkey.truncate(0);
        buckets.clear();
        // Phase 2: bucket converging block suffixes and match longest safe merges.
        for t in 1..n + 1 {
            if t < n && (self.p_flags[t] & PF_TARGET) == 0 {
                continue;
            }
            let prev = t - 1;
            if t < n && (kind[prev] >> 4 & 3) != (kind[t] >> 4 & 3) {
                continue;
            }
            let pw = self.code[prev];
            if (kind[prev] & 11) != 0 || (pw & 0xFC000000) == 0x14000000 || pw == a::RET || (pw & 0xFFFFFC1F) == 0xD61F0000 || (pw & 0xFFE0001F) == 0xD4200000 {
                continue;
            }
            let z = (kind[prev] >> 4 & 3) as u64;
            let tkey = if t == n {
                2u64 << 60 | z << 56
            } else {
                1u64 << 60 | z << 56 | t as u64
            };
            let rsym = if rel_at[prev] != NONE && rel_at[prev] != multi_rel {
                self.cr.rels[rel_at[prev] as usize].sym as u64
            } else {
                0u64
            };
            let bkey = pcfg::tail_bkey(tkey, pw, rsym);
            pcfg::tail_push(&mut c_info, &mut c_tkey, &mut buckets, bkey, tkey, t as u32, true);
        }

        rel_dead.truncate(0);
        let mut any_rel_dead = false;
        let mut changed = false;

        for i in 1..n {
            if (kind[i] & 1) != 0 || (self.p_flags[i] & 16) != 0 {
                continue;
            }
            let w = self.code[i];
            let z = (kind[i] >> 4 & 3) as u64;
            let rtype = kind[i] >> 6;
            let mut tkey: u64 = 0;
            let mut is_cold = false;
            if (w & 0xFC000000) == 0x14000000 && (kind[i] & 8) != 0 {
                if rtype == 2 {
                    tkey = 2u64 << 60 | z << 56;
                } else if rtype == 3 {
                    let os = (self.cr.tails[rec[i] as usize] & 0xFFFFFFFF) as u32;
                    tkey = 3u64 << 60 | z << 56 | os as u64;
                } else if rel_at[i] == NONE {
                    let t = br_tgt[i];
                    if t != NONE && t as usize < n {
                        tkey = 1u64 << 60 | z << 56 | t as u64;
                    }
                }
            } else if (kind[i] & 2) != 0 && (w & 0xFC000000) == 0x94000000 && rel_at[i] != NONE && rel_at[i] != multi_rel {
                let r = self.cr.rels[rel_at[i] as usize];
                if r.kind == a::R_BRANCH26 && r.addend == 0 {
                    tkey = 4u64 << 60 | z << 56 | r.sym as u64;
                    is_cold = true;
                }
            }
            if tkey == 0 || (kind[i - 1] >> 4 & 3) != z as u8 {
                continue;
            }
            let pw = self.code[i - 1];
            let rsym = if rel_at[i - 1] != NONE && rel_at[i - 1] != multi_rel {
                self.cr.rels[rel_at[i - 1] as usize].sym as u64
            } else {
                0u64
            };
            let bkey = tkey.wrapping_mul(0x9E3779B97F4A7C15u64) ^ (pw as u64).wrapping_mul(0xBF58476D1CE4E5B9u64) ^ rsym.wrapping_mul(
                0x94D049BB133111EBu64,
            );

            let mut best_b: u32 = NONE;
            let mut best_len: usize = 0;
            let mut best_fall = false;
            if (kind[i] & 4) == 0 && (self.p_flags[i] & PF_TARGET) == 0 {
                let mut cur = switch buckets.get(&bkey) {
                    Some(x) => *x,
                    None => 0x3FFFFFFFu32,
                };
                let mut steps: u32 = 0;
                while cur != 0x3FFFFFFFu32 && steps < 24 {
                    steps += 1;
                    let ci = cur as usize;
                    let info = c_info[ci];
                    cur = (info & 0x3FFFFFFFu64) as u32;
                    if c_tkey[ci] != tkey {
                        continue;
                    }
                    let bend = (info >> 32) as usize;
                    let bfall = (info >> 31 & 1) != 0;
                    if !bfall && (self.p_flags[bend] & 16) != 0 {
                        continue;
                    }
                    let len = self.tail_match_len(i, bend, &kind, &rel_at);
                    let min_len: usize = ast::pick(bfall || is_cold, 1usize, 2usize);
                    if len >= min_len && (len > best_len || len == best_len && bfall && !best_fall) {
                        best_len = len;
                        best_b = bend as u32;
                        best_fall = bfall;
                    }
                }
            }

            if best_b != NONE {
                let a_start = i - best_len;
                let b_start = best_b as usize - best_len;
                let b_hi = ast::pick(best_fall, best_b as usize - 1, best_b as usize);
                for k in b_start..b_hi + 1 {
                    kind[k] |= 4;
                }
                for k in a_start..i + 1 {
                    if rel_at[k] != NONE && rel_at[k] != multi_rel {
                        if rel_dead.len() == 0 {
                            fill(&mut rel_dead, self.cr.rels.len(), false);
                        }
                        rel_dead[rel_at[k] as usize] = true;
                        rel_at[k] = NONE;
                        any_rel_dead = true;
                    }
                    if k > a_start {
                        self.p_flags[k] |= 16;
                    }
                }
                if (kind[i] & 8) != 0 {
                    let rq = rec[i] as usize;
                    if rtype == 0 {
                        self.cr.fix[rq] = ~0u64;
                    } else if rtype == 1 {
                        self.p_ibr[rq] = (NONE, 0);
                    } else if rtype == 2 {
                        self.cr.epi[rq] = NONE;
                    } else {
                        self.cr.tails[rq] = ~0u64;
                    }
                }
                self.code[a_start] = a::b(((b_start as i64 - a_start as i64) * 4) as i32);
                self.p_ibr.push((a_start as u32, b_start as i64));
                kind[a_start] |= 4;
                changed = true;
                continue;
            }

            pcfg::tail_push(&mut c_info, &mut c_tkey, &mut buckets, bkey, tkey, i as u32, false);
        }

        // Phase 3: compact merged tails, drop dead relocations, and remap offsets.
        if !changed {
            return false;
        }
        let mut nf: usize = 0;
        for q in 0..self.cr.fix.len() {
            if self.cr.fix[q] != ~0u64 {
                self.cr.fix[nf] = self.cr.fix[q];
                nf += 1;
            }
        }
        self.cr.fix.truncate(nf);
        let mut ni_br: usize = 0;
        for q in 0..self.p_ibr.len() {
            if self.p_ibr[q].0 != NONE {
                self.p_ibr[ni_br] = self.p_ibr[q];
                ni_br += 1;
            }
        }
        self.p_ibr.truncate(ni_br);
        let mut ne: usize = 0;
        for q in 0..self.cr.epi.len() {
            if self.cr.epi[q] != NONE {
                self.cr.epi[ne] = self.cr.epi[q];
                ne += 1;
            }
        }
        self.cr.epi.truncate(ne);
        let mut nt: usize = 0;
        for q in 0..self.cr.tails.len() {
            if self.cr.tails[q] != ~0u64 {
                self.cr.tails[nt] = self.cr.tails[q];
                nt += 1;
            }
        }
        self.cr.tails.truncate(nt);
        if any_rel_dead {
            fill(&mut rel_remap, self.cr.rels.len(), NONE);
            let mut nrel: usize = 0;
            for q in 0..self.cr.rels.len() {
                if !rel_dead[q] {
                    rel_remap[q] = nrel as u32;
                    self.cr.rels[nrel] = self.cr.rels[q];
                    nrel += 1;
                }
            }
            self.cr.rels.truncate(nrel);
            self.remap_rel_tables(&rel_remap);
        }

        self.p_out.truncate(0);
        self.p_out.reserve(n);
        for i in 0..n {
            self.p_remap[i] = self.p_out.len() as u32;
            if (self.p_flags[i] & 16) == 0 {
                self.p_out.push(self.code[i]);
            }
        }
        self.apply_code_remap(n);
        return true;
    }

    // Fold `adrp rd, sym@PAGE` + `add rd, rd, sym@PAGEOFF` + load/store pairs
    // into `adrp rd, sym@PAGE` + `[rd, sym@PAGEOFF]` directly in the load/store
    // immediate when alignment matches access size and `rd` is dead afterward.
    fn fold_pageoff(self: &mut Self) {
        let n = self.code.len();
        if n < 2 || self.cr.rels.len() == 0 {
            return;
        }
        let mut any_cand = false;
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            if r.at as usize < n && (r.kind == a::R_PAGEOFF12 || r.kind == a::R_PAGE21) {
                any_cand = true;
                break;
            }
        }
        if !any_cand {
            return;
        }
        self.rebuild_mir_meta(n);
        self.mir_buf.insts.truncate(0);
        self.mir_buf.insts.reserve(n);
        for i in 0..n {
            let pinned = (self.p_flags[i] & PF_PIN) != 0;
            self.mir_buf.insts.push(mir::decode_minst(self.code[i], i as u32, pinned));
        }
        let mut changed = false;
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            if r.kind != a::R_PAGEOFF12 || r.at as usize >= n {
                continue;
            }
            let i = r.at as usize;
            if (self.p_flags[i] & (PF_TARGET | 16)) != 0 {
                continue;
            }
            let w = self.code[i];
            if (w & 0xFFC00000) != 0x91000000 || (w >> 10 & 0xFFF) != 0 {
                continue;
            }
            let xr = w & 31;
            if xr != (w >> 5 & 31) || xr >= 31 {
                continue;
            }
            let mut multi_rel = false;
            for q2 in 0..self.cr.rels.len() {
                if q2 != q && self.cr.rels[q2].at as usize == i {
                    multi_rel = true;
                    break;
                }
            }
            if multi_rel {
                continue;
            }
            let xr_bit = 1u64 << xr as u64;
            let lim = (i + 9).min(n);
            for j in i + 1..lim {
                if (self.p_flags[j] & (PF_TARGET | PF_PIN | 16)) != 0 {
                    break;
                }
                let mj = self.mir_buf.insts[j];
                if (mj.fl & (mir::MF_BRANCH | mir::MF_CALL | mir::MF_VOL)) != 0 {
                    break;
                }
                let wj = self.code[j];
                if (wj & 0x3B000000) == 0x39000000 && (mj.fl & mir::MF_WB) == 0 {
                    let (ok, m, load, rt, rn, off) = mir::decode_single_ldst(wj);
                    if ok && rn == xr && off >= 0 && (load || m >= a::M_VB || rt != xr) {
                        let sz = 1u32 << a::msize(m);
                        let o_fp = self.cr.obj();
                        let osym = o_fp.syms[r.sym as usize];
                        let aligned = if sz == 1 {
                            true
                        } else if osym.sec != ob::NOSEC {
                            osym.lead == 0 && 1u32 << osym.al >= sz
                        } else {
                            let pkg = self.cr.p();
                            let psy = pkg.find_symbol(o_fp.name_of(r.sym));
                            psy != NONE && pkg.defines(psy) && pkg.syms[psy as usize].kind == SK_DATA && 1u32 << pkg.data_align(
                                psy,
                            ) >= sz
                        };
                        let new_add = r.addend + off as i64;
                        let add_ok = new_add >= 0 && new_add % sz as i64 == 0 && (self.elf || new_add <= 0x7FFFFF);
                        let page_ok = off == 0 || q > 0 && i > 0 && {
                            let rp = self.cr.rels[q - 1];
                            rp.kind == a::R_PAGE21 && rp.at as usize == i - 1 && rp.sym == r.sym && rp.addend == r.addend && (self.code[i - 1] & 0x9F00001F) == (0x90000000 | xr)
                        };
                        let xr_dead = load && m < a::M_VB && rt == xr || mir::reg_dead_at(
                            &self.mir_buf.insts,
                            self.p_flags[0..n],
                            &self.mir_buf.fix_tgt,
                            j + 1,
                            xr,
                            self.mir_buf.dead_at_ret,
                        );
                        if aligned && add_ok && page_ok && xr_dead {
                            let nw = a::ldst_uimm(m, load, rt, xr, 0);
                            self.code[j] = nw;
                            self.cr.rels.index_mut(q).at = j as u32;
                            if off > 0 {
                                self.cr.rels.index_mut(q).addend = new_add;
                                self.cr.rels.index_mut(q - 1).addend = new_add;
                            }
                            self.p_flags[i] |= 16;
                            self.p_flags[j] |= PF_PIN;
                            self.mir_buf.insts.index_mut(i).fl |= mir::MF_DEAD;
                            self.mir_buf.insts[j] = mir::decode_minst(nw, j as u32, true);
                            changed = true;
                        }
                        break;
                    }
                }
                if ((mj.rd | mj.wr) & xr_bit) != 0 {
                    break;
                }
            }
        }
        let mut p21_rel = Vector::<u32>::new();
        fill(&mut p21_rel, n, NONE);
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            if r.kind == a::R_PAGE21 && r.at as usize < n && (self.p_flags[r.at as usize] & 16) == 0 {
                let at = r.at as usize;
                if (self.code[at] & 0x9F000000) == 0x90000000 && (self.code[at] & 31) < 31 {
                    p21_rel[at] = q as u32;
                }
            }
        }
        let mut pg_mask: u32 = 0;
        let mut pg_sym: [u32; 32] = [0; 32];
        let mut pg_add: [i64; 32] = [0; 32];
        let mut dead_rels = Vector::<bool>::new();
        let mut any_dead_rel = false;
        for i in 0..n {
            if (self.p_flags[i] & 16) != 0 {
                continue;
            }
            if (self.p_flags[i] & PF_TARGET) != 0 {
                pg_mask = 0;
            }
            let mi = self.mir_buf.insts[i];
            let rq = p21_rel[i];
            if rq != NONE {
                let r = self.cr.rels[rq as usize];
                let rd = self.code[i] & 31;
                if (pg_mask & 1u32 << rd) != 0 && pg_sym[rd as usize] == r.sym && pg_add[rd as usize] == r.addend {
                    self.p_flags[i] |= 16;
                    self.mir_buf.insts.index_mut(i).fl |= mir::MF_DEAD;
                    if !any_dead_rel {
                        dead_rels.resize_default(self.cr.rels.len());
                        any_dead_rel = true;
                    }
                    dead_rels[rq as usize] = true;
                    changed = true;
                    continue;
                }
                pg_mask |= 1u32 << rd;
                pg_sym[rd as usize] = r.sym;
                pg_add[rd as usize] = r.addend;
                continue;
            }
            if (mi.fl & (mir::MF_BRANCH | mir::MF_CALL)) != 0 {
                if (mi.fl & mir::MF_CALL) != 0 {
                    pg_mask &= 0x1FF80000u32;
                } else if mi.op == mir::MO_BR && (mi.sub == 0 || mi.sub == 6 || mi.sub == 7) {
                    pg_mask = 0;
                }
                continue;
            }
            let gwr = (mi.wr & 0x7FFFFFFFu64) as u32;
            if gwr != 0 {
                pg_mask &= ~gwr;
            }
        }
        if any_dead_rel {
            let mut rel_remap = Vector::<u32>::new();
            fill(&mut rel_remap, self.cr.rels.len(), NONE);
            let mut wr: usize = 0;
            for q in 0..self.cr.rels.len() {
                if !dead_rels[q] {
                    rel_remap[q] = wr as u32;
                    self.cr.rels[wr] = self.cr.rels[q];
                    wr += 1;
                }
            }
            self.cr.rels.truncate(wr);
            self.remap_rel_tables(&rel_remap);
        }
        if !changed {
            return;
        }
        self.p_out.truncate(0);
        self.p_out.reserve(n);
        for i in 0..n {
            self.p_remap[i] = self.p_out.len() as u32;
            if (self.p_flags[i] & 16) == 0 {
                self.p_out.push(self.code[i]);
            }
        }
        self.apply_code_remap(n);
    }

    // Outline repeated cold runtime-tick sequences into shared per-object stubs
    // via `self.outliner`, replacing inline call+restore blocks with a single `bl`.
    fn outline_tick_stubs(self: &mut Self) {
        let p_outl = self.cr.p();
        let n = self.code.len();
        if !p_outl.tail || p_outl.debug || n < 2 || self.pm || self.stub || self.cr.copy_k != 0 || (self.cr.opf & lv::OP_ASM) != 0 || self.cr.rels.len() == 0 {
            return;
        }
        let mut any_tk = false;
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            if r.kind == a::R_BRANCH26 && r.at as usize < n && self.code[r.at as usize] == a::bl(0) {
                let nm = self.cr.obj().name_of(r.sym);
                if nm == place::TK_PRE_SYM || nm == place::TK_BOTH_SYM || nm == place::TK_PRE_GP_SYM || nm == place::TK_BOTH_GP_SYM {
                    any_tk = true;
                    break;
                }
            }
        }
        if !any_tk {
            return;
        }
        self.rebuild_mir_meta(n);
        let mut changed = false;
        let mut first_tk = n;
        let mut stub_ws = Vector::<u32>::new();
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            if r.kind != a::R_BRANCH26 || r.at as usize >= n {
                continue;
            }
            let i = r.at as usize;
            if self.code[i] != a::bl(0) || i + 1 >= n {
                continue;
            }
            let nm = self.cr.obj().name_of(r.sym);
            let tk_kind: u32 = if nm == place::TK_PRE_SYM {
                0
            } else if nm == place::TK_BOTH_SYM {
                1
            } else if nm == place::TK_PRE_GP_SYM {
                2
            } else if nm == place::TK_BOTH_GP_SYM {
                3
            } else {
                continue;
            };
            let gp_only = tk_kind >= 2;
            if (self.p_flags[i + 1] & (PF_TARGET | PF_PIN | 16)) != 0 {
                continue;
            }
            let w1 = self.code[i + 1];
            if (w1 & 0xFFE0FFE0) != 0x2A0003E0 {
                continue;
            }
            let r0 = w1 & 31;
            let s0 = w1 >> 16 & 31;
            if r0 >= 29 || r0 == 16 || r0 == 17 || s0 != 16 && s0 != 17 {
                continue;
            }
            let mut cnt: usize = 1;
            let mut r1: u32 = 0xFF;
            let mut s1: u32 = 0;
            if i + 2 < n && (self.p_flags[i + 2] & (PF_TARGET | PF_PIN | 16)) == 0 {
                let w2 = self.code[i + 2];
                if (w2 & 0xFFE0FFE0) == 0x2A0003E0 {
                    let dr = w2 & 31;
                    let sr = w2 >> 16 & 31;
                    if dr < 29 && dr != 16 && dr != 17 && (sr == 16 || sr == 17) {
                        r1 = dr;
                        s1 = sr;
                        cnt = 2;
                    }
                }
            }
            let r1_bit = if cnt == 2 {
                bit(r1 as u8)
            } else {
                0u64
            };
            let clob = bit(r0 as u8) | r1_bit | bit(a::IP0 as u8) | bit(a::IP1 as u8) | bit(a::LR as u8) | ast::pick(
                gp_only,
                0xFFFFFFFFu64 << 32,
                0u64,
            );
            let key0 = tk_kind | r0 << 8 | s0 << 16 | r1 << 24;
            let hit = self.outliner.try_outline_tick(key0, s1, clob);
            if !hit.matched {
                continue;
            }
            let mut esym = hit.sym;
            if hit.need_emit {
                let mut esec = self.cr.cold_sec(self.cold_text());
                if esec == ob::NOSEC {
                    esec = ob::S_TEXT;
                }
                if esec != ob::NOSEC {
                    stub_ws.truncate(0);
                    stub_ws.push(a::ldstp(a::M_X, false, 3, a::FP, a::LR, a::SP, -16));
                    stub_ws.push(a::mov_sp(a::FP, a::SP));
                    stub_ws.push(a::bl(0));
                    stub_ws.push(a::mov_reg(false, r0, s0));
                    if cnt == 2 {
                        stub_ws.push(a::mov_reg(false, r1, s1));
                    }
                    stub_ws.push(a::ldstp(a::M_X, true, 1, a::FP, a::LR, a::SP, 16));
                    stub_ws.push(a::RET);
                    let o_e = self.cr.obj();
                    let enm = format("__sc_out.tk.{}", hit.stub_id);
                    esym = o_e.sym(&enm);
                    let sz = (stub_ws.len() * 4) as u32;
                    let at = o_e.define(esym, esec, 2, sz, ob::SF_FUNC);
                    o_e.put_words(esec, &stub_ws);
                    o_e.reloc(esec, a::R_BRANCH26, at as u32 + 8, r.sym, 0);
                    if self.elf {
                        let empty = Vector::<u32>::new();
                        frame_rules(o_e, esym, sz, &empty, &empty);
                    } else {
                        o_e.frames.push(
                            ob::OFrame { sym: esym, size: sz, cfi_at: 0, cfi_len: 0, compact: 0x04000000, off: 0 },
                        );
                    }
                    self.outliner.bind_sym(hit.stub_id, esym);
                }
            }
            if esym != NONE && esym != mir::OUT_NONE {
                self.cr.rels.index_mut(q).sym = esym;
                self.p_flags[i + 1] |= 16;
                if cnt == 2 {
                    self.p_flags[i + 2] |= 16;
                }
                if i < first_tk {
                    first_tk = i;
                }
                changed = true;
            }
        }
        if !changed {
            return;
        }
        self.p_out.truncate(0);
        self.p_out.reserve(n);
        for i in 0..n {
            self.p_remap[i] = self.p_out.len() as u32;
            if (self.p_flags[i] & 16) == 0 {
                self.p_out.push(self.code[i]);
            }
        }
        let remapped_first = self.p_remap[first_tk];
        if self.outlined_lo == NONE || remapped_first < self.outlined_lo {
            self.outlined_lo = remapped_first;
        }
        self.apply_code_remap(n);
    }

    fn outline_cold_seqs(self: &mut Self) {
        let p_outl = self.cr.p();
        let n = self.code.len();
        if !p_outl.tail || p_outl.debug || n < 4 || self.cr.shrink || self.pm || self.stub || self.cr.copy_k != 0 || (self.cr.opf & (lv::OP_ASM | lv::OP_RETADDR)) != 0 {
            return;
        }
        let local = self.cr.spill_base + self.cr.spill_top + 15 & ~15u32;
        let is_framed = !self.frameless || local > 32768 || self.cr.canary >= 0 || self.calls_before(n as u32);
        if !is_framed {
            return;
        }
        self.rebuild_mir_meta(n);
        let nq = self.cr.lv.order.len();
        for p in 0..nq {
            let blk = self.cr.lv.order[p] as usize;
            let in_loop = blk < self.cr.lv.inner.len() && self.cr.lv.inner[blk] != NONE;
            if in_loop {
                continue;
            }
            if !self.cold_fn && (blk >= self.cr.lv.rare.len() || !self.cr.lv.rare[blk]) {
                continue;
            }
            let lo = self.cr.blk_at[blk] as usize;
            if lo == NONE as usize || lo >= n {
                continue;
            }
            let mut hi = n;
            for p2 in p + 1..nq {
                let at2 = self.cr.blk_at[self.cr.lv.order[p2] as usize] as usize;
                if at2 != NONE as usize && at2 >= lo && at2 <= n {
                    hi = at2;
                    break;
                }
            }
            for k in lo..hi {
                self.p_flags[k] |= 8;
            }
        }

        self.p_out.truncate(0);
        self.p_out.reserve(n);
        let mut new_rels = Vector::<(u32, u32)>::new();
        let mut stub_ws = Vector::<u32>::new();
        let mut changed = false;
        let mut i: usize = 0;
        while i < n {
            if (self.p_flags[i] & (PF_PIN | 8)) != 8 {
                self.p_remap[i] = self.p_out.len() as u32;
                self.p_out.push(self.code[i]);
                i += 1;
                continue;
            }
            let lo = i;
            i += 1;
            while i < n && (self.p_flags[i] & (PF_PIN | PF_TARGET)) == 0 && (self.p_flags[i] & 8) != 0 {
                i += 1;
            }
            let hi = i;
            let seg_len = hi - lo;
            let mut outlined = false;
            if seg_len >= 4 && seg_len <= 16 {
                let hit = self.outliner.try_outline_cold_seq(self.code[lo..hi], false, true);
                if hit.matched {
                    let mut esym = hit.sym;
                    if hit.need_emit {
                        let mut esec = self.cr.cold_sec(self.cold_text());
                        if esec == ob::NOSEC {
                            esec = ob::S_TEXT;
                        }
                        if esec != ob::NOSEC {
                            stub_ws.truncate(0);
                            for q in lo..hi {
                                stub_ws.push(self.code[q]);
                            }
                            stub_ws.push(a::RET);
                            let o_e = self.cr.obj();
                            let enm = format("__sc_out.seq.{}", hit.stub_id);
                            esym = o_e.sym(&enm);
                            let sz = (stub_ws.len() * 4) as u32;
                            let _ = o_e.define(esym, esec, 2, sz, ob::SF_FUNC);
                            o_e.put_words(esec, &stub_ws);
                            if self.elf {
                                let empty = Vector::<u32>::new();
                                leaf_rules(o_e, esym, sz, &empty, &empty, 0, 0);
                            } else {
                                o_e.frames.push(
                                    ob::OFrame {
                                        sym: esym,
                                        size: sz,
                                        cfi_at: 0,
                                        cfi_len: 0,
                                        compact: 0x02000000,
                                        off: 0,
                                    },
                                );
                            }
                            self.outliner.bind_sym(hit.stub_id, esym);
                        }
                    }
                    if esym != NONE && esym != mir::OUT_NONE {
                        let at = self.p_out.len() as u32;
                        for s in lo..hi {
                            self.p_remap[s] = at;
                        }
                        self.p_out.push(a::bl(0));
                        new_rels.push((at, esym));
                        if self.outlined_lo == NONE || at < self.outlined_lo {
                            self.outlined_lo = at;
                        }
                        changed = true;
                        outlined = true;
                    }
                }
            }
            if !outlined {
                for q in lo..hi {
                    self.p_remap[q] = self.p_out.len() as u32;
                    self.p_out.push(self.code[q]);
                }
            }
        }
        if !changed {
            return;
        }
        self.apply_code_remap(n);
        for q in 0..new_rels.len() {
            let (at, esym) = new_rels[q];
            self.cr.rels.push(CRel { at: at, kind: a::R_BRANCH26, sym: esym, addend: 0 });
        }
    }

    pub(module) fn choose_per_csr_split(self: &mut Self, body_n: u32, thru: &Map<u32, u32>) (bool, u32, mir::PerCsrPlan) {
        let empty = mir::analyze_per_csr_shrink(self.code[0..0], 0, 0);
        let n = body_n as usize;
        if n < 4 || self.cr.epi.len() == 0 || self.outlined_lo != NONE {
            return (false, 0, empty);
        }
        fill(&mut self.p_flags, n, 0u8);
        for q in 0..self.cr.fix.len() {
            let w = (self.cr.fix[q] >> 32) as usize;
            if w < n {
                self.p_flags[w] |= PF_FIXUP;
            }
        }
        for q in 0..self.cr.epi.len() {
            let w = self.cr.epi[q] as usize;
            if w < n {
                if (self.code[w] & 0xFC000000) != 0x14000000 {
                    return (false, 0, empty);
                }
                self.p_flags[w] |= PF_FIXUP;
            }
        }
        self.p_ibr.truncate(0);
        for i in 0..n {
            let w = self.code[i];
            if (w & 0x9F000000) == 0x10000000 || (w & 0xFFFFFC1F) == 0xD61F0000 {
                return (false, 0, empty);
            }
            if (self.p_flags[i] & PF_FIXUP) != 0 {
                continue;
            }
            if (w & 0xFC000000) == 0x14000000 {
                let tgt = i as i64 + sext_bits(w & 0x3FFFFFF, 26) as i64;
                self.p_ibr.push((i as u32, tgt));
            } else if (w & 0xFF000010) == 0x54000000 || (w & 0x7E000000) == 0x34000000 {
                let tgt = i as i64 + sext_bits(w >> 5 & 0x7FFFF, 19) as i64;
                self.p_ibr.push((i as u32, tgt));
            } else if (w & 0x7E000000) == 0x36000000 {
                let tgt = i as i64 + sext_bits(w >> 5 & 0x3FFF, 14) as i64;
                self.p_ibr.push((i as u32, tgt));
            }
        }

        let mut best_ok = false;
        let mut best_ra: u32 = 0;
        let mut best_plan = empty;
        let mut best_cold: u32 = 0;
        let nq = self.cr.lv.order.len();
        for p in 1..nq {
            let cand_ra = self.cr.blk_at[self.cr.lv.order[p] as usize];
            if cand_ra == NONE || cand_ra == 0 || cand_ra >= body_n || self.outlined_lo != NONE && cand_ra > self.outlined_lo {
                continue;
            }
            let prev = self.code[cand_ra as usize - 1];
            let uncond = (prev & 0xFC000000) == 0x14000000 || prev == a::RET || (prev & 0xFFE0001F) == 0xD4200000;
            if !uncond {
                continue;
            }
            let mut ibr_cross = false;
            for q in 0..self.p_ibr.len() {
                let (bi, bt) = self.p_ibr[q];
                if bi < cand_ra != bt < cand_ra as i64 {
                    ibr_cross = true;
                    break;
                }
            }
            if ibr_cross {
                continue;
            }
            let mut warm_rets: u32 = 0;
            for q in 0..self.cr.epi.len() {
                if self.cr.epi[q] < cand_ra {
                    warm_rets += 1;
                }
            }
            let mut ent0 = NONE;
            let mut ent1 = NONE;
            let mut ent_cnt: u32 = 0;
            let mut bad_edge = false;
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
                if w < cand_ra && to >= body_n {
                    warm_rets += 1;
                } else if w < cand_ra && to >= cand_ra {
                    if to != ent0 && to != ent1 {
                        if ent_cnt == 0 {
                            ent0 = to;
                        } else if ent_cnt == 1 {
                            ent1 = to;
                        } else {
                            bad_edge = true;
                            break;
                        }
                        ent_cnt += 1;
                    }
                } else if w >= cand_ra && to < cand_ra {
                    bad_edge = true;
                    break;
                }
            }
            if bad_edge || warm_rets == 0 || ent_cnt == 0 {
                continue;
            }
            let plan = mir::analyze_per_csr_shrink(self.code[0..n], cand_ra, self.cr.csr);
            if !plan.profitable {
                continue;
            }
            let cp = plan.cold_pairs();
            if cp > best_cold || cp == best_cold && cand_ra > best_ra {
                best_ok = true;
                best_ra = cand_ra;
                best_plan = plan;
                best_cold = cp;
            }
        }
        return (best_ok, best_ra, best_plan);
    }

    fn remap_rel_tables(self: &mut Self, rel_remap: &Vector<u32>) {
        let mut nw: usize = 0;
        for q in 0..self.noret_rels.len() {
            let raw = self.noret_rels[q];
            let oq = (raw & ~NORET_TERM) as usize;
            if oq < rel_remap.len() && rel_remap[oq] != NONE {
                self.noret_rels[nw] = rel_remap[oq] | raw & NORET_TERM;
                nw += 1;
            }
        }
        self.noret_rels.truncate(nw);
        let mut cw: usize = 0;
        for q in 0..self.const_rels.len() {
            let oq = (self.const_rels[q] >> 32) as usize;
            if oq < rel_remap.len() && rel_remap[oq] != NONE {
                self.const_rels[cw] = rel_remap[oq] as u64 << 32 | self.const_rels[q] & 0xFFFFFFFF;
                self.const_argm[cw] = self.const_argm[q];
                cw += 1;
            }
        }
        self.const_rels.truncate(cw);
        self.const_argm.truncate(cw);
    }

    // Replace `self.code` with `self.p_out` and remap every word-index table
    // (`blk_at`, `fix`, `epi`, `tails`, `rels`, `rows`, `cjt_*`, `p_ibr`, `p_iadr`,
    // `call_at`, `fat`, `outlined_lo`) through the monotone `self.p_remap` map.
    pub(module) fn apply_code_remap(self: &mut Self, n: usize) {
        let new_n = self.p_out.len();
        self.p_remap[n] = new_n as u32;

        if self.mir_buf.drop_rel_at.len() != 0 {
            self.mir_buf.drop_rel_at.sort();
            let mut rel_remap = Vector::<u32>::new();
            fill(&mut rel_remap, self.cr.rels.len(), NONE);
            let mut wr: usize = 0;
            for q in 0..self.cr.rels.len() {
                let ow = self.cr.rels[q].at;
                if self.mir_buf.drop_rel_at.binary_search(&ow).is_ok() {
                    continue;
                }
                rel_remap[q] = wr as u32;
                self.cr.rels[wr] = self.cr.rels[q];
                wr += 1;
            }
            self.cr.rels.truncate(wr);
            self.remap_rel_tables(&rel_remap);
            self.mir_buf.drop_rel_at.truncate(0);
        }
        if new_n != n {
            for k in 0..self.cr.blk_at.len() {
                let at = self.cr.blk_at[k];
                if at != NONE && at as usize <= n {
                    self.cr.blk_at[k] = self.p_remap[at as usize];
                }
            }
            if self.cr.fat != NONE && self.cr.fat as usize <= n {
                self.cr.fat = self.p_remap[self.cr.fat as usize];
            }
            if self.outlined_lo != NONE && self.outlined_lo as usize <= n {
                self.outlined_lo = self.p_remap[self.outlined_lo as usize];
            }
            for q in 0..self.cr.fix.len() {
                let f = self.cr.fix[q];
                let ow = (f >> 32) as usize;
                if ow <= n {
                    self.cr.fix[q] = self.p_remap[ow] as u64 << 32 | f & 0xFFFFFFFF;
                }
            }
            for q in 0..self.cr.epi.len() {
                let ow = self.cr.epi[q] as usize;
                if ow <= n {
                    self.cr.epi[q] = self.p_remap[ow];
                }
            }
            for q in 0..self.cr.tails.len() {
                let t = self.cr.tails[q];
                let ow = (t >> 32) as usize;
                if ow <= n {
                    self.cr.tails[q] = self.p_remap[ow] as u64 << 32 | t & 0xFFFFFFFF;
                }
            }
            for q in 0..self.cr.rels.len() {
                let ow = self.cr.rels[q].at as usize;
                if ow <= n {
                    self.cr.rels.index_mut(q).at = self.p_remap[ow];
                }
            }
            for q in 0..self.call_at.len() {
                let ow = self.call_at[q] as usize;
                if ow <= n {
                    self.call_at[q] = self.p_remap[ow];
                }
            }
            for q in 0..self.vol_ranges.len() {
                let r = self.vol_ranges[q];
                let lo = (r >> 32) as usize;
                let hi = (r & 0xFFFFFFFF) as usize;
                let nlo = if lo <= n {
                    self.p_remap[lo] as u64
                } else {
                    new_n as u64
                };
                let nhi = if hi <= n {
                    self.p_remap[hi] as u64
                } else {
                    new_n as u64
                };
                self.vol_ranges[q] = nlo << 32 | nhi;
            }
            for q in 0..self.no_ldp.len() {
                let ow = self.no_ldp[q] as usize;
                self.no_ldp[q] = if ow <= n {
                    self.p_remap[ow]
                } else {
                    new_n as u32
                };
            }
            for q in 0..self.cjt_hdr.len() {
                let h = self.cjt_hdr[q];
                let ow = (h >> 32) as usize;
                if ow <= n {
                    self.cjt_hdr[q] = self.p_remap[ow] as u64 << 32 | h & 0xFFFFFFFF;
                }
            }
            for q in 0..self.cjt_ent.len() {
                let e = self.cjt_ent[q];
                if (e & CJT_CODE) != 0 {
                    let ow = (e & ~CJT_CODE) as usize;
                    if ow <= n {
                        self.cjt_ent[q] = CJT_CODE | self.p_remap[ow];
                    }
                }
            }
            let mut nr: usize = 0;
            for q in 0..self.cr.rows.len() {
                let r = self.cr.rows[q];
                let ow = (r >> 32) as usize;
                let loc = (r & 0xFFFFFFFF) as u32;
                let nw = if ow <= n {
                    self.p_remap[ow] as u64
                } else {
                    new_n as u64
                };
                if nr != 0 && (self.cr.rows[nr - 1] & 0xFFFFFFFF) as u32 == loc {
                    continue;
                }
                if nr != 0 && self.cr.rows[nr - 1] >> 32 == nw {
                    self.cr.rows[nr - 1] = nw << 32 | loc as u64;
                    continue;
                }
                self.cr.rows[nr] = nw << 32 | loc as u64;
                nr += 1;
            }
            self.cr.rows.truncate(nr);
            for q in 0..self.p_ibr.len() {
                let (ow, ot) = self.p_ibr[q];
                let nw = self.p_remap[ow as usize] as usize;
                let nt = if ot >= 0 && ot <= n as i64 {
                    self.p_remap[ot as usize] as i64
                } else {
                    nw as i64 + (ot - ow as i64)
                };
                let off = ((nt - nw as i64) * 4) as i32;
                self.p_out[nw] = a::repatch(self.p_out[nw], off);
            }
            for q in 0..self.p_iadr.len() {
                let (ow, ot, rem) = self.p_iadr[q];
                let nw = self.p_remap[ow as usize] as usize;
                let nt = if ot >= 0 && ot <= n as i64 {
                    self.p_remap[ot as usize] as i64
                } else {
                    nw as i64 + (ot - ow as i64)
                };
                let off = ((nt - nw as i64) * 4 + rem as i64) as i32;
                self.p_out[nw] = a::adr(false, self.p_out[nw] & 31, off);
            }
        }

        let old = replace(&mut self.code, replace(&mut self.p_out, Vector::<u32>::new()));
        self.p_out = old;
    }
}
