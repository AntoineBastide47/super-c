// LIR package-level constant string-builder folding (Mode A `.rodata` and Mode B inline SSO).
import std::parallel::atomics as atm;
import lir::opt::core as *;
import lir::opt::dce_dedup as *;
import lir::opt::analysis as *;
import lir::opt::walk_ifconv as *;
import lir::opt::mem_hoist as *;
import lir::opt::simplify as *;
import lir::opt::pkg_fx as *;
import lir::opt::pkg_xform as *;
import lir::opt::const_fold as *;
import lir::ir as *;
import ir::core as core;
import lir::eval as le;
import lir::verify as lv;
import std::float as fl;
import utils::par as par;
import ast::ast as ast;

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
    pub(module) free_large: u32,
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
            free_large: NONE,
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
            } else if nm == "String__free_large__Global" || nm == "String__free_large" {
                ss.free_large = s;
            }
        }
        return ss;
    }

    const fn any_push(self: &Self) bool {
        return self.push_bytes != NONE || self.push_str != NONE || self.push_byte != NONE || self.push_i64 != NONE || self.push_u64 != NONE || self.push_f64 != NONE || self.push_f64_prec != NONE || self.push_hex != NONE || self.push_hex_i64 != NONE || self.push_bin != NONE || self.fmt_byte_in != NONE || self.fmt_lit_in != NONE || self.fmt_str_in != NONE || self.fmt_i64_in != NONE || self.fmt_u64_in != NONE || self.fmt_isize_in != NONE || self.fmt_usize_in != NONE || self.fmt_f64_in != NONE || self.fmt_f64_prec_in != NONE || self.fmt_bool_in != NONE || self.fmt_char_in != NONE || self.from_global != NONE || self.from_str != NONE || self.free_sized != NONE || self.free_large != NONE;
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
    free_large: u32,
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
        if t.op == O_CALL && free_large != NONE && b.syms[t.a as usize] == free_large && t.aux == 1 {
            if !sb_is_slot(b, b.pool[t.c as usize], s) {
                return false;
            }
            continue;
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
struct SbScanCtx {
    pk: *const Package,
    owner: *const Vector<u32>,
    ss: *const StringSyms,
    slot_sz: u32,
    cand: *mut u8,
    held: usize,
}

const fn sb_scan_range(
    pk: &Package,
    owner: &Vector<u32>,
    ss: &StringSyms,
    slot_sz: u32,
    cand: *mut u8,
    lo: usize,
    hi: usize,
) {
    let chk_from = ss.from_global != NONE || ss.from_str != NONE;
    for j in lo..hi {
        if owner[j] == NONE || pk.bodies[j].naked || pk.bodies[j].ct || pk.bodies[j].insts.len() == 0 {
            continue;
        }
        let b = &pk.bodies[j];
        let mut has_sz = false;
        for s in 0..b.slots.len() {
            if b.slots[s].size == slot_sz {
                has_sz = true;
                break;
            }
        }
        let mut mask: u8 = 0;
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op != O_CALL {
                continue;
            }
            let sym = b.syms[t.a as usize];
            if chk_from && t.aux == 2 && t.ty == T_NONE && ss.is_from(sym) {
                mask |= 1;
            }
            if has_sz && (ss.is_push(sym) || ss.is_from(sym) || sym == ss.free_sized || sym == ss.free_large) {
                mask |= 2;
            }
            if mask == 3 || mask == 1 && !has_sz {
                break;
            }
        }
        if mask != 0 {
            unsafe *(cand + j) = mask;
        }
    }
}

const fn sb_scan_chunk(raw: *mut void, c: usize) {
    // Safety: `raw` outlives `par::chunks`, `pk`/`owner`/`ss` are read-only, and chunk `c` writes disjoint indices `lo..hi` of `cand`.
    let cx = unsafe &*(raw as *const SbScanCtx);
    let pk = unsafe &*cx.pk;
    let owner = unsafe &*cx.owner;
    let ss = unsafe &*cx.ss;
    let lo = c * CS_CHUNK;
    let hi = (lo + CS_CHUNK).min(cx.held);
    sb_scan_range(pk, owner, ss, cx.slot_sz, cx.cand, lo, hi);
}

const SB_WORK_CHUNK: usize = 8;

struct SbFromCtx {
    pk: *const Package,
    bodies: *mut Body,
    pre: *mut Option<Box<Body>>,
    owner: *const u32,
    ss: *const StringSyms,
    cands: *const u32,
    ncands: usize,
}

fn sb_from_cands(cx: &SbFromCtx, lo: usize, hi: usize, o: &mut Opt) {
    let pk = unsafe &*cx.pk;
    let ss = unsafe &*cx.ss;
    let ptr = pk.ptr_bytes;
    let ptr_ty = ast::pick(ptr == 8, T_I64, T_I32);
    let ptr_al: u8 = ast::pick(ptr == 8, 3u8, 2u8);
    let slot_sz = 3 * ptr;
    let tag_off = (slot_sz - 1) as i64;
    let mut tmp_buf = String::new();
    for ci in lo..hi {
        let j = (unsafe *(cx.cands + ci)) as usize;
        let ow = pk.syms[(unsafe *(cx.owner + j)) as usize];
        let bp = unsafe &mut *(cx.bodies + j);
        let pp = unsafe &mut *(cx.pre + j);
        let mut snap: Option<Box<Body>> = None;
        o.forget();
        o.unit = ow.unit;
        o.tables(pk, bp, K_GRAPH);
        o.fresh(bp);
        let mut folded_from = false;
        for k in 0..bp.blocks.len() as u32 {
            let bk = bp.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = bp.insts[i as usize];
                if t.op != O_CALL || t.aux != 2 || t.ty != T_NONE || !ss.is_from(bp.syms[t.a as usize]) {
                    continue;
                }
                let ret = bp.pool[t.b as usize + 2];
                if (ret & AGG) == 0 || bp.pool[(ret & ~AGG) as usize] != slot_sz {
                    continue;
                }
                let lit = bp.pool[t.c as usize];
                let dst = bp.pool[(t.c + 1) as usize];
                if bp.type_of(lit) != T_PTR || bp.type_of(dst) != T_PTR {
                    continue;
                }
                tmp_buf.clear();
                if !sb_ro_slice(pk, bp, bk.start, i, lit, &mut tmp_buf) || tmp_buf.len() > (slot_sz - 1) as usize {
                    continue;
                }
                if !folded_from && pp.is_none() && snap.is_none() {
                    snap = Some(Box::new(bp.compact()));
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
                    let vc = o.before(bp, k, i, iconst(ptr_ty, w));
                    let _ = o.before(
                        bp,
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
            o.rebuild(pk, bp);
            let _ = o.run(pk, bp, true);
            o.estimate(pk, bp);
            if snap.is_some() {
                *pp = snap;
            }
        }
    }
}

fn sb_from_chunk(raw: *mut void, c: usize) {
    // Safety: `raw` outlives `par::chunks`, `pk`/`owner`/`ss`/`cands` are read-only, chunk `c` owns distinct `cands[lo..hi]`.
    let cx = unsafe &*(raw as *const SbFromCtx);
    let lo = c * SB_WORK_CHUNK;
    let hi = (lo + SB_WORK_CHUNK).min(cx.ncands);
    let mut o = Opt::new();
    sb_from_cands(cx, lo, hi, &mut o);
}

struct SbRoundCtx {
    pk: *const Package,
    bodies: *mut Body,
    pre: *mut Option<Box<Body>>,
    owner: *const u32,
    ss: *const StringSyms,
    todo: *const u32,
    ntodo: usize,
    next: atm::Atomic<usize>,
    active: *mut bool,
    need_opt: *mut bool,
    reqs: *mut Vector<String>,
}

fn sb_round_chunk(raw: *mut void, _wid: usize) {
    // Safety: `raw` outlives `par::chunks`, `pk`/`owner`/`ss`/`todo` are read-only, atomic `next` hands
    // each body `j` to at most one worker.
    let cx = unsafe &*(raw as *const SbRoundCtx);
    let pk = unsafe &*cx.pk;
    let ss = unsafe &*cx.ss;
    let ptr = pk.ptr_bytes;
    let ptr_ty = ast::pick(ptr == 8, T_I64, T_I32);
    let ptr_al: u8 = ast::pick(ptr == 8, 3u8, 2u8);
    let slot_sz = 3 * ptr;
    let tag_off = (slot_sz - 1) as i64;

    let mut o = Opt::new();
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

    loop {
        let ti = cx.next.fetch_add(1, atm::MemoryOrder::Relaxed);
        if ti >= cx.ntodo {
            return;
        }
        let j = (unsafe *(cx.todo + ti)) as usize;
        let ow = pk.syms[(unsafe *(cx.owner + j)) as usize];
        let bp = unsafe &mut *(cx.bodies + j);
        let pp = unsafe &mut *(cx.pre + j);
        let rq = unsafe &mut *(cx.reqs + j);

        let mut rw_mode: u8 = 0;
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
            let b: &Body = bp;
            let nb = b.blocks.len();
            let ni = b.insts.len();
            let ns = b.slots.len();
            if nb == 0 || ni == 0 || ns == 0 {
                unsafe *(cx.active + j) = false;
                continue;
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

            for s in 0..ns as u32 {
                if b.slots[s as usize].size != slot_sz {
                    continue;
                }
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
                        if ss.is_push(sym) && sb_try_static_push(pk, b, bk.start, i, t, ss, &mut tmp_buf) && buf.len() + tmp_buf.len() <= MAX_STR_FOLD_BYTES {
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
                                            ss,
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
                                ss.free_large,
                                &o,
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
            unsafe *(cx.active + j) = false;
            continue;
        }
        if pp.is_none() {
            *pp = Some(Box::new(bp.compact()));
        }

        let ro_sym = if rw_mode == 1 {
            pb_rodata_req(pk, rq, &rw_buf)
        } else {
            NONE
        };

        o.tables(pk, bp, K_GRAPH);
        o.fresh(bp);

        if rw_mode == 1 {
            for q in 0..rw_ptr_sels.len() {
                let si = rw_ptr_sels[q];
                let sk = blk_of_pc[si as usize];
                let dr = bp.ref_sym(ro_sym);
                let vp = o.before(bp, sk, si, Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: dr, b: 0, c: VNONE });
                o.repl[si as usize] = vp;
            }
            for q in 0..rw_len_sels.len() {
                let si = rw_len_sels[q];
                let sk = blk_of_pc[si as usize];
                let vl = o.before(bp, sk, si, iconst(ptr_ty, rw_buf.len() as u64));
                o.repl[si as usize] = vl;
            }
            for q in 0..rw_drop_brs.len() {
                let bi_br = rw_drop_brs[q];
                bp.insts[bi_br as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: rw_drop_edges[q], b: 0, c: VNONE };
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
                o.at_end(bp, rw_k_init, Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: rw_slot, b: 0, c: VNONE })
            } else {
                o.before(
                    bp,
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
                    o.at_end(bp, rw_k_init, iconst(ptr_ty, w))
                } else {
                    o.before(bp, rw_k_init, rw_emit_i, iconst(ptr_ty, w))
                };
                let st = Inst { op: O_STORE, ty: T_NONE, aux: ptr_al, a: sa, b: vc, c: wi as u32 * ptr };
                if rw_exit != NONE {
                    let _ = o.at_end(bp, rw_k_init, st);
                } else {
                    let _ = o.before(bp, rw_k_init, rw_emit_i, st);
                }
            }
        }

        for i in 0..rw_dead_inst.len() {
            if rw_dead_inst[i] {
                o.repl[i] = DROPPED;
            }
        }

        if rw_exit != NONE {
            let pt = bp.blocks[rw_k_init as usize].start + bp.blocks[rw_k_init as usize].len - 1;
            let ebk = bp.blocks[rw_exit as usize];
            let mut exit_args = Vector::<Value>::with_capacity(ebk.param_len as usize);
            for q in 0..ebk.param_len as usize {
                let pty = bp.params[ebk.param_start as usize + q];
                let ws = &rw_exit_words[q];
                exit_args.push(ecl_emit_const(&mut o, bp, rw_k_init, pty, ws[0..ws.len()]));
            }
            let new_e = bp.edge(rw_exit, exit_args[0..exit_args.len()]);
            bp.insts.index_mut(pt as usize).a = new_e;
        }

        if rw_mode == 1 && (rw_ptr_sels.len() != 0 || rw_len_sels.len() != 0) {
            opt_apply_repl(bp, &o.repl);
        }
        o.rebuild(pk, bp);
        if rw_mode == 2 || rq.len() == 0 {
            let _ = o.run(pk, bp, true);
            o.estimate(pk, bp);
        } else {
            unsafe *(cx.need_opt + j) = true;
        }
        if let Some(ev) = ev_opt.as_mut() {
            ev.region_invalidate_body(j as u32);
        }
        es.truncate(0);
    }
}

struct SbOptCtx {
    pk: *const Package,
    bodies: *mut Body,
    owner: *const u32,
    cands: *const u32,
    ncands: usize,
}

fn sb_opt_cands(cx: &SbOptCtx, lo: usize, hi: usize, o: &mut Opt) {
    let pk = unsafe &*cx.pk;
    for ci in lo..hi {
        let j = (unsafe *(cx.cands + ci)) as usize;
        let ow = pk.syms[(unsafe *(cx.owner + j)) as usize];
        let bp = unsafe &mut *(cx.bodies + j);
        o.forget();
        o.unit = ow.unit;
        let _ = o.run(pk, bp, true);
        o.estimate(pk, bp);
    }
}

fn sb_opt_chunk(raw: *mut void, c: usize) {
    // Safety: `raw` outlives `par::chunks`, `pk`/`owner`/`cands` are read-only, chunk `c` owns distinct `cands[lo..hi]`.
    let cx = unsafe &*(raw as *const SbOptCtx);
    let lo = c * SB_WORK_CHUNK;
    let hi = (lo + SB_WORK_CHUNK).min(cx.ncands);
    let mut o = Opt::new();
    sb_opt_cands(cx, lo, hi, &mut o);
}

/// Mode A replaces read-only `as_str()`/`len()`/`drop()` uses directly with `.rodata` + length
/// (eliminating the stack slot, all pushes, and heap drop for any length up to 4 KB).
/// Mode B materializes SSO constant bytes in place when `s` is later mutated or escapes and fits inline
/// (parallel across `jobs` workers with deterministic `.rodata` materialization).
pub(package) fn fold_string_builders_jobs_with_owners(
    pk: &mut Package,
    pre: &mut Vector<Option<Box<Body>>>,
    o: &mut Opt,
    jobs: u32,
    owner: &Vector<u32>,
) {
    let ss = StringSyms::collect(pk);
    if !ss.any_push() {
        return;
    }
    let held = pk.held_bodies();
    if held == 0 {
        return;
    }
    let slot_sz = 3 * pk.ptr_bytes;

    let mut sc_cand = Vector::<u8>::new();
    fill(&mut sc_cand, held, 0u8);
    if jobs <= 1 || held < CS_CHUNK * 2 {
        sb_scan_range(pk, owner, &ss, slot_sz, sc_cand.as_mut_ptr(), 0, held);
    } else {
        let nc = (held + CS_CHUNK - 1) / CS_CHUNK;
        let mut cx = SbScanCtx {
            pk: pk,
            owner: owner,
            ss: &ss,
            slot_sz: slot_sz,
            cand: sc_cand.as_mut_ptr(),
            held: held,
        };
        par::chunks(nc, jobs, sb_scan_chunk, &mut cx);
    }

    let mut from_cands = Vector::<u32>::new();
    let mut any_active = false;
    let mut active = Vector::<bool>::new();
    fill(&mut active, held, false);
    for j in 0..held {
        if (sc_cand[j] & 1) != 0 {
            from_cands.push(j as u32);
        }
        if (sc_cand[j] & 2) != 0 {
            active[j] = true;
            any_active = true;
        }
    }
    if from_cands.len() != 0 {
        let bodies_ptr = pk.bodies.as_mut_ptr();
        let mut fcx = SbFromCtx {
            pk: pk,
            bodies: bodies_ptr,
            pre: pre.as_mut_ptr(),
            owner: owner.as_ptr(),
            ss: &ss,
            cands: from_cands.as_ptr(),
            ncands: from_cands.len(),
        };
        if jobs <= 1 || from_cands.len() <= 16 {
            sb_from_cands(&fcx, 0, from_cands.len(), o);
        } else {
            let wc = (from_cands.len() + SB_WORK_CHUNK - 1) / SB_WORK_CHUNK;
            par::chunks(wc, jobs, sb_from_chunk, &mut fcx);
        }
    }
    if !any_active {
        return;
    }

    let mut need_opt = Vector::<bool>::new();
    fill(&mut need_opt, held, false);
    let mut reqs = Vector::<Vector<String>>::with_capacity(held);
    for _ in 0..held {
        reqs.push(Vector::<String>::new());
    }
    let mut todo_keys = Vector::<u64>::new();
    let mut todo = Vector::<u32>::new();
    let mut opt_cands = Vector::<u32>::new();
    for _round in 0..4usize {
        todo_keys.truncate(0);
        for j in 0..held {
            if active[j] {
                let sz = pk.bodies[j].insts.len() as u64;
                todo_keys.push(~sz << 32 | j as u64);
            }
        }
        if todo_keys.len() == 0 {
            break;
        }
        todo_keys.sort();
        todo.truncate(0);
        for i in 0..todo_keys.len() {
            todo.push((todo_keys[i] & 0xFFFFFFFFu64) as u32);
        }
        fill(&mut need_opt, held, false);
        let bodies_ptr = pk.bodies.as_mut_ptr();
        let nrc = (jobs.max(1) as usize).min(todo.len());
        let mut rcx = SbRoundCtx {
            pk: pk,
            bodies: bodies_ptr,
            pre: pre.as_mut_ptr(),
            owner: owner.as_ptr(),
            ss: &ss,
            todo: todo.as_ptr(),
            ntodo: todo.len(),
            next: atm::Atomic::<usize>::new(0usize),
            active: active.as_mut_ptr(),
            need_opt: need_opt.as_mut_ptr(),
            reqs: reqs.as_mut_ptr(),
        };
        par::chunks(nrc, jobs, sb_round_chunk, &mut rcx);
        opt_cands.truncate(0);
        let mut still_active = false;
        for j in 0..held {
            if active[j] {
                still_active = true;
            }
            if need_opt[j] {
                opt_cands.push(j as u32);
                if reqs.at(j).len() != 0 {
                    pb_patch_rodata(pk, j, reqs.index_mut(j));
                }
            }
        }
        if opt_cands.len() != 0 {
            let bodies_ptr2 = pk.bodies.as_mut_ptr();
            let mut ocx = SbOptCtx {
                pk: pk,
                bodies: bodies_ptr2,
                owner: owner.as_ptr(),
                cands: opt_cands.as_ptr(),
                ncands: opt_cands.len(),
            };
            if jobs <= 1 || opt_cands.len() <= 16 {
                sb_opt_cands(&ocx, 0, opt_cands.len(), o);
            } else {
                let wc = (opt_cands.len() + SB_WORK_CHUNK - 1) / SB_WORK_CHUNK;
                par::chunks(wc, jobs, sb_opt_chunk, &mut ocx);
            }
        }
        if !still_active {
            break;
        }
    }
}
