// x86-64 MIR isel state, helper predicates, address resolution, and basic emission primitives.
import lir::ir as *;
import lir::ir as ir;
import codegen::live as lv;
import codegen::abi as ab;
import codegen::place as place;
import codegen::gen_core as gc;
import target::x64 as x;
import target::x64mir as m;
import target::x64mir_simd as xsimd;
import target::sysv as cc;
import target::win64 as w64;
import ast::ast as ast;

pub(module) const ABI_CLOB_SYSV: u64 = 0xFFFFFFFF0FC7u64;
pub(module) const ABI_CLOB_WIN: u64 = 0xFFFF003F0F07u64;

pub(module) const LICM_MAX_GP_LIVE: u32 = 12;
pub(module) const SCHED_WIN_CAP: usize = 64;
pub(module) const LDOP_WIN: u32 = 32;

pub(module) const fn bit(r: u32) u64 {
    return 1u64 << (r as u64 & 63);
}

const fn sole_pred_reaches(lv: &lv::Live, target: u32, start: u32) bool {
    let mut cur = start;
    for _ in 0..8 {
        if cur == target {
            return true;
        }
        if cur == 0 || cur as usize >= lv.npred.len() || lv.npred[cur as usize] != 1 {
            return false;
        }
        let p = lv.preds[lv.pat[cur as usize] as usize];
        if p == cur {
            return false;
        }
        cur = p;
    }
    return false;
}

pub(module) const fn dom_small(lv: &lv::Live, cb: u32, lb: u32) bool {
    if lb == 0 || lb as usize >= lv.npred.len() {
        return false;
    }
    let np = lv.npred[lb as usize];
    if np == 0 || np > 4 {
        return false;
    }
    if np == 1 {
        return sole_pred_reaches(lv, cb, lv.preds[lv.pat[lb as usize] as usize]);
    }
    let p0 = lv.pat[lb as usize] as usize;
    for q in 0..np as usize {
        if !sole_pred_reaches(lv, cb, lv.preds[p0 + q]) {
            return false;
        }
    }
    return true;
}

pub(module) const fn mir_inline_mem(b: &Body, t: Inst) bool {
    if place::inline_mem(b, t, 256) {
        return true;
    }
    if t.op == O_MEMCPY && t.aux == MEM_OVERLAP {
        let mut n: u64 = 0;
        return lv::const_of(b, t.c, &mut n) && n <= 128;
    }
    return false;
}

pub(module) const fn mir_clobbers(b: &Body, t: Inst) bool {
    let op = t.op;
    if op == O_CALL || op == O_CALLIND || op == O_ASM || op == O_PANIC || op == O_VOP && !lv::reduces(t) || (op == O_MEMCPY || op == O_MEMSET) && !mir_inline_mem(
        b,
        t,
    ) {
        return true;
    }
    return false;
}

pub(module) const FOLD_CMP_CROSS: u32 = NONE - 1;

pub(module) const fn is_vreg(r: u32) bool {
    return r >= m::VREG_BASE && r < m::MEM_OUT;
}

pub(module) const fn is_phys(r: u32) bool {
    return r < m::VREG_BASE;
}

pub(module) const fn is_reg_op(r: u32) bool {
    return r != m::NO_REG && r < m::MEM_OUT;
}

pub(module) const fn arg_gp(win: bool, k: u32) u8 {
    return if win {
        w64::gp_arg(k)
    } else {
        cc::gp_arg(k)
    };
}

pub(module) const fn wsz(bits: u32) u8 {
    return ast::pick(bits == 64, 8u8, 4u8);
}

pub(module) const fn icond(c: u16) u32 {
    let tbl: [u32; 10] = [x::CC_E, x::CC_NE, x::CC_L, x::CC_LE, x::CC_G, x::CC_GE, x::CC_B, x::CC_BE, x::CC_A, x::CC_AE];
    return tbl[(c as usize).min(9)];
}

pub(module) const fn alu_of(op: u8) u8 {
    return switch op {
        ir::O_ADD | ir::O_ADDO => x::ADD as u8,
        ir::O_SUB | ir::O_SUBO => x::SUB as u8,
        ir::O_AND => x::AND as u8,
        ir::O_OR => x::OR as u8,
        ir::O_XOR => x::XOR as u8,
        _ => x::ADD as u8,
    };
}

pub(module) const fn fp_alu_of(op: u8) u8 {
    return switch op {
        ir::O_FADD => m::FP_ADD,
        ir::O_FSUB => m::FP_SUB,
        ir::O_FMUL => m::FP_MUL,
        ir::O_FDIV => m::FP_DIV,
        _ => m::FP_ADD,
    };
}

pub(module) const fn is_comm_gp(op: u8) bool {
    return op == O_ADD || op == O_MUL || op == O_AND || op == O_OR || op == O_XOR;
}

pub(module) const fn is_comm_alu_sub(sub: u8) bool {
    return sub == x::ADD as u8 || sub == x::AND as u8 || sub == x::OR as u8 || sub == x::XOR as u8;
}

pub(module) const fn imm32_of(b: &Body, v: Value, bits: u32, out: &mut i32) bool {
    let mut u: u64 = 0;
    if !lv::const_of(b, v, &mut u) {
        return false;
    }
    if bits == 8 {
        *out = sign_extend(u, 8) as i32;
        return true;
    }
    if bits == 16 {
        *out = sign_extend(u, 16) as i32;
        return true;
    }
    if bits == 32 {
        *out = u as i32;
        return true;
    }
    let s = u as i64;
    if s >= -2147483648 && s <= 2147483647 {
        *out = s as i32;
        return true;
    }
    return false;
}

// Matched LIR pattern for x86-64 `bt` (bit-test) folding: `(word >> sh) & 1`
// with optional trunc/zext wrappers whose intermediate nodes can be skipped.
pub(module) struct BtLeaf {
    pub(module) ok: bool, // True when the root value matches a `bt`-foldable bit extract
    pub(module) word: Value, // Source integer word operand
    pub(module) sh: Value, // Bit index operand
    pub(module) tr: Value, // Optional narrowing `trunc` node to elide (`VNONE` if absent)
    pub(module) and1: Value, // Outer `& 1` node to elide
    pub(module) mask_and: Value, // Optional redundant shift-count mask node (`& 63` / `& 31`)
    pub(module) zext_skip: Value, // Optional trailing `zext` node to elide
    pub(module) word_skip: bool, // True when `word` is itself a skipped load folded into `bt mem, r`
}

pub(module) const fn unpack_bt_nodes(b: &Body, v: Value, allow_unmasked: bool) (Value, Value, Value) {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return (VNONE, VNONE, VNONE);
    }
    let vt = b.insts[v as usize];
    let mut tr = VNONE;
    let mut and1 = VNONE;
    let mut sh = VNONE;
    if vt.op == O_TRUNC && vt.ty == T_I8 {
        tr = v;
        let inner = vt.a;
        if inner == VNONE || (inner & (VPARAM | VFLAG)) != 0 {
            return (VNONE, VNONE, VNONE);
        }
        let it = b.insts[inner as usize];
        if allow_unmasked && (it.op == O_LSHR || it.op == O_ASHR) {
            sh = inner;
        } else if it.op == O_AND {
            let mut c1: u64 = 0;
            if lv::const_of(b, it.b, &mut c1) && c1 == 1u64 {
                and1 = inner;
                sh = it.a;
            } else if lv::const_of(b, it.a, &mut c1) && c1 == 1u64 {
                and1 = inner;
                sh = it.b;
            }
        }
    } else if vt.op == O_AND && vt.ty == T_I8 {
        let mut c1: u64 = 0;
        let mut other = VNONE;
        if lv::const_of(b, vt.b, &mut c1) && c1 == 1u64 {
            and1 = v;
            other = vt.a;
        } else if lv::const_of(b, vt.a, &mut c1) && c1 == 1u64 {
            and1 = v;
            other = vt.b;
        }
        if other != VNONE && (other & (VPARAM | VFLAG)) == 0 && b.insts[other as usize].op == O_TRUNC && b.insts[other as usize].ty == T_I8 {
            tr = other;
            sh = b.insts[other as usize].a;
        }
    }
    if sh == VNONE || (sh & (VPARAM | VFLAG)) != 0 {
        return (VNONE, VNONE, VNONE);
    }
    let st = b.insts[sh as usize];
    if st.op != O_LSHR && st.op != O_ASHR || st.ty != T_I32 && st.ty != T_I64 {
        return (VNONE, VNONE, VNONE);
    }
    return (tr, and1, sh);
}

const fn bt_node_ok(
    b: &Body,
    def_blk: &Vector<u32>,
    use_cnt: &Vector<u32>,
    skip_inst: &Vector<bool>,
    fold_cmp: &Vector<u32>,
    k: u32,
    t: Inst,
    v: Value,
) bool {
    if v == VNONE {
        return true;
    }
    if (v & (VPARAM | VFLAG)) != 0 || def_blk[v as usize] != k || use_cnt[v as usize] != 1 || skip_inst[v as usize] || fold_cmp[v as usize] != NONE {
        return false;
    }
    if t.op == O_BR && edge_uses_val(b, t, v) {
        return false;
    }
    if t.op == O_SELECT && (t.b == v || t.c == v) {
        return false;
    }
    return true;
}

pub(module) const fn match_bt_leaf(
    b: &Body,
    def_blk: &Vector<u32>,
    use_cnt: &Vector<u32>,
    skip_inst: &Vector<bool>,
    fold_cmp: &Vector<u32>,
    k: u32,
    t: Inst,
    v: Value,
    allow_unmasked: bool,
) BtLeaf {
    let mut res = BtLeaf {
        ok: false,
        word: VNONE,
        sh: VNONE,
        tr: VNONE,
        and1: VNONE,
        mask_and: VNONE,
        zext_skip: VNONE,
        word_skip: false,
    };
    let (tr, and1, sh) = unpack_bt_nodes(b, v, allow_unmasked);
    if sh == VNONE {
        return res;
    }
    if !bt_node_ok(b, def_blk, use_cnt, skip_inst, fold_cmp, k, t, tr) || !bt_node_ok(
        b,
        def_blk,
        use_cnt,
        skip_inst,
        fold_cmp,
        k,
        t,
        and1,
    ) || !bt_node_ok(b, def_blk, use_cnt, skip_inst, fold_cmp, k, t, sh) {
        return res;
    }
    let st = b.insts[sh as usize];
    if st.a == VNONE || (st.a & VFLAG) != 0 || (st.a & VPARAM) == 0 && skip_inst[st.a as usize] {
        return res;
    }
    let bits = type_bits(st.ty, 8);
    let mut sh_c: u64 = 0;
    if lv::const_of(b, st.b, &mut sh_c) {
        if sh_c >= bits as u64 {
            return res;
        }
    } else {
        let mut cur = st.b;
        for _step in 0..4 {
            if cur == VNONE || (cur & (VPARAM | VFLAG)) != 0 || !skip_inst[cur as usize] {
                break;
            }
            let ct = b.insts[cur as usize];
            if ct.op == O_ZEXT || ct.op == O_TRUNC {
                cur = ct.a;
            } else if ct.op == O_AND {
                let mut mk: u64 = 0;
                if lv::const_of(b, ct.b, &mut mk) {
                    cur = ct.a;
                } else if lv::const_of(b, ct.a, &mut mk) {
                    cur = ct.b;
                } else {
                    return res;
                }
            } else {
                return res;
            }
        }
        if cur == VNONE || (cur & VFLAG) != 0 || (cur & VPARAM) == 0 && skip_inst[cur as usize] || type_bits(
            b.type_of(cur),
            8,
        ) < 8 {
            return res;
        }
        let mask_k = (bits - 1) as u64;
        if bt_node_ok(b, def_blk, use_cnt, skip_inst, fold_cmp, k, t, cur) && b.insts[cur as usize].op == O_AND {
            let at = b.insts[cur as usize];
            let mut mk: u64 = 0;
            let mb = lv::const_of(b, at.b, &mut mk) && (mk & mask_k) == mask_k;
            let ma = !mb && lv::const_of(b, at.a, &mut mk) && (mk & mask_k) == mask_k;
            if mb || ma {
                let inner = ast::pick(mb, at.a, at.b);
                if inner != VNONE && (inner & VFLAG) == 0 && ((inner & VPARAM) != 0 || !skip_inst[inner as usize]) && type_bits(
                    b.type_of(inner),
                    8,
                ) >= 8 {
                    res.mask_and = cur;
                    cur = inner;
                }
            }
        }
        if bt_node_ok(b, def_blk, use_cnt, skip_inst, fold_cmp, k, t, cur) && b.insts[cur as usize].op == O_ZEXT {
            let inner = b.insts[cur as usize].a;
            if inner != VNONE && (inner & VFLAG) == 0 && ((inner & VPARAM) != 0 || !skip_inst[inner as usize]) && type_bits(
                b.type_of(inner),
                8,
            ) >= 8 {
                res.zext_skip = cur;
            }
        }
    }
    res.ok = true;
    res.word = st.a;
    res.sh = sh;
    res.tr = tr;
    res.and1 = and1;
    if bt_node_ok(b, def_blk, use_cnt, skip_inst, fold_cmp, k, t, st.a) && b.insts[st.a as usize].op == O_ICONST {
        res.word_skip = true;
    }
    return res;
}

pub(module) fn classify_sig(
    win: bool,
    sc: bool,
    sc_wide: bool,
    b: &Body,
    sig: u32,
    ptr: u32,
    vregs: u32,
    out: &mut ab::CallLayout,
) {
    if win {
        w64::classify(b, sig, ptr, sc, sc_wide, out);
    } else {
        cc::classify(b, sig, ptr, vregs, sc_wide, out);
    }
}

pub(module) const fn loop_depth_of(lv: &lv::Live, blk: u32, max_blks: usize) u16 {
    let mut d: u16 = 0;
    let mut h = lv.inner[blk as usize];
    for _ in 0..max_blks {
        if h == NONE {
            break;
        }
        d += 1;
        h = lv.parent[h as usize];
    }
    return d;
}

pub(module) const fn bad_scalar_ty(ty: u8) bool {
    return is_vec(ty) || ty == T_I128;
}

pub(module) const fn is_xmm16_vec(ty: u8) bool {
    return is_vec(ty) && type_bytes(ty, 8) == 16;
}

pub(module) const fn vec_is_pair(cpu: Cpu, ty: u8) bool {
    return is_vec(ty) && type_bytes(ty, 8) == 32 && cpu.vector < 32;
}

pub(module) const fn vec_in_mem(cpu: Cpu, ty: u8) bool {
    return is_vec(ty) && !xsimd::in_reg_of(cpu, ty) && !vec_is_pair(cpu, ty);
}

pub(module) const fn is_xmm_ty(ty: u8) bool {
    return is_float(ty) || is_vec(ty);
}

pub(module) const fn ymm_parts(lay: &ab::CallLayout) bool {
    for k in 0..lay.parts.len() {
        if lay.parts[k].v && lay.parts[k].size >= 32 {
            return true;
        }
    }
    return false;
}

pub(module) const fn wconst_shift_amt(b: &Body, v: Value, out: &mut u32) bool {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_WCONST && t.ty == T_I128 && t.b == 2 && t.a as usize + 2 <= b.words.len() {
        *out = (b.words[t.a as usize] & 127) as u32;
        return true;
    }
    let mut k: u64 = 0;
    if lv::const_of(b, v, &mut k) {
        *out = (k & 127) as u32;
        return true;
    }
    return false;
}

pub(module) const fn i128_wconst_words(b: &Body, v: Value, lo: &mut u64, hi: &mut u64) bool {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_WCONST && t.ty == T_I128 && t.b == 2 && t.a as usize + 2 <= b.words.len() {
        *lo = b.words[t.a as usize];
        *hi = b.words[t.a as usize + 1];
        return true;
    }
    return false;
}

pub(module) const fn i128_is_zext64(b: &Body, v: Value) bool {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_ZEXT && t.ty == T_I128 {
        return true;
    }
    return t.op == O_WCONST && t.ty == T_I128 && t.b == 2 && t.a as usize + 2 <= b.words.len() && b.words[t.a as usize + 1] == 0;
}

pub(module) const fn i128_is_sext64(b: &Body, v: Value) bool {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_SEXT && t.ty == T_I128 {
        return true;
    }
    if t.op == O_WCONST && t.ty == T_I128 && t.b == 2 && t.a as usize + 2 <= b.words.len() {
        let lo = b.words[t.a as usize];
        let hi = b.words[t.a as usize + 1];
        return hi == (lo as i64 >> 63) as u64;
    }
    return false;
}

pub(module) const fn is_supported_vcmp_cond(eb: u32, cond: u16) bool {
    if eb == 8 {
        return cond == C_EQ || cond == C_NE;
    }
    return (eb == 1 || eb == 2 || eb == 4) && cond >= C_EQ && cond <= C_UGE;
}

pub(module) const fn unwrap_ptradd0(b: &Body, mut v: Value) Value {
    for _ in 0..8 {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            break;
        }
        let inst = b.insts[v as usize];
        if inst.op == O_PTRADD && inst.b == VNONE && inst.c == 0 {
            v = inst.a;
        } else {
            break;
        }
    }
    return v;
}

pub(module) const fn is_tail_position_call(b: &Body, bk: Block, i: u32, t: Inst) bool {
    if gc::is_lir_tail_ret(b, bk, i, t) {
        return true;
    }
    let end = bk.start + bk.len;
    if i + 1 >= end {
        return false;
    }
    let last = b.insts[(end - 1) as usize];
    if last.op != O_RET {
        return false;
    }
    for j in i + 1..end - 1 {
        let u = b.insts[j as usize];
        let ok = u.op == O_LOAD || u.op == O_STORE || u.op == O_MEMCPY || u.op == O_PTRADD || u.op == O_SLOTADDR || u.op == O_BITCAST || u.op == O_TRUNC || u.op == O_ZEXT || u.op == O_SEXT || u.op == O_VAEND || u.op == O_SYS && (u.aux == SYS_BARRIER || u.aux == SYS_KEEP);
        if !ok {
            return false;
        }
    }
    if t.ty != T_NONE {
        return last.a == i;
    }
    let rt = b.pool[t.b as usize + 2];
    let self_rt = b.pool[b.sig as usize + 2];
    return (rt & AGG) != 0 && (self_rt & AGG) != 0 && last.a == VNONE || last.a == VNONE && self_rt == T_NONE as u32;
}

pub(module) const fn alloc_slot(cr: &mut place::Core, mf: &mut m::MirFn, size: u32, al0: u32) u32 {
    let al = al0.max(8);
    if al > mf.max_slot_align {
        mf.max_slot_align = al;
    }
    if al <= 16 {
        return cr.slot_alloc(size, al);
    }
    let sz = size.max(8);
    let at = cr.spill_base + cr.spill_top + al - 1 & ~(al - 1);
    cr.spill_top = at + sz - cr.spill_base;
    return at;
}

/// Return exact unrounded stack-argument byte extent required by `lay` (including Win64 32B shadow space).
pub(package) const fn exact_stack_bytes(win: bool, lay: &ab::CallLayout) u32 {
    let mut max_end: u32 = ast::pick(win, 32u32, 0u32);
    for k in 0..lay.locs.len() {
        let loc = lay.locs[k];
        if loc.kind == ab::L_STACK {
            let end = loc.off + loc.size.max(8);
            if end > max_end {
                max_end = end;
            }
        } else if loc.kind == ab::L_REF_STACK {
            let end = loc.off + 8;
            if end > max_end {
                max_end = end;
            }
        }
    }
    return max_end;
}

/// Return true when call instruction `t` (`O_CALL`/`O_CALLIND`) in `b` qualifies for sibling tail-call lowering under `(win, sc_self, sc_wide_self)`.
pub(package) const fn is_tail_shape(
    b: &Body,
    cr: &place::Core,
    win: bool,
    tail_ok: bool,
    bk: Block,
    i: u32,
    t: Inst,
    lay: &ab::CallLayout,
) bool {
    if !tail_ok || i + 2 != bk.start + bk.len {
        return false;
    }
    let p = cr.p();
    if t.op == O_CALL && p.no_plt && !win && p.syms[b.syms[t.a as usize] as usize].ext {
        return false;
    }
    let sig = t.b;
    if (b.pool[sig as usize + 1] & SIG_VARIADIC) != 0 {
        return false;
    }
    let r = b.insts[i as usize + 1];
    if r.op != O_RET {
        return false;
    }
    let self_var = b.sig != NONE && (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0;
    let caller_stk = if b.sig != NONE && !cr.self_lay.unknown && !self_var {
        exact_stack_bytes(win, &cr.self_lay)
    } else {
        ast::pick(win, 32u32, 0u32)
    };
    let callee_stk = exact_stack_bytes(win, lay);
    if callee_stk > caller_stk {
        return false;
    }
    let rt = b.pool[sig as usize + 2];
    let self_rt = b.pool[b.sig as usize + 2];
    let self_np = b.pool[b.sig as usize];
    let na = b.pool[sig as usize];
    let sret_param = VPARAM | b.blocks[0].param_start + self_np;
    let call_sret = if (rt & AGG) != 0 && t.ty == T_NONE {
        unwrap_ptradd0(b, b.pool[(t.c + na) as usize])
    } else {
        VNONE
    };
    let sret_fwd = (rt & AGG) != 0 && rt == self_rt && lay.ret.kind == ab::L_SRET && cr.self_lay.ret.kind == ab::L_SRET && t.ty == T_NONE && call_sret == sret_param;
    let mut reg_agg_fwd = (rt & AGG) != 0 && rt == self_rt && lay.ret.kind == ab::L_REG && cr.self_lay.ret.kind == ab::L_REG && lay.ret.n == cr.self_lay.ret.n && t.ty == T_NONE && call_sret == sret_param;
    if reg_agg_fwd {
        for q in 0..lay.ret.n as u32 {
            let a = lay.parts[(lay.ret.p0 + q) as usize];
            let s = cr.self_lay.parts[(cr.self_lay.ret.p0 + q) as usize];
            if a.reg != s.reg || a.v != s.v || a.off != s.off || a.size != s.size {
                reg_agg_fwd = false;
                break;
            }
        }
    }
    let into0 = (rt & AGG) != 0 && self_rt == T_NONE as u32 && lay.ret.kind == ab::L_SRET && t.ty == T_NONE;
    let ret_match = if sret_fwd || reg_agg_fwd || into0 {
        r.a == VNONE
    } else if t.ty == T_NONE {
        r.a == VNONE && self_rt == T_NONE as u32 && lay.ret.kind == ab::L_NONE
    } else {
        r.a == i && (rt & AGG) == 0 && (self_rt & AGG) == 0 && ((rt ^ self_rt) & ~SIG_BOOL) == 0 && lay.ret.kind == cr.self_lay.ret.kind
    };
    if !ret_match {
        return false;
    }
    if into0 {
        let sv = b.pool[(t.c + na) as usize];
        if slot_of(b, sv) != NONE {
            return false;
        }
        if (sv & VPARAM) != 0 && (sv & ~VPARAM) >= b.blocks[0].param_start {
            let p_idx = (sv & ~VPARAM) - b.blocks[0].param_start;
            if p_idx < self_np && (b.pool[(b.sig + 3 + p_idx) as usize] & AGG) != 0 && cr.self_lay.locs[p_idx as usize].kind == ab::L_REG {
                return false;
            }
        }
    }
    for k in 0..na {
        let loc = lay.locs[k as usize];
        if loc.kind == ab::L_REF_STACK {
            return false;
        }
        let v = b.pool[(t.c + k) as usize];
        let pt = b.pool[(sig + 3 + k) as usize];
        if loc.kind == ab::L_STACK && ((pt & AGG) != 0 || is_vec(b.type_of(v))) {
            return false;
        }
        let by_val_reg_agg = (pt & AGG) != 0 && loc.kind == ab::L_REG;
        if !by_val_reg_agg && slot_of(b, v) != NONE || cr.self_lay.ret.kind == ab::L_REG && (self_rt & AGG) != 0 && v == sret_param {
            return false;
        }
        if loc.kind == ab::L_REF_REG {
            if (pt & AGG) == 0 {
                return false;
            }
            let sz = b.pool[(pt & ~AGG) as usize];
            if sz <= cr.p().arg_copy || ab::int128(b, (pt & ~AGG) as usize) {
                return false;
            }
        }
        if !by_val_reg_agg && (v & VPARAM) != 0 && (v & ~VPARAM) >= b.blocks[0].param_start {
            let p_idx = (v & ~VPARAM) - b.blocks[0].param_start;
            if p_idx < self_np && (b.pool[(b.sig + 3 + p_idx) as usize] & AGG) != 0 && cr.self_lay.locs[p_idx as usize].kind == ab::L_REG {
                return false;
            }
        }
    }
    return true;
}

// Staging basic block emitted during LIR -> MIR lowering before linearizing
// into `MirFn::blocks`. Blocks created mid-lowering (e.g., switch trees,
// edge-copy trampolines, overflow traps) are ordered by `(parent_ord, seq)`.
pub(module) struct StageBlk {
    pub(module) insts_lo: u32, // Start index into `Isel::sinsts`
    pub(module) insts_hi: u32, // Exclusive end index into `Isel::sinsts`
    pub(module) succ0: u32, // Primary successor staging-block index (`NONE_BLK` if none)
    pub(module) succ1: u32, // Secondary successor staging-block index (`NONE_BLK` if none)
    pub(module) lir_blk: u32, // Originating LIR block index (`NONE` for synthetic blocks)
    pub(module) freq: u32, // Scaled block execution weight for RA spill costs
    pub(module) loop_depth: u16, // Nesting depth copied from liveness analysis
    pub(module) flags: u16, // `MBF_*` block flags (rare/after/flags-out)
    pub(module) parent_ord: u32, // RPO order index of owning LIR block for final placement
    pub(module) seq: u32, // Tie-breaking creation sequence within `parent_ord`
}

extend StageBlk as Copy {}

// Decomposed x86-64 addressing mode (`[base + idx*scale + disp]`) produced by
// instruction selection before materializing into an `MInst`.
pub(module) struct MemOp {
    pub(module) base: u32, // Base vreg/phys reg or `MEM_*` sentinel (`MEM_RSP`, `MEM_FB`, `MEM_RIP`)
    pub(module) idx: u32, // Optional index vreg (`NO_REG` when unindexed)
    pub(module) scale: u8, // SIB scale factor (`0`, `1`, `2`, `4`, or `8`)
    pub(module) disp: i32, // Signed 32-bit byte displacement
}

extend MemOp as Copy {}

// Single parallel-copy element used when lowering LIR block-argument edges
// (`emit_edge_copies`) so cyclic register/vreg swaps break cleanly via a scratch.
pub(module) struct ParMove {
    pub(module) dst: u32, // Destination vreg
    pub(module) src: u32, // Source vreg
    pub(module) sz: u8, // Operand width in bytes (`4`, `8`, `16`, `32`, `64`)
    pub(module) is_fp: bool, // True for XMM/YMM/ZMM register class
    pub(module) done: bool, // True once emitted by the parallel-move resolver
}

extend ParMove as Copy {}

// Sorted switch arm pairing a case constant with its LIR target edge index.
pub(module) struct SwitchCase {
    pub(module) val: u64, // Case discriminant value
    pub(module) edge: u32, // LIR edge index into `Body::pool`
}

extend SwitchCase as Copy {}

// Per-function x86-64 instruction-selection state owned by `lower`.
// Holds LIR-to-vreg mappings, pre-lowering fusion/folding decisions from
// `analyze`, aggregate/SROA relay metadata, staged MIR blocks (`sblks`/`sinsts`),
// and live EFLAGS/opmask (`k1`) tracking across adjacent LIR instructions.
pub(module) struct Isel {
    pub(module) inst_vreg: Vector<u32>, // LIR inst -> primary destination vreg (`NO_REG` if unused/folded)
    pub(module) inst_vreg_hi: Vector<u32>, // LIR inst -> high 64-bit vreg for `i128` values
    pub(module) inst_vec_slot: Vector<u32>, // LIR inst -> stack-slot offset for spilled/wide vectors (`NONE` if in-reg)
    pub(module) flag_vreg: Vector<u32>, // LIR inst -> secondary bool vreg for overflow/flag outputs
    pub(module) param_vreg: Vector<u32>, // LIR block param -> primary vreg
    pub(module) param_vreg_hi: Vector<u32>, // LIR block param -> high 64-bit vreg for `i128` params
    pub(module) param_vec_slot: Vector<u32>, // LIR block param -> stack offset for memory-passed vectors
    pub(module) use_avx: bool, // True when target CPU enables AVX/AVX2 32-byte YMM vectors
    pub(module) sret_rax_ok: bool, // True when `%rax` holds current body's `sret` pointer from a forwarding call
    pub(module) sret_vec_vreg: u32, // Hidden sret pointer vreg for oversized vector returns
    pub(module) lir_to_sb: Vector<u32>, // LIR block index -> staging block index in `sblks`
    pub(module) i128_tmp_off: u32, // Stack scratch offset for 128-bit helper calls (`NONE` until allocated)
    pub(module) i128_div_offs: [u32; 3], // Stack scratch offsets for 128-bit division/rem helpers
    pub(module) slot_off: Vector<u32>, // LIR stack slot -> byte offset from frame base
    pub(module) param_mem_base: Vector<u32>, // Entry stack-passed param -> base register (`MEM_RSP` / `MEM_FB`)
    pub(module) param_mem_disp: Vector<i32>, // Entry stack-passed param -> byte offset from `param_mem_base`
    pub(module) ret_agg_buf_off: u32, // Local buffer offset for indirect/aggregate return staging
    pub(module) ret_part_vregs: [u32; 4], // Scalarized return-aggregate register parts (low)
    pub(module) ret_part_hi: [u32; 4], // Scalarized return-aggregate register parts (high)
    pub(module) ret_part_zero: u8, // Bitmask of return-aggregate parts known zero
    pub(module) ret_direct: bool, // True when return aggregate is constructed directly in registers
    pub(module) half_xmm_vreg: Vector<u32>, // Narrow/half-width SIMD companion vreg map
    pub(module) use_cnt: Vector<u32>, // Per-LIR-inst total use count
    pub(module) last_use: Vector<u32>, // Per-LIR-inst last consuming inst index within its block
    pub(module) param_last_use: Vector<u32>, // Per-param last consuming inst index
    pub(module) flag_uses: Vector<u32>, // Per-LIR-inst count of secondary flag-result uses
    pub(module) fold_load: Vector<u32>, // Load inst -> single consumer inst folding it as a memory operand
    pub(module) fold_cmp: Vector<u32>, // Compare inst -> single branch/select consumer reusing EFLAGS directly
    pub(module) fold_cmp_multi: Vector<bool>, // True when one compare feeds multiple adjacent flag consumers
    pub(module) fold_ovf: Vector<u32>, // Overflow-op inst -> consumer folding its `OF`/`CF` flag
    pub(module) rmw_alu: Vector<u32>, // Load inst -> ALU inst eligible for memory RMW (`add [mem], r/imm`)
    pub(module) twin_mul: Vector<u32>, // Paired `mul`+`mulh` inst index sharing a single `mul`/`imul`
    pub(module) twin_second: Vector<bool>, // True on the second half of a paired widening multiply
    pub(module) div_from_rem: Vector<u32>, // `udiv`/`sdiv` inst index reusing quotient of a dominating `urem`/`srem`
    pub(module) rem_save_q: Vector<bool>, // True on `urem`/`srem` whose `RAX` quotient is reused by a dominated div
    pub(module) rem_q_vreg: Vector<u32>, // Saved quotient vreg produced alongside a paired `urem`/`srem`
    pub(module) bsr_src: Vector<Value>, // Matched `clz`/`bsr` source value for single-instruction folding
    pub(module) bit_hi8_src: Vector<Value>, // Matched high-byte extract (`(x >> 8) & 0xff`) source value
    pub(module) add_lea_shl: Vector<u32>, // `add` inst -> folded shift inst lowered as scaled `lea`
    pub(module) add_lea_extra: Vector<u32>, // Optional secondary folded node for 3-operand scaled `lea` (`a + b*scale + disp`)
    pub(module) param_zext32: Vector<bool>, // True for non-entry 32-bit `VPARAM`s guaranteed zero-extended on all incoming edges
    pub(module) ptradd_sh_base: Vector<u32>, // Shared `ptradd` addressing-mode base value
    pub(module) ptradd_sh_idx: Vector<u32>, // Shared `ptradd` addressing-mode index value
    pub(module) ptradd_sh_scale: Vector<u8>, // Shared `ptradd` addressing-mode SIB scale
    pub(module) ptradd_sh_disp: Vector<i32>, // Shared `ptradd` addressing-mode displacement
    pub(module) ptradd_sh_ord: Vector<u32>, // Shared `ptradd` emission order anchor
    pub(module) sel_cinc_add: Vector<u32>, // `select` folded into `add`+`adc` / conditional increment
    pub(module) ptest_src: Vector<Value>, // Vector compare folded directly into SSE4.1 `ptest`
    pub(module) addsub_fsub: Vector<u32>, // Paired `fadd`/`fsub` folded into `addsubps`/`addsubpd`
    pub(module) vsel_kcmp: Vector<u32>, // `vsel` inst -> fused AVX-512 `vcmp`-into-`k1` producer
    pub(module) k1_pred: Vector<bool>, // True when compare produces directly into AVX-512 opmask `k1`
    pub(module) bcst_load: Vector<u32>, // Scalar load folded into an EVEX embedded broadcast operand
    pub(module) bcst_splat: Vector<u32>, // Splat inst folded into an EVEX broadcast consumer
    pub(module) mask_narrow_a: Vector<Value>, // First source of a fused 2x32-bit -> i8 pack idiom
    pub(module) mask_narrow_b: Vector<Value>, // Second source of a fused 2x32-bit -> i8 pack idiom
    pub(module) skip_inst: Vector<bool>, // True for LIR instructions completely absorbed by a consumer
    pub(module) res_relay_n: Vector<u32>, // Relay count for call-result aggregate slots
    pub(module) res_relayed_load: Vector<bool>, // True when a load reads directly from a relayed call result
    pub(module) res_sroa_call: Vector<u32>, // Slot -> single call producer eligible for return-value SROA
    pub(module) res_sroa_used: Vector<u8>, // Bitmask of SROA return-aggregate parts read
    pub(module) res_sroa_vregs: Vector<[u32; 4]>, // Slot -> vregs holding scalarized call return parts
    pub(module) res_sroa_load_slot: Vector<u32>, // Load inst -> SROA call-result slot index (`NONE` if none)
    pub(module) res_sroa_load_pq: Vector<u8>, // SROA part index read by load
    pub(module) res_sroa_load_sh: Vector<u8>, // Right-shift bit count within SROA part
    pub(module) res_sroa_load_fp: Vector<bool>, // True when SROA part lives in an XMM register
    pub(module) param_taken: Vector<bool>, // True for by-ref parameters whose address escapes
    pub(module) taken_loads: Vector<(u32, u32, u32)>, // Deferred `(inst, param, off)` loads from taken params
    pub(module) live_cmp: u32, // LIR inst whose EFLAGS result is currently live (`NONE` if clobbered)
    pub(module) live_cmp_cc: u32, // x86 condition code corresponding to `live_cmp`
    pub(module) sblks: Vector<StageBlk>, // Staged MIR blocks prior to RPO linearization
    pub(module) sinsts: Vector<m::MInst>, // Flat instruction pool indexed by `StageBlk::insts_lo..hi`
    pub(module) cur_sb: u32, // Active staging block receiving `emit` calls
    pub(module) cur_ord: u32, // `parent_ord` stamped onto newly created staging blocks
    pub(module) next_seq: u32, // Monotonic sequence counter for synthetic blocks within `cur_ord`
    pub(module) pend_ovf_inst: u32, // Deferred overflow op whose `OF`/`CF` is consumed by next branch/select
    pub(module) pend_ovf_cc: u32, // Condition code for `pend_ovf_inst`
    pub(module) last_sub_a: Value, // LHS of most recent `sub` for redundant `cmp` flag reuse
    pub(module) last_sub_b: Value, // RHS of most recent `sub` for redundant `cmp` flag reuse
    pub(module) last_sub_res: Value, // Result value of most recent flag-setting `sub`/`add` for ZF (`== 0`/`!= 0`) reuse
    pub(module) last_sub_ty: u16, // Type of most recent `sub`
    pub(module) k1_cc: u16, // Cached condition code currently held in AVX-512 opmask `k1`
    pub(module) k1_a: Value, // Cached LHS currently compared in `k1`
    pub(module) k1_b: Value, // Cached RHS currently compared in `k1`
    pub(module) k1_ty: u8, // Cached vector type currently compared in `k1`
    pub(module) tmp_uses: Vector<Value>, // Reusable scratch buffer for operand scans
    pub(module) par_moves: Vector<ParMove>, // Reusable scratch buffer for `emit_edge_copies`
    pub(module) call_lay: ab::CallLayout, // Reusable ABI classification buffer for `lower_call`
    pub(module) cur_line: u16, // Current debug line index stamped onto emitted `MInst`s
}

extend Isel {
    pub(module) fn new(b: &Body) Isel {
        let ni = b.insts.len();
        let np = b.params.len();
        let nb = b.blocks.len();
        let mut s = Isel {
            inst_vreg: Vector::<u32>::new(),
            inst_vreg_hi: Vector::<u32>::new(),
            inst_vec_slot: Vector::<u32>::new(),
            flag_vreg: Vector::<u32>::new(),
            param_vreg: Vector::<u32>::new(),
            param_vreg_hi: Vector::<u32>::new(),
            param_vec_slot: Vector::<u32>::new(),
            use_avx: false,
            sret_rax_ok: false,
            sret_vec_vreg: m::NO_REG,
            lir_to_sb: Vector::<u32>::new(),
            i128_tmp_off: NONE,
            i128_div_offs: [NONE; 3],
            slot_off: Vector::<u32>::new(),
            param_mem_base: Vector::<u32>::new(),
            param_mem_disp: Vector::<i32>::new(),
            ret_agg_buf_off: NONE,
            ret_part_vregs: [m::NO_REG; 4],
            ret_part_hi: [m::NO_REG; 4],
            ret_part_zero: 0,
            ret_direct: false,
            half_xmm_vreg: Vector::<u32>::new(),
            use_cnt: Vector::<u32>::new(),
            last_use: Vector::<u32>::new(),
            param_last_use: Vector::<u32>::new(),
            flag_uses: Vector::<u32>::new(),
            fold_load: Vector::<u32>::new(),
            fold_cmp: Vector::<u32>::new(),
            fold_cmp_multi: Vector::<bool>::new(),
            fold_ovf: Vector::<u32>::new(),
            rmw_alu: Vector::<u32>::new(),
            twin_mul: Vector::<u32>::new(),
            twin_second: Vector::<bool>::new(),
            div_from_rem: Vector::<u32>::new(),
            rem_save_q: Vector::<bool>::new(),
            rem_q_vreg: Vector::<u32>::new(),
            bsr_src: Vector::<Value>::new(),
            bit_hi8_src: Vector::<Value>::new(),
            add_lea_shl: Vector::<u32>::new(),
            add_lea_extra: Vector::<u32>::new(),
            param_zext32: Vector::<bool>::new(),
            ptradd_sh_base: Vector::<u32>::new(),
            ptradd_sh_idx: Vector::<u32>::new(),
            ptradd_sh_scale: Vector::<u8>::new(),
            ptradd_sh_disp: Vector::<i32>::new(),
            ptradd_sh_ord: Vector::<u32>::new(),
            sel_cinc_add: Vector::<u32>::new(),
            ptest_src: Vector::<Value>::new(),
            addsub_fsub: Vector::<u32>::new(),
            vsel_kcmp: Vector::<u32>::new(),
            k1_pred: Vector::<bool>::new(),
            bcst_load: Vector::<u32>::new(),
            bcst_splat: Vector::<u32>::new(),
            mask_narrow_a: Vector::<Value>::new(),
            mask_narrow_b: Vector::<Value>::new(),
            skip_inst: Vector::<bool>::new(),
            res_relay_n: Vector::<u32>::new(),
            res_relayed_load: Vector::<bool>::new(),
            res_sroa_call: Vector::<u32>::new(),
            res_sroa_used: Vector::<u8>::new(),
            res_sroa_vregs: Vector::<[u32; 4]>::new(),
            res_sroa_load_slot: Vector::<u32>::new(),
            res_sroa_load_pq: Vector::<u8>::new(),
            res_sroa_load_sh: Vector::<u8>::new(),
            res_sroa_load_fp: Vector::<bool>::new(),
            param_taken: Vector::<bool>::new(),
            taken_loads: Vector::<(u32, u32, u32)>::new(),
            live_cmp: NONE,
            live_cmp_cc: 0,
            sblks: Vector::<StageBlk>::new(),
            sinsts: Vector::<m::MInst>::new(),
            cur_sb: 0,
            cur_ord: 0,
            next_seq: 1,
            pend_ovf_inst: NONE,
            pend_ovf_cc: 0,
            last_sub_a: VNONE,
            last_sub_b: VNONE,
            last_sub_res: VNONE,
            last_sub_ty: T_NONE,
            k1_cc: 0,
            k1_a: VNONE,
            k1_b: VNONE,
            k1_ty: T_NONE,
            tmp_uses: Vector::<Value>::new(),
            par_moves: Vector::<ParMove>::new(),
            call_lay: ab::CallLayout::new(),
            cur_line: 0,
        };
        fill(&mut s.inst_vreg, ni, m::NO_REG);
        fill(&mut s.inst_vreg_hi, ni, m::NO_REG);
        fill(&mut s.inst_vec_slot, ni, NONE);
        fill(&mut s.flag_vreg, ni, m::NO_REG);
        fill(&mut s.param_vreg, np, m::NO_REG);
        fill(&mut s.param_vreg_hi, np, m::NO_REG);
        fill(&mut s.param_vec_slot, np, NONE);
        fill(&mut s.lir_to_sb, nb, m::NONE_BLK);
        fill(&mut s.param_mem_base, np, m::NO_REG);
        fill(&mut s.param_mem_disp, np, 0);
        fill(&mut s.use_cnt, ni, 0);
        fill(&mut s.last_use, ni, 0);
        fill(&mut s.param_last_use, np, 0);
        fill(&mut s.flag_uses, ni, 0);
        fill(&mut s.fold_load, ni, NONE);
        fill(&mut s.fold_cmp, ni, NONE);
        fill(&mut s.fold_cmp_multi, ni, false);
        fill(&mut s.fold_ovf, ni, NONE);
        fill(&mut s.rmw_alu, ni, NONE);
        fill(&mut s.twin_mul, ni, NONE);
        fill(&mut s.twin_second, ni, false);
        fill(&mut s.div_from_rem, ni, NONE);
        fill(&mut s.rem_save_q, ni, false);
        fill(&mut s.rem_q_vreg, ni, m::NO_REG);
        fill(&mut s.bsr_src, ni, VNONE);
        fill(&mut s.bit_hi8_src, ni, VNONE);
        fill(&mut s.add_lea_shl, ni, NONE);
        fill(&mut s.add_lea_extra, ni, NONE);
        fill(&mut s.param_zext32, np, false);
        fill(&mut s.ptradd_sh_base, ni, m::NO_REG);
        fill(&mut s.ptradd_sh_idx, ni, m::NO_REG);
        fill(&mut s.ptradd_sh_scale, ni, 0);
        fill(&mut s.ptradd_sh_disp, ni, 0);
        fill(&mut s.ptradd_sh_ord, ni, 0);
        fill(&mut s.sel_cinc_add, ni, NONE);
        fill(&mut s.ptest_src, ni, VNONE);
        fill(&mut s.addsub_fsub, ni, NONE);
        fill(&mut s.vsel_kcmp, ni, NONE);
        fill(&mut s.k1_pred, ni, false);
        fill(&mut s.bcst_load, ni, NONE);
        fill(&mut s.bcst_splat, ni, NONE);
        fill(&mut s.mask_narrow_a, ni, VNONE);
        fill(&mut s.mask_narrow_b, ni, VNONE);
        fill(&mut s.skip_inst, ni, false);
        fill(&mut s.res_relay_n, ni, 0);
        fill(&mut s.res_relayed_load, ni, false);
        fill(&mut s.half_xmm_vreg, ni, m::NO_REG);
        fill(&mut s.res_sroa_call, b.slots.len(), NONE);
        fill(&mut s.res_sroa_used, b.slots.len(), 0);
        fill(&mut s.res_sroa_vregs, b.slots.len(), [m::NO_REG; 4]);
        fill(&mut s.res_sroa_load_slot, ni, NONE);
        fill(&mut s.res_sroa_load_pq, ni, 0);
        fill(&mut s.res_sroa_load_sh, ni, 0);
        fill(&mut s.res_sroa_load_fp, ni, false);
        return s;
    }

    @inline
    pub(module) fn emit(self: &mut Self, mut ins: m::MInst) {
        if (ins.fl & m::MIF_WFLAGS) != 0 {
            self.last_sub_a = VNONE;
            self.last_sub_b = VNONE;
            self.last_sub_res = VNONE;
        }
        if ins.dst == x::RAX || ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL || ins.op == m::MI_ASM || ins.op == m::MI_SYS || ins.op == m::MI_IDIV || ins.op == m::MI_ATOMIC {
            self.sret_rax_ok = false;
        }
        if ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL || ins.op == m::MI_ASM || ins.op == m::MI_SYS {
            self.k1_ty = T_NONE;
        }
        ins.line_idx = self.cur_line;
        self.sinsts.push(ins);
    }

    pub(module) fn alloc_sb(self: &mut Self, lir_blk: u32, freq: u32, loop_depth: u16, flags: u16, parent_ord: u32) u32 {
        let id = self.sblks.len() as u32;
        let seq = self.next_seq;
        self.next_seq += 1;
        self.sblks.push(
            StageBlk {
                insts_lo: 0,
                insts_hi: 0,
                succ0: m::NONE_BLK,
                succ1: m::NONE_BLK,
                lir_blk: lir_blk,
                freq: freq,
                loop_depth: loop_depth,
                flags: flags,
                parent_ord: parent_ord,
                seq: seq,
            },
        );
        return id;
    }

    pub(module) fn begin_sb(self: &mut Self, sb: u32) {
        self.cur_sb = sb;
        self.last_sub_a = VNONE;
        self.last_sub_b = VNONE;
        self.last_sub_res = VNONE;
        self.sret_rax_ok = false;
        self.k1_a = VNONE;
        self.k1_b = VNONE;
        self.k1_ty = T_NONE;
        self.sblks.index_mut(sb as usize).insts_lo = self.sinsts.len() as u32;
    }

    pub(module) fn end_sb(self: &mut Self, succ0: u32, succ1: u32) {
        let sb = self.cur_sb as usize;
        self.sblks.index_mut(sb).insts_hi = self.sinsts.len() as u32;
        self.sblks.index_mut(sb).succ0 = succ0;
        self.sblks.index_mut(sb).succ1 = succ1;
    }

    @inline
    pub(module) fn emit_copy(self: &mut Self, dst: u32, src: u32, sz: u8, is_fp: bool) {
        if dst == src {
            return;
        }
        let mut ins = m::minit(m::MI_COPY, sz);
        ins.dst = dst;
        ins.src0 = src;
        if is_fp {
            ins.fl |= m::MIF_FP;
        }
        self.emit(ins);
    }

    fn emit_vec_const16(self: &mut Self, mf: &mut m::MirFn, lo: u64, hi: u64) u32 {
        let v = mf.new_vreg(true);
        let mut ins = m::minit(m::MI_FP_MOVI, 16);
        ins.dst = v;
        ins.imm_idx = mf.push_imm(lo as i64);
        let _ = mf.push_imm(hi as i64);
        ins.fl |= m::MIF_FP | m::MIF_REMAT;
        mf.vreg_remat[(v - m::VREG_BASE) as usize] = true;
        self.emit(ins);
        return v;
    }

    pub(module) fn emit_vec_bin(self: &mut Self, sub: u8, dst: u32, a: u32, b: u32) {
        let mut ins = m::minit(m::MI_FP_ALU_RR, 16);
        ins.sub = sub;
        ins.dst = dst;
        ins.src0 = a;
        ins.src1 = b;
        ins.fl |= m::MIF_TIED | m::MIF_FP;
        self.emit(ins);
    }

    pub(module) fn emit_vec_shuf(self: &mut Self, sub: u8, dst: u32, src: u32, imm: u8) {
        let mut ins = m::minit(m::MI_FP_ALU_RR, 16);
        ins.sub = sub;
        ins.dst = dst;
        ins.src0 = src;
        ins.disp = imm;
        ins.fl |= m::MIF_FP;
        self.emit(ins);
    }

    pub(module) fn try_lower_copysign(self: &mut Self, b: &Body, mf: &mut m::MirFn, i: u32, t: Inst) bool {
        let (ok, mag_v, sgn_v, mag_bits, sgn_bits) = lv::match_copysign(b, t);
        if !ok {
            return false;
        }
        let d = t.ty == T_F64;
        let sz: u8 = ast::pick(d, 8u8, 4u8);
        let dst = self.inst_vreg[i as usize];
        let tied: u16 = ast::pick(!self.use_avx, m::MIF_TIED, 0u16);
        let rmag = if mag_v != VNONE {
            self.use_vreg(mag_v)
        } else {
            let mv = mf.new_vreg(true);
            let mut mi = m::minit(m::MI_FP_MOVI, sz);
            mi.dst = mv;
            mi.imm_idx = mf.push_imm(mag_bits as i64);
            mi.fl |= m::MIF_FP | m::MIF_REMAT;
            mf.vreg_remat[(mv - m::VREG_BASE) as usize] = true;
            self.emit(mi);
            mv
        };
        if sgn_v == VNONE {
            if sgn_bits == 0 {
                let mut ai = m::minit(m::MI_FP_ALU_RR, sz);
                ai.sub = m::FP_ABS;
                ai.dst = dst;
                ai.src0 = rmag;
                ai.fl |= m::MIF_FP | tied;
                self.emit(ai);
            } else {
                let t0 = mf.new_vreg(true);
                let mut ai = m::minit(m::MI_FP_ALU_RR, sz);
                ai.sub = m::FP_ABS;
                ai.dst = t0;
                ai.src0 = rmag;
                ai.fl |= m::MIF_FP | tied;
                self.emit(ai);
                let mut ni = m::minit(m::MI_FP_ALU_RR, sz);
                ni.sub = m::FP_NEG;
                ni.dst = dst;
                ni.src0 = t0;
                ni.fl |= m::MIF_FP | tied;
                self.emit(ni);
            }
            return true;
        }
        let rsgn = self.use_vreg(sgn_v);
        let sw: u64 = ast::pick(d, 0x8000000000000000u64, 0x8000000080000000u64);
        let mask_v = self.emit_vec_const16(mf, sw, sw);
        // `t_mag = (~mask_v) & rmag` via `andnpd/andnps`; `t_sgn = rsgn & mask_v` via `andpd/andps`; `dst = t_mag | t_sgn`.
        let t_mag = mf.new_vreg(true);
        let mut i0 = m::minit(m::MI_FP_ALU_RR, sz);
        i0.sub = m::FP_ANDNPS;
        i0.dst = t_mag;
        i0.src0 = mask_v;
        i0.src1 = rmag;
        i0.fl |= m::MIF_FP | tied;
        self.emit(i0);
        let t_sgn = mf.new_vreg(true);
        let mut i1 = m::minit(m::MI_FP_ALU_RR, sz);
        i1.sub = m::FP_ANDPS;
        i1.dst = t_sgn;
        i1.src0 = rsgn;
        i1.src1 = mask_v;
        i1.fl |= m::MIF_FP | tied;
        self.emit(i1);
        let mut i2 = m::minit(m::MI_FP_ALU_RR, sz);
        i2.sub = m::FP_ORPS;
        i2.dst = dst;
        i2.src0 = t_mag;
        i2.src1 = t_sgn;
        i2.fl |= m::MIF_FP | tied;
        self.emit(i2);
        return true;
    }

    /// Analyze whether an `L_REG` aggregate return can be constructed directly in registers
    /// (supporting non-overlapping field stores and small constant `O_MEMSET` on `ret_v`).
    pub(module) fn check_ret_direct(self: &mut Self, b: &Body, cr: &mut place::Core, cfg: &m::MirCfg) {
        let rt = b.pool[b.sig as usize + 2];
        let rl = cr.self_lay.ret;
        if (rt & AGG) == 0 || rl.kind != ab::L_REG || rl.n == 0 || rl.n > 4 {
            return;
        }
        let np = b.pool[b.sig as usize];
        let ret_v = VPARAM | b.blocks[0].param_start + np;
        let mut ok = true;
        let mut any_ret = false;
        for q in 0..cr.lv.order.len() {
            let bk = b.blocks[cr.lv.order[q] as usize];
            let mut wrote_any = false;
            let mut saw_ret = false;
            let mut pbytes: [u8; 4] = [0; 4];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_MEMSET && t.a == ret_v && t.b != ret_v && t.c != ret_v && (t.aux & MEM_VOLATILE) == 0 {
                    let mut bv: u64 = 0;
                    let mut msz: u64 = 0;
                    if lv::const_of(b, t.b, &mut bv) && lv::const_of(b, t.c, &mut msz) && msz <= 32 {
                        let mut cov = true;
                        for pq in 0..rl.n as u32 {
                            let pa = cr.self_lay.parts[(rl.p0 + pq) as usize];
                            if pbytes[pq as usize] != 0 || pa.size > 16 || pa.off + pa.size as u32 > msz as u32 {
                                cov = false;
                                break;
                            }
                        }
                        if cov {
                            if (bv & 0xFF) != 0 {
                                for pq in 0..rl.n as usize {
                                    pbytes[pq] = 0xFF;
                                }
                            }
                            wrote_any = true;
                            continue;
                        }
                    }
                    ok = false;
                    break;
                }
                if t.op == O_STORE && t.a == ret_v && t.b != ret_v && (t.aux & MEM_VOLATILE) == 0 {
                    let vty = b.type_of(t.b);
                    if vty == T_I128 {
                        ok = false;
                        break;
                    }
                    if is_vec(vty) {
                        let pa0 = cr.self_lay.parts[rl.p0 as usize];
                        if rl.n == 2 && pa0.v && pa0.off == 0 && pa0.size == 8 && type_bytes(vty, 8) == 16 && xsimd::in_reg_of(
                            cfg.cpu,
                            vty,
                        ) && t.c == 0 {
                            let pa1 = cr.self_lay.parts[(rl.p0 + 1) as usize];
                            if pa1.v && pa1.off == 8 && pa1.size == 8 && pbytes[0] == 0 && pbytes[1] == 0 {
                                pbytes[0] = 0xFF;
                                pbytes[1] = 0xFF;
                                wrote_any = true;
                                continue;
                            }
                        }
                        ok = false;
                        break;
                    }
                    let vsz = type_bytes(vty, 8);
                    let vfp = is_float(vty);
                    let mut hit = NONE;
                    let mut half_fp16 = false;
                    for pq in 0..rl.n as u32 {
                        let pa = cr.self_lay.parts[(rl.p0 + pq) as usize];
                        if pa.v {
                            if t.c == pa.off && pa.size as u32 == vsz && (vfp || vsz == 4 || vsz == 8) {
                                hit = pq;
                                break;
                            }
                            if !vfp && pa.size == 16 && vsz == 8 && (t.c == pa.off || t.c == pa.off + 8) {
                                hit = pq;
                                half_fp16 = true;
                                break;
                            }
                        } else if vfp && t.c == pa.off && pa.size as u32 == vsz && (vsz == 4 || vsz == 8) {
                            hit = pq;
                            break;
                        } else if !vfp && pa.size <= 8 && (vsz == 1 || vsz == 2 || vsz == 4 || vsz == 8) && t.c >= pa.off && t.c + vsz <= pa.off + pa.size as u32 {
                            hit = pq;
                            break;
                        }
                    }
                    if hit == NONE {
                        ok = false;
                        break;
                    }
                    let pa = cr.self_lay.parts[(rl.p0 + hit) as usize];
                    let rel = t.c - pa.off;
                    let bmask: u8 = if half_fp16 {
                        if rel == 0 {
                            0x0Fu8
                        } else {
                            0xF0u8
                        }
                    } else if pa.v || vsz >= 8 {
                        0xFFu8
                    } else {
                        ((1u32 << vsz) - 1 << rel) as u8
                    };
                    if (pbytes[hit as usize] & bmask) != 0 {
                        ok = false;
                        break;
                    }
                    pbytes[hit as usize] |= bmask;
                    wrote_any = true;
                    continue;
                }
                if t.op == O_RET {
                    any_ret = true;
                    saw_ret = true;
                    continue;
                }
                lv::each_use(b, t, &mut cr.uses);
                for ui in 0..cr.uses.len() {
                    if cr.uses[ui] == ret_v {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    break;
                }
            }
            if !ok || wrote_any && !saw_ret {
                ok = false;
                break;
            }
        }
        if ok && any_ret {
            self.ret_direct = true;
        }
    }

    pub(module) fn try_lower_ret_memset(self: &mut Self, b: &Body, cr: &place::Core, mf: &mut m::MirFn, t: Inst) bool {
        if !self.ret_direct {
            return false;
        }
        let np = b.pool[b.sig as usize];
        let ret_v = VPARAM | b.blocks[0].param_start + np;
        if t.a != ret_v {
            return false;
        }
        let mut bv: u64 = 0;
        let _ = lv::const_of(b, t.b, &mut bv);
        let b8 = bv & 0xFF;
        let rl = cr.self_lay.ret;
        self.ret_part_vregs = [m::NO_REG; 4];
        self.ret_part_hi = [m::NO_REG; 4];
        self.ret_part_zero = 0;
        if b8 == 0 {
            return true;
        }
        let pat = b8 * 0x0101010101010101u64;
        for pq in 0..rl.n as u32 {
            let pa = cr.self_lay.parts[(rl.p0 + pq) as usize];
            if !pa.v {
                let bits = pa.size as u32 * 8;
                let masked = if bits >= 64 {
                    pat
                } else {
                    pat & (1u64 << bits as u64) - 1
                };
                let dv = mf.new_vreg(false);
                let msz: u8 = ast::pick(masked <= 0xFFFFFFFFu64, 4u8, 8u8);
                self.emit_movi(mf, dv, masked as i64, msz, false);
                self.ret_part_vregs[pq as usize] = dv;
            } else {
                let dv = mf.new_vreg(true);
                let mut mi = m::minit(m::MI_FP_MOVI, pa.size);
                mi.dst = dv;
                let w = if pa.size == 4 {
                    pat & 0xFFFFFFFFu64
                } else {
                    pat
                };
                mi.imm_idx = mf.push_imm(w as i64);
                if pa.size == 16 {
                    let _ = mf.push_imm(pat as i64);
                }
                mi.fl |= m::MIF_FP | m::MIF_REMAT;
                mf.vreg_remat[(dv - m::VREG_BASE) as usize] = true;
                self.emit(mi);
                self.ret_part_vregs[pq as usize] = dv;
            }
        }
        return true;
    }

    pub(module) fn emit_vec_cmp(self: &mut Self, mf: &mut m::MirFn, dst: u32, eb: u32, cond: u16, va: u32, vb: u32) {
        if eb == 8 {
            let t0 = mf.new_vreg(true);
            self.emit_vec_bin(m::FP_PCMPEQD, t0, va, vb);
            let t1 = mf.new_vreg(true);
            self.emit_vec_shuf(m::FP_PSHUFD, t1, t0, 0xB1);
            if cond == C_NE {
                let eq = mf.new_vreg(true);
                self.emit_vec_bin(m::FP_PAND, eq, t0, t1);
                let ones = self.emit_vec_const16(mf, 0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFFFFFFFFFu64);
                self.emit_vec_bin(m::FP_PXOR, dst, eq, ones);
            } else {
                self.emit_vec_bin(m::FP_PAND, dst, t0, t1);
            }
            return;
        }
        let eq = cond == C_EQ || cond == C_NE;
        let swap = cond == C_SLT || cond == C_ULT || cond == C_SGE || cond == C_UGE;
        let inv = cond == C_NE || cond == C_SLE || cond == C_SGE || cond == C_ULE || cond == C_UGE;
        let uns = cond >= C_ULT;
        let mut lhs = if swap {
            vb
        } else {
            va
        };
        let mut rhs = if swap {
            va
        } else {
            vb
        };
        if uns {
            let sb: u64 = if eb == 1 {
                0x8080808080808080u64
            } else if eb == 2 {
                0x8000800080008000u64
            } else {
                0x8000000080000000u64
            };
            let sm = self.emit_vec_const16(mf, sb, sb);
            let l2 = mf.new_vreg(true);
            self.emit_vec_bin(m::FP_PXOR, l2, lhs, sm);
            let r2 = mf.new_vreg(true);
            self.emit_vec_bin(m::FP_PXOR, r2, rhs, sm);
            lhs = l2;
            rhs = r2;
        }
        let sub = if eq {
            if eb == 1 {
                m::FP_PCMPEQB
            } else if eb == 2 {
                m::FP_PCMPEQW
            } else {
                m::FP_PCMPEQD
            }
        } else if eb == 1 {
            m::FP_PCMPGTB
        } else if eb == 2 {
            m::FP_PCMPGTW
        } else {
            m::FP_PCMPGTD
        };
        if inv {
            let tmp = mf.new_vreg(true);
            self.emit_vec_bin(sub, tmp, lhs, rhs);
            let ones = self.emit_vec_const16(mf, 0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFFFFFFFFFu64);
            self.emit_vec_bin(m::FP_PXOR, dst, tmp, ones);
        } else {
            self.emit_vec_bin(sub, dst, lhs, rhs);
        }
    }

    pub(module) fn emit_movi(self: &mut Self, mf: &mut m::MirFn, dst: u32, val: i64, sz: u8, remat: bool) {
        let mut ins = m::minit(m::MI_MOVI, sz);
        ins.dst = dst;
        ins.imm_idx = mf.push_imm(val);
        if val >= -2147483648 && val <= 2147483647 {
            ins.disp = val as i32;
        }
        if remat && is_vreg(dst) {
            ins.fl |= m::MIF_REMAT;
            mf.vreg_remat[(dst - m::VREG_BASE) as usize] = true;
        }
        self.emit(ins);
    }

    pub(module) fn emit_lea(self: &mut Self, mf: &mut m::MirFn, dst: u32, mem: MemOp, remat: bool) {
        self.emit_lea_sz(mf, dst, mem, 8, remat);
    }

    pub(module) fn emit_lea_sz(self: &mut Self, mf: &mut m::MirFn, dst: u32, mem: MemOp, sz: u8, remat: bool) {
        let mut ins = m::minit(m::MI_LEA, sz);
        ins.dst = dst;
        ins.base = mem.base;
        ins.idx = mem.idx;
        ins.scale = mem.scale;
        ins.disp = mem.disp;
        if remat && sz == 8 && is_vreg(dst) && mem.idx == m::NO_REG && (mem.base == m::MEM_RSP || mem.base == m::MEM_FB || mem.base == m::MEM_RIP) {
            ins.fl |= m::MIF_REMAT;
            mf.vreg_remat[(dst - m::VREG_BASE) as usize] = true;
        }
        self.emit(ins);
    }

    pub(module) fn emit_movsx(self: &mut Self, dst: u32, src: u32, from_sz: u8, to_sz: u8) {
        let mut ins = m::minit(m::MI_MOVSX, to_sz);
        ins.sub = from_sz;
        ins.dst = dst;
        ins.src0 = src;
        self.emit(ins);
    }

    pub(module) fn emit_movzx(self: &mut Self, dst: u32, src: u32, from_sz: u8, to_sz: u8) {
        let mut ins = m::minit(m::MI_MOVZX, to_sz);
        ins.sub = from_sz;
        ins.dst = dst;
        ins.src0 = src;
        self.emit(ins);
    }

    pub(module) fn emit_jmp(self: &mut Self, tgt: u32) {
        let mut ins = m::minit(m::MI_JMP, 0);
        ins.disp = tgt as i32;
        self.emit(ins);
    }

    pub(module) fn emit_jcc(self: &mut Self, cc: u32, tgt: u32) {
        let mut ins = m::minit(m::MI_JCC, 0);
        ins.sub = cc as u8;
        ins.disp = tgt as i32;
        ins.fl |= m::MIF_RFLAGS;
        self.emit(ins);
    }

    @always_inline
    pub(module) const fn use_vreg(self: &Self, v: Value) u32 {
        if (v & VPARAM) != 0 {
            return self.param_vreg[(v & ~VPARAM) as usize];
        }
        if (v & VFLAG) != 0 {
            return self.flag_vreg[(v & ~VFLAG) as usize];
        }
        return self.inst_vreg[v as usize];
    }

    pub(module) const fn use_vreg_hi(self: &Self, v: Value) u32 {
        if (v & VPARAM) != 0 {
            return self.param_vreg_hi[(v & ~VPARAM) as usize];
        }
        return self.inst_vreg_hi[v as usize];
    }

    pub(module) const fn val_vec_slot(self: &Self, v: Value) u32 {
        if (v & VPARAM) != 0 {
            return self.param_vec_slot[(v & ~VPARAM) as usize];
        }
        return self.inst_vec_slot[v as usize];
    }

    pub(module) fn emit_simd(
        self: &mut Self,
        mf: &mut m::MirFn,
        ms: m::MirSimd,
        sz: u8,
        dst: u32,
        src0: u32,
        src1: u32,
        base: u32,
        idx: u32,
        fl: u16,
    ) {
        let clobbers_k1 = switch ms.kind {
            m::MS_K1_CMP | m::MS_VCMP | m::MS_VOP_MASK | m::MS_VOP_IDIOM | m::MS_VOP_CHOOSE | m::MS_VCONV => true,
            m::MS_VSEL => (ms.aux & 4) != 0,
            m::MS_VOP_MASKED_MEM => (ms.aux & 0xFF) <= 1 && (ms.aux >> 9 & 1) == 0 || (ms.aux & 0xFF) == 4 || (ms.aux & 0xFF) == 7,
            _ => false,
        };
        if clobbers_k1 {
            self.k1_ty = T_NONE;
        }
        let rax_clob = (ms.clob & bit(x::RAX)) != 0;
        let sid = mf.simds.len() as u32;
        mf.simds.push(ms);
        let mut ins = m::minit(m::MI_SIMD, sz);
        ins.dst = dst;
        ins.src0 = src0;
        ins.src1 = src1;
        ins.base = base;
        ins.idx = idx;
        ins.imm_idx = sid;
        ins.fl |= fl;
        self.emit(ins);
        if rax_clob {
            self.sret_rax_ok = false;
        }
    }

    pub(module) fn emit_simd_mem(
        self: &mut Self,
        mf: &mut m::MirFn,
        ms: m::MirSimd,
        sz: u8,
        dst: u32,
        src0: u32,
        mem: MemOp,
        fl: u16,
    ) {
        if ms.kind == m::MS_VOP_IDIOM {
            self.k1_ty = T_NONE;
        }
        let rax_clob = (ms.clob & bit(x::RAX)) != 0;
        let sid = mf.simds.len() as u32;
        mf.simds.push(ms);
        let mut ins = m::minit(m::MI_SIMD, sz);
        ins.dst = dst;
        ins.src0 = src0;
        ins.base = mem.base;
        ins.idx = mem.idx;
        ins.scale = mem.scale;
        ins.disp = mem.disp;
        ins.imm_idx = sid;
        ins.fl |= fl;
        self.emit(ins);
        if rax_clob {
            self.sret_rax_ok = false;
        }
    }

    pub(module) fn store_vec_to_mem(
        self: &mut Self,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        v: Value,
        ty: u8,
        dst_m: MemOp,
        vol: u16,
    ) {
        let nb = type_bytes(ty, 8);
        if xsimd::in_reg_of(cfg.cpu, ty) {
            let mut st = m::minit(m::MI_FP_STORE, nb as u8);
            st.src0 = self.use_vreg(v);
            st.base = dst_m.base;
            st.idx = dst_m.idx;
            st.scale = dst_m.scale;
            st.disp = dst_m.disp;
            st.fl |= m::MIF_FP | vol;
            self.emit(st);
            return;
        }
        if vec_is_pair(cfg.cpu, ty) {
            let (b_reg, b_idx, b_sc, b_disp) = if dst_m.base == m::MEM_RIP {
                let bv = mf.new_vreg(false);
                self.emit_lea(mf, bv, dst_m, false);
                (bv, m::NO_REG, 0u8, 0i32)
            } else {
                (dst_m.base, dst_m.idx, dst_m.scale, dst_m.disp)
            };
            let mut st0 = m::minit(m::MI_FP_STORE, 16);
            st0.src0 = self.use_vreg(v);
            st0.base = b_reg;
            st0.idx = b_idx;
            st0.scale = b_sc;
            st0.disp = b_disp;
            st0.fl |= m::MIF_FP | vol;
            self.emit(st0);
            let mut st1 = m::minit(m::MI_FP_STORE, 16);
            st1.src0 = self.use_vreg_hi(v);
            st1.base = b_reg;
            st1.idx = b_idx;
            st1.scale = b_sc;
            st1.disp = b_disp + 16;
            st1.fl |= m::MIF_FP | vol;
            self.emit(st1);
            return;
        }
        let s_off = self.val_vec_slot(v);
        self.copy_mem_inline(
            mf,
            dst_m,
            MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: s_off as i32 },
            nb,
            false,
        );
    }

    pub(module) fn load_vec_from_mem_into(
        self: &mut Self,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        ty: u8,
        dst_v: u32,
        dst_hi: u32,
        dst_slot: u32,
        src_m: MemOp,
        vol: u16,
    ) {
        let nb = type_bytes(ty, 8);
        if xsimd::in_reg_of(cfg.cpu, ty) {
            let mut ld = m::minit(m::MI_FP_LOAD, nb as u8);
            ld.dst = dst_v;
            ld.base = src_m.base;
            ld.idx = src_m.idx;
            ld.scale = src_m.scale;
            ld.disp = src_m.disp;
            ld.fl |= m::MIF_FP | vol;
            self.emit(ld);
            return;
        }
        if vec_is_pair(cfg.cpu, ty) {
            let (b_reg, b_idx, b_sc, b_disp) = if src_m.base == m::MEM_RIP {
                let bv = mf.new_vreg(false);
                self.emit_lea(mf, bv, src_m, false);
                (bv, m::NO_REG, 0u8, 0i32)
            } else {
                (src_m.base, src_m.idx, src_m.scale, src_m.disp)
            };
            let mut ld0 = m::minit(m::MI_FP_LOAD, 16);
            ld0.dst = dst_v;
            ld0.base = b_reg;
            ld0.idx = b_idx;
            ld0.scale = b_sc;
            ld0.disp = b_disp;
            ld0.fl |= m::MIF_FP | vol;
            self.emit(ld0);
            let mut ld1 = m::minit(m::MI_FP_LOAD, 16);
            ld1.dst = dst_hi;
            ld1.base = b_reg;
            ld1.idx = b_idx;
            ld1.scale = b_sc;
            ld1.disp = b_disp + 16;
            ld1.fl |= m::MIF_FP | vol;
            self.emit(ld1);
            return;
        }
        if !(src_m.base == m::MEM_RSP && src_m.idx == m::NO_REG && src_m.disp == dst_slot as i32) {
            self.copy_mem_inline(
                mf,
                MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: dst_slot as i32 },
                src_m,
                nb,
                false,
            );
        }
    }

    pub(module) fn vec_to_slot(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        v: Value,
        ty: u8,
    ) i32 {
        if vec_in_mem(cfg.cpu, ty) {
            return self.val_vec_slot(v) as i32;
        }
        let nb = type_bytes(ty, 8);
        let off = alloc_slot(cr, mf, nb, nb.min(64)) as i32;
        self.store_vec_to_mem(cfg, mf, v, ty, MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: off }, 0);
        return off;
    }

    pub(module) fn vec_dst_slot(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, i: u32, ty: u8) i32 {
        if vec_in_mem(cfg.cpu, ty) {
            return self.inst_vec_slot[i as usize] as i32;
        }
        let nb = type_bytes(ty, 8);
        let al = nb.min(64).max(8);
        if al <= 16 {
            return cr.slot_alloc(nb, al) as i32;
        }
        let at = cr.spill_base + cr.spill_top + al - 1 & ~(al - 1);
        cr.spill_top = at + nb.max(8) - cr.spill_base;
        return at as i32;
    }

    pub(module) fn vec_from_slot(self: &mut Self, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, ty: u8, off: i32) {
        self.load_vec_from_mem_into(
            cfg,
            mf,
            ty,
            self.inst_vreg[i as usize],
            self.inst_vreg_hi[i as usize],
            self.inst_vec_slot[i as usize],
            MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: off },
            0,
        );
    }

    pub(module) fn ensure_i128_tmp(self: &mut Self, cr: &mut place::Core) u32 {
        if self.i128_tmp_off == NONE {
            self.i128_tmp_off = cr.slot_alloc(16, 16);
        }
        return self.i128_tmp_off;
    }

    pub(module) const fn dies_at(self: &Self, v: Value, i: u32) bool {
        if v == VNONE || (v & VFLAG) != 0 {
            return false;
        }
        if (v & VPARAM) != 0 {
            let pi = (v & ~VPARAM) as usize;
            return pi < self.param_last_use.len() && self.param_last_use[pi] == i;
        }
        return self.last_use[v as usize] == i;
    }

    pub(module) const fn is_local_tls_addr(
        b: &Body,
        p: &Package,
        cfg: &m::MirCfg,
        v: Value,
        extra: i64,
        out_sym: &mut u32,
        out_off: &mut i32,
    ) bool {
        if cfg.win || p.pic {
            return false;
        }
        let mut cur = v;
        let mut off = extra;
        for _ in 0..8 {
            if cur == VNONE || (cur & (VPARAM | VFLAG)) != 0 {
                return false;
            }
            let it = b.insts[cur as usize];
            if it.op == O_SYMADDR {
                let ps = p.syms[b.syms[it.a as usize] as usize];
                if ps.kind == SK_TLS && !ps.ext {
                    let sum = (it.b as i32) as i64 + off;
                    if sum >= -2147483648 && sum <= 2147483647 {
                        *out_sym = it.a;
                        *out_off = sum as i32;
                        return true;
                    }
                }
                return false;
            }
            if it.op != O_PTRADD || it.b != VNONE {
                return false;
            }
            let sum = off + (it.c as i32) as i64;
            if sum < -2147483648 || sum > 2147483647 {
                return false;
            }
            off = sum;
            cur = it.a;
        }
        return false;
    }

    pub(module) fn resolve_addr(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, v: Value, extra: i64) MemOp {
        let b = cr.b();
        let p = cr.p();
        let mut cur = v;
        let mut off = extra;
        for _ in 0..8 {
            if cur == VNONE || (cur & (VPARAM | VFLAG)) != 0 {
                break;
            }
            let it = b.insts[cur as usize];
            if it.op != O_PTRADD || it.b != VNONE {
                break;
            }
            let sum = off + (it.c as i32) as i64;
            if sum < -2147483648 || sum > 2147483647 {
                break;
            }
            off = sum;
            cur = it.a;
        }
        if (cur & VPARAM) != 0 {
            let pk = (cur & ~VPARAM) as usize;
            let mb = self.param_mem_base[pk];
            if mb != m::NO_REG {
                let sum = self.param_mem_disp[pk] as i64 + off;
                if sum >= -2147483648 && sum <= 2147483647 {
                    return MemOp { base: mb, idx: m::NO_REG, scale: 0, disp: sum as i32 };
                }
            }
        }
        if cur != VNONE && (cur & (VPARAM | VFLAG)) == 0 {
            let it = b.insts[cur as usize];
            if it.op == O_SLOTADDR {
                let sum = self.slot_off[it.a as usize] as i64 + off;
                if sum >= -2147483648 && sum <= 2147483647 {
                    return MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: sum as i32 };
                }
            }
            if it.op == O_SYMADDR {
                let g = b.syms[it.a as usize];
                let ps = p.syms[g as usize];
                let is_got = ps.ext || p.pic && ps.linkage == SL_GLOBAL;
                if !is_got && ps.kind == SK_DATA {
                    let sum = (it.b as i32) as i64 + off;
                    if sum >= -2147483648 && sum <= 2147483647 {
                        let sid = mf.push_sym(it.a, sum as i32, false);
                        return MemOp { base: m::MEM_RIP, idx: m::NO_REG, scale: 0, disp: sid as i32 };
                    }
                }
            }
            if cur as usize < self.ptradd_sh_idx.len() && self.ptradd_sh_idx[cur as usize] != m::NO_REG {
                let ci = cur as usize;
                let pb = self.ptradd_sh_base[ci];
                if self.ptradd_sh_ord[ci] == self.cur_ord || self.use_cnt[ci] <= 2 || pb == m::MEM_RSP || pb == m::MEM_FB {
                    let sum = self.ptradd_sh_disp[ci] as i64 + off;
                    if sum >= -2147483648 && sum <= 2147483647 {
                        return MemOp {
                            base: pb,
                            idx: self.ptradd_sh_idx[ci],
                            scale: self.ptradd_sh_scale[ci],
                            disp: sum as i32,
                        };
                    }
                }
            }
            if it.op == O_PTRADD && it.b != VNONE {
                let sc = scale_of(it);
                let idx_ty = b.type_of(it.b);
                let mut sum = (it.c as i32) as i64 + off;
                if (sc == 1 || sc == 2 || sc == 4 || sc == 8) && type_bytes(idx_ty, 8) == 8 && sum >= -2147483648 && sum <= 2147483647 {
                    let base_v = it.a;
                    let mut raw_idx = it.b;
                    let mut shift_sc = sc.trailing_zeros() as u8;
                    if sc == 1 && (raw_idx & (VPARAM | VFLAG)) == 0 && b.insts[raw_idx as usize].op == O_SHL {
                        let sh = b.insts[raw_idx as usize];
                        let mut k: u64 = 0;
                        if lv::const_of(b, sh.b, &mut k) && k <= 3 && type_bytes(b.type_of(sh.a), 8) == 8 && self.use_vreg(
                            sh.a,
                        ) != m::NO_REG {
                            raw_idx = sh.a;
                            shift_sc = k as u8;
                        }
                    }
                    let eff_sc = (1u64 << shift_sc as u64) as i64;
                    if (raw_idx & (VPARAM | VFLAG)) == 0 && raw_idx != VNONE {
                        let rt = b.insts[raw_idx as usize];
                        if (rt.op == O_ADD || rt.op == O_SUB) && type_bytes(rt.ty, 8) == 8 {
                            let mut ck: u64 = 0;
                            let kb = lv::const_of(b, rt.b, &mut ck);
                            let ka = !kb && rt.op == O_ADD && lv::const_of(b, rt.a, &mut ck);
                            if kb || ka {
                                let k64 = ck as i64;
                                if k64 >= -2147483648 && k64 <= 2147483647 {
                                    let delta = if rt.op == O_ADD {
                                        k64 * eff_sc
                                    } else {
                                        -(k64 * eff_sc)
                                    };
                                    let sum2 = sum + delta;
                                    if sum2 >= -2147483648 && sum2 <= 2147483647 {
                                        let cand = if kb {
                                            rt.a
                                        } else {
                                            rt.b
                                        };
                                        if self.use_vreg(cand) != m::NO_REG {
                                            raw_idx = cand;
                                            sum = sum2;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let mut idx_reg = m::NO_REG;
                    if (raw_idx & (VPARAM | VFLAG)) == 0 && raw_idx != VNONE && b.insts[raw_idx as usize].op == O_ZEXT {
                        let zx = b.insts[raw_idx as usize];
                        if type_bytes(b.type_of(zx.a), 8) == 4 {
                            if (zx.a & (VPARAM | VFLAG)) == 0 && zx.a != VNONE {
                                let at = b.insts[zx.a as usize];
                                if (at.op == O_ADD || at.op == O_SUB) && type_bytes(at.ty, 8) == 4 {
                                    let mut ck: u64 = 0;
                                    let kb = lv::const_of(b, at.b, &mut ck);
                                    let ka = !kb && at.op == O_ADD && lv::const_of(b, at.a, &mut ck);
                                    if kb || ka {
                                        let inner_i = if kb {
                                            at.a
                                        } else {
                                            at.b
                                        };
                                        let k32 = ck as u32;
                                        let no_wrap = if at.op == O_ADD {
                                            (at.aux & ARITH_NUW) != 0 || u32_add_no_wrap(b, inner_i, k32)
                                        } else {
                                            (at.aux & ARITH_NUW) != 0
                                        };
                                        if no_wrap && self.use_vreg(inner_i) != m::NO_REG {
                                            let delta = if at.op == O_ADD {
                                                k32 as i64 * eff_sc
                                            } else {
                                                -(k32 as i64 * eff_sc)
                                            };
                                            let sum2 = sum + delta;
                                            if sum2 >= -2147483648 && sum2 <= 2147483647 {
                                                if is_val_zext32(b, self, inner_i) {
                                                    idx_reg = self.use_vreg(inner_i);
                                                    sum = sum2;
                                                } else if self.use_cnt[raw_idx as usize] == 1 && self.use_cnt[zx.a as usize] == 1 {
                                                    let tv = mf.new_vreg(false);
                                                    self.emit_movzx(tv, self.use_vreg(inner_i), 4, 8);
                                                    idx_reg = tv;
                                                    sum = sum2;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            if idx_reg == m::NO_REG && is_val_zext32(b, self, zx.a) && self.use_vreg(zx.a) != m::NO_REG {
                                idx_reg = self.use_vreg(zx.a);
                            }
                        }
                    }
                    if idx_reg == m::NO_REG {
                        idx_reg = self.use_vreg(raw_idx);
                    }
                    if idx_reg != m::NO_REG {
                        let mut base_reg = m::NO_REG;
                        if (base_v & (VPARAM | VFLAG)) == 0 && b.insts[base_v as usize].op == O_SLOTADDR {
                            let s2 = self.slot_off[b.insts[base_v as usize].a as usize] as i64 + sum;
                            if s2 >= -2147483648 && s2 <= 2147483647 {
                                base_reg = m::MEM_RSP;
                                sum = s2;
                            }
                        }
                        if base_reg == m::NO_REG {
                            base_reg = self.use_vreg(base_v);
                        }
                        return MemOp { base: base_reg, idx: idx_reg, scale: shift_sc, disp: sum as i32 };
                    }
                }
            }
        }
        let base_r = self.use_vreg(cur);
        if off >= -2147483648 && off <= 2147483647 {
            return MemOp { base: base_r, idx: m::NO_REG, scale: 0, disp: off as i32 };
        }
        let k_v = mf.new_vreg(false);
        self.emit_movi(mf, k_v, off, 8, true);
        let sum_v = mf.new_vreg(false);
        let mut add = m::minit(m::MI_ALU_RR, 8);
        add.sub = x::ADD as u8;
        add.dst = sum_v;
        add.src0 = base_r;
        add.src1 = k_v;
        add.fl |= m::MIF_TIED | m::MIF_WFLAGS;
        self.emit(add);
        return MemOp { base: sum_v, idx: m::NO_REG, scale: 0, disp: 0 };
    }

    pub(module) fn store_part_gp(self: &mut Self, mf: &mut m::MirFn, src: u32, base: u32, disp: i32, n: u32) {
        if n == 1 || n == 2 || n == 4 || n == 8 {
            let mut st = m::minit(m::MI_STORE, n as u8);
            st.src0 = src;
            st.base = base;
            st.disp = disp;
            self.emit(st);
            return;
        }
        let mut cur = mf.new_vreg(false);
        self.emit_copy(cur, src, 8, false);
        let mut at: u32 = 0;
        for _ in 0..3 {
            let left = n - at;
            if left == 0 {
                break;
            }
            let step: u32 = if left >= 4 {
                4
            } else if left >= 2 {
                2
            } else {
                1
            };
            let mut st = m::minit(m::MI_STORE, step as u8);
            st.src0 = cur;
            st.base = base;
            st.disp = disp + at as i32;
            self.emit(st);
            at += step;
            if at < n {
                let nxt = mf.new_vreg(false);
                let mut sh = m::minit(m::MI_SHIFT_RI, 8);
                sh.sub = x::SHR as u8;
                sh.dst = nxt;
                sh.src0 = cur;
                sh.imm_idx = mf.push_imm(8 * step);
                sh.disp = (8 * step) as i32;
                sh.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(sh);
                cur = nxt;
            }
        }
    }

    pub(module) fn load_part_gp(self: &mut Self, mf: &mut m::MirFn, dst: u32, base: u32, disp: i32, n: u32) {
        if n == 1 || n == 2 || n == 4 || n == 8 {
            let mut ld = m::minit(m::MI_LOAD, n as u8);
            ld.dst = dst;
            ld.base = base;
            ld.disp = disp;
            self.emit(ld);
            return;
        }
        let mut acc = mf.new_vreg(false);
        let mut at: u32 = 0;
        for _ in 0..3 {
            let left = n - at;
            if left == 0 {
                break;
            }
            let step: u32 = if left >= 4 {
                4
            } else if left >= 2 {
                2
            } else {
                1
            };
            if at == 0 {
                let mut ld = m::minit(m::MI_LOAD, step as u8);
                ld.dst = acc;
                ld.base = base;
                ld.disp = disp;
                self.emit(ld);
            } else {
                let piece = mf.new_vreg(false);
                let mut ld = m::minit(m::MI_LOAD, step as u8);
                ld.dst = piece;
                ld.base = base;
                ld.disp = disp + at as i32;
                self.emit(ld);
                let shifted = mf.new_vreg(false);
                let mut sh = m::minit(m::MI_SHIFT_RI, 8);
                sh.sub = x::SHL as u8;
                sh.dst = shifted;
                sh.src0 = piece;
                sh.imm_idx = mf.push_imm(8 * at);
                sh.disp = (8 * at) as i32;
                sh.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(sh);
                let merged = mf.new_vreg(false);
                let mut or_i = m::minit(m::MI_ALU_RR, 8);
                or_i.sub = x::OR as u8;
                or_i.dst = merged;
                or_i.src0 = acc;
                or_i.src1 = shifted;
                or_i.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(or_i);
                acc = merged;
            }
            at += step;
        }
        self.emit_copy(dst, acc, 8, false);
    }

    pub(module) fn copy_mem_inline(
        self: &mut Self,
        mf: &mut m::MirFn,
        mut dst: MemOp,
        mut src: MemOp,
        n: u32,
        overlap: bool,
    ) {
        if n == 0 {
            return;
        }
        if src.base == m::MEM_RIP {
            let sv = mf.new_vreg(false);
            self.emit_lea(mf, sv, src, false);
            src = MemOp { base: sv, idx: m::NO_REG, scale: 0, disp: 0 };
        }
        if dst.base == m::MEM_RIP {
            let dv = mf.new_vreg(false);
            self.emit_lea(mf, dv, dst, false);
            dst = MemOp { base: dv, idx: m::NO_REG, scale: 0, disp: 0 };
        }
        if !overlap {
            let mut tmps: [u32; 4] = [m::NO_REG; 4];
            let mut steps: [u8; 4] = [0; 4];
            let mut offs: [i32; 4] = [0; 4];
            let mut at: u32 = 0;
            while at < n {
                let mut cnt: usize = 0;
                while cnt < 4 && at < n {
                    let left = n - at;
                    let step: u32 = if self.use_avx && left >= 32 {
                        32
                    } else if left >= 16 {
                        16
                    } else if left >= 8 {
                        8
                    } else if left >= 4 {
                        4
                    } else if left >= 2 {
                        2
                    } else {
                        1
                    };
                    let tmp = if step == 32 {
                        mf.new_vec_vreg(32)
                    } else if step == 16 {
                        mf.new_vreg(true)
                    } else {
                        mf.new_vreg(false)
                    };
                    let mut ld = m::minit(
                        if step >= 16 {
                            m::MI_FP_LOAD
                        } else {
                            m::MI_LOAD
                        },
                        step as u8,
                    );
                    ld.dst = tmp;
                    ld.base = src.base;
                    ld.idx = src.idx;
                    ld.scale = src.scale;
                    ld.disp = src.disp + at as i32;
                    if step >= 16 {
                        ld.fl |= m::MIF_FP;
                    }
                    self.emit(ld);
                    tmps[cnt] = tmp;
                    steps[cnt] = step as u8;
                    offs[cnt] = at as i32;
                    cnt += 1;
                    at += step;
                }
                for q in 0..cnt {
                    let step = steps[q];
                    let mut st = m::minit(
                        if step >= 16 {
                            m::MI_FP_STORE
                        } else {
                            m::MI_STORE
                        },
                        step,
                    );
                    st.src0 = tmps[q];
                    st.base = dst.base;
                    st.idx = dst.idx;
                    st.scale = dst.scale;
                    st.disp = dst.disp + offs[q];
                    if step >= 16 {
                        st.fl |= m::MIF_FP;
                    }
                    self.emit(st);
                }
            }
            return;
        }
        let mut tmps = Vector::<u32>::new();
        let mut steps = Vector::<u8>::new();
        let mut at: u32 = 0;
        while at < n {
            let left = n - at;
            let step: u32 = if self.use_avx && left >= 32 {
                32
            } else if left >= 16 {
                16
            } else if left >= 8 {
                8
            } else if left >= 4 {
                4
            } else if left >= 2 {
                2
            } else {
                1
            };
            let tmp = if step == 32 {
                mf.new_vec_vreg(32)
            } else if step == 16 {
                mf.new_vreg(true)
            } else {
                mf.new_vreg(false)
            };
            let mut ld = m::minit(
                if step >= 16 {
                    m::MI_FP_LOAD
                } else {
                    m::MI_LOAD
                },
                step as u8,
            );
            ld.dst = tmp;
            ld.base = src.base;
            ld.idx = src.idx;
            ld.scale = src.scale;
            ld.disp = src.disp + at as i32;
            if step >= 16 {
                ld.fl |= m::MIF_FP;
            }
            self.emit(ld);
            tmps.push(tmp);
            steps.push(step as u8);
            at += step;
        }
        at = 0;
        for q in 0..tmps.len() {
            let step = steps[q];
            let mut st = m::minit(
                if step >= 16 {
                    m::MI_FP_STORE
                } else {
                    m::MI_STORE
                },
                step,
            );
            st.src0 = tmps[q];
            st.base = dst.base;
            st.idx = dst.idx;
            st.scale = dst.scale;
            st.disp = dst.disp + at as i32;
            if step >= 16 {
                st.fl |= m::MIF_FP;
            }
            self.emit(st);
            at += step;
        }
    }

    // Returns true when `edge` carries 1..=2 pure scalar copies/immediates to a strictly-forward,
    // non-rare, non-loop block in the same shrink-wrap region whose destinations do not collide
    // with `other_edge` or `cond`, so `edge`'s copies can be hoisted before `emit_cond`.
    pub(module) const fn edge_can_hoist(
        self: &Self,
        cr: &place::Core,
        cfg: &m::MirCfg,
        b: &Body,
        cur_blk: u32,
        edge: u32,
        other_edge: u32,
        cond: Value,
        depth: u16,
    ) bool {
        if depth != 0 {
            return false;
        }
        let tgt = b.edge_target(edge);
        let other_tgt = b.edge_target(other_edge);
        if tgt == other_tgt || tgt as usize < cr.lv.rare.len() && cr.lv.rare[tgt as usize] {
            return false;
        }
        let cur_sb = self.sblks[self.lir_to_sb[cur_blk as usize] as usize];
        let tgt_sb = self.sblks[self.lir_to_sb[tgt as usize] as usize];
        if tgt_sb.parent_ord <= cur_sb.parent_ord || tgt_sb.loop_depth != 0 || (tgt_sb.flags & m::MBF_AFTER) != (cur_sb.flags & m::MBF_AFTER) {
            return false;
        }
        let nargs = b.edge_nargs(edge);
        if nargs == 0 {
            return false;
        }
        let tb = b.blocks[tgt as usize];
        let cond_r = if cond != VNONE && (cond & VFLAG) == 0 {
            self.use_vreg(cond)
        } else {
            m::NO_REG
        };
        let mut n_moves: u32 = 0;
        let mut dsts: [u32; 2] = [m::NO_REG; 2];
        for k in 0..nargs {
            let p_idx = (tb.param_start + k) as usize;
            let ty = b.params[p_idx];
            if vec_in_mem(cfg.cpu, ty) || ty == T_I128 || vec_is_pair(cfg.cpu, ty) {
                return false;
            }
            let arg = b.edge_arg(edge, k);
            let dst = self.param_vreg[p_idx];
            let is_fp = is_xmm_ty(ty);
            let mut ck: u64 = 0;
            let is_imm = !is_fp && lv::const_of(b, arg, &mut ck);
            let src = if is_imm {
                m::NO_REG
            } else {
                self.use_vreg(arg)
            };
            if !is_imm && dst == src {
                continue;
            }
            if dst == m::NO_REG || !is_vreg(dst) || dst == cond_r || n_moves >= 2 {
                return false;
            }
            dsts[n_moves as usize] = dst;
            n_moves += 1;
        }
        if n_moves == 0 {
            return false;
        }
        let onargs = b.edge_nargs(other_edge);
        let otb = b.blocks[other_tgt as usize];
        for k in 0..onargs {
            let op_idx = (otb.param_start + k) as usize;
            let od = self.param_vreg[op_idx];
            let odh = self.param_vreg_hi[op_idx];
            let oarg = b.edge_arg(other_edge, k);
            let os = self.use_vreg(oarg);
            let osh = self.use_vreg_hi(oarg);
            for di in 0..n_moves as usize {
                let d = dsts[di];
                if d == od || d == odh || d == os || d == osh {
                    return false;
                }
            }
        }
        return true;
    }

    pub(module) const fn edge_has_copies(self: &Self, cfg: &m::MirCfg, b: &Body, edge: u32) bool {
        let nargs = b.edge_nargs(edge);
        if nargs == 0 {
            return false;
        }
        let tgt = b.edge_target(edge);
        let tb = b.blocks[tgt as usize];
        for k in 0..nargs {
            let p_idx = (tb.param_start + k) as usize;
            let ty = b.params[p_idx];
            let arg = b.edge_arg(edge, k);
            if vec_in_mem(cfg.cpu, ty) {
                if self.param_vec_slot[p_idx] != self.val_vec_slot(arg) {
                    return true;
                }
                continue;
            }
            let dst = self.param_vreg[p_idx];
            let src = self.use_vreg(arg);
            if dst != src {
                return true;
            }
            if (ty == T_I128 || vec_is_pair(cfg.cpu, ty)) && self.param_vreg_hi[p_idx] != self.use_vreg_hi(arg) {
                return true;
            }
        }
        return false;
    }

    // Lower LIR block-argument assignments on `edge` into sequential MIR moves,
    // separating register-to-register parallel copies (cycle-broken via a fresh
    // temp vreg) from immediate materializations and stack-vector slot copies.
    pub(module) fn emit_edge_copies(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        b: &Body,
        mf: &mut m::MirFn,
        edge: u32,
    ) {
        let nargs = b.edge_nargs(edge);
        if nargs == 0 {
            return;
        }
        let tgt = b.edge_target(edge);
        let tb = b.blocks[tgt as usize];
        self.par_moves.truncate(0);
        let mut const_dsts = Vector::<u32>::new();
        let mut const_vals = Vector::<u64>::new();
        let mut const_szs = Vector::<u8>::new();
        let mut mem_dsts = Vector::<u32>::new();
        let mut mem_srcs = Vector::<u32>::new();
        let mut mem_nbs = Vector::<u32>::new();
        for k in 0..nargs {
            let p_idx = (tb.param_start + k) as usize;
            let ty = b.params[p_idx];
            let arg = b.edge_arg(edge, k);
            if vec_in_mem(cfg.cpu, ty) {
                let dslot = self.param_vec_slot[p_idx];
                let sslot = self.val_vec_slot(arg);
                if dslot != sslot {
                    mem_dsts.push(dslot);
                    mem_srcs.push(sslot);
                    mem_nbs.push(type_bytes(ty, 8));
                }
                continue;
            }
            let dst = self.param_vreg[p_idx];
            if ty == T_I128 || vec_is_pair(cfg.cpu, ty) {
                let sl = self.use_vreg(arg);
                let sh = self.use_vreg_hi(arg);
                let dh = self.param_vreg_hi[p_idx];
                let fp_pair = vec_is_pair(cfg.cpu, ty);
                let psz: u8 = if fp_pair {
                    16
                } else {
                    8
                };
                if dst != sl {
                    self.par_moves.push(ParMove { dst: dst, src: sl, sz: psz, is_fp: fp_pair, done: false });
                }
                if dh != sh {
                    self.par_moves.push(ParMove { dst: dh, src: sh, sz: psz, is_fp: fp_pair, done: false });
                }
                continue;
            }
            let is_fp = is_xmm_ty(ty);
            let sz = if is_fp {
                type_bytes(ty, 8) as u8
            } else {
                wsz(type_bits(ty, 8))
            };
            let mut ck: u64 = 0;
            if !is_fp && lv::const_of(b, arg, &mut ck) {
                const_dsts.push(dst);
                const_vals.push(ck);
                const_szs.push(sz);
                continue;
            }
            let src = self.use_vreg(arg);
            if dst == src {
                continue;
            }
            self.par_moves.push(ParMove { dst: dst, src: src, sz: sz, is_fp: is_fp, done: false });
        }
        if mem_dsts.len() > 0 {
            let mut tmp_slots = Vector::<u32>::new();
            for q in 0..mem_dsts.len() {
                let mut aliased = false;
                for j in 0..mem_dsts.len() {
                    if j != q && mem_srcs[j] == mem_dsts[q] {
                        aliased = true;
                        break;
                    }
                }
                if aliased {
                    let ts = cr.slot_alloc(mem_nbs[q], mem_nbs[q].min(64));
                    self.copy_mem_inline(
                        mf,
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: ts as i32 },
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: mem_srcs[q] as i32 },
                        mem_nbs[q],
                        false,
                    );
                    tmp_slots.push(ts);
                } else {
                    tmp_slots.push(NONE);
                }
            }
            for q in 0..mem_dsts.len() {
                let src_o = if tmp_slots[q] != NONE {
                    tmp_slots[q]
                } else {
                    mem_srcs[q]
                };
                self.copy_mem_inline(
                    mf,
                    MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: mem_dsts[q] as i32 },
                    MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: src_o as i32 },
                    mem_nbs[q],
                    false,
                );
            }
        }
        let n = self.par_moves.len();
        let mut left = n;
        for _ in 0..2 * n + 1 {
            if left == 0 {
                break;
            }
            let mut progress = false;
            for i in 0..n {
                if self.par_moves[i].done {
                    continue;
                }
                let d = self.par_moves[i].dst;
                let mut blocked = false;
                for j in 0..n {
                    if j != i && !self.par_moves[j].done && self.par_moves[j].src == d {
                        blocked = true;
                        break;
                    }
                }
                if blocked {
                    continue;
                }
                let pm = self.par_moves[i];
                self.emit_copy(pm.dst, pm.src, pm.sz, pm.is_fp);
                self.par_moves.index_mut(i).done = true;
                left -= 1;
                progress = true;
            }
            if !progress {
                for i in 0..n {
                    if !self.par_moves[i].done {
                        let pm = self.par_moves[i];
                        let tmp = mf.new_vreg(pm.is_fp);
                        self.emit_copy(tmp, pm.src, pm.sz, pm.is_fp);
                        let old_src = pm.src;
                        for j in 0..n {
                            if !self.par_moves[j].done && self.par_moves[j].src == old_src {
                                self.par_moves.index_mut(j).src = tmp;
                            }
                        }
                        break;
                    }
                }
            }
        }
        assert(left == 0, "x64mir_isel: parallel copy resolution failed");
        for ci in 0..const_dsts.len() {
            let mut ins = m::minit(m::MI_MOVI, const_szs[ci]);
            ins.dst = const_dsts[ci];
            ins.imm_idx = mf.push_imm(const_vals[ci] as i64);
            self.emit(ins);
        }
    }

    // Pre-lowering whole-body analysis pass that populates `Isel` fusion tables
    // before emitting any MIR: counts uses/last-uses, detects call-result SROA
    // and relay slots, matches scaled-`lea`, `bt`, `bsr`, `ptest`, EVEX broadcast,
    // AVX-512 `k1` predicate fusion, paired widening multiplies, memory-operand
    // load folding, RMW ALU patterns, and single/multi-consumer flag folding.
}

pub(module) const fn edge_uses_val(b: &Body, t: Inst, v: Value) bool {
    for k in 0..edge_count(t) {
        let e = edge_of(b, t, k);
        for q in 0..b.edge_nargs(e) {
            if b.edge_arg(e, q) == v {
                return true;
            }
        }
    }
    return false;
}

pub(module) fn rebuild_vreg_defs(mf: &mut m::MirFn) {
    let nv = mf.nvregs as usize;
    let mut def_cnt = Vector::<u32>::new();
    fill(&mut def_cnt, nv, 0);
    for v in 0..nv {
        mf.vreg_def[v] = m::NO_REG;
        mf.vreg_remat[v] = false;
    }
    for i in 0..mf.insts.len() {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if is_vreg(ins.dst) {
            let v = (ins.dst - m::VREG_BASE) as usize;
            def_cnt[v] += 1;
            if def_cnt[v] == 1 {
                mf.vreg_def[v] = i as u32;
                mf.vreg_remat[v] = (ins.fl & m::MIF_REMAT) != 0;
            } else {
                mf.vreg_def[v] = m::NO_REG;
                mf.vreg_remat[v] = false;
            }
        }
    }
}

pub(module) const fn is_inst_zext32(b: &Body, isel: &Isel, v: Value) bool {
    let st = b.insts[v as usize];
    let sop = st.op;
    let zext32 = sop == O_ICONST || sop >= O_ADD && sop <= O_XOR || sop >= O_NEG && sop <= O_SUBO || (sop == O_SHL || sop == O_LSHR || sop == O_ASHR) && {
        let mut sh_k: u64 = 0;
        !lv::const_of(b, st.b, &mut sh_k) || (sh_k & 31) != 0
    } || sop == O_CLZ || sop == O_CTZ || sop == O_POPCNT || sop == O_BSWAP || sop == O_SELECT || sop == O_ZEXT || sop == O_SEXT;
    return zext32 || sop == O_ICMP || sop == O_FCMP || (sop == O_LOAD || sop == O_ALOAD) && !isel.res_relayed_load[v as usize] && isel.res_sroa_load_slot[v as usize] == NONE;
}

pub(module) const fn is_val_zext32(b: &Body, isel: &Isel, v: Value) bool {
    if v == VNONE {
        return false;
    }
    if (v & VFLAG) != 0 {
        return true;
    }
    if (v & VPARAM) != 0 {
        let pk = (v & ~VPARAM) as usize;
        return pk < isel.param_zext32.len() && isel.param_zext32[pk];
    }
    return type_bytes(b.type_of(v), 8) == 4 && is_inst_zext32(b, isel, v);
}

pub(module) const fn u32_add_no_wrap(b: &Body, v: Value, k32: u32) bool {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_ZEXT {
        let fb = type_bytes(b.type_of(t.a), 8);
        let max_v: u64 = if fb == 1 {
            0xFFu64
        } else if fb == 2 {
            0xFFFFu64
        } else {
            0xFFFFFFFFu64
        };
        return max_v + k32 as u64 <= 0xFFFFFFFFu64;
    }
    if t.op == O_AND {
        let mut mk: u64 = 0;
        if lv::const_of(b, t.b, &mut mk) || lv::const_of(b, t.a, &mut mk) {
            return (mk & 0xFFFFFFFFu64) + k32 as u64 <= 0xFFFFFFFFu64;
        }
    }
    if t.op == O_LSHR {
        let mut sh: u64 = 0;
        if lv::const_of(b, t.b, &mut sh) && sh >= 1 && sh < 32 {
            return (0xFFFFFFFFu64 >> sh) + k32 as u64 <= 0xFFFFFFFFu64;
        }
    }
    return false;
}
