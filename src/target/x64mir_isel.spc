// LIR -> pre-RA virtual-register x86-64 MIR instruction selection (`target::x64mir_isel`),
// plus pre-RA pressure-bounded MachineLICM, local register-pressure scheduling, and RaFunc extraction.
import lir::ir as *;
import lir::ir as ir;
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
import target::sysv as cc;
import target::win64 as w64;
import ast::ast as ast;
import ir::core as core;

// Caller-saved physical register masks in bits 0..15 (GP) and 16..31 (XMM).
const ABI_CLOB_SYSV: u64 = 0xFFFFFFFF0FC7u64; // rax, rcx, rdx, rsi, rdi, r8..r11, xmm0..xmm31
const ABI_CLOB_WIN: u64 = 0xFFFF003F0F07u64; // rax, rcx, rdx, r8..r11, xmm0..xmm5, xmm16..xmm31

// Pressure budget for MachineLICM GP hoisting.
const LICM_MAX_GP_LIVE: u32 = 12;
// Window cap for local list scheduling (keeps O(W^2) strictly linear in function size).
const SCHED_WIN_CAP: usize = 64;
// Load-op folding lookahead window (instructions within the same block).
const LDOP_WIN: u32 = 32;

const fn bit(r: u32) u64 {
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

const fn dom_small(lv: &lv::Live, cb: u32, lb: u32) bool {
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

const fn mir_inline_mem(b: &Body, t: Inst) bool {
    if place::inline_mem(b, t, 256) {
        return true;
    }
    if t.op == O_MEMCPY && t.aux == MEM_OVERLAP {
        let mut n: u64 = 0;
        return lv::const_of(b, t.c, &mut n) && n <= 128;
    }
    return false;
}

const fn mir_clobbers(b: &Body, t: Inst) bool {
    let op = t.op;
    if op == O_CALL || op == O_CALLIND || op == O_ASM || op == O_PANIC || op == O_VOP && !lv::reduces(t) || (op == O_MEMCPY || op == O_MEMSET) && !mir_inline_mem(
        b,
        t,
    ) {
        return true;
    }
    return false;
}

const FOLD_CMP_CROSS: u32 = NONE - 1;

const fn is_vreg(r: u32) bool {
    return r >= m::VREG_BASE && r < m::MEM_OUT;
}

const fn is_phys(r: u32) bool {
    return r < m::VREG_BASE;
}

const fn is_reg_op(r: u32) bool {
    return r != m::NO_REG && r < m::MEM_OUT;
}

const fn arg_gp(win: bool, k: u32) u8 {
    return if win {
        w64::gp_arg(k)
    } else {
        cc::gp_arg(k)
    };
}

const fn wsz(bits: u32) u8 {
    return ast::pick(bits == 64, 8u8, 4u8);
}

const fn icond(c: u16) u32 {
    let tbl: [u32; 10] = [x::CC_E, x::CC_NE, x::CC_L, x::CC_LE, x::CC_G, x::CC_GE, x::CC_B, x::CC_BE, x::CC_A, x::CC_AE];
    return tbl[(c as usize).min(9)];
}

const fn alu_of(op: u8) u8 {
    return switch op {
        ir::O_ADD | ir::O_ADDO => x::ADD as u8,
        ir::O_SUB | ir::O_SUBO => x::SUB as u8,
        ir::O_AND => x::AND as u8,
        ir::O_OR => x::OR as u8,
        ir::O_XOR => x::XOR as u8,
        _ => x::ADD as u8,
    };
}

const fn fp_alu_of(op: u8) u8 {
    return switch op {
        ir::O_FADD => m::FP_ADD,
        ir::O_FSUB => m::FP_SUB,
        ir::O_FMUL => m::FP_MUL,
        ir::O_FDIV => m::FP_DIV,
        _ => m::FP_ADD,
    };
}

const fn is_comm_gp(op: u8) bool {
    return op == O_ADD || op == O_MUL || op == O_AND || op == O_OR || op == O_XOR;
}

const fn is_comm_alu_sub(sub: u8) bool {
    return sub == x::ADD as u8 || sub == x::AND as u8 || sub == x::OR as u8 || sub == x::XOR as u8;
}

const fn imm32_of(b: &Body, v: Value, bits: u32, out: &mut i32) bool {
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

struct BtLeaf {
    ok: bool,
    word: Value,
    sh: Value,
    tr: Value,
    and1: Value,
    mask_and: Value,
    zext_skip: Value,
    word_skip: bool,
}

// Structurally unpack a `T_I8` bit-test leaf `v` into `(tr, and1, sh)` where `sh` is a 32/64-bit
// `O_LSHR`/`O_ASHR`. When `allow_unmasked` is true (the operand is masked with a 0/1 `O_ICMP` via
// `O_AND`), bare `O_TRUNC(T_I8, sh)` is accepted; otherwise an explicit `& 1` is required.
const fn unpack_bt_nodes(b: &Body, v: Value, allow_unmasked: bool) (Value, Value, Value) {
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

const fn match_bt_leaf(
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
        // Walk past any shift-count masks/extensions already skipped by Pass 2b.5.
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
        // Optionally skip an unskipped single-use `& (bits - 1)` mask and/or `O_ZEXT` on the bit index
        // so `movzbl` is elided on the common out-of-range path (`bt` masks `src1` mod 32/64 in hardware).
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

fn classify_sig(win: bool, sc: bool, sc_wide: bool, b: &Body, sig: u32, ptr: u32, vregs: u32, out: &mut ab::CallLayout) {
    if win {
        w64::classify(b, sig, ptr, sc, sc_wide, out);
    } else {
        cc::classify(b, sig, ptr, vregs, sc_wide, out);
    }
}

const fn loop_depth_of(lv: &lv::Live, blk: u32, max_blks: usize) u16 {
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

const fn bad_scalar_ty(ty: u8) bool {
    return is_vec(ty) || ty == T_I128;
}

const fn is_xmm16_vec(ty: u8) bool {
    return is_vec(ty) && type_bytes(ty, 8) == 16;
}

const fn vec_in_reg(cpu: Cpu, ty: u8) bool {
    return xsimd::in_reg_of(cpu, ty);
}

const fn vec_is_pair(cpu: Cpu, ty: u8) bool {
    return is_vec(ty) && type_bytes(ty, 8) == 32 && cpu.vector < 32;
}

const fn vec_in_mem(cpu: Cpu, ty: u8) bool {
    return is_vec(ty) && !vec_in_reg(cpu, ty) && !vec_is_pair(cpu, ty);
}

const fn is_xmm_ty(ty: u8) bool {
    return is_float(ty) || is_vec(ty);
}

const fn ymm_parts(lay: &ab::CallLayout) bool {
    for k in 0..lay.parts.len() {
        if lay.parts[k].v && lay.parts[k].size >= 32 {
            return true;
        }
    }
    return false;
}

const fn wconst_shift_amt(b: &Body, v: Value, out: &mut u32) bool {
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

const fn i128_wconst_words(b: &Body, v: Value, lo: &mut u64, hi: &mut u64) bool {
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

const fn i128_is_zext64(b: &Body, v: Value) bool {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_ZEXT && t.ty == T_I128 {
        return true;
    }
    return t.op == O_WCONST && t.ty == T_I128 && t.b == 2 && t.a as usize + 2 <= b.words.len() && b.words[t.a as usize + 1] == 0;
}

const fn i128_is_sext64(b: &Body, v: Value) bool {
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

const fn is_supported_vcmp_cond(eb: u32, cond: u16) bool {
    if eb == 8 {
        return cond == C_EQ || cond == C_NE;
    }
    return (eb == 1 || eb == 2 || eb == 4) && cond >= C_EQ && cond <= C_UGE;
}

const fn unwrap_ptradd0(b: &Body, mut v: Value) Value {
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

const fn is_tail_position_call(b: &Body, bk: Block, i: u32, t: Inst) bool {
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

const fn alloc_slot(cr: &mut place::Core, mf: &mut m::MirFn, size: u32, al0: u32) u32 {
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
    let max_stk = ast::pick(win, 32u32, 0u32);
    if lay.stack_bytes > max_stk {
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
    // Disallow tail calls whose args require local stack copies or pass local frame addresses.
    for k in 0..na {
        let loc = lay.locs[k as usize];
        if loc.kind == ab::L_STACK || loc.kind == ab::L_REF_STACK {
            return false;
        }
        let v = b.pool[(t.c + k) as usize];
        let pt = b.pool[(sig + 3 + k) as usize];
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
        // Reject forwarding an aggregate entry parameter by address when it lives in a local spill copy.
        if !by_val_reg_agg && (v & VPARAM) != 0 && (v & ~VPARAM) >= b.blocks[0].param_start {
            let p_idx = (v & ~VPARAM) - b.blocks[0].param_start;
            if p_idx < self_np && (b.pool[(b.sig + 3 + p_idx) as usize] & AGG) != 0 && cr.self_lay.locs[p_idx as usize].kind == ab::L_REG {
                return false;
            }
        }
    }
    return true;
}

// ---- Staging Builder for Structured Block Ordering ----

struct StageBlk {
    insts_lo: u32,
    insts_hi: u32,
    succ0: u32,
    succ1: u32,
    lir_blk: u32,
    freq: u32,
    loop_depth: u16,
    flags: u16,
    parent_ord: u32, // layout index of owning LIR block (for linear placement)
    seq: u32, // creation sequence within parent_ord
}

extend StageBlk as Copy {}

struct MemOp {
    base: u32,
    idx: u32,
    scale: u8,
    disp: i32,
}

extend MemOp as Copy {}

struct ParMove {
    dst: u32,
    src: u32,
    sz: u8,
    is_fp: bool,
    done: bool,
}

extend ParMove as Copy {}

struct SwitchCase {
    val: u64,
    edge: u32,
}

extend SwitchCase as Copy {}

struct Isel {
    // Per LIR instruction / flag / block param vreg maps (`*_hi` holds the high 64-bit word for T_I128).
    inst_vreg: Vector<u32>,
    inst_vreg_hi: Vector<u32>,
    inst_vec_slot: Vector<u32>,
    flag_vreg: Vector<u32>,
    param_vreg: Vector<u32>,
    param_vreg_hi: Vector<u32>,
    param_vec_slot: Vector<u32>,
    sret_vec_vreg: u32,
    lir_to_sb: Vector<u32>,
    // Reusable lazily allocated 16-byte stack slots for Win64 T_I128 XMM0 return / __sc_*ti3 calls.
    i128_tmp_off: u32,
    i128_div_offs: [u32; 3],
    // Slot offsets (guaranteed allocated for every LIR slot).
    slot_off: Vector<u32>,
    // Entry aggregate param / return stack offsets (NONE if not MEM_RSP/MEM_FB based).
    param_mem_base: Vector<u32>,
    param_mem_disp: Vector<i32>,
    ret_agg_buf_off: u32, // local buffer offset for L_REG aggregate return (NONE if none)
    ret_part_vregs: [u32; 4], // per-block direct vregs for elided L_REG aggregate return
    ret_part_hi: [u32; 4], // optional high 64-bit GP vreg for 16B FP return part (Win64 i128)
    ret_part_zero: u8, // bitmask of `ret_part_vregs` currently holding constant 0
    ret_direct: bool, // true when every use of hidden ret ptr is a return-block part/sub-part store
    half_xmm_vreg: Vector<u32>, // per relayed HALF_LO/HALF_HI load: source 16B XMM vreg when passed straight to ret_direct
    // Exact pre-ISel use counts and folding tables.
    use_cnt: Vector<u32>,
    last_use: Vector<u32>, // last LIR inst index using inst `i` in same block (NONE if cross-block or edge)
    param_last_use: Vector<u32>, // last LIR inst index using VPARAM `p` in its own block (NONE if cross-block or edge)
    flag_uses: Vector<u32>,
    fold_load: Vector<u32>, // per O_LOAD `l`: consumer inst `u` in same block (NONE if not folded)
    fold_cmp: Vector<u32>, // per O_ICMP/O_FCMP `c`: consumer O_BR/O_SELECT `u` (NONE if not folded)
    fold_cmp_multi: Vector<bool>, // per O_ICMP `c`: all uses are flag-preserving O_SELECT/O_BR in same block
    fold_ovf: Vector<u32>, // per O_ADDO/O_SUBO/O_MULO `i`: consumer `i+1` (NONE if not folded)
    rmw_alu: Vector<u32>, // per O_STORE `s`: fused ALU inst `a` of `store(op(load))` (NONE if none)
    twin_mul: Vector<u32>, // per 64-bit O_MUL/O_MULHU/O_MULHS `i`: paired twin inst `j` (NONE if none)
    twin_second: Vector<bool>, // second inst of a paired 64-bit mul/mulh twin (already computed by first)
    bsr_src: Vector<Value>, // per O_XOR `i`: source of `xor(clz.nz(x), bits-1)` -> `BIT_BSR`
    bit_hi8_src: Vector<Value>, // per O_AND `i`: source of `(x >> 8) & 255` -> `BIT_HI8`
    add_lea_shl: Vector<u32>, // per O_ADD `i`: fused single-use `O_SHL(y, 1|2|3)` -> `MI_LEA([other + y*scale])`
    ptradd_sh_base: Vector<u32>, // per O_PTRADD `i` with `sc > 8`: base reg/MEM_RSP/MEM_FB for direct SIB folding
    ptradd_sh_idx: Vector<u32>, // per O_PTRADD `i` with `sc > 8`: pre-scaled index vreg (NO_REG if none)
    ptradd_sh_scale: Vector<u8>, // per O_PTRADD `i` with `sc > 8`: SIB scale log2 (0..3)
    ptradd_sh_disp: Vector<i32>, // per O_PTRADD `i` with `sc > 8`: base displacement
    ptradd_sh_ord: Vector<u32>, // per O_PTRADD `i` with `sc > 8`: defining block RPO order
    sel_cinc_add: Vector<u32>, // per O_SELECT `i`: fused `a + 1` inst of `select(x !=/== 0, a+1, a)` -> `cmp 1; sbb/adc`
    ptest_src: Vector<Value>, // per O_ICMP `i`: vector operand of `icmp.{eq,ne}(vop.reduce_or(v), 0)` -> `MS_PTEST`
    addsub_fsub: Vector<u32>, // per O_VSEL `i`: fused `fsub(x, y)` of SSE3/AVX `addsubps`/`addsubpd`
    vsel_kcmp: Vector<u32>, // per 64B O_VSEL `i`: folded `O_VCMP` for AVX-512 `vpblendm* {k1}`
    k1_pred: Vector<bool>, // per AVX-512 `O_VOP` mask cmp `i`: consumed solely by same-block masked mem ops
    bcst_load: Vector<u32>, // per 64B O_FADD/FSUB/FMUL/FDIV `i`: folded `O_LOAD` of single-use `O_SPLAT` (`{1to16}`/`{1to8}`)
    bcst_splat: Vector<u32>, // per 64B O_FADD/FSUB/FMUL/FDIV `i`: skipped `O_SPLAT` inst for `bcst_load`
    mask_narrow_a: Vector<Value>, // per AVX2 `trunc.v16i8(vunzip.v16i16(a, b))` `i`: first `v8i32` mask operand
    mask_narrow_b: Vector<Value>, // per AVX2 `trunc.v16i8(vunzip.v16i16(a, b))` `i`: second `v8i32` mask operand
    skip_inst: Vector<bool>, // instructions folded into a rotation or consumer
    res_relay_n: Vector<u32>, // per agg-returning call `i`: count of immediately-following relayed loads
    res_relayed_load: Vector<bool>, // per load `i`: satisfied directly from call return reg or entry agg param reg
    res_sroa_call: Vector<u32>, // per slot `s`: single L_REG agg call owning `s` for cross-block SROA (NONE if not)
    res_sroa_used: Vector<u8>, // per slot `s`: bitmask of return parts read by cross-block SROA loads
    res_sroa_vregs: Vector<[u32; 4]>, // per slot `s`: virtual registers holding return parts from `res_sroa_call[s]`
    res_sroa_load_slot: Vector<u32>, // per load `i`: elided slot `s` (NONE if normal load)
    res_sroa_load_pq: Vector<u8>, // per load `i`: return part index `0..3`
    res_sroa_load_sh: Vector<u8>, // per load `i`: bit shift inside GP return part
    res_sroa_load_fp: Vector<bool>, // per load `i`: whether return part is FP
    param_taken: Vector<bool>, // per entry param `k`: L_REG aggregate whose loads read incoming regs directly
    taken_loads: Vector<(u32, u32, u32)>, // (param_k, part_idx, load_inst_i)
    live_cmp: u32, // currently live multi-use O_ICMP instruction (NONE if none)
    live_cmp_cc: u32, // CC_* of `live_cmp`
    // Staging blocks and instruction buffer.
    sblks: Vector<StageBlk>,
    sinsts: Vector<m::MInst>,
    cur_sb: u32,
    cur_ord: u32,
    next_seq: u32,
    // Pending fused overflow condition from immediately preceding instruction.
    pend_ovf_inst: u32,
    pend_ovf_cc: u32,
    // Immediately preceding `O_SUB(a, b)` whose EFLAGS are still live for `emit_icmp` reuse.
    last_sub_a: Value,
    last_sub_b: Value,
    last_sub_ty: u16,
    // Cached AVX-512 `k1` predicate `(cc, a, b, ty)` in the current basic block.
    k1_cc: u16,
    k1_a: Value,
    k1_b: Value,
    k1_ty: u8,
    // Reusable scratch vectors.
    tmp_uses: Vector<Value>,
    par_moves: Vector<ParMove>,
    call_lay: ab::CallLayout,
    cur_line: u16,
}

extend Isel {
    fn new(b: &Body) Isel {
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
            bsr_src: Vector::<Value>::new(),
            bit_hi8_src: Vector::<Value>::new(),
            add_lea_shl: Vector::<u32>::new(),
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
        fill(&mut s.bsr_src, ni, VNONE);
        fill(&mut s.bit_hi8_src, ni, VNONE);
        fill(&mut s.add_lea_shl, ni, NONE);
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
    fn emit(self: &mut Self, mut ins: m::MInst) {
        if (ins.fl & m::MIF_WFLAGS) != 0 {
            self.last_sub_a = VNONE;
            self.last_sub_b = VNONE;
        }
        if ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL || ins.op == m::MI_ASM || ins.op == m::MI_SYS {
            self.k1_ty = T_NONE;
        }
        ins.line_idx = self.cur_line;
        self.sinsts.push(ins);
    }

    fn alloc_sb(self: &mut Self, lir_blk: u32, freq: u32, loop_depth: u16, flags: u16, parent_ord: u32) u32 {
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

    fn begin_sb(self: &mut Self, sb: u32) {
        self.cur_sb = sb;
        self.last_sub_a = VNONE;
        self.last_sub_b = VNONE;
        self.k1_a = VNONE;
        self.k1_b = VNONE;
        self.k1_ty = T_NONE;
        self.sblks.index_mut(sb as usize).insts_lo = self.sinsts.len() as u32;
    }

    fn end_sb(self: &mut Self, succ0: u32, succ1: u32) {
        let sb = self.cur_sb as usize;
        self.sblks.index_mut(sb).insts_hi = self.sinsts.len() as u32;
        self.sblks.index_mut(sb).succ0 = succ0;
        self.sblks.index_mut(sb).succ1 = succ1;
    }

    @inline
    fn emit_copy(self: &mut Self, dst: u32, src: u32, sz: u8, is_fp: bool) {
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

    fn emit_vec_bin(self: &mut Self, sub: u8, dst: u32, a: u32, b: u32) {
        let mut ins = m::minit(m::MI_FP_ALU_RR, 16);
        ins.sub = sub;
        ins.dst = dst;
        ins.src0 = a;
        ins.src1 = b;
        ins.fl |= m::MIF_TIED | m::MIF_FP;
        self.emit(ins);
    }

    fn emit_vec_shuf(self: &mut Self, sub: u8, dst: u32, src: u32, imm: u8) {
        let mut ins = m::minit(m::MI_FP_ALU_RR, 16);
        ins.sub = sub;
        ins.dst = dst;
        ins.src0 = src;
        ins.disp = imm;
        ins.fl |= m::MIF_FP;
        self.emit(ins);
    }

    fn emit_vec_cmp(self: &mut Self, mf: &mut m::MirFn, dst: u32, eb: u32, cond: u16, va: u32, vb: u32) {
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

    fn emit_movi(self: &mut Self, mf: &mut m::MirFn, dst: u32, val: i64, sz: u8, remat: bool) {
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

    fn emit_lea(self: &mut Self, mf: &mut m::MirFn, dst: u32, mem: MemOp, remat: bool) {
        self.emit_lea_sz(mf, dst, mem, 8, remat);
    }

    fn emit_lea_sz(self: &mut Self, mf: &mut m::MirFn, dst: u32, mem: MemOp, sz: u8, remat: bool) {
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

    fn emit_movsx(self: &mut Self, dst: u32, src: u32, from_sz: u8, to_sz: u8) {
        let mut ins = m::minit(m::MI_MOVSX, to_sz);
        ins.sub = from_sz;
        ins.dst = dst;
        ins.src0 = src;
        self.emit(ins);
    }

    fn emit_movzx(self: &mut Self, dst: u32, src: u32, from_sz: u8, to_sz: u8) {
        let mut ins = m::minit(m::MI_MOVZX, to_sz);
        ins.sub = from_sz;
        ins.dst = dst;
        ins.src0 = src;
        self.emit(ins);
    }

    fn emit_jmp(self: &mut Self, tgt: u32) {
        let mut ins = m::minit(m::MI_JMP, 0);
        ins.disp = tgt as i32;
        self.emit(ins);
    }

    fn emit_jcc(self: &mut Self, cc: u32, tgt: u32) {
        let mut ins = m::minit(m::MI_JCC, 0);
        ins.sub = cc as u8;
        ins.disp = tgt as i32;
        ins.fl |= m::MIF_RFLAGS;
        self.emit(ins);
    }

    @always_inline
    const fn use_vreg(self: &Self, v: Value) u32 {
        if (v & VPARAM) != 0 {
            return self.param_vreg[(v & ~VPARAM) as usize];
        }
        if (v & VFLAG) != 0 {
            return self.flag_vreg[(v & ~VFLAG) as usize];
        }
        return self.inst_vreg[v as usize];
    }

    const fn use_vreg_hi(self: &Self, v: Value) u32 {
        if (v & VPARAM) != 0 {
            return self.param_vreg_hi[(v & ~VPARAM) as usize];
        }
        return self.inst_vreg_hi[v as usize];
    }

    const fn val_vec_slot(self: &Self, v: Value) u32 {
        if (v & VPARAM) != 0 {
            return self.param_vec_slot[(v & ~VPARAM) as usize];
        }
        return self.inst_vec_slot[v as usize];
    }

    fn emit_simd(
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
    }

    fn emit_simd_mem(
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
    }

    fn store_vec_to_mem(self: &mut Self, cfg: &m::MirCfg, mf: &mut m::MirFn, v: Value, ty: u8, dst_m: MemOp, vol: u16) {
        let nb = type_bytes(ty, 8);
        if vec_in_reg(cfg.cpu, ty) {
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

    fn load_vec_from_mem_into(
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
        if vec_in_reg(cfg.cpu, ty) {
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

    fn vec_to_slot(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, v: Value, ty: u8) i32 {
        if vec_in_mem(cfg.cpu, ty) {
            return self.val_vec_slot(v) as i32;
        }
        let nb = type_bytes(ty, 8);
        let off = alloc_slot(cr, mf, nb, nb.min(64)) as i32;
        self.store_vec_to_mem(cfg, mf, v, ty, MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: off }, 0);
        return off;
    }

    fn vec_dst_slot(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, i: u32, ty: u8) i32 {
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

    fn vec_from_slot(self: &mut Self, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, ty: u8, off: i32) {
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

    fn ensure_i128_tmp(self: &mut Self, cr: &mut place::Core) u32 {
        if self.i128_tmp_off == NONE {
            self.i128_tmp_off = cr.slot_alloc(16, 16);
        }
        return self.i128_tmp_off;
    }

    const fn dies_at(self: &Self, v: Value, i: u32) bool {
        if v == VNONE || (v & VFLAG) != 0 {
            return false;
        }
        if (v & VPARAM) != 0 {
            let pi = (v & ~VPARAM) as usize;
            return pi < self.param_last_use.len() && self.param_last_use[pi] == i;
        }
        return self.last_use[v as usize] == i;
    }

    const fn is_local_tls_addr(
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

    fn resolve_addr(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, v: Value, extra: i64) MemOp {
        let b = cr.b();
        let p = cr.p();
        let mut cur = v;
        let mut off = extra;
        // Peel constant-offset O_PTRADD chains (bounded to 8 steps).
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
        // Check entry aggregate param with direct stack/frame offset.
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
            // Fold pre-scaled `O_PTRADD` (`sc > 8`: `shl`/`lea`/`imul` + SIB) directly into `[base + sv*scale + disp]`.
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
            // Fold indexed O_PTRADD(base, idx, scale, c) into [base + idx*scale + disp].
            if it.op == O_PTRADD && it.b != VNONE {
                let sc = scale_of(it);
                let idx_ty = b.type_of(it.b);
                let mut sum = (it.c as i32) as i64 + off;
                if (sc == 1 || sc == 2 || sc == 4 || sc == 8) && type_bytes(idx_ty, 8) == 8 && sum >= -2147483648 && sum <= 2147483647 {
                    let base_v = it.a;
                    // Also check O_SHL(inner, 0..3) when sc == 1.
                    let mut idx_reg = self.use_vreg(it.b);
                    let mut shift_sc = sc.trailing_zeros() as u8;
                    if sc == 1 && (it.b & (VPARAM | VFLAG)) == 0 && b.insts[it.b as usize].op == O_SHL {
                        let sh = b.insts[it.b as usize];
                        let mut k: u64 = 0;
                        if lv::const_of(b, sh.b, &mut k) && k <= 3 && type_bytes(b.type_of(sh.a), 8) == 8 {
                            idx_reg = self.use_vreg(sh.a);
                            shift_sc = k as u8;
                        }
                    }
                    // Fold base if it is an O_SLOTADDR or constant-offset O_PTRADD.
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
        let base_r = self.use_vreg(cur);
        if off >= -2147483648 && off <= 2147483647 {
            return MemOp { base: base_r, idx: m::NO_REG, scale: 0, disp: off as i32 };
        }
        // Large 64-bit displacement: materialize into a temp vreg.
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

    // Store `n` bytes (1..8) from GP reg `src` into `[base + disp]`.
    fn store_part_gp(self: &mut Self, mf: &mut m::MirFn, src: u32, base: u32, disp: i32, n: u32) {
        if n == 1 || n == 2 || n == 4 || n == 8 {
            let mut st = m::minit(m::MI_STORE, n as u8);
            st.src0 = src;
            st.base = base;
            st.disp = disp;
            self.emit(st);
            return;
        }
        // Odd byte size (3, 5, 6, 7): copy into a scratch vreg so `src` is never mutated.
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

    // Load `n` bytes (1..8) from `[base + disp]` into GP reg `dst`.
    fn load_part_gp(self: &mut Self, mf: &mut m::MirFn, dst: u32, base: u32, disp: i32, n: u32) {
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

    // Inline copy of `n` bytes (`dst_mem` <- `src_mem`) via 8/4/2/1-byte GP loads/stores.
    fn copy_mem_inline(self: &mut Self, mf: &mut m::MirFn, mut dst: MemOp, mut src: MemOp, n: u32, overlap: bool) {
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
            let mut at: u32 = 0;
            while at < n {
                let left = n - at;
                if left >= 16 {
                    let tmp = mf.new_vreg(true);
                    let mut ld = m::minit(m::MI_FP_LOAD, 16);
                    ld.dst = tmp;
                    ld.base = src.base;
                    ld.idx = src.idx;
                    ld.scale = src.scale;
                    ld.disp = src.disp + at as i32;
                    ld.fl |= m::MIF_FP;
                    self.emit(ld);
                    let mut st = m::minit(m::MI_FP_STORE, 16);
                    st.src0 = tmp;
                    st.base = dst.base;
                    st.idx = dst.idx;
                    st.scale = dst.scale;
                    st.disp = dst.disp + at as i32;
                    st.fl |= m::MIF_FP;
                    self.emit(st);
                    at += 16;
                    continue;
                }
                let step: u32 = if left >= 8 {
                    8
                } else if left >= 4 {
                    4
                } else if left >= 2 {
                    2
                } else {
                    1
                };
                let tmp = mf.new_vreg(false);
                let mut ld = m::minit(m::MI_LOAD, step as u8);
                ld.dst = tmp;
                ld.base = src.base;
                ld.idx = src.idx;
                ld.scale = src.scale;
                ld.disp = src.disp + at as i32;
                self.emit(ld);
                let mut st = m::minit(m::MI_STORE, step as u8);
                st.src0 = tmp;
                st.base = dst.base;
                st.idx = dst.idx;
                st.scale = dst.scale;
                st.disp = dst.disp + at as i32;
                self.emit(st);
                at += step;
            }
            return;
        }
        // Overlapping copy (`memmove` <= 64 B): load all chunks (16B XMM then scalar) before first store.
        let mut tmps = Vector::<u32>::new();
        let mut steps = Vector::<u8>::new();
        let mut at: u32 = 0;
        while at < n {
            let left = n - at;
            if left >= 16 {
                let tmp = mf.new_vreg(true);
                let mut ld = m::minit(m::MI_FP_LOAD, 16);
                ld.dst = tmp;
                ld.base = src.base;
                ld.idx = src.idx;
                ld.scale = src.scale;
                ld.disp = src.disp + at as i32;
                ld.fl |= m::MIF_FP;
                self.emit(ld);
                tmps.push(tmp);
                steps.push(16u8);
                at += 16;
                continue;
            }
            let step: u32 = if left >= 8 {
                8
            } else if left >= 4 {
                4
            } else if left >= 2 {
                2
            } else {
                1
            };
            let tmp = mf.new_vreg(false);
            let mut ld = m::minit(m::MI_LOAD, step as u8);
            ld.dst = tmp;
            ld.base = src.base;
            ld.idx = src.idx;
            ld.scale = src.scale;
            ld.disp = src.disp + at as i32;
            self.emit(ld);
            tmps.push(tmp);
            steps.push(step as u8);
            at += step;
        }
        at = 0;
        for q in 0..tmps.len() {
            let step = steps[q];
            if step == 16 {
                let mut st = m::minit(m::MI_FP_STORE, 16);
                st.src0 = tmps[q];
                st.base = dst.base;
                st.idx = dst.idx;
                st.scale = dst.scale;
                st.disp = dst.disp + at as i32;
                st.fl |= m::MIF_FP;
                self.emit(st);
            } else {
                let mut st = m::minit(m::MI_STORE, step);
                st.src0 = tmps[q];
                st.base = dst.base;
                st.idx = dst.idx;
                st.scale = dst.scale;
                st.disp = dst.disp + at as i32;
                self.emit(st);
            }
            at += step;
        }
    }

    // Check if an edge carries any non-identity block-parameter copies.
    const fn edge_has_copies(self: &Self, cfg: &m::MirCfg, b: &Body, edge: u32) bool {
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

    // Emit parallel block-parameter copies for `edge` with cycle breaking via fresh temp vregs.
    fn emit_edge_copies(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, b: &Body, mf: &mut m::MirFn, edge: u32) {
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
        // Handle parallel copies of `vec_in_mem` block params via temp slots when any src aliases a dst.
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
                // Break cycle by copying one source into a fresh temp vreg and redirecting all reads of it.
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
        // Emit constant edge initializations after parallel register moves (no source reg hazard).
        for ci in 0..const_dsts.len() {
            let mut ins = m::minit(m::MI_MOVI, const_szs[ci]);
            ins.dst = const_dsts[ci];
            ins.imm_idx = mf.push_imm(const_vals[ci] as i64);
            self.emit(ins);
        }
    }

    // Create a trampoline StageBlk for `edge` if it carries copies, else return target's StageBlk.
    fn edge_target_or_tramp(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        b: &Body,
        mf: &mut m::MirFn,
        edge: u32,
        freq: u32,
        depth: u16,
    ) u32 {
        let real_tgt = self.lir_to_sb[b.edge_target(edge) as usize];
        if !self.edge_has_copies(cfg, b, edge) {
            return real_tgt;
        }
        let saved_sb = self.cur_sb;
        let tramp = self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord);
        // Save current block's hi? No: caller calls this AFTER finishing current block OR we build trampolines after end_sb!
        self.begin_sb(tramp);
        self.emit_edge_copies(cr, cfg, b, mf, edge);
        self.emit_jmp(real_tgt);
        self.end_sb(real_tgt, m::NONE_BLK);
        self.cur_sb = saved_sb;
        return tramp;
    }

    // Pre-scan exact uses, load-op folding, cmp fusion, overflow fusion, and rotation skipping.
    fn analyze(self: &mut Self, cr: &place::Core, cfg: &m::MirCfg) {
        let b = cr.b();
        let ni = b.insts.len();
        let mut def_blk = Vector::<u32>::new();
        fill(&mut def_blk, ni, NONE);
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                def_blk[i as usize] = k;
            }
        }
        // Pass 1: count exact uses (instructions + edges) and track same-block last_use.
        let has_carry = cr.lv.carry.len() == ni;
        if has_carry {
            for i in 0..ni {
                let cy = cr.lv.carry[i];
                if cy == lv::CARRY_PART || cy == lv::CARRY_JOIN && cr.lv.pfold[i] {
                    self.skip_inst[i] = true;
                }
            }
        }
        let mut br_sel_uses = Vector::<u32>::new();
        fill(&mut br_sel_uses, ni, 0);
        let mut param_def_blk = Vector::<u32>::new();
        fill(&mut param_def_blk, b.params.len(), NONE);
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for pi in bk.param_start..bk.param_start + bk.param_len as u32 {
                param_def_blk[pi as usize] = k;
            }
        }
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_BR && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && !edge_uses_val(b, t, t.a) {
                    br_sel_uses[t.a as usize] += 1;
                } else if t.op == O_SELECT && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && t.b != t.a && t.c != t.a {
                    br_sel_uses[t.a as usize] += 1;
                }
                self.tmp_uses.truncate(0);
                lv::each_use(b, t, &mut self.tmp_uses);
                for u in 0..self.tmp_uses.len() {
                    let v = self.tmp_uses[u];
                    if v == VNONE {
                        continue;
                    }
                    if (v & VPARAM) != 0 {
                        let pi = (v & ~VPARAM) as usize;
                        if pi < self.param_last_use.len() && param_def_blk[pi] != 0 {
                            if param_def_blk[pi] == k && !is_terminator(t.op) {
                                if self.param_last_use[pi] != NONE {
                                    self.param_last_use[pi] = i;
                                }
                            } else if param_def_blk[pi] == k && (t.op == O_BR && t.a == v && !edge_uses_val(b, t, v) || t.op == O_RET || t.op == O_SWITCH && t.a == v && !edge_uses_val(
                                b,
                                t,
                                v,
                            )) {
                                if self.param_last_use[pi] != NONE {
                                    self.param_last_use[pi] = i;
                                }
                            } else {
                                self.param_last_use[pi] = NONE;
                            }
                        }
                        continue;
                    }
                    if (v & VFLAG) != 0 {
                        self.flag_uses[(v & ~VFLAG) as usize] += 1;
                        continue;
                    }
                    self.use_cnt[v as usize] += 1;
                    if def_blk[v as usize] == k && !is_terminator(t.op) {
                        if self.last_use[v as usize] != NONE {
                            self.last_use[v as usize] = i;
                        }
                    } else if def_blk[v as usize] == k && (t.op == O_BR && t.a == v && !edge_uses_val(b, t, v) || t.op == O_RET || t.op == O_SWITCH && t.a == v && !edge_uses_val(
                        b,
                        t,
                        v,
                    )) {
                        if self.last_use[v as usize] != NONE {
                            self.last_use[v as usize] = i;
                        }
                    } else {
                        self.last_use[v as usize] = NONE;
                    }
                }
            }
        }
        // Pass 2: detect rotation idioms (`lv::rotate_of`) so dead inner shifts are skipped.
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_OR && t.op != O_ADD && t.op != O_XOR {
                    continue;
                }
                let rot = lv::rotate_of(b, i);
                if rot.x == VNONE || rot.y != rot.x {
                    continue;
                }
                // Only fold if both shift operands are single-use in the same block.
                if (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 && def_blk[t.a as usize] == k && def_blk[t.b as usize] == k && self.use_cnt[t.a as usize] == 1 && self.use_cnt[t.b as usize] == 1 {
                    self.skip_inst[t.a as usize] = true;
                    self.skip_inst[t.b as usize] = true;
                    if rot.amt != VNONE && rot.src != VNONE && rot.src != rot.amt && (rot.src & (VPARAM | VFLAG)) == 0 && def_blk[rot.src as usize] == k && self.use_cnt[rot.src as usize] == 1 {
                        self.skip_inst[rot.src as usize] = true;
                    }
                }
            }
        }
        // Pass 2b: fold single-use `O_AND` into `O_ICMP` eq/ne against 0 -> `MI_TEST_RI`/`MI_TEST_RR`.
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_ICMP || t.aux != C_EQ && t.aux != C_NE {
                    continue;
                }
                let ty = b.type_of(t.a);
                let bits = type_bits(ty, 8);
                let mut imm: i32 = 0;
                let mut and_v = VNONE;
                if imm32_of(b, t.b, bits, &mut imm) && imm == 0 {
                    and_v = t.a;
                } else if imm32_of(b, t.a, bits, &mut imm) && imm == 0 {
                    and_v = t.b;
                }
                if and_v != VNONE && (and_v & (VPARAM | VFLAG)) == 0 && def_blk[and_v as usize] == k && self.use_cnt[and_v as usize] == 1 && !self.skip_inst[and_v as usize] {
                    let at = b.insts[and_v as usize];
                    // SSE4.1 / AVX: `icmp.{eq,ne}(vop.reduce_or(vec), 0)` -> `ptest`/`vptest` setting ZF.
                    if cfg.cpu.sse41 && at.op == O_VOP && (at.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_REDUCE_OR as u32 && at.b == 1 {
                        let vx = b.pool[at.a as usize];
                        let vty = b.type_of(vx);
                        if is_vec(vty) && vec_in_reg(cfg.cpu, vty) && (type_bytes(vty, 8) == 16 || type_bytes(vty, 8) == 32) {
                            self.ptest_src[i as usize] = vx;
                            self.skip_inst[and_v as usize] = true;
                            continue;
                        }
                    }
                    if at.op == O_AND && at.ty == ty {
                        self.skip_inst[and_v as usize] = true;
                        // Sub-fold `(word >> bit) & 1` and `word & (1 << bit)` into `MI_BT_RR`/`MI_BT_RI`.
                        if bits == 32 || bits == 64 {
                            let mut sv = VNONE;
                            let mut is_shl = false;
                            let mut c1: u64 = 0;
                            if lv::const_of(b, at.b, &mut c1) && c1 == 1u64 {
                                sv = at.a;
                            } else if lv::const_of(b, at.a, &mut c1) && c1 == 1u64 {
                                sv = at.b;
                            } else {
                                if (at.b & (VPARAM | VFLAG)) == 0 && at.b != VNONE && def_blk[at.b as usize] == k && self.use_cnt[at.b as usize] == 1 && !self.skip_inst[at.b as usize] && b.insts[at.b as usize].op == O_SHL && b.insts[at.b as usize].ty == ty && lv::const_of(
                                    b,
                                    b.insts[at.b as usize].a,
                                    &mut c1,
                                ) && c1 == 1u64 {
                                    sv = at.b;
                                    is_shl = true;
                                } else if (at.a & (VPARAM | VFLAG)) == 0 && at.a != VNONE && def_blk[at.a as usize] == k && self.use_cnt[at.a as usize] == 1 && !self.skip_inst[at.a as usize] && b.insts[at.a as usize].op == O_SHL && b.insts[at.a as usize].ty == ty && lv::const_of(
                                    b,
                                    b.insts[at.a as usize].a,
                                    &mut c1,
                                ) && c1 == 1u64 {
                                    sv = at.a;
                                    is_shl = true;
                                }
                            }
                            if sv != VNONE && (sv & (VPARAM | VFLAG)) == 0 && def_blk[sv as usize] == k && self.use_cnt[sv as usize] == 1 && !self.skip_inst[sv as usize] {
                                let st = b.insts[sv as usize];
                                let ok_op = if is_shl {
                                    st.op == O_SHL
                                } else {
                                    st.op == O_LSHR || st.op == O_ASHR
                                };
                                if ok_op && st.ty == ty {
                                    let mut sh_c: u64 = 0;
                                    if lv::const_of(b, st.b, &mut sh_c) {
                                        if sh_c < bits as u64 {
                                            self.skip_inst[sv as usize] = true;
                                        }
                                    } else {
                                        self.skip_inst[sv as usize] = true;
                                        let mask_k = (bits - 1) as u64;
                                        let mut cur = st.b;
                                        for _step in 0..3 {
                                            if cur == VNONE || (cur & (VPARAM | VFLAG)) != 0 || def_blk[cur as usize] != k || self.use_cnt[cur as usize] != 1 || self.skip_inst[cur as usize] {
                                                break;
                                            }
                                            let ct2 = b.insts[cur as usize];
                                            let mut mk: u64 = 0;
                                            if ct2.op == O_AND && lv::const_of(b, ct2.b, &mut mk) && mk == mask_k {
                                                self.skip_inst[cur as usize] = true;
                                                cur = ct2.a;
                                            } else if ct2.op == O_AND && lv::const_of(b, ct2.a, &mut mk) && mk == mask_k {
                                                self.skip_inst[cur as usize] = true;
                                                cur = ct2.b;
                                            } else if ct2.op == O_ZEXT && type_bits(b.type_of(ct2.a), 8) >= 32 {
                                                self.skip_inst[cur as usize] = true;
                                                cur = ct2.a;
                                            } else {
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // Pass 2b.5: elide redundant `& (bits - 1)` shift-count masks (x86-64 `shl/shr/sar` and
        // BMI2 `shlx/shrx/sarx` mask the count by 31/63 in hardware). Runs before BMI1 `ANDN`
        // so `O_AND(O_NOT(s), 63)` elides the mask rather than skipping `O_NOT` into `ANDN`.
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_SHL && t.op != O_LSHR && t.op != O_ASHR || self.skip_inst[i as usize] || t.ty == T_I128 || is_vec(
                    t.ty,
                ) {
                    continue;
                }
                let bits = type_bits(t.ty, 8);
                if bits != 32 && bits != 64 {
                    continue;
                }
                let mut kk: u64 = 0;
                if lv::const_of(b, t.b, &mut kk) {
                    continue;
                }
                let mask: u64 = bits as u64 - 1;
                let mut cur = t.b;
                let mut cast_i: u32 = NONE;
                if cur != VNONE && (cur & (VPARAM | VFLAG)) == 0 && def_blk[cur as usize] == k && self.use_cnt[cur as usize] == 1 && !self.skip_inst[cur as usize] {
                    let ct = b.insts[cur as usize];
                    if ct.op == O_ZEXT || ct.op == O_TRUNC {
                        cast_i = cur;
                        cur = ct.a;
                    }
                }
                if cur != VNONE && (cur & (VPARAM | VFLAG)) == 0 && def_blk[cur as usize] == k && self.use_cnt[cur as usize] == 1 && !self.skip_inst[cur as usize] {
                    let at = b.insts[cur as usize];
                    if at.op == O_AND {
                        let mut mc: u64 = 0;
                        let mb = lv::const_of(b, at.b, &mut mc) && (mc & mask) == mask;
                        let ma = !mb && lv::const_of(b, at.a, &mut mc) && (mc & mask) == mask;
                        if mb || ma {
                            let base_v = if mb {
                                at.a
                            } else {
                                at.b
                            };
                            let base_live = (base_v & (VPARAM | VFLAG)) != 0 || !self.skip_inst[base_v as usize];
                            if base_v != VNONE && (base_v & VFLAG) == 0 && base_live && type_bits(b.type_of(base_v), 8) >= 8 {
                                self.skip_inst[cur as usize] = true;
                                if cast_i != NONE {
                                    self.skip_inst[cast_i as usize] = true;
                                }
                                // Also skip an inner single-use `O_ZEXT` from a narrow integer (e.g. `i8/i16/i32`)
                                // because x86-64 shift-by-`cl` reads only the low 5/6 bits of `rcx`.
                                if (base_v & (VPARAM | VFLAG)) == 0 && def_blk[base_v as usize] == k && self.use_cnt[base_v as usize] == 1 && !self.skip_inst[base_v as usize] && b.insts[base_v as usize].op == O_ZEXT {
                                    let inner = b.insts[base_v as usize].a;
                                    let inner_live = inner != VNONE && (inner & VFLAG) == 0 && ((inner & VPARAM) != 0 || !self.skip_inst[inner as usize]);
                                    if inner_live && type_bits(b.type_of(inner), 8) >= 8 {
                                        self.skip_inst[base_v as usize] = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // Pass 2c: BMI1 `bls_parts` (`x & (x - 1)`, `x ^ (x - 1)`, `x & -x`) and `ANDN` (`!a & b`).
        if cfg.cpu.bmi1 {
            for q in 0..cr.lv.order.len() {
                let k = cr.lv.order[q];
                let bk = b.blocks[k as usize];
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    if t.op != O_AND && t.op != O_XOR || self.skip_inst[i as usize] || type_bits(t.ty, 8) < 32 || t.ty == T_I128 || is_vec(
                        t.ty,
                    ) {
                        continue;
                    }
                    let (bkind, bs, _) = lv::bls_parts(b, t);
                    if bkind != 0 && (bs & (VPARAM | VFLAG)) == 0 && self.use_cnt[bs as usize] == 1 && def_blk[bs as usize] == k && !self.skip_inst[bs as usize] {
                        self.skip_inst[bs as usize] = true;
                        continue;
                    }
                    if t.op == O_AND {
                        let na = (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_NOT && self.use_cnt[t.a as usize] == 1 && def_blk[t.a as usize] == k && !self.skip_inst[t.a as usize];
                        let nb = !na && (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && b.insts[t.b as usize].op == O_NOT && self.use_cnt[t.b as usize] == 1 && def_blk[t.b as usize] == k && !self.skip_inst[t.b as usize];
                        if na {
                            self.skip_inst[t.a as usize] = true;
                        } else if nb {
                            self.skip_inst[t.b as usize] = true;
                        }
                    }
                }
            }
        }
        // Pass 3: single-use O_ICMP / single-CC O_FCMP fusion into O_BR / O_SELECT,
        // and immediate O_ADDO/O_SUBO/O_MULO flag fusion into i+1.
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_BR && t.op != O_SELECT {
                    continue;
                }
                let cond = t.a;
                if cond == VNONE {
                    continue;
                }
                if (cond & VFLAG) != 0 {
                    let ov = cond & ~VFLAG;
                    // Fuse overflow flag iff `ov == i - 1` (immediately adjacent), single-use, and not read by edge/select sides.
                    if ov + 1 == i && def_blk[ov as usize] == k && self.flag_uses[ov as usize] == 1 {
                        let ok = if t.op == O_BR {
                            !edge_uses_val(b, t, cond)
                        } else {
                            !is_xmm_ty(t.ty) && t.b != cond && t.c != cond
                        };
                        if ok {
                            self.fold_ovf[ov as usize] = i;
                        }
                    }
                    continue;
                }
                if (cond & VPARAM) != 0 || self.use_cnt[cond as usize] != 1 {
                    continue;
                }
                if t.op == O_BR && edge_uses_val(b, t, cond) {
                    continue;
                }
                if t.op == O_SELECT && (t.b == cond || t.c == cond) {
                    continue;
                }
                let ct = b.insts[cond as usize];
                if def_blk[cond as usize] != k {
                    // Cross-block O_ICMP sinking (like LLVM CodeGenPrepare::sinkCmpExpression):
                    // fold hoisted comparisons directly into their O_BR/O_SELECT use to restore
                    // `cmp+jcc` fusion and prevent spilling dozens of hoisted boolean slots.
                    if ct.op == O_ICMP && b.type_of(ct.a) != T_I128 {
                        let bits = type_bits(b.type_of(ct.a), 8);
                        let mut imm: i32 = 0;
                        let has_imm = imm32_of(b, ct.b, bits, &mut imm) || imm32_of(b, ct.a, bits, &mut imm);
                        // If Pass 2b fused an `O_AND` into `ct`, only sink cross-block when `O_AND`
                        // itself has an immediate mask (single live operand) and no sub-folded shift.
                        let and_ok = !((ct.a & (VPARAM | VFLAG)) == 0 && ct.a != VNONE && self.skip_inst[ct.a as usize] && {
                            let at = b.insts[ct.a as usize];
                            let mut mk: i32 = 0;
                            let sub_sk = (at.a & (VPARAM | VFLAG)) == 0 && at.a != VNONE && self.skip_inst[at.a as usize] || (at.b & (VPARAM | VFLAG)) == 0 && at.b != VNONE && self.skip_inst[at.b as usize];
                            sub_sk || !(at.op == O_AND && (imm32_of(b, at.b, bits, &mut mk) || imm32_of(
                                b,
                                at.a,
                                bits,
                                &mut mk,
                            )))
                        }) && !((ct.b & (VPARAM | VFLAG)) == 0 && ct.b != VNONE && self.skip_inst[ct.b as usize] && {
                            let at = b.insts[ct.b as usize];
                            let mut mk: i32 = 0;
                            let sub_sk = (at.a & (VPARAM | VFLAG)) == 0 && at.a != VNONE && self.skip_inst[at.a as usize] || (at.b & (VPARAM | VFLAG)) == 0 && at.b != VNONE && self.skip_inst[at.b as usize];
                            sub_sk || !(at.op == O_AND && (imm32_of(b, at.b, bits, &mut mk) || imm32_of(
                                b,
                                at.a,
                                bits,
                                &mut mk,
                            )))
                        });
                        let reg_ok = has_imm || (ct.a & VPARAM) != 0 || (ct.b & VPARAM) != 0 || (ct.a & VFLAG) == 0 && ct.a != VNONE && self.use_cnt[ct.a as usize] >= 2 || (ct.b & VFLAG) == 0 && ct.b != VNONE && self.use_cnt[ct.b as usize] >= 2;
                        if and_ok && reg_ok {
                            self.fold_cmp[cond as usize] = i;
                        }
                    }
                    continue;
                }
                if ct.op == O_ICMP {
                    self.fold_cmp[cond as usize] = i;
                } else if ct.op == O_FCMP && ct.aux != C_OEQ && ct.aux != C_UNE {
                    self.fold_cmp[cond as usize] = i;
                } else if t.op == O_BR && (ct.op == O_OR || ct.op == O_AND) {
                    // Recursively collect up to 4 leaf `O_ICMP`s from a same-op `O_AND`/`O_OR` chain in block `k`.
                    let op_k = ct.op;
                    let mut cmps: [Value; 4] = [VNONE; 4];
                    let mut n_cmps: usize = 0;
                    let mut nodes: [Value; 4] = [VNONE; 4];
                    let mut n_nodes: usize = 0;
                    let mut stk: [Value; 8] = [VNONE; 8];
                    let mut sp: usize = 0;
                    stk[sp] = cond;
                    sp += 1;
                    let mut chain_ok = true;
                    while sp > 0 && chain_ok {
                        sp -= 1;
                        let cur = stk[sp];
                        if cur == VNONE || (cur & (VPARAM | VFLAG)) != 0 || def_blk[cur as usize] != k || self.use_cnt[cur as usize] != 1 || self.skip_inst[cur as usize] || self.fold_cmp[cur as usize] != NONE || edge_uses_val(
                            b,
                            t,
                            cur,
                        ) {
                            chain_ok = false;
                            break;
                        }
                        let st = b.insts[cur as usize];
                        if st.op == op_k && n_nodes < 4 && sp + 2 <= 8 {
                            nodes[n_nodes] = cur;
                            n_nodes += 1;
                            // Push `b` first so `a` is popped and evaluated first (left-to-right).
                            stk[sp] = st.b;
                            sp += 1;
                            stk[sp] = st.a;
                            sp += 1;
                        } else if st.op == O_ICMP && n_cmps < 4 {
                            let mut dup = false;
                            for c_i in 0..n_cmps {
                                if cmps[c_i] == cur {
                                    dup = true;
                                    break;
                                }
                            }
                            if dup {
                                chain_ok = false;
                                break;
                            }
                            cmps[n_cmps] = cur;
                            n_cmps += 1;
                        } else {
                            chain_ok = false;
                            break;
                        }
                    }
                    if chain_ok && n_cmps >= 2 {
                        for ni_k in 0..n_nodes {
                            self.skip_inst[nodes[ni_k] as usize] = true;
                        }
                        for ci_k in 0..n_cmps {
                            self.fold_cmp[cmps[ci_k] as usize] = i;
                        }
                    } else if ct.op == O_AND && ct.ty == T_I8 && !self.skip_inst[cond as usize] {
                        // Ranged bitset switch `O_BR(O_AND(O_ICMP, trunc(lshr(mask, bit))))`:
                        // short-circuit the range compare first, then emit `MI_BT_RR`/`MI_BT_RI`.
                        let mut matched_bt = false;
                        for side in 0..2u32 {
                            let c_v = ast::pick(side == 0, ct.a, ct.b);
                            let b_v = ast::pick(side == 0, ct.b, ct.a);
                            if c_v == VNONE || (c_v & (VPARAM | VFLAG)) != 0 || def_blk[c_v as usize] != k || self.use_cnt[c_v as usize] != 1 || self.skip_inst[c_v as usize] || self.fold_cmp[c_v as usize] != NONE || edge_uses_val(
                                b,
                                t,
                                c_v,
                            ) || b.insts[c_v as usize].op != O_ICMP {
                                continue;
                            }
                            let bl = match_bt_leaf(
                                b,
                                &def_blk,
                                &self.use_cnt,
                                &self.skip_inst,
                                &self.fold_cmp,
                                k,
                                t,
                                b_v,
                                true,
                            );
                            if !bl.ok {
                                continue;
                            }
                            self.skip_inst[cond as usize] = true;
                            self.fold_cmp[c_v as usize] = i;
                            self.skip_inst[b_v as usize] = true;
                            if bl.tr != VNONE {
                                self.skip_inst[bl.tr as usize] = true;
                            }
                            if bl.and1 != VNONE {
                                self.skip_inst[bl.and1 as usize] = true;
                            }
                            self.skip_inst[bl.sh as usize] = true;
                            if bl.mask_and != VNONE {
                                self.skip_inst[bl.mask_and as usize] = true;
                            }
                            if bl.zext_skip != VNONE {
                                self.skip_inst[bl.zext_skip as usize] = true;
                            }
                            if bl.word_skip {
                                self.skip_inst[bl.word as usize] = true;
                            }
                            matched_bt = true;
                            break;
                        }
                        if !matched_bt {
                            // Unranged bitset switch `O_BR(O_AND(trunc(lshr(mask, bit)), 1))`.
                            let bl = match_bt_leaf(
                                b,
                                &def_blk,
                                &self.use_cnt,
                                &self.skip_inst,
                                &self.fold_cmp,
                                k,
                                t,
                                cond,
                                false,
                            );
                            if bl.ok {
                                self.skip_inst[cond as usize] = true;
                                if bl.tr != VNONE {
                                    self.skip_inst[bl.tr as usize] = true;
                                }
                                if bl.and1 != VNONE {
                                    self.skip_inst[bl.and1 as usize] = true;
                                }
                                self.skip_inst[bl.sh as usize] = true;
                                if bl.mask_and != VNONE {
                                    self.skip_inst[bl.mask_and as usize] = true;
                                }
                                if bl.zext_skip != VNONE {
                                    self.skip_inst[bl.zext_skip as usize] = true;
                                }
                                if bl.word_skip {
                                    self.skip_inst[bl.word as usize] = true;
                                }
                            }
                        }
                    }
                } else if (t.op == O_BR || t.op == O_SELECT) && (ct.op == O_AND || ct.op == O_TRUNC) && ct.ty == T_I8 && !self.skip_inst[cond as usize] {
                    // Unranged bitset branch/select `O_BR/O_SELECT(O_TRUNC(O_AND(lshr(mask, bit), 1)))`
                    // or `O_SELECT(O_AND(trunc(lshr(mask, bit)), 1), ...)`.
                    let bl = match_bt_leaf(
                        b,
                        &def_blk,
                        &self.use_cnt,
                        &self.skip_inst,
                        &self.fold_cmp,
                        k,
                        t,
                        cond,
                        false,
                    );
                    if bl.ok && (t.op == O_BR || bl.word != t.b && bl.word != t.c) {
                        self.skip_inst[cond as usize] = true;
                        if bl.tr != VNONE {
                            self.skip_inst[bl.tr as usize] = true;
                        }
                        if bl.and1 != VNONE {
                            self.skip_inst[bl.and1 as usize] = true;
                        }
                        self.skip_inst[bl.sh as usize] = true;
                        if bl.mask_and != VNONE {
                            self.skip_inst[bl.mask_and as usize] = true;
                        }
                        if bl.zext_skip != VNONE {
                            self.skip_inst[bl.zext_skip as usize] = true;
                        }
                        if bl.word_skip {
                            self.skip_inst[bl.word as usize] = true;
                        }
                    }
                }
            }
        }
        // Pass 3e: fold same-address read-modify-write `store(op(load(p+off), rhs), p+off)` -> `MI_RMW_M{R,I}`.
        // Must run before Pass 3b (`fold_cmp_multi`) because `MI_RMW_M*` clobbers EFLAGS across `O_STORE`.
        let ret_v_rmw = if self.ret_direct {
            VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize]
        } else {
            VNONE
        };
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for s in bk.start..bk.start + bk.len {
                let st = b.insts[s as usize];
                if st.op != O_STORE || (st.aux & MEM_VOLATILE) != 0 || self.skip_inst[s as usize] {
                    continue;
                }
                if has_carry && cr.lv.carry[s as usize] == lv::CARRY_GAP {
                    continue;
                }
                if s as usize < cr.lv.relay.len() && cr.lv.relay[s as usize] != NONE {
                    continue;
                }
                if self.ret_direct && st.a == ret_v_rmw {
                    continue;
                }
                let av = st.b;
                if av == VNONE || (av & (VPARAM | VFLAG)) != 0 || def_blk[av as usize] != k || self.use_cnt[av as usize] != 1 || self.skip_inst[av as usize] {
                    continue;
                }
                let at = b.insts[av as usize];
                if !(at.op == O_ADD || at.op == O_SUB || at.op == O_AND || at.op == O_OR || at.op == O_XOR) || is_vec(
                    at.ty,
                ) || is_float(at.ty) || at.ty == T_I128 {
                    continue;
                }
                let asz = type_bytes(at.ty, 8);
                if asz != 1 && asz != 2 && asz != 4 && asz != 8 {
                    continue;
                }
                let cand_a = (at.a & (VPARAM | VFLAG)) == 0 && at.a != VNONE && def_blk[at.a as usize] == k && b.insts[at.a as usize].op == O_LOAD && b.insts[at.a as usize].a == st.a && b.insts[at.a as usize].c == st.c;
                let cand_b = !cand_a && at.op != O_SUB && (at.b & (VPARAM | VFLAG)) == 0 && at.b != VNONE && def_blk[at.b as usize] == k && b.insts[at.b as usize].op == O_LOAD && b.insts[at.b as usize].a == st.a && b.insts[at.b as usize].c == st.c;
                if !cand_a && !cand_b {
                    continue;
                }
                let lv_i = if cand_a {
                    at.a
                } else {
                    at.b
                };
                let other_v = if cand_a {
                    at.b
                } else {
                    at.a
                };
                if other_v == VNONE || (other_v & (VPARAM | VFLAG)) == 0 && (self.skip_inst[other_v as usize] || self.fold_load[other_v as usize] != NONE || self.fold_cmp[other_v as usize] != NONE || self.fold_cmp_multi[other_v as usize]) {
                    continue;
                }
                let lt = b.insts[lv_i as usize];
                if (lt.aux & MEM_VOLATILE) != 0 || lt.ty != at.ty || self.use_cnt[lv_i as usize] != 1 || self.skip_inst[lv_i as usize] || self.res_relayed_load[lv_i as usize] || self.res_sroa_load_slot[lv_i as usize] != NONE {
                    continue;
                }
                let mut tsym: u32 = 0;
                let mut toff: i32 = 0;
                if Isel::is_local_tls_addr(b, cr.p(), cfg, lt.a, lt.c as i32, &mut tsym, &mut toff) {
                    continue;
                }
                let mut blocked = false;
                for m_i in lv_i + 1..s {
                    if writes_memory(b.insts[m_i as usize]) {
                        blocked = true;
                        break;
                    }
                }
                if blocked {
                    continue;
                }
                self.rmw_alu[s as usize] = av;
                self.skip_inst[lv_i as usize] = true;
                self.skip_inst[av as usize] = true;
            }
        }
        // Pass 3b: multi-use O_ICMP fusion when all uses are same-block flag-preserving O_SELECT/O_BR
        // (e.g. `str` SSO `cmpb $-0x80; cmovaeq; cmovaeq` — eliminates setcc + movzbl + 2x testb!).
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for c in bk.start..bk.start + bk.len {
                let ct = b.insts[c as usize];
                if ct.op != O_ICMP || self.fold_cmp[c as usize] != NONE || self.use_cnt[c as usize] < 2 || self.use_cnt[c as usize] > 4 {
                    continue;
                }
                let need = self.use_cnt[c as usize];
                let mut seen: u32 = 0;
                let mut ok = true;
                for u in c + 1..bk.start + bk.len {
                    let ut = b.insts[u as usize];
                    let uop = ut.op;
                    let uses_c = if uop == O_SELECT {
                        ut.a == c || ut.b == c || ut.c == c
                    } else if uop == O_BR {
                        ut.a == c || edge_uses_val(b, ut, c)
                    } else {
                        ut.a == c || ut.b == c || ut.c == c
                    };
                    if uses_c {
                        if uop == O_SELECT && !is_xmm_ty(ut.ty) && ut.ty != T_I128 && ut.a == c && ut.b != c && ut.c != c {
                            seen += 1;
                            if seen == need {
                                break;
                            }
                            continue;
                        }
                        if uop == O_BR && ut.a == c && !edge_uses_val(b, ut, c) {
                            seen += 1;
                            if seen == need {
                                break;
                            }
                            continue;
                        }
                        ok = false;
                        break;
                    }
                    // Verify intervening instruction does not clobber EFLAGS.
                    let is_ret_store = self.ret_direct && uop == O_STORE && ut.a == (VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize]);
                    let is_sroa_shift = uop == O_LOAD && self.res_sroa_load_slot[u as usize] != NONE && self.res_sroa_load_sh[u as usize] > 0;
                    let safe_flags = !is_ret_store && !is_sroa_shift && self.rmw_alu[u as usize] == NONE && (uop == O_ICONST || uop == O_FCONST || uop == O_SLOTADDR || uop == O_SYMADDR || uop == O_LOAD || uop == O_STORE || uop == O_TRUNC || uop == O_ZEXT || uop == O_SEXT && ut.ty != T_I128 || uop == O_PTRTOINT || uop == O_INTTOPTR || uop == O_ASSUME || uop == O_PTRADD && (ut.b == VNONE || {
                        let sc = scale_of(ut);
                        sc == 0 || sc == 1 || sc == 2 || sc == 4 || sc == 8
                    }));
                    if !safe_flags {
                        ok = false;
                        break;
                    }
                }
                if ok && seen == need {
                    self.fold_cmp_multi[c as usize] = true;
                }
            }
        }
        // Pass 3b2: cross-block multi-use O_ICMP sinking when every use (2..=4) is an O_BR/O_SELECT
        // condition and one operand is an immediate (replaces spilled boolean slots with `cmp $imm`).
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for c in bk.start..bk.start + bk.len {
                let ct = b.insts[c as usize];
                if ct.op != O_ICMP || self.fold_cmp[c as usize] != NONE || self.fold_cmp_multi[c as usize] || self.skip_inst[c as usize] || self.use_cnt[c as usize] < 2 || self.use_cnt[c as usize] > 12 || br_sel_uses[c as usize] != self.use_cnt[c as usize] || b.type_of(
                    ct.a,
                ) == T_I128 {
                    continue;
                }
                let bits = type_bits(b.type_of(ct.a), 8);
                let mut imm: i32 = 0;
                if !(imm32_of(b, ct.b, bits, &mut imm) || imm32_of(b, ct.a, bits, &mut imm)) {
                    continue;
                }
                let and_ok = !((ct.a & (VPARAM | VFLAG)) == 0 && ct.a != VNONE && self.skip_inst[ct.a as usize] && {
                    let at = b.insts[ct.a as usize];
                    let mut mk: i32 = 0;
                    let sub_sk = (at.a & (VPARAM | VFLAG)) == 0 && at.a != VNONE && self.skip_inst[at.a as usize] || (at.b & (VPARAM | VFLAG)) == 0 && at.b != VNONE && self.skip_inst[at.b as usize];
                    sub_sk || !(at.op == O_AND && (imm32_of(b, at.b, bits, &mut mk) || imm32_of(b, at.a, bits, &mut mk)))
                }) && !((ct.b & (VPARAM | VFLAG)) == 0 && ct.b != VNONE && self.skip_inst[ct.b as usize] && {
                    let at = b.insts[ct.b as usize];
                    let mut mk: i32 = 0;
                    let sub_sk = (at.a & (VPARAM | VFLAG)) == 0 && at.a != VNONE && self.skip_inst[at.a as usize] || (at.b & (VPARAM | VFLAG)) == 0 && at.b != VNONE && self.skip_inst[at.b as usize];
                    sub_sk || !(at.op == O_AND && (imm32_of(b, at.b, bits, &mut mk) || imm32_of(b, at.a, bits, &mut mk)))
                });
                if and_ok {
                    self.fold_cmp[c as usize] = FOLD_CMP_CROSS;
                }
            }
        }
        // Pass 3c: fold single-use `O_AND` of `T_I8` into `O_SELECT` condition -> `MI_TEST_RR(sz=1)`.
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_SELECT || t.a == VNONE || (t.a & (VPARAM | VFLAG)) != 0 {
                    continue;
                }
                let av = t.a;
                if def_blk[av as usize] == k && self.use_cnt[av as usize] == 1 && !self.skip_inst[av as usize] && self.fold_cmp[av as usize] == NONE && t.b != av && t.c != av {
                    let at = b.insts[av as usize];
                    if at.op == O_AND && at.ty == T_I8 {
                        self.skip_inst[av as usize] = true;
                    }
                }
            }
        }
        // Pass 3f: fuse same-block 64-bit `O_MUL` + `O_MULHU`/`O_MULHS` on the same operands into one `mul`/`imul`.
        for q in 0..cr.lv.order.len() {
            let bk = b.blocks[cr.lv.order[q] as usize];
            for i in bk.start..bk.start + bk.len {
                if self.skip_inst[i as usize] || self.twin_second[i as usize] || self.twin_mul[i as usize] != NONE {
                    continue;
                }
                let ti = b.insts[i as usize];
                if !(ti.op == O_MUL || ti.op == O_MULHU || ti.op == O_MULHS) || ti.ty != T_I64 {
                    continue;
                }
                let want_hi = ti.op == O_MUL;
                let lim = (i + 1 + 16).min(bk.start + bk.len);
                for j in i + 1..lim {
                    if self.skip_inst[j as usize] || self.twin_second[j as usize] || self.twin_mul[j as usize] != NONE {
                        continue;
                    }
                    let tj = b.insts[j as usize];
                    if tj.ty != T_I64 {
                        continue;
                    }
                    let op_ok = if want_hi {
                        tj.op == O_MULHU || tj.op == O_MULHS
                    } else {
                        tj.op == O_MUL
                    };
                    if !op_ok {
                        continue;
                    }
                    if ti.a == tj.a && ti.b == tj.b || ti.a == tj.b && ti.b == tj.a {
                        self.twin_mul[i as usize] = j;
                        self.twin_mul[j as usize] = i;
                        self.twin_second[j as usize] = true;
                        break;
                    }
                }
            }
        }
        // Pass 3g: `xor(clz.nz(x), bits-1)` -> `BIT_BSR` and `(x >> 8) & 255` -> `BIT_HI8`.
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                if self.skip_inst[i as usize] {
                    continue;
                }
                let t = b.insts[i as usize];
                if t.op == O_XOR && !is_vec(t.ty) && t.ty != T_I128 {
                    let bits = type_bits(t.ty, 8);
                    if bits >= 32 {
                        let mut kv: u64 = 0;
                        let kb = lv::const_of(b, t.b, &mut kv) && kv == (bits - 1) as u64;
                        let ka = !kb && lv::const_of(b, t.a, &mut kv) && kv == (bits - 1) as u64;
                        if kb || ka {
                            let cv = if kb {
                                t.a
                            } else {
                                t.b
                            };
                            if cv != VNONE && (cv & (VPARAM | VFLAG)) == 0 && def_blk[cv as usize] == k && self.use_cnt[cv as usize] == 1 && !self.skip_inst[cv as usize] {
                                let ct = b.insts[cv as usize];
                                if ct.op == O_CLZ && (ct.aux & CNT_NONZERO) != 0 && ct.ty == t.ty && ct.a != VNONE && ((ct.a & (VPARAM | VFLAG)) != 0 || !self.skip_inst[ct.a as usize] && self.fold_cmp[ct.a as usize] == NONE && !self.fold_cmp_multi[ct.a as usize]) {
                                    self.bsr_src[i as usize] = ct.a;
                                    self.skip_inst[cv as usize] = true;
                                }
                            }
                        }
                    }
                } else if t.op == O_AND && (t.ty == T_I32 || t.ty == T_I64) {
                    let mut kv: u64 = 0;
                    let kb = lv::const_of(b, t.b, &mut kv) && kv == 255;
                    let ka = !kb && lv::const_of(b, t.a, &mut kv) && kv == 255;
                    if kb || ka {
                        let sv = if kb {
                            t.a
                        } else {
                            t.b
                        };
                        if sv != VNONE && (sv & (VPARAM | VFLAG)) == 0 && def_blk[sv as usize] == k && self.use_cnt[sv as usize] == 1 && !self.skip_inst[sv as usize] {
                            let st = b.insts[sv as usize];
                            let mut sh_k: u64 = 0;
                            if (st.op == O_LSHR || st.op == O_ASHR) && lv::const_of(b, st.b, &mut sh_k) && sh_k == 8 && st.a != VNONE && ((st.a & (VPARAM | VFLAG)) != 0 || !self.skip_inst[st.a as usize] && self.fold_cmp[st.a as usize] == NONE && !self.fold_cmp_multi[st.a as usize]) {
                                self.bit_hi8_src[i as usize] = st.a;
                                self.skip_inst[sv as usize] = true;
                            }
                        }
                    }
                } else if t.op == O_ASHR && (t.ty == T_I32 || t.ty == T_I64) && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && def_blk[t.a as usize] == k && self.use_cnt[t.a as usize] == 1 && !self.skip_inst[t.a as usize] {
                    // Fold `ashr(shl(x, k1), k2)` where `bits - k2` is 8/16 (or 32 for i64) and `k1 <= k2`
                    // into `[shr(x, k2 - k1)] + movsx`.
                    let st = b.insts[t.a as usize];
                    let bits = type_bits(t.ty, 8);
                    let mut k1: u64 = 0;
                    let mut k2: u64 = 0;
                    if st.op == O_SHL && st.ty == t.ty && lv::const_of(b, st.b, &mut k1) && lv::const_of(
                        b,
                        t.b,
                        &mut k2,
                    ) {
                        let a1 = k1 & bits as u64 - 1;
                        let a2 = k2 & bits as u64 - 1;
                        let w = bits as u64 - a2;
                        if a1 <= a2 && (w == 8 || w == 16 || bits == 64 && w == 32) {
                            self.skip_inst[t.a as usize] = true;
                        }
                    }
                } else if t.op == O_ADD && (t.ty == T_I32 || t.ty == T_I64) {
                    // Fold `add(x, shl(y, 1|2|3))`, `add(x, mul(y, 2|4|8))`, `add(x, add(y, imm32))`,
                    // and `add(add(x, y), imm32)` -> one 1-cycle `lea` instruction.
                    let abits = type_bits(t.ty, 8);
                    let pair: [Value; 2] = [t.b, t.a];
                    for side in 0..2usize {
                        let sv = pair[side];
                        let ov = pair[1 - side];
                        if sv != VNONE && (sv & (VPARAM | VFLAG)) == 0 && def_blk[sv as usize] == k && self.use_cnt[sv as usize] == 1 && !self.skip_inst[sv as usize] && self.fold_cmp[sv as usize] == NONE && !self.fold_cmp_multi[sv as usize] {
                            let st = b.insts[sv as usize];
                            let mut sh_k: u64 = 0;
                            let ov_ok_reg = ov != VNONE && ((ov & (VPARAM | VFLAG)) != 0 || !self.skip_inst[ov as usize] && self.fold_cmp[ov as usize] == NONE && !self.fold_cmp_multi[ov as usize] && b.insts[ov as usize].op != O_ICONST);
                            if st.op == O_SHL && st.ty == t.ty && lv::const_of(b, st.b, &mut sh_k) && sh_k >= 1 && sh_k <= 3 && st.a != VNONE && ((st.a & (VPARAM | VFLAG)) != 0 || !self.skip_inst[st.a as usize] && self.fold_cmp[st.a as usize] == NONE && !self.fold_cmp_multi[st.a as usize]) && ov_ok_reg {
                                self.add_lea_shl[i as usize] = sv;
                                self.skip_inst[sv as usize] = true;
                                break;
                            }
                            if st.op == O_MUL && st.ty == t.ty && ov_ok_reg {
                                let mut mk: u64 = 0;
                                let mb = lv::const_of(b, st.b, &mut mk) && (mk == 2 || mk == 4 || mk == 8);
                                let ma = !mb && lv::const_of(b, st.a, &mut mk) && (mk == 2 || mk == 4 || mk == 8);
                                if mb || ma {
                                    let mv = ast::pick(mb, st.a, st.b);
                                    if mv != VNONE && ((mv & (VPARAM | VFLAG)) != 0 || !self.skip_inst[mv as usize] && self.fold_cmp[mv as usize] == NONE && !self.fold_cmp_multi[mv as usize] && b.insts[mv as usize].op != O_ICONST) {
                                        self.add_lea_shl[i as usize] = sv;
                                        self.skip_inst[sv as usize] = true;
                                        break;
                                    }
                                }
                            }
                            if st.op == O_ADD && st.ty == t.ty {
                                let mut imm: i32 = 0;
                                if ov_ok_reg {
                                    let ib = imm32_of(b, st.b, abits, &mut imm);
                                    let ia = !ib && imm32_of(b, st.a, abits, &mut imm);
                                    if ib || ia {
                                        let rv = ast::pick(ib, st.a, st.b);
                                        if rv != VNONE && ((rv & (VPARAM | VFLAG)) != 0 || !self.skip_inst[rv as usize] && self.fold_cmp[rv as usize] == NONE && !self.fold_cmp_multi[rv as usize] && b.insts[rv as usize].op != O_ICONST) {
                                            self.add_lea_shl[i as usize] = sv;
                                            self.skip_inst[sv as usize] = true;
                                            break;
                                        }
                                    }
                                } else if imm32_of(b, ov, abits, &mut imm) {
                                    let a_ok = st.a != VNONE && ((st.a & (VPARAM | VFLAG)) != 0 || !self.skip_inst[st.a as usize] && self.fold_cmp[st.a as usize] == NONE && !self.fold_cmp_multi[st.a as usize] && b.insts[st.a as usize].op != O_ICONST);
                                    let b_ok = st.b != VNONE && ((st.b & (VPARAM | VFLAG)) != 0 || !self.skip_inst[st.b as usize] && self.fold_cmp[st.b as usize] == NONE && !self.fold_cmp_multi[st.b as usize] && b.insts[st.b as usize].op != O_ICONST);
                                    if a_ok && b_ok {
                                        self.add_lea_shl[i as usize] = sv;
                                        self.skip_inst[sv as usize] = true;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                } else if t.op == O_VSEL && (cfg.cpu.addsub || cfg.avx) && is_vec(t.ty) && is_float(lane_type(t.ty)) && (type_bytes(
                    t.ty,
                    8,
                ) == 16 || type_bytes(t.ty, 8) == 32) && vec_in_reg(cfg.cpu, t.ty) {
                    // SSE3 / AVX `addsubps`/`addsubpd`: `vsel(even_mask, fsub(x, y), fadd(x, y))`.
                    let mv = t.a;
                    let bv = t.b;
                    let cv = t.c;
                    if mv != VNONE && (mv & (VPARAM | VFLAG)) == 0 && b.insts[mv as usize].op == O_WCONST && bv != VNONE && (bv & (VPARAM | VFLAG)) == 0 && cv != VNONE && (cv & (VPARAM | VFLAG)) == 0 && def_blk[bv as usize] == k && def_blk[cv as usize] == k && !self.skip_inst[bv as usize] && !self.skip_inst[cv as usize] {
                        let mt = b.insts[mv as usize];
                        let nw = mt.b as usize;
                        let is_f64 = lane_type(t.ty) == T_F64;
                        let mut alt = nw >= 2;
                        if alt {
                            if is_f64 {
                                for wi in 0..nw {
                                    let want = ast::pick((wi & 1) == 0, ~0u64, 0u64);
                                    if b.words[mt.a as usize + wi] != want {
                                        alt = false;
                                        break;
                                    }
                                }
                            } else {
                                for wi in 0..nw {
                                    if b.words[mt.a as usize + wi] != 0x00000000FFFFFFFFu64 {
                                        alt = false;
                                        break;
                                    }
                                }
                            }
                        }
                        if alt {
                            let bt = b.insts[bv as usize];
                            let ct = b.insts[cv as usize];
                            if bt.op == O_FSUB && ct.op == O_FADD && bt.ty == t.ty && ct.ty == t.ty && (bt.a == ct.a && bt.b == ct.b || bt.a == ct.b && bt.b == ct.a) {
                                self.addsub_fsub[i as usize] = bv;
                                if self.use_cnt[bv as usize] == 1 {
                                    self.skip_inst[bv as usize] = true;
                                }
                                if self.use_cnt[cv as usize] == 1 {
                                    self.skip_inst[cv as usize] = true;
                                }
                            }
                        }
                    }
                } else if t.op == O_VSEL && cfg.cpu.vector == 64 && type_bytes(t.ty, 8) == 64 {
                    // AVX-512: fold single-use `O_VCMP` into `O_VSEL` -> `vpcmp* k1` + `vpblendm* {k1}`.
                    let mv = t.a;
                    if mv != VNONE && (mv & (VPARAM | VFLAG)) == 0 && def_blk[mv as usize] == k && self.use_cnt[mv as usize] == 1 && !self.skip_inst[mv as usize] && b.insts[mv as usize].op == O_VCMP && b.type_of(
                        b.insts[mv as usize].a,
                    ) == t.ty {
                        self.vsel_kcmp[i as usize] = mv;
                        self.skip_inst[mv as usize] = true;
                    }
                } else if t.op == O_TRUNC && cfg.avx && t.ty == vec_type(T_I8, 16) && b.type_of(t.a) == vec_type(
                    T_I16,
                    16,
                ) {
                    // AVX2 3-shuffle mask narrow: `trunc.v16i8(vunzip.v16i16(bitcast(v8i32_mask), bitcast(v8i32_mask)))`.
                    let uv = t.a;
                    if uv != VNONE && (uv & (VPARAM | VFLAG)) == 0 && def_blk[uv as usize] == k && self.use_cnt[uv as usize] == 1 && !self.skip_inst[uv as usize] {
                        let ut = b.insts[uv as usize];
                        if ut.op == O_VUNZIP && ut.aux == 0 && lane_mask(b, ut.a, lv::MASK_DEPTH) && lane_mask(
                            b,
                            ut.b,
                            lv::MASK_DEPTH,
                        ) {
                            let ma = if (ut.a & (VPARAM | VFLAG)) == 0 && b.insts[ut.a as usize].op == O_BITCAST {
                                b.insts[ut.a as usize].a
                            } else {
                                ut.a
                            };
                            let mb = if (ut.b & (VPARAM | VFLAG)) == 0 && b.insts[ut.b as usize].op == O_BITCAST {
                                b.insts[ut.b as usize].a
                            } else {
                                ut.b
                            };
                            if b.type_of(ma) == vec_type(T_I32, 8) && b.type_of(mb) == vec_type(T_I32, 8) {
                                self.mask_narrow_a[i as usize] = ma;
                                self.mask_narrow_b[i as usize] = mb;
                                self.skip_inst[uv as usize] = true;
                            }
                        }
                    }
                } else if t.op == O_VOP && cfg.cpu.vector == 64 && t.b == 2 && (t.aux & VOP_CODE) as u32 >= core::OP_SIMD + core::SIMD_CMP_EQ as u32 && (t.aux & VOP_CODE) as u32 <= core::OP_SIMD + core::SIMD_CMP_GE as u32 && self.use_cnt[i as usize] > 0 {
                    // AVX-512 `k1` predicate fusion: `vop.cmp` used solely by same-block `load_masked_ptr`/`store_masked_ptr`.
                    let vt0 = b.type_of(b.pool[t.a as usize]);
                    if is_vec(vt0) && (type_bytes(vt0, 8) == 64 || type_bytes(vt0, 8) == 32) {
                        let mut m_uses: u32 = 0;
                        let mut ok = true;
                        for j in i + 1..bk.start + bk.len {
                            let jt = b.insts[j as usize];
                            if jt.op == O_CALL || jt.op == O_CALLIND || jt.op == O_ASM {
                                ok = false;
                                break;
                            }
                            let jcode = (jt.aux & VOP_CODE) as u32;
                            if jt.op == O_VOP && (jcode == core::OP_SIMD + core::SIMD_LOAD_MASKED_PTR as u32 || jcode == core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32) && jt.b >= 3 && b.pool[jt.a as usize + 1] == i {
                                m_uses += 1;
                            }
                        }
                        if ok && m_uses == self.use_cnt[i as usize] {
                            self.k1_pred[i as usize] = true;
                            self.skip_inst[i as usize] = true;
                        }
                    }
                }
            }
        }
        // Pass 4: single-use non-volatile scalar & vector O_LOAD folding into same-block consumers.
        for q in 0..cr.lv.order.len() {
            let bk = b.blocks[cr.lv.order[q] as usize];
            for l in bk.start..bk.start + bk.len {
                let lt = b.insts[l as usize];
                if lt.op != O_LOAD || (lt.aux & MEM_VOLATILE) != 0 || self.skip_inst[l as usize] || self.res_relayed_load[l as usize] || self.res_sroa_load_slot[l as usize] != NONE || lt.ty == T_I128 {
                    continue;
                }
                let ucnt = self.use_cnt[l as usize];
                if is_vec(lt.ty) {
                    let vnb = type_bytes(lt.ty, 8);
                    // Legacy SSE2/SSE4.1 memory-operand vector ALU/CMP requires 16-byte alignment (`#GP` on unaligned).
                    if ucnt != 1 || vnb < 16 || !vec_in_reg(cfg.cpu, lt.ty) || !cfg.avx && (lt.aux & 15) < 4 {
                        continue;
                    }
                    let lim = (l + 1 + LDOP_WIN).min(bk.start + bk.len);
                    for u in l + 1..lim {
                        let ut = b.insts[u as usize];
                        if !self.skip_inst[u as usize] {
                            let vop = ut.op;
                            let is_vbin = ut.ty == lt.ty && (vop == O_ADD || vop == O_SUB || vop == O_AND || vop == O_OR || vop == O_XOR || vop == O_FADD || vop == O_FSUB || vop == O_FMUL || vop == O_FDIV || vop == O_MUL && (type_bytes(
                                lane_type(lt.ty),
                                8,
                            ) == 2 || type_bytes(lane_type(lt.ty), 8) == 4 && (cfg.avx || cfg.cpu.sse41))) && xsimd::vec_bin_reg_of(
                                cfg.cpu,
                                b,
                                ut,
                            );
                            let comm = vop == O_ADD || vop == O_MUL || vop == O_AND || vop == O_OR || vop == O_XOR || vop == O_FADD || vop == O_FMUL;
                            let vbin_ok = is_vbin && (ut.b == l && ut.a != l || comm && ut.a == l && ut.b != l);
                            let vcmp_ok = vop == O_VCMP && b.type_of(ut.a) == lt.ty && is_float(lane_type(lt.ty)) && vnb <= 32 && (ut.b == l && ut.a != l && (ut.aux == C_OEQ || ut.aux == C_ONE || ut.aux == C_OLT || ut.aux == C_OLE || cfg.avx) || ut.a == l && ut.b != l && (ut.aux == C_OEQ || ut.aux == C_ONE || ut.aux == C_OGT || ut.aux == C_OGE || cfg.avx));
                            if vbin_ok || vcmp_ok {
                                let other = if ut.b == l {
                                    ut.a
                                } else {
                                    ut.b
                                };
                                if (other & (VPARAM | VFLAG)) != 0 || other == VNONE || self.fold_load[other as usize] == NONE {
                                    self.fold_load[l as usize] = u;
                                }
                                break;
                            }
                        }
                        if writes_memory(ut) {
                            break;
                        }
                    }
                    continue;
                }
                if ucnt != 1 && !(ucnt == 2 && lt.ty == T_I64) {
                    continue;
                }
                let mut tls_s: u32 = 0;
                let mut tls_o: i32 = 0;
                if !is_float(lt.ty) && Isel::is_local_tls_addr(
                    b,
                    cr.p(),
                    cfg,
                    lt.a,
                    lt.c as i32,
                    &mut tls_s,
                    &mut tls_o,
                ) {
                    continue;
                }
                let lsz = type_bytes(lt.ty, 8);
                let lfp = is_float(lt.ty);
                let lim = (l + 1 + LDOP_WIN).min(bk.start + bk.len);
                let mut found: u32 = NONE;
                for u in l + 1..lim {
                    let ut = b.insts[u as usize];
                    // Twin 64-bit `mul` + `mulhu`/`mulhs` (or single-use `mulhu`/`mulhs`) memory operand (`mul qword ptr [mem]`).
                    if !lfp && lsz == 8 && (ut.op == O_MUL || ut.op == O_MULHU || ut.op == O_MULHS) && ut.ty == T_I64 && !self.skip_inst[u as usize] && !self.twin_second[u as usize] && (ut.a == l && ut.b != l || ut.b == l && ut.a != l) {
                        let is_twin = self.twin_mul[u as usize] != NONE;
                        if ucnt == 2 && is_twin || ucnt == 1 && !is_twin && (ut.op == O_MULHU || ut.op == O_MULHS) {
                            let other = if ut.a == l {
                                ut.b
                            } else {
                                ut.a
                            };
                            if (other & (VPARAM | VFLAG)) != 0 || other == VNONE || self.fold_load[other as usize] == NONE {
                                found = u;
                                break;
                            }
                        }
                    }
                    if ucnt == 2 {
                        if writes_memory(ut) {
                            break;
                        }
                        continue;
                    }
                    // Fold load into a `CARRY_PART` sum `h` of a `CARRY_ADC`/`CARRY_ADCS` chain link (`adc/sbb r, [mem]`).
                    if !lfp && has_carry && cr.lv.carry[u as usize] == lv::CARRY_PART && (ut.op == O_ADD || ut.op == O_ADDO || ut.op == O_SUB || ut.op == O_SUBO) && inst_can_fold_load(
                        b,
                        ut,
                        l,
                        lsz,
                        false,
                        &self.fold_load,
                    ) {
                        let mut c_u = NONE;
                        let clim = (u + 1 + LDOP_WIN).min(bk.start + bk.len);
                        for cu in u + 1..clim {
                            if cr.lv.carry[cu as usize] == lv::CARRY_ADC || cr.lv.carry[cu as usize] == lv::CARRY_ADCS {
                                let ct2 = b.insts[cu as usize];
                                if ct2.a == u || ct2.b == u {
                                    c_u = cu;
                                    break;
                                }
                            }
                        }
                        if c_u != NONE {
                            let mut safe = true;
                            for w in u + 1..c_u {
                                if writes_memory(b.insts[w as usize]) {
                                    safe = false;
                                    break;
                                }
                            }
                            if safe {
                                found = u;
                            }
                        }
                        break;
                    }
                    // Fold 4B/8B scalar load directly into `vinsert.0(wconst 0, load)` -> single `movss`/`movq xmm, [mem]`.
                    if (lsz == 4 || lsz == 8) && !self.skip_inst[u as usize] && ut.op == O_VINSERT && ut.aux == 0 && ut.b == l && type_bytes(
                        ut.ty,
                        8,
                    ) <= 16 && vec_in_reg(cfg.cpu, ut.ty) && zero_vec(b, ut.a) {
                        found = u;
                        break;
                    }
                    // Fold 4B/8B float load directly into `splat.v8f32`/`v4f64`/`v16f32`/`v8f64` -> `vbroadcastss/sd [mem]`
                    // or AVX-512 `{1to16}`/`{1to8}` broadcast-folded float binary op.
                    if lfp && (lsz == 4 || lsz == 8) && !self.skip_inst[u as usize] && ut.op == O_SPLAT && ut.a == l && vec_in_reg(
                        cfg.cpu,
                        ut.ty,
                    ) && (type_bytes(ut.ty, 8) == 32 || type_bytes(ut.ty, 8) == 64) {
                        if type_bytes(ut.ty, 8) == 64 && self.use_cnt[u as usize] == 1 {
                            let blim = (u + 1 + LDOP_WIN).min(bk.start + bk.len);
                            let mut bf = NONE;
                            for bu in u + 1..blim {
                                let bt = b.insts[bu as usize];
                                if !self.skip_inst[bu as usize] && bt.ty == ut.ty && (bt.op == O_FADD || bt.op == O_FSUB || bt.op == O_FMUL || bt.op == O_FDIV) {
                                    let comm = bt.op == O_FADD || bt.op == O_FMUL;
                                    if bt.b == u && bt.a != u || comm && bt.a == u && bt.b != u {
                                        let other = if bt.b == u {
                                            bt.a
                                        } else {
                                            bt.b
                                        };
                                        if (other & (VPARAM | VFLAG)) == 0 && other != VNONE && self.fold_load[other as usize] == bu {
                                            self.fold_load[other as usize] = NONE;
                                        }
                                        if (other & (VPARAM | VFLAG)) != 0 || other == VNONE || self.fold_load[other as usize] == NONE {
                                            bf = bu;
                                        }
                                    }
                                    break;
                                }
                                if writes_memory(bt) {
                                    break;
                                }
                            }
                            if bf != NONE {
                                self.bcst_load[bf as usize] = l;
                                self.bcst_splat[bf as usize] = u;
                                self.skip_inst[u as usize] = true;
                                found = bf;
                                break;
                            }
                        }
                        found = u;
                        break;
                    }
                    let sel_ovf = ut.op == O_SELECT && (ut.a & VFLAG) != 0 && self.fold_ovf[(ut.a & ~VFLAG) as usize] == u;
                    let carry_adc = has_carry && (cr.lv.carry[u as usize] == lv::CARRY_ADC || cr.lv.carry[u as usize] == lv::CARRY_ADCS);
                    let has_skipped_op = (ut.op == O_AND || ut.op == O_XOR) && ((ut.a & (VPARAM | VFLAG)) == 0 && ut.a != VNONE && self.skip_inst[ut.a as usize] || (ut.b & (VPARAM | VFLAG)) == 0 && ut.b != VNONE && self.skip_inst[ut.b as usize]);
                    if !self.skip_inst[u as usize] && !sel_ovf && !carry_adc && !has_skipped_op && self.add_lea_shl[u as usize] == NONE && self.twin_mul[u as usize] == NONE && !self.twin_second[u as usize] && self.bsr_src[u as usize] == VNONE && self.bit_hi8_src[u as usize] == VNONE && inst_can_fold_load(
                        b,
                        ut,
                        l,
                        lsz,
                        lfp,
                        &self.fold_load,
                    ) && !(ut.op == O_BR && edge_uses_val(b, ut, l)) {
                        // If `u` is a fused cmp, also verify it is same-block AND no memory write between `u` and its consumer!
                        let eff_u = if self.fold_cmp[u as usize] != NONE {
                            self.fold_cmp[u as usize]
                        } else {
                            u
                        };
                        let mut safe = eff_u != FOLD_CMP_CROSS && (eff_u == u || def_blk[eff_u as usize] == cr.lv.order[q]);
                        if safe {
                            for w in u + 1..eff_u {
                                if writes_memory(b.insts[w as usize]) {
                                    safe = false;
                                    break;
                                }
                            }
                        }
                        if safe {
                            found = u;
                        }
                        break;
                    }
                    if writes_memory(ut) {
                        break;
                    }
                }
                if found != NONE {
                    self.fold_load[l as usize] = found;
                }
            }
        }
        // Pass 4b: conditional increment on zero test: `select(icmp.{ne,eq}(x, 0), a + 1, a)` -> `cmp x, 1; sbb/adc a, -1/0`.
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_SELECT || is_xmm_ty(t.ty) || t.ty == T_I128 || type_bits(t.ty, 8) < 32 {
                    continue;
                }
                let cv = t.a;
                if cv == VNONE || (cv & (VPARAM | VFLAG)) != 0 || self.fold_cmp[cv as usize] != i {
                    continue;
                }
                let ct = b.insts[cv as usize];
                if ct.op != O_ICMP || ct.aux != C_NE && ct.aux != C_EQ {
                    continue;
                }
                let cty = b.type_of(ct.a);
                if cty == T_I128 || is_vec(cty) {
                    continue;
                }
                let mut zc: u64 = 0;
                let zb = lv::const_of(b, ct.b, &mut zc) && zc == 0;
                let za = !zb && lv::const_of(b, ct.a, &mut zc) && zc == 0;
                if !zb && !za {
                    continue;
                }
                let xv = if zb {
                    ct.a
                } else {
                    ct.b
                };
                if (xv & (VPARAM | VFLAG)) == 0 && xv != VNONE && self.skip_inst[xv as usize] {
                    continue;
                }
                // Check if `t.b == O_ADD(t.c, 1)` or `t.c == O_ADD(t.b, 1)` (single-use same-block, no folded load).
                let mut add_i = NONE;
                for side in 0..2usize {
                    let cand = if side == 0 {
                        t.b
                    } else {
                        t.c
                    };
                    let base = if side == 0 {
                        t.c
                    } else {
                        t.b
                    };
                    if cand != VNONE && (cand & (VPARAM | VFLAG)) == 0 && def_blk[cand as usize] == k && self.use_cnt[cand as usize] == 1 && !self.skip_inst[cand as usize] && self.fold_load[cand as usize] == NONE {
                        let at = b.insts[cand as usize];
                        let mut k1: u64 = 0;
                        let ok = at.op == O_ADD && at.ty == t.ty && (at.a == base && lv::const_of(b, at.b, &mut k1) && k1 == 1 || at.b == base && lv::const_of(
                            b,
                            at.a,
                            &mut k1,
                        ) && k1 == 1);
                        if ok && ((at.a & (VPARAM | VFLAG)) != 0 || self.fold_load[at.a as usize] != cand) && ((at.b & (VPARAM | VFLAG)) != 0 || self.fold_load[at.b as usize] != cand) {
                            add_i = cand;
                            break;
                        }
                    }
                }
                if add_i != NONE {
                    self.sel_cinc_add[i as usize] = add_i;
                    self.skip_inst[add_i as usize] = true;
                }
            }
        }
    }

    // Emit comparison for O_ICMP `ci` and return x64 condition code `CC_*`.
    fn emit_icmp(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, ci: u32) u32 {
        let b = cr.b();
        let t = b.insts[ci as usize];
        if cr.lv.carry.len() == b.insts.len() && cr.lv.carry[ci as usize] == lv::CARRY_JOIN {
            let (_, eq) = lv::join_link(b, ci);
            return ast::pick(eq, x::CC_AE, x::CC_B);
        }
        if self.ptest_src[ci as usize] != VNONE {
            let vx = self.ptest_src[ci as usize];
            let vty = b.type_of(vx);
            let ms = m::MirSimd {
                kind: m::MS_PTEST,
                ty: T_NONE,
                src_ty: vty,
                src_ty2: T_NONE,
                aux: 0,
                clob: 0,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(vty, 8) as u8,
                m::NO_REG,
                self.use_vreg(vx),
                m::NO_REG,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_WFLAGS,
            );
            return ast::pick(t.aux == C_EQ, x::CC_E, x::CC_NE);
        }
        if b.type_of(t.a) == T_I128 {
            let c = t.aux;
            if c == C_EQ || c == C_NE {
                let mut klo: u64 = 0;
                let mut khi: u64 = 0;
                if i128_wconst_words(b, t.b, &mut klo, &mut khi) && klo == 0 && khi == 0 {
                    let t0 = mf.new_vreg(false);
                    let mut o0 = m::minit(m::MI_ALU_RR, 8);
                    o0.sub = x::OR as u8;
                    o0.dst = t0;
                    o0.src0 = self.use_vreg(t.a);
                    o0.src1 = self.use_vreg_hi(t.a);
                    o0.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(o0);
                    return ast::pick(c == C_EQ, x::CC_E, x::CC_NE);
                }
                if i128_wconst_words(b, t.a, &mut klo, &mut khi) && klo == 0 && khi == 0 {
                    let t0 = mf.new_vreg(false);
                    let mut o0 = m::minit(m::MI_ALU_RR, 8);
                    o0.sub = x::OR as u8;
                    o0.dst = t0;
                    o0.src0 = self.use_vreg(t.b);
                    o0.src1 = self.use_vreg_hi(t.b);
                    o0.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(o0);
                    return ast::pick(c == C_EQ, x::CC_E, x::CC_NE);
                }
                let t0 = mf.new_vreg(false);
                let mut x0 = m::minit(m::MI_ALU_RR, 8);
                x0.sub = x::XOR as u8;
                x0.dst = t0;
                x0.src0 = self.use_vreg(t.a);
                x0.src1 = self.use_vreg(t.b);
                x0.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(x0);
                let t1 = mf.new_vreg(false);
                let mut x1 = m::minit(m::MI_ALU_RR, 8);
                x1.sub = x::XOR as u8;
                x1.dst = t1;
                x1.src0 = self.use_vreg_hi(t.a);
                x1.src1 = self.use_vreg_hi(t.b);
                x1.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(x1);
                let t2 = mf.new_vreg(false);
                let mut o1 = m::minit(m::MI_ALU_RR, 8);
                o1.sub = x::OR as u8;
                o1.dst = t2;
                o1.src0 = t0;
                o1.src1 = t1;
                o1.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(o1);
                return ast::pick(c == C_EQ, x::CC_E, x::CC_NE);
            }
            let swap = c == C_SGT || c == C_SLE || c == C_UGT || c == C_ULE;
            let (va, vb) = if swap {
                (t.b, t.a)
            } else {
                (t.a, t.b)
            };
            let lo0 = self.use_vreg(va);
            let hi0 = self.use_vreg_hi(va);
            let mut klo: u64 = 0;
            let mut khi: u64 = 0;
            let tmp = mf.new_vreg(false);
            if i128_wconst_words(b, vb, &mut klo, &mut khi) && klo == ((klo as i32) as i64) as u64 && khi == ((khi as i32) as i64) as u64 {
                let mut cmp = m::minit(m::MI_CMP_RI, 8);
                cmp.src0 = lo0;
                cmp.imm_idx = mf.push_imm(klo as i32);
                cmp.disp = klo as i32;
                cmp.fl |= m::MIF_WFLAGS;
                self.emit(cmp);
                let mut sbb = m::minit(m::MI_ALU_RI, 8);
                sbb.sub = x::SBB as u8;
                sbb.dst = tmp;
                sbb.src0 = hi0;
                sbb.imm_idx = mf.push_imm(khi as i32);
                sbb.disp = khi as i32;
                sbb.fl |= m::MIF_TIED | m::MIF_WFLAGS | m::MIF_RFLAGS;
                self.emit(sbb);
            } else {
                let lo1 = self.use_vreg(vb);
                let hi1 = self.use_vreg_hi(vb);
                let mut cmp = m::minit(m::MI_CMP_RR, 8);
                cmp.src0 = lo0;
                cmp.src1 = lo1;
                cmp.fl |= m::MIF_WFLAGS;
                self.emit(cmp);
                let mut sbb = m::minit(m::MI_ALU_RR, 8);
                sbb.sub = x::SBB as u8;
                sbb.dst = tmp;
                sbb.src0 = hi0;
                sbb.src1 = hi1;
                sbb.fl |= m::MIF_TIED | m::MIF_WFLAGS | m::MIF_RFLAGS;
                self.emit(sbb);
            }
            return if c == C_SLT || c == C_SGT {
                x::CC_L
            } else if c == C_SGE || c == C_SLE {
                x::CC_GE
            } else if c == C_ULT || c == C_UGT {
                x::CC_B
            } else {
                x::CC_AE
            };
        }
        let bits = type_bits(b.type_of(t.a), 8);
        let sz = (bits / 8) as u8;
        // Reuse immediately preceding `O_SUB(a, b)` flags when operands and type match (`absd`, `satsub`).
        if self.last_sub_a != VNONE && b.type_of(t.a) == self.last_sub_ty && ((t.b & (VPARAM | VFLAG)) != 0 || t.b == VNONE || self.fold_load[t.b as usize] != ci) && ((t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE || self.fold_load[t.a as usize] != ci) {
            if t.a == self.last_sub_a && t.b == self.last_sub_b {
                return icond(t.aux);
            }
            if t.a == self.last_sub_b && t.b == self.last_sub_a {
                return icond(mirror(t.aux));
            }
        }
        // Folded load operand?
        if (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.fold_load[t.b as usize] == ci {
            let lt = b.insts[t.b as usize];
            let mem = self.resolve_addr(cr, mf, lt.a, lt.c as i32);
            let mut imm: i32 = 0;
            if imm32_of(b, t.a, bits, &mut imm) {
                let mut cmp = m::minit(m::MI_CMP_RM, sz);
                cmp.src0 = m::NO_REG;
                cmp.imm_idx = mf.push_imm(imm);
                cmp.base = mem.base;
                cmp.idx = mem.idx;
                cmp.scale = mem.scale;
                cmp.disp = mem.disp;
                cmp.fl |= m::MIF_WFLAGS;
                self.emit(cmp);
                return icond(mirror(t.aux));
            }
            let mut cmp = m::minit(m::MI_CMP_RM, sz);
            cmp.src0 = self.use_vreg(t.a);
            cmp.base = mem.base;
            cmp.idx = mem.idx;
            cmp.scale = mem.scale;
            cmp.disp = mem.disp;
            cmp.fl |= m::MIF_WFLAGS;
            self.emit(cmp);
            return icond(t.aux);
        }
        if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.fold_load[t.a as usize] == ci {
            let lt = b.insts[t.a as usize];
            let mem = self.resolve_addr(cr, mf, lt.a, lt.c as i32);
            let mut imm: i32 = 0;
            if imm32_of(b, t.b, bits, &mut imm) {
                let mut cmp = m::minit(m::MI_CMP_RM, sz);
                cmp.src0 = m::NO_REG;
                cmp.imm_idx = mf.push_imm(imm);
                cmp.base = mem.base;
                cmp.idx = mem.idx;
                cmp.scale = mem.scale;
                cmp.disp = mem.disp;
                cmp.fl |= m::MIF_WFLAGS;
                self.emit(cmp);
                return icond(t.aux);
            }
            let mut cmp = m::minit(m::MI_CMP_RM, sz);
            cmp.src0 = self.use_vreg(t.b);
            cmp.base = mem.base;
            cmp.idx = mem.idx;
            cmp.scale = mem.scale;
            cmp.disp = mem.disp;
            cmp.fl |= m::MIF_WFLAGS;
            self.emit(cmp);
            return icond(mirror(t.aux));
        }
        // Immediate operand on RHS (or LHS mirrored).
        let mut imm: i32 = 0;
        let ib = imm32_of(b, t.b, bits, &mut imm);
        let ia = !ib && imm32_of(b, t.a, bits, &mut imm);
        if ib || ia {
            let reg_v = if ib {
                t.a
            } else {
                t.b
            };
            let cond = if ib {
                t.aux
            } else {
                mirror(t.aux)
            };
            if imm == 0 && (cond == C_EQ || cond == C_NE) && (reg_v & (VPARAM | VFLAG)) == 0 && reg_v != VNONE && self.skip_inst[reg_v as usize] && b.insts[reg_v as usize].op == O_AND {
                let at = b.insts[reg_v as usize];
                // Sub-folded bit test: `(word >> bit) & 1` or `word & (1 << bit)` -> `MI_BT_RR`/`MI_BT_RI`.
                if bits == 32 || bits == 64 {
                    let mut bt_word = VNONE;
                    let mut bt_sv = VNONE;
                    let mut c1: u64 = 0;
                    if lv::const_of(b, at.b, &mut c1) && c1 == 1u64 && (at.a & (VPARAM | VFLAG)) == 0 && at.a != VNONE && self.skip_inst[at.a as usize] {
                        let st = b.insts[at.a as usize];
                        if st.op == O_LSHR || st.op == O_ASHR {
                            bt_word = st.a;
                            bt_sv = at.a;
                        }
                    } else if lv::const_of(b, at.a, &mut c1) && c1 == 1u64 && (at.b & (VPARAM | VFLAG)) == 0 && at.b != VNONE && self.skip_inst[at.b as usize] {
                        let st = b.insts[at.b as usize];
                        if st.op == O_LSHR || st.op == O_ASHR {
                            bt_word = st.a;
                            bt_sv = at.b;
                        }
                    } else if (at.b & (VPARAM | VFLAG)) == 0 && at.b != VNONE && self.skip_inst[at.b as usize] && b.insts[at.b as usize].op == O_SHL {
                        bt_word = at.a;
                        bt_sv = at.b;
                    } else if (at.a & (VPARAM | VFLAG)) == 0 && at.a != VNONE && self.skip_inst[at.a as usize] && b.insts[at.a as usize].op == O_SHL {
                        bt_word = at.b;
                        bt_sv = at.a;
                    }
                    if bt_sv != VNONE {
                        let st = b.insts[bt_sv as usize];
                        let mut sh_c: u64 = 0;
                        if lv::const_of(b, st.b, &mut sh_c) {
                            if sh_c < 8 {
                                let msk = (1u32 << sh_c as u32) as i32;
                                let mut tst = m::minit(m::MI_TEST_RI, sz);
                                tst.src0 = self.use_vreg(bt_word);
                                tst.imm_idx = mf.push_imm(msk);
                                tst.disp = msk;
                                tst.fl |= m::MIF_WFLAGS;
                                self.emit(tst);
                                return icond(cond);
                            }
                            let mut bt = m::minit(m::MI_BT_RI, sz);
                            bt.src0 = self.use_vreg(bt_word);
                            bt.imm_idx = mf.push_imm(sh_c as i32);
                            bt.disp = sh_c as i32;
                            bt.fl |= m::MIF_WFLAGS;
                            self.emit(bt);
                            return ast::pick(cond == C_EQ, x::CC_AE, x::CC_B);
                        }
                        let mask_k = (bits - 1) as u64;
                        let mut cur = st.b;
                        for _step in 0..3 {
                            if cur == VNONE || (cur & (VPARAM | VFLAG)) != 0 || !self.skip_inst[cur as usize] {
                                break;
                            }
                            let ct2 = b.insts[cur as usize];
                            let mut mk: u64 = 0;
                            if ct2.op == O_AND && lv::const_of(b, ct2.b, &mut mk) && mk == mask_k {
                                cur = ct2.a;
                            } else if ct2.op == O_AND && lv::const_of(b, ct2.a, &mut mk) && mk == mask_k {
                                cur = ct2.b;
                            } else if ct2.op == O_ZEXT && type_bits(b.type_of(ct2.a), 8) >= 32 {
                                cur = ct2.a;
                            } else {
                                break;
                            }
                        }
                        let mut bt = m::minit(m::MI_BT_RR, sz);
                        bt.src0 = self.use_vreg(bt_word);
                        bt.src1 = self.use_vreg(cur);
                        bt.fl |= m::MIF_WFLAGS;
                        self.emit(bt);
                        return ast::pick(cond == C_EQ, x::CC_AE, x::CC_B);
                    }
                }
                let mut mask: i32 = 0;
                let mb = imm32_of(b, at.b, bits, &mut mask);
                let ma = !mb && imm32_of(b, at.a, bits, &mut mask);
                if mb || ma {
                    let av = if mb {
                        at.a
                    } else {
                        at.b
                    };
                    let mut tst = m::minit(m::MI_TEST_RI, sz);
                    tst.src0 = self.use_vreg(av);
                    tst.imm_idx = mf.push_imm(mask);
                    tst.disp = mask;
                    tst.fl |= m::MIF_WFLAGS;
                    self.emit(tst);
                    return icond(cond);
                }
                let mut tst = m::minit(m::MI_TEST_RR, sz);
                tst.src0 = self.use_vreg(at.a);
                tst.src1 = self.use_vreg(at.b);
                tst.fl |= m::MIF_WFLAGS;
                self.emit(tst);
                return icond(cond);
            }
            let rv = self.use_vreg(reg_v);
            if imm == 0 && (cond == C_EQ || cond == C_NE || cond == C_SLT || cond == C_SGE) {
                let mut tst = m::minit(m::MI_TEST_RR, sz);
                tst.src0 = rv;
                tst.src1 = rv;
                tst.fl |= m::MIF_WFLAGS;
                self.emit(tst);
                return icond(cond);
            }
            let mut cmp = m::minit(m::MI_CMP_RI, sz);
            cmp.src0 = rv;
            cmp.imm_idx = mf.push_imm(imm);
            cmp.disp = imm;
            cmp.fl |= m::MIF_WFLAGS;
            self.emit(cmp);
            return icond(cond);
        }
        let mut cmp = m::minit(m::MI_CMP_RR, sz);
        cmp.src0 = self.use_vreg(t.a);
        cmp.src1 = self.use_vreg(t.b);
        cmp.fl |= m::MIF_WFLAGS;
        self.emit(cmp);
        return icond(t.aux);
    }

    // Emit comparison for O_FCMP `ci`; returns `(cc1, cc2, and2)` where `cc2 == NONE` for single-CC.
    fn emit_fcmp(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, ci: u32) (u32, u32, bool) {
        let b = cr.b();
        let t = b.insts[ci as usize];
        let sz = type_bytes(b.type_of(t.a), 8) as u8;
        let c = t.aux;
        let swap = c == C_OLT || c == C_OLE;
        let (pa, pb) = if swap {
            (t.b, t.a)
        } else {
            (t.a, t.b)
        };
        if (pb & (VPARAM | VFLAG)) == 0 && pb != VNONE && self.fold_load[pb as usize] == ci {
            let lt = b.insts[pb as usize];
            let mem = self.resolve_addr(cr, mf, lt.a, lt.c as i32);
            let mut cmp = m::minit(m::MI_FP_CMP_RM, sz);
            cmp.src0 = self.use_vreg(pa);
            cmp.base = mem.base;
            cmp.idx = mem.idx;
            cmp.scale = mem.scale;
            cmp.disp = mem.disp;
            cmp.fl |= m::MIF_FP | m::MIF_WFLAGS;
            self.emit(cmp);
        } else {
            let mut cmp = m::minit(m::MI_FP_CMP_RR, sz);
            cmp.src0 = self.use_vreg(pa);
            cmp.src1 = self.use_vreg(pb);
            cmp.fl |= m::MIF_FP | m::MIF_WFLAGS;
            self.emit(cmp);
        }
        return switch c {
            ir::C_OEQ => (x::CC_E, x::CC_NP, true),
            ir::C_UNE => (x::CC_NE, x::CC_P, false),
            ir::C_OGT | ir::C_OLT => (x::CC_A, NONE, false),
            ir::C_OGE | ir::C_OLE => (x::CC_AE, NONE, false),
            ir::C_UNO => (x::CC_P, NONE, false),
            ir::C_ONE => (x::CC_NE, NONE, false),
            _ => (x::CC_E, NONE, false),
        };
    }

    // Emit bit test (`MI_BT_RR`/`MI_BT_RI`/`MI_TEST_RI`) for a folded `trunc(lshr(word, bit))` leaf.
    // When `cmp_v != VNONE`, narrows 64-bit `btq` to 32-bit `btl` if `word` fits in `u32` and `cmp_v`
    // bounds the bit index below 32. Returns `x::CC_B` (`CF == 1`).
    fn emit_bt_leaf(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, leaf_v: Value, cmp_v: Value) u32 {
        let b = cr.b();
        let (_, _, sh_v) = unpack_bt_nodes(b, leaf_v, cmp_v != VNONE);
        let st = b.insts[sh_v as usize];
        let bits = type_bits(st.ty, 8);
        let mut sz: u8 = ast::pick(bits == 64, 8u8, 4u8);
        let mut word_c: u64 = 0;
        let word_is_const = lv::const_of(b, st.a, &mut word_c);
        // Unwrap skipped shift-count masks and extensions to reach the live bit-index operand.
        let mut bit_v = st.b;
        for _step in 0..4 {
            if bit_v == VNONE || (bit_v & (VPARAM | VFLAG)) != 0 || !self.skip_inst[bit_v as usize] {
                break;
            }
            let ct = b.insts[bit_v as usize];
            if ct.op == O_ZEXT || ct.op == O_TRUNC {
                bit_v = ct.a;
            } else if ct.op == O_AND {
                let mut mk: u64 = 0;
                if lv::const_of(b, ct.b, &mut mk) {
                    bit_v = ct.a;
                } else if lv::const_of(b, ct.a, &mut mk) {
                    bit_v = ct.b;
                } else {
                    break;
                }
            } else {
                break;
            }
        }
        // Narrow 64-bit `btq` to 32-bit `btl` when mask fits in 32 bits and `cmp_v` proves `bit < 32`.
        if sz == 8 && word_is_const && word_c >> 32 == 0 && cmp_v != VNONE {
            let ct = b.insts[cmp_v as usize];
            if ct.op == O_ICMP && (ct.aux == C_ULE || ct.aux == C_ULT) {
                let mut kc: u64 = 0;
                if lv::const_of(b, ct.b, &mut kc) {
                    let lim_ok = if ct.aux == C_ULE {
                        kc < 32
                    } else {
                        kc <= 32
                    };
                    if lim_ok {
                        // Match `ct.a` against `bit_v` or the un-extended source of `bit_v`.
                        let mut same_x = ct.a == bit_v;
                        if !same_x && bit_v != VNONE && (bit_v & (VPARAM | VFLAG)) == 0 && b.insts[bit_v as usize].op == O_ZEXT {
                            same_x = ct.a == b.insts[bit_v as usize].a;
                        }
                        if same_x {
                            sz = 4;
                        }
                    }
                }
            }
        }
        let word_r = if (st.a & (VPARAM | VFLAG)) == 0 && st.a != VNONE && self.skip_inst[st.a as usize] && word_is_const {
            let vr = mf.new_vreg(false);
            self.emit_movi(mf, vr, word_c as i64, sz, true);
            vr
        } else {
            self.use_vreg(st.a)
        };
        let mut sh_c: u64 = 0;
        if lv::const_of(b, st.b, &mut sh_c) {
            if sh_c < 8 {
                let msk = (1u32 << sh_c as u32) as i32;
                let mut tst = m::minit(m::MI_TEST_RI, sz);
                tst.src0 = word_r;
                tst.imm_idx = mf.push_imm(msk);
                tst.disp = msk;
                tst.fl |= m::MIF_WFLAGS;
                self.emit(tst);
                return x::CC_NE;
            }
            let mut bt = m::minit(m::MI_BT_RI, sz);
            bt.src0 = word_r;
            bt.imm_idx = mf.push_imm(sh_c as i32);
            bt.disp = sh_c as i32;
            bt.fl |= m::MIF_WFLAGS;
            self.emit(bt);
            return x::CC_B;
        }
        let mut bt = m::minit(m::MI_BT_RR, sz);
        bt.src0 = word_r;
        bt.src1 = self.use_vreg(bit_v);
        bt.fl |= m::MIF_WFLAGS;
        self.emit(bt);
        return x::CC_B;
    }

    // Emit condition test for O_BR / O_SELECT consumer `u` on condition value `cond`; returns `CC_*`.
    fn emit_cond(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, u: u32, cond: Value) u32 {
        if (cond & VFLAG) != 0 {
            let ov = cond & ~VFLAG;
            if self.pend_ovf_inst == ov && self.fold_ovf[ov as usize] == u {
                let cc = self.pend_ovf_cc;
                self.pend_ovf_inst = NONE;
                return cc;
            }
        }
        if (cond & (VPARAM | VFLAG)) == 0 && cond != VNONE && self.live_cmp == cond {
            return self.live_cmp_cc;
        }
        if (cond & (VPARAM | VFLAG)) == 0 && cond != VNONE && (self.fold_cmp[cond as usize] == u || self.fold_cmp[cond as usize] == FOLD_CMP_CROSS) {
            let ct = cr.b().insts[cond as usize];
            if ct.op == O_ICMP {
                return self.emit_icmp(cr, mf, cond);
            }
            let (cc1, _, _) = self.emit_fcmp(cr, mf, cond);
            return cc1;
        }
        if (cond & (VPARAM | VFLAG)) == 0 && cond != VNONE && self.fold_load[cond as usize] == u {
            let lt = cr.b().insts[cond as usize];
            let mem = self.resolve_addr(cr, mf, lt.a, lt.c as i32);
            let mut cmp = m::minit(m::MI_CMP_RM, 1);
            cmp.src0 = m::NO_REG;
            cmp.imm_idx = mf.push_imm(0);
            cmp.base = mem.base;
            cmp.idx = mem.idx;
            cmp.scale = mem.scale;
            cmp.disp = mem.disp;
            cmp.fl |= m::MIF_WFLAGS;
            self.emit(cmp);
            return x::CC_NE;
        }
        if (cond & (VPARAM | VFLAG)) == 0 && cond != VNONE && self.skip_inst[cond as usize] {
            let b = cr.b();
            let cop = b.insts[cond as usize].op;
            if cop == O_AND || cop == O_TRUNC {
                let (_, _, bt_sh) = unpack_bt_nodes(b, cond, false);
                if bt_sh != VNONE && self.skip_inst[bt_sh as usize] {
                    return self.emit_bt_leaf(cr, mf, cond, VNONE);
                }
            }
            if cop == O_AND {
                let at = b.insts[cond as usize];
                let mut mask: i32 = 0;
                let mb = imm32_of(b, at.b, 8, &mut mask);
                let ma = !mb && imm32_of(b, at.a, 8, &mut mask);
                if mb || ma {
                    let av = if mb {
                        at.a
                    } else {
                        at.b
                    };
                    let mut tst = m::minit(m::MI_TEST_RI, 1);
                    tst.src0 = self.use_vreg(av);
                    tst.imm_idx = mf.push_imm(mask);
                    tst.disp = mask;
                    tst.fl |= m::MIF_WFLAGS;
                    self.emit(tst);
                    return x::CC_NE;
                }
                let mut tst = m::minit(m::MI_TEST_RR, 1);
                tst.src0 = self.use_vreg(at.a);
                tst.src1 = self.use_vreg(at.b);
                tst.fl |= m::MIF_WFLAGS;
                self.emit(tst);
                return x::CC_NE;
            }
        }
        let cv = self.use_vreg(cond);
        let mut tst = m::minit(m::MI_TEST_RR, 1);
        tst.src0 = cv;
        tst.src1 = cv;
        tst.fl |= m::MIF_WFLAGS;
        self.emit(tst);
        return x::CC_NE;
    }

    // Lower entry parameters in block 0 (all phys-reg reads before any stack/FB loads).
    fn lower_entry(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn) {
        let b = cr.b();
        if cr.canary >= 0 {
            let mut cs = m::minit(m::MI_CANARY_ST, 8);
            cs.disp = cr.canary as i32;
            cs.fl |= m::MIF_VOLATILE;
            self.emit(cs);
        }
        if (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 {
            if cfg.win {
                for k in 0..4u32 {
                    let mut st = m::minit(m::MI_STORE, 8);
                    st.src0 = w64::gp_arg(k);
                    st.base = m::MEM_FB;
                    st.disp = 16 + 8 * k as i32;
                    self.emit(st);
                }
            } else {
                let off = alloc_slot(cr, mf, 176, 16) as i32;
                mf.va_save_off = off;
                for k in 0..6u32 {
                    let mut st = m::minit(m::MI_STORE, 8);
                    st.src0 = cc::gp_arg(k);
                    st.base = m::MEM_RSP;
                    st.disp = off + 8 * k as i32;
                    self.emit(st);
                }
                for k in 0..8u32 {
                    let mut st = m::minit(m::MI_FP_STORE, 16);
                    st.src0 = m::FP_BASE + k;
                    st.base = m::MEM_RSP;
                    st.disp = off + 48 + 16 * k as i32;
                    st.fl |= m::MIF_FP;
                    self.emit(st);
                }
            }
        }
        let np = b.pool[b.sig as usize];
        let rt = b.pool[b.sig as usize + 2];
        let e0 = b.blocks[0].param_start;
        // 1. SRET pointer (saved directly into a virtual register — zero forced stack slot!).
        if cr.self_lay.ret.kind == ab::L_SRET {
            if (rt & AGG) != 0 {
                let sret_v = self.param_vreg[(e0 + np) as usize];
                self.emit_copy(sret_v, arg_gp(cfg.win, 0), 8, false);
            } else {
                let sret_v = mf.new_vreg(false);
                self.sret_vec_vreg = sret_v;
                self.emit_copy(sret_v, arg_gp(cfg.win, 0), 8, false);
            }
        }
        // 2. Copy all incoming physical register parameters out first while all phys regs are intact.
        let mut agg_reg_offs = Vector::<u32>::new();
        let mut i128_ref_ptrs = Vector::<u32>::new();
        fill(&mut agg_reg_offs, np as usize, NONE);
        fill(&mut i128_ref_ptrs, np as usize, m::NO_REG);
        for k in 0..np {
            let p_idx = (e0 + k) as usize;
            let dst = self.param_vreg[p_idx];
            let pt = b.pool[(b.sig + 3 + k) as usize];
            let loc = cr.self_lay.locs[k as usize];
            let agg = (pt & AGG) != 0;
            if loc.kind == ab::L_REG && !agg {
                let ty = b.params[p_idx];
                if ty == T_I128 && loc.n == 2 {
                    let pa0 = cr.self_lay.parts[loc.p0 as usize];
                    let pa1 = cr.self_lay.parts[(loc.p0 + 1) as usize];
                    self.emit_copy(dst, pa0.reg, 8, false);
                    self.emit_copy(self.param_vreg_hi[p_idx], pa1.reg, 8, false);
                } else if is_vec(ty) {
                    let nb = type_bytes(ty, 8);
                    let pa0 = cr.self_lay.parts[loc.p0 as usize];
                    if loc.n == 1 && pa0.v && vec_in_reg(cfg.cpu, ty) && pa0.size as u32 == nb {
                        self.emit_copy(dst, m::FP_BASE + pa0.reg as u32, nb as u8, true);
                    } else if loc.n == 1 && !pa0.v && nb == 8 && pa0.size == 8 && vec_in_reg(cfg.cpu, ty) {
                        let mut cvt = m::minit(m::MI_FP_CVT, 8);
                        cvt.sub = m::CVT_GP_XMM;
                        cvt.scale = 8;
                        cvt.dst = dst;
                        cvt.src0 = pa0.reg;
                        cvt.fl |= m::MIF_FP;
                        self.emit(cvt);
                    } else {
                        let off = if vec_in_mem(cfg.cpu, ty) {
                            self.param_vec_slot[p_idx]
                        } else {
                            alloc_slot(cr, mf, nb, nb.min(64))
                        };
                        agg_reg_offs[k as usize] = off;
                        for q in 0..loc.n as u32 {
                            let pa = cr.self_lay.parts[(loc.p0 + q) as usize];
                            if pa.v {
                                let mut st = m::minit(m::MI_FP_STORE, pa.size);
                                st.src0 = m::FP_BASE + pa.reg as u32;
                                st.base = m::MEM_RSP;
                                st.disp = (off + pa.off) as i32;
                                st.fl |= m::MIF_FP;
                                self.emit(st);
                            } else {
                                self.store_part_gp(mf, pa.reg, m::MEM_RSP, (off + pa.off) as i32, pa.size);
                            }
                        }
                    }
                } else {
                    let pa = cr.self_lay.parts[loc.p0 as usize];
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
                    self.emit_copy(dst, phys, sz, pa.v);
                }
            } else if loc.kind == ab::L_REF_REG {
                let pa = cr.self_lay.parts[loc.p0 as usize];
                if !agg && (b.params[p_idx] == T_I128 || is_vec(b.params[p_idx])) {
                    let pv = mf.new_vreg(false);
                    self.emit_copy(pv, pa.reg, 8, false);
                    i128_ref_ptrs[k as usize] = pv;
                } else {
                    self.emit_copy(dst, pa.reg, 8, false);
                }
            } else if loc.kind == ab::L_REG && agg {
                if k as usize < self.param_taken.len() && self.param_taken[k as usize] {
                    for ti in 0..self.taken_loads.len() {
                        let (tk_k, part, li) = self.taken_loads[ti];
                        if tk_k != k {
                            continue;
                        }
                        if (part & place::SPAN) != 0 {
                            let p0 = part & ~place::SPAN;
                            let pa0 = cr.self_lay.parts[(loc.p0 + p0) as usize];
                            let pa1 = cr.self_lay.parts[(loc.p0 + p0 + 1) as usize];
                            let t0 = mf.new_vreg(true);
                            let t1 = mf.new_vreg(true);
                            self.emit_copy(t0, m::FP_BASE + pa0.reg as u32, 8, true);
                            self.emit_copy(t1, m::FP_BASE + pa1.reg as u32, 8, true);
                            let mut pu = m::minit(m::MI_FP_ALU_RR, 16);
                            pu.sub = m::FP_PUNPCKLQDQ;
                            pu.dst = self.inst_vreg[li as usize];
                            pu.src0 = t0;
                            pu.src1 = t1;
                            pu.fl |= m::MIF_FP | m::MIF_TIED;
                            self.emit(pu);
                            continue;
                        }
                        let pa = cr.self_lay.parts[(loc.p0 + part) as usize];
                        let phys = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        let lt = b.insts[li as usize];
                        let lsz = if pa.v {
                            type_bytes(lt.ty, 8) as u8
                        } else {
                            wsz(type_bits(lt.ty, 8))
                        };
                        self.emit_copy(self.inst_vreg[li as usize], phys, lsz, pa.v);
                    }
                    continue;
                }
                let (size, al) = ab::size_align(b, pt, 8);
                let off = alloc_slot(cr, mf, ab::align_up(size.max(8), 8), al.max(16));
                agg_reg_offs[k as usize] = off;
                for q in 0..loc.n as u32 {
                    let pa = cr.self_lay.parts[(loc.p0 + q) as usize];
                    if pa.v {
                        let mut st = m::minit(m::MI_FP_STORE, pa.size);
                        st.src0 = m::FP_BASE + pa.reg as u32;
                        st.base = m::MEM_RSP;
                        st.disp = (off + pa.off) as i32;
                        st.fl |= m::MIF_FP;
                        self.emit(st);
                    } else {
                        self.store_part_gp(mf, pa.reg, m::MEM_RSP, (off + pa.off) as i32, pa.size);
                    }
                }
            }
        }
        // 3. Emit LEA for register-passed aggregate params, and loads/LEAs for stack params.
        for k in 0..np {
            let p_idx = (e0 + k) as usize;
            let dst = self.param_vreg[p_idx];
            let pt = b.pool[(b.sig + 3 + k) as usize];
            let loc = cr.self_lay.locs[k as usize];
            let agg = (pt & AGG) != 0;
            if loc.kind == ab::L_REG && !agg && is_vec(b.params[p_idx]) && agg_reg_offs[k as usize] != NONE {
                let off = agg_reg_offs[k as usize];
                self.load_vec_from_mem_into(
                    cfg,
                    mf,
                    b.params[p_idx],
                    dst,
                    self.param_vreg_hi[p_idx],
                    self.param_vec_slot[p_idx],
                    MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: off as i32 },
                    0,
                );
            } else if loc.kind == ab::L_REG && agg {
                if k as usize < self.param_taken.len() && self.param_taken[k as usize] {
                    continue;
                }
                let off = agg_reg_offs[k as usize];
                self.param_mem_base[p_idx] = m::MEM_RSP;
                self.param_mem_disp[p_idx] = off as i32;
                self.emit_lea(mf, dst, MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: off as i32 }, true);
            } else if loc.kind == ab::L_REF_REG && !agg && b.params[p_idx] == T_I128 {
                let pv = i128_ref_ptrs[k as usize];
                let mut ld0 = m::minit(m::MI_LOAD, 8);
                ld0.dst = dst;
                ld0.base = pv;
                ld0.disp = 0;
                self.emit(ld0);
                let mut ld1 = m::minit(m::MI_LOAD, 8);
                ld1.dst = self.param_vreg_hi[p_idx];
                ld1.base = pv;
                ld1.disp = 8;
                self.emit(ld1);
            } else if loc.kind == ab::L_REF_REG && !agg && is_vec(b.params[p_idx]) {
                let pv = i128_ref_ptrs[k as usize];
                self.load_vec_from_mem_into(
                    cfg,
                    mf,
                    b.params[p_idx],
                    dst,
                    self.param_vreg_hi[p_idx],
                    self.param_vec_slot[p_idx],
                    MemOp { base: pv, idx: m::NO_REG, scale: 0, disp: 0 },
                    0,
                );
            } else if loc.kind == ab::L_STACK {
                let disp = (16 + loc.off) as i32;
                if agg {
                    self.param_mem_base[p_idx] = m::MEM_FB;
                    self.param_mem_disp[p_idx] = disp;
                    self.emit_lea(mf, dst, MemOp { base: m::MEM_FB, idx: m::NO_REG, scale: 0, disp: disp }, true);
                } else {
                    let ty = b.params[p_idx];
                    if ty == T_I128 {
                        let mut ld0 = m::minit(m::MI_LOAD, 8);
                        ld0.dst = dst;
                        ld0.base = m::MEM_FB;
                        ld0.disp = disp;
                        ld0.fl |= m::MIF_REMAT;
                        if is_vreg(dst) {
                            mf.vreg_remat[(dst - m::VREG_BASE) as usize] = true;
                        }
                        self.emit(ld0);
                        let dh = self.param_vreg_hi[p_idx];
                        let mut ld1 = m::minit(m::MI_LOAD, 8);
                        ld1.dst = dh;
                        ld1.base = m::MEM_FB;
                        ld1.disp = disp + 8;
                        ld1.fl |= m::MIF_REMAT;
                        if is_vreg(dh) {
                            mf.vreg_remat[(dh - m::VREG_BASE) as usize] = true;
                        }
                        self.emit(ld1);
                    } else if is_vec(ty) {
                        self.load_vec_from_mem_into(
                            cfg,
                            mf,
                            ty,
                            dst,
                            self.param_vreg_hi[p_idx],
                            self.param_vec_slot[p_idx],
                            MemOp { base: m::MEM_FB, idx: m::NO_REG, scale: 0, disp: disp },
                            0,
                        );
                    } else {
                        let sz = type_bytes(ty, 8) as u8;
                        if is_float(ty) {
                            let mut ld = m::minit(m::MI_FP_LOAD, sz);
                            ld.dst = dst;
                            ld.base = m::MEM_FB;
                            ld.disp = disp;
                            ld.fl |= m::MIF_FP | m::MIF_REMAT;
                            if is_vreg(dst) {
                                mf.vreg_remat[(dst - m::VREG_BASE) as usize] = true;
                            }
                            self.emit(ld);
                        } else {
                            let mut ld = m::minit(m::MI_LOAD, sz);
                            ld.dst = dst;
                            ld.base = m::MEM_FB;
                            ld.disp = disp;
                            ld.fl |= m::MIF_REMAT;
                            if is_vreg(dst) {
                                mf.vreg_remat[(dst - m::VREG_BASE) as usize] = true;
                            }
                            self.emit(ld);
                        }
                    }
                }
            } else if loc.kind == ab::L_REF_STACK {
                if !agg && b.params[p_idx] == T_I128 {
                    let pv = mf.new_vreg(false);
                    let mut pld = m::minit(m::MI_LOAD, 8);
                    pld.dst = pv;
                    pld.base = m::MEM_FB;
                    pld.disp = (16 + loc.off) as i32;
                    pld.fl |= m::MIF_REMAT;
                    mf.vreg_remat[(pv - m::VREG_BASE) as usize] = true;
                    self.emit(pld);
                    let mut ld0 = m::minit(m::MI_LOAD, 8);
                    ld0.dst = dst;
                    ld0.base = pv;
                    ld0.disp = 0;
                    self.emit(ld0);
                    let mut ld1 = m::minit(m::MI_LOAD, 8);
                    ld1.dst = self.param_vreg_hi[p_idx];
                    ld1.base = pv;
                    ld1.disp = 8;
                    self.emit(ld1);
                } else if !agg && is_vec(b.params[p_idx]) {
                    let pv = mf.new_vreg(false);
                    let mut pld = m::minit(m::MI_LOAD, 8);
                    pld.dst = pv;
                    pld.base = m::MEM_FB;
                    pld.disp = (16 + loc.off) as i32;
                    pld.fl |= m::MIF_REMAT;
                    mf.vreg_remat[(pv - m::VREG_BASE) as usize] = true;
                    self.emit(pld);
                    self.load_vec_from_mem_into(
                        cfg,
                        mf,
                        b.params[p_idx],
                        dst,
                        self.param_vreg_hi[p_idx],
                        self.param_vec_slot[p_idx],
                        MemOp { base: pv, idx: m::NO_REG, scale: 0, disp: 0 },
                        0,
                    );
                } else {
                    let mut ld = m::minit(m::MI_LOAD, 8);
                    ld.dst = dst;
                    ld.base = m::MEM_FB;
                    ld.disp = (16 + loc.off) as i32;
                    ld.fl |= m::MIF_REMAT;
                    if is_vreg(dst) {
                        mf.vreg_remat[(dst - m::VREG_BASE) as usize] = true;
                    }
                    self.emit(ld);
                }
            }
        }
        // 4. Local buffer (or direct part vregs) for aggregate returned in registers (`L_REG` with `(rt & AGG) != 0`).
        if (rt & AGG) != 0 && cr.self_lay.ret.kind == ab::L_REG && !self.ret_direct {
            let (size, al) = ab::size_align(b, rt, 8);
            let off = alloc_slot(cr, mf, ab::align_up(size.max(8), 8), al.max(16));
            self.ret_agg_buf_off = off;
            let p_idx = (e0 + np) as usize;
            let ret_v = self.param_vreg[p_idx];
            self.param_mem_base[p_idx] = m::MEM_RSP;
            self.param_mem_disp[p_idx] = off as i32;
            self.emit_lea(mf, ret_v, MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: off as i32 }, true);
        }
    }

    // Lower overflow-checked op (`O_ADDO`, `O_SUBO`, `O_MULO`).
    fn lower_ovf(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, i: u32, t: Inst) {
        let b = cr.b();
        let op = t.op;
        let signed = t.aux == OV_SIGNED;
        let bits = type_bits(t.ty, 8);
        let sz = wsz(bits);
        let dst = self.inst_vreg[i as usize];
        let mut cc = x::CC_NE;
        if bits < 32 {
            let eb = (bits / 8) as u8;
            let ea = mf.new_vreg(false);
            let eb_v = mf.new_vreg(false);
            if signed {
                self.emit_movsx(ea, self.use_vreg(t.a), eb, 4);
                self.emit_movsx(eb_v, self.use_vreg(t.b), eb, 4);
            } else {
                self.emit_movzx(ea, self.use_vreg(t.a), eb, 4);
                self.emit_movzx(eb_v, self.use_vreg(t.b), eb, 4);
            }
            if op == O_MULO {
                let mut mul = m::minit(m::MI_IMUL_RR, 4);
                mul.dst = dst;
                mul.src0 = ea;
                mul.src1 = eb_v;
                mul.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(mul);
            } else {
                let mut alu = m::minit(m::MI_ALU_RR, 4);
                alu.sub = alu_of(op);
                alu.dst = dst;
                alu.src0 = ea;
                alu.src1 = eb_v;
                alu.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(alu);
            }
            let rext = mf.new_vreg(false);
            if signed {
                self.emit_movsx(rext, dst, eb, 4);
            } else {
                self.emit_movzx(rext, dst, eb, 4);
            }
            let mut cmp = m::minit(m::MI_CMP_RR, 4);
            cmp.src0 = rext;
            cmp.src1 = dst;
            cmp.fl |= m::MIF_WFLAGS;
            self.emit(cmp);
            cc = x::CC_NE;
        } else if op == O_MULO && !signed && bits == 32 {
            let mut ck: u64 = 0;
            let kb = lv::const_of(b, t.b, &mut ck);
            let ka = !kb && lv::const_of(b, t.a, &mut ck);
            if kb || ka {
                let va = if kb {
                    t.a
                } else {
                    t.b
                };
                let rv = self.use_vreg(va);
                let c32 = ck & 0xFFFFFFFFu64;
                if c32 == 0 {
                    self.emit_movi(mf, dst, 0, 4, false);
                    let z = mf.new_vreg(false);
                    self.emit_movi(mf, z, 0, 4, false);
                    let mut tst = m::minit(m::MI_TEST_RR, 4);
                    tst.src0 = z;
                    tst.src1 = z;
                    tst.fl |= m::MIF_WFLAGS;
                    self.emit(tst);
                    cc = x::CC_NE;
                } else if c32 == 1 {
                    self.emit_copy(dst, rv, 4, false);
                    let z = mf.new_vreg(false);
                    self.emit_movi(mf, z, 0, 4, false);
                    let mut tst = m::minit(m::MI_TEST_RR, 4);
                    tst.src0 = z;
                    tst.src1 = z;
                    tst.fl |= m::MIF_WFLAGS;
                    self.emit(tst);
                    cc = x::CC_NE;
                } else if c32 == 2 {
                    let mut add = m::minit(m::MI_ALU_RR, 4);
                    add.sub = x::ADD as u8;
                    add.dst = dst;
                    add.src0 = rv;
                    add.src1 = rv;
                    add.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(add);
                    cc = x::CC_B;
                } else {
                    if (c32 & c32 - 1) == 0 {
                        let s = c32.trailing_zeros() as u32;
                        if s <= 3 {
                            let mut lea = m::minit(m::MI_LEA, 4);
                            lea.dst = dst;
                            lea.base = m::NO_REG;
                            lea.idx = rv;
                            lea.scale = s as u8;
                            self.emit(lea);
                        } else {
                            let mut shl = m::minit(m::MI_SHIFT_RI, 4);
                            shl.sub = x::SHL as u8;
                            shl.dst = dst;
                            shl.src0 = rv;
                            shl.imm_idx = mf.push_imm(s);
                            shl.disp = s as i32;
                            shl.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            self.emit(shl);
                        }
                    } else {
                        let mut mul = m::minit(m::MI_IMUL_RRI, 4);
                        mul.dst = dst;
                        mul.src0 = rv;
                        mul.imm_idx = mf.push_imm(c32 as i32);
                        mul.disp = c32 as i32;
                        mul.fl |= m::MIF_WFLAGS;
                        self.emit(mul);
                    }
                    let limit = (0xFFFFFFFFu32 / c32 as u32) as i32;
                    let mut cmp = m::minit(m::MI_CMP_RI, 4);
                    cmp.src0 = rv;
                    cmp.imm_idx = mf.push_imm(limit);
                    cmp.disp = limit;
                    cmp.fl |= m::MIF_WFLAGS;
                    self.emit(cmp);
                    cc = x::CC_A;
                }
            } else {
                let a64 = mf.new_vreg(false);
                let b64 = mf.new_vreg(false);
                self.emit_movzx(a64, self.use_vreg(t.a), 4, 8);
                self.emit_movzx(b64, self.use_vreg(t.b), 4, 8);
                let prod = mf.new_vreg(false);
                let mut mul = m::minit(m::MI_IMUL_RR, 8);
                mul.dst = prod;
                mul.src0 = a64;
                mul.src1 = b64;
                mul.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(mul);
                self.emit_copy(dst, prod, 4, false);
                let hi = mf.new_vreg(false);
                let mut sh = m::minit(m::MI_SHIFT_RI, 8);
                sh.sub = x::SHR as u8;
                sh.dst = hi;
                sh.src0 = prod;
                sh.imm_idx = mf.push_imm(32);
                sh.disp = 32;
                sh.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(sh);
                cc = x::CC_NE;
            }
        } else if op == O_MULO && !signed && bits == 64 {
            let mut ck: u64 = 0;
            let kb = lv::const_of(b, t.b, &mut ck);
            let ka = !kb && lv::const_of(b, t.a, &mut ck);
            if !kb && !ka {
                // Non-constant u64 `O_MULO`: `mul r64` puts low 64 bits in RAX, high 64 bits in RDX,
                // and sets CF=OF=(RDX != 0).
                let ra = self.use_vreg(t.a);
                let rb = self.use_vreg(t.b);
                self.emit_copy(x::RAX, ra, 8, false);
                let mut mul = m::minit(m::MI_IDIV, 8);
                mul.sub = m::DIV_UMUL;
                mul.src0 = rb;
                mul.fl |= m::MIF_WFLAGS;
                self.emit(mul);
                self.emit_copy(dst, x::RAX, 8, false);
                cc = x::CC_O;
            } else {
                let va = if kb {
                    t.a
                } else {
                    t.b
                };
                let rv = self.use_vreg(va);
                if ck == 0 {
                    self.emit_movi(mf, dst, 0, 8, false);
                    let z = mf.new_vreg(false);
                    self.emit_movi(mf, z, 0, 4, false);
                    let mut tst = m::minit(m::MI_TEST_RR, 4);
                    tst.src0 = z;
                    tst.src1 = z;
                    tst.fl |= m::MIF_WFLAGS;
                    self.emit(tst);
                    cc = x::CC_NE;
                } else if ck == 1 {
                    self.emit_copy(dst, rv, 8, false);
                    let z = mf.new_vreg(false);
                    self.emit_movi(mf, z, 0, 4, false);
                    let mut tst = m::minit(m::MI_TEST_RR, 4);
                    tst.src0 = z;
                    tst.src1 = z;
                    tst.fl |= m::MIF_WFLAGS;
                    self.emit(tst);
                    cc = x::CC_NE;
                } else if ck == 2 {
                    let mut add = m::minit(m::MI_ALU_RR, 8);
                    add.sub = x::ADD as u8;
                    add.dst = dst;
                    add.src0 = rv;
                    add.src1 = rv;
                    add.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(add);
                    cc = x::CC_B;
                } else if (ck & ck - 1) == 0 {
                    let s = ck.trailing_zeros() as u32;
                    let mut shl = m::minit(m::MI_SHIFT_RI, 8);
                    shl.sub = x::SHL as u8;
                    shl.dst = dst;
                    shl.src0 = rv;
                    shl.imm_idx = mf.push_imm(s);
                    shl.disp = s as i32;
                    shl.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(shl);
                    let hi = mf.new_vreg(false);
                    let mut shr = m::minit(m::MI_SHIFT_RI, 8);
                    shr.sub = x::SHR as u8;
                    shr.dst = hi;
                    shr.src0 = rv;
                    shr.imm_idx = mf.push_imm(64 - s);
                    shr.disp = (64 - s) as i32;
                    shr.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(shr);
                    cc = x::CC_NE;
                } else {
                    let limit = ~0u64 / ck;
                    if ck <= 0x7FFFFFFFu64 {
                        let mut mul = m::minit(m::MI_IMUL_RRI, 8);
                        mul.dst = dst;
                        mul.src0 = rv;
                        mul.imm_idx = mf.push_imm(ck as i64);
                        mul.disp = ck as i32;
                        mul.fl |= m::MIF_WFLAGS;
                        self.emit(mul);
                    } else {
                        let kv = mf.new_vreg(false);
                        self.emit_movi(mf, kv, ck as i64, 8, true);
                        let mut mul = m::minit(m::MI_IMUL_RR, 8);
                        mul.dst = dst;
                        mul.src0 = rv;
                        mul.src1 = kv;
                        mul.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        self.emit(mul);
                    }
                    if limit <= 0x7FFFFFFFu64 {
                        let mut cmp = m::minit(m::MI_CMP_RI, 8);
                        cmp.src0 = rv;
                        cmp.imm_idx = mf.push_imm(limit as i64);
                        cmp.disp = limit as i32;
                        cmp.fl |= m::MIF_WFLAGS;
                        self.emit(cmp);
                    } else {
                        let lv_r = mf.new_vreg(false);
                        self.emit_movi(mf, lv_r, limit as i64, 8, true);
                        let mut cmp = m::minit(m::MI_CMP_RR, 8);
                        cmp.src0 = rv;
                        cmp.src1 = lv_r;
                        cmp.fl |= m::MIF_WFLAGS;
                        self.emit(cmp);
                    }
                    cc = x::CC_A;
                }
            }
        } else if op == O_MULO {
            // Signed 32/64-bit O_MULO -> IMUL sets OF (`CC_O`).
            let mut imm: i32 = 0;
            let ib = imm32_of(b, t.b, bits, &mut imm);
            let ia = !ib && imm32_of(b, t.a, bits, &mut imm);
            if ib || ia {
                let va = if ib {
                    t.a
                } else {
                    t.b
                };
                let mut mul = m::minit(m::MI_IMUL_RRI, sz);
                mul.dst = dst;
                mul.src0 = self.use_vreg(va);
                mul.imm_idx = mf.push_imm(imm);
                mul.disp = imm;
                mul.fl |= m::MIF_WFLAGS;
                self.emit(mul);
            } else {
                let (s0, s1) = if self.dies_at(t.b, i) && !self.dies_at(t.a, i) {
                    (self.use_vreg(t.b), self.use_vreg(t.a))
                } else {
                    (self.use_vreg(t.a), self.use_vreg(t.b))
                };
                let mut mul = m::minit(m::MI_IMUL_RR, sz);
                mul.dst = dst;
                mul.src0 = s0;
                mul.src1 = s1;
                mul.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(mul);
            }
            cc = x::CC_O;
        } else {
            // 32/64-bit O_ADDO / O_SUBO -> ADD/SUB sets OF (signed) or CF (unsigned).
            let aop = alu_of(op);
            let lb = (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.fold_load[t.b as usize] == i;
            let la = !lb && op == O_ADDO && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.fold_load[t.a as usize] == i;
            let mut z0: u64 = 0;
            if lb || la {
                let (ld_v, reg_v) = if lb {
                    (t.b, t.a)
                } else {
                    (t.a, t.b)
                };
                let lt = b.insts[ld_v as usize];
                let mem = self.resolve_addr(cr, mf, lt.a, lt.c as i32);
                let mut alu = m::minit(m::MI_ALU_RM, sz);
                alu.sub = aop;
                alu.dst = dst;
                alu.src0 = self.use_vreg(reg_v);
                alu.base = mem.base;
                alu.idx = mem.idx;
                alu.scale = mem.scale;
                alu.disp = mem.disp;
                alu.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                if !signed {
                    alu.fl |= m::MIF_UNSIGNED;
                }
                self.emit(alu);
            } else if op == O_SUBO && !signed && lv::const_of(b, t.a, &mut z0) && z0 == 0 {
                // `0 - x` unsigned: `neg x` computes `0 - x` and sets `CF = (x != 0)`.
                let mut ng = m::minit(m::MI_UNARY, sz);
                ng.sub = x::NEG as u8;
                ng.dst = dst;
                ng.src0 = self.use_vreg(t.b);
                ng.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(ng);
            } else {
                let mut imm: i32 = 0;
                let ib = imm32_of(b, t.b, bits, &mut imm);
                let ia = !ib && op == O_ADDO && imm32_of(b, t.a, bits, &mut imm);
                if ib || ia {
                    let va = if ib {
                        t.a
                    } else {
                        t.b
                    };
                    let mut alu = m::minit(m::MI_ALU_RI, sz);
                    alu.sub = aop;
                    alu.dst = dst;
                    alu.src0 = self.use_vreg(va);
                    alu.imm_idx = mf.push_imm(imm);
                    alu.disp = imm;
                    alu.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    if !signed {
                        alu.fl |= m::MIF_UNSIGNED;
                    }
                    self.emit(alu);
                } else {
                    let (s0, s1) = if op == O_ADDO && self.dies_at(t.b, i) && !self.dies_at(t.a, i) {
                        (self.use_vreg(t.b), self.use_vreg(t.a))
                    } else {
                        (self.use_vreg(t.a), self.use_vreg(t.b))
                    };
                    let mut alu = m::minit(m::MI_ALU_RR, sz);
                    alu.sub = aop;
                    alu.dst = dst;
                    alu.src0 = s0;
                    alu.src1 = s1;
                    alu.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    if !signed {
                        alu.fl |= m::MIF_UNSIGNED;
                    }
                    self.emit(alu);
                }
            }
            cc = ast::pick(signed, x::CC_O, x::CC_B);
        }
        // Fuse overflow flag directly into `i + 1`, leave in CF for `CARRY_LO`, or materialize via `MI_SETCC`.
        if cr.lv.carry.len() == b.insts.len() && cr.lv.carry[i as usize] == lv::CARRY_LO {
            return;
        }
        if self.fold_ovf[i as usize] != NONE {
            self.pend_ovf_inst = i;
            self.pend_ovf_cc = cc;
        } else if self.flag_uses[i as usize] != 0 {
            let fv = self.flag_vreg[i as usize];
            let mut set = m::minit(m::MI_SETCC, 1);
            set.sub = cc as u8;
            set.dst = fv;
            set.fl |= m::MIF_RFLAGS;
            self.emit(set);
        }
    }

    // Lower `O_CALL` / `O_CALLIND`. Returns `true` if lowered as sibling tail call (skipping trailing `O_RET`).
    fn lower_call(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, bk: Block, i: u32, t: Inst) bool {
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
        // Step 1: Stack arguments (`L_STACK`, `L_REF_STACK`) and Win64 `L_REF_REG` local copies.
        let mut ref_offs = Vector::<u32>::new();
        fill(&mut ref_offs, np as usize, NONE);
        for k in 0..np {
            let loc = self.call_lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            let pt = b.pool[(sig + 3 + k) as usize];
            let agg = (pt & AGG) != 0;
            if loc.kind == ab::L_STACK {
                let dst_m = MemOp { base: m::MEM_OUT, idx: m::NO_REG, scale: 0, disp: loc.off as i32 };
                if agg {
                    let src_m = self.resolve_addr(cr, mf, v, 0);
                    self.copy_mem_inline(mf, dst_m, src_m, loc.size, false);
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
                    if !pass_direct && ab::int128(b, l) && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_SLOTADDR {
                        let s = b.insts[v as usize].a as usize;
                        if s < self.slot_off.len() && self.slot_off[s] != NONE && self.slot_off[s] % 16 == 0 {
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
        // Step 2: Pre-load aggregate L_REG parts into vregs before populating fixed physical arg regs,
        // so address computations or multi-chunk shifts never interfere with already-populated phys arg regs.
        let mut reg_arg_vals = Vector::<(u32, u32, u8, bool, u8)>::new(); // (phys, src_vreg, sz, is_fp, ext)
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
                        let pq = place::arg_part(b, &self.call_lay, cr.ptr, loc, st);
                        if pq == NONE {
                            continue;
                        }
                        relayed = true;
                        let pa = self.call_lay.parts[(loc.p0 + pq) as usize];
                        let phys = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        let sv = self.use_vreg(st.b);
                        let ssz = if pa.v {
                            pa.size
                        } else {
                            wsz(type_bits(b.type_of(st.b), 8))
                        };
                        reg_arg_vals.push((phys, sv, ssz, pa.v, 0));
                        arg_mask |= bit(phys);
                    }
                }
                if relayed {
                    continue;
                }
                let src_m = self.resolve_addr(cr, mf, v, 0);
                // If src_m has an index or RIP-relative symbol index, materialize base pointer once.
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
                    if loc.n == 1 && pa0.v && vec_in_reg(cfg.cpu, vty) && pa0.size as u32 == nb {
                        let phys = m::FP_BASE + pa0.reg as u32;
                        reg_arg_vals.push((phys, self.use_vreg(v), nb as u8, true, 0));
                        arg_mask |= bit(phys);
                    } else if loc.n == 1 && !pa0.v && nb == 8 && pa0.size == 8 && vec_in_reg(cfg.cpu, vty) {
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
                            // Win64 variadic float duplicate in GP register.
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
        // Step 3: Emit fixed physical arg copies right before MI_CALL / MI_TAILCALL.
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
            // Copy indirect tail-call target into caller-saved R11 so epilogue never clobbers it.
            self.emit_copy(x::R11, self.use_vreg(t.a), 8, false);
            arg_mask |= bit(x::R11);
            x::R11 as u32
        } else {
            m::NO_REG
        };
        // Step 4: Compute ret_mask, clob_mask (including preserve_most + IPRA), and emit call.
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
            // Apply bottom-up IPRA mask from `cr.lv.clob_*` when populated.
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
        self.emit(ci);
        if is_tail {
            return true;
        }
        mf.called = true;
        if vec_sret_off >= 0 && t.ty != T_NONE {
            self.vec_from_slot(cfg, mf, i, t.ty, vec_sret_off);
            return false;
        }
        // Step 5: Copy physical return registers into virtual registers (or aggregate return buffer).
        if self.call_lay.ret.kind == ab::L_REG {
            if (rt & AGG) != 0 {
                // Copy all return phys regs into vregs first, then store into aggregate destination.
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
                    // Check if a 16B FP return part's HALF_LO and HALF_HI loads are consumed solely by
                    // `ret_direct` storing them into a 16B FP return part — if so, forward the XMM vreg directly.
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
                    // Win64 C ABI returns T_I128 in XMM0 (16 bytes): spill to reusable 16B slot and load lo/hi.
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
                if self.call_lay.ret.n == 1 && pa0.v && vec_in_reg(cfg.cpu, t.ty) && pa0.size as u32 == nb {
                    self.emit_copy(self.inst_vreg[i as usize], m::FP_BASE + pa0.reg as u32, nb as u8, true);
                } else if self.call_lay.ret.n == 1 && !pa0.v && nb == 8 && pa0.size == 8 && vec_in_reg(cfg.cpu, t.ty) {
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

    // Emit a switch case comparison against `val_v` (`bits`, `sz`) and return `MI_CMP` emitted.
    fn emit_switch_cmp(self: &mut Self, mf: &mut m::MirFn, val_v: u32, bits: u32, sz: u8, cval: u64) {
        let sv = sign_extend(cval, bits);
        if bits < 64 || sv >= -2147483648 && sv <= 2147483647 {
            let mut cmp = m::minit(m::MI_CMP_RI, sz);
            cmp.src0 = val_v;
            cmp.imm_idx = mf.push_imm(sv);
            cmp.disp = sv as i32;
            cmp.fl |= m::MIF_WFLAGS;
            self.emit(cmp);
        } else {
            let kv = mf.new_vreg(false);
            self.emit_movi(mf, kv, cval as i64, 8, true);
            let mut cmp = m::minit(m::MI_CMP_RR, 8);
            cmp.src0 = val_v;
            cmp.src1 = kv;
            cmp.fl |= m::MIF_WFLAGS;
            self.emit(cmp);
        }
    }

    // Recursively build binary search decision tree for sorted switch cases `cases[lo..hi)` in `sb`.
    // Every decision block has <= 2 successors (`succ0`, `succ1`) so `RaBlock` sees exact CFG liveness.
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
            // Short linear chain inside `sb` + tiny continuation blocks.
            let mut cur = sb;
            for idx in lo..hi {
                let tgt = case_tgts[idx];
                let nxt = if idx + 1 < hi {
                    self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord)
                } else {
                    def_tgt
                };
                if cur != sb {
                    self.begin_sb(cur);
                }
                self.emit_switch_cmp(mf, val_v, bits, sz, cases[idx].val);
                self.emit_jcc(x::CC_E, tgt);
                self.emit_jmp(nxt);
                self.end_sb(tgt, nxt);
                cur = nxt;
            }
            return;
        }
        // Dense sub-cluster jump table (handles sparse switches that have dense 6+ opcode clusters).
        let min_v = cases[lo].val;
        let max_v = cases[hi - 1].val;
        let diff = max_v - min_v;
        if count >= 6 && diff < 256 {
            let span = (diff + 1) as u32;
            let cnt = count as u64;
            if 2 * span as u64 <= 5 * cnt {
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
        // Single-compare 2-way binary split at `mid`: `< cases[mid]` -> `[lo..mid)`, `>= cases[mid]` -> `[mid..hi)`.
        let mid = lo + count / 2;
        let left_sb = self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord);
        let right_sb = self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord);
        self.emit_switch_cmp(mf, val_v, bits, sz, cases[mid].val);
        self.emit_jcc(x::CC_B, left_sb);
        self.emit_jmp(right_sb);
        self.end_sb(left_sb, right_sb);
        self.begin_sb(left_sb);
        self.emit_switch_tree(mf, left_sb, val_v, bits, sz, cases, case_tgts, lo, mid, def_tgt, freq, depth);
        self.begin_sb(right_sb);
        self.emit_switch_tree(mf, right_sb, val_v, bits, sz, cases, case_tgts, mid, hi, def_tgt, freq, depth);
    }

    // Lower a constant-value `O_SWITCH` (`sws::switch_lookup`) into a branchless rodata table load
    // (`cmpl $(span-1), idx; ja dflt; [btq holes, idx; jb dflt;] leaq __sc_tab(%rip), tbl; movz/mov (tbl, idx, scale)`).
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
        // Only handle scalar GP/FP parameters (1/2/4/8 B, non-vec, non-i128).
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

        // Compute 64-bit zero-extended index `idx_v = val_v - lk.min`.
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

    // Lower `O_SWITCH` into a binary-search decision tree (with deduplicated edge trampolines).
    fn lower_switch(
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
        // Collect non-default cases and sort by unsigned masked value.
        let mut cases = Vector::<SwitchCase>::new();
        for k in 0..n {
            let e = b.switch_edge(t, k);
            if same_edge(b, e, def_e) {
                continue;
            }
            cases.push(SwitchCase { val: trunc_bits(b.words[(t.b + k) as usize], bits), edge: e });
        }
        // Insertion sort (small n) / simple comb-sort for deterministic unsigned order.
        for a in 1..cases.len() {
            let key = cases[a];
            let mut j = a;
            while j > 0 && cases[j - 1].val > key.val {
                cases[j] = cases[j - 1];
                j -= 1;
            }
            cases[j] = key;
        }
        // Finish current block header instructions.
        if cases.len() == 0 {
            self.emit_edge_copies(cr, cfg, b, mf, def_e);
            let dt = self.lir_to_sb[b.edge_target(def_e) as usize];
            self.emit_jmp(dt);
            self.end_sb(dt, m::NONE_BLK);
            return;
        }
        // First jump from `cur_sb` into a dispatch block so edge trampolines can be created cleanly after `end_sb`.
        // Actually, for `root_sb` we can jump directly if we defer trampoline emission until after `emit_switch_tree`!
        let disp_sb = self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord);
        self.emit_jmp(disp_sb);
        self.end_sb(disp_sb, m::NONE_BLK);
        // Create deduplicated trampoline targets for default + each unique edge.
        let mut uniq_edges = Vector::<u32>::new();
        let mut uniq_tgts = Vector::<u32>::new();
        let def_tgt = self.edge_target_or_tramp(cr, cfg, b, mf, def_e, freq, depth);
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
                found = self.edge_target_or_tramp(cr, cfg, b, mf, e, freq, depth);
                uniq_edges.push(e);
                uniq_tgts.push(found);
            }
            case_tgts.push(found);
        }
        self.begin_sb(disp_sb);
        // Dense switches: use `gc::jump_table_plan` (same heuristic as `x64gen`) to emit `MI_JTBL`
        // (with compact 1-byte `__sc_tab.` rodata tables for span 16..=256).
        let mut jt_es = Vector::<u32>::new();
        let (jt_ok, min_v, span, cover) = gc::jump_table_plan(b, t, bits, &mut jt_es);
        if jt_ok && span <= 1024 {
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
            return;
        }
        self.emit_switch_tree(mf, disp_sb, val_v, bits, sz, &cases, &case_tgts, 0, cases.len(), def_tgt, freq, depth);
    }

    // Lower `O_RET`.
    fn lower_ret(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, t: Inst) {
        let b = cr.b();
        let rl = cr.self_lay.ret;
        let rt = b.pool[b.sig as usize + 2];
        let np = b.pool[b.sig as usize];
        let e0 = b.blocks[0].param_start;
        if rl.kind == ab::L_SRET {
            if (rt & AGG) != 0 {
                // Return the sret pointer in RAX.
                let sret_v = self.param_vreg[(e0 + np) as usize];
                self.emit_copy(x::RAX, sret_v, 8, false);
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
                    // Load each aggregate return part from the return buffer into its physical return reg.
                    let mut part_tmps = Vector::<(u32, u32, u8, bool)>::new();
                    for q in 0..rl.n as u32 {
                        let pa = cr.self_lay.parts[(rl.p0 + q) as usize];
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
                        if pa.v {
                            let mut ld = m::minit(m::MI_FP_LOAD, pa.size);
                            ld.dst = tv;
                            ld.base = m::MEM_RSP;
                            ld.disp = (self.ret_agg_buf_off + pa.off) as i32;
                            ld.fl |= m::MIF_FP;
                            self.emit(ld);
                            part_tmps.push((phys, tv, pa.size, true));
                        } else {
                            self.load_part_gp(mf, tv, m::MEM_RSP, (self.ret_agg_buf_off + pa.off) as i32, pa.size);
                            part_tmps.push((phys, tv, 8, false));
                        }
                        mf.ret_mask |= bit(phys);
                    }
                    for q in 0..part_tmps.len() {
                        let (phys, tv, sz, is_fp) = part_tmps[q];
                        self.emit_copy(phys, tv, sz, is_fp);
                    }
                }
            } else if t.a != VNONE && b.type_of(t.a) == T_I128 {
                if rl.n == 2 {
                    let pa0 = cr.self_lay.parts[rl.p0 as usize];
                    let pa1 = cr.self_lay.parts[(rl.p0 + 1) as usize];
                    self.emit_copy(pa0.reg, self.use_vreg(t.a), 8, false);
                    self.emit_copy(pa1.reg, self.use_vreg_hi(t.a), 8, false);
                    mf.ret_mask |= bit(pa0.reg) | bit(pa1.reg);
                } else {
                    // Win64 C ABI returns T_I128 in XMM0 (16 bytes).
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
                if rl.n == 1 && pa0.v && vec_in_reg(cfg.cpu, vty) && pa0.size as u32 == nb {
                    let phys = m::FP_BASE + pa0.reg as u32;
                    self.emit_copy(phys, self.use_vreg(t.a), nb as u8, true);
                    mf.ret_mask |= bit(phys);
                } else if rl.n == 1 && !pa0.v && nb == 8 && pa0.size == 8 && vec_in_reg(cfg.cpu, vty) {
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
                            ld.disp = soff + pa.off as i32;
                            ld.fl |= m::MIF_FP;
                            self.emit(ld);
                            part_tmps.push((phys, tv, pa.size, true));
                        } else {
                            let tv = mf.new_vreg(false);
                            self.load_part_gp(mf, tv, m::MEM_RSP, soff + pa.off as i32, pa.size);
                            part_tmps.push((phys, tv, 8, false));
                        }
                        mf.ret_mask |= bit(phys);
                    }
                    for q in 0..part_tmps.len() {
                        let (phys, tv, sz, is_fp) = part_tmps[q];
                        self.emit_copy(phys, tv, sz, is_fp);
                    }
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

    // Emit all blocks into `mf` in final linear layout order, remapping block IDs and rebuilding `vreg_def`.
    fn finalize(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn) {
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
                // Move warm->after edge trampolines (`lir_blk == NONE`, single successor in `after`,
                // ends in `MI_JMP`) into `after` so loop-entry phi initializations run after the
                // shrink-wrapped prologue and can hold callee-saved registers without spilling.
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
        // Order staging blocks by `(parent_ord, seq)` so split/trampoline blocks stay right after their owner!
        let mut order = Vector::<u32>::with_capacity(nsb);
        for k in 0..nsb {
            order.push(k as u32);
        }
        // Insertion sort (nearly sorted already: O(n)).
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
        // Copy instructions block-by-block and remap branch targets.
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
        // Remap jump table targets if any exist.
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

    fn lower_asm(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) bool {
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
            let v = b.pool[(t.a + k) as usize];
            out_addrs.push(self.use_vreg(v));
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

    fn lower_intrin(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) bool {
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
        // Virtual-register 2-arg XMM intrinsic (`xmm0, xmm1 -> xmm0`, renamed post-RA via `intrin::vrename`):
        // avoids forced `xmm0`/`xmm1` copies and allows Win64 CSR allocation (`xmm6..xmm15`) without spills.
        if np == 2 && self.inst_vreg[i as usize] != m::NO_REG && lay.ret.kind == ab::L_REG && lay.ret.n == 1 && lay.locs[0].kind == ab::L_REG && lay.locs[0].n == 1 && lay.locs[1].kind == ab::L_REG && lay.locs[1].n == 1 {
            let p0 = lay.parts[lay.locs[0].p0 as usize];
            let p1 = lay.parts[lay.locs[1].p0 as usize];
            let pr = lay.parts[lay.ret.p0 as usize];
            let tx0 = text.as_str();
            let mut extra_clob: u64 = 0;
            let mut j0: usize = 0;
            while j0 < tx0.len() {
                if tx0.byte_at(j0) != b'%' {
                    j0 += 1;
                    continue;
                }
                let st0 = j0 + 1;
                j0 = st0;
                while j0 < tx0.len() {
                    let ch = tx0.byte_at(j0);
                    if !(ch >= b'a' && ch <= b'z' || ch >= b'0' && ch <= b'9') {
                        break;
                    }
                    j0 += 1;
                }
                let r = mir_x64_clobber(tx0.slice(st0, j0));
                if r != place::NOREG {
                    extra_clob |= bit(r);
                }
            }
            let only_xmm01 = (extra_clob & ~(bit(m::FP_BASE) | bit(m::FP_BASE + 1))) == 0;
            let a0_in_reg = !is_vec(b.type_of(b.pool[t.c as usize])) || vec_in_reg(
                cfg.cpu,
                b.type_of(b.pool[t.c as usize]),
            );
            let a1_in_reg = !is_vec(b.type_of(b.pool[(t.c + 1) as usize])) || vec_in_reg(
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
                if pa.v && is_vec(ty) && !vec_in_reg(cfg.cpu, ty) {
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
        let tx = text.as_str();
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
                if pa.v && is_vec(t.ty) && !vec_in_reg(cfg.cpu, t.ty) {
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
        let _ = cfg;
        return true;
    }

    // ---- Complete Hardware SIMD + Lane-by-Lane Vector Lowering ----

    fn load_scalar_lane(self: &mut Self, mf: &mut m::MirFn, off: i32, k: u32, lt: u8, sg: bool, raw: bool) u32 {
        let eb = type_bytes(lt, 8);
        let disp = off + (k * eb) as i32;
        if is_float(lt) && !raw {
            let v = mf.new_vreg(true);
            let mut ld = m::minit(m::MI_FP_LOAD, eb as u8);
            ld.dst = v;
            ld.base = m::MEM_RSP;
            ld.disp = disp;
            ld.fl |= m::MIF_FP;
            self.emit(ld);
            return v;
        }
        let v = mf.new_vreg(false);
        if eb < 8 && sg && !raw {
            let mut ld = m::minit(m::MI_MOVSX_M, 8);
            ld.sub = eb as u8;
            ld.dst = v;
            ld.base = m::MEM_RSP;
            ld.disp = disp;
            self.emit(ld);
        } else {
            let mut ld = m::minit(m::MI_LOAD, eb as u8);
            ld.dst = v;
            ld.base = m::MEM_RSP;
            ld.disp = disp;
            self.emit(ld);
        }
        return v;
    }

    fn store_scalar_lane(self: &mut Self, val: u32, off: i32, k: u32, lt: u8, raw: bool) {
        let eb = type_bytes(lt, 8);
        let disp = off + (k * eb) as i32;
        if is_float(lt) && !raw {
            let mut st = m::minit(m::MI_FP_STORE, eb as u8);
            st.src0 = val;
            st.base = m::MEM_RSP;
            st.disp = disp;
            st.fl |= m::MIF_FP;
            self.emit(st);
        } else {
            let mut st = m::minit(m::MI_STORE, eb as u8);
            st.src0 = val;
            st.base = m::MEM_RSP;
            st.disp = disp;
            self.emit(st);
        }
    }

    fn emit_vec_bin_one(
        self: &mut Self,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        op: u8,
        ty: u8,
        dst: u32,
        va: u32,
        vb: u32,
        sh_imm: u32,
        rhs_splat: bool,
    ) {
        let lt = lane_type(ty);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(ty, 8);
        let is_un = op == O_NEG || op == O_NOT || op == O_FNEG || op == O_FSQRT;
        let is_mulh32 = (op == O_MULHS || op == O_MULHU) && eb == 4 && !is_float(lt);
        let is_mul32_sse2 = op == O_MUL && eb == 4 && nb == 16 && !is_float(lt) && !cfg.avx && !cfg.cpu.sse41;
        let mut clob: u64 = 0;
        let mut fl: u16 = m::MIF_FP;
        if is_mulh32 {
            clob = xsimd::CLOB_V3 | xsimd::CLOB_G1;
            fl |= m::MIF_EARLY_CLOB;
        } else if is_mul32_sse2 {
            clob = xsimd::CLOB_V2;
            fl |= m::MIF_EARLY_CLOB;
        } else if op == O_FNEG {
            clob = xsimd::CLOB_V1 | xsimd::CLOB_G1;
            fl |= m::MIF_EARLY_CLOB;
        } else if op == O_NEG || op == O_NOT {
            clob = xsimd::CLOB_V1;
            fl |= m::MIF_EARLY_CLOB;
        } else if !is_un && !cfg.avx && nb <= 16 && op != O_SHL && op != O_LSHR && op != O_ASHR {
            fl |= m::MIF_TIED;
        }
        let ms = m::MirSimd {
            kind: m::MS_VEC_BIN,
            ty: ty,
            src_ty: ty,
            src_ty2: T_NONE,
            aux: op as u32 | ast::pick(rhs_splat, 0x200u32, 0u32),
            clob: clob,
            imm0: sh_imm,
            imm1: 0,
            w_lo: 0,
            w_len: 0,
        };
        self.emit_simd(mf, ms, nb as u8, dst, va, ast::pick(is_un, m::NO_REG, vb), m::NO_REG, m::NO_REG, fl);
    }

    fn lower_vec_arith(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let b = cr.b();
        let op = t.op;
        let ty = t.ty;
        let lt = lane_type(ty);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(ty, 8);
        let n = lanes(ty);

        if op == O_FMA {
            if vec_in_reg(cfg.cpu, ty) && cfg.cpu.fma {
                let ms = m::MirSimd {
                    kind: m::MS_VEC_FMA,
                    ty: ty,
                    src_ty: ty,
                    src_ty2: T_NONE,
                    aux: 0,
                    clob: 0,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    nb as u8,
                    self.inst_vreg[i as usize],
                    self.use_vreg(t.a),
                    self.use_vreg(t.b),
                    self.use_vreg(t.c),
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                return;
            }
            let oa = self.vec_to_slot(cr, cfg, mf, t.a, ty);
            let ob = self.vec_to_slot(cr, cfg, mf, t.b, ty);
            let oc = self.vec_to_slot(cr, cfg, mf, t.c, ty);
            let od = self.vec_dst_slot(cr, cfg, i, ty);
            for k in 0..n {
                let la = self.load_scalar_lane(mf, oa, k, lt, false, false);
                let lb = self.load_scalar_lane(mf, ob, k, lt, false, false);
                let lc = self.load_scalar_lane(mf, oc, k, lt, false, false);
                let res = mf.new_vreg(true);
                if cfg.cpu.fma {
                    let mut fi = m::minit(m::MI_FMA, eb as u8);
                    fi.dst = res;
                    fi.src0 = lc;
                    fi.src1 = la;
                    fi.base = lb;
                    fi.fl |= m::MIF_FP | m::MIF_TIED;
                    self.emit(fi);
                } else {
                    let prod = mf.new_vreg(true);
                    let mut m0 = m::minit(m::MI_FP_ALU_RR, eb as u8);
                    m0.sub = m::FP_MUL;
                    m0.dst = prod;
                    m0.src0 = la;
                    m0.src1 = lb;
                    m0.fl |= m::MIF_FP | m::MIF_TIED;
                    self.emit(m0);
                    let mut a0 = m::minit(m::MI_FP_ALU_RR, eb as u8);
                    a0.sub = m::FP_ADD;
                    a0.dst = res;
                    a0.src0 = prod;
                    a0.src1 = lc;
                    a0.fl |= m::MIF_FP | m::MIF_TIED;
                    self.emit(a0);
                }
                self.store_scalar_lane(res, od, k, lt, false);
            }
            self.vec_from_slot(cfg, mf, i, ty, od);
            return;
        }

        let sh_imm = if op == O_SHL || op == O_LSHR || op == O_ASHR {
            lv::vec_shift_amount(b, t)
        } else {
            NONE
        };

        // AVX-512 EVEX `{1to16}`/`{1to8}` broadcast-folded scalar load + splat.
        if self.bcst_load[i as usize] != NONE {
            let ld_v = self.bcst_load[i as usize];
            let sp_v = self.bcst_splat[i as usize];
            let reg_v = if t.b == sp_v {
                t.a
            } else {
                t.b
            };
            let lt2 = b.insts[ld_v as usize];
            let mem = self.resolve_addr(cr, mf, lt2.a, lt2.c as i32);
            let ms = m::MirSimd {
                kind: m::MS_VEC_BIN_BCST,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: op,
                clob: 0,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd_mem(mf, ms, nb as u8, self.inst_vreg[i as usize], self.use_vreg(reg_v), mem, m::MIF_FP);
            return;
        }

        // Folded vector load or single-use RIP-relative `wconst` operand (`vaddps [mem]`, `pxor [rip+k]`, `pmulld [rip+k]`).
        if vec_in_reg(cfg.cpu, ty) && nb >= 16 && t.b != VNONE && (op == O_ADD || op == O_SUB || op == O_AND || op == O_OR || op == O_XOR || op == O_FADD || op == O_FSUB || op == O_FMUL || op == O_FDIV || op == O_MUL && (eb == 2 || eb == 4 && (cfg.avx || cfg.cpu.sse41))) && xsimd::vec_bin_reg_of(
            cfg.cpu,
            b,
            t,
        ) {
            let comm = op == O_ADD || op == O_MUL || op == O_AND || op == O_OR || op == O_XOR || op == O_FADD || op == O_FMUL;
            let lb = (t.b & (VPARAM | VFLAG)) == 0 && self.fold_load[t.b as usize] == i;
            let la = !lb && comm && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.fold_load[t.a as usize] == i;
            if lb || la {
                let (ld_v, reg_v) = if lb {
                    (t.b, t.a)
                } else {
                    (t.a, t.b)
                };
                let lt2 = b.insts[ld_v as usize];
                let mem = self.resolve_addr(cr, mf, lt2.a, lt2.c as i32);
                let ms = m::MirSimd {
                    kind: m::MS_VEC_BIN_MEM,
                    ty: ty,
                    src_ty: ty,
                    src_ty2: T_NONE,
                    aux: op,
                    clob: 0,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                let fl = m::MIF_FP | ast::pick(!cfg.avx && nb <= 16, m::MIF_TIED, 0u16);
                self.emit_simd_mem(mf, ms, nb as u8, self.inst_vreg[i as usize], self.use_vreg(reg_v), mem, fl);
                return;
            }
            let cb = (t.b & (VPARAM | VFLAG)) == 0 && b.insts[t.b as usize].op == O_WCONST && !zero_vec(b, t.b);
            let ca = !cb && comm && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_WCONST && !zero_vec(
                b,
                t.a,
            );
            if cb || ca {
                let (wc_v, reg_v) = if cb {
                    (t.b, t.a)
                } else {
                    (t.a, t.b)
                };
                let wt = b.insts[wc_v as usize];
                let wn = (nb / 8).max(2) as usize;
                let mut all1 = true;
                let w_lo = mf.imm_pool.len() as u32;
                for wi in 0..wn {
                    let w = if wi < wt.b as usize {
                        b.words[wt.a as usize + wi]
                    } else {
                        0u64
                    };
                    if w != ~0u64 {
                        all1 = false;
                    }
                    let _ = mf.push_imm(w as i64);
                }
                if !all1 {
                    let ms = m::MirSimd {
                        kind: m::MS_VEC_BIN_MEM,
                        ty: ty,
                        src_ty: ty,
                        src_ty2: T_NONE,
                        aux: op,
                        clob: 0,
                        imm0: 0,
                        imm1: 0,
                        w_lo: w_lo,
                        w_len: wn as u16,
                    };
                    let fl = m::MIF_FP | ast::pick(!cfg.avx && nb <= 16, m::MIF_TIED, 0u16);
                    self.emit_simd_mem(
                        mf,
                        ms,
                        nb as u8,
                        self.inst_vreg[i as usize],
                        self.use_vreg(reg_v),
                        MemOp { base: m::MEM_CONST, idx: m::NO_REG, scale: 0, disp: 0 },
                        fl,
                    );
                    return;
                }
            }
        }

        // Fast 16B SSE2 integer ops via native MI_FP_ALU_RR (keeps full MIR simulator compatibility).
        if nb == 16 && !cfg.avx && !is_float(lt) && vec_in_reg(cfg.cpu, ty) {
            if op == O_ADD || op == O_SUB || op == O_AND || op == O_OR || op == O_XOR {
                let vsub = if op == O_AND {
                    m::FP_PAND
                } else if op == O_OR {
                    m::FP_POR
                } else if op == O_XOR {
                    m::FP_PXOR
                } else if op == O_ADD {
                    if eb == 1 {
                        m::FP_PADDB
                    } else if eb == 2 {
                        m::FP_PADDW
                    } else if eb == 4 {
                        m::FP_PADDD
                    } else {
                        m::FP_PADDQ
                    }
                } else if eb == 1 {
                    m::FP_PSUBB
                } else if eb == 2 {
                    m::FP_PSUBW
                } else if eb == 4 {
                    m::FP_PSUBD
                } else {
                    m::FP_PSUBQ
                };
                self.emit_vec_bin(vsub, self.inst_vreg[i as usize], self.use_vreg(t.a), self.use_vreg(t.b));
                return;
            }
            if op == O_NOT {
                let ones = mf.new_vreg(true);
                let mut oi = m::minit(m::MI_FP_MOVI, 16);
                oi.dst = ones;
                oi.imm_idx = mf.push_imm(-1);
                let _ = mf.push_imm(-1);
                oi.fl |= m::MIF_FP | m::MIF_REMAT;
                mf.vreg_remat[(ones - m::VREG_BASE) as usize] = true;
                self.emit(oi);
                self.emit_vec_bin(m::FP_PXOR, self.inst_vreg[i as usize], self.use_vreg(t.a), ones);
                return;
            }
            if (op == O_SHL || op == O_LSHR || op == O_ASHR) && sh_imm != NONE && eb >= 2 && !(op == O_ASHR && eb == 8) {
                let ssub = if op == O_SHL {
                    if eb == 2 {
                        m::FP_PSLLW_I
                    } else if eb == 4 {
                        m::FP_PSLLD_I
                    } else {
                        m::FP_PSLLQ_I
                    }
                } else if op == O_LSHR {
                    if eb == 2 {
                        m::FP_PSRLW_I
                    } else if eb == 4 {
                        m::FP_PSRLD_I
                    } else {
                        m::FP_PSRLQ_I
                    }
                } else if eb == 2 {
                    m::FP_PSRAW_I
                } else {
                    m::FP_PSRAD_I
                };
                let mut sh = m::minit(m::MI_FP_ALU_RR, 16);
                sh.sub = ssub;
                sh.dst = self.inst_vreg[i as usize];
                sh.src0 = self.use_vreg(t.a);
                sh.disp = sh_imm as i32;
                sh.fl |= m::MIF_FP | m::MIF_TIED;
                self.emit(sh);
                return;
            }
        }

        // Hardware single-register vector op (8B/16B/32B YMM/64B ZMM).
        if vec_in_reg(cfg.cpu, ty) && xsimd::vec_bin_reg_of(cfg.cpu, b, t) {
            let comm = op == O_ADD || op == O_MUL || op == O_AND || op == O_OR || op == O_XOR || op == O_FADD || op == O_FMUL;
            let b_is_splat = t.b != VNONE && (t.b & (VPARAM | VFLAG)) == 0 && b.insts[t.b as usize].op == O_SPLAT;
            let a_is_splat = t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_SPLAT;
            let swap_ab = t.b != VNONE && comm && (a_is_splat && !b_is_splat || !b_is_splat && !cfg.avx && nb <= 16 && self.dies_at(
                t.b,
                i,
            ) && !self.dies_at(t.a, i));
            let (sa, sb, rhs_sp) = if swap_ab {
                (self.use_vreg(t.b), self.use_vreg(t.a), a_is_splat)
            } else {
                (
                    self.use_vreg(t.a),
                    if t.b != VNONE {
                        self.use_vreg(t.b)
                    } else {
                        m::NO_REG
                    },
                    b_is_splat
                )
            };
            self.emit_vec_bin_one(cfg, mf, op, ty, self.inst_vreg[i as usize], sa, sb, sh_imm, rhs_sp);
            return;
        }

        // 32B SSE2 pair: two 16B hardware ops if 16B form exists.
        if vec_is_pair(cfg.cpu, ty) {
            let hty = vec_type(lt, n / 2);
            let mut ht = t;
            ht.ty = hty;
            if xsimd::vec_bin_reg_of(cfg.cpu, b, ht) && !(op == O_SHL || op == O_LSHR || op == O_ASHR) || (op == O_SHL || op == O_LSHR || op == O_ASHR) && sh_imm != NONE && eb >= 2 && !(op == O_ASHR && eb == 8) {
                let vblo = if t.b != VNONE {
                    self.use_vreg(t.b)
                } else {
                    m::NO_REG
                };
                let vbhi = if t.b != VNONE {
                    self.use_vreg_hi(t.b)
                } else {
                    m::NO_REG
                };
                self.emit_vec_bin_one(
                    cfg,
                    mf,
                    op,
                    hty,
                    self.inst_vreg[i as usize],
                    self.use_vreg(t.a),
                    vblo,
                    sh_imm,
                    false,
                );
                self.emit_vec_bin_one(
                    cfg,
                    mf,
                    op,
                    hty,
                    self.inst_vreg_hi[i as usize],
                    self.use_vreg_hi(t.a),
                    vbhi,
                    sh_imm,
                    false,
                );
                return;
            }
        }

        // General scalar lane-by-lane MIR fallback (handles i64 mul, div/rem, non-AVX2 var shift, 64B/128B mem vecs).
        let is_un = op == O_NEG || op == O_NOT || op == O_FNEG || op == O_FSQRT;
        let oa = self.vec_to_slot(cr, cfg, mf, t.a, ty);
        let ob = if !is_un && t.b != VNONE {
            self.vec_to_slot(cr, cfg, mf, t.b, ty)
        } else {
            0i32
        };
        let od = self.vec_dst_slot(cr, cfg, i, ty);
        if is_float(lt) {
            let fsub = if op == O_FADD {
                m::FP_ADD
            } else if op == O_FSUB {
                m::FP_SUB
            } else if op == O_FMUL {
                m::FP_MUL
            } else if op == O_FDIV {
                m::FP_DIV
            } else if op == O_FSQRT {
                m::FP_SQRT
            } else {
                m::FP_NEG
            };
            for k in 0..n {
                let la = self.load_scalar_lane(mf, oa, k, lt, false, false);
                let res = mf.new_vreg(true);
                let mut fi = m::minit(m::MI_FP_ALU_RR, eb as u8);
                fi.sub = fsub;
                fi.dst = res;
                fi.src0 = la;
                if !is_un {
                    fi.src1 = self.load_scalar_lane(mf, ob, k, lt, false, false);
                }
                fi.fl |= m::MIF_FP | ast::pick(op == O_FSQRT, 0u16, m::MIF_TIED);
                self.emit(fi);
                self.store_scalar_lane(res, od, k, lt, false);
            }
            self.vec_from_slot(cfg, mf, i, ty, od);
            return;
        }
        let sg = op == O_ASHR || op == O_SDIV || op == O_SREM || op == O_MULHS;
        for k in 0..n {
            let la = self.load_scalar_lane(mf, oa, k, lt, sg, false);
            let res = mf.new_vreg(false);
            if op == O_NEG || op == O_NOT {
                let mut ui = m::minit(m::MI_UNARY, 8);
                ui.sub = ast::pick(op == O_NEG, x::NEG as u8, x::NOT as u8);
                ui.dst = res;
                ui.src0 = la;
                ui.fl |= m::MIF_TIED | ast::pick(op == O_NEG, m::MIF_WFLAGS, 0u16);
                self.emit(ui);
            } else {
                let lb = self.load_scalar_lane(mf, ob, k, lt, sg, false);
                if op == O_ADD || op == O_SUB || op == O_AND || op == O_OR || op == O_XOR {
                    let mut ai = m::minit(m::MI_ALU_RR, 8);
                    ai.sub = if op == O_ADD {
                        x::ADD as u8
                    } else if op == O_SUB {
                        x::SUB as u8
                    } else if op == O_AND {
                        x::AND as u8
                    } else if op == O_OR {
                        x::OR as u8
                    } else {
                        x::XOR as u8
                    };
                    ai.dst = res;
                    ai.src0 = la;
                    ai.src1 = lb;
                    ai.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(ai);
                } else if op == O_MUL {
                    let mut mi = m::minit(m::MI_IMUL_RR, 8);
                    mi.dst = res;
                    mi.src0 = la;
                    mi.src1 = lb;
                    mi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(mi);
                } else if op == O_MULHS || op == O_MULHU {
                    if eb < 8 {
                        let prod = mf.new_vreg(false);
                        let mut mi = m::minit(m::MI_IMUL_RR, 8);
                        mi.dst = prod;
                        mi.src0 = la;
                        mi.src1 = lb;
                        mi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        self.emit(mi);
                        let mut shi = m::minit(m::MI_SHIFT_RI, 8);
                        shi.sub = x::SHR as u8;
                        shi.dst = res;
                        shi.src0 = prod;
                        shi.imm_idx = mf.push_imm(eb * 8);
                        shi.disp = (eb * 8) as i32;
                        shi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        self.emit(shi);
                    } else {
                        self.emit_copy(x::RAX, la, 8, false);
                        let mut mi = m::minit(m::MI_IDIV, 8);
                        mi.sub = ast::pick(op == O_MULHS, m::DIV_SMUL, m::DIV_UMUL);
                        mi.src0 = lb;
                        mi.fl |= m::MIF_WFLAGS;
                        self.emit(mi);
                        self.emit_copy(res, x::RDX, 8, false);
                    }
                } else if op == O_SHL || op == O_LSHR || op == O_ASHR {
                    let sop = if op == O_SHL {
                        x::SHL as u8
                    } else if op == O_LSHR {
                        x::SHR as u8
                    } else {
                        x::SAR as u8
                    };
                    self.emit_copy(x::RCX, lb, 4, false);
                    let mut shi = m::minit(m::MI_SHIFT_CL, 8);
                    shi.sub = sop;
                    shi.dst = res;
                    shi.src0 = la;
                    shi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(shi);
                } else {
                    let dsub = if op == O_UDIV {
                        m::DIV_UDIV
                    } else if op == O_SDIV {
                        m::DIV_SDIV
                    } else if op == O_UREM {
                        m::DIV_UREM
                    } else {
                        m::DIV_SREM
                    };
                    self.emit_copy(x::RAX, la, 8, false);
                    let mut di = m::minit(m::MI_IDIV, 8);
                    di.sub = dsub;
                    di.src0 = lb;
                    di.fl |= m::MIF_WFLAGS;
                    self.emit(di);
                    self.emit_copy(res, ast::pick(op == O_SDIV || op == O_UDIV, x::RAX, x::RDX), 8, false);
                }
            }
            self.store_scalar_lane(res, od, k, lt, false);
        }
        self.vec_from_slot(cfg, mf, i, ty, od);
    }

    fn lower_vec_vcmp(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let b = cr.b();
        let vt = b.type_of(t.a);
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(vt, 8);
        let fl = is_float(lt);
        if fl && vec_in_reg(cfg.cpu, vt) && nb <= 32 {
            let lb = (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.fold_load[t.b as usize] == i;
            let la = !lb && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.fold_load[t.a as usize] == i;
            if lb || la {
                let fmirror = if t.aux == C_OLT {
                    C_OGT
                } else if t.aux == C_OGT {
                    C_OLT
                } else if t.aux == C_OLE {
                    C_OGE
                } else if t.aux == C_OGE {
                    C_OLE
                } else {
                    t.aux
                };
                let (ld_v, reg_v, eff_cc) = if lb {
                    (t.b, t.a, t.aux)
                } else {
                    (t.a, t.b, fmirror)
                };
                let lt2 = b.insts[ld_v as usize];
                let mem = self.resolve_addr(cr, mf, lt2.a, lt2.c as i32);
                let ms = m::MirSimd {
                    kind: m::MS_VCMP_MEM,
                    ty: t.ty,
                    src_ty: vt,
                    src_ty2: T_NONE,
                    aux: eff_cc,
                    clob: 0,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                let mfl = m::MIF_FP | ast::pick(!cfg.avx && nb <= 16, m::MIF_TIED, 0u16);
                self.emit_simd_mem(mf, ms, nb as u8, self.inst_vreg[i as usize], self.use_vreg(reg_v), mem, mfl);
                return;
            }
        }
        let use_pmin_ord = eb < 8 && (t.aux == C_SGE || t.aux == C_SLE || t.aux == C_UGE || t.aux == C_ULE) && (cfg.cpu.sse41 || eb == 1 && (t.aux == C_UGE || t.aux == C_ULE) || eb == 2 && (t.aux == C_SGE || t.aux == C_SLE));
        if nb == 16 && !cfg.avx && !fl && !use_pmin_ord && vec_in_reg(cfg.cpu, vt) && is_supported_vcmp_cond(eb, t.aux) {
            self.emit_vec_cmp(mf, self.inst_vreg[i as usize], eb, t.aux, self.use_vreg(t.a), self.use_vreg(t.b));
            return;
        }
        if vec_in_reg(cfg.cpu, vt) && (nb >= 32 || fl || eb < 8 || cfg.avx || t.aux == C_EQ || t.aux == C_NE) {
            let ms = m::MirSimd {
                kind: m::MS_VCMP,
                ty: t.ty,
                src_ty: vt,
                src_ty2: T_NONE,
                aux: t.aux,
                clob: xsimd::CLOB_V3 | xsimd::CLOB_G1,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(t.a),
                self.use_vreg(t.b),
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        if vec_is_pair(cfg.cpu, vt) && (fl || eb < 8 || t.aux == C_EQ || t.aux == C_NE) {
            let hvt = vec_type(lt, lanes(vt) / 2);
            let hmt = mask_type(hvt);
            let ms = m::MirSimd {
                kind: m::MS_VCMP,
                ty: hmt,
                src_ty: hvt,
                src_ty2: T_NONE,
                aux: t.aux,
                clob: xsimd::CLOB_V3 | xsimd::CLOB_G1,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                16,
                self.inst_vreg[i as usize],
                self.use_vreg(t.a),
                self.use_vreg(t.b),
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            self.emit_simd(
                mf,
                ms,
                16,
                self.inst_vreg_hi[i as usize],
                self.use_vreg_hi(t.a),
                self.use_vreg_hi(t.b),
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        let oa = self.vec_to_slot(cr, cfg, mf, t.a, vt);
        let ob = self.vec_to_slot(cr, cfg, mf, t.b, vt);
        let od = self.vec_dst_slot(cr, cfg, i, t.ty);
        let ml = lane_type(t.ty);
        let n = lanes(vt);
        let cc = t.aux;
        let sg = cc >= C_SLT && cc <= C_SGE;
        for k in 0..n {
            if fl {
                let la = self.load_scalar_lane(mf, oa, k, lt, false, false);
                let lb = self.load_scalar_lane(mf, ob, k, lt, false, false);
                let msk = mf.new_vreg(false);
                if cc == C_OEQ || cc == C_UNE {
                    let mut cmp = m::minit(m::MI_FP_CMP_RR, eb as u8);
                    cmp.src0 = la;
                    cmp.src1 = lb;
                    cmp.fl |= m::MIF_FP | m::MIF_WFLAGS;
                    self.emit(cmp);
                    let b0 = mf.new_vreg(false);
                    let mut s0 = m::minit(m::MI_SETCC, 1);
                    s0.sub = ast::pick(cc == C_OEQ, x::CC_E as u8, x::CC_NE as u8);
                    s0.dst = b0;
                    s0.fl |= m::MIF_RFLAGS;
                    self.emit(s0);
                    let b1 = mf.new_vreg(false);
                    let mut s1 = m::minit(m::MI_SETCC, 1);
                    s1.sub = ast::pick(cc == C_OEQ, x::CC_NP as u8, x::CC_P as u8);
                    s1.dst = b1;
                    s1.fl |= m::MIF_RFLAGS;
                    self.emit(s1);
                    let mut cb = m::minit(m::MI_ALU_RR, 4);
                    cb.sub = ast::pick(cc == C_OEQ, x::AND as u8, x::OR as u8);
                    cb.dst = msk;
                    cb.src0 = b0;
                    cb.src1 = b1;
                    cb.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(cb);
                } else {
                    let swap = cc == C_OLT || cc == C_OLE;
                    let mut cmp = m::minit(m::MI_FP_CMP_RR, eb as u8);
                    cmp.src0 = ast::pick(swap, lb, la);
                    cmp.src1 = ast::pick(swap, la, lb);
                    cmp.fl |= m::MIF_FP | m::MIF_WFLAGS;
                    self.emit(cmp);
                    let mut s0 = m::minit(m::MI_SETCC, 1);
                    s0.sub = if cc == C_OGT || cc == C_OLT {
                        x::CC_A as u8
                    } else {
                        x::CC_AE as u8
                    };
                    s0.dst = msk;
                    s0.fl |= m::MIF_RFLAGS;
                    self.emit(s0);
                }
                let zx = mf.new_vreg(false);
                self.emit_movzx(zx, msk, 1, 8);
                let neg = mf.new_vreg(false);
                let mut ni = m::minit(m::MI_UNARY, 8);
                ni.sub = x::NEG as u8;
                ni.dst = neg;
                ni.src0 = zx;
                ni.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(ni);
                self.store_scalar_lane(neg, od, k, ml, true);
            } else {
                let la = self.load_scalar_lane(mf, oa, k, lt, sg, false);
                let lb = self.load_scalar_lane(mf, ob, k, lt, sg, false);
                let mut cmp = m::minit(m::MI_CMP_RR, 8);
                cmp.src0 = la;
                cmp.src1 = lb;
                cmp.fl |= m::MIF_WFLAGS;
                self.emit(cmp);
                let b0 = mf.new_vreg(false);
                let mut s0 = m::minit(m::MI_SETCC, 1);
                s0.sub = icond(cc) as u8;
                s0.dst = b0;
                s0.fl |= m::MIF_RFLAGS;
                self.emit(s0);
                let zx = mf.new_vreg(false);
                self.emit_movzx(zx, b0, 1, 8);
                let neg = mf.new_vreg(false);
                let mut ni = m::minit(m::MI_UNARY, 8);
                ni.sub = x::NEG as u8;
                ni.dst = neg;
                ni.src0 = zx;
                ni.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(ni);
                self.store_scalar_lane(neg, od, k, ml, true);
            }
        }
        self.vec_from_slot(cfg, mf, i, t.ty, od);
    }

    fn emit_k1_pred(self: &mut Self, mf: &mut m::MirFn, cc: u16, vt: u8, va: Value, vb: Value) {
        if self.k1_ty == vt && self.k1_cc == cc && self.k1_a == va && self.k1_b == vb {
            return;
        }
        let ms = m::MirSimd {
            kind: m::MS_K1_CMP,
            ty: T_NONE,
            src_ty: vt,
            src_ty2: T_NONE,
            aux: cc,
            clob: 0,
            imm0: 0,
            imm1: 0,
            w_lo: 0,
            w_len: 0,
        };
        self.emit_simd(
            mf,
            ms,
            type_bytes(vt, 8) as u8,
            m::NO_REG,
            self.use_vreg(va),
            self.use_vreg(vb),
            m::NO_REG,
            m::NO_REG,
            m::MIF_FP | m::MIF_VOLATILE,
        );
        self.k1_cc = cc;
        self.k1_a = va;
        self.k1_b = vb;
        self.k1_ty = vt;
    }

    fn lower_vec_vsel(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let b = cr.b();
        let ty = t.ty;
        let nb = type_bytes(ty, 8);
        if self.vsel_kcmp[i as usize] != NONE {
            let ct = b.insts[self.vsel_kcmp[i as usize] as usize];
            self.emit_k1_pred(mf, ct.aux, b.type_of(ct.a), ct.a, ct.b);
            let ms = m::MirSimd {
                kind: m::MS_VSEL,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: 2,
                clob: 0,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                m::NO_REG,
                self.use_vreg(t.b),
                self.use_vreg(t.c),
                m::NO_REG,
                m::MIF_FP | m::MIF_VOLATILE,
            );
            return;
        }
        if self.addsub_fsub[i as usize] != NONE {
            let st = b.insts[self.addsub_fsub[i as usize] as usize];
            let ms = m::MirSimd {
                kind: m::MS_VEC_BIN,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: 0x100,
                clob: 0,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            let fl = m::MIF_FP | ast::pick(!cfg.avx && nb <= 16, m::MIF_TIED, 0u16);
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(st.a),
                self.use_vreg(st.b),
                m::NO_REG,
                m::NO_REG,
                fl,
            );
            return;
        }
        if nb == 16 && !cfg.avx && vec_in_reg(cfg.cpu, ty) {
            let vm = self.use_vreg(t.a);
            let va = self.use_vreg(t.b);
            let vb = self.use_vreg(t.c);
            let t1 = mf.new_vreg(true);
            self.emit_vec_bin(m::FP_PAND, t1, vm, va);
            let t2 = mf.new_vreg(true);
            self.emit_vec_bin(m::FP_PANDN, t2, vm, vb);
            self.emit_vec_bin(m::FP_POR, self.inst_vreg[i as usize], t1, t2);
            return;
        }
        if cfg.cpu.vector >= 32 && (nb == 16 || nb == 32) && vec_in_reg(cfg.cpu, ty) {
            let mut ma = t.a;
            while ma != VNONE && (ma & (VPARAM | VFLAG)) == 0 && b.insts[ma as usize].op == O_BITCAST {
                ma = b.insts[ma as usize].a;
            }
            if ma != VNONE && (ma & (VPARAM | VFLAG)) == 0 && b.insts[ma as usize].op == O_WCONST {
                let mt = b.insts[ma as usize];
                let nw = mt.b as usize;
                if nw * 8 == nb as usize {
                    let mut ok32 = true;
                    let mut imm: u32 = 0;
                    for wi in 0..nw {
                        let w = b.words[mt.a as usize + wi];
                        let lo32 = w & 0xFFFFFFFFu64;
                        let hi32 = w >> 32;
                        if lo32 != 0 && lo32 != 0xFFFFFFFFu64 || hi32 != 0 && hi32 != 0xFFFFFFFFu64 {
                            ok32 = false;
                            break;
                        }
                        if lo32 != 0 {
                            imm |= 1u32 << (wi * 2) as u32;
                        }
                        if hi32 != 0 {
                            imm |= 1u32 << (wi * 2 + 1) as u32;
                        }
                    }
                    if ok32 {
                        let ms = m::MirSimd {
                            kind: m::MS_VSEL,
                            ty: ty,
                            src_ty: b.type_of(t.a),
                            src_ty2: T_NONE,
                            aux: 4,
                            clob: ast::pick(cfg.cpu.vector == 64, xsimd::CLOB_G1, 0u64),
                            imm0: imm,
                            imm1: 0,
                            w_lo: 0,
                            w_len: 0,
                        };
                        self.emit_simd(
                            mf,
                            ms,
                            nb as u8,
                            self.inst_vreg[i as usize],
                            m::NO_REG,
                            self.use_vreg(t.b),
                            self.use_vreg(t.c),
                            m::NO_REG,
                            m::MIF_FP,
                        );
                        return;
                    }
                }
            }
        }
        let is_lm = lane_mask(b, t.a, lv::MASK_DEPTH);
        if vec_in_reg(cfg.cpu, ty) {
            let clob = if nb == 64 || (nb == 32 || cfg.avx) && is_lm {
                0u64
            } else {
                xsimd::CLOB_V1
            };
            let ms = m::MirSimd {
                kind: m::MS_VSEL,
                ty: ty,
                src_ty: b.type_of(t.a),
                src_ty2: T_NONE,
                aux: is_lm as u32,
                clob: clob,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(t.a),
                self.use_vreg(t.b),
                self.use_vreg(t.c),
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        if vec_is_pair(cfg.cpu, ty) {
            let hty = vec_type(lane_type(ty), lanes(ty) / 2);
            let ms = m::MirSimd {
                kind: m::MS_VSEL,
                ty: hty,
                src_ty: mask_type(hty),
                src_ty2: T_NONE,
                aux: is_lm as u32,
                clob: xsimd::CLOB_V1,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                16,
                self.inst_vreg[i as usize],
                self.use_vreg(t.a),
                self.use_vreg(t.b),
                self.use_vreg(t.c),
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            self.emit_simd(
                mf,
                ms,
                16,
                self.inst_vreg_hi[i as usize],
                self.use_vreg_hi(t.a),
                self.use_vreg_hi(t.b),
                self.use_vreg_hi(t.c),
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        let om = self.vec_to_slot(cr, cfg, mf, t.a, b.type_of(t.a));
        let oa = self.vec_to_slot(cr, cfg, mf, t.b, ty);
        let ob = self.vec_to_slot(cr, cfg, mf, t.c, ty);
        let od = self.vec_dst_slot(cr, cfg, i, ty);
        let lt = lane_type(ty);
        for k in 0..lanes(ty) {
            let lm = self.load_scalar_lane(mf, om, k, lt, false, true);
            let la = self.load_scalar_lane(mf, oa, k, lt, false, true);
            let lb = self.load_scalar_lane(mf, ob, k, lt, false, true);
            let x1 = mf.new_vreg(false);
            let mut i1 = m::minit(m::MI_ALU_RR, 8);
            i1.sub = x::XOR as u8;
            i1.dst = x1;
            i1.src0 = la;
            i1.src1 = lb;
            i1.fl |= m::MIF_TIED | m::MIF_WFLAGS;
            self.emit(i1);
            let x2 = mf.new_vreg(false);
            let mut i2 = m::minit(m::MI_ALU_RR, 8);
            i2.sub = x::AND as u8;
            i2.dst = x2;
            i2.src0 = x1;
            i2.src1 = lm;
            i2.fl |= m::MIF_TIED | m::MIF_WFLAGS;
            self.emit(i2);
            let x3 = mf.new_vreg(false);
            let mut i3 = m::minit(m::MI_ALU_RR, 8);
            i3.sub = x::XOR as u8;
            i3.dst = x3;
            i3.src0 = x2;
            i3.src1 = lb;
            i3.fl |= m::MIF_TIED | m::MIF_WFLAGS;
            self.emit(i3);
            self.store_scalar_lane(x3, od, k, lt, true);
        }
        self.vec_from_slot(cfg, mf, i, ty, od);
    }

    fn lower_vec_lane(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let b = cr.b();
        if t.op == O_VINSERT {
            let ty = t.ty;
            let lt = lane_type(ty);
            let eb = type_bytes(lt, 8);
            let nb = type_bytes(ty, 8);
            let fl = is_float(lt);
            if vec_is_pair(cfg.cpu, ty) && !fl && (eb == 2 || cfg.cpu.sse41) {
                let half = 16u32 / eb;
                let lane = t.aux as u32;
                let slo = self.use_vreg(t.a);
                let shi = self.use_vreg_hi(t.a);
                let dlo = self.inst_vreg[i as usize];
                let dhi = self.inst_vreg_hi[i as usize];
                let mut ins = m::minit(m::MI_FP_ALU_RR, eb as u8);
                ins.sub = m::FP_PINSR;
                ins.src1 = self.use_vreg(t.b);
                ins.fl |= m::MIF_FP | m::MIF_TIED;
                if lane < half {
                    ins.dst = dlo;
                    ins.src0 = slo;
                    ins.disp = lane as i32;
                    self.emit(ins);
                    self.emit_copy(dhi, shi, 16, true);
                } else {
                    self.emit_copy(dlo, slo, 16, true);
                    ins.dst = dhi;
                    ins.src0 = shi;
                    ins.disp = (lane - half) as i32;
                    self.emit(ins);
                }
                return;
            }
            if vec_in_reg(cfg.cpu, ty) && nb <= 16 {
                if t.aux == 0 && (eb == 4 || eb == 8) && (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.fold_load[t.b as usize] == i {
                    let lt2 = b.insts[t.b as usize];
                    let mem = self.resolve_addr(cr, mf, lt2.a, lt2.c as i32);
                    let mut ld = m::minit(m::MI_FP_LOAD, eb as u8);
                    ld.dst = self.inst_vreg[i as usize];
                    ld.base = mem.base;
                    ld.idx = mem.idx;
                    ld.scale = mem.scale;
                    ld.disp = mem.disp;
                    ld.fl |= m::MIF_FP;
                    self.emit(ld);
                    return;
                }
                if !fl && (eb == 2 || cfg.cpu.sse41) {
                    let mut ins = m::minit(m::MI_FP_ALU_RR, eb as u8);
                    ins.sub = m::FP_PINSR;
                    ins.dst = self.inst_vreg[i as usize];
                    ins.src0 = self.use_vreg(t.a);
                    ins.src1 = self.use_vreg(t.b);
                    ins.disp = t.aux;
                    ins.fl |= m::MIF_FP | m::MIF_TIED;
                    self.emit(ins);
                    return;
                }
                if fl && (lt == T_F64 || t.aux == 0 || cfg.cpu.sse41) {
                    let ms = m::MirSimd {
                        kind: m::MS_VINSERT,
                        ty: ty,
                        src_ty: lt,
                        src_ty2: T_NONE,
                        aux: t.aux,
                        clob: 0,
                        imm0: 0,
                        imm1: 0,
                        w_lo: 0,
                        w_len: 0,
                    };
                    self.emit_simd(
                        mf,
                        ms,
                        nb as u8,
                        self.inst_vreg[i as usize],
                        self.use_vreg(t.a),
                        self.use_vreg(t.b),
                        m::NO_REG,
                        m::NO_REG,
                        m::MIF_FP | m::MIF_TIED,
                    );
                    return;
                }
            }
            if vec_in_reg(cfg.cpu, ty) && nb > 16 && (fl && (lt == T_F64 || t.aux == 0 || cfg.cpu.sse41) || !fl && (eb == 2 || cfg.cpu.sse41)) {
                let ms = m::MirSimd {
                    kind: m::MS_VINSERT,
                    ty: ty,
                    src_ty: lt,
                    src_ty2: T_NONE,
                    aux: t.aux,
                    clob: xsimd::CLOB_V2,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    nb as u8,
                    self.inst_vreg[i as usize],
                    self.use_vreg(t.a),
                    self.use_vreg(t.b),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                return;
            }
            let od = self.vec_dst_slot(cr, cfg, i, ty);
            self.store_vec_to_mem(cfg, mf, t.a, ty, MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: od }, 0);
            self.store_scalar_lane(self.use_vreg(t.b), od, t.aux, lt, false);
            self.vec_from_slot(cfg, mf, i, ty, od);
            return;
        }
        // O_VEXTRACT
        let vt = b.type_of(t.a);
        let lt = t.ty;
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(vt, 8);
        let fl = is_float(lt);
        if vec_is_pair(cfg.cpu, vt) && (fl || eb >= 2 || cfg.cpu.sse41) {
            let half = 16u32 / eb;
            let raw_lane = t.aux as u32;
            let is_hi = raw_lane >= half;
            let lane = if is_hi {
                raw_lane - half
            } else {
                raw_lane
            };
            let vec = if is_hi {
                self.use_vreg_hi(t.a)
            } else {
                self.use_vreg(t.a)
            };
            let dst = self.inst_vreg[i as usize];
            if fl && lane == 0 {
                self.emit_copy(dst, vec, eb as u8, true);
                return;
            }
            if !fl && lane == 0 && (eb == 4 || eb == 8) {
                let mut ex = m::minit(m::MI_FP_CVT, eb as u8);
                ex.sub = m::CVT_XMM_GP;
                ex.dst = dst;
                ex.src0 = vec;
                ex.fl |= m::MIF_FP;
                self.emit(ex);
                return;
            }
            if !fl && (eb == 2 || cfg.cpu.sse41) {
                let mut ex = m::minit(m::MI_FP_CVT, eb as u8);
                ex.sub = m::CVT_VEXTRACT;
                ex.dst = dst;
                ex.src0 = vec;
                ex.disp = lane as i32;
                ex.fl |= m::MIF_FP;
                self.emit(ex);
                return;
            }
            let clob = if !fl && lane != 0 && eb >= 4 && !cfg.cpu.sse41 {
                xsimd::CLOB_V1
            } else {
                0u64
            };
            let ms = m::MirSimd {
                kind: m::MS_VEXTRACT,
                ty: lt,
                src_ty: vec_type(lt, half),
                src_ty2: T_NONE,
                aux: lane,
                clob: clob,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                eb as u8,
                dst,
                vec,
                m::NO_REG,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | ast::pick(clob != 0, m::MIF_EARLY_CLOB, 0u16),
            );
            return;
        }
        if vec_in_reg(cfg.cpu, vt) && nb <= 16 && (fl || eb >= 2 || cfg.cpu.sse41) {
            let dst = self.inst_vreg[i as usize];
            let vec = self.use_vreg(t.a);
            let lane = t.aux as u32;
            if fl && lane == 0 {
                self.emit_copy(dst, vec, eb as u8, true);
                return;
            }
            if !fl && lane == 0 && (eb == 4 || eb == 8) {
                let mut ex = m::minit(m::MI_FP_CVT, eb as u8);
                ex.sub = m::CVT_XMM_GP;
                ex.dst = dst;
                ex.src0 = vec;
                ex.fl |= m::MIF_FP;
                self.emit(ex);
                return;
            }
            if !fl && (eb == 2 || cfg.cpu.sse41) {
                let mut ex = m::minit(m::MI_FP_CVT, eb as u8);
                ex.sub = m::CVT_VEXTRACT;
                ex.dst = dst;
                ex.src0 = vec;
                ex.disp = lane as i32;
                ex.fl |= m::MIF_FP;
                self.emit(ex);
                return;
            }
            let clob = if !fl && lane != 0 && eb >= 4 && !cfg.cpu.sse41 {
                xsimd::CLOB_V1
            } else {
                0u64
            };
            let ms = m::MirSimd {
                kind: m::MS_VEXTRACT,
                ty: lt,
                src_ty: vt,
                src_ty2: T_NONE,
                aux: lane,
                clob: clob,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                eb as u8,
                dst,
                vec,
                m::NO_REG,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | ast::pick(clob != 0, m::MIF_EARLY_CLOB, 0u16),
            );
            return;
        }
        if vec_in_reg(cfg.cpu, vt) && nb > 16 && (fl || eb >= 2 || cfg.cpu.sse41) {
            let ms = m::MirSimd {
                kind: m::MS_VEXTRACT,
                ty: lt,
                src_ty: vt,
                src_ty2: T_NONE,
                aux: t.aux,
                clob: xsimd::CLOB_V1,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                eb as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(t.a),
                m::NO_REG,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        let oa = self.vec_to_slot(cr, cfg, mf, t.a, vt);
        let disp = oa + (t.aux as u32 * eb) as i32;
        if fl {
            let mut ld = m::minit(m::MI_FP_LOAD, eb as u8);
            ld.dst = self.inst_vreg[i as usize];
            ld.base = m::MEM_RSP;
            ld.disp = disp;
            ld.fl |= m::MIF_FP;
            self.emit(ld);
        } else {
            let mut ld = m::minit(m::MI_LOAD, eb as u8);
            ld.dst = self.inst_vreg[i as usize];
            ld.base = m::MEM_RSP;
            ld.disp = disp;
            self.emit(ld);
        }
    }

    fn lower_vec_zip(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let ty = t.ty;
        let lt = lane_type(ty);
        let nb = type_bytes(ty, 8);
        let n = lanes(ty);
        if t.op == O_VUNZIP && vec_in_reg(cfg.cpu, ty) && nb >= 16 {
            // SSE `eb < 4` unzip (`packssdw`/`packsswb`) always uses `SV0` (`xmm3`) as scratch,
            // so only `eb >= 4` (`shufps`/`punpck*qdq`) is `SV0`-free under `!cfg.avx && nb <= 16`.
            let sse_tied = !cfg.avx && nb <= 16 && type_bytes(lt, 8) >= 4;
            let ms = m::MirSimd {
                kind: m::MS_VUNZIP,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: (t.aux != 0) as u32,
                clob: ast::pick(sse_tied, 0u64, xsimd::CLOB_V1),
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(t.a),
                self.use_vreg(t.b),
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | ast::pick(sse_tied, m::MIF_TIED, m::MIF_EARLY_CLOB),
            );
            return;
        }
        if (t.op == O_VZIPLO || t.op == O_VZIPHI) && vec_in_reg(cfg.cpu, ty) {
            let sse_tied = !cfg.avx && nb <= 16;
            let ms = m::MirSimd {
                kind: m::MS_VZIP,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: (t.op == O_VZIPHI) as u32,
                clob: ast::pick(nb == 64, xsimd::CLOB_V2, ast::pick(sse_tied, 0u64, xsimd::CLOB_V1)),
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(t.a),
                self.use_vreg(t.b),
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | ast::pick(sse_tied, m::MIF_TIED, m::MIF_EARLY_CLOB),
            );
            return;
        }
        let oa = self.vec_to_slot(cr, cfg, mf, t.a, ty);
        let ob = self.vec_to_slot(cr, cfg, mf, t.b, ty);
        let od = self.vec_dst_slot(cr, cfg, i, ty);
        if t.op == O_VUNZIP {
            for k in 0..n {
                let j = 2 * k + t.aux as u32;
                let v = if j < n {
                    self.load_scalar_lane(mf, oa, j, lt, false, true)
                } else {
                    self.load_scalar_lane(mf, ob, j - n, lt, false, true)
                };
                self.store_scalar_lane(v, od, k, lt, true);
            }
        } else {
            let h = ast::pick(t.op == O_VZIPHI, n / 2, 0u32);
            for k in 0..n / 2 {
                let va = self.load_scalar_lane(mf, oa, h + k, lt, false, true);
                self.store_scalar_lane(va, od, 2 * k, lt, true);
                let vb = self.load_scalar_lane(mf, ob, h + k, lt, false, true);
                self.store_scalar_lane(vb, od, 2 * k + 1, lt, true);
            }
        }
        self.vec_from_slot(cfg, mf, i, ty, od);
    }

    fn lower_vec_conv(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let b = cr.b();
        let ft = b.type_of(t.a);
        let tt = t.ty;
        if self.mask_narrow_a[i as usize] != VNONE {
            let ms = m::MirSimd {
                kind: m::MS_VCONV,
                ty: tt,
                src_ty: ft,
                src_ty2: T_NONE,
                aux: 1u32 << 25,
                clob: xsimd::CLOB_V2,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                16,
                self.inst_vreg[i as usize],
                self.use_vreg(self.mask_narrow_a[i as usize]),
                self.use_vreg(self.mask_narrow_b[i as usize]),
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        if xsimd::conv_reg_of(cfg.cpu, b, t) && vec_in_reg(cfg.cpu, ft) && vec_in_reg(cfg.cpu, tt) {
            let is_lm = lane_mask(b, t.a, lv::MASK_DEPTH);
            let ms = m::MirSimd {
                kind: m::MS_VCONV,
                ty: tt,
                src_ty: ft,
                src_ty2: T_NONE,
                aux: t.op as u32 | t.aux as u32 << 8 | is_lm as u32 << 24,
                clob: xsimd::CLOB_V3 | xsimd::CLOB_G1,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(tt, 8) as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(t.a),
                m::NO_REG,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        let fl = lane_type(ft);
        let tl = lane_type(tt);
        let fb = type_bytes(fl, 8) as u8;
        let tb = type_bytes(tl, 8) as u8;
        let op = t.op;
        let oa = self.vec_to_slot(cr, cfg, mf, t.a, ft);
        let od = self.vec_dst_slot(cr, cfg, i, tt);
        for k in 0..lanes(tt) {
            let sg_in = op == O_SEXT || op == O_SITOFP;
            let sv = self.load_scalar_lane(mf, oa, k, fl, sg_in, false);
            if op == O_SEXT || op == O_ZEXT || op == O_TRUNC {
                self.store_scalar_lane(sv, od, k, tl, false);
            } else if op == O_FPEXT || op == O_FPTRUNC {
                let rv = mf.new_vreg(true);
                let mut cvt = m::minit(m::MI_FP_CVT, tb);
                cvt.sub = ast::pick(op == O_FPEXT, m::CVT_F32_F64, m::CVT_F64_F32);
                cvt.scale = fb;
                cvt.dst = rv;
                cvt.src0 = sv;
                cvt.fl |= m::MIF_FP;
                self.emit(cvt);
                self.store_scalar_lane(rv, od, k, tl, false);
            } else if op == O_SITOFP || op == O_UITOFP {
                let rv = mf.new_vreg(true);
                let mut cvt = m::minit(m::MI_FP_CVT, tb);
                cvt.sub = if op == O_SITOFP || fb < 8 {
                    m::CVT_SI2F
                } else {
                    m::CVT_UI2F
                };
                cvt.scale = 8;
                cvt.dst = rv;
                cvt.src0 = sv;
                cvt.fl |= m::MIF_FP | ast::pick(cvt.sub == m::CVT_UI2F, m::MIF_WFLAGS, 0u16);
                self.emit(cvt);
                self.store_scalar_lane(rv, od, k, tl, false);
            } else {
                let rv = mf.new_vreg(false);
                let mut cvt = m::minit(m::MI_FP_CVT, tb);
                cvt.sub = ast::pick(op == O_FPTOSI, m::CVT_F2SI, m::CVT_F2UI);
                cvt.scale = fb;
                cvt.disp = ast::pick(t.aux != CV_UNCHECKED, 1i32, 0i32);
                cvt.dst = rv;
                cvt.src0 = sv;
                cvt.fl |= m::MIF_FP | m::MIF_WFLAGS;
                self.emit(cvt);
                self.store_scalar_lane(rv, od, k, tl, false);
            }
        }
        self.vec_from_slot(cfg, mf, i, tt, od);
    }

    fn lower_vec_widen(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let b = cr.b();
        let ty = t.ty;
        let nb = type_bytes(ty, 8);
        if t.op == O_VSUMW {
            let zero = zero_vec(b, t.a);
            if xsimd::sumw_reg_of(cfg.cpu, b, t) && vec_in_reg(cfg.cpu, b.type_of(t.b)) {
                let ms = m::MirSimd {
                    kind: m::MS_VSUMW,
                    ty: ty,
                    src_ty: b.type_of(t.b),
                    src_ty2: T_NONE,
                    aux: zero as u32,
                    clob: xsimd::CLOB_V3,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    nb as u8,
                    self.inst_vreg[i as usize],
                    ast::pick(zero, m::NO_REG, self.use_vreg(t.a)),
                    self.use_vreg(t.b),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | ast::pick(zero, m::MIF_EARLY_CLOB, m::MIF_TIED),
                );
                return;
            }
            let nt = b.type_of(t.b);
            let oa = if zero {
                0i32
            } else {
                self.vec_to_slot(cr, cfg, mf, t.a, ty)
            };
            let ob = self.vec_to_slot(cr, cfg, mf, t.b, nt);
            let od = self.vec_dst_slot(cr, cfg, i, ty);
            let lt = lane_type(ty);
            let n = lanes(ty);
            let g = lanes(nt) / n;
            for k in 0..n {
                let mut acc = mf.new_vreg(false);
                if zero {
                    self.emit_movi(mf, acc, 0, 4, false);
                } else {
                    acc = self.load_scalar_lane(mf, oa, k, lt, false, false);
                }
                for j in 0..g {
                    let lv_r = self.load_scalar_lane(mf, ob, k * g + j, lane_type(nt), false, false);
                    let nxt = mf.new_vreg(false);
                    let mut ad = m::minit(m::MI_ALU_RR, 8);
                    ad.sub = x::ADD as u8;
                    ad.dst = nxt;
                    ad.src0 = acc;
                    ad.src1 = lv_r;
                    ad.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(ad);
                    acc = nxt;
                }
                self.store_scalar_lane(acc, od, k, lt, false);
            }
            self.vec_from_slot(cfg, mf, i, ty, od);
            return;
        }
        if t.op == O_VMULW {
            let nt = b.type_of(t.a);
            if xsimd::mulw_reg_of(cfg.cpu, b, t) && vec_in_reg(cfg.cpu, ty) && vec_in_reg(cfg.cpu, nt) {
                let ms = m::MirSimd {
                    kind: m::MS_VMULW,
                    ty: ty,
                    src_ty: nt,
                    src_ty2: T_NONE,
                    aux: t.aux,
                    clob: xsimd::CLOB_V3,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    nb as u8,
                    self.inst_vreg[i as usize],
                    self.use_vreg(t.a),
                    self.use_vreg(t.b),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                return;
            }
            let sg = (t.aux & MULW_SIGNED) != 0;
            let hi = (t.aux & MULW_HIGH) != 0;
            let oa = self.vec_to_slot(cr, cfg, mf, t.a, nt);
            let ob = self.vec_to_slot(cr, cfg, mf, t.b, nt);
            let od = self.vec_dst_slot(cr, cfg, i, ty);
            let lt = lane_type(ty);
            let n = lanes(ty);
            let h = ast::pick(hi, n, 0u32);
            for k in 0..n {
                let la = self.load_scalar_lane(mf, oa, h + k, lane_type(nt), sg, false);
                let lb = self.load_scalar_lane(mf, ob, h + k, lane_type(nt), sg, false);
                let res = mf.new_vreg(false);
                let mut mi = m::minit(m::MI_IMUL_RR, 8);
                mi.dst = res;
                mi.src0 = la;
                mi.src1 = lb;
                mi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(mi);
                self.store_scalar_lane(res, od, k, lt, false);
            }
            self.vec_from_slot(cfg, mf, i, ty, od);
            return;
        }
        // O_VDOT
        let nt = b.type_of(t.b);
        let sg = (t.aux & DOT_SIGNED) != 0;
        let zero = zero_vec(b, t.a);
        if xsimd::dot_reg_of(cfg.cpu, b, t) && vec_in_reg(cfg.cpu, ty) && vec_in_reg(cfg.cpu, nt) {
            let eb = type_bytes(lane_type(nt), 8);
            let mut vb = t.b;
            let mut vc = t.c;
            let mut mode: u32 = 0;
            if eb == 1 {
                let (cb, kb) = const_byte_vec(b, t.b);
                let (cc, kc) = const_byte_vec(b, t.c);
                let b_i7 = cb && kb <= 127;
                let c_i7 = cc && kc <= 127;
                if cfg.cpu.vnni && (b_i7 || c_i7) {
                    mode = 1;
                    if sg && !b_i7 || !sg && !c_i7 {
                        vb = t.c;
                        vc = t.b;
                    }
                } else {
                    let b_fast = cb && kb <= ast::pick(sg, 127u8, 64u8);
                    let c_fast = cc && kc <= ast::pick(sg, 127u8, 64u8);
                    if cfg.cpu.vtbl && (b_fast || c_fast) {
                        mode = 2;
                        if sg && !b_fast || !sg && !c_fast {
                            vb = t.c;
                            vc = t.b;
                        }
                    }
                }
            }
            let ms = m::MirSimd {
                kind: m::MS_VDOT,
                ty: ty,
                src_ty: nt,
                src_ty2: T_NONE,
                aux: sg as u32 | zero as u32 << 1 | mode << 8,
                clob: xsimd::CLOB_V3,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                ast::pick(zero && mode != 1, m::NO_REG, self.use_vreg(t.a)),
                self.use_vreg(vb),
                self.use_vreg(vc),
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        let oa = self.vec_to_slot(cr, cfg, mf, t.a, ty);
        let ob = self.vec_to_slot(cr, cfg, mf, t.b, nt);
        let oc = self.vec_to_slot(cr, cfg, mf, t.c, nt);
        let od = self.vec_dst_slot(cr, cfg, i, ty);
        let lt = lane_type(ty);
        let n = lanes(ty);
        let g = lanes(nt) / n;
        for k in 0..n {
            let mut acc = self.load_scalar_lane(mf, oa, k, lt, false, false);
            for j in 0..g {
                let lb = self.load_scalar_lane(mf, ob, k * g + j, lane_type(nt), sg, false);
                let lc = self.load_scalar_lane(mf, oc, k * g + j, lane_type(nt), sg, false);
                let pr = mf.new_vreg(false);
                let mut mi = m::minit(m::MI_IMUL_RR, 8);
                mi.dst = pr;
                mi.src0 = lb;
                mi.src1 = lc;
                mi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(mi);
                let nxt = mf.new_vreg(false);
                let mut ad = m::minit(m::MI_ALU_RR, 8);
                ad.sub = x::ADD as u8;
                ad.dst = nxt;
                ad.src0 = acc;
                ad.src1 = pr;
                ad.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(ad);
                acc = nxt;
            }
            self.store_scalar_lane(acc, od, k, lt, false);
        }
        self.vec_from_slot(cfg, mf, i, ty, od);
    }

    fn lower_vec_vop(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let b = cr.b();
        let mut ops: [Value; 4] = [VNONE, VNONE, VNONE, VNONE];
        let mut tys: [u8; 4] = [T_NONE, T_NONE, T_NONE, T_NONE];
        let (code, sg) = gc::vop_unpack(cr, t, &mut ops, &mut tys);
        let c = (code - core::OP_SIMD) as u8;
        let rule = core::simd_op(c).rule;
        let ty = t.ty;

        if c == core::SIMD_BSWAP && t.b == 1 && is_vec(ty) && type_bytes(ty, 8) >= 16 && vec_in_reg(cfg.cpu, ty) {
            let nb = type_bytes(ty, 8);
            let ms = m::MirSimd {
                kind: m::MS_VOP_IDIOM,
                ty: ty,
                src_ty: tys[0],
                src_ty2: T_NONE,
                aux: c as u32 | 1u32 << 16,
                clob: xsimd::CLOB_V2,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                m::NO_REG,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        let pp = lv::classify_perm(b, t);
        if pp.kind != lv::PK_NONE && xsimd::perm_reg_of(cfg.cpu, b, t) && vec_in_reg(cfg.cpu, ty) {
            let nb = type_bytes(ty, 8);
            let eb = type_bytes(lane_type(ty), 8);
            if pp.kind == lv::PK_ID {
                self.emit_copy(self.inst_vreg[i as usize], self.use_vreg(ops[pp.src as usize]), nb as u8, true);
                return;
            }
            if pp.kind == lv::PK_ZIP && (pp.arg == lv::PZIP_LO || pp.arg == lv::PZIP_HI) {
                let ms = m::MirSimd {
                    kind: m::MS_VZIP,
                    ty: ty,
                    src_ty: ty,
                    src_ty2: T_NONE,
                    aux: (pp.arg == lv::PZIP_HI) as u32,
                    clob: ast::pick(nb == 64, xsimd::CLOB_V2, xsimd::CLOB_V1),
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    nb as u8,
                    self.inst_vreg[i as usize],
                    self.use_vreg(ops[pp.src as usize]),
                    self.use_vreg(ops[pp.src2 as usize]),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                return;
            }
            if pp.kind == lv::PK_ZIP && eb == 4 {
                let ms = m::MirSimd {
                    kind: m::MS_VUNZIP,
                    ty: ty,
                    src_ty: ty,
                    src_ty2: T_NONE,
                    aux: (pp.arg == lv::PUZP_HI) as u32,
                    clob: xsimd::CLOB_V1,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    nb as u8,
                    self.inst_vreg[i as usize],
                    self.use_vreg(ops[pp.src as usize]),
                    self.use_vreg(ops[pp.src2 as usize]),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                return;
            }
            let n = lanes(ty);
            let mut w_lo: u32 = 0;
            let mut w_len: u16 = 0;
            let mut imm0: u64 = pp.arg;
            let mut s0 = self.use_vreg(ops[pp.src as usize]);
            let mut s1 = m::NO_REG;
            let mut s2 = m::NO_REG;
            let mut clob: u64 = 0;
            let need_pshufb1 = pp.kind == lv::PK_DUP && nb < 32 && !(eb == 4 || eb == 8 || eb == 2 && nb == 16) || pp.kind == lv::PK_REV && eb < 2 || pp.kind == lv::PK_TBL1 && nb < 32 && !(nb == 16 && eb == 4) || pp.kind == lv::PK_ZIP && pp.src == pp.src2;
            let need_pshufb2 = pp.kind == lv::PK_TBL2 || pp.kind == lv::PK_ZIP && pp.src != pp.src2;
            if pp.kind == lv::PK_DUP && nb >= 32 {
                clob = xsimd::CLOB_V1;
            } else if pp.kind == lv::PK_ROT {
                s1 = if pp.src2 != pp.src {
                    self.use_vreg(ops[pp.src2 as usize])
                } else {
                    m::NO_REG
                };
                clob = xsimd::CLOB_V2;
            } else if pp.kind == lv::PK_TBL1 && (nb == 16 && eb == 4 || nb == 32 && eb == 8) {
                let mut imm: u32 = 0;
                for m_i in 0..4u32 {
                    imm |= b.pool[(t.c + 1 + m_i) as usize] % n << 2 * m_i;
                }
                imm0 = imm;
            } else if pp.kind == lv::PK_TBL1 && nb >= 32 {
                let mut w: [u64; 8] = [0, 0, 0, 0, 0, 0, 0, 0];
                for m_i in 0..n {
                    let j = (b.pool[(t.c + 1 + m_i) as usize] % n) as u64;
                    let at = m_i * eb;
                    w[(at / 8) as usize] |= j << (at % 8 * 8) as u64;
                }
                w_lo = mf.imm_pool.len() as u32;
                let nw = (nb / 8) as usize;
                for wi in 0..nw {
                    let _ = mf.push_imm(w[wi] as i64);
                }
                w_len = nw as u16;
                clob = xsimd::CLOB_V1;
            } else if need_pshufb1 {
                let mut w: [u64; 2] = [0x8080808080808080, 0x8080808080808080];
                for m_i in 0..n {
                    let j = b.pool[(t.c + 1 + m_i) as usize] % n;
                    for y in 0..eb {
                        let at = m_i * eb + y;
                        let byte = (j * eb + y) as u64;
                        w[(at / 8) as usize] = w[(at / 8) as usize] & ~(0xFFu64 << (at % 8 * 8) as u64) | byte << (at % 8 * 8) as u64;
                    }
                }
                w_lo = mf.push_imm(w[0] as i64);
                let _ = mf.push_imm(w[1] as i64);
                w_len = 2;
            } else if need_pshufb2 {
                let nsrc: u32 = if pp.kind == lv::PK_TBL2 && t.b >= 3 {
                    3u32
                } else {
                    2u32
                };
                s0 = self.use_vreg(ops[0]);
                s1 = self.use_vreg(ops[1]);
                if nsrc == 3 {
                    s2 = self.use_vreg(ops[2]);
                }
                w_lo = mf.imm_pool.len() as u32;
                for o in 0..nsrc {
                    let mut w: [u64; 2] = [0x8080808080808080, 0x8080808080808080];
                    for m_i in 0..n {
                        let j = b.pool[(t.c + 1 + m_i) as usize];
                        for y in 0..eb {
                            let at = m_i * eb + y;
                            let byte = if j / n == o {
                                (j % n * eb + y) as u64
                            } else {
                                0x80
                            };
                            w[(at / 8) as usize] = w[(at / 8) as usize] & ~(0xFFu64 << (at % 8 * 8) as u64) | byte << (at % 8 * 8) as u64;
                        }
                    }
                    let _ = mf.push_imm(w[0] as i64);
                    let _ = mf.push_imm(w[1] as i64);
                }
                w_len = (nsrc * 2) as u16;
                clob = xsimd::CLOB_V2;
            }
            let ms = m::MirSimd {
                kind: m::MS_VOP_IDIOM,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: c as u32 | 5u32 << 16 | pp.kind as u32 << 24,
                clob: clob,
                imm0: imm0,
                imm1: 0,
                w_lo: w_lo,
                w_len: w_len,
            };
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                s0,
                s1,
                s2,
                m::NO_REG,
                m::MIF_FP | ast::pick(clob != 0, m::MIF_EARLY_CLOB, 0u16),
            );
            return;
        }
        if c == core::SIMD_SWIZZLE_ZERO && t.b == 2 && is_vec(ty) {
            if xsimd::tbl_reg_of(cfg.cpu, b, t) && vec_in_reg(cfg.cpu, ty) {
                let sm = (t.aux & VOP_UNCHECKED) != 0 || small_bytes(b, ops[1]);
                let ms = m::MirSimd {
                    kind: m::MS_VOP_IDIOM,
                    ty: ty,
                    src_ty: ty,
                    src_ty2: T_NONE,
                    aux: c as u32 | sm as u32 << 8 | 4u32 << 16,
                    clob: xsimd::CLOB_V2 | xsimd::CLOB_G1,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    type_bytes(ty, 8) as u8,
                    self.inst_vreg[i as usize],
                    self.use_vreg(ops[0]),
                    self.use_vreg(ops[1]),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                return;
            }
            if (t.aux & VOP_UNCHECKED) != 0 && cfg.cpu.vector >= 32 && tys[0] == ty && tys[1] == vec_type(T_I32, 8) && vec_in_reg(
                cfg.cpu,
                ty,
            ) {
                let ms = m::MirSimd {
                    kind: m::MS_VOP_IDIOM,
                    ty: ty,
                    src_ty: ty,
                    src_ty2: tys[1],
                    aux: c as u32 | 3u32 << 16,
                    clob: 0,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    32,
                    self.inst_vreg[i as usize],
                    self.use_vreg(ops[0]),
                    self.use_vreg(ops[1]),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP,
                );
                return;
            }
        }
        if c == core::SIMD_CLZ && t.b == 1 && is_vec(ty) && vec_in_reg(cfg.cpu, ty) {
            let ms = m::MirSimd {
                kind: m::MS_VOP_IDIOM,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: c as u32 | 2u32 << 16,
                clob: 0,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(ty, 8) as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                m::NO_REG,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP,
            );
            return;
        }
        if xsimd::gather_reg_of(cfg.cpu, b, t) {
            let mut km: u64 = 0;
            let all_ones = lv::const_of(b, ops[2], &mut km) && trunc_bits(km, lanes(ty)) == trunc_bits(~0u64, lanes(ty));
            let zfb = all_ones || zero_vec(b, ops[3]);
            let ms = m::MirSimd {
                kind: m::MS_VOP_MASKED_MEM,
                ty: ty,
                src_ty: tys[1],
                src_ty2: T_NONE,
                aux: 4u32 | all_ones as u32 << 8 | zfb as u32 << 9,
                clob: xsimd::CLOB_V3 | xsimd::CLOB_G2,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            let mask_r = if cfg.cpu.vector != 64 && all_ones {
                m::NO_REG
            } else {
                self.use_vreg(ops[2])
            };
            let fb_r = if zfb {
                m::NO_REG
            } else {
                self.use_vreg(ops[3])
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(ty, 8) as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                self.use_vreg(ops[1]),
                mask_r,
                fb_r,
                m::MIF_FP | m::MIF_VOLATILE | m::MIF_EARLY_CLOB | m::MIF_WFLAGS,
            );
            return;
        }
        if xsimd::scatter_reg_of(cfg.cpu, b, t) {
            let ms = m::MirSimd {
                kind: m::MS_VOP_MASKED_MEM,
                ty: T_NONE,
                src_ty: tys[1],
                src_ty2: tys[3],
                aux: 7,
                clob: xsimd::CLOB_V1 | xsimd::CLOB_G2,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(tys[3], 8) as u8,
                m::NO_REG,
                self.use_vreg(ops[0]),
                self.use_vreg(ops[1]),
                self.use_vreg(ops[2]),
                self.use_vreg(ops[3]),
                m::MIF_FP | m::MIF_VOLATILE | m::MIF_EARLY_CLOB | m::MIF_WFLAGS,
            );
            return;
        }
        if xsimd::compress_expand_reg_of(cfg.cpu, b, t) {
            let ms = m::MirSimd {
                kind: m::MS_VOP_IDIOM,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: c as u32 | 9u32 << 16,
                clob: xsimd::CLOB_V3 | xsimd::CLOB_G2,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(ty, 8) as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[1]),
                self.use_vreg(ops[2]),
                self.use_vreg(ops[0]),
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB | m::MIF_WFLAGS,
            );
            return;
        }
        if rule == core::SR_MLOAD || rule == core::SR_MSTORE {
            let store = rule == core::SR_MSTORE;
            let vt = tys[2];
            if xsimd::avx512_masked_reg_of(cfg.cpu, b, t) {
                let zfb = !store && zero_vec(b, ops[2]);
                let mv = ops[1];
                let use_k1 = (mv & (VPARAM | VFLAG)) == 0 && mv != VNONE && self.k1_pred[mv as usize];
                if use_k1 {
                    let mt = b.insts[mv as usize];
                    let va = b.pool[mt.a as usize];
                    let vb = b.pool[mt.a as usize + 1];
                    let vt_c = b.type_of(va);
                    let sg = (mt.aux & VOP_SIGNED) != 0;
                    let mcode = ((mt.aux & VOP_CODE) as u32 - core::OP_SIMD) as u8;
                    let cc = if mcode == core::SIMD_CMP_EQ {
                        C_EQ
                    } else if mcode == core::SIMD_CMP_NE {
                        C_NE
                    } else if mcode == core::SIMD_CMP_LT {
                        ast::pick(sg, C_SLT, C_ULT)
                    } else if mcode == core::SIMD_CMP_LE {
                        ast::pick(sg, C_SLE, C_ULE)
                    } else if mcode == core::SIMD_CMP_GT {
                        ast::pick(sg, C_SGT, C_UGT)
                    } else {
                        ast::pick(sg, C_SGE, C_UGE)
                    };
                    self.emit_k1_pred(mf, cc, vt_c, va, vb);
                }
                let ms = m::MirSimd {
                    kind: m::MS_VOP_MASKED_MEM,
                    ty: ast::pick(store, T_NONE, ty),
                    src_ty: vt,
                    src_ty2: T_NONE,
                    aux: store as u32 | zfb as u32 << 8 | use_k1 as u32 << 9,
                    clob: 0,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                let fb = if zfb {
                    m::NO_REG
                } else {
                    self.use_vreg(ops[2])
                };
                let s1_m = if use_k1 {
                    m::NO_REG
                } else {
                    self.use_vreg(mv)
                };
                self.emit_simd(
                    mf,
                    ms,
                    type_bytes(vt, 8) as u8,
                    ast::pick(store, m::NO_REG, self.inst_vreg[i as usize]),
                    self.use_vreg(ops[0]),
                    s1_m,
                    fb,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_VOLATILE | m::MIF_EARLY_CLOB,
                );
                return;
            }
            if xsimd::avx2_masked_reg_of(cfg.cpu, b, t) {
                let zfb = !store && zero_vec(b, ops[2]);
                let ms = m::MirSimd {
                    kind: m::MS_VOP_MASKED_MEM,
                    ty: ast::pick(store, T_NONE, ty),
                    src_ty: vt,
                    src_ty2: T_NONE,
                    aux: ast::pick(store, 6u32, 5u32) | zfb as u32 << 8,
                    clob: xsimd::CLOB_V2,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                let fb = if zfb {
                    m::NO_REG
                } else {
                    self.use_vreg(ops[2])
                };
                self.emit_simd(
                    mf,
                    ms,
                    type_bytes(vt, 8) as u8,
                    ast::pick(store, m::NO_REG, self.inst_vreg[i as usize]),
                    self.use_vreg(ops[0]),
                    self.use_vreg(ops[1]),
                    fb,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_VOLATILE | m::MIF_EARLY_CLOB,
                );
                return;
            }
            let pb = xsimd::front_reg_of(cfg.cpu, b, t);
            if pb != 0 {
                let ms = m::MirSimd {
                    kind: m::MS_VOP_MASKED_MEM,
                    ty: ast::pick(store, T_NONE, ty),
                    src_ty: vt,
                    src_ty2: T_NONE,
                    aux: ast::pick(store, 3u32, 2u32) | pb << 8,
                    clob: xsimd::CLOB_V2,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    type_bytes(vt, 8) as u8,
                    ast::pick(store, m::NO_REG, self.inst_vreg[i as usize]),
                    self.use_vreg(ops[0]),
                    m::NO_REG,
                    self.use_vreg(ops[2]),
                    m::NO_REG,
                    m::MIF_FP | m::MIF_VOLATILE | m::MIF_EARLY_CLOB,
                );
                return;
            }
            let mut km: u64 = 0;
            let _ = lv::const_of(b, ops[1], &mut km);
            let n = lanes(vt);
            let km_m = trunc_bits(km, n);
            let eb = type_bytes(lane_type(vt), 8);
            let nb = n * eb;
            let ptr_v = self.use_vreg(ops[0]);
            let v_off = self.vec_to_slot(cr, cfg, mf, ops[2], vt);
            let d_off = if store {
                0i32
            } else {
                let o = self.vec_dst_slot(cr, cfg, i, vt);
                if o != v_off {
                    self.copy_mem_inline(
                        mf,
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: o },
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: v_off },
                        nb,
                        false,
                    );
                }
                o
            };
            let mut k: u32 = 0;
            while k < n {
                if (km_m >> k as u64 & 1) == 0 {
                    k += 1;
                    continue;
                }
                let k0 = k;
                while k < n && (km_m >> k as u64 & 1) != 0 {
                    k += 1;
                }
                let at = (k0 * eb) as i32;
                let bytes = (k - k0) * eb;
                if store {
                    self.copy_mem_inline(
                        mf,
                        MemOp { base: ptr_v, idx: m::NO_REG, scale: 0, disp: at },
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: v_off + at },
                        bytes,
                        false,
                    );
                } else {
                    self.copy_mem_inline(
                        mf,
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: d_off + at },
                        MemOp { base: ptr_v, idx: m::NO_REG, scale: 0, disp: at },
                        bytes,
                        false,
                    );
                }
            }
            if !store {
                self.vec_from_slot(cfg, mf, i, vt, d_off);
            }
            return;
        }
        if rule == core::SR_REDUCE {
            let vt = tys[0];
            let lt = lane_type(vt);
            let eb = type_bytes(lt, 8);
            if !cfg.avx && type_bytes(vt, 8) == 16 && !is_float(lt) && !((c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_TREE) && eb < 2) && (c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_AND || c == core::SIMD_REDUCE_XOR || c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_MIN && (eb == 1 && !sg || eb == 2 && sg) || c == core::SIMD_REDUCE_MAX && (eb == 1 && !sg || eb == 2 && sg)) {
                let rsub = if c == core::SIMD_REDUCE_OR {
                    m::FP_POR
                } else if c == core::SIMD_REDUCE_AND {
                    m::FP_PAND
                } else if c == core::SIMD_REDUCE_XOR {
                    m::FP_PXOR
                } else if c == core::SIMD_REDUCE_MIN {
                    ast::pick(eb == 1, m::FP_PMINUB, m::FP_PMINSW)
                } else if c == core::SIMD_REDUCE_MAX {
                    ast::pick(eb == 1, m::FP_PMAXUB, m::FP_PMAXSW)
                } else if eb == 2 {
                    m::FP_PADDW
                } else if eb == 4 {
                    m::FP_PADDD
                } else {
                    m::FP_PADDQ
                };
                let mut acc = self.use_vreg(ops[0]);
                let s1 = mf.new_vreg(true);
                self.emit_vec_shuf(m::FP_PSHUFD, s1, acc, 0x4Eu8);
                let a1 = mf.new_vreg(true);
                self.emit_vec_bin(rsub, a1, acc, s1);
                acc = a1;
                if eb <= 4 {
                    let s2 = mf.new_vreg(true);
                    self.emit_vec_shuf(m::FP_PSHUFD, s2, acc, 0xB1u8);
                    let a2 = mf.new_vreg(true);
                    self.emit_vec_bin(rsub, a2, acc, s2);
                    acc = a2;
                }
                if eb <= 2 {
                    let s3 = mf.new_vreg(true);
                    self.emit_vec_shuf(m::FP_PSHUFLW, s3, acc, 0xB1u8);
                    let a3 = mf.new_vreg(true);
                    self.emit_vec_bin(rsub, a3, acc, s3);
                    acc = a3;
                }
                if eb == 1 {
                    let s4 = mf.new_vreg(true);
                    let mut sh = m::minit(m::MI_FP_ALU_RR, 16);
                    sh.sub = m::FP_PSRLW_I;
                    sh.dst = s4;
                    sh.src0 = acc;
                    sh.disp = 8;
                    sh.fl |= m::MIF_TIED | m::MIF_FP;
                    self.emit(sh);
                    let a4 = mf.new_vreg(true);
                    self.emit_vec_bin(rsub, a4, acc, s4);
                    acc = a4;
                }
                let mut ex = m::minit(m::MI_FP_CVT, ast::pick(eb == 8, 8u8, 4u8));
                ex.sub = m::CVT_XMM_GP;
                ex.dst = self.inst_vreg[i as usize];
                ex.src0 = acc;
                ex.fl |= m::MIF_FP;
                self.emit(ex);
                return;
            }
            let ms = m::MirSimd {
                kind: m::MS_VOP_REDUCE,
                ty: ty,
                src_ty: vt,
                src_ty2: T_NONE,
                aux: c as u32 | sg as u32 << 8,
                clob: xsimd::CLOB_V3 | xsimd::CLOB_G2,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                eb as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                m::NO_REG,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB | ast::pick(!is_float(lt) && eb == 8, m::MIF_WFLAGS, 0u16),
            );
            return;
        }
        if xsimd::float_reg_of(cfg.cpu, b, t) && vec_in_reg(cfg.cpu, ty) {
            let vop_num = (t.aux & VOP_NUMBER) != 0;
            let vop_first = (t.aux & VOP_FIRST) != 0;
            let need_xmm0 = !cfg.avx && cfg.cpu.sse41 && type_bytes(ty, 8) <= 16 && (c == core::SIMD_MIN || c == core::SIMD_MAX) && !vop_num;
            let ms = m::MirSimd {
                kind: m::MS_VOP_IDIOM,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: c as u32 | 8u32 << 16 | vop_num as u32 << 24 | vop_first as u32 << 25,
                clob: xsimd::CLOB_V3 | ast::pick(need_xmm0, bit(m::FP_BASE), 0u64),
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            let s1 = if t.b >= 2 {
                self.use_vreg(ops[1])
            } else {
                m::NO_REG
            };
            let s2 = if t.b >= 3 {
                self.use_vreg(ops[2])
            } else {
                m::NO_REG
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(ty, 8) as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                s1,
                s2,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        if rule == core::SR_CHOOSE {
            let ms = m::MirSimd {
                kind: m::MS_VOP_CHOOSE,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: c,
                clob: xsimd::CLOB_V3 | xsimd::CLOB_G1,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(ty, 8) as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                self.use_vreg(ops[1]),
                self.use_vreg(ops[2]),
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        if rule == core::SR_HALF || rule == core::SR_CONCAT {
            let need_s = c == core::SIMD_CONCAT && !cfg.avx && type_bytes(ty, 8) == 16;
            let ms = m::MirSimd {
                kind: m::MS_VOP_HALF,
                ty: ty,
                src_ty: tys[0],
                src_ty2: T_NONE,
                aux: c,
                clob: ast::pick(need_s, xsimd::CLOB_V1, 0u64),
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            let mut s1 = m::NO_REG;
            if c == core::SIMD_CONCAT {
                s1 = self.use_vreg(ops[1]);
            }
            self.emit_simd(
                mf,
                ms,
                type_bytes(ty, 8) as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                s1,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | ast::pick(need_s, m::MIF_EARLY_CLOB, 0u16),
            );
            return;
        }
        if rule == core::SR_MASK {
            let vt = tys[0];
            let lt = lane_type(vt);
            let eb = type_bytes(lt, 8);
            if !cfg.avx && type_bytes(vt, 8) == 16 && !is_float(lt) && c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE && (eb <= 4 || c <= core::SIMD_CMP_NE) {
                let v0 = self.use_vreg(ops[0]);
                let v1 = self.use_vreg(ops[1]);
                if eb == 1 && (c == core::SIMD_CMP_EQ || c == core::SIMD_CMP_NE) {
                    let tmp = mf.new_vreg(true);
                    self.emit_vec_bin(m::FP_PCMPEQB, tmp, v0, v1);
                    if c == core::SIMD_CMP_NE {
                        let mv = mf.new_vreg(false);
                        let mut mk = m::minit(m::MI_FP_CVT, 4);
                        mk.sub = m::CVT_PMOVMSKB;
                        mk.dst = mv;
                        mk.src0 = tmp;
                        mk.fl |= m::MIF_FP;
                        self.emit(mk);
                        let mut xo = m::minit(m::MI_ALU_RI, 4);
                        xo.sub = x::XOR as u8;
                        xo.dst = self.inst_vreg[i as usize];
                        xo.src0 = mv;
                        xo.imm_idx = mf.push_imm(0xFFFF);
                        xo.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        self.emit(xo);
                    } else {
                        let mut mk = m::minit(m::MI_FP_CVT, 4);
                        mk.sub = m::CVT_PMOVMSKB;
                        mk.dst = self.inst_vreg[i as usize];
                        mk.src0 = tmp;
                        mk.fl |= m::MIF_FP;
                        self.emit(mk);
                    }
                    return;
                }
                let cond = simd_cond(c, sg, false);
                let mvec = mf.new_vreg(true);
                self.emit_vec_cmp(mf, mvec, eb, cond, v0, v1);
                if eb == 1 {
                    let mut mk = m::minit(m::MI_FP_CVT, 4);
                    mk.sub = m::CVT_PMOVMSKB;
                    mk.dst = self.inst_vreg[i as usize];
                    mk.src0 = mvec;
                    mk.fl |= m::MIF_FP;
                    self.emit(mk);
                } else if eb == 2 {
                    let pk = mf.new_vreg(true);
                    self.emit_vec_bin(m::FP_PACKSSWB, pk, mvec, mvec);
                    let mv = mf.new_vreg(false);
                    let mut mk = m::minit(m::MI_FP_CVT, 4);
                    mk.sub = m::CVT_PMOVMSKB;
                    mk.dst = mv;
                    mk.src0 = pk;
                    mk.fl |= m::MIF_FP;
                    self.emit(mk);
                    let mut an = m::minit(m::MI_ALU_RI, 4);
                    an.sub = x::AND as u8;
                    an.dst = self.inst_vreg[i as usize];
                    an.src0 = mv;
                    an.imm_idx = mf.push_imm(0xFF);
                    an.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(an);
                } else {
                    let mut mk = m::minit(m::MI_FP_CVT, 4);
                    mk.sub = ast::pick(eb == 4, m::CVT_MOVMSKPS, m::CVT_MOVMSKPD);
                    mk.dst = self.inst_vreg[i as usize];
                    mk.src0 = mvec;
                    mk.fl |= m::MIF_FP;
                    self.emit(mk);
                }
                return;
            }
            let ms = m::MirSimd {
                kind: m::MS_VOP_MASK,
                ty: ty,
                src_ty: vt,
                src_ty2: T_NONE,
                aux: c as u32 | sg as u32 << 8,
                clob: xsimd::CLOB_V3 | xsimd::CLOB_G1,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            let mut s1 = m::NO_REG;
            if t.b >= 2 {
                s1 = self.use_vreg(ops[1]);
            }
            self.emit_simd(
                mf,
                ms,
                wsz(type_bits(ty, 8)),
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                s1,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB | m::MIF_WFLAGS,
            );
            return;
        }
        if c == core::SIMD_MIN || c == core::SIMD_MAX {
            let nb = type_bytes(ty, 8);
            let lt = lane_type(ty);
            let eb = type_bytes(lt, 8);
            if vec_in_reg(cfg.cpu, ty) {
                if !cfg.avx && nb == 16 && (eb == 1 && !sg || eb == 2 && sg) {
                    let msub = if c == core::SIMD_MIN {
                        ast::pick(eb == 1, m::FP_PMINUB, m::FP_PMINSW)
                    } else {
                        ast::pick(eb == 1, m::FP_PMAXUB, m::FP_PMAXSW)
                    };
                    self.emit_vec_bin(msub, self.inst_vreg[i as usize], self.use_vreg(ops[0]), self.use_vreg(ops[1]));
                    return;
                }
                let ms = m::MirSimd {
                    kind: m::MS_VOP_IDIOM,
                    ty: ty,
                    src_ty: ty,
                    src_ty2: T_NONE,
                    aux: c as u32 | sg as u32 << 8 | 6u32 << 16,
                    clob: xsimd::CLOB_V2,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    nb as u8,
                    self.inst_vreg[i as usize],
                    self.use_vreg(ops[0]),
                    self.use_vreg(ops[1]),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                return;
            }
            if vec_is_pair(cfg.cpu, ty) {
                let hty = vec_type(lt, lanes(ty) / 2);
                let ms = m::MirSimd {
                    kind: m::MS_VOP_IDIOM,
                    ty: hty,
                    src_ty: hty,
                    src_ty2: T_NONE,
                    aux: c as u32 | sg as u32 << 8 | 6u32 << 16,
                    clob: xsimd::CLOB_V2,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    16,
                    self.inst_vreg[i as usize],
                    self.use_vreg(ops[0]),
                    self.use_vreg(ops[1]),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                self.emit_simd(
                    mf,
                    ms,
                    16,
                    self.inst_vreg_hi[i as usize],
                    self.use_vreg_hi(ops[0]),
                    self.use_vreg_hi(ops[1]),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                return;
            }
            let oa = self.vec_to_slot(cr, cfg, mf, ops[0], ty);
            let ob = self.vec_to_slot(cr, cfg, mf, ops[1], ty);
            let od = self.vec_dst_slot(cr, cfg, i, ty);
            let cty = vec_type(lt, 16 / eb);
            let ms = m::MirSimd {
                kind: m::MS_VOP_IDIOM,
                ty: cty,
                src_ty: cty,
                src_ty2: T_NONE,
                aux: c as u32 | sg as u32 << 8 | 6u32 << 16,
                clob: xsimd::CLOB_V2,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            let mut at: u32 = 0;
            while at < nb {
                let va = mf.new_vec_vreg(16);
                let vb = mf.new_vec_vreg(16);
                let vd = mf.new_vec_vreg(16);
                let mut l0 = m::minit(m::MI_FP_LOAD, 16);
                l0.dst = va;
                l0.base = m::MEM_RSP;
                l0.disp = oa + at as i32;
                l0.fl |= m::MIF_FP;
                self.emit(l0);
                let mut l1 = m::minit(m::MI_FP_LOAD, 16);
                l1.dst = vb;
                l1.base = m::MEM_RSP;
                l1.disp = ob + at as i32;
                l1.fl |= m::MIF_FP;
                self.emit(l1);
                self.emit_simd(mf, ms, 16, vd, va, vb, m::NO_REG, m::NO_REG, m::MIF_FP | m::MIF_EARLY_CLOB);
                let mut st = m::minit(m::MI_FP_STORE, 16);
                st.src0 = vd;
                st.base = m::MEM_RSP;
                st.disp = od + at as i32;
                st.fl |= m::MIF_FP;
                self.emit(st);
                at += 16;
            }
            self.vec_from_slot(cfg, mf, i, ty, od);
            return;
        }
        if c == core::SIMD_SAT_ADD || c == core::SIMD_SAT_SUB || c == core::SIMD_ABS_DIFF {
            let ms = m::MirSimd {
                kind: m::MS_VOP_IDIOM,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: c as u32 | sg as u32 << 8 | 7u32 << 16,
                clob: xsimd::CLOB_V3,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(ty, 8) as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                self.use_vreg(ops[1]),
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        let mut synth = t;
        synth.a = ops[0];
        synth.b = ops[1];
        synth.op = if c == core::SIMD_WRAP_ADD {
            O_ADD
        } else if c == core::SIMD_WRAP_SUB {
            O_SUB
        } else if c == core::SIMD_WRAP_MUL {
            O_MUL
        } else if c == core::SIMD_WRAP_NEG {
            O_NEG
        } else {
            O_FSQRT
        };
        self.lower_vec_arith(cr, cfg, mf, i, synth);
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

const fn edge_uses_val(b: &Body, t: Inst, v: Value) bool {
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

const fn inst_can_fold_load(b: &Body, ut: Inst, l: u32, lsz: u32, lfp: bool, fold_load: &Vector<u32>) bool {
    let op = ut.op;
    if lfp {
        if op == O_FADD || op == O_FSUB || op == O_FMUL || op == O_FDIV {
            let rhs_ok = ut.b == l && ut.a != l;
            let lhs_ok = (op == O_FADD || op == O_FMUL) && ut.a == l && ut.b != l;
            if !rhs_ok && !lhs_ok {
                return false;
            }
            // Do not fold two loads into one op.
            let other = if ut.b == l {
                ut.a
            } else {
                ut.b
            };
            if (other & (VPARAM | VFLAG)) == 0 && other != VNONE && fold_load[other as usize] != NONE {
                return false;
            }
            return true;
        }
        if op == O_FCMP {
            let swap = ut.aux == C_OLT || ut.aux == C_OLE;
            let mem_side = if swap {
                ut.a
            } else {
                ut.b
            };
            let reg_side = if swap {
                ut.b
            } else {
                ut.a
            };
            return mem_side == l && reg_side != l;
        }
        return false;
    }
    // GP load folding.
    if op == O_SEXT || op == O_ZEXT {
        return ut.a == l && ut.ty != T_I128 && (lsz == 1 || lsz == 2 || lsz == 4);
    }
    if op == O_ICMP {
        let ok = ut.a == l && ut.b != l || ut.b == l && ut.a != l;
        if !ok {
            return false;
        }
        let other = if ut.a == l {
            ut.b
        } else {
            ut.a
        };
        if (other & (VPARAM | VFLAG)) == 0 && other != VNONE && fold_load[other as usize] != NONE {
            return false;
        }
        return true;
    }
    if (op == O_ADD || op == O_ADDO || op == O_AND || op == O_OR || op == O_XOR || op == O_MUL) && (lsz == 4 || lsz == 8) {
        if !(ut.a == l && ut.b != l || ut.b == l && ut.a != l) {
            return false;
        }
        let other = if ut.a == l {
            ut.b
        } else {
            ut.a
        };
        if (other & (VPARAM | VFLAG)) == 0 && other != VNONE && fold_load[other as usize] != NONE {
            return false;
        }
        let mut imm: i32 = 0;
        if imm32_of(b, other, lsz * 8, &mut imm) {
            return false;
        }
        return true;
    }
    if (op == O_SUB || op == O_SUBO) && (lsz == 4 || lsz == 8) {
        return ut.b == l && ut.a != l;
    }
    if op == O_BR && lsz == 1 {
        return ut.a == l;
    }
    if op == O_SELECT && !is_xmm_ty(ut.ty) && ut.ty != T_I128 && (lsz == 4 || lsz == 8) {
        if ut.a == l {
            return false;
        }
        let ok = ut.b == l && ut.c != l || ut.c == l && ut.b != l;
        if !ok {
            return false;
        }
        let other = if ut.b == l {
            ut.c
        } else {
            ut.b
        };
        if (other & (VPARAM | VFLAG)) == 0 && other != VNONE && fold_load[other as usize] != NONE {
            return false;
        }
        return true;
    }
    return false;
}

/// Rebuild exact `mf.vreg_def` and `mf.vreg_remat` across all instructions in `mf`.
fn rebuild_vreg_defs(mf: &mut m::MirFn) {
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

/// Lower `cr.b()` to virtual-register `MirFn`. Returns `false` if any op is outside the MIR subset.
pub(package) fn lower(cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn) bool {
    let b = cr.b();
    let p = cr.p();
    if b.naked || cr.self_lay.unknown || b.sig == NONE || b.blocks.len() == 0 || cr.lv.order.len() == 0 {
        return false;
    }
    mf.clear();
    let mut cx = Isel::new(b);
    place::tick_calls(b, &cr.lv, cr.tks.0, cr.tks.1, &mut cr.tick);
    let mut body_has_fp = false;
    for k in 0..b.params.len() {
        if is_xmm_ty(b.params[k]) {
            body_has_fp = true;
            break;
        }
    }
    if !body_has_fp {
        for i in 0..b.insts.len() {
            if is_xmm_ty(b.insts[i].ty) {
                body_has_fp = true;
                break;
            }
        }
    }
    // 1. Pre-scan `res_relays` (`place::result_loads`) and entry `parts_taken` (`place::parts_taken`),
    // so relayed argument/result/entry-param aggregate slots are completely elided.
    let nslots = b.slots.len();
    let mut res_elided = Vector::<bool>::new();
    fill(&mut res_elided, nslots, false);
    if nslots != 0 {
        place::slot_uses(b, &cr.lv, &mut cr.suse);
        let mut rlay = ab::CallLayout::new();
        for q in 0..cr.lv.order.len() {
            let bk = b.blocks[cr.lv.order[q] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_CALL && t.op != O_CALLIND || (b.pool[t.b as usize + 2] & AGG) == 0 {
                    continue;
                }
                let sc = t.op == O_CALL && cfg.win && place::sc_conv(p, b.syms[t.a as usize]);
                let sc_wide = t.op == O_CALL && place::sc_wide_ret(p, b.syms[t.a as usize], b.pool[t.b as usize + 1]);
                classify_sig(cfg.win, sc, sc_wide, b, t.b, cr.ptr, cr.vregs, &mut rlay);
                let rn = place::result_loads(b, &cr.lv, &rlay, cr.ptr, &cr.suse, i);
                if rn == 0 || i + rn >= bk.start + bk.len {
                    continue;
                }
                let mut ok = true;
                for j in 0..rn {
                    let u = b.insts[(i + 1 + j) as usize];
                    let pq = place::result_part(&rlay, cr.ptr, u);
                    if pq == NONE {
                        ok = false;
                        break;
                    }
                    if (pq & (place::HALF_LO | place::HALF_HI)) != 0 {
                        let pa = rlay.parts[(rlay.ret.p0 + (pq & ~(place::HALF_LO | place::HALF_HI))) as usize];
                        if !pa.v || pa.size != 16 || is_float(u.ty) || type_bytes(u.ty, 8) != 8 {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok {
                    cx.res_relay_n[i as usize] = rn;
                    for j in 0..rn {
                        cx.res_relayed_load[(i + 1 + j) as usize] = true;
                    }
                    let rv = b.pool[(t.c + b.pool[t.b as usize]) as usize];
                    if (rv & (VPARAM | VFLAG)) == 0 && b.insts[rv as usize].op == O_SLOTADDR {
                        res_elided[b.insts[rv as usize].a as usize] = true;
                    }
                }
            }
        }
        // 1b. Cross-block SROA for `L_REG` aggregate call-result slots (e.g. `Option<T>` / `Result<T, E>`
        // where tag is loaded in the call block and payload is loaded in a dominated `Some` branch).
        let mut s_bad = Vector::<bool>::new();
        let mut s_call = Vector::<u32>::new();
        let mut s_cblk = Vector::<u32>::new();
        let mut s_cpos = Vector::<u32>::new();
        let mut s_loads = Vector::<u32>::new();
        fill(&mut s_bad, nslots, false);
        fill(&mut s_call, nslots, NONE);
        fill(&mut s_cblk, nslots, NONE);
        fill(&mut s_cpos, nslots, 0);
        for s in 0..nslots {
            if res_elided[s] || cr.lv.relays_slot(b, s as u32) {
                s_bad[s] = true;
            }
        }
        let mut load_blk = Vector::<u32>::new();
        let mut load_pos = Vector::<u32>::new();
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_CALL || t.op == O_CALLIND {
                    let sig = t.b;
                    let np = b.pool[sig as usize];
                    let has_agg = (b.pool[sig as usize + 2] & AGG) != 0;
                    if t.op == O_CALLIND && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_SLOTADDR {
                        s_bad[b.insts[t.a as usize].a as usize] = true;
                    }
                    for a in 0..np {
                        let av = b.pool[(t.c + a) as usize];
                        if (av & (VPARAM | VFLAG)) == 0 && av != VNONE && b.insts[av as usize].op == O_SLOTADDR {
                            s_bad[b.insts[av as usize].a as usize] = true;
                        }
                    }
                    if has_agg {
                        let rv = b.pool[(t.c + np) as usize];
                        if (rv & (VPARAM | VFLAG)) == 0 && rv != VNONE && b.insts[rv as usize].op == O_SLOTADDR {
                            let s = b.insts[rv as usize].a as usize;
                            if !s_bad[s] {
                                if s_call[s] != NONE {
                                    s_bad[s] = true;
                                } else {
                                    s_call[s] = i;
                                    s_cblk[s] = k;
                                    s_cpos[s] = q as u32;
                                }
                            }
                        }
                    }
                    continue;
                }
                if t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 && !bad_scalar_ty(t.ty) && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_SLOTADDR {
                    let s = b.insts[t.a as usize].a as usize;
                    if !s_bad[s] {
                        if t.c as i32 < 0 {
                            s_bad[s] = true;
                        } else {
                            s_loads.push(i);
                            load_blk.push(k);
                            load_pos.push(q as u32);
                        }
                    }
                    continue;
                }
                cx.tmp_uses.truncate(0);
                lv::each_use(b, t, &mut cx.tmp_uses);
                for ui in 0..cx.tmp_uses.len() {
                    let uv = cx.tmp_uses[ui];
                    if (uv & (VPARAM | VFLAG)) == 0 && uv != VNONE && b.insts[uv as usize].op == O_SLOTADDR {
                        s_bad[b.insts[uv as usize].a as usize] = true;
                    }
                }
            }
        }
        // Check dominance and return-part coverage for every candidate slot.
        let mut s_ok = Vector::<bool>::new();
        let mut s_has_load = Vector::<bool>::new();
        fill(&mut s_ok, nslots, false);
        fill(&mut s_has_load, nslots, false);
        for s in 0..nslots {
            if s_bad[s] || s_call[s] == NONE {
                continue;
            }
            let ci = s_call[s];
            let ct = b.insts[ci as usize];
            let sc = ct.op == O_CALL && cfg.win && place::sc_conv(p, b.syms[ct.a as usize]);
            let sc_wide = ct.op == O_CALL && place::sc_wide_ret(p, b.syms[ct.a as usize], b.pool[ct.b as usize + 1]);
            classify_sig(cfg.win, sc, sc_wide, b, ct.b, cr.ptr, cr.vregs, &mut rlay);
            if rlay.ret.kind == ab::L_REG && rlay.ret.n >= 1 && rlay.ret.n <= 4 {
                s_ok[s] = true;
            }
        }
        for li in 0..s_loads.len() {
            let i = s_loads[li];
            let lt = b.insts[i as usize];
            let s = b.insts[lt.a as usize].a as usize;
            if !s_ok[s] {
                continue;
            }
            let ci = s_call[s];
            let cb = s_cblk[s];
            let lb = load_blk[li];
            let dom_ok = s_cpos[s] <= load_pos[li] && (lb == cb && i > ci || lb != cb && dom_small(&cr.lv, cb, lb));
            if !dom_ok {
                s_ok[s] = false;
                continue;
            }
            let ct = b.insts[ci as usize];
            let sc = ct.op == O_CALL && cfg.win && place::sc_conv(p, b.syms[ct.a as usize]);
            let sc_wide = ct.op == O_CALL && place::sc_wide_ret(p, b.syms[ct.a as usize], b.pool[ct.b as usize + 1]);
            classify_sig(cfg.win, sc, sc_wide, b, ct.b, cr.ptr, cr.vregs, &mut rlay);
            let off = (lt.c as i32) as u32;
            let vsz = type_bytes(lt.ty, 8);
            let l_fp = is_float(lt.ty);
            let mut matched = false;
            for pq in 0..rlay.ret.n as u32 {
                let pa = rlay.parts[(rlay.ret.p0 + pq) as usize];
                if pa.v {
                    if l_fp && off == pa.off && vsz == pa.size as u32 {
                        cx.res_sroa_load_pq[i as usize] = pq as u8;
                        cx.res_sroa_load_sh[i as usize] = 0;
                        cx.res_sroa_load_fp[i as usize] = true;
                        cx.res_sroa_used[s] |= 1u8 << pq as u8;
                        matched = true;
                        break;
                    }
                } else if !l_fp && off >= pa.off && off + vsz <= pa.off + pa.size as u32 {
                    cx.res_sroa_load_pq[i as usize] = pq as u8;
                    cx.res_sroa_load_sh[i as usize] = ((off - pa.off) * 8) as u8;
                    cx.res_sroa_load_fp[i as usize] = false;
                    cx.res_sroa_used[s] |= 1u8 << pq as u8;
                    matched = true;
                    break;
                }
            }
            if !matched {
                s_ok[s] = false;
            } else {
                s_has_load[s] = true;
            }
        }
        for s in 0..nslots {
            if s_ok[s] && s_has_load[s] {
                res_elided[s] = true;
                cx.res_sroa_call[s] = s_call[s];
            }
        }
        for li in 0..s_loads.len() {
            let i = s_loads[li];
            let s = b.insts[b.insts[i as usize].a as usize].a as usize;
            if s_ok[s] && s_has_load[s] {
                cx.res_sroa_load_slot[i as usize] = s as u32;
            }
        }
    }
    // Entry L_REG aggregate parameters consumed solely by entry-block loads of whole parts.
    {
        let np = b.pool[b.sig as usize];
        let e0 = b.blocks[0].param_start;
        let ni = b.insts.len() as u32;
        fill(&mut cx.param_taken, np as usize, false);
        let mut taken = Vector::<u64>::new();
        for k in 0..np {
            let loc = cr.self_lay.locs[k as usize];
            if (b.pool[(b.sig + 3 + k) as usize] & AGG) == 0 || loc.kind != ab::L_REG {
                continue;
            }
            taken.truncate(0);
            if place::parts_taken(
                b,
                &cr.lv,
                &cr.self_lay,
                cr.ptr,
                mir_clobbers,
                ni + e0 + k,
                loc,
                &mut taken,
                &mut cr.uses,
            ) {
                let mut ok = true;
                for ti in 0..taken.len() {
                    let part = (taken[ti] >> 32) as u32;
                    if (part & place::SPAN) != 0 {
                        let li = taken[ti] as u32;
                        let lt = b.insts[li as usize];
                        let p0 = part & ~place::SPAN;
                        let pa0 = cr.self_lay.parts[(loc.p0 + p0) as usize];
                        let pa1 = cr.self_lay.parts[(loc.p0 + p0 + 1) as usize];
                        if !(pa0.v && pa1.v && pa0.size == 8 && pa1.size == 8 && is_vec(lt.ty) && type_bytes(lt.ty, 8) == 16 && vec_in_reg(
                            cfg.cpu,
                            lt.ty,
                        )) {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok {
                    cx.param_taken[k as usize] = true;
                    for ti in 0..taken.len() {
                        let li = taken[ti] as u32;
                        let part = (taken[ti] >> 32) as u32;
                        cx.res_relayed_load[li as usize] = true;
                        cx.taken_loads.push((k, part, li));
                    }
                }
            }
        }
    }
    // Direct register-return SROA for L_REG aggregate return values (`Option<T>`, `Result`, `str`,
    // slices, tuples, <=32B structs): if every use of the hidden return pointer is a non-overlapping
    // part or sub-part store inside an `O_RET` block, assemble parts directly in registers (zero stack
    // buffer, zero stack ops, zero partial store-to-load forwarding stalls!).
    {
        let rt = b.pool[b.sig as usize + 2];
        let rl = cr.self_lay.ret;
        if (rt & AGG) != 0 && rl.kind == ab::L_REG && rl.n >= 1 && rl.n <= 4 {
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
                    if t.op == O_STORE && t.a == ret_v && t.b != ret_v && (t.aux & MEM_VOLATILE) == 0 {
                        let vty = b.type_of(t.b);
                        if vty == T_I128 {
                            ok = false;
                            break;
                        }
                        if is_vec(vty) {
                            let pa0 = cr.self_lay.parts[rl.p0 as usize];
                            if rl.n == 2 && pa0.v && pa0.off == 0 && pa0.size == 8 && type_bytes(vty, 8) == 16 && vec_in_reg(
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
                                if t.c == pa.off && vfp && pa.size as u32 == vsz {
                                    hit = pq;
                                    break;
                                }
                                if !vfp && pa.size == 16 && vsz == 8 && (t.c == pa.off || t.c == pa.off + 8) {
                                    hit = pq;
                                    half_fp16 = true;
                                    break;
                                }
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
                cx.ret_direct = true;
            }
        }
    }
    // Allocate stack offsets for non-elided LIR slots (relayed arg/res slots need zero stack space).
    fill(&mut cx.slot_off, nslots, NONE);
    for s in 0..nslots {
        if res_elided[s] || cr.lv.relays_slot(b, s as u32) {
            continue;
        }
        let elided = s < cr.rslot.len() && cr.rslot[s] || s < cr.lv.slot_al.len() && cr.lv.slot_al[s] == 0;
        if !elided && s < cr.slot_off.len() && cr.slot_off[s] != NONE {
            cx.slot_off[s] = cr.slot_off[s];
        } else {
            let sl = b.slots[s];
            let al = 1u32 << (sl.align_log2 as u32).min(12);
            cx.slot_off[s] = alloc_slot(cr, mf, sl.size.max(1), al);
        }
    }
    // 2. Analyze exact uses, load folding, comparison fusion, overflow fusion, and rotations.
    cx.analyze(cr, cfg);
    // 3. Allocate staging blocks for all reachable LIR blocks in `cr.lv.order`, and vregs for block params.
    let n_ord = cr.lv.order.len();
    for q in 0..n_ord {
        let k = cr.lv.order[q];
        let bk = b.blocks[k as usize];
        let f64_w = if k as usize < cr.lv.freq.len() {
            cr.lv.freq[k as usize]
        } else {
            1u64
        };
        // Scale `cr.lv.freq` (`FREQ_ENTRY = 1 << 20`, `FREQ_MAX = 1 << 40`) by `>> 10` so `FREQ_ENTRY = 1024`,
        // preserving 10 fractional bits for cold blocks while keeping loop depths up to 7 well within `u32`.
        let freq = (f64_w >> 10).min(0xFFFFFFFFu64).max(1) as u32;
        let depth = loop_depth_of(&cr.lv, k, b.blocks.len());
        cx.next_seq = 0;
        let sb = cx.alloc_sb(k, freq, depth, bk.flags, q as u32);
        cx.lir_to_sb[k as usize] = sb;
        for pk in bk.param_start..bk.param_start + bk.param_len as u32 {
            let pty = b.params[pk as usize];
            if vec_in_mem(cfg.cpu, pty) {
                let nb = type_bytes(pty, 8);
                cx.param_vec_slot[pk as usize] = cr.slot_alloc(nb, nb.min(64));
            } else if vec_in_reg(cfg.cpu, pty) {
                cx.param_vreg[pk as usize] = mf.new_vec_vreg(type_bytes(pty, 8) as u8);
            } else if vec_is_pair(cfg.cpu, pty) {
                cx.param_vreg[pk as usize] = mf.new_vec_vreg(16);
                cx.param_vreg_hi[pk as usize] = mf.new_vec_vreg(16);
            } else {
                cx.param_vreg[pk as usize] = mf.new_vreg(is_float(pty));
                if pty == T_I128 {
                    cx.param_vreg_hi[pk as usize] = mf.new_vreg(false);
                }
            }
        }
    }
    // Pre-allocate virtual registers for value-producing instructions and used overflow flags.
    for q in 0..n_ord {
        let bk = b.blocks[cr.lv.order[q] as usize];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.ty != T_NONE && !cx.skip_inst[i as usize] && cx.fold_load[i as usize] == NONE && cx.fold_cmp[i as usize] == NONE && !cx.fold_cmp_multi[i as usize] {
                if vec_in_mem(cfg.cpu, t.ty) {
                    let nb = type_bytes(t.ty, 8);
                    cx.inst_vec_slot[i as usize] = cr.slot_alloc(nb, nb.min(64));
                } else if vec_in_reg(cfg.cpu, t.ty) {
                    cx.inst_vreg[i as usize] = mf.new_vec_vreg(type_bytes(t.ty, 8) as u8);
                } else if vec_is_pair(cfg.cpu, t.ty) {
                    cx.inst_vreg[i as usize] = mf.new_vec_vreg(16);
                    cx.inst_vreg_hi[i as usize] = mf.new_vec_vreg(16);
                } else {
                    cx.inst_vreg[i as usize] = mf.new_vreg(is_float(t.ty));
                    if t.ty == T_I128 {
                        cx.inst_vreg_hi[i as usize] = mf.new_vreg(false);
                    }
                }
            }
            if (t.op == O_ADDO || t.op == O_SUBO || t.op == O_MULO) && cx.flag_uses[i as usize] != 0 && cx.fold_ovf[i as usize] == NONE {
                cx.flag_vreg[i as usize] = mf.new_vreg(false);
            }
        }
    }
    // 4. Walk LIR blocks in Ext-TSP layout order (`cr.lv.order`).
    for q in 0..n_ord {
        let k = cr.lv.order[q];
        let bk = b.blocks[k as usize];
        let sb = cx.lir_to_sb[k as usize];
        let freq = cx.sblks[sb as usize].freq;
        let depth = cx.sblks[sb as usize].loop_depth;
        cx.cur_ord = q as u32;
        cx.next_seq = 1;
        cx.pend_ovf_inst = NONE;
        cx.live_cmp = NONE;
        cx.ret_part_vregs = [m::NO_REG; 4];
        cx.ret_part_hi = [m::NO_REG; 4];
        cx.ret_part_zero = 0;
        cx.begin_sb(sb);
        if q == 0 {
            cx.cur_line = 0;
            cx.lower_entry(cr, cfg, mf);
        }
        let mut skip_ret = false;
        for i in bk.start..bk.start + bk.len {
            if skip_ret {
                skip_ret = false;
                continue;
            }
            cx.cur_line = if i as usize < b.locs.len() {
                b.locs[i as usize].min(0xFFFF) as u16
            } else {
                0
            };
            if cx.skip_inst[i as usize] || cx.fold_load[i as usize] != NONE || cx.fold_cmp[i as usize] != NONE || cx.res_relayed_load[i as usize] {
                continue;
            }
            let t = b.insts[i as usize];
            if cr.lv.carry.len() == b.insts.len() {
                let cy = cr.lv.carry[i as usize];
                if cy == lv::CARRY_ADC || cy == lv::CARRY_ADCS {
                    let sub = t.op == O_SUB || t.op == O_SUBO;
                    let aop = ast::pick(sub, x::SBB as u8, x::ADC as u8);
                    let bits = type_bits(t.ty, 8);
                    let sz = wsz(bits);
                    let dst = cx.inst_vreg[i as usize];
                    let w = lv::adc_word(b, &cr.lv.carry, i);
                    if w != VNONE {
                        let mut ins = m::minit(m::MI_ALU_RI, sz);
                        ins.sub = aop;
                        ins.dst = dst;
                        ins.src0 = cx.use_vreg(w);
                        ins.imm_idx = mf.push_imm(0);
                        ins.disp = 0;
                        ins.fl |= m::MIF_TIED | m::MIF_WFLAGS | m::MIF_RFLAGS;
                        cx.emit(ins);
                    } else {
                        let h = ast::pick(
                            (t.a & (VPARAM | VFLAG)) == 0 && cr.lv.carry[t.a as usize] == lv::CARRY_PART && b.insts[t.a as usize].op != O_ZEXT,
                            t.a,
                            t.b,
                        );
                        let st = b.insts[h as usize];
                        let lb = (st.b & (VPARAM | VFLAG)) == 0 && st.b != VNONE && cx.fold_load[st.b as usize] == h;
                        let la = !lb && !sub && (st.a & (VPARAM | VFLAG)) == 0 && st.a != VNONE && cx.fold_load[st.a as usize] == h;
                        if lb || la {
                            let (ld_v, reg_v) = if lb {
                                (st.b, st.a)
                            } else {
                                (st.a, st.b)
                            };
                            let lt = b.insts[ld_v as usize];
                            let mem = cx.resolve_addr(cr, mf, lt.a, lt.c as i32);
                            let mut ins = m::minit(m::MI_ALU_RM, sz);
                            ins.sub = aop;
                            ins.dst = dst;
                            ins.src0 = cx.use_vreg(reg_v);
                            ins.base = mem.base;
                            ins.idx = mem.idx;
                            ins.scale = mem.scale;
                            ins.disp = mem.disp;
                            ins.fl |= m::MIF_TIED | m::MIF_WFLAGS | m::MIF_RFLAGS;
                            cx.emit(ins);
                        } else {
                            let mut imm: i32 = 0;
                            let ib = imm32_of(b, st.b, bits, &mut imm);
                            let ia = !ib && !sub && imm32_of(b, st.a, bits, &mut imm);
                            if ib || ia {
                                let rv = if ib {
                                    st.a
                                } else {
                                    st.b
                                };
                                let mut ins = m::minit(m::MI_ALU_RI, sz);
                                ins.sub = aop;
                                ins.dst = dst;
                                ins.src0 = cx.use_vreg(rv);
                                ins.imm_idx = mf.push_imm(imm);
                                ins.disp = imm;
                                ins.fl |= m::MIF_TIED | m::MIF_WFLAGS | m::MIF_RFLAGS;
                                cx.emit(ins);
                            } else {
                                let (s0, s1) = if !sub && cx.dies_at(st.b, h) && !cx.dies_at(st.a, h) {
                                    (cx.use_vreg(st.b), cx.use_vreg(st.a))
                                } else {
                                    (cx.use_vreg(st.a), cx.use_vreg(st.b))
                                };
                                let mut ins = m::minit(m::MI_ALU_RR, sz);
                                ins.sub = aop;
                                ins.dst = dst;
                                ins.src0 = s0;
                                ins.src1 = s1;
                                ins.fl |= m::MIF_TIED | m::MIF_WFLAGS | m::MIF_RFLAGS;
                                cx.emit(ins);
                            }
                        }
                    }
                    if cy == lv::CARRY_ADCS && (i as usize + 1 >= b.insts.len() || cr.lv.carry[i as usize + 1] != lv::CARRY_PART) && cx.flag_uses[i as usize] != 0 {
                        let fv = cx.flag_vreg[i as usize];
                        let mut sc = m::minit(m::MI_SETCC, 1);
                        sc.sub = x::CC_B as u8;
                        sc.dst = fv;
                        sc.fl |= m::MIF_RFLAGS;
                        cx.emit(sc);
                    }
                    continue;
                }
                if cy == lv::CARRY_JOIN {
                    let dst = cx.inst_vreg[i as usize];
                    let (cc, ssz) = if t.op == O_ICMP {
                        let (_, eq) = lv::join_link(b, i);
                        (ast::pick(eq, x::CC_AE, x::CC_B), 1u8)
                    } else {
                        (x::CC_B, wsz(type_bits(t.ty, 8)))
                    };
                    let mut sc = m::minit(m::MI_SETCC, ssz);
                    sc.sub = cc as u8;
                    sc.dst = dst;
                    sc.fl |= m::MIF_RFLAGS;
                    cx.emit(sc);
                    continue;
                }
            }
            let op = t.op;
            if op == O_ASSUME {
                continue;
            }
            if op == O_ICONST {
                let bits = type_bits(t.ty, 8);
                let val = trunc_bits(t.b as u64 << 32 | t.a as u64, bits);
                cx.emit_movi(mf, cx.inst_vreg[i as usize], val as i64, wsz(bits), true);
                continue;
            }
            if op == O_FCONST {
                let bits = t.b as u64 << 32 | t.a as u64;
                let mut ins = m::minit(m::MI_FP_MOVI, type_bytes(t.ty, 8) as u8);
                ins.dst = cx.inst_vreg[i as usize];
                ins.imm_idx = mf.push_imm(bits as i64);
                ins.fl |= m::MIF_FP | m::MIF_REMAT;
                mf.vreg_remat[(ins.dst - m::VREG_BASE) as usize] = true;
                cx.emit(ins);
                continue;
            }
            if op == O_VCMP {
                cx.lower_vec_vcmp(cr, cfg, mf, i, t);
                continue;
            }
            if op == O_VSEL {
                cx.lower_vec_vsel(cr, cfg, mf, i, t);
                continue;
            }
            if op == O_VINSERT || op == O_VEXTRACT {
                cx.lower_vec_lane(cr, cfg, mf, i, t);
                continue;
            }
            if op == O_VZIPLO || op == O_VZIPHI || op == O_VUNZIP {
                cx.lower_vec_zip(cr, cfg, mf, i, t);
                continue;
            }
            if op == O_VSUMW || op == O_VMULW || op == O_VDOT {
                cx.lower_vec_widen(cr, cfg, mf, i, t);
                continue;
            }
            if op == O_VOP {
                cx.lower_vec_vop(cr, cfg, mf, i, t);
                continue;
            }
            if is_vec(t.ty) && (op >= O_ADD && op <= O_NOT || op >= O_FADD && op <= O_FNEG || op == O_FSQRT || op == O_FMA || op == O_MULHS || op == O_MULHU) {
                cx.lower_vec_arith(cr, cfg, mf, i, t);
                continue;
            }
            if is_vec(t.ty) && op >= O_SEXT && op <= O_UITOFP {
                cx.lower_vec_conv(cr, cfg, mf, i, t);
                continue;
            }
            if op == O_WCONST {
                if t.ty == T_I128 {
                    let lo = b.words[t.a as usize];
                    let hi = b.words[t.a as usize + 1];
                    cx.emit_movi(mf, cx.inst_vreg[i as usize], lo as i64, 8, true);
                    cx.emit_movi(mf, cx.inst_vreg_hi[i as usize], hi as i64, 8, true);
                    continue;
                }
                let nb = type_bytes(t.ty, 8);
                let nw = t.b as usize;
                if vec_in_reg(cfg.cpu, t.ty) {
                    let mut ins = m::minit(m::MI_FP_MOVI, nb as u8);
                    ins.dst = cx.inst_vreg[i as usize];
                    let base_idx = mf.imm_pool.len() as u32;
                    for wi in 0..nw {
                        let _ = mf.push_imm(b.words[t.a as usize + wi] as i64);
                    }
                    if nb == 16 && nw < 2 {
                        let _ = mf.push_imm(0);
                    }
                    ins.imm_idx = base_idx;
                    ins.fl |= m::MIF_FP | m::MIF_REMAT;
                    mf.vreg_remat[(ins.dst - m::VREG_BASE) as usize] = true;
                    cx.emit(ins);
                    continue;
                }
                if vec_is_pair(cfg.cpu, t.ty) {
                    let mut ins = m::minit(m::MI_FP_MOVI, 16);
                    ins.dst = cx.inst_vreg[i as usize];
                    ins.imm_idx = mf.push_imm(b.words[t.a as usize] as i64);
                    let _ = mf.push_imm(b.words[t.a as usize + 1] as i64);
                    ins.fl |= m::MIF_FP | m::MIF_REMAT;
                    mf.vreg_remat[(ins.dst - m::VREG_BASE) as usize] = true;
                    cx.emit(ins);
                    let mut ins2 = m::minit(m::MI_FP_MOVI, 16);
                    ins2.dst = cx.inst_vreg_hi[i as usize];
                    ins2.imm_idx = mf.push_imm(b.words[t.a as usize + 2] as i64);
                    let _ = mf.push_imm(b.words[t.a as usize + 3] as i64);
                    ins2.fl |= m::MIF_FP | m::MIF_REMAT;
                    mf.vreg_remat[(ins2.dst - m::VREG_BASE) as usize] = true;
                    cx.emit(ins2);
                    continue;
                }
                // `vec_in_mem`: materialize words directly into `inst_vec_slot[i]`.
                let doff = cx.inst_vec_slot[i as usize] as i32;
                let mut at: u32 = 0;
                for wi in 0..nw {
                    let wv = b.words[t.a as usize + wi];
                    let left = nb - at;
                    let step = left.min(8) as u8;
                    let tv = mf.new_vreg(false);
                    cx.emit_movi(mf, tv, wv as i64, ast::pick(step == 8, 8u8, 4u8), false);
                    let mut st = m::minit(m::MI_STORE, step);
                    st.src0 = tv;
                    st.base = m::MEM_RSP;
                    st.disp = doff + at as i32;
                    cx.emit(st);
                    at += step;
                }
                continue;
            }
            if op == O_SPLAT {
                let lt = lane_type(t.ty);
                let eb = type_bytes(lt, 8);
                let nb = type_bytes(t.ty, 8);
                if vec_in_reg(cfg.cpu, t.ty) {
                    let mut cv: u64 = 0;
                    if !is_float(lt) && lv::const_of(b, t.a, &mut cv) && cv == 0 {
                        let mut ins = m::minit(m::MI_FP_MOVI, nb as u8);
                        ins.dst = cx.inst_vreg[i as usize];
                        let base_idx = mf.imm_pool.len() as u32;
                        for _ in 0..(nb / 8).max(1) {
                            let _ = mf.push_imm(0);
                        }
                        ins.imm_idx = base_idx;
                        ins.fl |= m::MIF_FP | m::MIF_REMAT;
                        mf.vreg_remat[(ins.dst - m::VREG_BASE) as usize] = true;
                        cx.emit(ins);
                        continue;
                    }
                    if nb <= 16 {
                        let mut ins = m::minit(m::MI_FP_CVT, eb as u8);
                        ins.sub = ast::pick(is_float(lt), m::CVT_SPLAT_FP, m::CVT_SPLAT_GP);
                        ins.scale = eb as u8;
                        ins.dst = cx.inst_vreg[i as usize];
                        ins.src0 = cx.use_vreg(t.a);
                        ins.fl |= m::MIF_FP | ast::pick(is_float(lt), m::MIF_TIED, 0u16);
                        cx.emit(ins);
                    } else if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && cx.fold_load[t.a as usize] == i {
                        let lt2 = b.insts[t.a as usize];
                        let mem = cx.resolve_addr(cr, mf, lt2.a, lt2.c as i32);
                        let ms = m::MirSimd {
                            kind: m::MS_SPLAT_MEM,
                            ty: t.ty,
                            src_ty: lt,
                            src_ty2: T_NONE,
                            aux: 0,
                            clob: 0,
                            imm0: 0,
                            imm1: 0,
                            w_lo: 0,
                            w_len: 0,
                        };
                        cx.emit_simd_mem(mf, ms, nb as u8, cx.inst_vreg[i as usize], m::NO_REG, mem, m::MIF_FP);
                    } else {
                        let ms = m::MirSimd {
                            kind: m::MS_SPLAT,
                            ty: t.ty,
                            src_ty: lt,
                            src_ty2: T_NONE,
                            aux: 0,
                            clob: 0,
                            imm0: 0,
                            imm1: 0,
                            w_lo: 0,
                            w_len: 0,
                        };
                        cx.emit_simd(
                            mf,
                            ms,
                            nb as u8,
                            cx.inst_vreg[i as usize],
                            cx.use_vreg(t.a),
                            m::NO_REG,
                            m::NO_REG,
                            m::NO_REG,
                            m::MIF_FP,
                        );
                    }
                    continue;
                }
                if vec_is_pair(cfg.cpu, t.ty) {
                    let mut cv: u64 = 0;
                    if !is_float(lt) && lv::const_of(b, t.a, &mut cv) && cv == 0 {
                        let mut ins = m::minit(m::MI_FP_MOVI, 16);
                        ins.dst = cx.inst_vreg[i as usize];
                        ins.imm_idx = mf.push_imm(0);
                        let _ = mf.push_imm(0);
                        ins.fl |= m::MIF_FP | m::MIF_REMAT;
                        mf.vreg_remat[(ins.dst - m::VREG_BASE) as usize] = true;
                        cx.emit(ins);
                        let mut ins2 = m::minit(m::MI_FP_MOVI, 16);
                        ins2.dst = cx.inst_vreg_hi[i as usize];
                        ins2.imm_idx = mf.push_imm(0);
                        let _ = mf.push_imm(0);
                        ins2.fl |= m::MIF_FP | m::MIF_REMAT;
                        mf.vreg_remat[(ins2.dst - m::VREG_BASE) as usize] = true;
                        cx.emit(ins2);
                        continue;
                    }
                    let mut ins = m::minit(m::MI_FP_CVT, eb as u8);
                    ins.sub = ast::pick(is_float(lt), m::CVT_SPLAT_FP, m::CVT_SPLAT_GP);
                    ins.scale = eb as u8;
                    ins.dst = cx.inst_vreg[i as usize];
                    ins.src0 = cx.use_vreg(t.a);
                    ins.fl |= m::MIF_FP;
                    cx.emit(ins);
                    cx.emit_copy(cx.inst_vreg_hi[i as usize], cx.inst_vreg[i as usize], 16, true);
                    continue;
                }
                // `vec_in_mem`: store scalar lane into every lane of `inst_vec_slot[i]`.
                let doff = cx.inst_vec_slot[i as usize] as i32;
                let sv = cx.use_vreg(t.a);
                let n = lanes(t.ty);
                for lk in 0..n {
                    if is_float(lt) {
                        let mut st = m::minit(m::MI_FP_STORE, eb as u8);
                        st.src0 = sv;
                        st.base = m::MEM_RSP;
                        st.disp = doff + (lk * eb) as i32;
                        st.fl |= m::MIF_FP;
                        cx.emit(st);
                    } else {
                        let mut st = m::minit(m::MI_STORE, eb as u8);
                        st.src0 = sv;
                        st.base = m::MEM_RSP;
                        st.disp = doff + (lk * eb) as i32;
                        cx.emit(st);
                    }
                }
                continue;
            }
            if op == O_SLOTADDR {
                if cx.slot_off[t.a as usize] == NONE {
                    continue;
                }
                let off = cx.slot_off[t.a as usize] as i32;
                cx.emit_lea(
                    mf,
                    cx.inst_vreg[i as usize],
                    MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: off },
                    true,
                );
                continue;
            }
            if op == O_SYMADDR {
                let ps = p.syms[b.syms[t.a as usize] as usize];
                let addend = t.b as i32;
                let dst = cx.inst_vreg[i as usize];
                if ps.kind == SK_TLS {
                    if !cfg.win && (p.pic || ps.ext) {
                        let call_idx = mf.calls.len() as u32;
                        mf.calls.push(
                            m::MirCall {
                                sym: t.a,
                                ext_kind: 18,
                                is_indirect: false,
                                is_tail: false,
                                is_noret: false,
                                has_al: false,
                                al_count: 0,
                                arg_mask: 0,
                                ret_mask: bit(x::RAX),
                                clob_mask: ABI_CLOB_SYSV | bit(x::RAX),
                            },
                        );
                        let mut ci = m::minit(m::MI_CALL, 0);
                        ci.imm_idx = call_idx;
                        ci.fl |= m::MIF_WFLAGS;
                        cx.emit(ci);
                        mf.called = true;
                        if addend != 0 {
                            let tv = mf.new_vreg(false);
                            cx.emit_copy(tv, x::RAX, 8, false);
                            cx.emit_lea(mf, dst, MemOp { base: tv, idx: m::NO_REG, scale: 0, disp: addend }, false);
                        } else {
                            cx.emit_copy(dst, x::RAX, 8, false);
                        }
                        continue;
                    }
                    let sid = mf.push_sym(t.a, addend, false);
                    let mut sa = m::minit(m::MI_SYMADDR, 8);
                    sa.dst = dst;
                    sa.disp = sid as i32;
                    sa.sub = if cfg.win {
                        1u8
                    } else {
                        2u8
                    };
                    cx.emit(sa);
                    continue;
                }
                let is_got = ps.ext || p.pic && ps.linkage == SL_GLOBAL;
                if is_got && addend != 0 {
                    let tv = mf.new_vreg(false);
                    let sid = mf.push_sym(t.a, 0, true);
                    let mut sa = m::minit(m::MI_SYMADDR, 8);
                    sa.dst = tv;
                    sa.disp = sid as i32;
                    sa.fl |= m::MIF_REMAT | m::MIF_GOT;
                    mf.vreg_remat[(tv - m::VREG_BASE) as usize] = true;
                    cx.emit(sa);
                    cx.emit_lea(mf, dst, MemOp { base: tv, idx: m::NO_REG, scale: 0, disp: addend }, false);
                } else {
                    let sid = mf.push_sym(t.a, addend, is_got);
                    let mut sa = m::minit(m::MI_SYMADDR, 8);
                    sa.dst = dst;
                    sa.disp = sid as i32;
                    sa.fl |= m::MIF_REMAT | ast::pick(is_got, m::MIF_GOT, 0u16);
                    mf.vreg_remat[(dst - m::VREG_BASE) as usize] = true;
                    cx.emit(sa);
                }
                continue;
            }
            if op == O_PTRADD {
                let dst = cx.inst_vreg[i as usize];
                let off = t.c as i32;
                if t.b == VNONE {
                    let mem = cx.resolve_addr(cr, mf, i, 0);
                    if mem.idx == m::NO_REG && mem.disp == 0 && is_vreg(mem.base) {
                        cx.emit_copy(dst, mem.base, 8, false);
                    } else if mem.base == m::MEM_RIP {
                        let mut sa = m::minit(m::MI_SYMADDR, 8);
                        sa.dst = dst;
                        sa.disp = mem.disp;
                        sa.fl |= m::MIF_REMAT;
                        mf.vreg_remat[(dst - m::VREG_BASE) as usize] = true;
                        cx.emit(sa);
                    } else {
                        cx.emit_lea(mf, dst, mem, true);
                    }
                } else {
                    let ity = b.type_of(t.b);
                    let ib = type_bytes(ity, 8) as u8;
                    let idx64 = if ib < 8 {
                        let tv = mf.new_vreg(false);
                        cx.emit_movsx(tv, cx.use_vreg(t.b), ib, 8);
                        tv
                    } else {
                        cx.use_vreg(t.b)
                    };
                    let sc = scale_of(t);
                    let base_m = cx.resolve_addr(cr, mf, t.a, off);
                    let (b_reg, b_disp) = if base_m.idx == m::NO_REG && base_m.base != m::MEM_RIP {
                        (base_m.base, base_m.disp)
                    } else {
                        (cx.use_vreg(t.a), off)
                    };
                    if sc == 0 {
                        cx.emit_lea(mf, dst, MemOp { base: b_reg, idx: m::NO_REG, scale: 0, disp: b_disp }, true);
                    } else if sc == 1 || sc == 2 || sc == 4 || sc == 8 {
                        cx.emit_lea(
                            mf,
                            dst,
                            MemOp { base: b_reg, idx: idx64, scale: sc.trailing_zeros() as u8, disp: b_disp },
                            false,
                        );
                    } else {
                        let sv = mf.new_vreg(false);
                        let mut sib_sc: u8 = 0;
                        if sc > 0 && (sc & sc - 1) == 0 {
                            let sh = sc.trailing_zeros() as u32;
                            let mut shi = m::minit(m::MI_SHIFT_RI, 8);
                            shi.sub = x::SHL as u8;
                            shi.dst = sv;
                            shi.src0 = idx64;
                            shi.imm_idx = mf.push_imm(sh);
                            shi.disp = sh as i32;
                            shi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(shi);
                        } else {
                            let p = if sc > 0 {
                                sc.trailing_zeros().min(3) as u32
                            } else {
                                0u32
                            };
                            let odd = if sc > 0 {
                                sc >> p
                            } else {
                                0
                            };
                            if sc > 0 && (odd == 3 || odd == 5 || odd == 9) {
                                let k_sc: u8 = if odd == 3 {
                                    1
                                } else if odd == 5 {
                                    2
                                } else {
                                    3
                                };
                                cx.emit_lea(mf, sv, MemOp { base: idx64, idx: idx64, scale: k_sc, disp: 0 }, false);
                                sib_sc = p as u8;
                            } else {
                                let mut mul = m::minit(m::MI_IMUL_RRI, 8);
                                mul.dst = sv;
                                mul.src0 = idx64;
                                mul.imm_idx = mf.push_imm(sc);
                                mul.disp = sc as i32;
                                mul.fl |= m::MIF_WFLAGS;
                                cx.emit(mul);
                            }
                        }
                        cx.ptradd_sh_base[i as usize] = b_reg;
                        cx.ptradd_sh_idx[i as usize] = sv;
                        cx.ptradd_sh_scale[i as usize] = sib_sc;
                        cx.ptradd_sh_disp[i as usize] = b_disp;
                        cx.ptradd_sh_ord[i as usize] = cx.cur_ord;
                        cx.emit_lea(mf, dst, MemOp { base: b_reg, idx: sv, scale: sib_sc, disp: b_disp }, false);
                    }
                }
                continue;
            }
            // Rotation idiom on O_OR / O_ADD / O_XOR.
            if (op == O_OR || op == O_ADD || op == O_XOR) && (t.a & (VPARAM | VFLAG)) == 0 && cx.skip_inst[t.a as usize] {
                let rot = lv::rotate_of(b, i);
                if rot.x != VNONE && rot.y == rot.x {
                    let rsz = type_bytes(t.ty, 8) as u8;
                    let dst = cx.inst_vreg[i as usize];
                    if rot.amt == VNONE {
                        if cfg.cpu.bmi2 && rsz >= 4 {
                            let bits = rsz as u32 * 8;
                            let rk = (bits - rot.k) % bits;
                            let mut bi = m::minit(m::MI_BIT, rsz);
                            bi.sub = m::BIT_RORX;
                            bi.dst = dst;
                            bi.src0 = cx.use_vreg(rot.x);
                            bi.disp = rk as i32;
                            cx.emit(bi);
                        } else {
                            let mut ins = m::minit(m::MI_SHIFT_RI, rsz);
                            ins.sub = x::ROL as u8;
                            ins.dst = dst;
                            ins.src0 = cx.use_vreg(rot.x);
                            ins.imm_idx = mf.push_imm(rot.k);
                            ins.disp = rot.k as i32;
                            ins.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(ins);
                        }
                    } else {
                        cx.emit_copy(x::RCX, cx.use_vreg(rot.amt), 4, false);
                        let mut ins = m::minit(m::MI_SHIFT_CL, rsz);
                        ins.sub = ast::pick(rot.right, x::ROR as u8, x::ROL as u8);
                        ins.dst = dst;
                        ins.src0 = cx.use_vreg(rot.x);
                        ins.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(ins);
                    }
                    continue;
                }
            }
            if op == O_ADD || op == O_SUB || op == O_AND || op == O_OR || op == O_XOR {
                if t.ty == T_I128 {
                    let dst_lo = cx.inst_vreg[i as usize];
                    let dst_hi = cx.inst_vreg_hi[i as usize];
                    if op == O_OR {
                        let (wl, wh) = lv::pair_join(b, &cr.lv.pfold, i);
                        if wl != VNONE && b.type_of(wl) == T_I64 && b.type_of(wh) == T_I64 {
                            cx.emit_copy(dst_lo, cx.use_vreg(wl), 8, false);
                            cx.emit_copy(dst_hi, cx.use_vreg(wh), 8, false);
                            continue;
                        }
                    }
                    let aop0 = if op == O_ADD {
                        x::ADD as u8
                    } else if op == O_SUB {
                        x::SUB as u8
                    } else {
                        alu_of(op)
                    };
                    let aop1 = if op == O_ADD {
                        x::ADC as u8
                    } else if op == O_SUB {
                        x::SBB as u8
                    } else {
                        alu_of(op)
                    };
                    let (lhs, rhs) = if op != O_SUB && cx.dies_at(t.b, i) && !cx.dies_at(t.a, i) {
                        (t.b, t.a)
                    } else {
                        (t.a, t.b)
                    };
                    let mut i0 = m::minit(m::MI_ALU_RR, 8);
                    i0.sub = aop0;
                    i0.dst = dst_lo;
                    i0.src0 = cx.use_vreg(lhs);
                    i0.src1 = cx.use_vreg(rhs);
                    i0.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    cx.emit(i0);
                    let mut i1 = m::minit(m::MI_ALU_RR, 8);
                    i1.sub = aop1;
                    i1.dst = dst_hi;
                    i1.src0 = cx.use_vreg_hi(lhs);
                    i1.src1 = cx.use_vreg_hi(rhs);
                    i1.fl |= m::MIF_TIED | m::MIF_WFLAGS | ast::pick(op == O_ADD || op == O_SUB, m::MIF_RFLAGS, 0u16);
                    cx.emit(i1);
                    continue;
                }
                let bits = type_bits(t.ty, 8);
                let sz = wsz(bits);
                let aop = alu_of(op);
                let dst = cx.inst_vreg[i as usize];
                if cx.bsr_src[i as usize] != VNONE {
                    let mut bi = m::minit(m::MI_BIT, sz);
                    bi.sub = m::BIT_BSR;
                    bi.dst = dst;
                    bi.src0 = cx.use_vreg(cx.bsr_src[i as usize]);
                    bi.fl |= m::MIF_WFLAGS;
                    cx.emit(bi);
                    continue;
                }
                if cx.bit_hi8_src[i as usize] != VNONE {
                    let mut bi = m::minit(m::MI_BIT, sz);
                    bi.sub = m::BIT_HI8;
                    bi.dst = dst;
                    bi.src0 = cx.use_vreg(cx.bit_hi8_src[i as usize]);
                    bi.fl |= m::MIF_WFLAGS;
                    cx.emit(bi);
                    continue;
                }
                // BMI1: `x & (x - 1)` BLSR, `x ^ (x - 1)` BLSMSK, `x & -x` BLSI, and `!a & b` ANDN.
                if cfg.cpu.bmi1 && bits >= 32 && (op == O_AND || op == O_XOR) {
                    let (bkind, bs, bxv) = lv::bls_parts(b, t);
                    if bkind != 0 && (bs & (VPARAM | VFLAG)) == 0 && cx.skip_inst[bs as usize] {
                        let mut bi = m::minit(m::MI_BIT, sz);
                        bi.sub = if bkind == x::BLSR {
                            m::BIT_BLSR
                        } else if bkind == x::BLSMSK {
                            m::BIT_BLSMSK
                        } else {
                            m::BIT_BLSI
                        };
                        bi.dst = dst;
                        bi.src0 = cx.use_vreg(bxv);
                        bi.fl |= m::MIF_WFLAGS;
                        cx.emit(bi);
                        continue;
                    }
                    if op == O_AND {
                        let na = (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_NOT && cx.skip_inst[t.a as usize];
                        let nb = !na && (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && b.insts[t.b as usize].op == O_NOT && cx.skip_inst[t.b as usize];
                        if na || nb {
                            let (not_v, other_v) = if na {
                                (t.a, t.b)
                            } else {
                                (t.b, t.a)
                            };
                            let mut an = m::minit(m::MI_SHX, sz);
                            an.sub = m::SHX_ANDN;
                            an.dst = dst;
                            an.src0 = cx.use_vreg(b.insts[not_v as usize].a);
                            an.src1 = cx.use_vreg(other_v);
                            an.fl |= m::MIF_WFLAGS;
                            cx.emit(an);
                            continue;
                        }
                    }
                }
                if cx.add_lea_shl[i as usize] != NONE {
                    let sv = cx.add_lea_shl[i as usize];
                    let st = b.insts[sv as usize];
                    let ov = if sv == t.b {
                        t.a
                    } else {
                        t.b
                    };
                    if st.op == O_SHL {
                        let mut sh_k: u64 = 0;
                        let _ = lv::const_of(b, st.b, &mut sh_k);
                        let mem = MemOp { base: cx.use_vreg(ov), idx: cx.use_vreg(st.a), scale: sh_k as u8, disp: 0 };
                        cx.emit_lea_sz(mf, dst, mem, sz, false);
                    } else if st.op == O_MUL {
                        let mut mk: u64 = 0;
                        let mb = lv::const_of(b, st.b, &mut mk);
                        let mv = ast::pick(mb, st.a, st.b);
                        if !mb {
                            let _ = lv::const_of(b, st.a, &mut mk);
                        }
                        let sc: u8 = if mk == 8 {
                            3
                        } else if mk == 4 {
                            2
                        } else {
                            1
                        };
                        let mem = MemOp { base: cx.use_vreg(ov), idx: cx.use_vreg(mv), scale: sc, disp: 0 };
                        cx.emit_lea_sz(mf, dst, mem, sz, false);
                    } else {
                        let mut imm: i32 = 0;
                        if imm32_of(b, ov, bits, &mut imm) {
                            let mem = MemOp { base: cx.use_vreg(st.a), idx: cx.use_vreg(st.b), scale: 0, disp: imm };
                            cx.emit_lea_sz(mf, dst, mem, sz, false);
                        } else {
                            let ib = imm32_of(b, st.b, bits, &mut imm);
                            if !ib {
                                let _ = imm32_of(b, st.a, bits, &mut imm);
                            }
                            let rv = ast::pick(ib, st.a, st.b);
                            let mem = MemOp { base: cx.use_vreg(ov), idx: cx.use_vreg(rv), scale: 0, disp: imm };
                            cx.emit_lea_sz(mf, dst, mem, sz, false);
                        }
                    }
                    continue;
                }
                let lb = (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && cx.fold_load[t.b as usize] == i;
                let la = !lb && op != O_SUB && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && cx.fold_load[t.a as usize] == i;
                if lb || la {
                    let (ld_v, reg_v) = if lb {
                        (t.b, t.a)
                    } else {
                        (t.a, t.b)
                    };
                    let lt = b.insts[ld_v as usize];
                    let mem = cx.resolve_addr(cr, mf, lt.a, lt.c as i32);
                    let mut ins = m::minit(m::MI_ALU_RM, sz);
                    ins.sub = aop;
                    ins.dst = dst;
                    ins.src0 = cx.use_vreg(reg_v);
                    ins.base = mem.base;
                    ins.idx = mem.idx;
                    ins.scale = mem.scale;
                    ins.disp = mem.disp;
                    ins.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    cx.emit(ins);
                    continue;
                }
                // Top-bit flip (`add/sub/xor x, 1<<63`) or single high-bit `xor x, 1<<k` (`k >= 31`) -> `btc r64, k`.
                if bits == 64 && (op == O_ADD || op == O_SUB || op == O_XOR) {
                    let mut kv: u64 = 0;
                    let kb = lv::const_of(b, t.b, &mut kv);
                    let ka = !kb && op != O_SUB && lv::const_of(b, t.a, &mut kv);
                    if (kb || ka) && (kv == 0x8000000000000000u64 || op == O_XOR && kv >= 1u64 << 31 && (kv & kv - 1) == 0) {
                        let rv = if kb {
                            t.a
                        } else {
                            t.b
                        };
                        let mut bi = m::minit(m::MI_BIT, 8);
                        bi.sub = m::BIT_BTC_RI;
                        bi.dst = dst;
                        bi.src0 = cx.use_vreg(rv);
                        bi.disp = kv.trailing_zeros() as i32;
                        bi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(bi);
                        continue;
                    }
                }
                if op == O_AND && bits == 64 {
                    let mut mask_u: u64 = 0;
                    let mb = lv::const_of(b, t.b, &mut mask_u);
                    let ma = !mb && lv::const_of(b, t.a, &mut mask_u);
                    if mb || ma {
                        let ov = if mb {
                            t.a
                        } else {
                            t.b
                        };
                        if mask_u == 0xFFFFFFFFu64 {
                            cx.emit_movzx(dst, cx.use_vreg(ov), 4, 8);
                            continue;
                        }
                        if (mask_u == 0xFFu64 || mask_u == 0xFFFFu64) && !cx.dies_at(ov, i) {
                            let from_b: u8 = if mask_u == 0xFFu64 {
                                1u8
                            } else {
                                2u8
                            };
                            cx.emit_movzx(dst, cx.use_vreg(ov), from_b, 8);
                            continue;
                        }
                    }
                }
                let mut imm: i32 = 0;
                let ib = imm32_of(b, t.b, bits, &mut imm);
                let ia = !ib && is_comm_gp(op) && imm32_of(b, t.a, bits, &mut imm);
                if ib || ia {
                    let reg_v = if ib {
                        t.a
                    } else {
                        t.b
                    };
                    let rv = cx.use_vreg(reg_v);
                    let mut ins = m::minit(m::MI_ALU_RI, sz);
                    ins.sub = aop;
                    ins.dst = dst;
                    ins.src0 = rv;
                    ins.imm_idx = mf.push_imm(imm);
                    ins.disp = imm;
                    ins.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    cx.emit(ins);
                    continue;
                }
                let (s0, s1) = if is_comm_gp(op) && cx.dies_at(t.b, i) && !cx.dies_at(t.a, i) {
                    (cx.use_vreg(t.b), cx.use_vreg(t.a))
                } else {
                    (cx.use_vreg(t.a), cx.use_vreg(t.b))
                };
                let rsz = if bits == 8 && (op == O_AND || op == O_OR || op == O_XOR) {
                    1u8
                } else {
                    sz
                };
                let mut ins = m::minit(m::MI_ALU_RR, rsz);
                ins.sub = aop;
                ins.dst = dst;
                ins.src0 = s0;
                ins.src1 = s1;
                ins.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                cx.emit(ins);
                if op == O_SUB && bits >= 32 {
                    cx.last_sub_a = t.a;
                    cx.last_sub_b = t.b;
                    cx.last_sub_ty = t.ty;
                }
                continue;
            }
            if op == O_MUL {
                if t.ty == T_I128 {
                    let dst_lo = cx.inst_vreg[i as usize];
                    let dst_hi = cx.inst_vreg_hi[i as usize];
                    let al = cx.use_vreg(t.a);
                    let bl = cx.use_vreg(t.b);
                    if i128_is_sext64(b, t.a) && i128_is_sext64(b, t.b) {
                        cx.emit_copy(x::RAX, al, 8, false);
                        let mut smul = m::minit(m::MI_IDIV, 8);
                        smul.sub = m::DIV_SMUL;
                        smul.src0 = bl;
                        smul.fl |= m::MIF_WFLAGS;
                        cx.emit(smul);
                        cx.emit_copy(dst_lo, x::RAX, 8, false);
                        cx.emit_copy(dst_hi, x::RDX, 8, false);
                        continue;
                    }
                    let az = i128_is_zext64(b, t.a);
                    let bz = i128_is_zext64(b, t.b);
                    if az && bz {
                        cx.emit_copy(x::RAX, al, 8, false);
                        let mut umul = m::minit(m::MI_IDIV, 8);
                        umul.sub = m::DIV_UMUL;
                        umul.src0 = bl;
                        umul.fl |= m::MIF_WFLAGS;
                        cx.emit(umul);
                        cx.emit_copy(dst_lo, x::RAX, 8, false);
                        cx.emit_copy(dst_hi, x::RDX, 8, false);
                        continue;
                    }
                    let mut h: u32 = m::NO_REG;
                    if !bz {
                        let bh = cx.use_vreg_hi(t.b);
                        let h1 = mf.new_vreg(false);
                        let mut m1 = m::minit(m::MI_IMUL_RR, 8);
                        m1.dst = h1;
                        m1.src0 = al;
                        m1.src1 = bh;
                        m1.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(m1);
                        h = h1;
                    }
                    if !az {
                        let ah = cx.use_vreg_hi(t.a);
                        let h2 = mf.new_vreg(false);
                        let mut m2 = m::minit(m::MI_IMUL_RR, 8);
                        m2.dst = h2;
                        m2.src0 = ah;
                        m2.src1 = bl;
                        m2.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(m2);
                        if h != m::NO_REG {
                            let hsum = mf.new_vreg(false);
                            let mut ha = m::minit(m::MI_ALU_RR, 8);
                            ha.sub = x::ADD as u8;
                            ha.dst = hsum;
                            ha.src0 = h;
                            ha.src1 = h2;
                            ha.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(ha);
                            h = hsum;
                        } else {
                            h = h2;
                        }
                    }
                    cx.emit_copy(x::RAX, al, 8, false);
                    let mut umul = m::minit(m::MI_IDIV, 8);
                    umul.sub = m::DIV_UMUL;
                    umul.src0 = bl;
                    umul.fl |= m::MIF_WFLAGS;
                    cx.emit(umul);
                    cx.emit_copy(dst_lo, x::RAX, 8, false);
                    let hi0 = mf.new_vreg(false);
                    cx.emit_copy(hi0, x::RDX, 8, false);
                    let mut ha2 = m::minit(m::MI_ALU_RR, 8);
                    ha2.sub = x::ADD as u8;
                    ha2.dst = dst_hi;
                    ha2.src0 = hi0;
                    ha2.src1 = h;
                    ha2.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    cx.emit(ha2);
                    continue;
                }
                let bits = type_bits(t.ty, 8);
                let sz = wsz(bits);
                let dst = cx.inst_vreg[i as usize];
                if cx.twin_second[i as usize] {
                    continue;
                }
                if cx.twin_mul[i as usize] != NONE {
                    let tj_i = cx.twin_mul[i as usize];
                    let sgn = b.insts[tj_i as usize].op == O_MULHS;
                    let lb = (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && cx.fold_load[t.b as usize] == i;
                    let la = !lb && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && cx.fold_load[t.a as usize] == i;
                    if lb || la {
                        let (ld_v, reg_v) = if lb {
                            (t.b, t.a)
                        } else {
                            (t.a, t.b)
                        };
                        let lt = b.insts[ld_v as usize];
                        let mem = cx.resolve_addr(cr, mf, lt.a, lt.c as i32);
                        cx.emit_copy(x::RAX, cx.use_vreg(reg_v), 8, false);
                        let mut mul = m::minit(m::MI_IDIV, 8);
                        mul.sub = ast::pick(sgn, m::DIV_SMUL, m::DIV_UMUL);
                        mul.base = mem.base;
                        mul.idx = mem.idx;
                        mul.scale = mem.scale;
                        mul.disp = mem.disp;
                        mul.fl |= m::MIF_WFLAGS;
                        cx.emit(mul);
                    } else {
                        let ra = cx.use_vreg(t.a);
                        let rb = cx.use_vreg(t.b);
                        cx.emit_copy(x::RAX, ra, 8, false);
                        let mut mul = m::minit(m::MI_IDIV, 8);
                        mul.sub = ast::pick(sgn, m::DIV_SMUL, m::DIV_UMUL);
                        mul.src0 = rb;
                        mul.fl |= m::MIF_WFLAGS;
                        cx.emit(mul);
                    }
                    cx.emit_copy(dst, x::RAX, 8, false);
                    cx.emit_copy(cx.inst_vreg[tj_i as usize], x::RDX, 8, false);
                    continue;
                }
                let lb = (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && cx.fold_load[t.b as usize] == i;
                let la = !lb && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && cx.fold_load[t.a as usize] == i;
                if lb || la {
                    let (ld_v, reg_v) = if lb {
                        (t.b, t.a)
                    } else {
                        (t.a, t.b)
                    };
                    let lt = b.insts[ld_v as usize];
                    let mem = cx.resolve_addr(cr, mf, lt.a, lt.c as i32);
                    let mut ins = m::minit(m::MI_IMUL_RM, sz);
                    ins.dst = dst;
                    ins.src0 = cx.use_vreg(reg_v);
                    ins.base = mem.base;
                    ins.idx = mem.idx;
                    ins.scale = mem.scale;
                    ins.disp = mem.disp;
                    ins.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    cx.emit(ins);
                    continue;
                }
                let mut imm: i32 = 0;
                let ib = imm32_of(b, t.b, bits, &mut imm);
                let ia = !ib && imm32_of(b, t.a, bits, &mut imm);
                if ib || ia {
                    let reg_v = if ib {
                        t.a
                    } else {
                        t.b
                    };
                    if (sz == 4 || sz == 8) && (imm == 3 || imm == 5 || imm == 9) {
                        let rv = cx.use_vreg(reg_v);
                        let sc: u8 = if imm == 3 {
                            1u8
                        } else if imm == 5 {
                            2u8
                        } else {
                            3u8
                        };
                        cx.emit_lea_sz(mf, dst, MemOp { base: rv, idx: rv, scale: sc, disp: 0 }, sz, false);
                        continue;
                    }
                    let mut ins = m::minit(m::MI_IMUL_RRI, sz);
                    ins.dst = dst;
                    ins.src0 = cx.use_vreg(reg_v);
                    ins.imm_idx = mf.push_imm(imm);
                    ins.disp = imm;
                    ins.fl |= m::MIF_WFLAGS; // 3-address! NOT tied!
                    cx.emit(ins);
                    continue;
                }
                let (s0, s1) = if cx.dies_at(t.b, i) && !cx.dies_at(t.a, i) {
                    (cx.use_vreg(t.b), cx.use_vreg(t.a))
                } else {
                    (cx.use_vreg(t.a), cx.use_vreg(t.b))
                };
                let mut ins = m::minit(m::MI_IMUL_RR, sz);
                ins.dst = dst;
                ins.src0 = s0;
                ins.src1 = s1;
                ins.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                cx.emit(ins);
                continue;
            }
            if op == O_MULHU || op == O_MULHS {
                if cx.twin_second[i as usize] {
                    continue;
                }
                let sgn = op == O_MULHS;
                let bits = type_bits(t.ty, 8);
                if bits == 64 {
                    let lb = (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && cx.fold_load[t.b as usize] == i;
                    let la = !lb && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && cx.fold_load[t.a as usize] == i;
                    if lb || la {
                        let (ld_v, reg_v) = if lb {
                            (t.b, t.a)
                        } else {
                            (t.a, t.b)
                        };
                        let lt = b.insts[ld_v as usize];
                        let mem = cx.resolve_addr(cr, mf, lt.a, lt.c as i32);
                        cx.emit_copy(x::RAX, cx.use_vreg(reg_v), 8, false);
                        let mut mul = m::minit(m::MI_IDIV, 8);
                        mul.sub = ast::pick(sgn, m::DIV_SMUL, m::DIV_UMUL);
                        mul.base = mem.base;
                        mul.idx = mem.idx;
                        mul.scale = mem.scale;
                        mul.disp = mem.disp;
                        mul.fl |= m::MIF_WFLAGS;
                        cx.emit(mul);
                    } else {
                        let ra = cx.use_vreg(t.a);
                        let rb = cx.use_vreg(t.b);
                        cx.emit_copy(x::RAX, ra, 8, false);
                        let mut mul = m::minit(m::MI_IDIV, 8);
                        mul.sub = ast::pick(sgn, m::DIV_SMUL, m::DIV_UMUL);
                        mul.src0 = rb;
                        mul.fl |= m::MIF_WFLAGS;
                        cx.emit(mul);
                    }
                    if cx.twin_mul[i as usize] != NONE {
                        cx.emit_copy(cx.inst_vreg[cx.twin_mul[i as usize] as usize], x::RAX, 8, false);
                    }
                    cx.emit_copy(cx.inst_vreg[i as usize], x::RDX, 8, false);
                    continue;
                }
                let eb = (bits / 8) as u8;
                let ea = mf.new_vreg(false);
                let eb_v = mf.new_vreg(false);
                if sgn {
                    cx.emit_movsx(ea, cx.use_vreg(t.a), eb, 8);
                    cx.emit_movsx(eb_v, cx.use_vreg(t.b), eb, 8);
                } else {
                    cx.emit_movzx(ea, cx.use_vreg(t.a), eb, 8);
                    cx.emit_movzx(eb_v, cx.use_vreg(t.b), eb, 8);
                }
                let prod = mf.new_vreg(false);
                let mut mul = m::minit(m::MI_IMUL_RR, 8);
                mul.dst = prod;
                mul.src0 = ea;
                mul.src1 = eb_v;
                mul.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                cx.emit(mul);
                let mut sh = m::minit(m::MI_SHIFT_RI, 8);
                sh.sub = ast::pick(sgn, x::SAR as u8, x::SHR as u8);
                sh.dst = cx.inst_vreg[i as usize];
                sh.src0 = prod;
                sh.imm_idx = mf.push_imm(bits);
                sh.disp = bits as i32;
                sh.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                cx.emit(sh);
                continue;
            }
            if op == O_SDIV || op == O_UDIV || op == O_SREM || op == O_UREM {
                if t.ty == T_I128 {
                    let ek: u8 = if op == O_SDIV {
                        13u8
                    } else if op == O_UDIV {
                        14u8
                    } else if op == O_SREM {
                        15u8
                    } else {
                        16u8
                    };
                    let abi_clob = ast::pick(cfg.win, ABI_CLOB_WIN, ABI_CLOB_SYSV);
                    if cfg.win {
                        if cx.i128_div_offs[0] == NONE {
                            cx.i128_div_offs[0] = cr.slot_alloc(16, 16);
                            cx.i128_div_offs[1] = cr.slot_alloc(16, 16);
                            cx.i128_div_offs[2] = cr.slot_alloc(16, 16);
                        }
                        let sr = cx.i128_div_offs[0];
                        let sa = cx.i128_div_offs[1];
                        let sb_o = cx.i128_div_offs[2];
                        let mut st = m::minit(m::MI_STORE, 8);
                        st.src0 = cx.use_vreg(t.a);
                        st.base = m::MEM_RSP;
                        st.disp = sa as i32;
                        cx.emit(st);
                        st.src0 = cx.use_vreg_hi(t.a);
                        st.disp = sa as i32 + 8;
                        cx.emit(st);
                        st.src0 = cx.use_vreg(t.b);
                        st.disp = sb_o as i32;
                        cx.emit(st);
                        st.src0 = cx.use_vreg_hi(t.b);
                        st.disp = sb_o as i32 + 8;
                        cx.emit(st);
                        cx.emit_lea(
                            mf,
                            x::RCX,
                            MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: sr as i32 },
                            false,
                        );
                        cx.emit_lea(
                            mf,
                            x::RDX,
                            MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: sa as i32 },
                            false,
                        );
                        cx.emit_lea(
                            mf,
                            x::R8,
                            MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: sb_o as i32 },
                            false,
                        );
                        let amask = bit(x::RCX) | bit(x::RDX) | bit(x::R8);
                        let call_idx = mf.calls.len() as u32;
                        mf.calls.push(
                            m::MirCall {
                                sym: NONE,
                                ext_kind: ek,
                                is_indirect: false,
                                is_tail: false,
                                is_noret: false,
                                has_al: false,
                                al_count: 0,
                                arg_mask: amask,
                                ret_mask: 0,
                                clob_mask: abi_clob | amask,
                            },
                        );
                        let mut ci = m::minit(m::MI_CALL, 0);
                        ci.imm_idx = call_idx;
                        ci.fl |= m::MIF_WFLAGS;
                        cx.emit(ci);
                        mf.called = true;
                        let mut ld = m::minit(m::MI_LOAD, 8);
                        ld.dst = cx.inst_vreg[i as usize];
                        ld.base = m::MEM_RSP;
                        ld.disp = sr as i32;
                        cx.emit(ld);
                        ld.dst = cx.inst_vreg_hi[i as usize];
                        ld.disp = sr as i32 + 8;
                        cx.emit(ld);
                    } else {
                        let al = cx.use_vreg(t.a);
                        let ah = cx.use_vreg_hi(t.a);
                        let bl = cx.use_vreg(t.b);
                        let bh = cx.use_vreg_hi(t.b);
                        cx.emit_copy(x::RDI, al, 8, false);
                        cx.emit_copy(x::RSI, ah, 8, false);
                        cx.emit_copy(x::RDX, bl, 8, false);
                        cx.emit_copy(x::RCX, bh, 8, false);
                        let amask = bit(x::RDI) | bit(x::RSI) | bit(x::RDX) | bit(x::RCX);
                        let rmask = bit(x::RAX) | bit(x::RDX);
                        let call_idx = mf.calls.len() as u32;
                        mf.calls.push(
                            m::MirCall {
                                sym: NONE,
                                ext_kind: ek,
                                is_indirect: false,
                                is_tail: false,
                                is_noret: false,
                                has_al: false,
                                al_count: 0,
                                arg_mask: amask,
                                ret_mask: rmask,
                                clob_mask: abi_clob | amask | rmask,
                            },
                        );
                        let mut ci = m::minit(m::MI_CALL, 0);
                        ci.imm_idx = call_idx;
                        ci.fl |= m::MIF_WFLAGS;
                        cx.emit(ci);
                        mf.called = true;
                        cx.emit_copy(cx.inst_vreg[i as usize], x::RAX, 8, false);
                        cx.emit_copy(cx.inst_vreg_hi[i as usize], x::RDX, 8, false);
                    }
                    continue;
                }
                let bits = type_bits(t.ty, 8);
                let sz = wsz(bits);
                let sgn = op == O_SDIV || op == O_SREM;
                let is_div = op == O_SDIV || op == O_UDIV;
                let dsub = if op == O_UDIV {
                    m::DIV_UDIV
                } else if op == O_SDIV {
                    m::DIV_SDIV
                } else if op == O_UREM {
                    m::DIV_UREM
                } else {
                    m::DIV_SREM
                };
                let div_v = if bits < 32 {
                    let eb = (bits / 8) as u8;
                    let tv = mf.new_vreg(false);
                    if sgn {
                        cx.emit_movsx(tv, cx.use_vreg(t.b), eb, 4);
                        cx.emit_movsx(x::RAX, cx.use_vreg(t.a), eb, 4);
                    } else {
                        cx.emit_movzx(tv, cx.use_vreg(t.b), eb, 4);
                        cx.emit_movzx(x::RAX, cx.use_vreg(t.a), eb, 4);
                    }
                    tv
                } else {
                    cx.emit_copy(x::RAX, cx.use_vreg(t.a), sz, false);
                    cx.use_vreg(t.b)
                };
                let mut dv = m::minit(m::MI_IDIV, sz);
                dv.sub = dsub;
                dv.src0 = div_v;
                dv.fl |= m::MIF_WFLAGS;
                cx.emit(dv);
                cx.emit_copy(cx.inst_vreg[i as usize], ast::pick(is_div, x::RAX, x::RDX), sz, false);
                continue;
            }
            if op == O_SHL || op == O_LSHR || op == O_ASHR {
                if t.ty == T_I128 {
                    let dst_lo = cx.inst_vreg[i as usize];
                    let dst_hi = cx.inst_vreg_hi[i as usize];
                    let al = cx.use_vreg(t.a);
                    let ah = cx.use_vreg_hi(t.a);
                    let mut amt: u32 = 0;
                    if wconst_shift_amt(b, t.b, &mut amt) {
                        if amt == 0 {
                            cx.emit_copy(dst_lo, al, 8, false);
                            cx.emit_copy(dst_hi, ah, 8, false);
                        } else if amt == 64 {
                            if op == O_SHL {
                                cx.emit_movi(mf, dst_lo, 0, 8, true);
                                cx.emit_copy(dst_hi, al, 8, false);
                            } else {
                                cx.emit_copy(dst_lo, ah, 8, false);
                                if op == O_ASHR {
                                    let mut sar = m::minit(m::MI_SHIFT_RI, 8);
                                    sar.sub = x::SAR as u8;
                                    sar.dst = dst_hi;
                                    sar.src0 = ah;
                                    sar.imm_idx = mf.push_imm(63);
                                    sar.disp = 63;
                                    sar.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                                    cx.emit(sar);
                                } else {
                                    cx.emit_movi(mf, dst_hi, 0, 8, true);
                                }
                            }
                        } else if amt > 64 {
                            let k = amt - 64;
                            if op == O_SHL {
                                cx.emit_movi(mf, dst_lo, 0, 8, true);
                                let mut sh = m::minit(m::MI_SHIFT_RI, 8);
                                sh.sub = x::SHL as u8;
                                sh.dst = dst_hi;
                                sh.src0 = al;
                                sh.imm_idx = mf.push_imm(k);
                                sh.disp = k as i32;
                                sh.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                                cx.emit(sh);
                            } else {
                                let mut sh = m::minit(m::MI_SHIFT_RI, 8);
                                sh.sub = ast::pick(op == O_ASHR, x::SAR as u8, x::SHR as u8);
                                sh.dst = dst_lo;
                                sh.src0 = ah;
                                sh.imm_idx = mf.push_imm(k);
                                sh.disp = k as i32;
                                sh.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                                cx.emit(sh);
                                if op == O_ASHR {
                                    let mut sar = m::minit(m::MI_SHIFT_RI, 8);
                                    sar.sub = x::SAR as u8;
                                    sar.dst = dst_hi;
                                    sar.src0 = ah;
                                    sar.imm_idx = mf.push_imm(63);
                                    sar.disp = 63;
                                    sar.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                                    cx.emit(sar);
                                } else {
                                    cx.emit_movi(mf, dst_hi, 0, 8, true);
                                }
                            }
                        } else if op == O_SHL {
                            let t1 = mf.new_vreg(false);
                            let mut s1 = m::minit(m::MI_SHIFT_RI, 8);
                            s1.sub = x::SHL as u8;
                            s1.dst = t1;
                            s1.src0 = ah;
                            s1.imm_idx = mf.push_imm(amt);
                            s1.disp = amt as i32;
                            s1.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(s1);
                            let t2 = mf.new_vreg(false);
                            let mut s2 = m::minit(m::MI_SHIFT_RI, 8);
                            s2.sub = x::SHR as u8;
                            s2.dst = t2;
                            s2.src0 = al;
                            s2.imm_idx = mf.push_imm(64 - amt);
                            s2.disp = (64 - amt) as i32;
                            s2.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(s2);
                            let mut o0 = m::minit(m::MI_ALU_RR, 8);
                            o0.sub = x::OR as u8;
                            o0.dst = dst_hi;
                            o0.src0 = t1;
                            o0.src1 = t2;
                            o0.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(o0);
                            let mut s3 = m::minit(m::MI_SHIFT_RI, 8);
                            s3.sub = x::SHL as u8;
                            s3.dst = dst_lo;
                            s3.src0 = al;
                            s3.imm_idx = mf.push_imm(amt);
                            s3.disp = amt as i32;
                            s3.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(s3);
                        } else {
                            let t1 = mf.new_vreg(false);
                            let mut s1 = m::minit(m::MI_SHIFT_RI, 8);
                            s1.sub = x::SHR as u8;
                            s1.dst = t1;
                            s1.src0 = al;
                            s1.imm_idx = mf.push_imm(amt);
                            s1.disp = amt as i32;
                            s1.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(s1);
                            let t2 = mf.new_vreg(false);
                            let mut s2 = m::minit(m::MI_SHIFT_RI, 8);
                            s2.sub = x::SHL as u8;
                            s2.dst = t2;
                            s2.src0 = ah;
                            s2.imm_idx = mf.push_imm(64 - amt);
                            s2.disp = (64 - amt) as i32;
                            s2.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(s2);
                            let mut o0 = m::minit(m::MI_ALU_RR, 8);
                            o0.sub = x::OR as u8;
                            o0.dst = dst_lo;
                            o0.src0 = t1;
                            o0.src1 = t2;
                            o0.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(o0);
                            let mut s3 = m::minit(m::MI_SHIFT_RI, 8);
                            s3.sub = ast::pick(op == O_ASHR, x::SAR as u8, x::SHR as u8);
                            s3.dst = dst_hi;
                            s3.src0 = ah;
                            s3.imm_idx = mf.push_imm(amt);
                            s3.disp = amt as i32;
                            s3.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(s3);
                        }
                        continue;
                    }
                    // Variable 128-bit shift by `cnt & 127`.
                    let cnt = cx.use_vreg(t.b);
                    let cinv = mf.new_vreg(false);
                    let mut xk = m::minit(m::MI_ALU_RI, 4);
                    xk.sub = x::XOR as u8;
                    xk.dst = cinv;
                    xk.src0 = cnt;
                    xk.imm_idx = mf.push_imm(63);
                    xk.disp = 63;
                    xk.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    cx.emit(xk);
                    if op == O_SHL {
                        let lo_sh = mf.new_vreg(false);
                        cx.emit_copy(x::RCX, cnt, 4, false);
                        let mut s1 = m::minit(m::MI_SHIFT_CL, 8);
                        s1.sub = x::SHL as u8;
                        s1.dst = lo_sh;
                        s1.src0 = al;
                        s1.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(s1);
                        let hi_a = mf.new_vreg(false);
                        cx.emit_copy(x::RCX, cnt, 4, false);
                        let mut s2 = m::minit(m::MI_SHIFT_CL, 8);
                        s2.sub = x::SHL as u8;
                        s2.dst = hi_a;
                        s2.src0 = ah;
                        s2.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(s2);
                        let al1 = mf.new_vreg(false);
                        let mut s3 = m::minit(m::MI_SHIFT_RI, 8);
                        s3.sub = x::SHR as u8;
                        s3.dst = al1;
                        s3.src0 = al;
                        s3.imm_idx = mf.push_imm(1);
                        s3.disp = 1;
                        s3.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(s3);
                        let alc = mf.new_vreg(false);
                        cx.emit_copy(x::RCX, cinv, 4, false);
                        let mut s4 = m::minit(m::MI_SHIFT_CL, 8);
                        s4.sub = x::SHR as u8;
                        s4.dst = alc;
                        s4.src0 = al1;
                        s4.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(s4);
                        let hi63 = mf.new_vreg(false);
                        let mut o0 = m::minit(m::MI_ALU_RR, 8);
                        o0.sub = x::OR as u8;
                        o0.dst = hi63;
                        o0.src0 = hi_a;
                        o0.src1 = alc;
                        o0.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(o0);
                        let z = mf.new_vreg(false);
                        cx.emit_movi(mf, z, 0, 8, true);
                        let mut tst = m::minit(m::MI_TEST_RI, 4);
                        tst.src0 = cnt;
                        tst.imm_idx = mf.push_imm(64);
                        tst.disp = 64;
                        tst.fl |= m::MIF_WFLAGS;
                        cx.emit(tst);
                        let mut cm0 = m::minit(m::MI_CMOV_RR, 8);
                        cm0.sub = x::CC_NE as u8;
                        cm0.dst = dst_hi;
                        cm0.src0 = hi63;
                        cm0.src1 = lo_sh;
                        cm0.fl |= m::MIF_TIED | m::MIF_RFLAGS;
                        cx.emit(cm0);
                        let mut cm1 = m::minit(m::MI_CMOV_RR, 8);
                        cm1.sub = x::CC_NE as u8;
                        cm1.dst = dst_lo;
                        cm1.src0 = lo_sh;
                        cm1.src1 = z;
                        cm1.fl |= m::MIF_TIED | m::MIF_RFLAGS;
                        cx.emit(cm1);
                    } else {
                        let sop = ast::pick(op == O_ASHR, x::SAR as u8, x::SHR as u8);
                        let hi_sh = mf.new_vreg(false);
                        cx.emit_copy(x::RCX, cnt, 4, false);
                        let mut s1 = m::minit(m::MI_SHIFT_CL, 8);
                        s1.sub = sop;
                        s1.dst = hi_sh;
                        s1.src0 = ah;
                        s1.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(s1);
                        let lo_a = mf.new_vreg(false);
                        cx.emit_copy(x::RCX, cnt, 4, false);
                        let mut s2 = m::minit(m::MI_SHIFT_CL, 8);
                        s2.sub = x::SHR as u8;
                        s2.dst = lo_a;
                        s2.src0 = al;
                        s2.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(s2);
                        let ah1 = mf.new_vreg(false);
                        let mut s3 = m::minit(m::MI_SHIFT_RI, 8);
                        s3.sub = x::SHL as u8;
                        s3.dst = ah1;
                        s3.src0 = ah;
                        s3.imm_idx = mf.push_imm(1);
                        s3.disp = 1;
                        s3.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(s3);
                        let ahc = mf.new_vreg(false);
                        cx.emit_copy(x::RCX, cinv, 4, false);
                        let mut s4 = m::minit(m::MI_SHIFT_CL, 8);
                        s4.sub = x::SHL as u8;
                        s4.dst = ahc;
                        s4.src0 = ah1;
                        s4.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(s4);
                        let lo63 = mf.new_vreg(false);
                        let mut o0 = m::minit(m::MI_ALU_RR, 8);
                        o0.sub = x::OR as u8;
                        o0.dst = lo63;
                        o0.src0 = lo_a;
                        o0.src1 = ahc;
                        o0.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(o0);
                        let fill = mf.new_vreg(false);
                        if op == O_ASHR {
                            let mut sar = m::minit(m::MI_SHIFT_RI, 8);
                            sar.sub = x::SAR as u8;
                            sar.dst = fill;
                            sar.src0 = ah;
                            sar.imm_idx = mf.push_imm(63);
                            sar.disp = 63;
                            sar.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(sar);
                        } else {
                            cx.emit_movi(mf, fill, 0, 8, true);
                        }
                        let mut tst = m::minit(m::MI_TEST_RI, 4);
                        tst.src0 = cnt;
                        tst.imm_idx = mf.push_imm(64);
                        tst.disp = 64;
                        tst.fl |= m::MIF_WFLAGS;
                        cx.emit(tst);
                        let mut cm0 = m::minit(m::MI_CMOV_RR, 8);
                        cm0.sub = x::CC_NE as u8;
                        cm0.dst = dst_lo;
                        cm0.src0 = lo63;
                        cm0.src1 = hi_sh;
                        cm0.fl |= m::MIF_TIED | m::MIF_RFLAGS;
                        cx.emit(cm0);
                        let mut cm1 = m::minit(m::MI_CMOV_RR, 8);
                        cm1.sub = x::CC_NE as u8;
                        cm1.dst = dst_hi;
                        cm1.src0 = hi_sh;
                        cm1.src1 = fill;
                        cm1.fl |= m::MIF_TIED | m::MIF_RFLAGS;
                        cx.emit(cm1);
                    }
                    continue;
                }
                let bits = type_bits(t.ty, 8);
                let sz = wsz(bits);
                let sop = if op == O_SHL {
                    x::SHL as u8
                } else if op == O_LSHR {
                    x::SHR as u8
                } else {
                    x::SAR as u8
                };
                let dst = cx.inst_vreg[i as usize];
                let lhs = if bits < 32 && op != O_SHL {
                    let tv = mf.new_vreg(false);
                    if op == O_ASHR {
                        cx.emit_movsx(tv, cx.use_vreg(t.a), (bits / 8) as u8, 4);
                    } else {
                        cx.emit_movzx(tv, cx.use_vreg(t.a), (bits / 8) as u8, 4);
                    }
                    tv
                } else {
                    cx.use_vreg(t.a)
                };
                let mut kk: u64 = 0;
                if lv::const_of(b, t.b, &mut kk) {
                    let amt = (kk & bits as u64 - 1) as u32;
                    if op == O_ASHR && (bits == 32 || bits == 64) && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && cx.skip_inst[t.a as usize] && b.insts[t.a as usize].op == O_SHL {
                        let st = b.insts[t.a as usize];
                        let mut k1: u64 = 0;
                        let _ = lv::const_of(b, st.b, &mut k1);
                        let a1 = (k1 & bits as u64 - 1) as u32;
                        let d = amt - a1;
                        let w_bytes = ((bits - amt) / 8) as u8;
                        let src_v = if d == 0 {
                            cx.use_vreg(st.a)
                        } else {
                            let tv = mf.new_vreg(false);
                            let mut sh = m::minit(m::MI_SHIFT_RI, sz);
                            sh.sub = x::SHR as u8;
                            sh.dst = tv;
                            sh.src0 = cx.use_vreg(st.a);
                            sh.imm_idx = mf.push_imm(d);
                            sh.disp = d as i32;
                            sh.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(sh);
                            tv
                        };
                        cx.emit_movsx(dst, src_v, w_bytes, sz);
                    } else if amt == 0 {
                        cx.emit_copy(dst, lhs, sz, false);
                    } else {
                        let mut sh = m::minit(m::MI_SHIFT_RI, sz);
                        sh.sub = sop;
                        sh.dst = dst;
                        sh.src0 = lhs;
                        sh.imm_idx = mf.push_imm(amt);
                        sh.disp = amt as i32;
                        sh.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(sh);
                    }
                } else {
                    // Unwrap any skipped `& (bits - 1)` shift-count mask (and outer cast) from Pass 3d.
                    let mut cnt_v = t.b;
                    if (bits == 32 || bits == 64) && cnt_v != VNONE && (cnt_v & (VPARAM | VFLAG)) == 0 && cx.skip_inst[cnt_v as usize] {
                        let ct = b.insts[cnt_v as usize];
                        if ct.op == O_ZEXT || ct.op == O_TRUNC {
                            cnt_v = ct.a;
                        }
                        if cnt_v != VNONE && (cnt_v & (VPARAM | VFLAG)) == 0 && cx.skip_inst[cnt_v as usize] && b.insts[cnt_v as usize].op == O_AND {
                            let at = b.insts[cnt_v as usize];
                            let mask: u64 = bits as u64 - 1;
                            let mut mc: u64 = 0;
                            if lv::const_of(b, at.b, &mut mc) && (mc & mask) == mask {
                                cnt_v = at.a;
                            } else {
                                cnt_v = at.b;
                            }
                            if cnt_v != VNONE && (cnt_v & (VPARAM | VFLAG)) == 0 && cx.skip_inst[cnt_v as usize] && b.insts[cnt_v as usize].op == O_ZEXT {
                                cnt_v = b.insts[cnt_v as usize].a;
                            }
                        }
                    }
                    if cfg.cpu.bmi2 && bits >= 32 {
                        let mut shx = m::minit(m::MI_SHX, sz);
                        shx.sub = sop;
                        shx.dst = dst;
                        shx.src0 = lhs;
                        shx.src1 = cx.use_vreg(cnt_v);
                        cx.emit(shx);
                    } else {
                        cx.emit_copy(x::RCX, cx.use_vreg(cnt_v), 4, false);
                        let mut sh = m::minit(m::MI_SHIFT_CL, sz);
                        sh.sub = sop;
                        sh.dst = dst;
                        sh.src0 = lhs;
                        sh.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(sh);
                    }
                }
                continue;
            }
            if op == O_NEG || op == O_NOT {
                if t.ty == T_I128 {
                    let dst_lo = cx.inst_vreg[i as usize];
                    let dst_hi = cx.inst_vreg_hi[i as usize];
                    if op == O_NOT {
                        let mut i0 = m::minit(m::MI_UNARY, 8);
                        i0.sub = x::NOT as u8;
                        i0.dst = dst_lo;
                        i0.src0 = cx.use_vreg(t.a);
                        i0.fl |= m::MIF_TIED;
                        cx.emit(i0);
                        let mut i1 = m::minit(m::MI_UNARY, 8);
                        i1.sub = x::NOT as u8;
                        i1.dst = dst_hi;
                        i1.src0 = cx.use_vreg_hi(t.a);
                        i1.fl |= m::MIF_TIED;
                        cx.emit(i1);
                    } else {
                        let mut n0 = m::minit(m::MI_UNARY, 8);
                        n0.sub = x::NEG as u8;
                        n0.dst = dst_lo;
                        n0.src0 = cx.use_vreg(t.a);
                        n0.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(n0);
                        let thi = mf.new_vreg(false);
                        let mut ad = m::minit(m::MI_ALU_RI, 8);
                        ad.sub = x::ADC as u8;
                        ad.dst = thi;
                        ad.src0 = cx.use_vreg_hi(t.a);
                        ad.imm_idx = mf.push_imm(0);
                        ad.disp = 0;
                        ad.fl |= m::MIF_TIED | m::MIF_WFLAGS | m::MIF_RFLAGS;
                        cx.emit(ad);
                        let mut n1 = m::minit(m::MI_UNARY, 8);
                        n1.sub = x::NEG as u8;
                        n1.dst = dst_hi;
                        n1.src0 = thi;
                        n1.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(n1);
                    }
                    continue;
                }
                let sz = wsz(type_bits(t.ty, 8));
                let mut ins = m::minit(m::MI_UNARY, sz);
                ins.sub = ast::pick(op == O_NEG, x::NEG as u8, x::NOT as u8);
                ins.dst = cx.inst_vreg[i as usize];
                ins.src0 = cx.use_vreg(t.a);
                ins.fl |= m::MIF_TIED | ast::pick(op == O_NEG, m::MIF_WFLAGS, 0u16);
                cx.emit(ins);
                continue;
            }
            if op == O_ADDO || op == O_SUBO || op == O_MULO {
                cx.lower_ovf(cr, mf, i, t);
                continue;
            }
            if op == O_CLZ || op == O_CTZ || op == O_POPCNT || op == O_BSWAP {
                let bits = type_bits(t.ty, 8);
                let dst = cx.inst_vreg[i as usize];
                let src = cx.use_vreg(t.a);
                if op == O_CLZ {
                    if bits < 32 {
                        let ext = mf.new_vreg(false);
                        cx.emit_movzx(ext, src, (bits / 8) as u8, 4);
                        let c32 = mf.new_vreg(false);
                        let mut bi = m::minit(m::MI_BIT, 4);
                        bi.sub = m::BIT_CLZ;
                        bi.dst = c32;
                        bi.src0 = ext;
                        bi.fl |= m::MIF_WFLAGS;
                        cx.emit(bi);
                        let adj = (32 - bits) as i32;
                        let mut sub = m::minit(m::MI_ALU_RI, 4);
                        sub.sub = x::SUB as u8;
                        sub.dst = dst;
                        sub.src0 = c32;
                        sub.imm_idx = mf.push_imm(adj);
                        sub.disp = adj;
                        sub.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(sub);
                    } else {
                        let mut bi = m::minit(m::MI_BIT, (bits / 8) as u8);
                        bi.sub = ast::pick((t.aux & CNT_NONZERO) != 0, m::BIT_CLZ_NZ, m::BIT_CLZ);
                        bi.dst = dst;
                        bi.src0 = src;
                        bi.fl |= m::MIF_WFLAGS;
                        cx.emit(bi);
                    }
                } else if op == O_CTZ {
                    if bits < 32 {
                        let mask = (1u32 << bits) as i32;
                        let masked = mf.new_vreg(false);
                        let mut ori = m::minit(m::MI_ALU_RI, 4);
                        ori.sub = x::OR as u8;
                        ori.dst = masked;
                        ori.src0 = src;
                        ori.imm_idx = mf.push_imm(mask);
                        ori.disp = mask;
                        ori.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(ori);
                        let mut bi = m::minit(m::MI_BIT, 4);
                        bi.sub = ast::pick((t.aux & CNT_NONZERO) != 0, m::BIT_BSF, m::BIT_CTZ);
                        bi.dst = dst;
                        bi.src0 = masked;
                        bi.fl |= m::MIF_WFLAGS;
                        cx.emit(bi);
                    } else {
                        let mut bi = m::minit(m::MI_BIT, (bits / 8) as u8);
                        bi.sub = ast::pick((t.aux & CNT_NONZERO) != 0, m::BIT_BSF, m::BIT_CTZ);
                        bi.dst = dst;
                        bi.src0 = src;
                        bi.fl |= m::MIF_WFLAGS;
                        cx.emit(bi);
                    }
                } else if op == O_POPCNT {
                    let s0 = if bits < 32 {
                        let ext = mf.new_vreg(false);
                        cx.emit_movzx(ext, src, (bits / 8) as u8, 4);
                        ext
                    } else {
                        src
                    };
                    let mut bi = m::minit(m::MI_BIT, wsz(bits));
                    bi.sub = m::BIT_POPCNT;
                    bi.dst = dst;
                    bi.src0 = s0;
                    bi.fl |= m::MIF_WFLAGS;
                    if !cfg.cpu.popcnt {
                        bi.fl |= m::MIF_EARLY_CLOB;
                    }
                    cx.emit(bi);
                } else {
                    // O_BSWAP
                    if bits == 16 {
                        let tmp = mf.new_vreg(false);
                        let mut bi = m::minit(m::MI_BIT, 4);
                        bi.sub = m::BIT_BSWAP;
                        bi.dst = tmp;
                        bi.src0 = src;
                        cx.emit(bi);
                        let mut sh = m::minit(m::MI_SHIFT_RI, 4);
                        sh.sub = x::SHR as u8;
                        sh.dst = dst;
                        sh.src0 = tmp;
                        sh.imm_idx = mf.push_imm(16);
                        sh.disp = 16;
                        sh.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(sh);
                    } else {
                        let mut bi = m::minit(m::MI_BIT, (bits / 8) as u8);
                        bi.sub = m::BIT_BSWAP;
                        bi.dst = dst;
                        bi.src0 = src;
                        cx.emit(bi);
                    }
                }
                continue;
            }
            if op == O_SEXT || op == O_ZEXT {
                if t.ty == T_I128 {
                    let from_sz = type_bytes(b.type_of(t.a), 8) as u8;
                    let dst_lo = cx.inst_vreg[i as usize];
                    let dst_hi = cx.inst_vreg_hi[i as usize];
                    let src = cx.use_vreg(t.a);
                    if from_sz == 8 {
                        cx.emit_copy(dst_lo, src, 8, false);
                    } else if op == O_SEXT {
                        cx.emit_movsx(dst_lo, src, from_sz, 8);
                    } else {
                        cx.emit_movzx(dst_lo, src, from_sz, 8);
                    }
                    if op == O_SEXT {
                        let mut sh = m::minit(m::MI_SHIFT_RI, 8);
                        sh.sub = x::SAR as u8;
                        sh.dst = dst_hi;
                        sh.src0 = dst_lo;
                        sh.imm_idx = mf.push_imm(63);
                        sh.disp = 63;
                        sh.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(sh);
                    } else {
                        cx.emit_movi(mf, dst_hi, 0, 8, true);
                    }
                    continue;
                }
                let from_sz = type_bytes(b.type_of(t.a), 8) as u8;
                let to_sz = wsz(type_bits(t.ty, 8));
                let dst = cx.inst_vreg[i as usize];
                if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && cx.fold_load[t.a as usize] == i {
                    let lt = b.insts[t.a as usize];
                    let mem = cx.resolve_addr(cr, mf, lt.a, lt.c as i32);
                    let mut ins = m::minit(ast::pick(op == O_SEXT, m::MI_MOVSX_M, m::MI_MOVZX_M), to_sz);
                    ins.sub = from_sz;
                    ins.dst = dst;
                    ins.base = mem.base;
                    ins.idx = mem.idx;
                    ins.scale = mem.scale;
                    ins.disp = mem.disp;
                    cx.emit(ins);
                } else if op == O_SEXT {
                    cx.emit_movsx(dst, cx.use_vreg(t.a), from_sz, to_sz);
                } else {
                    // `MI_SETCC` (O_ICMP/O_FCMP), narrow/32-bit `MI_LOAD`/`MI_ALOAD` (non-relayed),
                    // and 8-bit `and`/`or`/`xor` with a non-negative 7-bit immediate on a clean byte
                    // always execute a zero-extending 32-bit instruction directly into their destination.
                    let already_zext = (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && {
                        let st = b.insts[t.a as usize];
                        let sop = st.op;
                        let zext32 = from_sz == 4 && (sop == O_ICONST || sop >= O_ADD && sop <= O_XOR || sop >= O_NEG && sop <= O_SUBO || (sop == O_SHL || sop == O_LSHR || sop == O_ASHR) && {
                            let mut sh_k: u64 = 0;
                            !lv::const_of(b, st.b, &mut sh_k) || (sh_k & 31) != 0
                        } || sop == O_CLZ || sop == O_CTZ || sop == O_POPCNT || sop == O_BSWAP || sop == O_SELECT || sop == O_ZEXT || sop == O_SEXT);
                        let base_ok = zext32 || sop == O_ICMP || sop == O_FCMP || (sop == O_LOAD || sop == O_ALOAD) && from_sz <= 4 && !cx.res_relayed_load[t.a as usize] && cx.res_sroa_load_slot[t.a as usize] == NONE;
                        base_ok || from_sz == 1 && (sop == O_AND || sop == O_OR || sop == O_XOR) && {
                            let mut im: i32 = 0;
                            let ib = imm32_of(b, st.b, 8, &mut im) && im >= 0 && im <= 127;
                            let ia = !ib && imm32_of(b, st.a, 8, &mut im) && im >= 0 && im <= 127;
                            if !ib && !ia {
                                false
                            } else if sop == O_AND {
                                true
                            } else {
                                let ov = ast::pick(ib, st.a, st.b);
                                (ov & (VPARAM | VFLAG)) == 0 && ov != VNONE && {
                                    let ot = b.insts[ov as usize];
                                    let oop = ot.op;
                                    oop == O_ICMP || oop == O_FCMP || (oop == O_LOAD || oop == O_ALOAD) && type_bytes(
                                        ot.ty,
                                        8,
                                    ) == 1 && !cx.res_relayed_load[ov as usize] && cx.res_sroa_load_slot[ov as usize] == NONE
                                }
                            }
                        }
                    };
                    if already_zext {
                        cx.emit_copy(dst, cx.use_vreg(t.a), to_sz, false);
                    } else {
                        cx.emit_movzx(dst, cx.use_vreg(t.a), from_sz, to_sz);
                    }
                }
                continue;
            }
            if op == O_TRUNC || op == O_PTRTOINT || op == O_SECRET || op == O_PUBLIC {
                if op == O_TRUNC && b.type_of(t.a) == T_I128 {
                    let ph = lv::pair_high(b, &cr.lv.pfold, i);
                    let src = if ph != VNONE {
                        cx.use_vreg_hi(ph)
                    } else {
                        cx.use_vreg(t.a)
                    };
                    cx.emit_copy(cx.inst_vreg[i as usize], src, wsz(type_bits(t.ty, 8)), false);
                    continue;
                }
                if (op == O_SECRET || op == O_PUBLIC) && t.ty == T_I128 {
                    cx.emit_copy(cx.inst_vreg[i as usize], cx.use_vreg(t.a), 8, false);
                    cx.emit_copy(cx.inst_vreg_hi[i as usize], cx.use_vreg_hi(t.a), 8, false);
                    continue;
                }
                if (op == O_SECRET || op == O_PUBLIC) && is_vec(t.ty) {
                    if vec_in_mem(cfg.cpu, t.ty) {
                        let nb = type_bytes(t.ty, 8);
                        cx.copy_mem_inline(
                            mf,
                            MemOp {
                                base: m::MEM_RSP,
                                idx: m::NO_REG,
                                scale: 0,
                                disp: cx.inst_vec_slot[i as usize] as i32,
                            },
                            MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: cx.val_vec_slot(t.a) as i32 },
                            nb,
                            false,
                        );
                    } else if vec_is_pair(cfg.cpu, t.ty) {
                        cx.emit_copy(cx.inst_vreg[i as usize], cx.use_vreg(t.a), 16, true);
                        cx.emit_copy(cx.inst_vreg_hi[i as usize], cx.use_vreg_hi(t.a), 16, true);
                    } else {
                        cx.emit_copy(cx.inst_vreg[i as usize], cx.use_vreg(t.a), type_bytes(t.ty, 8) as u8, true);
                    }
                    continue;
                }
                let fp = is_float(t.ty);
                let sz = if fp {
                    type_bytes(t.ty, 8) as u8
                } else if op == O_TRUNC && (t.ty == T_I8 || t.ty == T_I16 || t.ty == T_I32) {
                    // Narrow/32-bit truncations only constrain low 8/16/32 bits (every i8/i16/i32 consumer
                    // reads low bits or emits movzx/movl): emit as an 8-byte alias so `pre_ra_copy_prop`
                    // eliminates the copy and lets 32-bit loop steps update in-place.
                    8u8
                } else {
                    wsz(type_bits(t.ty, 8))
                };
                cx.emit_copy(cx.inst_vreg[i as usize], cx.use_vreg(t.a), sz, fp);
                continue;
            }
            if op == O_INTTOPTR {
                let from_sz = type_bytes(b.type_of(t.a), 8) as u8;
                if from_sz < 8 {
                    cx.emit_movzx(cx.inst_vreg[i as usize], cx.use_vreg(t.a), from_sz, 8);
                } else {
                    cx.emit_copy(cx.inst_vreg[i as usize], cx.use_vreg(t.a), 8, false);
                }
                continue;
            }
            if op == O_BITCAST {
                let from = b.type_of(t.a);
                let to = t.ty;
                let sz = type_bytes(to, 8) as u8;
                let dst = cx.inst_vreg[i as usize];
                let src = cx.use_vreg(t.a);
                if from == T_I128 && to == T_I128 {
                    cx.emit_copy(dst, src, 8, false);
                    cx.emit_copy(cx.inst_vreg_hi[i as usize], cx.use_vreg_hi(t.a), 8, false);
                } else if from == T_I128 && is_xmm16_vec(to) {
                    let hi = cx.use_vreg_hi(t.a);
                    let t0 = mf.new_vreg(true);
                    let mut c0 = m::minit(m::MI_FP_CVT, 8);
                    c0.sub = m::CVT_GP_XMM;
                    c0.scale = 8;
                    c0.dst = t0;
                    c0.src0 = src;
                    c0.fl |= m::MIF_FP;
                    cx.emit(c0);
                    if cfg.cpu.sse41 {
                        let mut pi = m::minit(m::MI_FP_ALU_RR, 8);
                        pi.sub = m::FP_PINSR;
                        pi.dst = dst;
                        pi.src0 = t0;
                        pi.src1 = hi;
                        pi.disp = 1;
                        pi.fl |= m::MIF_FP | m::MIF_TIED;
                        cx.emit(pi);
                    } else {
                        let t1 = mf.new_vreg(true);
                        let mut c1 = m::minit(m::MI_FP_CVT, 8);
                        c1.sub = m::CVT_GP_XMM;
                        c1.scale = 8;
                        c1.dst = t1;
                        c1.src0 = hi;
                        c1.fl |= m::MIF_FP;
                        cx.emit(c1);
                        let mut pu = m::minit(m::MI_FP_ALU_RR, 16);
                        pu.sub = m::FP_PUNPCKLQDQ;
                        pu.dst = dst;
                        pu.src0 = t0;
                        pu.src1 = t1;
                        pu.fl |= m::MIF_FP | m::MIF_TIED;
                        cx.emit(pu);
                    }
                } else if is_xmm16_vec(from) && to == T_I128 {
                    let mut c0 = m::minit(m::MI_FP_CVT, 8);
                    c0.sub = m::CVT_XMM_GP;
                    c0.scale = 8;
                    c0.dst = dst;
                    c0.src0 = src;
                    c0.fl |= m::MIF_FP;
                    cx.emit(c0);
                    if cfg.cpu.sse41 {
                        let mut ex = m::minit(m::MI_FP_CVT, 8);
                        ex.sub = m::CVT_VEXTRACT;
                        ex.dst = cx.inst_vreg_hi[i as usize];
                        ex.src0 = src;
                        ex.disp = 1;
                        ex.fl |= m::MIF_FP;
                        cx.emit(ex);
                    } else {
                        let tmp = mf.new_vreg(true);
                        cx.emit_vec_shuf(m::FP_PSHUFD, tmp, src, 0xEEu8);
                        let mut c1 = m::minit(m::MI_FP_CVT, 8);
                        c1.sub = m::CVT_XMM_GP;
                        c1.scale = 8;
                        c1.dst = cx.inst_vreg_hi[i as usize];
                        c1.src0 = tmp;
                        c1.fl |= m::MIF_FP;
                        cx.emit(c1);
                    }
                } else if is_vec(from) || is_vec(to) {
                    if vec_in_reg(cfg.cpu, from) && vec_in_reg(cfg.cpu, to) {
                        cx.emit_copy(dst, src, sz, true);
                    } else if vec_is_pair(cfg.cpu, from) && vec_is_pair(cfg.cpu, to) {
                        cx.emit_copy(dst, src, 16, true);
                        cx.emit_copy(cx.inst_vreg_hi[i as usize], cx.use_vreg_hi(t.a), 16, true);
                    } else if vec_in_reg(cfg.cpu, from) && type_bytes(from, 8) == 8 && !is_vec(to) && !is_float(to) {
                        let mut c0 = m::minit(m::MI_FP_CVT, 8);
                        c0.sub = m::CVT_XMM_GP;
                        c0.scale = 8;
                        c0.dst = dst;
                        c0.src0 = src;
                        c0.fl |= m::MIF_FP;
                        cx.emit(c0);
                    } else if !is_vec(from) && !is_float(from) && vec_in_reg(cfg.cpu, to) && type_bytes(to, 8) == 8 {
                        let mut c0 = m::minit(m::MI_FP_CVT, 8);
                        c0.sub = m::CVT_GP_XMM;
                        c0.scale = 8;
                        c0.dst = dst;
                        c0.src0 = src;
                        c0.fl |= m::MIF_FP;
                        cx.emit(c0);
                    } else if is_vec(from) && is_vec(to) {
                        let soff = cx.vec_to_slot(cr, cfg, mf, t.a, from);
                        cx.vec_from_slot(cfg, mf, i, to, soff);
                    } else if is_vec(from) {
                        let soff = cx.vec_to_slot(cr, cfg, mf, t.a, from);
                        let mut ld = m::minit(ast::pick(is_float(to), m::MI_FP_LOAD, m::MI_LOAD), sz);
                        ld.dst = dst;
                        ld.base = m::MEM_RSP;
                        ld.disp = soff;
                        ld.fl |= ast::pick(is_float(to), m::MIF_FP, 0u16);
                        cx.emit(ld);
                    } else {
                        let doff = cx.vec_dst_slot(cr, cfg, i, to);
                        let fsz = type_bytes(from, 8) as u8;
                        let mut st = m::minit(ast::pick(is_float(from), m::MI_FP_STORE, m::MI_STORE), fsz);
                        st.src0 = src;
                        st.base = m::MEM_RSP;
                        st.disp = doff;
                        st.fl |= ast::pick(is_float(from), m::MIF_FP, 0u16);
                        cx.emit(st);
                        cx.vec_from_slot(cfg, mf, i, to, doff);
                    }
                } else if is_float(from) && !is_float(to) {
                    let mut ins = m::minit(m::MI_FP_CVT, sz);
                    ins.sub = m::CVT_XMM_GP;
                    ins.scale = sz;
                    ins.dst = dst;
                    ins.src0 = src;
                    ins.fl |= m::MIF_FP;
                    cx.emit(ins);
                } else if !is_float(from) && is_float(to) {
                    let mut ins = m::minit(m::MI_FP_CVT, sz);
                    ins.sub = m::CVT_GP_XMM;
                    ins.scale = sz;
                    ins.dst = dst;
                    ins.src0 = src;
                    ins.fl |= m::MIF_FP;
                    cx.emit(ins);
                } else {
                    cx.emit_copy(dst, src, sz, is_float(to));
                }
                continue;
            }
            if op == O_FMA {
                let mut ins = m::minit(m::MI_FMA, type_bytes(t.ty, 8) as u8);
                ins.dst = cx.inst_vreg[i as usize];
                ins.src0 = cx.use_vreg(t.c);
                ins.src1 = cx.use_vreg(t.a);
                ins.base = cx.use_vreg(t.b);
                ins.fl |= m::MIF_FP | m::MIF_TIED;
                cx.emit(ins);
                continue;
            }
            if op == O_HTOF {
                if cfg.cpu.half == HALF_NONE {
                    return cr.refuse("half-precision float conversion requires +f16c");
                }
                let mut ins = m::minit(m::MI_FP_CVT, 4);
                ins.sub = m::CVT_HTOF;
                ins.dst = cx.inst_vreg[i as usize];
                ins.src0 = cx.use_vreg(t.a);
                ins.fl |= m::MIF_FP;
                cx.emit(ins);
                continue;
            }
            if op == O_FTOH {
                if cfg.cpu.half == HALF_NONE {
                    return cr.refuse("half-precision float conversion requires +f16c");
                }
                let tv = mf.new_vreg(true);
                let mut c1 = m::minit(m::MI_FP_CVT, 4);
                c1.sub = m::CVT_FTOH;
                c1.dst = tv;
                c1.src0 = cx.use_vreg(t.a);
                c1.fl |= m::MIF_FP;
                cx.emit(c1);
                let mut c2 = m::minit(m::MI_FP_CVT, 4);
                c2.sub = m::CVT_XMM_GP;
                c2.scale = 4;
                c2.dst = cx.inst_vreg[i as usize];
                c2.src0 = tv;
                c2.fl |= m::MIF_FP;
                cx.emit(c2);
                continue;
            }
            if op == O_RETADDR {
                let mut ld = m::minit(m::MI_LOAD, 8);
                ld.dst = cx.inst_vreg[i as usize];
                ld.base = m::MEM_FB;
                ld.disp = 8;
                cx.emit(ld);
                continue;
            }
            if op == O_VAEND {
                continue;
            }
            if op == O_VASTART {
                let ra = cx.use_vreg(t.a);
                if cfg.win {
                    let tv = mf.new_vreg(false);
                    cx.emit_lea(
                        mf,
                        tv,
                        MemOp { base: m::MEM_FB, idx: m::NO_REG, scale: 0, disp: 16 + cr.self_lay.named_bytes as i32 },
                        false,
                    );
                    let mut st = m::minit(m::MI_STORE, 8);
                    st.src0 = tv;
                    st.base = ra;
                    cx.emit(st);
                } else {
                    let gp = 8 * cr.self_lay.named_gp as i32;
                    let fp = 48 + 16 * cr.self_lay.named_vr as i32;
                    let ov = 16 + (cr.self_lay.named_bytes + 7 & ~7u32) as i32;
                    let mut s0 = m::minit(m::MI_STOREI, 4);
                    s0.base = ra;
                    s0.disp = 0;
                    s0.imm_idx = mf.push_imm(gp);
                    cx.emit(s0);
                    let mut s1 = m::minit(m::MI_STOREI, 4);
                    s1.base = ra;
                    s1.disp = 4;
                    s1.imm_idx = mf.push_imm(fp);
                    cx.emit(s1);
                    let tv0 = mf.new_vreg(false);
                    cx.emit_lea(mf, tv0, MemOp { base: m::MEM_FB, idx: m::NO_REG, scale: 0, disp: ov }, false);
                    let mut s2 = m::minit(m::MI_STORE, 8);
                    s2.src0 = tv0;
                    s2.base = ra;
                    s2.disp = 8;
                    cx.emit(s2);
                    let tv1 = mf.new_vreg(false);
                    cx.emit_lea(
                        mf,
                        tv1,
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: mf.va_save_off },
                        false,
                    );
                    let mut s3 = m::minit(m::MI_STORE, 8);
                    s3.src0 = tv1;
                    s3.base = ra;
                    s3.disp = 16;
                    cx.emit(s3);
                }
                continue;
            }
            if op == O_VAARG {
                let ra = cx.use_vreg(t.a);
                let ty = t.ty;
                let sz = type_bytes(ty, cr.ptr);
                let addr_v = mf.new_vreg(false);
                if cfg.win {
                    let p0 = mf.new_vreg(false);
                    let mut l0 = m::minit(m::MI_LOAD, 8);
                    l0.dst = p0;
                    l0.base = ra;
                    cx.emit(l0);
                    let p1 = mf.new_vreg(false);
                    cx.emit_lea(mf, p1, MemOp { base: p0, idx: m::NO_REG, scale: 0, disp: 8 }, false);
                    let mut st = m::minit(m::MI_STORE, 8);
                    st.src0 = p1;
                    st.base = ra;
                    cx.emit(st);
                    if ty == T_I128 || is_vec(ty) && sz != 1 && sz != 2 && sz != 4 && sz != 8 {
                        let mut l1 = m::minit(m::MI_LOAD, 8);
                        l1.dst = addr_v;
                        l1.base = p0;
                        cx.emit(l1);
                    } else {
                        cx.emit_copy(addr_v, p0, 8, false);
                    }
                } else {
                    let mut ngp: u32 = 0;
                    let mut nvr: u32 = 0;
                    let regs = cc::va_regs(ty, cr.ptr, cr.vregs, &mut ngp, &mut nvr);
                    if regs {
                        let (field, lim, step) = if ngp != 0 {
                            (0i32, 48 - 8 * ngp as i32, 8 * ngp as i32)
                        } else {
                            (4i32, 176 - 16 * nvr as i32, 16 * nvr as i32)
                        };
                        let off_v = mf.new_vreg(false);
                        let mut loff = m::minit(m::MI_LOAD, 4);
                        loff.dst = off_v;
                        loff.base = ra;
                        loff.disp = field;
                        cx.emit(loff);
                        let mut cmp = m::minit(m::MI_CMP_RI, 4);
                        cmp.src0 = off_v;
                        cmp.imm_idx = mf.push_imm(lim);
                        cmp.disp = lim;
                        cmp.fl |= m::MIF_WFLAGS;
                        cx.emit(cmp);
                        let ov_sb = cx.alloc_sb(m::NONE_BLK, freq, depth, 0, cx.cur_ord);
                        let done_sb = cx.alloc_sb(m::NONE_BLK, freq, depth, 0, cx.cur_ord);
                        cx.emit_jcc(x::CC_A, ov_sb);
                        let reg_base = mf.new_vreg(false);
                        let mut lrb = m::minit(m::MI_LOAD, 8);
                        lrb.dst = reg_base;
                        lrb.base = ra;
                        lrb.disp = 16;
                        cx.emit(lrb);
                        let mut addp = m::minit(m::MI_ALU_RR, 8);
                        addp.sub = x::ADD as u8;
                        addp.dst = addr_v;
                        addp.src0 = reg_base;
                        addp.src1 = off_v;
                        addp.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(addp);
                        let off2 = mf.new_vreg(false);
                        let mut addo = m::minit(m::MI_ALU_RI, 4);
                        addo.sub = x::ADD as u8;
                        addo.dst = off2;
                        addo.src0 = off_v;
                        addo.imm_idx = mf.push_imm(step);
                        addo.disp = step;
                        addo.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(addo);
                        let mut sto = m::minit(m::MI_STORE, 4);
                        sto.src0 = off2;
                        sto.base = ra;
                        sto.disp = field;
                        cx.emit(sto);
                        cx.emit_jmp(done_sb);
                        cx.end_sb(done_sb, ov_sb);
                        cx.begin_sb(ov_sb);
                        let ov_p0 = mf.new_vreg(false);
                        let mut lov = m::minit(m::MI_LOAD, 8);
                        lov.dst = ov_p0;
                        lov.base = ra;
                        lov.disp = 8;
                        cx.emit(lov);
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
                            cx.emit(a1);
                            let al2 = mf.new_vreg(false);
                            let mut a2 = m::minit(m::MI_ALU_RI, 8);
                            a2.sub = x::AND as u8;
                            a2.dst = al2;
                            a2.src0 = al1;
                            a2.imm_idx = mf.push_imm(-16);
                            a2.disp = -16;
                            a2.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(a2);
                            ov_p = al2;
                        }
                        cx.emit_copy(addr_v, ov_p, 8, false);
                        let ov_nxt = mf.new_vreg(false);
                        cx.emit_lea(
                            mf,
                            ov_nxt,
                            MemOp { base: ov_p, idx: m::NO_REG, scale: 0, disp: (sz + 7 & ~7u32) as i32 },
                            false,
                        );
                        let mut stov = m::minit(m::MI_STORE, 8);
                        stov.src0 = ov_nxt;
                        stov.base = ra;
                        stov.disp = 8;
                        cx.emit(stov);
                        cx.emit_jmp(done_sb);
                        cx.end_sb(done_sb, m::NONE_BLK);
                        cx.begin_sb(done_sb);
                    } else {
                        let ov_p0 = mf.new_vreg(false);
                        let mut lov = m::minit(m::MI_LOAD, 8);
                        lov.dst = ov_p0;
                        lov.base = ra;
                        lov.disp = 8;
                        cx.emit(lov);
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
                            cx.emit(a1);
                            let al2 = mf.new_vreg(false);
                            let mut a2 = m::minit(m::MI_ALU_RI, 8);
                            a2.sub = x::AND as u8;
                            a2.dst = al2;
                            a2.src0 = al1;
                            a2.imm_idx = mf.push_imm(-16);
                            a2.disp = -16;
                            a2.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(a2);
                            ov_p = al2;
                        }
                        cx.emit_copy(addr_v, ov_p, 8, false);
                        let ov_nxt = mf.new_vreg(false);
                        cx.emit_lea(
                            mf,
                            ov_nxt,
                            MemOp { base: ov_p, idx: m::NO_REG, scale: 0, disp: (sz + 7 & ~7u32) as i32 },
                            false,
                        );
                        let mut stov = m::minit(m::MI_STORE, 8);
                        stov.src0 = ov_nxt;
                        stov.base = ra;
                        stov.disp = 8;
                        cx.emit(stov);
                    }
                }
                let dst = cx.inst_vreg[i as usize];
                if ty == T_I128 {
                    let mut l0 = m::minit(m::MI_LOAD, 8);
                    l0.dst = dst;
                    l0.base = addr_v;
                    cx.emit(l0);
                    let mut l1 = m::minit(m::MI_LOAD, 8);
                    l1.dst = cx.inst_vreg_hi[i as usize];
                    l1.base = addr_v;
                    l1.disp = 8;
                    cx.emit(l1);
                } else if is_vec(ty) {
                    cx.load_vec_from_mem_into(
                        cfg,
                        mf,
                        ty,
                        dst,
                        cx.inst_vreg_hi[i as usize],
                        cx.inst_vec_slot[i as usize],
                        MemOp { base: addr_v, idx: m::NO_REG, scale: 0, disp: 0 },
                        0,
                    );
                } else if is_float(ty) {
                    let mut ld = m::minit(m::MI_FP_LOAD, sz as u8);
                    ld.dst = dst;
                    ld.base = addr_v;
                    ld.fl |= m::MIF_FP;
                    cx.emit(ld);
                } else {
                    let mut ld = m::minit(m::MI_LOAD, sz as u8);
                    ld.dst = dst;
                    ld.base = addr_v;
                    cx.emit(ld);
                }
                continue;
            }
            if op == O_ASM {
                if !cx.lower_asm(cr, cfg, mf, i, t) {
                    return false;
                }
                continue;
            }
            if op == O_SYS {
                let s = t.aux;
                if s == SYS_BARRIER || s == SYS_KEEP {
                    continue;
                }
                let mut si = m::minit(m::MI_SYS, 8);
                si.sub = s as u8;
                si.fl |= m::MIF_VOLATILE;
                if s == SYS_SPIN || s == SYS_SFENCE {
                    cx.emit(si);
                } else if sys_is_prefetch(s) || s == SYS_FPSAVE {
                    si.src0 = cx.use_vreg(t.a);
                    cx.emit(si);
                } else if s == SYS_GSLOAD {
                    si.dst = cx.inst_vreg[i as usize];
                    si.src0 = cx.use_vreg(t.a);
                    cx.emit(si);
                } else if s == SYS_GSSTORE {
                    si.src0 = cx.use_vreg(t.a);
                    si.src1 = cx.use_vreg(t.b);
                    cx.emit(si);
                } else if s == SYS_CYCLES || s == SYS_XGETBV {
                    if s == SYS_XGETBV {
                        cx.emit_copy(x::RCX, cx.use_vreg(t.a), 4, false);
                    }
                    si.fl |= m::MIF_WFLAGS;
                    cx.emit(si);
                    cx.emit_copy(cx.inst_vreg[i as usize], x::RDX, 8, false);
                } else if s == SYS_CPUID {
                    let va = cx.use_vreg(t.a);
                    cx.emit_copy(x::RAX, cx.use_vreg(t.b), 4, false);
                    cx.emit_copy(x::RCX, cx.use_vreg(t.c), 4, false);
                    si.src0 = va;
                    cx.emit(si);
                } else {
                    return cr.refuse("a system operation of another processor");
                }
                continue;
            }
            if op == O_FADD || op == O_FSUB || op == O_FMUL || op == O_FDIV {
                let sz = type_bytes(t.ty, 8) as u8;
                let fsub = fp_alu_of(op);
                let dst = cx.inst_vreg[i as usize];
                let lb = (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && cx.fold_load[t.b as usize] == i;
                let la = !lb && (op == O_FADD || op == O_FMUL) && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && cx.fold_load[t.a as usize] == i;
                if lb || la {
                    let (ld_v, reg_v) = if lb {
                        (t.b, t.a)
                    } else {
                        (t.a, t.b)
                    };
                    let lt = b.insts[ld_v as usize];
                    let mem = cx.resolve_addr(cr, mf, lt.a, lt.c as i32);
                    let mut ins = m::minit(m::MI_FP_ALU_RM, sz);
                    ins.sub = fsub;
                    ins.dst = dst;
                    ins.src0 = cx.use_vreg(reg_v);
                    ins.base = mem.base;
                    ins.idx = mem.idx;
                    ins.scale = mem.scale;
                    ins.disp = mem.disp;
                    ins.fl |= m::MIF_FP | m::MIF_TIED;
                    cx.emit(ins);
                } else {
                    // Fold `O_FCONST` operand directly into `[rip + const]` (`mulsd xmm, [rip + k]`).
                    let fb_c = (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && b.insts[t.b as usize].op == O_FCONST;
                    let fa_c = !fb_c && (op == O_FADD || op == O_FMUL) && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_FCONST;
                    if fb_c || fa_c {
                        let (fc_v, reg_v) = if fb_c {
                            (t.b, t.a)
                        } else {
                            (t.a, t.b)
                        };
                        let ft = b.insts[fc_v as usize];
                        let fbits = ft.b as u64 << 32 | ft.a as u64;
                        let mut ins = m::minit(m::MI_FP_ALU_RM, sz);
                        ins.sub = fsub;
                        ins.dst = dst;
                        ins.src0 = cx.use_vreg(reg_v);
                        ins.base = m::MEM_CONST;
                        ins.imm_idx = mf.push_imm(fbits as i64);
                        ins.fl |= m::MIF_FP | m::MIF_TIED;
                        cx.emit(ins);
                        continue;
                    }
                    let (s0, s1) = if (op == O_FADD || op == O_FMUL) && cx.dies_at(t.b, i) && !cx.dies_at(t.a, i) {
                        (cx.use_vreg(t.b), cx.use_vreg(t.a))
                    } else {
                        (cx.use_vreg(t.a), cx.use_vreg(t.b))
                    };
                    let mut ins = m::minit(m::MI_FP_ALU_RR, sz);
                    ins.sub = fsub;
                    ins.dst = dst;
                    ins.src0 = s0;
                    ins.src1 = s1;
                    ins.fl |= m::MIF_FP | m::MIF_TIED;
                    cx.emit(ins);
                }
                continue;
            }
            if op == O_FNEG || op == O_FSQRT {
                let sz = type_bytes(t.ty, 8) as u8;
                let mut ins = m::minit(m::MI_FP_ALU_RR, sz);
                ins.sub = ast::pick(op == O_FNEG, m::FP_NEG, m::FP_SQRT);
                ins.dst = cx.inst_vreg[i as usize];
                ins.src0 = cx.use_vreg(t.a);
                ins.fl |= m::MIF_FP | ast::pick(op == O_FNEG, m::MIF_TIED, 0u16);
                cx.emit(ins);
                continue;
            }
            if op == O_FPEXT || op == O_FPTRUNC {
                let mut ins = m::minit(m::MI_FP_CVT, type_bytes(t.ty, 8) as u8);
                ins.sub = ast::pick(op == O_FPEXT, m::CVT_F32_F64, m::CVT_F64_F32);
                ins.scale = type_bytes(b.type_of(t.a), 8) as u8;
                ins.dst = cx.inst_vreg[i as usize];
                ins.src0 = cx.use_vreg(t.a);
                ins.fl |= m::MIF_FP;
                cx.emit(ins);
                continue;
            }
            if op == O_SITOFP || op == O_UITOFP {
                let from_ty = b.type_of(t.a);
                let to_sz = type_bytes(t.ty, 8) as u8;
                let dst = cx.inst_vreg[i as usize];
                if from_ty == T_I128 {
                    let ek: u8 = if op == O_SITOFP {
                        ast::pick(t.ty == T_F64, 20u8, 19u8)
                    } else {
                        ast::pick(t.ty == T_F64, 22u8, 21u8)
                    };
                    let abi_clob = ast::pick(cfg.win, ABI_CLOB_WIN, ABI_CLOB_SYSV);
                    let rmask = bit(m::FP_BASE);
                    let amask = if cfg.win {
                        let sa = cr.slot_alloc(16, 16);
                        let mut st = m::minit(m::MI_STORE, 8);
                        st.src0 = cx.use_vreg(t.a);
                        st.base = m::MEM_RSP;
                        st.disp = sa as i32;
                        cx.emit(st);
                        st.src0 = cx.use_vreg_hi(t.a);
                        st.disp = sa as i32 + 8;
                        cx.emit(st);
                        cx.emit_lea(
                            mf,
                            x::RCX,
                            MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: sa as i32 },
                            false,
                        );
                        bit(x::RCX)
                    } else {
                        let lo = cx.use_vreg(t.a);
                        let hi = cx.use_vreg_hi(t.a);
                        cx.emit_copy(x::RDI, lo, 8, false);
                        cx.emit_copy(x::RSI, hi, 8, false);
                        bit(x::RDI) | bit(x::RSI)
                    };
                    let call_idx = mf.calls.len() as u32;
                    mf.calls.push(
                        m::MirCall {
                            sym: NONE,
                            ext_kind: ek,
                            is_indirect: false,
                            is_tail: false,
                            is_noret: false,
                            has_al: false,
                            al_count: 0,
                            arg_mask: amask,
                            ret_mask: rmask,
                            clob_mask: abi_clob | amask | rmask,
                        },
                    );
                    let mut ci = m::minit(m::MI_CALL, 0);
                    ci.imm_idx = call_idx;
                    ci.fl |= m::MIF_WFLAGS;
                    cx.emit(ci);
                    mf.called = true;
                    cx.emit_copy(dst, m::FP_BASE, to_sz, true);
                    continue;
                }
                let from_sz = type_bytes(from_ty, 8) as u8;
                let src = cx.use_vreg(t.a);
                if op == O_SITOFP {
                    let (s0, sc) = if from_sz < 4 {
                        let tv = mf.new_vreg(false);
                        cx.emit_movsx(tv, src, from_sz, 4);
                        (tv, 4u8)
                    } else {
                        (src, from_sz)
                    };
                    let mut ins = m::minit(m::MI_FP_CVT, to_sz);
                    ins.sub = m::CVT_SI2F;
                    ins.scale = sc;
                    ins.dst = dst;
                    ins.src0 = s0;
                    ins.fl |= m::MIF_FP;
                    cx.emit(ins);
                } else if from_sz < 8 {
                    let tv = mf.new_vreg(false);
                    cx.emit_movzx(tv, src, from_sz, 8);
                    let mut ins = m::minit(m::MI_FP_CVT, to_sz);
                    ins.sub = m::CVT_SI2F;
                    ins.scale = 8;
                    ins.dst = dst;
                    ins.src0 = tv;
                    ins.fl |= m::MIF_FP;
                    cx.emit(ins);
                } else {
                    let mut ins = m::minit(m::MI_FP_CVT, to_sz);
                    ins.sub = m::CVT_UI2F;
                    ins.scale = 8;
                    ins.dst = dst;
                    ins.src0 = src;
                    ins.fl |= m::MIF_FP | m::MIF_WFLAGS;
                    cx.emit(ins);
                }
                continue;
            }
            if op == O_FPTOSI || op == O_FPTOUI {
                let from_ty = b.type_of(t.a);
                let from_sz = type_bytes(from_ty, 8) as u8;
                if t.ty == T_I128 {
                    let ek: u8 = if op == O_FPTOSI {
                        ast::pick(from_ty == T_F64, 24u8, 23u8)
                    } else {
                        ast::pick(from_ty == T_F64, 26u8, 25u8)
                    };
                    let abi_clob = ast::pick(cfg.win, ABI_CLOB_WIN, ABI_CLOB_SYSV);
                    if cfg.win {
                        let sr = cr.slot_alloc(16, 16);
                        let fv = cx.use_vreg(t.a);
                        cx.emit_lea(
                            mf,
                            x::RCX,
                            MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: sr as i32 },
                            false,
                        );
                        cx.emit_copy(m::FP_BASE + 1, fv, from_sz, true);
                        let amask = bit(x::RCX) | bit(m::FP_BASE + 1);
                        let call_idx = mf.calls.len() as u32;
                        mf.calls.push(
                            m::MirCall {
                                sym: NONE,
                                ext_kind: ek,
                                is_indirect: false,
                                is_tail: false,
                                is_noret: false,
                                has_al: false,
                                al_count: 0,
                                arg_mask: amask,
                                ret_mask: 0,
                                clob_mask: abi_clob | amask,
                            },
                        );
                        let mut ci = m::minit(m::MI_CALL, 0);
                        ci.imm_idx = call_idx;
                        ci.fl |= m::MIF_WFLAGS;
                        cx.emit(ci);
                        mf.called = true;
                        let mut ld = m::minit(m::MI_LOAD, 8);
                        ld.dst = cx.inst_vreg[i as usize];
                        ld.base = m::MEM_RSP;
                        ld.disp = sr as i32;
                        cx.emit(ld);
                        ld.dst = cx.inst_vreg_hi[i as usize];
                        ld.disp = sr as i32 + 8;
                        cx.emit(ld);
                    } else {
                        let fv = cx.use_vreg(t.a);
                        cx.emit_copy(m::FP_BASE, fv, from_sz, true);
                        let amask = bit(m::FP_BASE);
                        let rmask = bit(x::RAX) | bit(x::RDX);
                        let call_idx = mf.calls.len() as u32;
                        mf.calls.push(
                            m::MirCall {
                                sym: NONE,
                                ext_kind: ek,
                                is_indirect: false,
                                is_tail: false,
                                is_noret: false,
                                has_al: false,
                                al_count: 0,
                                arg_mask: amask,
                                ret_mask: rmask,
                                clob_mask: abi_clob | amask | rmask,
                            },
                        );
                        let mut ci = m::minit(m::MI_CALL, 0);
                        ci.imm_idx = call_idx;
                        ci.fl |= m::MIF_WFLAGS;
                        cx.emit(ci);
                        mf.called = true;
                        cx.emit_copy(cx.inst_vreg[i as usize], x::RAX, 8, false);
                        cx.emit_copy(cx.inst_vreg_hi[i as usize], x::RDX, 8, false);
                    }
                    continue;
                }
                let to_sz = type_bytes(t.ty, 8) as u8;
                let mut ins = m::minit(m::MI_FP_CVT, to_sz);
                ins.sub = ast::pick(op == O_FPTOSI, m::CVT_F2SI, m::CVT_F2UI);
                ins.scale = from_sz;
                ins.disp = ast::pick(t.aux != CV_UNCHECKED, 1i32, 0i32);
                ins.dst = cx.inst_vreg[i as usize];
                ins.src0 = cx.use_vreg(t.a);
                ins.fl |= m::MIF_FP | m::MIF_WFLAGS;
                cx.emit(ins);
                continue;
            }
            if op == O_LOAD {
                let sroa_s = cx.res_sroa_load_slot[i as usize];
                if sroa_s != NONE {
                    let pq = cx.res_sroa_load_pq[i as usize] as usize;
                    let sh = cx.res_sroa_load_sh[i as usize];
                    let is_fp_p = cx.res_sroa_load_fp[i as usize];
                    let rv = cx.res_sroa_vregs[sroa_s as usize][pq];
                    let dst = cx.inst_vreg[i as usize];
                    let vsz = type_bytes(t.ty, 8) as u8;
                    if is_fp_p {
                        cx.emit_copy(dst, rv, vsz, true);
                    } else {
                        let src = if sh > 0 {
                            let sv = mf.new_vreg(false);
                            let mut shi = m::minit(m::MI_SHIFT_RI, 8);
                            shi.sub = x::SHR as u8;
                            shi.dst = sv;
                            shi.src0 = rv;
                            shi.imm_idx = mf.push_imm(sh);
                            shi.disp = sh;
                            shi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(shi);
                            sv
                        } else {
                            rv
                        };
                        if vsz < 4 {
                            cx.emit_movzx(dst, src, vsz, 4);
                        } else {
                            cx.emit_copy(dst, src, vsz, false);
                        }
                    }
                    continue;
                }
                let vol = ast::pick((t.aux & MEM_VOLATILE) != 0, m::MIF_VOLATILE, 0u16);
                let mut tls_sym: u32 = 0;
                let mut tls_off: i32 = 0;
                if !is_vec(t.ty) && t.ty != T_I128 && !is_float(t.ty) && Isel::is_local_tls_addr(
                    b,
                    p,
                    cfg,
                    t.a,
                    t.c as i32,
                    &mut tls_sym,
                    &mut tls_off,
                ) {
                    let sid = mf.push_sym(tls_sym, tls_off, false);
                    let mut ins = m::minit(m::MI_LOAD, type_bytes(t.ty, 8) as u8);
                    ins.dst = cx.inst_vreg[i as usize];
                    ins.base = m::MEM_RIP;
                    ins.disp = sid as i32;
                    ins.fl |= vol;
                    cx.emit(ins);
                    continue;
                }
                let mem = cx.resolve_addr(cr, mf, t.a, t.c as i32);
                if is_vec(t.ty) {
                    cx.load_vec_from_mem_into(
                        cfg,
                        mf,
                        t.ty,
                        cx.inst_vreg[i as usize],
                        cx.inst_vreg_hi[i as usize],
                        cx.inst_vec_slot[i as usize],
                        mem,
                        vol,
                    );
                    continue;
                }
                if t.ty == T_I128 {
                    let (b_reg, b_idx, b_sc, b_disp) = if mem.base == m::MEM_RIP {
                        let bv = mf.new_vreg(false);
                        cx.emit_lea(mf, bv, mem, false);
                        (bv, m::NO_REG, 0u8, 0i32)
                    } else {
                        (mem.base, mem.idx, mem.scale, mem.disp)
                    };
                    let mut ld0 = m::minit(m::MI_LOAD, 8);
                    ld0.dst = cx.inst_vreg[i as usize];
                    ld0.base = b_reg;
                    ld0.idx = b_idx;
                    ld0.scale = b_sc;
                    ld0.disp = b_disp;
                    ld0.fl |= vol;
                    cx.emit(ld0);
                    let mut ld1 = m::minit(m::MI_LOAD, 8);
                    ld1.dst = cx.inst_vreg_hi[i as usize];
                    ld1.base = b_reg;
                    ld1.idx = b_idx;
                    ld1.scale = b_sc;
                    ld1.disp = b_disp + 8;
                    ld1.fl |= vol;
                    cx.emit(ld1);
                    continue;
                }
                let sz = type_bytes(t.ty, 8) as u8;
                let is_fp = is_float(t.ty);
                let mut ins = m::minit(ast::pick(is_fp, m::MI_FP_LOAD, m::MI_LOAD), sz);
                ins.dst = cx.inst_vreg[i as usize];
                ins.base = mem.base;
                ins.idx = mem.idx;
                ins.scale = mem.scale;
                ins.disp = mem.disp;
                ins.fl |= vol | ast::pick(is_fp, m::MIF_FP, 0u16);
                cx.emit(ins);
                continue;
            }
            if op == O_STORE {
                if i as usize < cr.lv.relay.len() && cr.lv.relay[i as usize] != NONE {
                    continue;
                }
                if cx.ret_direct {
                    let np = b.pool[b.sig as usize];
                    let ret_v = VPARAM | b.blocks[0].param_start + np;
                    if t.a == ret_v {
                        let rl = cr.self_lay.ret;
                        let vty = b.type_of(t.b);
                        let vsz = type_bytes(vty, 8) as u8;
                        let vfp = is_float(vty);
                        if is_vec(vty) && vsz == 16 && rl.n == 2 && t.c == 0 {
                            let sv = cx.use_vreg(t.b);
                            let lo_v = mf.new_vreg(true);
                            cx.emit_copy(lo_v, sv, 8, true);
                            cx.ret_part_vregs[0] = lo_v;
                            let hi_v = mf.new_vreg(true);
                            cx.emit_vec_shuf(m::FP_PSHUFD, hi_v, sv, 0xEEu8);
                            cx.ret_part_vregs[1] = hi_v;
                            continue;
                        }
                        for pq in 0..rl.n as u32 {
                            let pa = cr.self_lay.parts[(rl.p0 + pq) as usize];
                            if pa.v {
                                if t.c == pa.off && vfp && pa.size == vsz {
                                    let dv = mf.new_vreg(true);
                                    cx.emit_copy(dv, cx.use_vreg(t.b), vsz, true);
                                    cx.ret_part_vregs[pq as usize] = dv;
                                    break;
                                }
                                if !vfp && pa.size == 16 && vsz == 8 && (t.c == pa.off || t.c == pa.off + 8) {
                                    if (t.b & (VPARAM | VFLAG)) == 0 && cx.half_xmm_vreg[t.b as usize] != m::NO_REG {
                                        cx.ret_part_vregs[pq as usize] = cx.half_xmm_vreg[t.b as usize];
                                        cx.ret_part_hi[pq as usize] = m::NO_REG;
                                    } else if t.c == pa.off {
                                        cx.ret_part_vregs[pq as usize] = cx.use_vreg(t.b);
                                    } else {
                                        cx.ret_part_hi[pq as usize] = cx.use_vreg(t.b);
                                    }
                                    break;
                                }
                                continue;
                            }
                            if !vfp && t.c >= pa.off && t.c + vsz as u32 <= pa.off + pa.size as u32 {
                                let rel = t.c - pa.off;
                                let sh = (rel * 8) as u8;
                                let pbit: u8 = 1u8 << pq as u8;
                                let prev = cx.ret_part_vregs[pq as usize];
                                let prev_zero = (cx.ret_part_zero & pbit) != 0;
                                let mut kv: u64 = 0;
                                if lv::const_of(b, t.b, &mut kv) {
                                    let masked = trunc_bits(kv, vsz as u32 * 8) << sh as u64;
                                    if prev == m::NO_REG || prev_zero {
                                        if prev == m::NO_REG || masked != 0 {
                                            let dv = mf.new_vreg(false);
                                            let msz: u8 = if masked <= 0xFFFFFFFFu64 {
                                                4u8
                                            } else {
                                                8u8
                                            };
                                            cx.emit_movi(mf, dv, masked as i64, msz, false);
                                            cx.ret_part_vregs[pq as usize] = dv;
                                            if masked == 0 {
                                                cx.ret_part_zero |= pbit;
                                            } else {
                                                cx.ret_part_zero &= ~pbit;
                                            }
                                        }
                                    } else if masked != 0 {
                                        let nv = mf.new_vreg(false);
                                        if masked <= 0x7FFFFFFFu64 {
                                            let mut or_i = m::minit(m::MI_ALU_RI, 8);
                                            or_i.sub = x::OR as u8;
                                            or_i.dst = nv;
                                            or_i.src0 = prev;
                                            or_i.imm_idx = mf.push_imm(masked as i64);
                                            or_i.disp = masked as i32;
                                            or_i.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                                            cx.emit(or_i);
                                        } else {
                                            let kv_v = mf.new_vreg(false);
                                            cx.emit_movi(mf, kv_v, masked as i64, 8, true);
                                            let mut or_r = m::minit(m::MI_ALU_RR, 8);
                                            or_r.sub = x::OR as u8;
                                            or_r.dst = nv;
                                            or_r.src0 = prev;
                                            or_r.src1 = kv_v;
                                            or_r.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                                            cx.emit(or_r);
                                        }
                                        cx.ret_part_vregs[pq as usize] = nv;
                                    }
                                } else {
                                    let src = cx.use_vreg(t.b);
                                    let val_v = if vsz < 8 {
                                        let zv = mf.new_vreg(false);
                                        cx.emit_movzx(zv, src, vsz, 8);
                                        zv
                                    } else {
                                        src
                                    };
                                    let sv = if sh > 0 {
                                        let shv = mf.new_vreg(false);
                                        let mut shi = m::minit(m::MI_SHIFT_RI, 8);
                                        shi.sub = x::SHL as u8;
                                        shi.dst = shv;
                                        shi.src0 = val_v;
                                        shi.imm_idx = mf.push_imm(sh);
                                        shi.disp = sh;
                                        shi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                                        cx.emit(shi);
                                        shv
                                    } else {
                                        val_v
                                    };
                                    if prev == m::NO_REG || prev_zero {
                                        let dv = if sv == src {
                                            let c = mf.new_vreg(false);
                                            cx.emit_copy(c, sv, 8, false);
                                            c
                                        } else {
                                            sv
                                        };
                                        cx.ret_part_vregs[pq as usize] = dv;
                                        cx.ret_part_zero &= ~pbit;
                                    } else {
                                        let nv = mf.new_vreg(false);
                                        let mut or_r = m::minit(m::MI_ALU_RR, 8);
                                        or_r.sub = x::OR as u8;
                                        or_r.dst = nv;
                                        or_r.src0 = prev;
                                        or_r.src1 = sv;
                                        or_r.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                                        cx.emit(or_r);
                                        cx.ret_part_vregs[pq as usize] = nv;
                                    }
                                }
                                break;
                            }
                        }
                        continue;
                    }
                }
                if cx.rmw_alu[i as usize] != NONE {
                    let av = cx.rmw_alu[i as usize];
                    let at = b.insts[av as usize];
                    let lv_i = if (at.a & (VPARAM | VFLAG)) == 0 && at.a != VNONE && b.insts[at.a as usize].op == O_LOAD && b.insts[at.a as usize].a == t.a && b.insts[at.a as usize].c == t.c {
                        at.a
                    } else {
                        at.b
                    };
                    let other_v = if lv_i == at.a {
                        at.b
                    } else {
                        at.a
                    };
                    let mem = cx.resolve_addr(cr, mf, t.a, t.c as i32);
                    let sz = type_bytes(at.ty, 8) as u8;
                    let aop = alu_of(at.op);
                    let mut imm: i32 = 0;
                    if imm32_of(b, other_v, sz as u32 * 8, &mut imm) {
                        let mut ins = m::minit(m::MI_RMW_MI, sz);
                        ins.sub = aop;
                        ins.base = mem.base;
                        ins.idx = mem.idx;
                        ins.scale = mem.scale;
                        ins.disp = mem.disp;
                        ins.imm_idx = mf.push_imm(imm);
                        ins.fl |= m::MIF_WFLAGS;
                        cx.emit(ins);
                    } else {
                        let mut ins = m::minit(m::MI_RMW_MR, sz);
                        ins.sub = aop;
                        ins.src0 = cx.use_vreg(other_v);
                        ins.base = mem.base;
                        ins.idx = mem.idx;
                        ins.scale = mem.scale;
                        ins.disp = mem.disp;
                        ins.fl |= m::MIF_WFLAGS;
                        cx.emit(ins);
                    }
                    continue;
                }
                let vty = b.type_of(t.b);
                let vol = ast::pick((t.aux & MEM_VOLATILE) != 0, m::MIF_VOLATILE, 0u16);
                let mut tls_sym: u32 = 0;
                let mut tls_off: i32 = 0;
                if !is_vec(vty) && vty != T_I128 && !is_float(vty) && Isel::is_local_tls_addr(
                    b,
                    p,
                    cfg,
                    t.a,
                    t.c as i32,
                    &mut tls_sym,
                    &mut tls_off,
                ) {
                    let sid = mf.push_sym(tls_sym, tls_off, false);
                    let mut ins = m::minit(m::MI_STORE, type_bytes(vty, 8) as u8);
                    ins.src0 = cx.use_vreg(t.b);
                    ins.base = m::MEM_RIP;
                    ins.disp = sid as i32;
                    ins.fl |= vol;
                    cx.emit(ins);
                    continue;
                }
                let mem = cx.resolve_addr(cr, mf, t.a, t.c as i32);
                if is_vec(vty) {
                    cx.store_vec_to_mem(cfg, mf, t.b, vty, mem, vol);
                    continue;
                }
                if vty == T_I128 {
                    let (b_reg, b_idx, b_sc, b_disp) = if mem.base == m::MEM_RIP {
                        let bv = mf.new_vreg(false);
                        cx.emit_lea(mf, bv, mem, false);
                        (bv, m::NO_REG, 0u8, 0i32)
                    } else {
                        (mem.base, mem.idx, mem.scale, mem.disp)
                    };
                    let mut st0 = m::minit(m::MI_STORE, 8);
                    st0.src0 = cx.use_vreg(t.b);
                    st0.base = b_reg;
                    st0.idx = b_idx;
                    st0.scale = b_sc;
                    st0.disp = b_disp;
                    st0.fl |= vol;
                    cx.emit(st0);
                    let mut st1 = m::minit(m::MI_STORE, 8);
                    st1.src0 = cx.use_vreg_hi(t.b);
                    st1.base = b_reg;
                    st1.idx = b_idx;
                    st1.scale = b_sc;
                    st1.disp = b_disp + 8;
                    st1.fl |= vol;
                    cx.emit(st1);
                    continue;
                }
                let sz = type_bytes(vty, 8) as u8;
                if is_float(vty) {
                    let mut ins = m::minit(m::MI_FP_STORE, sz);
                    ins.src0 = cx.use_vreg(t.b);
                    ins.base = mem.base;
                    ins.idx = mem.idx;
                    ins.scale = mem.scale;
                    ins.disp = mem.disp;
                    ins.fl |= m::MIF_FP | vol;
                    cx.emit(ins);
                } else {
                    let mut imm: i32 = 0;
                    if imm32_of(b, t.b, sz as u32 * 8, &mut imm) {
                        let mut ins = m::minit(m::MI_STOREI, sz);
                        ins.base = mem.base;
                        ins.idx = mem.idx;
                        ins.scale = mem.scale;
                        ins.disp = mem.disp;
                        ins.imm_idx = mf.push_imm(imm);
                        ins.fl |= vol;
                        cx.emit(ins);
                    } else {
                        let mut ins = m::minit(m::MI_STORE, sz);
                        ins.src0 = cx.use_vreg(t.b);
                        ins.base = mem.base;
                        ins.idx = mem.idx;
                        ins.scale = mem.scale;
                        ins.disp = mem.disp;
                        ins.fl |= vol;
                        cx.emit(ins);
                    }
                }
                continue;
            }
            if op == O_MEMCPY {
                if mir_inline_mem(b, t) {
                    let mut n: u64 = 0;
                    let _ = lv::const_of(b, t.c, &mut n);
                    let mut dst_m = cx.resolve_addr(cr, mf, t.a, 0);
                    if dst_m.base == m::MEM_RIP {
                        let dv = mf.new_vreg(false);
                        cx.emit_lea(mf, dv, dst_m, false);
                        dst_m = MemOp { base: dv, idx: m::NO_REG, scale: 0, disp: 0 };
                    }
                    let src_m = cx.resolve_addr(cr, mf, t.b, 0);
                    cx.copy_mem_inline(mf, dst_m, src_m, n as u32, t.aux == MEM_OVERLAP);
                } else {
                    let a0 = arg_gp(cfg.win, 0);
                    let a1 = arg_gp(cfg.win, 1);
                    let a2 = arg_gp(cfg.win, 2);
                    let va = cx.use_vreg(t.a);
                    let vb = cx.use_vreg(t.b);
                    let vc = cx.use_vreg(t.c);
                    cx.emit_copy(a0, va, 8, false);
                    cx.emit_copy(a1, vb, 8, false);
                    cx.emit_copy(a2, vc, 8, false);
                    let amask = bit(a0) | bit(a1) | bit(a2);
                    let abi_clob = ast::pick(cfg.win, ABI_CLOB_WIN, ABI_CLOB_SYSV);
                    let mut kn: u64 = 0;
                    let known = lv::const_of(b, t.c, &mut kn);
                    let use_stub = !known && !cr.rare(i);
                    let ek: u8 = if use_stub {
                        ast::pick(t.aux == MEM_OVERLAP, 12u8, 11u8)
                    } else {
                        ast::pick(t.aux == MEM_OVERLAP, 3u8, 1u8)
                    };
                    let call_idx = mf.calls.len() as u32;
                    mf.calls.push(
                        m::MirCall {
                            sym: NONE,
                            ext_kind: ek,
                            is_indirect: false,
                            is_tail: false,
                            is_noret: false,
                            has_al: false,
                            al_count: 0,
                            arg_mask: amask,
                            ret_mask: bit(x::RAX),
                            clob_mask: abi_clob | amask | bit(x::RAX),
                        },
                    );
                    let mut ci = m::minit(m::MI_CALL, 0);
                    ci.imm_idx = call_idx;
                    ci.fl |= m::MIF_WFLAGS;
                    cx.emit(ci);
                    mf.called = true;
                }
                continue;
            }
            if op == O_MEMSET {
                if place::inline_mem(b, t, 256) {
                    let mut n: u64 = 0;
                    let _ = lv::const_of(b, t.c, &mut n);
                    let nb = n as u32;
                    if nb == 0 {
                        continue;
                    }
                    let mut dst_m = cx.resolve_addr(cr, mf, t.a, 0);
                    if dst_m.base == m::MEM_RIP {
                        let dv = mf.new_vreg(false);
                        cx.emit_lea(mf, dv, dst_m, false);
                        dst_m = MemOp { base: dv, idx: m::NO_REG, scale: 0, disp: 0 };
                    }
                    let mut kv: u64 = 0;
                    let const_val = lv::const_of(b, t.b, &mut kv);
                    let pat = (kv & 0xFF) * 0x0101010101010101u64;
                    let use_xmm_zero = const_val && pat == 0 && nb >= 16;
                    let zstep: u32 = if !use_xmm_zero {
                        0
                    } else if nb >= 64 && cfg.cpu.vector == 64 {
                        64
                    } else if nb >= 64 && cfg.cpu.vector >= 32 {
                        32
                    } else {
                        16
                    };
                    let mut zxmm = m::NO_REG;
                    if use_xmm_zero {
                        zxmm = if zstep >= 32 {
                            mf.new_vec_vreg(zstep as u8)
                        } else {
                            mf.new_vreg(true)
                        };
                        let mut zi = m::minit(m::MI_FP_MOVI, 8);
                        zi.dst = zxmm;
                        zi.imm_idx = mf.push_imm(0);
                        zi.fl |= m::MIF_FP | m::MIF_REMAT;
                        mf.vreg_remat[(zxmm - m::VREG_BASE) as usize] = true;
                        cx.emit(zi);
                    }
                    let use_imm = const_val && (pat as i64 >= -2147483648 && pat as i64 <= 2147483647);
                    let mut pat_v = m::NO_REG;
                    if !use_imm {
                        if const_val {
                            pat_v = mf.new_vreg(false);
                            cx.emit_movi(mf, pat_v, pat as i64, 8, true);
                        } else if nb == 1 {
                            pat_v = cx.use_vreg(t.b);
                        } else {
                            let b8 = mf.new_vreg(false);
                            cx.emit_movzx(b8, cx.use_vreg(t.b), 1, 8);
                            let mult = mf.new_vreg(false);
                            cx.emit_movi(mf, mult, 0x0101010101010101i64, 8, true);
                            pat_v = mf.new_vreg(false);
                            let mut mul = m::minit(m::MI_IMUL_RR, 8);
                            mul.dst = pat_v;
                            mul.src0 = b8;
                            mul.src1 = mult;
                            mul.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(mul);
                        }
                    }
                    let mut at: u32 = 0;
                    while at < nb {
                        let left = nb - at;
                        if use_xmm_zero && left >= 16 {
                            let st_sz: u32 = if zstep >= 64 && left >= 64 {
                                64
                            } else if zstep >= 32 && left >= 32 {
                                32
                            } else {
                                16
                            };
                            let mut st = m::minit(m::MI_FP_STORE, st_sz as u8);
                            st.src0 = zxmm;
                            st.base = dst_m.base;
                            st.idx = dst_m.idx;
                            st.scale = dst_m.scale;
                            st.disp = dst_m.disp + at as i32;
                            st.fl |= m::MIF_FP;
                            cx.emit(st);
                            at += st_sz;
                            continue;
                        }
                        let step: u32 = if left >= 8 {
                            8
                        } else if left >= 4 {
                            4
                        } else if left >= 2 {
                            2
                        } else {
                            1
                        };
                        if use_imm {
                            let mut sti = m::minit(m::MI_STOREI, step as u8);
                            sti.base = dst_m.base;
                            sti.idx = dst_m.idx;
                            sti.scale = dst_m.scale;
                            sti.disp = dst_m.disp + at as i32;
                            sti.imm_idx = mf.push_imm(pat as i64);
                            cx.emit(sti);
                        } else {
                            let mut st = m::minit(m::MI_STORE, step as u8);
                            st.src0 = pat_v;
                            st.base = dst_m.base;
                            st.idx = dst_m.idx;
                            st.scale = dst_m.scale;
                            st.disp = dst_m.disp + at as i32;
                            cx.emit(st);
                        }
                        at += step;
                    }
                } else {
                    let a0 = arg_gp(cfg.win, 0);
                    let a1 = arg_gp(cfg.win, 1);
                    let a2 = arg_gp(cfg.win, 2);
                    let va = cx.use_vreg(t.a);
                    let vc = cx.use_vreg(t.c);
                    let mut kn: u64 = 0;
                    let known = lv::const_of(b, t.c, &mut kn);
                    let mut kv: u64 = 0;
                    let is_zero_val = lv::const_of(b, t.b, &mut kv) && (kv & 0xFF) == 0;
                    let use_stub = !known && !cr.rare(i);
                    cx.emit_copy(a0, va, 8, false);
                    if !use_stub || !is_zero_val {
                        if is_zero_val {
                            cx.emit_movi(mf, a1, 0, 4, false);
                        } else {
                            let vb = mf.new_vreg(false);
                            cx.emit_movzx(vb, cx.use_vreg(t.b), 1, 4);
                            cx.emit_copy(a1, vb, 4, false);
                        }
                    }
                    cx.emit_copy(a2, vc, 8, false);
                    let amask = if use_stub && is_zero_val {
                        bit(a0) | bit(a2)
                    } else {
                        bit(a0) | bit(a1) | bit(a2)
                    };
                    let abi_clob = ast::pick(cfg.win, ABI_CLOB_WIN, ABI_CLOB_SYSV);
                    let ek: u8 = if use_stub {
                        ast::pick(is_zero_val, 9u8, 10u8)
                    } else {
                        2u8
                    };
                    let cmask = if use_stub && is_zero_val && !cfg.win {
                        bit(x::RAX) | bit(a0) | bit(a2) | bit(x::R11) | ABI_CLOB_SYSV & ~0xFFFFu64
                    } else {
                        abi_clob | amask | bit(x::RAX)
                    };
                    let call_idx = mf.calls.len() as u32;
                    mf.calls.push(
                        m::MirCall {
                            sym: NONE,
                            ext_kind: ek,
                            is_indirect: false,
                            is_tail: false,
                            is_noret: false,
                            has_al: false,
                            al_count: 0,
                            arg_mask: amask,
                            ret_mask: bit(x::RAX),
                            clob_mask: cmask,
                        },
                    );
                    let mut ci = m::minit(m::MI_CALL, 0);
                    ci.imm_idx = call_idx;
                    ci.fl |= m::MIF_WFLAGS;
                    cx.emit(ci);
                    mf.called = true;
                }
                continue;
            }
            if op == O_FENCE {
                if (t.aux & 7) == MO_SEQ_CST {
                    let mut fi = m::minit(m::MI_FENCE, 0);
                    fi.fl |= m::MIF_VOLATILE | m::MIF_WFLAGS;
                    cx.emit(fi);
                }
                continue;
            }
            if op == O_ALOAD {
                let sz = type_bytes(t.ty, 8) as u8;
                let mem = cx.resolve_addr(cr, mf, t.a, t.c as i32);
                let mut ld = m::minit(m::MI_LOAD, sz);
                ld.dst = cx.inst_vreg[i as usize];
                ld.base = mem.base;
                ld.idx = mem.idx;
                ld.scale = mem.scale;
                ld.disp = mem.disp;
                ld.fl |= m::MIF_VOLATILE;
                cx.emit(ld);
                continue;
            }
            if op == O_ASTORE {
                let vty = b.type_of(t.b);
                let sz = type_bytes(vty, 8) as u8;
                let mem = cx.resolve_addr(cr, mf, t.a, t.c as i32);
                if (t.aux & 7) == MO_SEQ_CST {
                    let tv = mf.new_vreg(false);
                    let mut xch = m::minit(m::MI_ATOMIC, sz);
                    xch.sub = m::AT_XCHG;
                    xch.dst = tv;
                    xch.src0 = cx.use_vreg(t.b);
                    xch.base = mem.base;
                    xch.idx = mem.idx;
                    xch.scale = mem.scale;
                    xch.disp = mem.disp;
                    xch.fl |= m::MIF_TIED | m::MIF_VOLATILE;
                    cx.emit(xch);
                } else {
                    let mut st = m::minit(m::MI_STORE, sz);
                    st.src0 = cx.use_vreg(t.b);
                    st.base = mem.base;
                    st.idx = mem.idx;
                    st.scale = mem.scale;
                    st.disp = mem.disp;
                    st.fl |= m::MIF_VOLATILE;
                    cx.emit(st);
                }
                continue;
            }
            if op == O_ARMW {
                let sz = type_bytes(t.ty, 8) as u8;
                let r = t.aux >> 4;
                let mem = cx.resolve_addr(cr, mf, t.a, t.c as i32);
                let dst = cx.inst_vreg[i as usize];
                if r != RMW_XCHG && cx.use_cnt[i as usize] == 0 {
                    let mut lk = m::minit(m::MI_ATOMIC, sz);
                    lk.sub = (switch r {
                        ir::RMW_ADD => m::AT_LOCK_ADD,
                        ir::RMW_SUB => m::AT_LOCK_SUB,
                        ir::RMW_AND => m::AT_LOCK_AND,
                        ir::RMW_OR => m::AT_LOCK_OR,
                        _ => m::AT_LOCK_XOR,
                    });
                    lk.src0 = cx.use_vreg(t.b);
                    lk.base = mem.base;
                    lk.idx = mem.idx;
                    lk.scale = mem.scale;
                    lk.disp = mem.disp;
                    lk.fl |= m::MIF_VOLATILE | m::MIF_WFLAGS;
                    cx.emit(lk);
                } else if r == RMW_XCHG || r == RMW_ADD || r == RMW_SUB {
                    let mut sv = cx.use_vreg(t.b);
                    if r == RMW_SUB {
                        let nv = mf.new_vreg(false);
                        let mut ng = m::minit(m::MI_UNARY, wsz(sz as u32 * 8));
                        ng.sub = x::NEG as u8;
                        ng.dst = nv;
                        ng.src0 = sv;
                        ng.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        cx.emit(ng);
                        sv = nv;
                    }
                    let mut rmw = m::minit(m::MI_ATOMIC, sz);
                    rmw.sub = ast::pick(r == RMW_XCHG, m::AT_XCHG, m::AT_XADD);
                    rmw.dst = dst;
                    rmw.src0 = sv;
                    rmw.base = mem.base;
                    rmw.idx = mem.idx;
                    rmw.scale = mem.scale;
                    rmw.disp = mem.disp;
                    rmw.fl |= m::MIF_TIED | m::MIF_VOLATILE | ast::pick(r == RMW_XCHG, 0u16, m::MIF_WFLAGS);
                    cx.emit(rmw);
                } else {
                    // RMW_AND / RMW_OR / RMW_XOR with used old value: explicit MIR CAS loop.
                    let rv = cx.use_vreg(t.b);
                    let cur_v = mf.new_vreg(false);
                    let mut ld = m::minit(m::MI_LOAD, sz);
                    ld.dst = cur_v;
                    ld.base = mem.base;
                    ld.idx = mem.idx;
                    ld.scale = mem.scale;
                    ld.disp = mem.disp;
                    ld.fl |= m::MIF_VOLATILE;
                    cx.emit(ld);
                    let loop_sb = cx.alloc_sb(m::NONE_BLK, freq, depth + 1, 0, cx.cur_ord);
                    let done_sb = cx.alloc_sb(m::NONE_BLK, freq, depth, 0, cx.cur_ord);
                    cx.emit_jmp(loop_sb);
                    cx.end_sb(loop_sb, m::NONE_BLK);
                    cx.begin_sb(loop_sb);
                    let next_v = mf.new_vreg(false);
                    let mut alu = m::minit(m::MI_ALU_RR, wsz(sz as u32 * 8));
                    alu.sub = if r == RMW_AND {
                        x::AND as u8
                    } else if r == RMW_OR {
                        x::OR as u8
                    } else {
                        x::XOR as u8
                    };
                    alu.dst = next_v;
                    alu.src0 = cur_v;
                    alu.src1 = rv;
                    alu.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    cx.emit(alu);
                    cx.emit_copy(x::RAX, cur_v, wsz(sz as u32 * 8), false);
                    let mut cas = m::minit(m::MI_ATOMIC, sz);
                    cas.sub = m::AT_CAS;
                    cas.src0 = next_v;
                    cas.base = mem.base;
                    cas.idx = mem.idx;
                    cas.scale = mem.scale;
                    cas.disp = mem.disp;
                    cas.fl |= m::MIF_VOLATILE | m::MIF_WFLAGS;
                    cx.emit(cas);
                    cx.emit_copy(cur_v, x::RAX, wsz(sz as u32 * 8), false);
                    cx.emit_jcc(x::CC_NE, loop_sb);
                    cx.emit_jmp(done_sb);
                    cx.end_sb(loop_sb, done_sb);
                    cx.begin_sb(done_sb);
                    cx.emit_copy(dst, cur_v, wsz(sz as u32 * 8), false);
                }
                continue;
            }
            if op == O_ACAS {
                let sz = type_bytes(b.type_of(t.b), 8) as u8;
                let mem = cx.resolve_addr(cr, mf, t.a, 0);
                let exp_v = cx.use_vreg(t.b);
                let des_v = cx.use_vreg(t.c);
                cx.emit_copy(x::RAX, exp_v, wsz(sz as u32 * 8), false);
                let mut cas = m::minit(m::MI_ATOMIC, sz);
                cas.sub = m::AT_CAS;
                cas.src0 = des_v;
                cas.base = mem.base;
                cas.idx = mem.idx;
                cas.scale = mem.scale;
                cas.disp = mem.disp;
                cas.fl |= m::MIF_VOLATILE | m::MIF_WFLAGS;
                cx.emit(cas);
                let mut set = m::minit(m::MI_SETCC, 1);
                set.sub = x::CC_E as u8;
                set.dst = cx.inst_vreg[i as usize];
                set.fl |= m::MIF_RFLAGS;
                cx.emit(set);
                continue;
            }
            if op == O_ICMP {
                let cc = cx.emit_icmp(cr, mf, i);
                if cx.fold_cmp_multi[i as usize] {
                    cx.live_cmp = i;
                    cx.live_cmp_cc = cc;
                } else {
                    let mut set = m::minit(m::MI_SETCC, 1);
                    set.sub = cc as u8;
                    set.dst = cx.inst_vreg[i as usize];
                    set.fl |= m::MIF_RFLAGS;
                    cx.emit(set);
                }
                continue;
            }
            if op == O_FCMP {
                let (c1, c2, and2) = cx.emit_fcmp(cr, mf, i);
                let dst = cx.inst_vreg[i as usize];
                if c2 == NONE {
                    let mut set = m::minit(m::MI_SETCC, 1);
                    set.sub = c1 as u8;
                    set.dst = dst;
                    set.fl |= m::MIF_RFLAGS;
                    cx.emit(set);
                } else {
                    let t1 = mf.new_vreg(false);
                    let t2 = mf.new_vreg(false);
                    let mut s1 = m::minit(m::MI_SETCC, 1);
                    s1.sub = c1 as u8;
                    s1.dst = t1;
                    s1.fl |= m::MIF_RFLAGS;
                    cx.emit(s1);
                    let mut s2 = m::minit(m::MI_SETCC, 1);
                    s2.sub = c2 as u8;
                    s2.dst = t2;
                    s2.fl |= m::MIF_RFLAGS;
                    cx.emit(s2);
                    let mut comb = m::minit(m::MI_ALU_RR, 4);
                    comb.sub = ast::pick(and2, x::AND as u8, x::OR as u8);
                    comb.dst = dst;
                    comb.src0 = t1;
                    comb.src1 = t2;
                    comb.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    cx.emit(comb);
                }
                continue;
            }
            if op == O_SELECT {
                let dst = cx.inst_vreg[i as usize];
                if t.ty == T_I128 {
                    let cc = cx.emit_cond(cr, mf, i, t.a);
                    let mut cm0 = m::minit(m::MI_CMOV_RR, 8);
                    cm0.sub = cc as u8;
                    cm0.dst = dst;
                    cm0.src0 = cx.use_vreg(t.c);
                    cm0.src1 = cx.use_vreg(t.b);
                    cm0.fl |= m::MIF_TIED | m::MIF_RFLAGS;
                    cx.emit(cm0);
                    let mut cm1 = m::minit(m::MI_CMOV_RR, 8);
                    cm1.sub = cc as u8;
                    cm1.dst = cx.inst_vreg_hi[i as usize];
                    cm1.src0 = cx.use_vreg_hi(t.c);
                    cm1.src1 = cx.use_vreg_hi(t.b);
                    cm1.fl |= m::MIF_TIED | m::MIF_RFLAGS;
                    cx.emit(cm1);
                    continue;
                }
                if vec_in_mem(cfg.cpu, t.ty) {
                    let nb = type_bytes(t.ty, 8);
                    let doff = cx.inst_vec_slot[i as usize] as i32;
                    let boff = cx.val_vec_slot(t.b) as i32;
                    let coff = cx.val_vec_slot(t.c) as i32;
                    cx.copy_mem_inline(
                        mf,
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: doff },
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: boff },
                        nb,
                        false,
                    );
                    let cc = cx.emit_cond(cr, mf, i, t.a);
                    let else_sb = cx.alloc_sb(m::NONE_BLK, freq, depth, 0, cx.cur_ord);
                    let join_sb = cx.alloc_sb(m::NONE_BLK, freq, depth, 0, cx.cur_ord);
                    cx.emit_jcc(cc, join_sb);
                    cx.emit_jmp(else_sb);
                    cx.end_sb(join_sb, else_sb);
                    cx.begin_sb(else_sb);
                    cx.copy_mem_inline(
                        mf,
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: doff },
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: coff },
                        nb,
                        false,
                    );
                    cx.emit_jmp(join_sb);
                    cx.end_sb(join_sb, m::NONE_BLK);
                    cx.begin_sb(join_sb);
                } else if is_xmm_ty(t.ty) {
                    // Lower FP/vector select via a clean CFG triangle split so every MBlock stays single-exit.
                    let is_pair = vec_is_pair(cfg.cpu, t.ty);
                    let sz: u8 = if is_pair {
                        16
                    } else {
                        type_bytes(t.ty, 8) as u8
                    };
                    let tv = cx.use_vreg(t.b);
                    let fv = cx.use_vreg(t.c);
                    cx.emit_copy(dst, tv, sz, true);
                    if is_pair {
                        cx.emit_copy(cx.inst_vreg_hi[i as usize], cx.use_vreg_hi(t.b), 16, true);
                    }
                    let cc = cx.emit_cond(cr, mf, i, t.a);
                    let else_sb = cx.alloc_sb(m::NONE_BLK, freq, depth, 0, cx.cur_ord);
                    let join_sb = cx.alloc_sb(m::NONE_BLK, freq, depth, 0, cx.cur_ord);
                    cx.emit_jcc(cc, join_sb);
                    cx.emit_jmp(else_sb);
                    cx.end_sb(join_sb, else_sb);
                    cx.begin_sb(else_sb);
                    cx.emit_copy(dst, fv, sz, true);
                    if is_pair {
                        cx.emit_copy(cx.inst_vreg_hi[i as usize], cx.use_vreg_hi(t.c), 16, true);
                    }
                    cx.emit_jmp(join_sb);
                    cx.end_sb(join_sb, m::NONE_BLK);
                    cx.begin_sb(join_sb);
                } else {
                    let sbits = type_bits(t.ty, 8);
                    let csz = wsz(sbits);
                    if cx.sel_cinc_add[i as usize] != NONE {
                        let add_i = cx.sel_cinc_add[i as usize];
                        let ct = b.insts[t.a as usize];
                        let mut zc: u64 = 0;
                        let zb = lv::const_of(b, ct.b, &mut zc) && zc == 0;
                        let xv = if zb {
                            ct.a
                        } else {
                            ct.b
                        };
                        let base_v = if add_i == t.b {
                            t.c
                        } else {
                            t.b
                        };
                        let want_nz = ct.aux == C_NE && add_i == t.b || ct.aux == C_EQ && add_i == t.c;
                        let xsz = type_bytes(b.type_of(xv), 8) as u8;
                        if (xv & (VPARAM | VFLAG)) == 0 && xv != VNONE && cx.fold_load[xv as usize] == t.a {
                            let lt = b.insts[xv as usize];
                            let mem = cx.resolve_addr(cr, mf, lt.a, lt.c as i32);
                            let mut cmp = m::minit(m::MI_CMP_RM, xsz);
                            cmp.src0 = m::NO_REG;
                            cmp.imm_idx = mf.push_imm(1);
                            cmp.base = mem.base;
                            cmp.idx = mem.idx;
                            cmp.scale = mem.scale;
                            cmp.disp = mem.disp;
                            cmp.fl |= m::MIF_WFLAGS;
                            cx.emit(cmp);
                        } else {
                            let mut cmp = m::minit(m::MI_CMP_RI, xsz);
                            cmp.src0 = cx.use_vreg(xv);
                            cmp.imm_idx = mf.push_imm(1);
                            cmp.disp = 1;
                            cmp.fl |= m::MIF_WFLAGS;
                            cx.emit(cmp);
                        }
                        let mut ci = m::minit(m::MI_ALU_RI, csz);
                        ci.sub = ast::pick(want_nz, x::SBB as u8, x::ADC as u8);
                        ci.dst = dst;
                        ci.src0 = cx.use_vreg(base_v);
                        let imm_k: i32 = if want_nz {
                            -1
                        } else {
                            0
                        };
                        ci.imm_idx = mf.push_imm(imm_k);
                        ci.disp = imm_k;
                        ci.fl |= m::MIF_TIED | m::MIF_WFLAGS | m::MIF_RFLAGS;
                        cx.emit(ci);
                        continue;
                    }
                    let mut imm_b: i32 = 0;
                    let mut imm_c: i32 = 0;
                    if imm32_of(b, t.b, sbits, &mut imm_b) && imm32_of(b, t.c, sbits, &mut imm_c) {
                        if imm_b == 1 && imm_c == 0 || imm_b == 0 && imm_c == 1 {
                            let cc = cx.emit_cond(cr, mf, i, t.a);
                            let eff_cc = if imm_b == 1 {
                                cc
                            } else {
                                x::invert(cc)
                            };
                            let mut sc = m::minit(m::MI_SETCC, csz);
                            sc.sub = eff_cc as u8;
                            sc.dst = dst;
                            sc.fl |= m::MIF_RFLAGS;
                            cx.emit(sc);
                            continue;
                        }
                        // Scaled sum `select(bool_reg, k1, k0)` -> `movzx + lea [scale*b + k0]` when `k1 - k0 in {1,2,3,4,5,8,9}`.
                        let is_reg_bool = (t.a & VFLAG) == 0 && t.a != VNONE && ((t.a & VPARAM) != 0 || cx.fold_cmp[t.a as usize] == NONE && !cx.fold_cmp_multi[t.a as usize] && cx.fold_load[t.a as usize] != i && !cx.skip_inst[t.a as usize]) && b.type_of(
                            t.a,
                        ) == T_I8;
                        let diff = imm_b as i64 - imm_c as i64;
                        if is_reg_bool && (diff == 1 || diff == 2 || diff == 3 || diff == 4 || diff == 5 || diff == 8 || diff == 9) {
                            let bv = mf.new_vreg(false);
                            cx.emit_movzx(bv, cx.use_vreg(t.a), 1, 4);
                            let mem = if diff == 1 {
                                MemOp { base: bv, idx: m::NO_REG, scale: 0, disp: imm_c }
                            } else if diff == 2 || diff == 4 || diff == 8 {
                                MemOp {
                                    base: m::NO_REG,
                                    idx: bv,
                                    scale: (diff as u64).trailing_zeros() as u8,
                                    disp: imm_c,
                                }
                            } else {
                                MemOp {
                                    base: bv,
                                    idx: bv,
                                    scale: ((diff - 1) as u64).trailing_zeros() as u8,
                                    disp: imm_c,
                                }
                            };
                            cx.emit_lea_sz(mf, dst, mem, csz, false);
                            continue;
                        }
                    }
                    let lb = (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && cx.fold_load[t.b as usize] == i;
                    let lc = !lb && (t.c & (VPARAM | VFLAG)) == 0 && t.c != VNONE && cx.fold_load[t.c as usize] == i;
                    if lb || lc {
                        let (ld_v, reg_v) = if lb {
                            (t.b, t.c)
                        } else {
                            (t.c, t.b)
                        };
                        let lt = b.insts[ld_v as usize];
                        let mem = cx.resolve_addr(cr, mf, lt.a, lt.c as i32);
                        let cc = cx.emit_cond(cr, mf, i, t.a);
                        let eff_cc = if lb {
                            cc
                        } else {
                            x::invert(cc)
                        };
                        let mut cm = m::minit(m::MI_CMOV_RM, csz);
                        cm.sub = eff_cc as u8;
                        cm.dst = dst;
                        cm.src0 = cx.use_vreg(reg_v);
                        cm.base = mem.base;
                        cm.idx = mem.idx;
                        cm.scale = mem.scale;
                        cm.disp = mem.disp;
                        cm.fl |= m::MIF_TIED | m::MIF_RFLAGS;
                        cx.emit(cm);
                    } else {
                        let cc = cx.emit_cond(cr, mf, i, t.a);
                        let b_const = (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && b.insts[t.b as usize].op == O_ICONST;
                        let c_const = (t.c & (VPARAM | VFLAG)) == 0 && t.c != VNONE && b.insts[t.c as usize].op == O_ICONST;
                        let mut kb_val: u64 = 0;
                        let b_nz_const = b_const && lv::const_of(b, t.b, &mut kb_val) && trunc_bits(kb_val, sbits) != 0;
                        let c_tied = (t.c & (VPARAM | VFLAG)) == 0 && t.c != VNONE && {
                            let cop = b.insts[t.c as usize].op;
                            cop >= O_ADD && cop <= O_ASHR || cop == O_ADDO || cop == O_SUBO || cop == O_MULO || cop == O_NEG || cop == O_NOT
                        };
                        let e_lo = b.blocks[0].param_start;
                        let e_hi = e_lo + b.blocks[0].param_len as u32;
                        let b_entry = (t.b & VPARAM) != 0 && !b_const && (t.b & ~VPARAM) >= e_lo && (t.b & ~VPARAM) < e_hi;
                        let c_entry = (t.c & VPARAM) != 0 && !c_const && (t.c & ~VPARAM) >= e_lo && (t.c & ~VPARAM) < e_hi;
                        let b_phi = (t.b & VPARAM) != 0 && !b_const && !b_entry;
                        let c_phi = (t.c & VPARAM) != 0 && !c_const && !c_entry;
                        let use_b_dst = if b_phi && !c_phi {
                            true
                        } else if c_phi && !b_phi {
                            false
                        } else if b_entry && !c_entry && !c_const {
                            false
                        } else if c_entry && !b_entry && !b_const {
                            true
                        } else {
                            b_nz_const && !c_const && c_tied || !c_const && cx.dies_at(t.b, i) && !cx.dies_at(t.c, i)
                        };
                        let (s0, s1, eff_cc) = if use_b_dst {
                            let sb0 = if b_nz_const {
                                let kv = mf.new_vreg(false);
                                cx.emit_movi(mf, kv, trunc_bits(kb_val, sbits) as i64, csz, false);
                                kv
                            } else {
                                cx.use_vreg(t.b)
                            };
                            (sb0, cx.use_vreg(t.c), x::invert(cc))
                        } else {
                            (cx.use_vreg(t.c), cx.use_vreg(t.b), cc)
                        };
                        let mut cm = m::minit(m::MI_CMOV_RR, csz);
                        cm.sub = eff_cc as u8;
                        cm.dst = dst;
                        cm.src0 = s0;
                        cm.src1 = s1;
                        cm.fl |= m::MIF_TIED | m::MIF_RFLAGS;
                        cx.emit(cm);
                    }
                }
                continue;
            }
            if op == O_CALL || op == O_CALLIND {
                if op == O_CALL && cr.intrinsic(t.a).len() != 0 {
                    if !cx.lower_intrin(cr, cfg, mf, i, t) {
                        return false;
                    }
                    continue;
                }
                if op == O_CALL && i as usize < cr.tick.len() && cr.tick[i as usize] != 0 {
                    let tk = cr.tick[i as usize];
                    if tk == place::TK_SKIP {
                        continue;
                    }
                    let both = tk == place::TK_BOTH;
                    let abi_clob = ast::pick(cfg.win, ABI_CLOB_WIN, ABI_CLOB_SYSV);
                    let ext_k: u8 = if body_has_fp {
                        ast::pick(both, 8u8, 7u8)
                    } else {
                        ast::pick(both, 6u8, 5u8)
                    };
                    let rmask = if both {
                        bit(x::R10) | bit(x::R11)
                    } else {
                        bit(x::R11)
                    };
                    let cmask = bit(x::R10) | bit(x::R11) | if body_has_fp {
                        0u64
                    } else {
                        abi_clob & 0xFFFFFFFF0000u64
                    };
                    let call_idx = mf.calls.len() as u32;
                    mf.calls.push(
                        m::MirCall {
                            sym: NONE,
                            ext_kind: ext_k,
                            is_indirect: false,
                            is_tail: false,
                            is_noret: false,
                            has_al: false,
                            al_count: 0,
                            arg_mask: 0,
                            ret_mask: rmask,
                            clob_mask: cmask,
                        },
                    );
                    let mut ci = m::minit(m::MI_CALL, 0);
                    ci.imm_idx = call_idx;
                    ci.fl |= m::MIF_WFLAGS;
                    cx.emit(ci);
                    mf.called = true;
                    if both {
                        if cx.inst_vreg[i as usize] != m::NO_REG {
                            cx.emit_copy(cx.inst_vreg[i as usize], x::R10, 4, false);
                        }
                        if i as usize + 1 < b.insts.len() && cx.inst_vreg[i as usize + 1] != m::NO_REG {
                            cx.emit_copy(cx.inst_vreg[i as usize + 1], x::R11, 4, false);
                        }
                    } else if cx.inst_vreg[i as usize] != m::NO_REG {
                        cx.emit_copy(cx.inst_vreg[i as usize], x::R11, 4, false);
                    }
                    continue;
                }
                if cx.lower_call(cr, cfg, mf, bk, i, t) {
                    cx.end_sb(m::NONE_BLK, m::NONE_BLK);
                    skip_ret = true;
                }
                if cr.err.len() != 0 {
                    return false;
                }
                continue;
            }
            // ---- Terminators ----
            if op == O_JMP {
                cx.emit_edge_copies(cr, cfg, b, mf, t.a);
                let tgt = cx.lir_to_sb[b.edge_target(t.a) as usize];
                cx.emit_jmp(tgt);
                cx.end_sb(tgt, m::NONE_BLK);
                continue;
            }
            if op == O_BR {
                let has_t = cx.edge_has_copies(cfg, b, t.b);
                let has_f = cx.edge_has_copies(cfg, b, t.c);
                let real_t = cx.lir_to_sb[b.edge_target(t.b) as usize];
                let real_f = cx.lir_to_sb[b.edge_target(t.c) as usize];
                let is_single_bt = (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && cx.skip_inst[t.a as usize] && b.insts[t.a as usize].op == O_AND && {
                    let (_, _, bt_sh) = unpack_bt_nodes(b, t.a, false);
                    bt_sh != VNONE && cx.skip_inst[bt_sh as usize]
                };
                let is_brconj = !is_single_bt && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && cx.skip_inst[t.a as usize] && (b.insts[t.a as usize].op == O_OR || b.insts[t.a as usize].op == O_AND);
                if is_brconj {
                    let root_t = b.insts[t.a as usize];
                    let op_k = root_t.op;
                    // Ranged bitset switch `O_BR(O_AND(cmp, bt_leaf))`: evaluate `cmp` first to
                    // short-circuit out-of-range values, then `MI_BT_RR`/`MI_BT_RI` in the fallthrough.
                    let mut bt_cmp = VNONE;
                    let mut bt_leaf = VNONE;
                    if op_k == O_AND {
                        for side in 0..2u32 {
                            let c_v = ast::pick(side == 0, root_t.a, root_t.b);
                            let b_v = ast::pick(side == 0, root_t.b, root_t.a);
                            if (c_v & (VPARAM | VFLAG)) == 0 && c_v != VNONE && cx.fold_cmp[c_v as usize] == i && (b_v & (VPARAM | VFLAG)) == 0 && b_v != VNONE && cx.skip_inst[b_v as usize] {
                                let (_, _, sh_v) = unpack_bt_nodes(b, b_v, true);
                                if sh_v != VNONE && cx.skip_inst[sh_v as usize] {
                                    bt_cmp = c_v;
                                    bt_leaf = b_v;
                                    break;
                                }
                            }
                        }
                    }
                    if bt_cmp != VNONE {
                        let mid = cx.alloc_sb(m::NONE_BLK, (freq / 2).max(1), depth, 0, cx.cur_ord);
                        let tgt_t = if has_t {
                            cx.alloc_sb(m::NONE_BLK, (freq / 2).max(1), depth, 0, cx.cur_ord)
                        } else {
                            real_t
                        };
                        let tgt_f = if has_f {
                            cx.alloc_sb(m::NONE_BLK, (freq / 2).max(1), depth, 0, cx.cur_ord)
                        } else {
                            real_f
                        };
                        let cc_c = cx.emit_icmp(cr, mf, bt_cmp);
                        cx.emit_jcc(cc_c ^ 1, tgt_f);
                        cx.emit_jmp(mid);
                        cx.end_sb(tgt_f, mid);
                        cx.begin_sb(mid);
                        let cc_b = cx.emit_bt_leaf(cr, mf, bt_leaf, bt_cmp);
                        cx.emit_jcc(cc_b, tgt_t);
                        cx.emit_jmp(tgt_f);
                        cx.end_sb(tgt_t, tgt_f);
                        if has_t {
                            cx.begin_sb(tgt_t);
                            cx.emit_edge_copies(cr, cfg, b, mf, t.b);
                            cx.emit_jmp(real_t);
                            cx.end_sb(real_t, m::NONE_BLK);
                        }
                        if has_f {
                            cx.begin_sb(tgt_f);
                            cx.emit_edge_copies(cr, cfg, b, mf, t.c);
                            cx.emit_jmp(real_f);
                            cx.end_sb(real_f, m::NONE_BLK);
                        }
                        continue;
                    }
                    let mut cmps: [Value; 4] = [VNONE; 4];
                    let mut n_cmps: usize = 0;
                    let mut stk: [Value; 8] = [VNONE; 8];
                    let mut sp: usize = 0;
                    stk[sp] = t.a;
                    sp += 1;
                    while sp > 0 {
                        sp -= 1;
                        let cur = stk[sp];
                        let st = b.insts[cur as usize];
                        if st.op == op_k && cx.skip_inst[cur as usize] {
                            stk[sp] = st.b;
                            sp += 1;
                            stk[sp] = st.a;
                            sp += 1;
                        } else {
                            cmps[n_cmps] = cur;
                            n_cmps += 1;
                        }
                    }
                    // Allocate continuation blocks BEFORE edge-copy trampolines so each short-circuit
                    // step falls straight through into the next comparison with zero jump!
                    let mut mids: [u32; 3] = [m::NONE_BLK; 3];
                    for m_i in 0..n_cmps - 1 {
                        mids[m_i] = cx.alloc_sb(m::NONE_BLK, freq, depth, 0, cx.cur_ord);
                    }
                    let tgt_t = if has_t {
                        cx.alloc_sb(m::NONE_BLK, (freq / 2).max(1), depth, 0, cx.cur_ord)
                    } else {
                        real_t
                    };
                    let tgt_f = if has_f {
                        cx.alloc_sb(m::NONE_BLK, (freq / 2).max(1), depth, 0, cx.cur_ord)
                    } else {
                        real_f
                    };
                    for c_i in 0..n_cmps - 1 {
                        if c_i > 0 {
                            cx.begin_sb(mids[c_i - 1]);
                        }
                        let cc_k = cx.emit_icmp(cr, mf, cmps[c_i]);
                        let nxt_m = mids[c_i];
                        if op_k == O_OR {
                            cx.emit_jcc(cc_k, tgt_t);
                            cx.emit_jmp(nxt_m);
                            cx.end_sb(tgt_t, nxt_m);
                        } else {
                            cx.emit_jcc(cc_k ^ 1, tgt_f);
                            cx.emit_jmp(nxt_m);
                            cx.end_sb(tgt_f, nxt_m);
                        }
                    }
                    cx.begin_sb(mids[n_cmps - 2]);
                    let cc_last = cx.emit_icmp(cr, mf, cmps[n_cmps - 1]);
                    cx.emit_jcc(cc_last, tgt_t);
                    cx.emit_jmp(tgt_f);
                    cx.end_sb(tgt_t, tgt_f);
                    if has_t {
                        cx.begin_sb(tgt_t);
                        cx.emit_edge_copies(cr, cfg, b, mf, t.b);
                        cx.emit_jmp(real_t);
                        cx.end_sb(real_t, m::NONE_BLK);
                    }
                    if has_f {
                        cx.begin_sb(tgt_f);
                        cx.emit_edge_copies(cr, cfg, b, mf, t.c);
                        cx.emit_jmp(real_f);
                        cx.end_sb(real_f, m::NONE_BLK);
                    }
                    continue;
                }
                let tgt_t = if has_t {
                    cx.alloc_sb(m::NONE_BLK, (freq / 2).max(1), depth, 0, cx.cur_ord)
                } else {
                    real_t
                };
                let tgt_f = if has_f {
                    cx.alloc_sb(m::NONE_BLK, (freq / 2).max(1), depth, 0, cx.cur_ord)
                } else {
                    real_f
                };
                let cc = cx.emit_cond(cr, mf, i, t.a);
                cx.emit_jcc(cc, tgt_t);
                cx.emit_jmp(tgt_f);
                cx.end_sb(tgt_t, tgt_f);
                if has_t {
                    cx.begin_sb(tgt_t);
                    cx.emit_edge_copies(cr, cfg, b, mf, t.b);
                    cx.emit_jmp(real_t);
                    cx.end_sb(real_t, m::NONE_BLK);
                }
                if has_f {
                    cx.begin_sb(tgt_f);
                    cx.emit_edge_copies(cr, cfg, b, mf, t.c);
                    cx.emit_jmp(real_f);
                    cx.end_sb(real_f, m::NONE_BLK);
                }
                continue;
            }
            if op == O_SWITCH {
                cx.lower_switch(cr, cfg, mf, t, freq, depth);
                continue;
            }
            if op == O_RET {
                cx.lower_ret(cr, cfg, mf, t);
                cx.end_sb(m::NONE_BLK, m::NONE_BLK);
                continue;
            }
            if op == O_PANIC {
                let abi_clob = ast::pick(cfg.win, ABI_CLOB_WIN, ABI_CLOB_SYSV);
                let mut amask: u64 = 0;
                let mut ek: u8 = 4;
                if t.b != VNONE {
                    let a0 = arg_gp(cfg.win, 0);
                    let tv = mf.new_vreg(false);
                    let mut bi = m::minit(m::MI_BIT, 8);
                    bi.sub = m::BIT_BSF;
                    bi.dst = tv;
                    bi.src0 = cx.use_vreg(t.b);
                    bi.fl |= m::MIF_WFLAGS;
                    cx.emit(bi);
                    cx.emit_copy(a0, tv, 8, false);
                    amask = bit(a0);
                    ek = 17;
                }
                let call_idx = mf.calls.len() as u32;
                mf.calls.push(
                    m::MirCall {
                        sym: t.a, // LIR body message index (`b.msgs[t.a]`)
                        ext_kind: ek, // 4=__sc_panic, 17=__sc_lane_panic
                        is_indirect: false,
                        is_tail: false,
                        is_noret: true,
                        has_al: false,
                        al_count: 0,
                        arg_mask: amask,
                        ret_mask: 0,
                        clob_mask: abi_clob | amask,
                    },
                );
                let mut ci = m::minit(m::MI_CALL, 0);
                ci.imm_idx = call_idx;
                ci.fl |= m::MIF_WFLAGS;
                cx.emit(ci);
                mf.called = true;
                cx.end_sb(m::NONE_BLK, m::NONE_BLK);
                continue;
            }
            if op == O_UNREACHABLE {
                cx.emit(m::minit(m::MI_TRAP, 0));
                cx.end_sb(m::NONE_BLK, m::NONE_BLK);
                continue;
            }
            return cr.refuse("an instruction the x86-64 generator does not compile");
        }
    }
    // Any ISel-allocated stack slots beyond spill_base may require 16-byte stack parity alignment.
    if cr.spill_top > 0 && mf.max_slot_align < 16 {
        mf.max_slot_align = 16;
    }
    // Align any ISel-allocated local stack slots before RA spill area begins.
    let aligned_top = ab::align_up(cr.spill_top, 16);
    cr.spill_top = aligned_top;
    mf.spill_base = cr.spill_base + cr.spill_top;
    cx.finalize(cr, mf);
    return true;
}

// ============================================================================
// Pre-RA Optimizations: Pressure-Bounded MachineLICM + Local List Scheduling
// ============================================================================

const fn is_licm_candidate(mf: &m::MirFn, idx: u32, ins: m::MInst) bool {
    if (ins.fl & (m::MIF_DEAD | m::MIF_WFLAGS | m::MIF_RFLAGS)) != 0 {
        return false;
    }
    if !is_vreg(ins.dst) {
        return false;
    }
    let v = (ins.dst - m::VREG_BASE) as usize;
    if mf.vreg_fp[v] || mf.vreg_def[v] != idx {
        return false;
    }
    if ins.op == m::MI_SYMADDR {
        return ins.sub == 0 || ins.sub == 3;
    }
    if ins.op == m::MI_LEA && ins.idx == m::NO_REG && (ins.base == m::MEM_RSP || ins.base == m::MEM_FB) {
        return true;
    }
    if ins.op == m::MI_MOVI {
        let val = mf.imm_pool[ins.imm_idx as usize];
        return val < -2147483648 || val > 2147483647;
    }
    return false;
}

@noinline
fn pre_ra_licm(mf: &mut m::MirFn) {
    let nb = mf.blocks.len();
    if nb < 2 || mf.nvregs == 0 {
        return;
    }
    // Helper: collect all unique CFG successors of block `b` (including `MI_JTBL` targets).
    let mut succ_off = Vector::<u32>::with_capacity(nb + 1);
    let mut succs = Vector::<u32>::with_capacity(nb * 2);
    let mut pred_cnt = Vector::<u32>::new();
    fill(&mut pred_cnt, nb, 0);
    let mut seen_s = Vector::<u32>::new();
    fill(&mut seen_s, nb, 0);
    let mut sgen: u32 = 0;
    for b in 0..nb {
        succ_off.push(succs.len() as u32);
        sgen += 1;
        let bk = mf.blocks[b];
        if bk.succ0 != m::NONE_BLK && bk.succ0 as usize < nb {
            seen_s[bk.succ0 as usize] = sgen;
            succs.push(bk.succ0);
            pred_cnt[bk.succ0 as usize] += 1;
        }
        if bk.succ1 != m::NONE_BLK && bk.succ1 as usize < nb && seen_s[bk.succ1 as usize] != sgen {
            seen_s[bk.succ1 as usize] = sgen;
            succs.push(bk.succ1);
            pred_cnt[bk.succ1 as usize] += 1;
        }
        if bk.hi > bk.lo {
            let last = mf.insts[(bk.hi - 1) as usize];
            if last.op == m::MI_JTBL && last.imm_idx as usize < mf.jtbls.len() {
                let jt = mf.jtbls[last.imm_idx as usize];
                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb && seen_s[jt.def_blk as usize] != sgen {
                    seen_s[jt.def_blk as usize] = sgen;
                    succs.push(jt.def_blk);
                    pred_cnt[jt.def_blk as usize] += 1;
                }
                let tlo = jt.tgt_lo as usize;
                let thi = tlo + jt.tgt_len as usize;
                if thi <= mf.jt_targets.len() {
                    for ti in tlo..thi {
                        let t = mf.jt_targets[ti];
                        if t != m::NONE_BLK && t as usize < nb && seen_s[t as usize] != sgen {
                            seen_s[t as usize] = sgen;
                            succs.push(t);
                            pred_cnt[t as usize] += 1;
                        }
                    }
                }
            }
        }
    }
    succ_off.push(succs.len() as u32);
    // Build complete predecessor lists for all blocks (including `MI_JTBL` edges).
    let mut pred_off = Vector::<u32>::with_capacity(nb + 1);
    let mut tot: u32 = 0;
    for b in 0..nb {
        pred_off.push(tot);
        tot += pred_cnt[b];
    }
    pred_off.push(tot);
    let mut preds = Vector::<u32>::new();
    fill(&mut preds, tot as usize, 0);
    let mut cur = Vector::<u32>::new();
    cur.extend_copy(&pred_off);
    for b in 0..nb {
        let slo = succ_off[b] as usize;
        let shi = succ_off[b + 1] as usize;
        for si in slo..shi {
            let s = succs[si] as usize;
            let p = cur[s] as usize;
            preds[p] = b as u32;
            cur[s] += 1;
        }
    }
    // Forward BFS from entry block 0 so unreachable cycles are never treated as valid loops.
    let mut reach = Vector::<bool>::new();
    fill(&mut reach, nb, false);
    let mut work = Vector::<u32>::new();
    reach[0] = true;
    work.push(0);
    let mut rwi: usize = 0;
    while rwi < work.len() {
        let x = work[rwi] as usize;
        rwi += 1;
        let slo = succ_off[x] as usize;
        let shi = succ_off[x + 1] as usize;
        for si in slo..shi {
            let s = succs[si] as usize;
            if !reach[s] {
                reach[s] = true;
                work.push(s as u32);
            }
        }
    }
    // Collect candidate natural loop headers (must be reachable, loop_depth > 0, with a back-edge `succ <= b`).
    let mut is_hdr = Vector::<bool>::new();
    fill(&mut is_hdr, nb, false);
    for b in 0..nb {
        if !reach[b] {
            continue;
        }
        let slo = succ_off[b] as usize;
        let shi = succ_off[b + 1] as usize;
        for si in slo..shi {
            let s = succs[si] as usize;
            if s > 0 && s <= b && reach[s] && mf.blocks[s].loop_depth > 0 {
                is_hdr[s] = true;
            }
        }
    }
    let mut in_loop = Vector::<bool>::new();
    let mut seen_gp = Vector::<u32>::new();
    fill(&mut seen_gp, mf.nvregs as usize, 0);
    let mut gen: u32 = 0;
    // Hoisted instructions queued per preheader block.
    let mut hoist_blk = Vector::<u32>::new();
    let mut hoist_inst = Vector::<m::MInst>::new();
    let mut moved = Vector::<bool>::new();
    fill(&mut moved, mf.insts.len(), false);
    for h in 0..nb {
        if !is_hdr[h] {
            continue;
        }
        fill(&mut in_loop, nb, false);
        work.truncate(0);
        in_loop[h] = true;
        // Seed backward BFS with all reachable latches having a back-edge to `h`.
        for b in h..nb {
            if !reach[b] {
                continue;
            }
            let slo = succ_off[b] as usize;
            let shi = succ_off[b + 1] as usize;
            for si in slo..shi {
                if succs[si] == h as u32 && !in_loop[b] {
                    in_loop[b] = true;
                    work.push(b as u32);
                    break;
                }
            }
        }
        let mut wi: usize = 0;
        while wi < work.len() {
            let x = work[wi] as usize;
            wi += 1;
            let plo = pred_off[x] as usize;
            let phi = pred_off[x + 1] as usize;
            for pi in plo..phi {
                let pr = preds[pi] as usize;
                if reach[pr] && !in_loop[pr] {
                    in_loop[pr] = true;
                    work.push(pr as u32);
                }
            }
        }
        // If entry block 0 is reached without passing through `h`, `h` does not dominate the loop; skip.
        if in_loop[0] {
            continue;
        }
        // Require single-entry loop and a single reachable outside preheader ending unconditionally in `MI_JMP h`.
        let mut pre = m::NONE_BLK;
        let mut bad_entry = false;
        let hlo = pred_off[h] as usize;
        let hhi = pred_off[h + 1] as usize;
        for pi in hlo..hhi {
            let pr = preds[pi];
            if reach[pr as usize] && !in_loop[pr as usize] {
                if pre != m::NONE_BLK {
                    bad_entry = true;
                    break;
                }
                pre = pr;
            }
        }
        if bad_entry || pre == m::NONE_BLK {
            continue;
        }
        let pbk = mf.blocks[pre as usize];
        if pbk.succ0 != h as u32 || pbk.succ1 != m::NONE_BLK {
            continue;
        }
        if pbk.hi > pbk.lo {
            let lop = mf.insts[(pbk.hi - 1) as usize].op;
            if lop == m::MI_JCC || lop == m::MI_JTBL || lop == m::MI_RET || lop == m::MI_TAILCALL || lop == m::MI_TRAP {
                continue;
            }
        }
        // Estimate GP register pressure across the loop (distinct GP vregs read/written in loop).
        gen += 1;
        let mut live_gp: u32 = 0;
        for b in 0..nb {
            if !in_loop[b] {
                continue;
            }
            let bk = mf.blocks[b];
            for idx in bk.lo..bk.hi {
                let ins = mf.insts[idx as usize];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                let ops: [u32; 5] = [ins.dst, ins.src0, ins.src1, ins.base, ins.idx];
                for oi in 0..5 {
                    let r = ops[oi];
                    if is_vreg(r) {
                        let v = (r - m::VREG_BASE) as usize;
                        if !mf.vreg_fp[v] && seen_gp[v] != gen {
                            seen_gp[v] = gen;
                            live_gp += 1;
                        }
                    }
                }
            }
        }
        // Hoist pure loop-invariant definitions while staying within pressure budget (`<= 12`), and
        // always allow up to 4 rematerializable `MI_SYMADDR` (RIP-relative table bases) per loop:
        // `greedy_ra` automatically rematerializes them at zero spill cost if GP pressure exceeds 14.
        let mut sym_hoisted: u32 = 0;
        for b in 0..nb {
            if !in_loop[b] || live_gp >= LICM_MAX_GP_LIVE && sym_hoisted >= 4 {
                continue;
            }
            let bk = mf.blocks[b];
            for idx in bk.lo..bk.hi {
                if live_gp >= LICM_MAX_GP_LIVE && sym_hoisted >= 4 {
                    break;
                }
                if moved[idx as usize] {
                    continue;
                }
                let ins = mf.insts[idx as usize];
                if !is_licm_candidate(mf, idx, ins) {
                    continue;
                }
                if live_gp < LICM_MAX_GP_LIVE {
                    moved[idx as usize] = true;
                    hoist_blk.push(pre);
                    hoist_inst.push(ins);
                    live_gp += 1;
                } else if ins.op == m::MI_SYMADDR && mf.vreg_remat[(ins.dst - m::VREG_BASE) as usize] && sym_hoisted < 4 {
                    moved[idx as usize] = true;
                    hoist_blk.push(pre);
                    hoist_inst.push(ins);
                    sym_hoisted += 1;
                }
            }
        }
    }
    if hoist_blk.len() == 0 {
        return;
    }
    // Rebuild `mf.insts` and `mf.blocks` with hoisted instructions inserted before each preheader's MI_JMP.
    let mut new_insts = Vector::<m::MInst>::with_capacity(mf.insts.len());
    for b in 0..nb {
        let bk = mf.blocks[b];
        let lo = new_insts.len() as u32;
        let body_hi = if bk.hi > bk.lo && mf.insts[(bk.hi - 1) as usize].op == m::MI_JMP {
            bk.hi - 1
        } else {
            bk.hi
        };
        for idx in bk.lo..body_hi {
            if !moved[idx as usize] {
                new_insts.push(mf.insts[idx as usize]);
            }
        }
        for k in 0..hoist_blk.len() {
            if hoist_blk[k] == b as u32 {
                new_insts.push(hoist_inst[k]);
            }
        }
        if body_hi < bk.hi {
            new_insts.push(mf.insts[body_hi as usize]);
        }
        let hi = new_insts.len() as u32;
        mf.blocks.index_mut(b).lo = lo;
        mf.blocks.index_mut(b).hi = hi;
    }
    mf.insts = new_insts;
    rebuild_vreg_defs(mf);
}

const fn inst_is_sched_pure(ins: m::MInst) bool {
    if (ins.fl & (m::MIF_DEAD | m::MIF_VOLATILE | m::MIF_RFLAGS)) != 0 {
        return false;
    }
    // Keep any physical-register instruction anchored as a barrier.
    if is_phys(ins.dst) || is_phys(ins.src0) || is_phys(ins.src1) || is_phys(ins.base) || is_phys(ins.idx) {
        return false;
    }
    return switch ins.op {
        m::MI_COPY | m::MI_MOVI | m::MI_MOVSX | m::MI_MOVZX | m::MI_LEA | m::MI_SYMADDR | m::MI_ALU_RR | m::MI_ALU_RI | m::MI_UNARY | m::MI_SHIFT_RI | m::MI_IMUL_RR | m::MI_IMUL_RRI | m::MI_BIT | m::MI_SHX | m::MI_FP_MOVI | m::MI_FP_ALU_RR | m::MI_FP_CVT => true,
        _ => false,
    };
}

const fn inst_reads_vreg(ins: m::MInst, v: u32) bool {
    return ins.src0 == v || ins.src1 == v || ins.base == v || ins.idx == v;
}

fn pre_ra_schedule(mf: &mut m::MirFn) {
    let nb = mf.blocks.len();
    let nv = mf.nvregs as usize;
    if nb == 0 || nv <= 12 {
        return;
    }
    // Cheap zero-allocation pre-scan: skip allocating vectors & 3 KiB stack tables when no
    // block contains a pure scheduling window of at least 2 instructions.
    let mut has_win = false;
    for b in 0..nb {
        let bk = mf.blocks[b];
        let mut run: u32 = 0;
        for pos in bk.lo..bk.hi {
            if inst_is_sched_pure(mf.insts[pos as usize]) {
                run += 1;
                if run >= 2 {
                    has_win = true;
                    break;
                }
            } else {
                run = 0;
            }
        }
        if has_win {
            break;
        }
    }
    if !has_win {
        return;
    }
    pre_ra_schedule_body(mf);
}

@noinline
fn pre_ra_schedule_body(mf: &mut m::MirFn) {
    let nb = mf.blocks.len();
    let nv = mf.nvregs as usize;
    // Determine which vregs are purely single-block and their last read index within that block.
    let mut v_blk = Vector::<u32>::new();
    let mut v_last = Vector::<u32>::new();
    fill(&mut v_blk, nv, m::NONE_BLK);
    fill(&mut v_last, nv, 0);
    for b in 0..nb {
        let bk = mf.blocks[b];
        for idx in bk.lo..bk.hi {
            let ins = mf.insts[idx as usize];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            let ops: [u32; 5] = [ins.dst, ins.src0, ins.src1, ins.base, ins.idx];
            for oi in 0..5 {
                let r = ops[oi];
                if !is_vreg(r) {
                    continue;
                }
                let vi = (r - m::VREG_BASE) as usize;
                if v_blk[vi] == m::NONE_BLK {
                    v_blk[vi] = b as u32;
                } else if v_blk[vi] != b as u32 {
                    v_blk[vi] = NONE - 1; // multi-block sentinel
                }
                if oi != 0 {
                    v_last[vi] = idx;
                }
            }
        }
    }
    let mut changed = false;
    let mut deps: [u64; 64] = [0; 64]; // bit j set in deps[i] means j must precede i
    let mut in_deg: [u8; 64] = [0; 64];
    let mut done: [bool; 64] = [false; 64];
    let mut win_buf: [m::MInst; 64] = [m::minit(m::MI_NOP, 0); 64];
    let mut rem_uses = Vector::<u32>::new();
    fill(&mut rem_uses, nv, 0);
    let mut touched = Vector::<u32>::new();
    for b in 0..nb {
        let bk = mf.blocks[b];
        let mut pos = bk.lo;
        while pos < bk.hi {
            if !inst_is_sched_pure(mf.insts[pos as usize]) {
                pos += 1;
                continue;
            }
            let w_lo = pos;
            let mut w_hi = pos;
            while w_hi < bk.hi && (w_hi - w_lo) as usize < SCHED_WIN_CAP && inst_is_sched_pure(mf.insts[w_hi as usize]) {
                w_hi += 1;
            }
            // If EFLAGS is live out of `[w_lo..w_hi)` (read before any flag-writing barrier, or live
            // out of the block), keep the last flag-writing inst glued after the scheduled prefix.
            let mut eff_hi = w_hi;
            let mut flags_live = false;
            let mut fq = w_hi;
            while fq < bk.hi {
                let fi = mf.insts[fq as usize];
                if (fi.fl & m::MIF_DEAD) != 0 {
                    fq += 1;
                    continue;
                }
                if (fi.fl & m::MIF_RFLAGS) != 0 || fi.op == m::MI_ASM || fi.op == m::MI_JCC || fi.op == m::MI_SETCC || fi.op == m::MI_CMOV_RR || fi.op == m::MI_CMOV_RM {
                    flags_live = true;
                    break;
                }
                if (fi.fl & m::MIF_WFLAGS) != 0 || fi.op == m::MI_CMP_RR || fi.op == m::MI_CMP_RI || fi.op == m::MI_CMP_RM || fi.op == m::MI_TEST_RR || fi.op == m::MI_TEST_RI || fi.op == m::MI_TEST_RM || fi.op == m::MI_CALL || fi.op == m::MI_TAILCALL || fi.op == m::MI_RET || fi.op == m::MI_TRAP || fi.op == m::MI_JMP || fi.op == m::MI_JTBL {
                    break;
                }
                fq += 1;
            }
            if !flags_live && fq == bk.hi && (bk.flags & m::MBF_FLAGS_OUT) != 0 {
                flags_live = true;
            }
            if flags_live {
                let mut k = w_hi;
                while k > w_lo {
                    k -= 1;
                    if (mf.insts[k as usize].fl & m::MIF_WFLAGS) != 0 {
                        eff_hi = k;
                        break;
                    }
                }
            }
            let wn = (eff_hi - w_lo) as usize;
            if wn > 1 {
                // Build exact RAW / WAR / WAW DAG inside `[w_lo .. eff_hi)`.
                for i in 0..wn {
                    deps[i] = 0;
                    in_deg[i] = 0;
                    done[i] = false;
                    win_buf[i] = mf.insts[w_lo as usize + i];
                }
                for i in 0..wn {
                    let ai = win_buf[i];
                    for j in i + 1..wn {
                        let aj = win_buf[j];
                        let raw = is_vreg(ai.dst) && inst_reads_vreg(aj, ai.dst);
                        let war = is_vreg(aj.dst) && inst_reads_vreg(ai, aj.dst);
                        let waw = is_vreg(ai.dst) && ai.dst == aj.dst;
                        if raw || war || waw {
                            deps[j] |= 1u64 << i as u64;
                            in_deg[j] += 1;
                        }
                    }
                }
                // Count intra-window uses of vregs that die within this window.
                touched.truncate(0);
                for i in 0..wn {
                    let ins = win_buf[i];
                    let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
                    for ri in 0..4 {
                        let r = rds[ri];
                        if !is_vreg(r) {
                            continue;
                        }
                        let vi = (r - m::VREG_BASE) as usize;
                        if v_blk[vi] == b as u32 && v_last[vi] < eff_hi {
                            if rem_uses[vi] == 0 {
                                touched.push(vi as u32);
                            }
                            rem_uses[vi] += 1;
                        }
                    }
                }
                let mut reordered = false;
                for step in 0..wn {
                    let mut best: usize = wn;
                    let mut best_score: i32 = -1000000;
                    for i in 0..wn {
                        if done[i] || in_deg[i] != 0 {
                            continue;
                        }
                        let ins = win_buf[i];
                        let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
                        let mut deaths: i32 = 0;
                        for ri in 0..4 {
                            let r = rds[ri];
                            if !is_vreg(r) {
                                continue;
                            }
                            // Deduplicate identical operand reads within `ins`.
                            let mut dup = false;
                            for prev in 0..ri {
                                if rds[prev] == r {
                                    dup = true;
                                    break;
                                }
                            }
                            if dup {
                                continue;
                            }
                            let vi = (r - m::VREG_BASE) as usize;
                            if v_blk[vi] == b as u32 && v_last[vi] < eff_hi {
                                let mut cnt_here: u32 = 0;
                                for c in ri..4 {
                                    if rds[c] == r {
                                        cnt_here += 1;
                                    }
                                }
                                if rem_uses[vi] == cnt_here {
                                    deaths += 1;
                                }
                            }
                        }
                        let defs: i32 = ast::pick(is_vreg(ins.dst), 1, 0);
                        let score = deaths - defs;
                        if best == wn || score > best_score {
                            best = i;
                            best_score = score;
                        }
                    }
                    if best != step {
                        reordered = true;
                    }
                    done[best] = true;
                    mf.insts[w_lo as usize + step] = win_buf[best];
                    let ins = win_buf[best];
                    let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
                    for ri in 0..4 {
                        let r = rds[ri];
                        if is_vreg(r) {
                            let vi = (r - m::VREG_BASE) as usize;
                            if rem_uses[vi] > 0 {
                                rem_uses[vi] -= 1;
                            }
                        }
                    }
                    let mask = 1u64 << best as u64;
                    for j in 0..wn {
                        if !done[j] && (deps[j] & mask) != 0 {
                            in_deg[j] -= 1;
                        }
                    }
                }
                for ti in 0..touched.len() {
                    rem_uses[touched[ti] as usize] = 0;
                }
                if reordered {
                    changed = true;
                }
            }
            pos = w_hi;
        }
    }
    if changed {
        rebuild_vreg_defs(mf);
    }
}

// Check whether flags written at `idx` are never read before being overwritten in `idx+1..hi`.
const fn pre_ra_flags_dead(mf: &m::MirFn, idx: usize, hi: usize) bool {
    for j in idx + 1..hi {
        let u = mf.insts[j];
        if (u.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if u.op == m::MI_JCC || u.op == m::MI_SETCC || u.op == m::MI_CMOV_RR || u.op == m::MI_CMOV_RM || (u.fl & m::MIF_RFLAGS) != 0 || (u.op == m::MI_ALU_RR || u.op == m::MI_ALU_RI || u.op == m::MI_ALU_RM) && (u.sub == x::ADC as u8 || u.sub == x::SBB as u8) {
            return false;
        }
        if (u.fl & m::MIF_WFLAGS) != 0 || u.op == m::MI_CALL || u.op == m::MI_TAILCALL || u.op == m::MI_RET || u.op == m::MI_TRAP || u.op == m::MI_JMP || u.op == m::MI_JTBL {
            return true;
        }
    }
    return true;
}

// Intra-block CSE for `MI_SYMADDR` and pure SSA single-def ops (`MI_LEA`, `MI_MOVZX`, `MI_MOVSX`,
// `MI_SHIFT_RI`, `MI_ALU_RI`): replaces duplicates with `MI_COPY` so `pre_ra_copy_prop` folds them
// away before register allocation.
fn pre_ra_cse(mf: &mut m::MirFn) bool {
    let nv = mf.nvregs as usize;
    let mut def_cnt = Vector::<u32>::new();
    fill(&mut def_cnt, nv, 0);
    for i in 0..mf.insts.len() {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if is_vreg(ins.dst) {
            let v = (ins.dst - m::VREG_BASE) as usize;
            if v < nv {
                def_cnt[v] += 1;
            }
        }
    }
    let mut keys = Vector::<u64>::new();
    let mut vals = Vector::<u32>::new();
    let mut k_op = Vector::<u8>::new();
    let mut k_sub = Vector::<u8>::new();
    let mut k_sz = Vector::<u8>::new();
    let mut k_a = Vector::<u32>::new();
    let mut k_b = Vector::<u32>::new();
    let mut k_imm = Vector::<i64>::new();
    let mut k_dst = Vector::<u32>::new();
    let mut changed = false;
    for bi in 0..mf.blocks.len() {
        keys.truncate(0);
        vals.truncate(0);
        k_op.truncate(0);
        k_sub.truncate(0);
        k_sz.truncate(0);
        k_a.truncate(0);
        k_b.truncate(0);
        k_imm.truncate(0);
        k_dst.truncate(0);
        let lo = mf.blocks[bi].lo as usize;
        let hi = mf.blocks[bi].hi as usize;
        for i in lo..hi {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::MI_SYMADDR && ins.sub == 0 && is_vreg(ins.dst) && ins.disp as usize < mf.syms.len() {
                let ms = mf.syms[ins.disp as usize];
                let key = ms.lir_sym as u64 << 33 | (ms.addend as u32) as u64 << 1 | ms.is_got as u64;
                let mut found: u32 = m::NO_REG;
                for q in 0..keys.len() {
                    if keys[q] == key {
                        found = vals[q];
                        break;
                    }
                }
                if found != m::NO_REG {
                    let mut cp = m::minit(m::MI_COPY, 8);
                    cp.dst = ins.dst;
                    cp.src0 = found;
                    mf.insts[i] = cp;
                    let v = (ins.dst - m::VREG_BASE) as usize;
                    if v < mf.vreg_remat.len() {
                        mf.vreg_remat[v] = false;
                    }
                    changed = true;
                } else {
                    keys.push(key);
                    vals.push(ins.dst);
                }
                continue;
            }
            if !is_vreg(ins.dst) || (ins.fl & m::MIF_NO_COALESCE) != 0 {
                continue;
            }
            let dv = (ins.dst - m::VREG_BASE) as usize;
            if dv >= nv || def_cnt[dv] != 1 {
                continue;
            }
            let mut elig = false;
            let mut oa: u32 = 0;
            let mut ob: u32 = 0;
            let mut osub: u8 = ins.sub;
            let mut osz: u8 = ins.sz;
            let mut oimm: i64 = ins.disp;
            if ins.op == m::MI_LEA && ins.base != m::MEM_RIP {
                let ok_b = ins.base == m::MEM_FB || is_vreg(ins.base) && (ins.base - m::VREG_BASE) as usize < nv && def_cnt[(ins.base - m::VREG_BASE) as usize] == 1;
                let ok_x = ins.idx == m::NO_REG || is_vreg(ins.idx) && (ins.idx - m::VREG_BASE) as usize < nv && def_cnt[(ins.idx - m::VREG_BASE) as usize] == 1;
                if ok_b && ok_x {
                    elig = true;
                    oa = ins.base;
                    ob = ins.idx;
                    osub = ins.scale;
                    osz = 8;
                }
            } else if ins.op == m::MI_MOVZX || ins.op == m::MI_MOVSX {
                if is_vreg(ins.src0) && (ins.src0 - m::VREG_BASE) as usize < nv && def_cnt[(ins.src0 - m::VREG_BASE) as usize] == 1 {
                    elig = true;
                    oa = ins.src0;
                    oimm = 0;
                }
            } else if ins.op == m::MI_SHIFT_RI || ins.op == m::MI_ALU_RI {
                let reads_fl = (ins.fl & m::MIF_RFLAGS) != 0 || ins.op == m::MI_ALU_RI && (ins.sub == x::ADC as u8 || ins.sub == x::SBB as u8);
                if !reads_fl && is_vreg(ins.src0) && (ins.src0 - m::VREG_BASE) as usize < nv && def_cnt[(ins.src0 - m::VREG_BASE) as usize] == 1 {
                    elig = true;
                    oa = ins.src0;
                    if ins.op == m::MI_ALU_RI && ins.imm_idx as usize < mf.imm_pool.len() {
                        oimm = mf.imm_pool[ins.imm_idx as usize];
                    }
                }
            }
            if !elig {
                continue;
            }
            let mut found: u32 = m::NO_REG;
            for q in 0..k_op.len() {
                if k_op[q] == ins.op && k_sub[q] == osub && k_sz[q] == osz && k_a[q] == oa && k_b[q] == ob && k_imm[q] == oimm {
                    found = k_dst[q];
                    break;
                }
            }
            if found != m::NO_REG {
                let need_fl = (ins.fl & m::MIF_WFLAGS) != 0 && !pre_ra_flags_dead(mf, i, hi);
                if !need_fl {
                    let mut cp = m::minit(m::MI_COPY, osz);
                    cp.dst = ins.dst;
                    cp.src0 = found;
                    mf.insts[i] = cp;
                    if dv < mf.vreg_remat.len() {
                        mf.vreg_remat[dv] = false;
                    }
                    changed = true;
                }
            } else if k_op.len() < 64 {
                k_op.push(ins.op);
                k_sub.push(osub);
                k_sz.push(osz);
                k_a.push(oa);
                k_b.push(ob);
                k_imm.push(oimm);
                k_dst.push(ins.dst);
            }
        }
    }
    if changed {
        rebuild_vreg_defs(mf);
    }
    return changed;
}

// Pre-RA virtual-register dead-code elimination: remove unused folded constants (`MI_MOVI`,
// `MI_FP_MOVI`), unused `MI_SYMADDR` / `MI_LEA` / `MI_COPY`, and pure vreg-only defs whose
// result vreg has zero uses (preserving any instruction whose flags are read).
fn pre_ra_dce(mf: &mut m::MirFn) {
    let nv = mf.nvregs as usize;
    if nv == 0 {
        return;
    }
    let mut uses = Vector::<u32>::new();
    uses.resize_default(nv);
    let mut any_changed = false;
    for _pass in 0..4 {
        for v in 0..nv {
            uses[v] = 0;
        }
        for i in 0..mf.insts.len() {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if is_vreg(ins.src0) {
                uses[(ins.src0 - m::VREG_BASE) as usize] += 1;
            }
            if is_vreg(ins.src1) {
                uses[(ins.src1 - m::VREG_BASE) as usize] += 1;
            }
            if is_vreg(ins.base) {
                uses[(ins.base - m::VREG_BASE) as usize] += 1;
            }
            if is_vreg(ins.idx) {
                uses[(ins.idx - m::VREG_BASE) as usize] += 1;
            }
        }
        let mut killed = false;
        for bi in 0..mf.blocks.len() {
            let lo = mf.blocks[bi].lo as usize;
            let hi = mf.blocks[bi].hi as usize;
            let mut flive = false;
            let mut i = hi;
            while i > lo {
                i -= 1;
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                let is_pure = (ins.fl & m::MIF_VOLATILE) == 0 && is_vreg(ins.dst) && (switch ins.op {
                    m::MI_MOVI | m::MI_FP_MOVI | m::MI_SYMADDR | m::MI_LEA | m::MI_COPY | m::MI_MOVSX | m::MI_MOVZX | m::MI_ALU_RR | m::MI_ALU_RI | m::MI_UNARY | m::MI_SHIFT_RI | m::MI_IMUL_RR | m::MI_IMUL_RRI | m::MI_BIT | m::MI_SHX | m::MI_FP_ALU_RR | m::MI_FP_CVT => true,
                    _ => false,
                });
                let writes_f = (ins.fl & m::MIF_WFLAGS) != 0;
                if is_pure && uses[(ins.dst - m::VREG_BASE) as usize] == 0 && (!writes_f || !flive) {
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    killed = true;
                    any_changed = true;
                    continue;
                }
                if writes_f {
                    flive = false;
                }
                if (ins.fl & m::MIF_RFLAGS) != 0 || ins.op == m::MI_JCC || ins.op == m::MI_CMOV_RR || ins.op == m::MI_CMOV_RM || ins.op == m::MI_SETCC {
                    flive = true;
                }
            }
        }
        if !killed {
            break;
        }
    }
    if any_changed {
        rebuild_vreg_defs(mf);
    }
}

// Materialize explicit `MI_COPY dst, src0` before non-commutative multi-read two-address ops
// (`MI_SHIFT_CL`, `SUB`, `MI_ALU_RM`, `MI_CMOV_*`, `MI_IMUL_RM`, `FP_SUB`/`FP_DIV`, `MI_FP_ALU_RM`)
// so `dst` interferes with `RCX`/`src1`/`base`/`idx` at the read point (preventing pre-copy clobber)
// while still coalescing with `src0` for free whenever `src0` dies.
fn pre_ra_two_addr(mf: &mut m::MirFn) {
    let mut need = false;
    for i in 0..mf.insts.len() {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 || (ins.fl & m::MIF_TIED) == 0 || !is_vreg(ins.dst) || ins.dst == ins.src0 {
            continue;
        }
        let non_comm_multi = ins.op == m::MI_SHIFT_CL || ins.op == m::MI_ALU_RM || ins.op == m::MI_CMOV_RR || ins.op == m::MI_CMOV_RM || ins.op == m::MI_IMUL_RM || ins.op == m::MI_FP_ALU_RM || ins.op == m::MI_ATOMIC || ins.op == m::MI_ALU_RR && (ins.sub == x::SUB as u8 || ins.sub == x::SBB as u8) || ins.op == m::MI_FP_ALU_RR && (ins.sub == m::FP_SUB || ins.sub == m::FP_DIV);
        if non_comm_multi {
            need = true;
            break;
        }
    }
    if !need {
        return;
    }
    let mut out = Vector::<m::MInst>::with_capacity(mf.insts.len() + 32);
    for b in 0..mf.blocks.len() {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        let new_lo = out.len() as u32;
        for i in lo..hi {
            let mut ins = mf.insts[i];
            let non_comm_multi = (ins.fl & m::MIF_DEAD) == 0 && (ins.fl & m::MIF_TIED) != 0 && is_vreg(ins.dst) && ins.dst != ins.src0 && (ins.op == m::MI_SHIFT_CL || ins.op == m::MI_ALU_RM || ins.op == m::MI_CMOV_RR || ins.op == m::MI_CMOV_RM || ins.op == m::MI_IMUL_RM || ins.op == m::MI_FP_ALU_RM || ins.op == m::MI_ATOMIC || ins.op == m::MI_ALU_RR && (ins.sub == x::SUB as u8 || ins.sub == x::SBB as u8) || ins.op == m::MI_FP_ALU_RR && (ins.sub == m::FP_SUB || ins.sub == m::FP_DIV));
            if non_comm_multi {
                let mut cp = m::minit(
                    m::MI_COPY,
                    if (ins.fl & m::MIF_FP) != 0 {
                        ins.sz
                    } else {
                        8u8
                    },
                );
                cp.dst = ins.dst;
                cp.src0 = ins.src0;
                cp.fl = ins.fl & m::MIF_FP;
                cp.line_idx = ins.line_idx;
                out.push(cp);
                ins.src0 = ins.dst;
            }
            out.push(ins);
        }
        mf.blocks.index_mut(b).lo = new_lo;
        mf.blocks.index_mut(b).hi = out.len() as u32;
    }
    mf.insts = out;
    rebuild_vreg_defs(mf);
}

// Sink pure rematerializable defs (`MI_MOVI`, `MI_FP_MOVI`, `MI_SYMADDR`, `MI_LEA` of `MEM_RSP/FB/RIP`)
// out of `b0` / dominating blocks to their actual use block(s) when not entering a deeper loop,
// eliminating speculative entry-block constant materializations and cross-branch register pressure.
@noinline
fn pre_ra_sink_remat(mf: &mut m::MirFn) {
    let nv = mf.nvregs as usize;
    let nb = mf.blocks.len();
    if nv == 0 || nb <= 1 {
        return;
    }
    let mut def_cnt = Vector::<u32>::new();
    let mut def_inst = Vector::<u32>::new();
    let mut def_blk = Vector::<u32>::new();
    let mut use_cnt = Vector::<u32>::new();
    let mut use_blk = Vector::<u32>::new();
    let mut has_loop_use = Vector::<bool>::new();
    let mut has_entry_use = Vector::<bool>::new();
    fill(&mut def_cnt, nv, 0);
    fill(&mut def_inst, nv, m::NO_REG);
    fill(&mut def_blk, nv, m::NONE_BLK);
    fill(&mut use_cnt, nv, 0);
    fill(&mut use_blk, nv, m::NONE_BLK);
    fill(&mut has_loop_use, nv, false);
    fill(&mut has_entry_use, nv, false);

    let multi_blk: u32 = 0xFFFFFFFEu32;
    for b in 0..nb {
        let bk = mf.blocks[b];
        let in_loop = bk.loop_depth > 0;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if is_vreg(ins.dst) {
                let v = (ins.dst - m::VREG_BASE) as usize;
                def_cnt[v] += 1;
                def_inst[v] = i as u32;
                def_blk[v] = b as u32;
            }
            let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
            for k in 0..4 {
                if is_vreg(rds[k]) {
                    let v = (rds[k] - m::VREG_BASE) as usize;
                    use_cnt[v] += 1;
                    if use_blk[v] == m::NONE_BLK {
                        use_blk[v] = b as u32;
                    } else if use_blk[v] != b as u32 {
                        use_blk[v] = multi_blk;
                    }
                    if in_loop {
                        has_loop_use[v] = true;
                    }
                    if b == 0 {
                        has_entry_use[v] = true;
                    }
                }
            }
        }
    }

    let mut sink_kind = Vector::<u8>::new();
    fill(&mut sink_kind, nv, 0);
    let mut any = false;
    for v in 0..nv {
        if def_cnt[v] != 1 || use_cnt[v] == 0 {
            continue;
        }
        let ins = mf.insts[def_inst[v] as usize];
        let db = def_blk[v] as usize;
        if mf.vreg_remat[v] {
            let is_pure_remat = ins.op == m::MI_MOVI || ins.op == m::MI_FP_MOVI || ins.op == m::MI_SYMADDR && (ins.sub == 0 || ins.sub == 3) || (ins.op == m::MI_LEA || ins.op == m::MI_LOAD || ins.op == m::MI_FP_LOAD) && ins.idx == m::NO_REG && (ins.base == m::MEM_FB || ins.op == m::MI_LEA && (ins.base == m::MEM_RSP || ins.base == m::MEM_RIP));
            if !is_pure_remat {
                continue;
            }
            if use_blk[v] < nb as u32 && use_blk[v] != def_blk[v] && mf.blocks[use_blk[v] as usize].loop_depth <= mf.blocks[db].loop_depth {
                sink_kind[v] = 1;
                any = true;
            } else if db == 0 && !has_entry_use[v] && !has_loop_use[v] && use_blk[v] == multi_blk && use_cnt[v] <= 12 {
                sink_kind[v] = 2;
                any = true;
            }
        } else if ins.op == m::MI_LEA && ins.idx == m::NO_REG && is_vreg(ins.base) {
            // Sink or clone `lea off(base), dst` (e.g. `&mut self.vec` field address) into its
            // actual use block(s) when `base` is an already-live non-sunk single-def vreg.
            let bv = (ins.base - m::VREG_BASE) as usize;
            if bv < nv && def_cnt[bv] == 1 && !mf.vreg_remat[bv] && mf.insts[def_inst[bv] as usize].op != m::MI_LEA {
                if use_blk[v] < nb as u32 && use_blk[v] != def_blk[v] && mf.blocks[use_blk[v] as usize].loop_depth <= mf.blocks[db].loop_depth && use_cnt[bv] >= 2 {
                    sink_kind[v] = 1;
                    any = true;
                } else if use_blk[v] == multi_blk && !has_loop_use[v] && use_cnt[v] <= 4 && def_blk[bv] == 0 && use_cnt[bv] >= 4 {
                    sink_kind[v] = 2;
                    any = true;
                }
            }
        } else if (ins.op == m::MI_MOVZX || ins.op == m::MI_MOVSX) && is_vreg(ins.src0) {
            // Sink pure zero/sign extensions (`movzbl`, `movzwl`, `movl`) into their single use block
            // when the source vreg is already live across blocks (eliminating speculative spills).
            let sv = (ins.src0 - m::VREG_BASE) as usize;
            if sv < nv && def_cnt[sv] == 1 && !mf.vreg_remat[sv] && use_cnt[sv] >= 2 {
                let sdef = mf.insts[def_inst[sv] as usize];
                if sdef.op != m::MI_LEA && sdef.op != m::MI_MOVZX && sdef.op != m::MI_MOVSX && sdef.op != m::MI_SHIFT_RI {
                    if use_blk[v] < nb as u32 && use_blk[v] != def_blk[v] && mf.blocks[use_blk[v] as usize].loop_depth <= mf.blocks[db].loop_depth {
                        sink_kind[v] = 1;
                        any = true;
                    }
                }
            }
        } else if ins.op == m::MI_SHIFT_RI && is_vreg(ins.src0) && use_blk[v] < nb as u32 && use_blk[v] != def_blk[v] && mf.blocks[use_blk[v] as usize].loop_depth <= mf.blocks[db].loop_depth {
            // Sink single-block bitfield extraction shifts (`t.hi >> 32`, `t.hi >> 56`, `t.lo >> 32`)
            // to the top of their use block when their source is already live and their flags are dead.
            let sv = (ins.src0 - m::VREG_BASE) as usize;
            if sv < nv && def_cnt[sv] == 1 && !mf.vreg_remat[sv] && use_cnt[sv] >= 2 {
                let sdef = mf.insts[def_inst[sv] as usize];
                if sdef.op != m::MI_LEA && sdef.op != m::MI_MOVZX && sdef.op != m::MI_MOVSX && sdef.op != m::MI_SHIFT_RI {
                    let mut flags_used = false;
                    let dhi = mf.blocks[db].hi as usize;
                    for j in def_inst[v] as usize + 1..dhi {
                        let u = mf.insts[j];
                        if (u.fl & m::MIF_DEAD) != 0 {
                            continue;
                        }
                        if u.op == m::MI_JCC || u.op == m::MI_CMOV_RR || u.op == m::MI_CMOV_RM || u.op == m::MI_SETCC || (u.op == m::MI_ALU_RR || u.op == m::MI_ALU_RI || u.op == m::MI_ALU_RM) && (u.sub == x::ADC as u8 || u.sub == x::SBB as u8) {
                            flags_used = true;
                            break;
                        }
                        if (u.fl & m::MIF_WFLAGS) != 0 || u.op == m::MI_CMP_RR || u.op == m::MI_CMP_RI || u.op == m::MI_CMP_RM || u.op == m::MI_TEST_RR || u.op == m::MI_TEST_RI || u.op == m::MI_TEST_RM || u.op == m::MI_CALL || u.op == m::MI_TAILCALL {
                            break;
                        }
                    }
                    if !flags_used {
                        sink_kind[v] = 3;
                        any = true;
                    }
                }
            }
        }
    }
    if !any {
        return;
    }

    // Collect `sink_kind == 3` (`MI_SHIFT_RI`) vregs per destination block so they are emitted at the
    // very top of their destination block (where EFLAGS are guaranteed dead).
    let mut top_head = Vector::<u32>::new();
    let mut top_next = Vector::<u32>::new();
    let mut has_top = false;
    for v in 0..nv {
        if sink_kind[v] == 3 {
            has_top = true;
            break;
        }
    }
    if has_top {
        fill(&mut top_head, nb, m::NO_REG);
        fill(&mut top_next, nv, m::NO_REG);
        let mut v = nv;
        while v > 0 {
            v -= 1;
            if sink_kind[v] == 3 {
                let ub = use_blk[v] as usize;
                top_next[v] = top_head[ub];
                top_head[ub] = v as u32;
            }
        }
    }

    let mut emitted_move = Vector::<bool>::new();
    fill(&mut emitted_move, nv, false);
    let mut blk_cache_orig = Vector::<u32>::new();
    let mut blk_cache_new = Vector::<u32>::new();
    let mut out = Vector::<m::MInst>::with_capacity(mf.insts.len() + 32);

    for b in 0..nb {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        let new_lo = out.len() as u32;
        if has_top {
            let mut tv = top_head[b];
            while tv != m::NO_REG {
                let mut mv = mf.insts[def_inst[tv as usize] as usize];
                if lo < hi {
                    mv.line_idx = mf.insts[lo].line_idx;
                }
                out.push(mv);
                emitted_move[tv as usize] = true;
                tv = top_next[tv as usize];
            }
        }
        blk_cache_orig.truncate(0);
        blk_cache_new.truncate(0);
        for i in lo..hi {
            let mut ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if is_vreg(ins.dst) {
                let dv = (ins.dst - m::VREG_BASE) as usize;
                if dv < nv && sink_kind[dv] != 0 && def_inst[dv] == i as u32 {
                    continue;
                }
            }
            // Check read operands (src0, src1, base, idx) for sunk/cloned remat defs.
            for slot in 0..4 {
                let r = switch slot {
                    0 => ins.src0,
                    1 => ins.src1,
                    2 => ins.base,
                    _ => ins.idx,
                };
                if !is_vreg(r) {
                    continue;
                }
                let v = (r - m::VREG_BASE) as usize;
                if v >= nv || sink_kind[v] == 0 || sink_kind[v] == 3 {
                    continue;
                }
                if sink_kind[v] == 1 {
                    if !emitted_move[v] {
                        emitted_move[v] = true;
                        let mut mv = mf.insts[def_inst[v] as usize];
                        mv.line_idx = ins.line_idx;
                        out.push(mv);
                    }
                } else {
                    let mut nv_reg = m::NO_REG;
                    for c in 0..blk_cache_orig.len() {
                        if blk_cache_orig[c] == v as u32 {
                            nv_reg = blk_cache_new[c];
                            break;
                        }
                    }
                    if nv_reg == m::NO_REG {
                        nv_reg = mf.new_vreg(mf.vreg_fp[v]);
                        let mut cl = mf.insts[def_inst[v] as usize];
                        cl.dst = nv_reg;
                        cl.line_idx = ins.line_idx;
                        out.push(cl);
                        blk_cache_orig.push(v as u32);
                        blk_cache_new.push(nv_reg);
                    }
                    switch slot {
                        0 => {
                            ins.src0 = nv_reg;
                        },
                        1 => {
                            ins.src1 = nv_reg;
                        },
                        2 => {
                            ins.base = nv_reg;
                        },
                        _ => {
                            ins.idx = nv_reg;
                        },
                    }
                }
            }
            out.push(ins);
        }
        mf.blocks.index_mut(b).lo = new_lo;
        mf.blocks.index_mut(b).hi = out.len() as u32;
    }
    mf.insts = out;
    rebuild_vreg_defs(mf);
}

@noinline
fn pre_ra_shrink_split(mf: &mut m::MirFn, cfg: &m::MirCfg) {
    let mut nb = mf.blocks.len();
    let mut nv = mf.nvregs as usize;
    if nb < 2 || nv == 0 {
        return;
    }
    let mut first_after: usize = nb;
    for b in 0..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) != 0 {
            first_after = b;
            break;
        }
    }
    if first_after == 0 || first_after >= nb {
        return;
    }
    // Clone small warm exit blocks targeted from `after` into `after` so shared return/exit
    // blocks (`return 0`, `return load + x`, etc.) never block shrink-wrapping.
    let mut ret_clone = Vector::<u32>::new();
    fill(&mut ret_clone, first_after, m::NONE_BLK);
    let orig_nb = nb;
    for b in first_after..orig_nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) == 0 {
            return;
        }
        let succs: [u32; 2] = [mf.blocks[b].succ0, mf.blocks[b].succ1];
        for si in 0..2usize {
            let tgt = succs[si];
            if tgt == m::NONE_BLK || tgt as usize >= first_after {
                continue;
            }
            let w = tgt as usize;
            let mut cidx = ret_clone[w];
            if cidx == m::NONE_BLK {
                let wbk = mf.blocks[w];
                let mut pure_exit = wbk.succ0 == m::NONE_BLK && wbk.succ1 == m::NONE_BLK && wbk.hi >= wbk.lo && wbk.hi - wbk.lo <= 14;
                let mut has_term = false;
                if pure_exit {
                    for wi in wbk.lo as usize..wbk.hi as usize {
                        let wins = mf.insts[wi];
                        if (wins.fl & m::MIF_DEAD) != 0 {
                            continue;
                        }
                        if wins.op == m::MI_RET || wins.op == m::MI_TRAP || wins.op == m::MI_TAILCALL {
                            has_term = true;
                        } else if wins.op == m::MI_CALL || wins.op == m::MI_ASM || wins.op == m::MI_JTBL || wins.op == m::MI_JMP || wins.op == m::MI_JCC {
                            pure_exit = false;
                            break;
                        }
                    }
                }
                if !pure_exit || !has_term {
                    return;
                }
                // Remap any vregs defined inside `w` to fresh vregs in the clone to preserve SSA.
                let mut loc_from = Vector::<u32>::new();
                let mut loc_to = Vector::<u32>::new();
                for wi in wbk.lo as usize..wbk.hi as usize {
                    let wins = mf.insts[wi];
                    if (wins.fl & m::MIF_DEAD) == 0 && is_vreg(wins.dst) {
                        let old_v = wins.dst;
                        let mut found = false;
                        for li in 0..loc_from.len() {
                            if loc_from[li] == old_v {
                                found = true;
                                break;
                            }
                        }
                        if !found {
                            let ov = (old_v - m::VREG_BASE) as usize;
                            let nv_r = if ov < mf.vreg_vec_sz.len() && mf.vreg_vec_sz[ov] > 0 {
                                mf.new_vec_vreg(mf.vreg_vec_sz[ov])
                            } else {
                                mf.new_vreg(mf.vreg_fp[ov])
                            };
                            if mf.vreg_remat[ov] {
                                mf.vreg_remat[(nv_r - m::VREG_BASE) as usize] = true;
                            }
                            loc_from.push(old_v);
                            loc_to.push(nv_r);
                        }
                    }
                }
                let clo = mf.insts.len() as u32;
                for wi in wbk.lo as usize..wbk.hi as usize {
                    let mut cins = mf.insts[wi];
                    for li in 0..loc_from.len() {
                        let f = loc_from[li];
                        let t = loc_to[li];
                        if cins.dst == f {
                            cins.dst = t;
                        }
                        if cins.src0 == f {
                            cins.src0 = t;
                        }
                        if cins.src1 == f {
                            cins.src1 = t;
                        }
                        if cins.base == f {
                            cins.base = t;
                        }
                        if cins.idx == f {
                            cins.idx = t;
                        }
                    }
                    mf.insts.push(cins);
                }
                let chi = mf.insts.len() as u32;
                cidx = mf.blocks.len() as u32;
                mf.blocks.push(
                    m::MBlock {
                        lo: clo,
                        hi: chi,
                        succ0: m::NONE_BLK,
                        succ1: m::NONE_BLK,
                        lir_blk: wbk.lir_blk,
                        freq: wbk.freq,
                        loop_depth: 0,
                        flags: wbk.flags | m::MBF_AFTER,
                    },
                );
                ret_clone[w] = cidx;
            }
            if si == 0 {
                mf.blocks.index_mut(b).succ0 = cidx;
            } else {
                mf.blocks.index_mut(b).succ1 = cidx;
            }
            let blo = mf.blocks[b].lo as usize;
            let bhi = mf.blocks[b].hi as usize;
            for bi in blo..bhi {
                let bins = mf.insts[bi];
                if (bins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if (bins.op == m::MI_JMP || bins.op == m::MI_JCC) && bins.disp == w as i32 {
                    mf.insts.index_mut(bi).disp = cidx as i32;
                } else if bins.op == m::MI_JTBL && bins.imm_idx as usize < mf.jtbls.len() && mf.jtbls[bins.imm_idx as usize].def_blk == w as u32 {
                    mf.jtbls.index_mut(bins.imm_idx as usize).def_blk = cidx;
                }
            }
        }
        // Also clone any warm pure-exit target referenced by an `after` jump table.
        let blo = mf.blocks[b].lo as usize;
        let bhi = mf.blocks[b].hi as usize;
        let mut bi_j = bhi;
        while bi_j > blo {
            bi_j -= 1;
            let bins = mf.insts[bi_j];
            if (bins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if bins.op == m::MI_JTBL && bins.imm_idx as usize < mf.jtbls.len() {
                let q = bins.imm_idx as usize;
                let jt_lo = mf.jtbls[q].tgt_lo as usize;
                let jt_hi = jt_lo + mf.jtbls[q].tgt_len as usize;
                let def_t = mf.jtbls[q].def_blk;
                let n_chk = jt_hi - jt_lo + 1;
                for ci in 0..n_chk {
                    let tgt = if ci == 0 {
                        def_t
                    } else {
                        mf.jt_targets[jt_lo + ci - 1]
                    };
                    if tgt == m::NONE_BLK || tgt as usize >= first_after {
                        continue;
                    }
                    let w = tgt as usize;
                    let mut cidx = ret_clone[w];
                    if cidx == m::NONE_BLK {
                        let wbk = mf.blocks[w];
                        let mut pure_exit = wbk.succ0 == m::NONE_BLK && wbk.succ1 == m::NONE_BLK && wbk.hi >= wbk.lo && wbk.hi - wbk.lo <= 14;
                        let mut has_term = false;
                        if pure_exit {
                            for wi in wbk.lo as usize..wbk.hi as usize {
                                let wins = mf.insts[wi];
                                if (wins.fl & m::MIF_DEAD) != 0 {
                                    continue;
                                }
                                if wins.op == m::MI_RET || wins.op == m::MI_TRAP || wins.op == m::MI_TAILCALL {
                                    has_term = true;
                                } else if wins.op == m::MI_CALL || wins.op == m::MI_ASM || wins.op == m::MI_JTBL || wins.op == m::MI_JMP || wins.op == m::MI_JCC {
                                    pure_exit = false;
                                    break;
                                }
                            }
                        }
                        if !pure_exit || !has_term {
                            return;
                        }
                        let mut loc_from = Vector::<u32>::new();
                        let mut loc_to = Vector::<u32>::new();
                        for wi in wbk.lo as usize..wbk.hi as usize {
                            let wins = mf.insts[wi];
                            if (wins.fl & m::MIF_DEAD) == 0 && is_vreg(wins.dst) {
                                let old_v = wins.dst;
                                let mut found = false;
                                for li in 0..loc_from.len() {
                                    if loc_from[li] == old_v {
                                        found = true;
                                        break;
                                    }
                                }
                                if !found {
                                    let ov = (old_v - m::VREG_BASE) as usize;
                                    let nv_r = if ov < mf.vreg_vec_sz.len() && mf.vreg_vec_sz[ov] > 0 {
                                        mf.new_vec_vreg(mf.vreg_vec_sz[ov])
                                    } else {
                                        mf.new_vreg(mf.vreg_fp[ov])
                                    };
                                    if mf.vreg_remat[ov] {
                                        mf.vreg_remat[(nv_r - m::VREG_BASE) as usize] = true;
                                    }
                                    loc_from.push(old_v);
                                    loc_to.push(nv_r);
                                }
                            }
                        }
                        let clo = mf.insts.len() as u32;
                        for wi in wbk.lo as usize..wbk.hi as usize {
                            let mut cins = mf.insts[wi];
                            for li in 0..loc_from.len() {
                                let f = loc_from[li];
                                let t = loc_to[li];
                                if cins.dst == f {
                                    cins.dst = t;
                                }
                                if cins.src0 == f {
                                    cins.src0 = t;
                                }
                                if cins.src1 == f {
                                    cins.src1 = t;
                                }
                                if cins.base == f {
                                    cins.base = t;
                                }
                                if cins.idx == f {
                                    cins.idx = t;
                                }
                            }
                            mf.insts.push(cins);
                        }
                        let chi = mf.insts.len() as u32;
                        cidx = mf.blocks.len() as u32;
                        mf.blocks.push(
                            m::MBlock {
                                lo: clo,
                                hi: chi,
                                succ0: m::NONE_BLK,
                                succ1: m::NONE_BLK,
                                lir_blk: wbk.lir_blk,
                                freq: wbk.freq,
                                loop_depth: 0,
                                flags: wbk.flags | m::MBF_AFTER,
                            },
                        );
                        ret_clone[w] = cidx;
                    }
                    if ci == 0 {
                        mf.jtbls.index_mut(q).def_blk = cidx;
                    } else {
                        mf.jt_targets[jt_lo + ci - 1] = cidx;
                    }
                }
            }
            break;
        }
    }
    nv = mf.nvregs as usize;
    nb = mf.blocks.len();
    if nb != orig_nb {
        rebuild_vreg_defs(mf);
    }
    // Verify monotonic partition (`0..first_after` warm, `first_after..nb` after) and no
    // `after -> warm` backedges (cold-exit-only shrink-wrap so `f.leave` cannot clobber
    // CSR-held values live across `after -> warm -> after`). Record warm->after entry targets
    // and whether each `after` block has any `after` predecessor.
    let mut is_entry = Vector::<bool>::new();
    let mut has_after_pred = Vector::<bool>::new();
    fill(&mut is_entry, nb, false);
    fill(&mut has_after_pred, nb, false);
    for b in first_after..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) == 0 {
            return;
        }
        let s0 = mf.blocks[b].succ0;
        let s1 = mf.blocks[b].succ1;
        if s0 != m::NONE_BLK {
            if s0 as usize < first_after {
                return;
            }
            has_after_pred[s0 as usize] = true;
        }
        if s1 != m::NONE_BLK {
            if s1 as usize < first_after {
                return;
            }
            has_after_pred[s1 as usize] = true;
        }
    }
    for b in 0..first_after {
        if mf.blocks[b].loop_depth > 0 {
            return;
        }
        let s0 = mf.blocks[b].succ0;
        let s1 = mf.blocks[b].succ1;
        if s0 != m::NONE_BLK && s0 as usize >= first_after {
            is_entry[s0 as usize] = true;
        }
        if s1 != m::NONE_BLK && s1 as usize >= first_after {
            is_entry[s1 as usize] = true;
        }
    }
    // Map each jump table `q` to the block containing its `MI_JTBL` instruction (NOT `jt.def_blk`,
    // which is the switch's default target block!), and map each block `b` to its `MI_JTBL` index.
    let mut jtbl_blk = Vector::<u32>::new();
    let mut blk_jtbl = Vector::<u32>::new();
    fill(&mut jtbl_blk, mf.jtbls.len(), m::NONE_BLK);
    fill(&mut blk_jtbl, nb, m::NONE_BLK);
    for b in 0..nb {
        let bk = mf.blocks[b];
        let mut bi = bk.hi as usize;
        while bi > bk.lo as usize {
            bi -= 1;
            let ins = mf.insts[bi];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::MI_JTBL && ins.imm_idx as usize < mf.jtbls.len() {
                jtbl_blk[ins.imm_idx as usize] = b as u32;
                blk_jtbl[b] = ins.imm_idx;
            }
            break;
        }
    }
    for q in 0..mf.jtbls.len() {
        let jb = jtbl_blk[q];
        if jb == m::NONE_BLK {
            continue;
        }
        let jt = mf.jtbls[q];
        let in_warm = jb as usize < first_after;
        if jt.def_blk != m::NONE_BLK {
            let d = jt.def_blk as usize;
            if in_warm {
                if d >= first_after {
                    is_entry[d] = true;
                }
            } else if d < first_after {
                return;
            } else {
                has_after_pred[d] = true;
            }
        }
        for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
            let t = mf.jt_targets[k as usize] as usize;
            if in_warm {
                if t >= first_after {
                    is_entry[t] = true;
                }
            } else if t < first_after {
                return;
            } else {
                has_after_pred[t] = true;
            }
        }
    }
    // Collect warm-defined vregs used inside `after` (including loop phis also redefined in `after`).
    let mut def_warm = Vector::<bool>::new();
    let mut def_warm_non0 = Vector::<bool>::new();
    let mut def_after = Vector::<bool>::new();
    let mut use_after = Vector::<bool>::new();
    fill(&mut def_warm, nv, false);
    fill(&mut def_warm_non0, nv, false);
    fill(&mut def_after, nv, false);
    fill(&mut use_after, nv, false);
    for b in 0..nb {
        let is_a = b >= first_after;
        let bk = mf.blocks[b];
        let mut saw_jcc = false;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::MI_JCC && (b != 0 || ins.disp >= 0 && ins.disp as usize >= first_after) {
                saw_jcc = true;
            }
            if is_vreg(ins.dst) {
                let dv = (ins.dst - m::VREG_BASE) as usize;
                if is_a {
                    def_after[dv] = true;
                } else {
                    def_warm[dv] = true;
                    if b != 0 || saw_jcc {
                        def_warm_non0[dv] = true;
                    }
                }
            }
            if is_a {
                if is_vreg(ins.src0) {
                    use_after[(ins.src0 - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.src1) {
                    use_after[(ins.src1 - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.base) {
                    use_after[(ins.base - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.idx) {
                    use_after[(ins.idx - m::VREG_BASE) as usize] = true;
                }
            }
        }
    }
    let mut warm_has_jtbl = false;
    for q in 0..mf.jtbls.len() {
        let jb = jtbl_blk[q];
        if jb != m::NONE_BLK && jb as usize < first_after {
            warm_has_jtbl = true;
            break;
        }
    }
    let gp_cap: usize = if cfg.win {
        if nb >= 20 {
            7usize
        } else {
            5usize
        }
    } else if nb >= 20 {
        12usize
    } else {
        9usize
    };
    let fp_cap: usize = if cfg.win {
        4usize
    } else {
        12usize
    };
    let mut n_gp: usize = 0;
    let mut n_fp: usize = 0;
    let mut split_id = Vector::<u8>::new();
    fill(&mut split_id, nv, 255u8);
    let mut split_vregs = Vector::<u32>::new();
    for v in 0..nv {
        if def_warm[v] && (!def_after[v] || !warm_has_jtbl && !def_warm_non0[v]) && use_after[v] && !mf.vreg_remat[v] {
            if split_vregs.len() >= 32 {
                return;
            }
            split_id[v] = split_vregs.len() as u8;
            split_vregs.push(v as u32);
            if mf.vreg_fp[v] {
                n_fp += 1;
            } else {
                n_gp += 1;
            }
        }
    }
    if n_gp > gp_cap || n_fp > fp_cap {
        return;
    }
    // Check peak simultaneous live non-remat vregs across `0..first_after` so forbidding CSRs
    // in the warm region (`vreg_no_csr`) never forces warm-region stack spills.
    let warm_end = mf.blocks[first_after - 1].hi as usize;
    let mut w_lo = Vector::<u32>::new();
    let mut w_hi = Vector::<u32>::new();
    fill(&mut w_lo, nv, m::NO_REG);
    fill(&mut w_hi, nv, 0);
    for b in 0..first_after {
        let bk = mf.blocks[b];
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            let ops: [u32; 5] = [ins.dst, ins.src0, ins.src1, ins.base, ins.idx];
            for k in 0..5usize {
                let r = ops[k];
                if is_vreg(r) {
                    let v = (r - m::VREG_BASE) as usize;
                    if w_lo[v] == m::NO_REG {
                        w_lo[v] = i as u32;
                    }
                    w_hi[v] = i as u32;
                }
            }
        }
    }
    let mut d_gp = Vector::<i32>::new();
    let mut d_fp = Vector::<i32>::new();
    fill(&mut d_gp, warm_end + 2, 0);
    fill(&mut d_fp, warm_end + 2, 0);
    for v in 0..nv {
        if w_lo[v] == m::NO_REG || mf.vreg_remat[v] {
            continue;
        }
        let lo = w_lo[v] as usize;
        let hi = if use_after[v] {
            warm_end
        } else {
            w_hi[v] as usize + 1
        };
        if mf.vreg_fp[v] {
            d_fp[lo] += 1;
            d_fp[hi] -= 1;
        } else {
            d_gp[lo] += 1;
            d_gp[hi] -= 1;
        }
    }
    let max_warm_gp: i32 = if cfg.win {
        if nb >= 20 {
            7
        } else {
            6
        }
    } else if nb >= 20 {
        12
    } else {
        9
    };
    let max_warm_fp: i32 = if cfg.win {
        5
    } else {
        14
    };
    let mut cur_gp: i32 = 0;
    let mut cur_fp: i32 = 0;
    let gp_cal: u64 = if cfg.win {
        0x0F07u64
    } else {
        0x0FC7u64
    };
    let fp_cal: u64 = if cfg.win {
        0x003F0000u64
    } else {
        0xFFFF0000u64
    };
    for i in 0..warm_end + 1 {
        cur_gp += d_gp[i];
        cur_fp += d_fp[i];
        let mut clob_gp: i32 = 0;
        let mut clob_fp: i32 = 0;
        if i < warm_end {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) == 0 {
                let mut cm: u64 = 0;
                if ins.op == m::MI_SIMD && ins.imm_idx as usize < mf.simds.len() {
                    cm = mf.simds[ins.imm_idx as usize].clob;
                } else if ins.op == m::MI_ASM && ins.imm_idx as usize < mf.asms.len() {
                    let ma = &mf.asms[ins.imm_idx as usize];
                    cm = ma.out_mask | ma.clob_mask;
                } else if ins.op == m::MI_IDIV {
                    cm = 1u64 << x::RAX as u64 | 1u64 << x::RDX as u64;
                } else if ins.op == m::MI_FP_CVT && (ins.sub == m::CVT_F2SI || ins.sub == m::CVT_F2UI) && ins.disp != 0 {
                    cm = 1u64 << x::R11 as u64;
                }
                if cm != 0 {
                    clob_gp = (cm & gp_cal).count_ones() as i32;
                    clob_fp = (cm & fp_cal).count_ones() as i32;
                }
            }
        }
        if cur_gp + clob_gp > max_warm_gp || cur_fp + clob_fp > max_warm_fp {
            return;
        }
    }
    if n_gp + n_fp == 0 {
        mf.shrink_split = true;
        return;
    }
    // Compute exact per-block live-in bitmask of split vregs across `after` blocks so each
    // `warm -> after` entry copies ONLY the split vregs genuinely live-in at that entry.
    let mut use_m = Vector::<u32>::new();
    let mut def_all = Vector::<u32>::new();
    let mut def_pre_jcc = Vector::<u32>::new();
    let mut jcc_tgt = Vector::<u32>::new();
    let mut in_mask = Vector::<u32>::new();
    fill(&mut use_m, nb, 0u32);
    fill(&mut def_all, nb, 0u32);
    fill(&mut def_pre_jcc, nb, 0u32);
    fill(&mut jcc_tgt, nb, m::NONE_BLK);
    fill(&mut in_mask, nb, 0u32);
    for b in first_after..nb {
        let bk = mf.blocks[b];
        let mut um: u32 = 0;
        let mut dm: u32 = 0;
        let mut dpre: u32 = 0;
        let mut jt: u32 = m::NONE_BLK;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
            for k in 0..4usize {
                if is_vreg(rds[k]) {
                    let sid = split_id[(rds[k] - m::VREG_BASE) as usize];
                    if sid != 255u8 && (dm & 1u32 << sid) == 0 {
                        um |= 1u32 << sid;
                    }
                }
            }
            if ins.op == m::MI_JCC && jt == m::NONE_BLK {
                jt = ins.disp as u32;
                dpre = dm;
            }
            if is_vreg(ins.dst) {
                let sid = split_id[(ins.dst - m::VREG_BASE) as usize];
                if sid != 255u8 {
                    dm |= 1u32 << sid;
                }
            }
        }
        if jt == m::NONE_BLK {
            dpre = dm;
        }
        use_m[b] = um;
        def_all[b] = dm;
        def_pre_jcc[b] = dpre;
        jcc_tgt[b] = jt;
        in_mask[b] = um;
    }
    for _iter in 0..nb + 1 {
        let mut chg = false;
        let mut b = nb;
        while b > first_after {
            b -= 1;
            let s0 = mf.blocks[b].succ0;
            let s1 = mf.blocks[b].succ1;
            let mut out_live: u32 = 0;
            if s0 != m::NONE_BLK && s0 as usize >= first_after {
                let kill = if s0 == jcc_tgt[b] {
                    def_pre_jcc[b]
                } else {
                    def_all[b]
                };
                out_live |= in_mask[s0 as usize] & ~kill;
            }
            if s1 != m::NONE_BLK && s1 as usize >= first_after {
                let kill = if s1 == jcc_tgt[b] {
                    def_pre_jcc[b]
                } else {
                    def_all[b]
                };
                out_live |= in_mask[s1 as usize] & ~kill;
            }
            if blk_jtbl[b] != m::NONE_BLK {
                let jt = mf.jtbls[blk_jtbl[b] as usize];
                let mut jt_live: u32 = 0;
                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize >= first_after {
                    jt_live |= in_mask[jt.def_blk as usize];
                }
                for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
                    let t = mf.jt_targets[k as usize] as usize;
                    if t >= first_after {
                        jt_live |= in_mask[t];
                    }
                }
                out_live |= jt_live & ~def_all[b];
            }
            let ni_m = use_m[b] | out_live;
            if ni_m != in_mask[b] {
                in_mask[b] = ni_m;
                chg = true;
            }
        }
        if !chg {
            break;
        }
    }
    let mut place_mask = Vector::<u32>::new();
    fill(&mut place_mask, nb, 0u32);
    let mut n_place: usize = 0;
    let mut pre_of = Vector::<u32>::new();
    fill(&mut pre_of, nb, m::NONE_BLK);
    let mut need_pre = false;
    for b in first_after..nb {
        if is_entry[b] && in_mask[b] != 0 {
            if has_after_pred[b] {
                need_pre = true;
            } else {
                place_mask[b] = in_mask[b];
            }
            n_place += 1;
        }
    }
    if n_place == 0 {
        return;
    }
    let mut wb_jmp = Vector::<u32>::new();
    fill(&mut wb_jmp, first_after, m::NONE_BLK);
    if need_pre {
        // Insert an `after` preheader block for any warm-entered `after` block that also has
        // an `after` predecessor (e.g. a loop header) so boundary copies run only on entry.
        for b in first_after..nb {
            if is_entry[b] && in_mask[b] != 0 && has_after_pred[b] {
                let p_lo = mf.insts.len() as u32;
                let mut jmp = m::minit(m::MI_JMP, 0);
                jmp.disp = b as i32;
                mf.insts.push(jmp);
                let p_hi = mf.insts.len() as u32;
                let pidx = mf.blocks.len() as u32;
                mf.blocks.push(
                    m::MBlock {
                        lo: p_lo,
                        hi: p_hi,
                        succ0: b as u32,
                        succ1: m::NONE_BLK,
                        lir_blk: mf.blocks[b].lir_blk,
                        freq: mf.blocks[b].freq,
                        loop_depth: 0,
                        flags: m::MBF_AFTER,
                    },
                );
                place_mask.push(in_mask[b]);
                pre_of[b] = pidx;
            }
        }
        for wb in 0..first_after {
            let s0 = mf.blocks[wb].succ0;
            let s1 = mf.blocks[wb].succ1;
            if s0 != m::NONE_BLK && s0 as usize < pre_of.len() && pre_of[s0 as usize] != m::NONE_BLK {
                let np = pre_of[s0 as usize];
                mf.blocks.index_mut(wb).succ0 = np;
                let blo = mf.blocks[wb].lo as usize;
                let bhi = mf.blocks[wb].hi as usize;
                let mut patched = false;
                for bi in blo..bhi {
                    let bins = mf.insts[bi];
                    if (bins.fl & m::MIF_DEAD) == 0 && (bins.op == m::MI_JMP || bins.op == m::MI_JCC) && bins.disp == s0 as i32 {
                        mf.insts.index_mut(bi).disp = np as i32;
                        patched = true;
                    }
                }
                if !patched && wb + 1 == s0 as usize {
                    wb_jmp[wb] = np;
                }
            }
            if s1 != m::NONE_BLK && s1 as usize < pre_of.len() && pre_of[s1 as usize] != m::NONE_BLK {
                let np = pre_of[s1 as usize];
                mf.blocks.index_mut(wb).succ1 = np;
                let blo = mf.blocks[wb].lo as usize;
                let bhi = mf.blocks[wb].hi as usize;
                let mut patched = false;
                for bi in blo..bhi {
                    let bins = mf.insts[bi];
                    if (bins.fl & m::MIF_DEAD) == 0 && (bins.op == m::MI_JMP || bins.op == m::MI_JCC) && bins.disp == s1 as i32 {
                        mf.insts.index_mut(bi).disp = np as i32;
                        patched = true;
                    }
                }
                if !patched && wb + 1 == s1 as usize {
                    wb_jmp[wb] = np;
                }
            }
        }
        for q in 0..mf.jtbls.len() {
            let jb = jtbl_blk[q];
            if jb != m::NONE_BLK && jb as usize < first_after {
                let jt = mf.jtbls[q];
                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < pre_of.len() && pre_of[jt.def_blk as usize] != m::NONE_BLK {
                    mf.jtbls.index_mut(q).def_blk = pre_of[jt.def_blk as usize];
                }
                for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
                    let t = mf.jt_targets[k as usize] as usize;
                    if t < pre_of.len() && pre_of[t] != m::NONE_BLK {
                        mf.jt_targets[k as usize] = pre_of[t];
                    }
                }
            }
        }
        nb = mf.blocks.len();
    }
    let mut split_map = Vector::<u32>::new();
    fill(&mut split_map, nv, m::NO_REG);
    let mut splits = Vector::<(u32, u32)>::new();
    for s in 0..split_vregs.len() {
        let v = split_vregs[s] as usize;
        let vsz = if v < mf.vreg_vec_sz.len() {
            mf.vreg_vec_sz[v]
        } else {
            0u8
        };
        let vc = if vsz > 0 {
            mf.new_vec_vreg(vsz)
        } else {
            mf.new_vreg(mf.vreg_fp[v])
        };
        split_map[v] = vc;
        splits.push((m::VREG_BASE + v as u32, vc));
    }
    // Rebuild `mf.insts` inserting non-coalescable boundary copies at every `place_mask` entry
    // and rewriting all `after` uses and defs to the cold clones so `warm` stays CSR-free.
    let mut new_insts = Vector::<m::MInst>::with_capacity(mf.insts.len() + splits.len() * n_place);
    for b in 0..nb {
        let bk = mf.blocks[b];
        let new_lo = new_insts.len() as u32;
        if place_mask[b] != 0 {
            let pm = place_mask[b];
            let line0 = if bk.lo < bk.hi {
                mf.insts[bk.lo as usize].line_idx
            } else {
                0u16
            };
            for s in 0..splits.len() {
                if (pm & 1u32 << s as u32) == 0 {
                    continue;
                }
                let (vw, vc) = splits[s];
                let vi = (vw - m::VREG_BASE) as usize;
                let fp = mf.vreg_fp[vi];
                let csz: u8 = if !fp {
                    8u8
                } else if vi < mf.vreg_vec_sz.len() && mf.vreg_vec_sz[vi] > 16 {
                    mf.vreg_vec_sz[vi]
                } else {
                    16u8
                };
                let mut cp = m::minit(m::MI_COPY, csz);
                cp.dst = vc;
                cp.src0 = vw;
                cp.line_idx = line0;
                cp.fl = if fp {
                    m::MIF_FP
                } else {
                    0u16
                } | m::MIF_NO_COALESCE;
                new_insts.push(cp);
            }
        }
        let is_a = b >= first_after;
        for i in bk.lo as usize..bk.hi as usize {
            let mut ins = mf.insts[i];
            if is_a && (ins.fl & m::MIF_DEAD) == 0 {
                if is_vreg(ins.dst) && (ins.dst - m::VREG_BASE) as usize < nv && split_map[(ins.dst - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.dst = split_map[(ins.dst - m::VREG_BASE) as usize];
                }
                if is_vreg(ins.src0) && (ins.src0 - m::VREG_BASE) as usize < nv && split_map[(ins.src0 - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.src0 = split_map[(ins.src0 - m::VREG_BASE) as usize];
                }
                if is_vreg(ins.src1) && (ins.src1 - m::VREG_BASE) as usize < nv && split_map[(ins.src1 - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.src1 = split_map[(ins.src1 - m::VREG_BASE) as usize];
                }
                if is_vreg(ins.base) && (ins.base - m::VREG_BASE) as usize < nv && split_map[(ins.base - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.base = split_map[(ins.base - m::VREG_BASE) as usize];
                }
                if is_vreg(ins.idx) && (ins.idx - m::VREG_BASE) as usize < nv && split_map[(ins.idx - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.idx = split_map[(ins.idx - m::VREG_BASE) as usize];
                }
            }
            new_insts.push(ins);
        }
        if b < first_after && wb_jmp[b] != m::NONE_BLK {
            let mut jmp = m::minit(m::MI_JMP, 0);
            jmp.disp = wb_jmp[b] as i32;
            new_insts.push(jmp);
        }
        let new_hi = new_insts.len() as u32;
        mf.blocks.index_mut(b).lo = new_lo;
        mf.blocks.index_mut(b).hi = new_hi;
    }
    mf.insts = new_insts;
    mf.shrink_split = true;
    rebuild_vreg_defs(mf);
}

// Propagate single-definition full-width SSA `MI_COPY` aliases (`dst = copy.64 src`, not
// `MIF_NO_COALESCE`) across the function before CSE/LICM/RA so no-op `O_ZEXT` (`already_zext`),
// `O_TRUNC` (`i8`/`i16`), `O_PTRTOINT`, and `O_INTTOPTR` never burn duplicate vregs or `mov`s.
fn pre_ra_copy_prop(mf: &mut m::MirFn) {
    let nv = mf.nvregs as usize;
    let ni = mf.insts.len();
    if nv == 0 || ni == 0 {
        return;
    }
    let mut def_cnt = Vector::<u32>::new();
    let mut def_idx = Vector::<u32>::new();
    let mut use_blk = Vector::<u32>::new();
    let mut first_use = Vector::<u32>::new();
    let mut last_use = Vector::<u32>::new();
    let mut copy_used = Vector::<bool>::new();
    fill(&mut def_cnt, nv, 0);
    fill(&mut def_idx, nv, m::NO_REG);
    fill(&mut use_blk, nv, m::NONE_BLK);
    fill(&mut first_use, nv, m::NO_REG);
    fill(&mut last_use, nv, 0);
    fill(&mut copy_used, nv, false);
    let multi_blk: u32 = m::NONE_BLK - 1;
    for b in 0..mf.blocks.len() {
        let bk = mf.blocks[b];
        let bu = b as u32;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if is_vreg(ins.dst) {
                let v = (ins.dst - m::VREG_BASE) as usize;
                def_cnt[v] += 1;
                def_idx[v] = i as u32;
            }
            if ins.op == m::MI_COPY && is_vreg(ins.src0) {
                copy_used[(ins.src0 - m::VREG_BASE) as usize] = true;
            }
            let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
            for k in 0..4usize {
                let r = rds[k];
                if !is_vreg(r) {
                    continue;
                }
                let v = (r - m::VREG_BASE) as usize;
                if use_blk[v] == m::NONE_BLK {
                    use_blk[v] = bu;
                    first_use[v] = i as u32;
                } else if use_blk[v] != bu {
                    use_blk[v] = multi_blk;
                }
                last_use[v] = i as u32;
            }
        }
    }
    let mut alias = Vector::<u32>::new();
    fill(&mut alias, nv, m::NO_REG);
    let mut any = false;
    for b in 0..mf.blocks.len() {
        let bk = mf.blocks[b];
        let bu = b as u32;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 || ins.op != m::MI_COPY || (ins.fl & m::MIF_NO_COALESCE) != 0 {
                continue;
            }
            if !is_vreg(ins.dst) || !is_vreg(ins.src0) || ins.dst == ins.src0 {
                continue;
            }
            let vd = (ins.dst - m::VREG_BASE) as usize;
            let vs = (ins.src0 - m::VREG_BASE) as usize;
            if def_cnt[vd] != 1 || mf.vreg_fp[vd] != mf.vreg_fp[vs] {
                continue;
            }
            if def_cnt[vs] == 1 {
                // Only propagate full-width GP copies (`sz == 8`), FP copies, or `sz == 4` GP copies
                // whose source was already zero-extended to 64 bits by a 32-bit GP defining instruction.
                if !mf.vreg_fp[vd] && ins.sz != 8 {
                    if ins.sz != 4 || def_idx[vs] == m::NO_REG {
                        continue;
                    }
                    let di = mf.insts[def_idx[vs] as usize];
                    let zext32_def = di.sz == 4 && (di.op == m::MI_MOVI || di.op == m::MI_LOAD || di.op == m::MI_ALU_RR || di.op == m::MI_ALU_RI || di.op == m::MI_ALU_RM || di.op == m::MI_SHIFT_RI || di.op == m::MI_SHIFT_CL || di.op == m::MI_SHX || di.op == m::MI_IMUL_RR || di.op == m::MI_IMUL_RRI || di.op == m::MI_IMUL_RM || di.op == m::MI_UNARY || di.op == m::MI_BIT || di.op == m::MI_CMOV_RR || di.op == m::MI_CMOV_RM || di.op == m::MI_LEA || di.op == m::MI_MOVZX || di.op == m::MI_MOVZX_M || di.op == m::MI_MOVSX || di.op == m::MI_MOVSX_M) || di.op == m::MI_SETCC;
                    if !zext32_def {
                        continue;
                    }
                }
            } else if def_cnt[vs] > 1 {
                // Multi-def (PHI) source: safe to alias within the same block when every read of `vd`
                // stays in block `b` after `i`, `vd` is not copied further (no cross-block chain), and
                // `vs` is never overwritten before `last_use[vd]`.
                if copy_used[vd] || !mf.vreg_fp[vd] && ins.sz != 8 {
                    continue;
                }
                if use_blk[vd] != bu || first_use[vd] <= i as u32 {
                    continue;
                }
                let mut clob = false;
                for k in i + 1..last_use[vd] as usize {
                    let ki = mf.insts[k];
                    if (ki.fl & m::MIF_DEAD) == 0 && (ki.dst == ins.src0 || ki.op == m::MI_ASM) {
                        clob = true;
                        break;
                    }
                }
                if clob {
                    continue;
                }
            } else {
                continue;
            }
            alias[vd] = ins.src0;
            mf.insts.index_mut(i).fl |= m::MIF_DEAD;
            any = true;
        }
    }
    if !any {
        return;
    }
    // Flatten alias chains (bounded to prevent any degenerate cycle).
    for v in 0..nv {
        if alias[v] == m::NO_REG {
            continue;
        }
        let mut cur = alias[v];
        for _ in 0..16 {
            if !is_vreg(cur) {
                break;
            }
            let nxt = alias[(cur - m::VREG_BASE) as usize];
            if nxt == m::NO_REG || nxt == m::VREG_BASE + v as u32 {
                break;
            }
            cur = nxt;
        }
        alias[v] = cur;
    }
    for i in 0..ni {
        let mut ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        let mut chg = false;
        if is_vreg(ins.src0) && alias[(ins.src0 - m::VREG_BASE) as usize] != m::NO_REG {
            ins.src0 = alias[(ins.src0 - m::VREG_BASE) as usize];
            chg = true;
        }
        if is_vreg(ins.src1) && alias[(ins.src1 - m::VREG_BASE) as usize] != m::NO_REG {
            ins.src1 = alias[(ins.src1 - m::VREG_BASE) as usize];
            chg = true;
        }
        if is_vreg(ins.base) && alias[(ins.base - m::VREG_BASE) as usize] != m::NO_REG {
            ins.base = alias[(ins.base - m::VREG_BASE) as usize];
            chg = true;
        }
        if is_vreg(ins.idx) && alias[(ins.idx - m::VREG_BASE) as usize] != m::NO_REG {
            ins.idx = alias[(ins.idx - m::VREG_BASE) as usize];
            chg = true;
        }
        if chg {
            mf.insts[i] = ins;
        }
    }
    rebuild_vreg_defs(mf);
}

// For commutative two-address ops (`ADD`/`AND`/`OR`/`XOR`/`IMUL`/commutative FP), if `src0`
// stays live past `i` while `src1` is a single-block value whose last use is `i`, swap `src0`
// and `src1` so `greedy_ra` coalesces `dst` with the dying operand instead of emitting a copy.
fn pre_ra_commute_swap(mf: &mut m::MirFn) {
    let nv = mf.nvregs as usize;
    let nb = mf.blocks.len();
    if nv == 0 || nb == 0 {
        return;
    }
    let mut use_blk = Vector::<u32>::new();
    let mut last_use = Vector::<u32>::new();
    let mut multi_blk = Vector::<bool>::new();
    let mut use_multi_blk = Vector::<bool>::new();
    let mut blk_redef = Vector::<u32>::new();
    fill(&mut use_blk, nv, m::NONE_BLK);
    fill(&mut last_use, nv, 0);
    fill(&mut multi_blk, nv, false);
    fill(&mut use_multi_blk, nv, false);
    fill(&mut blk_redef, nv, 0);
    for b in 0..nb {
        let bk = mf.blocks[b];
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
            for k in 0..4usize {
                let r = rds[k];
                if is_vreg(r) {
                    let v = (r - m::VREG_BASE) as usize;
                    if use_blk[v] == m::NONE_BLK {
                        use_blk[v] = b as u32;
                    } else if use_blk[v] != b as u32 {
                        multi_blk[v] = true;
                        use_multi_blk[v] = true;
                    }
                    if i as u32 > last_use[v] {
                        last_use[v] = i as u32;
                    }
                }
            }
            // A def in a different block from a use (or a multi-def / loop-carried value) also
            // marks `multi_blk` so we never treat a loop-carried vreg as dying at its last use.
            if is_vreg(ins.dst) {
                let v = (ins.dst - m::VREG_BASE) as usize;
                if use_blk[v] != m::NONE_BLK && use_blk[v] != b as u32 {
                    multi_blk[v] = true;
                }
            }
        }
    }
    // Also mark any vreg defined in a block that differs from its use block as `multi_blk`.
    let mut def_blk = Vector::<u32>::new();
    let mut def_cnt = Vector::<u8>::new();
    fill(&mut def_blk, nv, m::NONE_BLK);
    fill(&mut def_cnt, nv, 0);
    for b in 0..nb {
        let bk = mf.blocks[b];
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 || !is_vreg(ins.dst) {
                continue;
            }
            let v = (ins.dst - m::VREG_BASE) as usize;
            if def_blk[v] == m::NONE_BLK {
                def_blk[v] = b as u32;
            } else {
                multi_blk[v] = true;
            }
            if def_cnt[v] < 2 {
                def_cnt[v] += 1;
            }
            if ins.op == m::MI_COPY && is_vreg(ins.src0) && (ins.fl & m::MIF_NO_COALESCE) == 0 && use_blk[v] == b as u32 {
                blk_redef[v] = i as u32 + 1;
            }
        }
    }
    for b in 0..nb {
        let bk = mf.blocks[b];
        for i in bk.lo as usize..bk.hi as usize {
            let mut ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 || (ins.fl & m::MIF_TIED) == 0 || !is_vreg(ins.src0) || !is_vreg(ins.src1) || ins.src0 == ins.src1 {
                continue;
            }
            let comm = ins.op == m::MI_ALU_RR && is_comm_alu_sub(ins.sub) || ins.op == m::MI_IMUL_RR || ins.op == m::MI_FP_ALU_RR && (ins.sub == m::FP_ADD || ins.sub == m::FP_MUL || ins.sub == m::FP_PAND || ins.sub == m::FP_POR || ins.sub == m::FP_PXOR || ins.sub == m::FP_PADDB || ins.sub == m::FP_PADDW || ins.sub == m::FP_PADDD || ins.sub == m::FP_PADDQ);
            if !comm {
                continue;
            }
            let v0 = (ins.src0 - m::VREG_BASE) as usize;
            let v1 = (ins.src1 - m::VREG_BASE) as usize;
            let v0_phi_dies = !use_multi_blk[v0] && use_blk[v0] == b as u32 && last_use[v0] == i as u32 && (blk_redef[v0] > i as u32 + 1 || def_cnt[v0] >= 2);
            let v1_phi_dies = !use_multi_blk[v1] && use_blk[v1] == b as u32 && last_use[v1] == i as u32 && (blk_redef[v1] > i as u32 + 1 || def_cnt[v1] >= 2);
            let v0_dies = v0_phi_dies || !multi_blk[v0] && def_blk[v0] == b as u32 && use_blk[v0] == b as u32 && last_use[v0] == i as u32;
            let v1_dies = v1_phi_dies || !multi_blk[v1] && def_blk[v1] == b as u32 && use_blk[v1] == b as u32 && last_use[v1] == i as u32;
            if !v0_dies && v1_dies || !v0_phi_dies && v1_phi_dies {
                let tmp = ins.src0;
                ins.src0 = ins.src1;
                ins.src1 = tmp;
                mf.insts[i] = ins;
            }
        }
    }
}

/// When single-def `v2 = MI_MOVZX(sub, v1)` dominates every remaining use of single-def `v1`
/// (in entry block 0 or in the same block after `v2`) and every remaining use of `v1` reads only
/// the low `<= sub` bytes, redirect all remaining uses of `v1` to `v2`. This kills `v1` right at
/// `v2` (strictly reducing live-range overlap without ever extending live count).
@noinline
fn pre_ra_kill_narrow_alias(mf: &mut m::MirFn) {
    let nv = mf.nvregs as usize;
    let nb = mf.blocks.len();
    if nv == 0 || nb == 0 {
        return;
    }
    let mut def_cnt = Vector::<u32>::new();
    let mut def_blk = Vector::<u32>::new();
    let mut def_idx = Vector::<u32>::new();
    let mut alias_v = Vector::<u32>::new(); // v1 -> v2 (vreg id, NONE if none)
    let mut alias_i = Vector::<u32>::new(); // v1 -> inst idx of MI_MOVZX
    let mut alias_b = Vector::<u32>::new(); // v1 -> block idx of MI_MOVZX
    let mut alias_sub = Vector::<u8>::new(); // v1 -> sub (1/2/4)
    fill(&mut def_cnt, nv, 0u32);
    fill(&mut def_blk, nv, NONE);
    fill(&mut def_idx, nv, NONE);
    fill(&mut alias_v, nv, NONE);
    fill(&mut alias_i, nv, NONE);
    fill(&mut alias_b, nv, NONE);
    fill(&mut alias_sub, nv, 0u8);
    let mut any_cand = false;
    for b in 0..nb {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        for i in lo..hi {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if is_vreg(ins.dst) {
                let dv = (ins.dst - m::VREG_BASE) as usize;
                if dv < nv {
                    def_cnt[dv] += 1;
                    def_blk[dv] = b as u32;
                    def_idx[dv] = i as u32;
                }
            }
            if ins.op == m::MI_MOVZX && (ins.sub == 1 || ins.sub == 2 || ins.sub == 4) && is_vreg(ins.dst) && is_vreg(
                ins.src0,
            ) && ins.dst != ins.src0 {
                let s = (ins.src0 - m::VREG_BASE) as usize;
                let d = (ins.dst - m::VREG_BASE) as usize;
                if s < nv && d < nv && !mf.vreg_fp[s] && !mf.vreg_fp[d] && alias_v[s] == NONE {
                    alias_v[s] = d as u32;
                    alias_i[s] = i as u32;
                    alias_b[s] = b as u32;
                    alias_sub[s] = ins.sub;
                    any_cand = true;
                }
            }
        }
    }
    if !any_cand {
        return;
    }
    // Validate each candidate `v1 -> v2`: both single-def, every other use of `v1` is dominated
    // by `alias_i[v1]` (`alias_b == 0`, same block `> alias_i`, or `def_blk[v1] == alias_b[v1]`
    // with no intervening branch so `alias_i` dominates every use outside `alias_b`), and reads
    // only low `<= sub` bytes (including `OR`/`AND`/`XOR`/`ADD`/`SUB` whose single-def result is
    // only read at `<= sub` bytes within the same block).
    let mut ok = Vector::<bool>::new();
    let mut dom_out = Vector::<bool>::new();
    let mut need_hoist = Vector::<bool>::new();
    let mut is_alias_dst = Vector::<bool>::new();
    let mut other_uses = Vector::<u32>::new();
    fill(&mut ok, nv, false);
    fill(&mut dom_out, nv, false);
    fill(&mut need_hoist, nv, false);
    fill(&mut is_alias_dst, nv, false);
    fill(&mut other_uses, nv, 0u32);
    for s in 0..nv {
        let d = alias_v[s];
        if d != NONE && d as usize < nv {
            is_alias_dst[d as usize] = true;
        }
    }
    for s in 0..nv {
        let d = alias_v[s];
        if d != NONE && def_cnt[s] == 1 && def_cnt[d as usize] == 1 {
            let def_ins = mf.insts[def_idx[s] as usize];
            let hoistable_def = !is_alias_dst[s] && def_ins.op != m::MI_JMP && def_ins.op != m::MI_JCC && def_ins.op != m::MI_JTBL && def_ins.op != m::MI_RET && def_ins.op != m::MI_TRAP && def_ins.op != m::MI_TAILCALL && def_ins.op != m::MI_CALL && def_ins.op != m::MI_ASM;
            if def_blk[s] == alias_b[s] && def_idx[s] < alias_i[s] || def_blk[s] == 0 && alias_b[s] != 0 || hoistable_def {
                ok[s] = true;
                if alias_b[s] == 0 {
                    dom_out[s] = true;
                } else if def_blk[s] == alias_b[s] && def_idx[s] < alias_i[s] {
                    let mut no_br = true;
                    for q in def_idx[s] as usize + 1..alias_i[s] as usize {
                        let qins = mf.insts[q];
                        if (qins.fl & m::MIF_DEAD) != 0 {
                            continue;
                        }
                        if qins.op == m::MI_JCC || qins.op == m::MI_JMP || qins.op == m::MI_JTBL || qins.op == m::MI_RET || qins.op == m::MI_TRAP || qins.op == m::MI_TAILCALL {
                            no_br = false;
                            break;
                        }
                    }
                    dom_out[s] = no_br;
                }
            }
        }
    }
    // Precompute whether each `MI_ALU_RI`/`MI_ALU_RR` instruction has any flag consumer before the
    // next flag writer in its block, plus whether EFLAGS are live immediately before each inst
    // (used when cloning a single wide `MI_SHIFT_RI` right before its lone wide use).
    let ni = mf.insts.len();
    let mut alu_flags_used = Vector::<bool>::new();
    let mut fl_live_before = Vector::<bool>::new();
    fill(&mut alu_flags_used, ni, false);
    fill(&mut fl_live_before, ni, false);
    for b in 0..nb {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        let mut fl_live = false;
        let mut i = hi;
        while i > lo {
            i -= 1;
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if (ins.op == m::MI_ALU_RI || ins.op == m::MI_ALU_RR) && fl_live {
                alu_flags_used[i] = true;
            }
            let r_fl = (ins.fl & m::MIF_RFLAGS) != 0 || ins.op == m::MI_JCC || ins.op == m::MI_SETCC || ins.op == m::MI_CMOV_RR || ins.op == m::MI_CMOV_RM || (ins.op == m::MI_ALU_RR || ins.op == m::MI_ALU_RI || ins.op == m::MI_ALU_RM) && (ins.sub == x::ADC as u8 || ins.sub == x::SBB as u8) || ins.op == m::MI_ASM;
            let w_fl = (ins.fl & m::MIF_WFLAGS) != 0 || ins.op == m::MI_CMP_RI || ins.op == m::MI_CMP_RR || ins.op == m::MI_CMP_RM || ins.op == m::MI_TEST_RI || ins.op == m::MI_TEST_RR || ins.op == m::MI_TEST_RM || ins.op == m::MI_ALU_RI || ins.op == m::MI_ALU_RR || ins.op == m::MI_ALU_RM || ins.op == m::MI_SHIFT_RI || ins.op == m::MI_SHIFT_CL || ins.op == m::MI_BT_RI || ins.op == m::MI_BT_RR || ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL || ins.op == m::MI_ASM;
            if w_fl {
                fl_live = false;
            }
            if r_fl {
                fl_live = true;
            }
            fl_live_before[i] = fl_live;
        }
    }
    // Bounded backward fixed-point for max observed read byte width per vreg (propagating through
    // `MI_COPY` — including multi-def phi copies — and flag-dead `OR/AND/XOR/ADD/SUB`).
    let mut max_rd_sz = Vector::<u8>::new();
    fill(&mut max_rd_sz, nv, 0u8);
    let mut converged = false;
    for _iter in 0..8usize {
        let mut chg = false;
        for b in 0..nb {
            let lo = mf.blocks[b].lo as usize;
            let hi = mf.blocks[b].hi as usize;
            for i in lo..hi {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if is_vreg(ins.base) {
                    let v = (ins.base - m::VREG_BASE) as usize;
                    if v < nv && max_rd_sz[v] < 8u8 {
                        max_rd_sz[v] = 8u8;
                        chg = true;
                    }
                }
                if is_vreg(ins.idx) {
                    let v = (ins.idx - m::VREG_BASE) as usize;
                    if v < nv && max_rd_sz[v] < 8u8 {
                        max_rd_sz[v] = 8u8;
                        chg = true;
                    }
                }
                let ops: [u32; 2] = [ins.src0, ins.src1];
                for oi in 0..2usize {
                    let r = ops[oi];
                    if !is_vreg(r) {
                        continue;
                    }
                    let v = (r - m::VREG_BASE) as usize;
                    if v >= nv {
                        continue;
                    }
                    let rsz: u8 = if (ins.op == m::MI_CMP_RI || ins.op == m::MI_CMP_RR || ins.op == m::MI_CMP_RM || ins.op == m::MI_TEST_RI || ins.op == m::MI_TEST_RR || ins.op == m::MI_TEST_RM) && ins.sz >= 1 {
                        if ins.op == m::MI_TEST_RI && ins.imm_idx as usize < mf.imm_pool.len() {
                            let iv = mf.imm_pool[ins.imm_idx as usize];
                            if iv >= 0 && iv <= 0xFF {
                                1u8
                            } else if iv >= 0 && iv <= 0xFFFF {
                                2u8
                            } else {
                                ins.sz
                            }
                        } else {
                            ins.sz
                        }
                    } else if ins.op == m::MI_ALU_RI && ins.sub == x::AND as u8 && ins.imm_idx as usize < mf.imm_pool.len() && mf.imm_pool[ins.imm_idx as usize] >= 0 && mf.imm_pool[ins.imm_idx as usize] <= 0xFF {
                        1u8
                    } else if ins.op == m::MI_ALU_RI && ins.sub == x::AND as u8 && ins.imm_idx as usize < mf.imm_pool.len() && mf.imm_pool[ins.imm_idx as usize] >= 0 && mf.imm_pool[ins.imm_idx as usize] <= 0xFFFF {
                        2u8
                    } else if ins.op == m::MI_STORE && oi == 0 && ins.sz >= 1 {
                        ins.sz
                    } else if (ins.op == m::MI_MOVZX || ins.op == m::MI_MOVSX) && oi == 0 && ins.sub >= 1 {
                        ins.sub
                    } else if ins.op == m::MI_COPY && oi == 0 {
                        if is_vreg(ins.dst) {
                            let dv = (ins.dst - m::VREG_BASE) as usize;
                            if dv < nv {
                                let dsz = max_rd_sz[dv];
                                if ins.sz >= 1 && ins.sz < dsz {
                                    ins.sz
                                } else {
                                    dsz
                                }
                            } else {
                                8u8
                            }
                        } else if ins.sz >= 1 {
                            ins.sz
                        } else {
                            8u8
                        }
                    } else if (ins.op == m::MI_ALU_RI || ins.op == m::MI_ALU_RR) && !alu_flags_used[i] && (ins.sub == x::OR as u8 || ins.sub == x::AND as u8 || ins.sub == x::XOR as u8 || ins.sub == x::ADD as u8 || ins.sub == x::SUB as u8) && is_vreg(
                        ins.dst,
                    ) {
                        let dv = (ins.dst - m::VREG_BASE) as usize;
                        if dv < nv {
                            let dsz = max_rd_sz[dv];
                            if ins.sz >= 1 && ins.sz < dsz {
                                ins.sz
                            } else {
                                dsz
                            }
                        } else {
                            8u8
                        }
                    } else {
                        8u8
                    };
                    if rsz > max_rd_sz[v] {
                        max_rd_sz[v] = rsz;
                        chg = true;
                    }
                }
            }
        }
        if !chg {
            converged = true;
            break;
        }
    }
    if !converged {
        return;
    }
    // Count dominated narrow uses vs wide/non-dominated uses of each candidate `v1`.
    let mut wide_uses = Vector::<u32>::new();
    let mut wide_inst = Vector::<u32>::new();
    let mut wide_blk = Vector::<u32>::new();
    let mut wide_oi = Vector::<u8>::new();
    fill(&mut wide_uses, nv, 0u32);
    fill(&mut wide_inst, nv, NONE);
    fill(&mut wide_blk, nv, NONE);
    fill(&mut wide_oi, nv, 255u8);
    for b in 0..nb {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        for i in lo..hi {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if is_vreg(ins.base) {
                let v = (ins.base - m::VREG_BASE) as usize;
                if v < nv {
                    wide_uses[v] += 1;
                    wide_oi[v] = 255u8;
                }
            }
            if is_vreg(ins.idx) {
                let v = (ins.idx - m::VREG_BASE) as usize;
                if v < nv {
                    wide_uses[v] += 1;
                    wide_oi[v] = 255u8;
                }
            }
            let ops: [u32; 2] = [ins.src0, ins.src1];
            for oi in 0..2usize {
                let r = ops[oi];
                if !is_vreg(r) {
                    continue;
                }
                let v = (r - m::VREG_BASE) as usize;
                if v >= nv || !ok[v] {
                    continue;
                }
                if i as u32 == alias_i[v] && oi == 0 {
                    continue;
                }
                let ab = alias_b[v] as usize;
                let dom_ok = b == ab && i as u32 > alias_i[v] || dom_out[v] && b != ab;
                if !dom_ok {
                    let def_ins = mf.insts[def_idx[v] as usize];
                    let hoistable = !is_alias_dst[v] && def_ins.op != m::MI_JMP && def_ins.op != m::MI_JCC && def_ins.op != m::MI_JTBL && def_ins.op != m::MI_RET && def_ins.op != m::MI_TRAP && def_ins.op != m::MI_TAILCALL && def_ins.op != m::MI_CALL && def_ins.op != m::MI_ASM && !(b as u32 == def_blk[v] && i as u32 <= def_idx[v]);
                    if hoistable {
                        need_hoist[v] = true;
                    } else {
                        wide_uses[v] += 1;
                        wide_oi[v] = 255u8;
                        continue;
                    }
                }
                let sub = alias_sub[v];
                let and_mask_ok = ins.op == m::MI_ALU_RI && ins.sub == x::AND as u8 && ins.imm_idx as usize < mf.imm_pool.len() && mf.imm_pool[ins.imm_idx as usize] >= 0 && (sub >= 1 && mf.imm_pool[ins.imm_idx as usize] <= 0xFF || sub >= 2 && mf.imm_pool[ins.imm_idx as usize] <= 0xFFFF);
                let test_mask_ok = ins.op == m::MI_TEST_RI && ins.imm_idx as usize < mf.imm_pool.len() && mf.imm_pool[ins.imm_idx as usize] >= 0 && (sub >= 1 && mf.imm_pool[ins.imm_idx as usize] <= 0xFF || sub >= 2 && mf.imm_pool[ins.imm_idx as usize] <= 0xFFFF);
                let alu_low_ok = (ins.op == m::MI_ALU_RI || ins.op == m::MI_ALU_RR) && !alu_flags_used[i] && (ins.sub == x::OR as u8 || ins.sub == x::AND as u8 || ins.sub == x::XOR as u8 || ins.sub == x::ADD as u8 || ins.sub == x::SUB as u8) && is_vreg(
                    ins.dst,
                ) && {
                    let dv = (ins.dst - m::VREG_BASE) as usize;
                    dv < nv && max_rd_sz[dv] <= sub
                };
                let copy_low_ok = ins.op == m::MI_COPY && oi == 0 && (ins.sz >= 1 && ins.sz <= sub || is_vreg(ins.dst) && {
                    let dv = (ins.dst - m::VREG_BASE) as usize;
                    dv < nv && max_rd_sz[dv] <= sub
                });
                let narrow_ok = (ins.op == m::MI_CMP_RI || ins.op == m::MI_CMP_RR || ins.op == m::MI_CMP_RM || ins.op == m::MI_TEST_RI || ins.op == m::MI_TEST_RR || ins.op == m::MI_TEST_RM || ins.op == m::MI_ALU_RI || ins.op == m::MI_ALU_RR || ins.op == m::MI_ALU_RM) && ins.sz >= 1 && ins.sz <= sub || and_mask_ok || test_mask_ok || alu_low_ok || copy_low_ok || ins.op == m::MI_STORE && oi == 0 && ins.sz >= 1 && ins.sz <= sub || (ins.op == m::MI_MOVZX || ins.op == m::MI_MOVSX) && oi == 0 && ins.sub >= 1 && ins.sub <= sub;
                if !narrow_ok {
                    wide_uses[v] += 1;
                    if wide_uses[v] == 1 {
                        wide_inst[v] = i as u32;
                        wide_blk[v] = b as u32;
                        wide_oi[v] = oi as u8;
                    } else {
                        wide_oi[v] = 255u8;
                    }
                    continue;
                }
                other_uses[v] += 1;
            }
        }
    }
    let mut any_rw = false;
    let mut any_hoist = false;
    let mut any_clone = false;
    let mut clone_shift = Vector::<bool>::new();
    fill(&mut clone_shift, nv, false);
    for s in 0..nv {
        if ok[s] && wide_uses[s] == 0 && other_uses[s] > 0 {
            any_rw = true;
            if need_hoist[s] {
                any_hoist = true;
            }
        } else if ok[s] && wide_uses[s] == 1 && wide_oi[s] < 2 && other_uses[s] >= 4 && wide_inst[s] != NONE && wide_inst[s] != alias_i[s] && !fl_live_before[wide_inst[s] as usize] {
            // If `v1` is a pure right-shift of a dominating single-def vreg (e.g. `t0.hi >> 48`)
            // and has only 1 rare wide use (e.g. `movw` storing `{op, ty}`), clone the shift right
            // before that single wide use so `v1` dies completely at `v2 = movzbl %v1b`.
            let def_ins = mf.insts[def_idx[s] as usize];
            if def_ins.op == m::MI_SHIFT_RI && (def_ins.sub == x::SHR as u8 || def_ins.sub == x::SAR as u8) && is_vreg(
                def_ins.src0,
            ) {
                let bv = (def_ins.src0 - m::VREG_BASE) as usize;
                let wi = wide_inst[s];
                let wb = wide_blk[s];
                if bv < nv && def_cnt[bv] == 1 && !mf.vreg_fp[bv] && (def_blk[bv] == 0 || def_blk[bv] == def_blk[s] && def_idx[bv] < def_idx[s]) && !(wb == def_blk[bv] && wi <= def_idx[bv]) {
                    clone_shift[s] = true;
                    any_rw = true;
                    any_clone = true;
                    if need_hoist[s] {
                        any_hoist = true;
                    }
                } else {
                    ok[s] = false;
                    need_hoist[s] = false;
                }
            } else {
                ok[s] = false;
                need_hoist[s] = false;
            }
        } else {
            ok[s] = false;
            need_hoist[s] = false;
        }
    }
    if !any_rw {
        return;
    }
    let mut clone_before = Vector::<u32>::new();
    let mut clone_vreg = Vector::<u32>::new();
    if any_clone {
        fill(&mut clone_before, ni, NONE);
        fill(&mut clone_vreg, nv, NONE);
        for s in 0..nv {
            if clone_shift[s] {
                let wi = wide_inst[s] as usize;
                if wi < ni && clone_before[wi] == NONE {
                    let nv_r = mf.new_vreg(false);
                    clone_before[wi] = s as u32;
                    clone_vreg[s] = nv_r;
                } else {
                    ok[s] = false;
                    need_hoist[s] = false;
                    clone_shift[s] = false;
                }
            }
        }
    }
    for b in 0..nb {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        for i in lo..hi {
            let mut ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            let mut chg = false;
            let ops: [u32; 2] = [ins.src0, ins.src1];
            for oi in 0..2usize {
                let r = ops[oi];
                if !is_vreg(r) {
                    continue;
                }
                let v = (r - m::VREG_BASE) as usize;
                if v >= nv || !ok[v] || i as u32 == alias_i[v] && oi == 0 {
                    continue;
                }
                let rep = if clone_shift[v] && i as u32 == wide_inst[v] && oi as u8 == wide_oi[v] {
                    clone_vreg[v]
                } else {
                    m::VREG_BASE + alias_v[v]
                };
                if oi == 0 {
                    ins.src0 = rep;
                } else {
                    ins.src1 = rep;
                }
                chg = true;
            }
            if chg {
                mf.insts[i] = ins;
            }
        }
    }
    if any_hoist || any_clone {
        let mut insert_after = Vector::<u32>::new();
        let mut kill_old = Vector::<bool>::new();
        fill(&mut insert_after, ni, NONE);
        fill(&mut kill_old, ni, false);
        for s in 0..nv {
            if need_hoist[s] {
                let di = def_idx[s] as usize;
                let ai = alias_i[s] as usize;
                if di < ni && ai < ni && insert_after[di] == NONE {
                    insert_after[di] = ai as u32;
                    kill_old[ai] = true;
                }
            }
        }
        let mut out = Vector::<m::MInst>::new();
        out.reserve(ni + 16);
        for b in 0..nb {
            let lo = mf.blocks[b].lo as usize;
            let hi = mf.blocks[b].hi as usize;
            let nlo = out.len() as u32;
            for i in lo..hi {
                if any_clone && clone_before[i] != NONE {
                    let s = clone_before[i] as usize;
                    let mut sh = mf.insts[def_idx[s] as usize];
                    sh.dst = clone_vreg[s];
                    out.push(sh);
                }
                if !kill_old[i] {
                    out.push(mf.insts[i]);
                }
                if insert_after[i] != NONE {
                    out.push(mf.insts[insert_after[i] as usize]);
                }
            }
            mf.blocks.index_mut(b).lo = nlo;
            mf.blocks.index_mut(b).hi = out.len() as u32;
        }
        mf.insts = out;
        rebuild_vreg_defs(mf);
    }
}

/// Run pre-RA virtual-register optimizations (DCE, copy-prop, CSE, remat sinking, pressure-bounded MachineLICM, scheduling, commute-swap, two-addr, shrink split).
pub(package) fn pre_ra_opt(mf: &mut m::MirFn, cfg: &m::MirCfg) {
    if mf.uses_ymm {
        if cfg.win {
            for k in 0..mf.calls.len() {
                mf.calls.index_mut(k).clob_mask |= 0xFFFFFFFF0000u64;
            }
        } else {
            for i in 0..mf.insts.len() {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) == 0 && ins.op == m::MI_CALL && (ins.fl & m::MIF_YMM_CALL) == 0 && ins.imm_idx as usize < mf.calls.len() {
                    mf.calls.index_mut(ins.imm_idx as usize).clob_mask |= 0xFFFFFFFF0000u64;
                }
            }
        }
    }
    pre_ra_dce(mf);
    pre_ra_copy_prop(mf);
    if pre_ra_cse(mf) {
        pre_ra_copy_prop(mf);
    }
    pre_ra_kill_narrow_alias(mf);
    let nb = mf.blocks.len();
    let nv = mf.nvregs;
    let mut has_loop = false;
    let mut has_after = false;
    for b in 0..nb {
        if mf.blocks[b].loop_depth > 0 {
            has_loop = true;
        }
        if (mf.blocks[b].flags & m::MBF_AFTER) != 0 {
            has_after = true;
        }
    }
    if nb > 1 && nv > 0 {
        pre_ra_sink_remat(mf);
    }
    if has_loop && nb >= 2 && nv > 0 {
        pre_ra_licm(mf);
    }
    pre_ra_schedule(mf);
    pre_ra_commute_swap(mf);
    pre_ra_two_addr(mf);
    if has_after && nb >= 2 && nv > 0 {
        pre_ra_shrink_split(mf, cfg);
    }
}

// ============================================================================
// Exact RaFunc Extraction for Greedy Register Allocation (`build_ra_func`)
// ============================================================================

const fn push_rd(ri: &mut gra::RaInst, r: u32) {
    if is_reg_op(r) && ri.nrd < 4 {
        ri.rd[ri.nrd as usize] = r;
        ri.nrd += 1;
    }
}

const fn push_wr(ri: &mut gra::RaInst, r: u32) {
    if is_reg_op(r) && ri.nwr < 2 {
        ri.wr[ri.nwr as usize] = r;
        ri.nwr += 1;
    }
}

/// Populate `ra` (`gra::RaFunc`) from `mf` so `greedy_ra::solve` can allocate all 14-15 GP + 16 XMM regs.
pub(package) fn build_ra_func(mf: &m::MirFn, ra: &mut gra::RaFunc) {
    ra.clear();
    ra.nvregs = mf.nvregs;
    ra.vreg_fp.extend_copy(&mf.vreg_fp);
    ra.vreg_remat.extend_copy(&mf.vreg_remat);
    ra.vreg_def.extend_copy(&mf.vreg_def);
    if mf.uses_ymm && mf.vreg_vec_sz.len() == mf.nvregs as usize {
        ra.vreg_size.reserve(mf.nvregs as usize);
        for v in 0..mf.nvregs as usize {
            if mf.vreg_fp[v] {
                let vs = mf.vreg_vec_sz[v];
                ra.vreg_size.push(
                    if vs > 16 {
                        vs
                    } else {
                        16u8
                    },
                );
            } else {
                ra.vreg_size.push(8u8);
            }
        }
    }
    if mf.shrink_split && mf.nvregs > 0 {
        fill(&mut ra.vreg_no_csr, mf.nvregs as usize, false);
        for b in 0..mf.blocks.len() {
            let bk = mf.blocks[b];
            if (bk.flags & m::MBF_AFTER) != 0 {
                break;
            }
            for i in bk.lo as usize..bk.hi as usize {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if is_vreg(ins.dst) {
                    ra.vreg_no_csr[(ins.dst - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.src0) {
                    ra.vreg_no_csr[(ins.src0 - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.src1) {
                    ra.vreg_no_csr[(ins.src1 - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.base) {
                    ra.vreg_no_csr[(ins.base - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.idx) {
                    ra.vreg_no_csr[(ins.idx - m::VREG_BASE) as usize] = true;
                }
            }
        }
    }
    if mf.nvregs > 0 {
        let mut any_no_upper = false;
        for i in 0..mf.insts.len() {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            let mut forbid = false;
            if ins.op == m::MI_ASM || ins.op == m::MI_FP_ALU_RR && (ins.sub == m::FP_ROUND || ins.sub == m::FP_PINSR || ins.sub == m::FP_PSHUFD || ins.sub == m::FP_PSHUFLW) {
                forbid = true;
            } else if ins.op == m::MI_SIMD && ins.imm_idx as usize < mf.simds.len() {
                let ms = mf.simds[ins.imm_idx as usize];
                let evex_ok = switch ms.kind {
                    m::MS_VEC_FMA | m::MS_SPLAT | m::MS_SPLAT_MEM | m::MS_VEC_BIN_BCST => true,
                    m::MS_VEC_BIN | m::MS_VEC_BIN_MEM => {
                        let eb = type_bytes(lane_type(ms.ty), 8);
                        let vop = ms.aux as u8;
                        vop == O_ADD || vop == O_SUB || vop == O_AND || vop == O_OR || vop == O_XOR || vop == O_FADD || vop == O_FSUB || vop == O_FMUL || vop == O_FDIV || eb >= 2 && (vop == O_MUL || vop == O_SHL || vop == O_LSHR || vop == O_ASHR)
                    },
                    _ => false,
                };
                if !evex_ok {
                    forbid = true;
                }
            }
            if forbid {
                if !any_no_upper {
                    fill(&mut ra.vreg_no_upper, mf.nvregs as usize, false);
                    any_no_upper = true;
                }
                if is_vreg(ins.dst) {
                    ra.vreg_no_upper[(ins.dst - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.src0) {
                    ra.vreg_no_upper[(ins.src0 - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.src1) {
                    ra.vreg_no_upper[(ins.src1 - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.base) {
                    ra.vreg_no_upper[(ins.base - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.idx) {
                    ra.vreg_no_upper[(ins.idx - m::VREG_BASE) as usize] = true;
                }
            }
        }
    }
    for b in 0..mf.blocks.len() {
        let bk = mf.blocks[b];
        ra.blocks.push(
            gra::RaBlock {
                lo: bk.lo,
                hi: bk.hi,
                succ0: bk.succ0,
                succ1: bk.succ1,
                freq: bk.freq,
                loop_depth: bk.loop_depth,
                flags: bk.flags,
            },
        );
    }
    let ni = mf.insts.len();
    for i in 0..ni {
        let ins = mf.insts[i];
        let mut ri = gra::RaInst {
            rd: [gra::NO_REG; 4],
            wr: [gra::NO_REG; 2],
            nrd: 0,
            nwr: 0,
            fold_idx: -1,
            fl: 0,
            clob: 0,
            fix_rd: 0,
            fix_wr: 0,
        };
        if (ins.fl & m::MIF_TIED) != 0 {
            ri.fl |= gra::RAF_TIED;
        }
        if (ins.fl & m::MIF_FP) != 0 {
            ri.fl |= gra::RAF_FP;
        }
        if (ins.fl & m::MIF_REMAT) != 0 {
            ri.fl |= gra::RAF_REMAT;
        }
        if (ins.fl & m::MIF_DEAD) != 0 {
            ri.fl |= gra::RAF_DEAD;
        }
        if (ins.fl & m::MIF_VOLATILE) != 0 {
            ri.fl |= gra::RAF_VOLATILE;
        }
        if (ins.fl & m::MIF_WFLAGS) != 0 {
            ri.fl |= gra::RAF_WFLAGS;
        }
        if (ins.fl & m::MIF_RFLAGS) != 0 {
            ri.fl |= gra::RAF_RFLAGS;
        }
        if (ins.fl & m::MIF_NO_COALESCE) != 0 {
            ri.fl |= gra::RAF_NO_COALESCE;
        }
        if (ins.fl & m::MIF_EARLY_CLOB) != 0 {
            ri.fl |= gra::RAF_EARLY_CLOB;
        }
        switch ins.op {
            m::MI_NOP | m::MI_TRAP | m::MI_JMP | m::MI_JCC => {
                if ins.op != m::MI_NOP {
                    ri.fl |= gra::RAF_BRANCH;
                }
            },
            m::MI_COPY => {
                ri.fl |= gra::RAF_COPY;
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                if ri.nrd == 1 && is_vreg(ri.rd[0]) {
                    ri.fold_idx = 0;
                }
            },
            m::MI_MOVI | m::MI_FP_MOVI | m::MI_SETCC | m::MI_SPILL_LD => {
                push_wr(&mut ri, ins.dst);
            },
            m::MI_SYMADDR => {
                push_wr(&mut ri, ins.dst);
                if ins.sub == 1 {
                    ri.clob |= 1u64 << x::R10 as u64;
                }
            },
            m::MI_MOVSX | m::MI_MOVZX => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                if (ri.fl & gra::RAF_TIED) == 0 && ri.nrd == 1 && is_vreg(ri.rd[0]) {
                    ri.fold_idx = 0;
                }
            },
            m::MI_MOVSX_M | m::MI_MOVZX_M | m::MI_LOAD | m::MI_FP_LOAD | m::MI_LEA => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.base);
                push_rd(&mut ri, ins.idx);
            },
            m::MI_STORE | m::MI_FP_STORE => {
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.base);
                push_rd(&mut ri, ins.idx);
            },
            m::MI_STOREI | m::MI_RMW_MI => {
                push_rd(&mut ri, ins.base);
                push_rd(&mut ri, ins.idx);
            },
            m::MI_RMW_MR => {
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.base);
                push_rd(&mut ri, ins.idx);
            },
            m::MI_SPILL_ST => {
                push_rd(&mut ri, ins.src0);
            },
            m::MI_ALU_RR => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                if ri.nrd >= 2 && is_vreg(ri.rd[1]) {
                    ri.fold_idx = 1;
                } else if (ri.fl & gra::RAF_TIED) == 0 && is_comm_alu_sub(ins.sub) && ri.nrd >= 1 && is_vreg(ri.rd[0]) {
                    ri.fold_idx = 0;
                }
            },
            m::MI_ALU_RI | m::MI_UNARY | m::MI_SHIFT_RI | m::MI_IMUL_RRI => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
            },
            m::MI_BIT => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                if ins.sub == m::BIT_POPCNT && (ins.fl & m::MIF_EARLY_CLOB) != 0 {
                    ri.clob |= bit(x::R10) | bit(x::R11);
                    ri.fl |= gra::RAF_EARLY_CLOB;
                }
            },
            m::MI_FP_CVT => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                if (ins.sub == m::CVT_F2SI || ins.sub == m::CVT_F2UI) && ins.disp != 0 {
                    ri.clob |= 1u64 << x::R11 as u64;
                }
                if ins.sub == m::CVT_SI2F && ins.scale < 4 || ins.sub == m::CVT_UI2F && ins.scale < 8 {
                    ri.clob |= bit(x::R10);
                } else if ins.sub == m::CVT_UI2F && ins.scale == 8 {
                    ri.clob |= bit(x::R10) | bit(x::R11);
                    ri.fl |= gra::RAF_EARLY_CLOB;
                } else if ins.sub == m::CVT_F2UI && ins.sz == 8 {
                    ri.clob |= 1u64 << (m::FP_BASE + xsimd::SV0) as u64;
                    ri.fl |= gra::RAF_EARLY_CLOB;
                }
            },
            m::MI_SHX => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
            },
            m::MI_ALU_RM | m::MI_IMUL_RM | m::MI_CMOV_RM | m::MI_FP_ALU_RM => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.base);
                push_rd(&mut ri, ins.idx);
            },
            m::MI_CMP_RR => {
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                if ri.nrd >= 2 && is_vreg(ri.rd[1]) {
                    ri.fold_idx = 1;
                }
            },
            m::MI_TEST_RR => {
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                if ri.nrd >= 2 && ins.src0 != ins.src1 && is_vreg(ri.rd[1]) {
                    ri.fold_idx = 1;
                }
            },
            m::MI_CMP_RI | m::MI_TEST_RI => {
                push_rd(&mut ri, ins.src0);
                if ri.nrd >= 1 && is_vreg(ri.rd[0]) && ins.imm_idx != m::NO_REG {
                    ri.fold_idx = 0;
                }
            },
            m::MI_BT_RR => {
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
            },
            m::MI_BT_RI => {
                push_rd(&mut ri, ins.src0);
            },
            m::MI_CMP_RM | m::MI_TEST_RM | m::MI_FP_CMP_RM => {
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.base);
                push_rd(&mut ri, ins.idx);
            },
            m::MI_SHIFT_CL => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, x::RCX);
            },
            m::MI_IMUL_RR | m::MI_CMOV_RR => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                if ri.nrd >= 2 && is_vreg(ri.rd[1]) {
                    ri.fold_idx = 1;
                }
            },
            m::MI_IDIV => {
                if ins.src0 != m::NO_REG {
                    push_rd(&mut ri, ins.src0);
                } else {
                    push_rd(&mut ri, ins.base);
                    push_rd(&mut ri, ins.idx);
                }
                ri.fix_rd |= bit(x::RAX);
                ri.fix_wr |= bit(x::RAX) | bit(x::RDX);
                ri.clob = bit(x::RAX) | bit(x::RDX);
                if ins.sub != m::DIV_UMUL && ins.sub != m::DIV_SMUL {
                    ri.fl |= gra::RAF_EARLY_CLOB;
                }
            },
            m::MI_FP_ALU_RR => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                if ins.sub == m::FP_ROUND {
                    ri.clob |= 1u64 << (m::FP_BASE + xsimd::SV0) as u64;
                } else if ins.sub <= m::FP_DIV && ri.nrd >= 2 && is_vreg(ri.rd[1]) {
                    ri.fold_idx = 1;
                } else if ins.sub == m::FP_SQRT && (ri.fl & gra::RAF_TIED) == 0 && ri.nrd >= 1 && is_vreg(ri.rd[0]) {
                    ri.fold_idx = 0;
                }
            },
            m::MI_FP_CMP_RR => {
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                if ri.nrd >= 2 && is_vreg(ri.rd[1]) {
                    ri.fold_idx = 1;
                }
            },
            m::MI_CALL | m::MI_TAILCALL => {
                ri.fl |= gra::RAF_CALL;
                if ins.op == m::MI_TAILCALL {
                    ri.fl |= gra::RAF_BRANCH;
                }
                let mc = mf.calls[ins.imm_idx as usize];
                if mc.is_indirect {
                    push_rd(&mut ri, ins.src0);
                }
                ri.fix_rd = mc.arg_mask & gra::PHYS_MASK;
                ri.fix_wr = mc.ret_mask & gra::PHYS_MASK;
                ri.clob = mc.clob_mask | mc.arg_mask | mc.ret_mask;
            },
            m::MI_JTBL => {
                ri.fl |= gra::RAF_BRANCH;
                push_rd(&mut ri, ins.src0);
                ri.clob = bit(x::R10) | bit(x::R11);
            },
            m::MI_FENCE => {
                ri.fl |= gra::RAF_VOLATILE;
            },
            m::MI_FMA => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                push_rd(&mut ri, ins.base);
            },
            m::MI_CANARY_ST => {
                ri.fl |= gra::RAF_VOLATILE;
                ri.clob = bit(x::R11);
            },
            m::MI_ASM => {
                if ins.sub == 1 {
                    push_wr(&mut ri, ins.dst);
                    push_rd(&mut ri, ins.src0);
                    push_rd(&mut ri, ins.src1);
                } else {
                    ri.fl |= gra::RAF_VOLATILE;
                    let ma = &mf.asms[ins.imm_idx as usize];
                    ri.fix_rd = ma.in_mask & gra::PHYS_MASK;
                    ri.fix_wr = ma.out_mask & gra::PHYS_MASK;
                    ri.clob = ma.clob_mask | ma.in_mask | ma.out_mask;
                }
            },
            m::MI_SIMD => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                push_rd(&mut ri, ins.base);
                push_rd(&mut ri, ins.idx);
                let ms = &mf.simds[ins.imm_idx as usize];
                ri.clob = ms.clob;
                if ms.clob != 0 && (ins.fl & m::MIF_TIED) == 0 {
                    ri.fl |= gra::RAF_EARLY_CLOB;
                }
            },
            m::MI_SYS => {
                ri.fl |= gra::RAF_VOLATILE;
                let s = ins.sub as u16;
                if sys_is_prefetch(s) || s == SYS_FPSAVE {
                    push_rd(&mut ri, ins.src0);
                } else if s == SYS_GSLOAD {
                    push_wr(&mut ri, ins.dst);
                    push_rd(&mut ri, ins.src0);
                } else if s == SYS_GSSTORE {
                    push_rd(&mut ri, ins.src0);
                    push_rd(&mut ri, ins.src1);
                } else if s == SYS_CYCLES || s == SYS_XGETBV {
                    if s == SYS_XGETBV {
                        ri.fix_rd = bit(x::RCX);
                    }
                    ri.fix_wr = bit(x::RDX);
                    ri.clob = bit(x::RAX) | bit(x::RDX);
                } else if s == SYS_CPUID {
                    push_rd(&mut ri, ins.src0);
                    ri.fix_rd = bit(x::RAX) | bit(x::RCX);
                    ri.clob = bit(x::RAX) | bit(x::RCX) | bit(x::RDX) | bit(x::R10) | bit(x::R11);
                }
            },
            m::MI_ATOMIC => {
                ri.fl |= gra::RAF_VOLATILE;
                if ins.sub == m::AT_XCHG || ins.sub == m::AT_XADD {
                    push_wr(&mut ri, ins.dst);
                    push_rd(&mut ri, ins.src0);
                    push_rd(&mut ri, ins.base);
                    push_rd(&mut ri, ins.idx);
                } else if ins.sub == m::AT_CAS {
                    push_rd(&mut ri, ins.src0);
                    push_rd(&mut ri, ins.base);
                    push_rd(&mut ri, ins.idx);
                    ri.fix_rd = bit(x::RAX);
                    ri.fix_wr = bit(x::RAX);
                    ri.clob = bit(x::RAX);
                } else {
                    push_rd(&mut ri, ins.src0);
                    push_rd(&mut ri, ins.base);
                    push_rd(&mut ri, ins.idx);
                }
            },
            m::MI_RET => {
                ri.fl |= gra::RAF_BRANCH;
                ri.fix_rd = mf.ret_mask & gra::PHYS_MASK;
                ri.clob = mf.ret_mask;
            },
            _ => {},
        }
        // Invariant: NEVER fold operand 0 when two-address tied!
        if (ri.fl & gra::RAF_TIED) != 0 && ri.fold_idx == 0 {
            ri.fold_idx = -1;
        }
        ra.insts.push(ri);
    }
    if mf.jtbls.len() != 0 {
        let nb = mf.blocks.len();
        ra.extra_succ_off.reserve(nb);
        ra.extra_succ_len.reserve(nb);
        let mut seen = Vector::<bool>::new();
        seen.resize_default(nb);
        for bi in 0..nb {
            let off = ra.extra_succs.len() as u32;
            let bk = mf.blocks[bi];
            if bk.hi > bk.lo {
                let last = mf.insts[bk.hi as usize - 1];
                if last.op == m::MI_JTBL && last.imm_idx as usize < mf.jtbls.len() {
                    let jt = mf.jtbls[last.imm_idx as usize];
                    let lo = jt.tgt_lo as usize;
                    let hi = lo + jt.tgt_len as usize;
                    for k in lo..hi {
                        let t = mf.jt_targets[k];
                        if t != m::NONE_BLK && t as usize < nb && !seen[t as usize] {
                            seen[t as usize] = true;
                            ra.extra_succs.push(t);
                        }
                    }
                    if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb && !seen[jt.def_blk as usize] {
                        seen[jt.def_blk as usize] = true;
                        ra.extra_succs.push(jt.def_blk);
                    }
                    for k in off as usize..ra.extra_succs.len() {
                        seen[ra.extra_succs[k] as usize] = false;
                    }
                }
            }
            let len = ra.extra_succs.len() as u32 - off;
            ra.extra_succ_off.push(off);
            ra.extra_succ_len.push(len);
        }
    }
}
