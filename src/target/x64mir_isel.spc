// LIR -> pre-RA virtual-register x86-64 MIR instruction selection (`target::x64mir_isel`),
// plus pre-RA pressure-bounded MachineLICM, local register-pressure scheduling, and RaFunc extraction.
import lir::ir as *;
import lir::ir as ir;
import codegen::live as lv;
import codegen::abi as ab;
import codegen::place as place;
import codegen::gen_core as gc;
import codegen::greedy_ra as gra;
import target::x64 as x;
import target::x64mir as m;
import target::sysv as cc;
import target::win64 as w64;
import ast::ast as ast;
import ir::core as core;

// Caller-saved physical register masks in bits 0..15 (GP) and 16..31 (XMM).
const ABI_CLOB_SYSV: u64 = 0xFFFF0FC7u64; // rax, rcx, rdx, rsi, rdi, r8..r11, xmm0..xmm15
const ABI_CLOB_WIN: u64 = 0x003F0F07u64; // rax, rcx, rdx, r8..r11, xmm0..xmm5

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
        return lv::const_of(b, t.c, &mut n) && n <= 64;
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
    return r >= m::VREG_BASE && r < m::MEM_SPILL;
}

const fn is_phys(r: u32) bool {
    return r < m::VREG_BASE;
}

const fn is_reg_op(r: u32) bool {
    return r != m::NO_REG && r < m::MEM_SPILL;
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

const fn is_vec32(ty: u8) bool {
    return is_vec(ty) && type_bytes(ty, 8) == 32;
}

const fn is_xmm_ty(ty: u8) bool {
    return is_float(ty) || is_xmm16_vec(ty) || is_vec32(ty);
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

const fn is_supported_vop(b: &Body, t: Inst) bool {
    if t.op != O_VOP {
        return false;
    }
    let code = (t.aux & VOP_CODE) as u32;
    if code < core::OP_SIMD || code >= core::OP_CMP_LANES {
        return false;
    }
    let c = (code - core::OP_SIMD) as u8;
    if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE {
        if t.b != 2 || t.a as usize + 2 > b.pool.len() || !is_int(t.ty) || t.ty == T_I128 {
            return false;
        }
        let a0 = b.pool[t.a as usize];
        let a1 = b.pool[t.a as usize + 1];
        if a0 == VNONE || a1 == VNONE {
            return false;
        }
        let vt = b.type_of(a0);
        if !is_xmm16_vec(vt) || vt != b.type_of(a1) {
            return false;
        }
        let lt = lane_type(vt);
        if is_float(lt) {
            return false;
        }
        let eb = type_bytes(lt, 8);
        return eb <= 4 || eb == 8 && (c == core::SIMD_CMP_EQ || c == core::SIMD_CMP_NE);
    }
    if c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_AND || c == core::SIMD_REDUCE_XOR || c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX {
        if t.b != 1 || t.a as usize + 1 > b.pool.len() {
            return false;
        }
        let a0 = b.pool[t.a as usize];
        if a0 == VNONE {
            return false;
        }
        let vt = b.type_of(a0);
        if !is_xmm16_vec(vt) {
            return false;
        }
        let lt = lane_type(vt);
        if is_float(lt) || t.ty != lt {
            return false;
        }
        let eb = type_bytes(lt, 8);
        if (c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_TREE) && eb < 2 {
            return false;
        }
        return eb == 1 || eb == 2 || eb == 4 || eb == 8;
    }
    if c == core::SIMD_MIN || c == core::SIMD_MAX {
        if t.b != 2 || t.a as usize + 2 > b.pool.len() || !is_xmm16_vec(t.ty) {
            return false;
        }
        let a0 = b.pool[t.a as usize];
        let a1 = b.pool[t.a as usize + 1];
        if a0 == VNONE || a1 == VNONE || b.type_of(a0) != t.ty || b.type_of(a1) != t.ty {
            return false;
        }
        let lt = lane_type(t.ty);
        if is_float(lt) {
            return false;
        }
        let eb = type_bytes(lt, 8);
        return eb == 1 || eb == 2 || eb == 4;
    }
    return false;
}

const fn bad_sig_parts(lay: &ab::CallLayout, b: &Body, sig: u32) bool {
    if lay.unknown {
        return true;
    }
    let rt = b.pool[sig as usize + 2];
    if (rt & AGG) == 0 && is_vec(rt as u8) {
        return true;
    }
    let ret_is_i128 = (rt & AGG) == 0 && rt as u8 == T_I128 || (rt & AGG) != 0 && ab::int128(b, (rt & ~AGG) as usize);
    if lay.ret.kind == ab::L_REG {
        for q in 0..lay.ret.n as u32 {
            let pa = lay.parts[(lay.ret.p0 + q) as usize];
            let ok_win_i128 = ret_is_i128 && lay.ret.n == 1 && pa.v && pa.size == 16;
            if !ok_win_i128 && (pa.v && pa.size > 8 || pa.size == 0 || pa.size > 8) {
                return true;
            }
        }
    }
    let np = b.pool[sig as usize];
    for k in 0..np {
        let pt = b.pool[(sig + 3 + k) as usize];
        if (pt & AGG) == 0 && is_vec(pt as u8) {
            return true;
        }
        let loc = lay.locs[k as usize];
        if loc.kind == ab::L_REG {
            for q in 0..loc.n as u32 {
                let pa = lay.parts[(loc.p0 + q) as usize];
                if pa.v && pa.size > 8 || pa.size == 0 || pa.size > 8 {
                    return true;
                }
            }
        }
    }
    return false;
}

const fn is_tail_shape(b: &Body, cr: &place::Core, cfg: &m::MirCfg, bk: Block, i: u32, t: Inst, lay: &ab::CallLayout) bool {
    if !cfg.tail_ok || i + 2 != bk.start + bk.len {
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
    let max_stk = ast::pick(cfg.win, 32u32, 0u32);
    if lay.stack_bytes > max_stk {
        return false;
    }
    let rt = b.pool[sig as usize + 2];
    let self_rt = b.pool[b.sig as usize + 2];
    let self_np = b.pool[b.sig as usize];
    let na = b.pool[sig as usize];
    let sret_fwd = (rt & AGG) != 0 && rt == self_rt && lay.ret.kind == ab::L_SRET && cr.self_lay.ret.kind == ab::L_SRET && t.ty == T_NONE && b.pool[(t.c + na) as usize] == (VPARAM | b.blocks[0].param_start + self_np);
    let ret_match = if sret_fwd {
        r.a == VNONE
    } else if t.ty == T_NONE {
        r.a == VNONE && self_rt == T_NONE as u32 && lay.ret.kind == ab::L_NONE
    } else {
        r.a == i && (rt & AGG) == 0 && (self_rt & AGG) == 0 && ((rt ^ self_rt) & ~SIG_BOOL) == 0 && lay.ret.kind == cr.self_lay.ret.kind
    };
    if !ret_match {
        return false;
    }
    // Disallow tail calls whose args require local stack copies or pass local frame addresses.
    for k in 0..na {
        let loc = lay.locs[k as usize];
        if loc.kind == ab::L_STACK || loc.kind == ab::L_REF_STACK {
            return false;
        }
        let v = b.pool[(t.c + k) as usize];
        if slot_of(b, v) != NONE {
            return false;
        }
        if loc.kind == ab::L_REF_REG {
            let pt = b.pool[(sig + 3 + k) as usize];
            if (pt & AGG) == 0 {
                return false;
            }
            let sz = b.pool[(pt & ~AGG) as usize];
            if sz <= cr.p().arg_copy || ab::int128(b, (pt & ~AGG) as usize) {
                return false;
            }
        }
        // Reject forwarding an aggregate entry parameter that lives in a local spill copy.
        if (v & VPARAM) != 0 && (v & ~VPARAM) >= b.blocks[0].param_start {
            let p_idx = (v & ~VPARAM) - b.blocks[0].param_start;
            if p_idx < self_np && (b.pool[(b.sig + 3 + p_idx) as usize] & AGG) != 0 && cr.self_lay.locs[p_idx as usize].kind == ab::L_REG {
                return false;
            }
        }
    }
    return true;
}

/// Check eligibility BEFORE mutating `mf` or `cr`. Returns 0 if eligible, else a reason code.
pub(package) fn is_eligible_reason(cr: &place::Core, cfg: &m::MirCfg) u32 {
    let b = cr.b();
    let p = cr.p();
    if b.naked {
        return 1;
    }
    if cr.canary >= 0 {
        return 4;
    }
    if cr.max_align > 16 {
        return 5;
    }
    if cr.self_lay.unknown {
        return 6;
    }
    if (cr.opf & (lv::OP_ASM | lv::OP_VASTART | lv::OP_SYS | lv::OP_RETADDR)) != 0 {
        return 7;
    }
    if b.sig == NONE || b.blocks.len() == 0 || cr.lv.order.len() == 0 {
        return 8;
    }
    if (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 {
        return 9;
    }
    if bad_sig_parts(&cr.self_lay, b, b.sig) {
        return 10;
    }
    // Check all block parameter types.
    for q in 0..cr.lv.order.len() {
        let bk = b.blocks[cr.lv.order[q] as usize];
        for k in bk.param_start..bk.param_start + bk.param_len as u32 {
            let pty = b.params[k as usize];
            if is_vec(pty) && !is_xmm16_vec(pty) && !is_vec32(pty) {
                return 11;
            }
        }
    }
    let mut lay = ab::CallLayout::new();
    for q in 0..cr.lv.order.len() {
        let bk = b.blocks[cr.lv.order[q] as usize];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            let op = t.op;
            if bad_scalar_ty(t.ty) {
                let is_v16 = is_xmm16_vec(t.ty);
                let vlt = if is_v16 {
                    lane_type(t.ty)
                } else {
                    T_NONE
                };
                let veb = if is_v16 {
                    type_bytes(vlt, 8)
                } else {
                    0
                };
                let v_int = is_v16 && !is_float(vlt);
                let ok_vcmp = op == O_VCMP && v_int && t.a != VNONE && t.b != VNONE && is_xmm16_vec(b.type_of(t.a)) && b.type_of(
                    t.a,
                ) == b.type_of(t.b) && !is_float(lane_type(b.type_of(t.a))) && type_bytes(lane_type(b.type_of(t.a)), 8) == veb && is_supported_vcmp_cond(
                    veb,
                    t.aux,
                );
                let ok_vshift = v_int && (op == O_SHL || op == O_LSHR || op == O_ASHR) && veb >= 2 && !(op == O_ASHR && veb == 8) && lv::vec_shift_amount(
                    b,
                    t,
                ) != NONE;
                let ok_vsel = op == O_VSEL && is_v16 && t.a != VNONE && t.b != VNONE && t.c != VNONE && is_xmm16_vec(
                    b.type_of(t.a),
                ) && b.type_of(t.b) == t.ty && b.type_of(t.c) == t.ty;
                let ok_vint = v_int && (op == O_AND || op == O_OR || op == O_XOR || op == O_ADD || op == O_SUB || op == O_NOT);
                let ok_vinsert = op == O_VINSERT && v_int && t.a != VNONE && t.b != VNONE && b.type_of(t.a) == t.ty && is_int(
                    b.type_of(t.b),
                ) && b.type_of(t.b) != T_I128 && (veb == 2 || cfg.cpu.sse41);
                let ok_vec16 = is_v16 && (op == O_LOAD || op == O_WCONST && t.b == 2 && t.a as usize + 2 <= b.words.len() || op == O_SPLAT || op == O_SELECT || op == O_VOP && is_supported_vop(
                    b,
                    t,
                )) || ok_vcmp || ok_vshift || ok_vsel || ok_vint || ok_vinsert;
                let v32_lt = if is_vec32(t.ty) {
                    lane_type(t.ty)
                } else {
                    T_NONE
                };
                let v32_eb = if is_vec32(t.ty) {
                    type_bytes(v32_lt, 8)
                } else {
                    0
                };
                let ok_v32_ins = op == O_VINSERT && is_vec32(t.ty) && !is_float(v32_lt) && t.a != VNONE && t.b != VNONE && b.type_of(
                    t.a,
                ) == t.ty && is_int(b.type_of(t.b)) && b.type_of(t.b) != T_I128 && (v32_eb == 2 || cfg.cpu.sse41);
                let ok_vec32 = is_vec32(t.ty) && (op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 || op == O_WCONST && t.b == 4 && t.a as usize + 4 <= b.words.len() || op == O_SPLAT || op == O_SELECT && t.b != VNONE && t.c != VNONE && b.type_of(
                    t.b,
                ) == t.ty && b.type_of(t.c) == t.ty) || ok_v32_ins;
                let ok_i128 = t.ty == T_I128 && (op == O_WCONST && t.b == 2 && t.a as usize + 2 <= b.words.len() || (op == O_ZEXT || op == O_SEXT) && t.a != VNONE && is_int(
                    b.type_of(t.a),
                ) && b.type_of(t.a) != T_I128 || (op == O_NEG || op == O_NOT) && t.a != VNONE && b.type_of(t.a) == T_I128 || (op == O_SHL || op == O_LSHR || op == O_ASHR) && t.a != VNONE && t.b != VNONE && b.type_of(
                    t.a,
                ) == T_I128 && (b.type_of(t.b) == T_I128 || is_int(b.type_of(t.b))) || (op == O_ADD || op == O_SUB || op == O_MUL || op == O_OR || op == O_AND || op == O_XOR || op == O_SDIV || op == O_UDIV || op == O_SREM || op == O_UREM) && t.a != VNONE && t.b != VNONE && b.type_of(
                    t.a,
                ) == T_I128 && b.type_of(t.b) == T_I128 || op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 || op == O_SELECT && t.b != VNONE && t.c != VNONE && b.type_of(
                    t.b,
                ) == T_I128 && b.type_of(t.c) == T_I128 || op == O_CALL || op == O_CALLIND);
                if !ok_vec16 && !ok_vec32 && !ok_i128 {
                    return if is_vec(t.ty) {
                        11u32
                    } else {
                        12u32
                    };
                }
            }
            if op == O_WCONST {
                let ok_w16 = (is_xmm16_vec(t.ty) || t.ty == T_I128) && t.b == 2 && t.a as usize + 2 <= b.words.len();
                let ok_w32 = is_vec32(t.ty) && t.b == 4 && t.a as usize + 4 <= b.words.len();
                if !ok_w16 && !ok_w32 {
                    return 13;
                }
            } else if op == O_VOP {
                if !is_supported_vop(b, t) {
                    return 13;
                }
            } else if op == O_VASTART || op == O_VAARG || op == O_VAEND || op == O_RETADDR || op == O_ASM || op == O_SYS || op == O_FMA || op == O_HTOF || op == O_FTOH || op == O_BITREV {
                return 13;
            }
            if op == O_SPLAT {
                let lt = lane_type(t.ty);
                let eb = type_bytes(lt, 8);
                if !(is_xmm16_vec(t.ty) || is_vec32(t.ty)) || t.a == VNONE || bad_scalar_ty(b.type_of(t.a)) || is_float(
                    lt,
                ) && eb < 4 {
                    return 11;
                }
            } else if op == O_VCMP {
                if !is_xmm16_vec(t.ty) || is_float(lane_type(t.ty)) || t.a == VNONE || t.b == VNONE || !is_xmm16_vec(
                    b.type_of(t.a),
                ) || b.type_of(t.a) != b.type_of(t.b) || is_float(lane_type(b.type_of(t.a))) || type_bytes(
                    lane_type(b.type_of(t.a)),
                    8,
                ) != type_bytes(lane_type(t.ty), 8) || !is_supported_vcmp_cond(type_bytes(lane_type(t.ty), 8), t.aux) {
                    return 11;
                }
            } else if op == O_VSEL {
                if !is_xmm16_vec(t.ty) || t.a == VNONE || t.b == VNONE || t.c == VNONE || !is_xmm16_vec(b.type_of(t.a)) || b.type_of(
                    t.b,
                ) != t.ty || b.type_of(t.c) != t.ty {
                    return 11;
                }
            } else if op == O_VINSERT {
                let lt = lane_type(t.ty);
                let eb = type_bytes(lt, 8);
                if !(is_xmm16_vec(t.ty) || is_vec32(t.ty)) || is_float(lt) || t.a == VNONE || t.b == VNONE || b.type_of(
                    t.a,
                ) != t.ty || !is_int(b.type_of(t.b)) || b.type_of(t.b) == T_I128 || !(eb == 2 || cfg.cpu.sse41) {
                    return 11;
                }
            } else if op == O_VEXTRACT {
                let eb = type_bytes(t.ty, 8);
                if !is_int(t.ty) || t.ty == T_I128 || t.a == VNONE || !(is_xmm16_vec(b.type_of(t.a)) || is_vec32(
                    b.type_of(t.a),
                )) || lane_type(b.type_of(t.a)) != t.ty || !(eb >= 2 || cfg.cpu.sse41) {
                    return 11;
                }
            } else if op == O_VUNZIP || op == O_VZIPLO || op == O_VZIPHI || op == O_VSUMW || op == O_VMULW || op == O_VDOT {
                return 11;
            }
            if (op == O_MULHU || op == O_MULHS) && type_bits(t.ty, 8) > 64 {
                return 12;
            }
            if op == O_SYMADDR && cr.tls_sym(t.a) {
                if !cfg.win && (p.pic || p.syms[b.syms[t.a as usize] as usize].ext) {
                    return 15;
                }
            }
            if op == O_PANIC && t.b != VNONE {
                return 16;
            }
            if op == O_CALL || op == O_CALLIND {
                if op == O_CALL && cr.intrinsic(t.a).len() != 0 {
                    return 17;
                }
                let sc = op == O_CALL && cfg.win && place::sc_conv(p, b.syms[t.a as usize]);
                let sc_wide = op == O_CALL && place::sc_wide_ret(p, b.syms[t.a as usize], b.pool[t.b as usize + 1]);
                classify_sig(cfg.win, sc, sc_wide, b, t.b, cr.ptr, cr.vregs, &mut lay);
                if bad_sig_parts(&lay, b, t.b) {
                    return 18;
                }
                // Respect `@tail_call` mandatory sibling-call contract.
                if b.tail_call && i + 2 == bk.start + bk.len && b.insts[i as usize + 1].op == O_RET {
                    let ret = b.insts[i as usize + 1];
                    let is_lir_tail = ret.a == i && t.ty != T_NONE || ret.a == VNONE && t.ty == T_NONE;
                    if is_lir_tail && !is_tail_shape(b, cr, cfg, bk, i, t, &lay) {
                        return 19;
                    }
                }
            }
            // Reject any unsupported vector or i128 scalar operand.
            if op == O_STORE || op == O_ASTORE || op == O_ARMW || op == O_ACAS || op == O_ICMP || op == O_FCMP || op == O_TRUNC || op == O_SEXT || op == O_ZEXT || op == O_BITCAST || op == O_FPTOSI || op == O_FPTOUI || op == O_SITOFP || op == O_UITOFP {
                let ok_i128_icmp = op == O_ICMP && t.a != VNONE && t.b != VNONE && b.type_of(t.a) == T_I128 && b.type_of(
                    t.b,
                ) == T_I128;
                if t.a != VNONE && bad_scalar_ty(b.type_of(t.a)) && !ok_i128_icmp && !(op == O_TRUNC && b.type_of(t.a) == T_I128 && is_int(
                    t.ty,
                ) && t.ty != T_I128) {
                    return if is_vec(b.type_of(t.a)) {
                        11u32
                    } else {
                        12u32
                    };
                }
                if (op == O_STORE || op == O_ASTORE || op == O_ARMW || op == O_ACAS || op == O_ICMP || op == O_FCMP) && t.b != VNONE && bad_scalar_ty(
                    b.type_of(t.b),
                ) && !ok_i128_icmp && !(op == O_STORE && (is_xmm16_vec(b.type_of(t.b)) || (is_vec32(b.type_of(t.b)) || b.type_of(
                    t.b,
                ) == T_I128) && (t.aux & MEM_VOLATILE) == 0)) {
                    return if is_vec(b.type_of(t.b)) {
                        11u32
                    } else {
                        12u32
                    };
                }
            }
            if op == O_RET && t.a != VNONE && is_vec(b.type_of(t.a)) {
                return 11;
            }
        }
    }
    return 0;
}

fn is_eligible(cr: &place::Core, cfg: &m::MirCfg) bool {
    return is_eligible_reason(cr, cfg) == 0;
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
    flag_vreg: Vector<u32>,
    param_vreg: Vector<u32>,
    param_vreg_hi: Vector<u32>,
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
    ret_part_zero: u8, // bitmask of `ret_part_vregs` currently holding constant 0
    ret_direct: bool, // true when every use of hidden ret ptr is a return-block part/sub-part store
    // Exact pre-ISel use counts and folding tables.
    use_cnt: Vector<u32>,
    last_use: Vector<u32>, // last LIR inst index using inst `i` in same block (NONE if cross-block or edge)
    flag_uses: Vector<u32>,
    fold_load: Vector<u32>, // per O_LOAD `l`: consumer inst `u` in same block (NONE if not folded)
    fold_cmp: Vector<u32>, // per O_ICMP/O_FCMP `c`: consumer O_BR/O_SELECT `u` (NONE if not folded)
    fold_cmp_multi: Vector<bool>, // per O_ICMP `c`: all uses are flag-preserving O_SELECT/O_BR in same block
    fold_ovf: Vector<u32>, // per O_ADDO/O_SUBO/O_MULO `i`: consumer `i+1` (NONE if not folded)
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
            flag_vreg: Vector::<u32>::new(),
            param_vreg: Vector::<u32>::new(),
            param_vreg_hi: Vector::<u32>::new(),
            lir_to_sb: Vector::<u32>::new(),
            i128_tmp_off: NONE,
            i128_div_offs: [NONE; 3],
            slot_off: Vector::<u32>::new(),
            param_mem_base: Vector::<u32>::new(),
            param_mem_disp: Vector::<i32>::new(),
            ret_agg_buf_off: NONE,
            ret_part_vregs: [m::NO_REG; 4],
            ret_part_zero: 0,
            ret_direct: false,
            use_cnt: Vector::<u32>::new(),
            last_use: Vector::<u32>::new(),
            flag_uses: Vector::<u32>::new(),
            fold_load: Vector::<u32>::new(),
            fold_cmp: Vector::<u32>::new(),
            fold_cmp_multi: Vector::<bool>::new(),
            fold_ovf: Vector::<u32>::new(),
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
            tmp_uses: Vector::<Value>::new(),
            par_moves: Vector::<ParMove>::new(),
            call_lay: ab::CallLayout::new(),
            cur_line: 0,
        };
        fill(&mut s.inst_vreg, ni, m::NO_REG);
        fill(&mut s.inst_vreg_hi, ni, m::NO_REG);
        fill(&mut s.flag_vreg, ni, m::NO_REG);
        fill(&mut s.param_vreg, np, m::NO_REG);
        fill(&mut s.param_vreg_hi, np, m::NO_REG);
        fill(&mut s.lir_to_sb, nb, m::NONE_BLK);
        fill(&mut s.param_mem_base, np, m::NO_REG);
        fill(&mut s.param_mem_disp, np, 0);
        fill(&mut s.use_cnt, ni, 0);
        fill(&mut s.last_use, ni, 0);
        fill(&mut s.flag_uses, ni, 0);
        fill(&mut s.fold_load, ni, NONE);
        fill(&mut s.fold_cmp, ni, NONE);
        fill(&mut s.fold_cmp_multi, ni, false);
        fill(&mut s.fold_ovf, ni, NONE);
        fill(&mut s.skip_inst, ni, false);
        fill(&mut s.res_relay_n, ni, 0);
        fill(&mut s.res_relayed_load, ni, false);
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

    fn emit_vec_minmax(self: &mut Self, mf: &mut m::MirFn, dst: u32, lo: bool, sg: bool, eb: u32, va: u32, vb: u32) {
        if eb == 1 && !sg {
            self.emit_vec_bin(ast::pick(lo, m::FP_PMINUB, m::FP_PMAXUB), dst, va, vb);
            return;
        }
        if eb == 2 && sg {
            self.emit_vec_bin(ast::pick(lo, m::FP_PMINSW, m::FP_PMAXSW), dst, va, vb);
            return;
        }
        let cond = if lo {
            ast::pick(sg, C_SLT, C_ULT)
        } else {
            ast::pick(sg, C_SGT, C_UGT)
        };
        let mask = mf.new_vreg(true);
        self.emit_vec_cmp(mf, mask, eb, cond, va, vb);
        let t1 = mf.new_vreg(true);
        self.emit_vec_bin(m::FP_PAND, t1, mask, va);
        let t2 = mf.new_vreg(true);
        self.emit_vec_bin(m::FP_PANDN, t2, mask, vb);
        self.emit_vec_bin(m::FP_POR, dst, t1, t2);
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

    fn ensure_i128_tmp(self: &mut Self, cr: &mut place::Core) u32 {
        if self.i128_tmp_off == NONE {
            self.i128_tmp_off = cr.slot_alloc(16, 16);
        }
        return self.i128_tmp_off;
    }

    const fn dies_at(self: &Self, v: Value, i: u32) bool {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        return self.last_use[v as usize] == i;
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
    const fn edge_has_copies(self: &Self, b: &Body, edge: u32) bool {
        let nargs = b.edge_nargs(edge);
        if nargs == 0 {
            return false;
        }
        let tgt = b.edge_target(edge);
        let tb = b.blocks[tgt as usize];
        for k in 0..nargs {
            let p_idx = (tb.param_start + k) as usize;
            let dst = self.param_vreg[p_idx];
            let arg = b.edge_arg(edge, k);
            let src = self.use_vreg(arg);
            if dst != src {
                return true;
            }
            if (b.params[p_idx] == T_I128 || is_vec32(b.params[p_idx])) && self.param_vreg_hi[p_idx] != self.use_vreg_hi(
                arg,
            ) {
                return true;
            }
        }
        return false;
    }

    // Emit parallel block-parameter copies for `edge` with cycle breaking via fresh temp vregs.
    fn emit_edge_copies(self: &mut Self, b: &Body, mf: &mut m::MirFn, edge: u32) {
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
        for k in 0..nargs {
            let p_idx = (tb.param_start + k) as usize;
            let dst = self.param_vreg[p_idx];
            let arg = b.edge_arg(edge, k);
            let ty = b.params[p_idx];
            if ty == T_I128 || is_vec32(ty) {
                let sl = self.use_vreg(arg);
                let sh = self.use_vreg_hi(arg);
                let dh = self.param_vreg_hi[p_idx];
                let fp_pair = is_vec32(ty);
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
    fn edge_target_or_tramp(self: &mut Self, b: &Body, mf: &mut m::MirFn, edge: u32, freq: u32, depth: u16) u32 {
        let real_tgt = self.lir_to_sb[b.edge_target(edge) as usize];
        if !self.edge_has_copies(b, edge) {
            return real_tgt;
        }
        let saved_sb = self.cur_sb;
        let tramp = self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord);
        // Save current block's hi? No: caller calls this AFTER finishing current block OR we build trampolines after end_sb!
        self.begin_sb(tramp);
        self.emit_edge_copies(b, mf, edge);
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
        let mut br_sel_uses = Vector::<u32>::new();
        fill(&mut br_sel_uses, ni, 0);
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
                    if v == VNONE || (v & VPARAM) != 0 {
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
                    if rot.amt != VNONE && rot.src != VNONE && (rot.src & (VPARAM | VFLAG)) == 0 && def_blk[rot.src as usize] == k && self.use_cnt[rot.src as usize] == 1 {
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
        // Pass 2c: BMI1 `bls_parts` (`x & (x - 1)`, `x ^ (x - 1)`, `x & -x`) and `ANDN` (`!a & b`).
        if cfg.cpu.bmi1 {
            for q in 0..cr.lv.order.len() {
                let k = cr.lv.order[q];
                let bk = b.blocks[k as usize];
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    if t.op != O_AND && t.op != O_XOR || self.skip_inst[i as usize] || type_bits(t.ty, 8) < 32 || t.ty == T_I128 || is_xmm16_vec(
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
                    }
                }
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
                    let safe_flags = !is_ret_store && !is_sroa_shift && (uop == O_ICONST || uop == O_FCONST || uop == O_SLOTADDR || uop == O_SYMADDR || uop == O_LOAD || uop == O_STORE || uop == O_TRUNC || uop == O_ZEXT || uop == O_SEXT && ut.ty != T_I128 || uop == O_PTRTOINT || uop == O_INTTOPTR || uop == O_ASSUME || uop == O_PTRADD && (ut.b == VNONE || {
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
                if ct.op != O_ICMP || self.fold_cmp[c as usize] != NONE || self.fold_cmp_multi[c as usize] || self.skip_inst[c as usize] || self.use_cnt[c as usize] < 2 || self.use_cnt[c as usize] > 4 || br_sel_uses[c as usize] != self.use_cnt[c as usize] || b.type_of(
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
        // Pass 3d: elide redundant `& (bits - 1)` shift-count masks (x86-64 `shl/shr/sar` and
        // BMI2 `shlx/shrx/sarx` mask the count by 31/63 in hardware).
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_SHL && t.op != O_LSHR && t.op != O_ASHR || self.skip_inst[i as usize] || t.ty == T_I128 || is_xmm16_vec(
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
                            if base_v != VNONE && (base_v & VFLAG) == 0 && type_bits(b.type_of(base_v), 8) >= 8 {
                                self.skip_inst[cur as usize] = true;
                                if cast_i != NONE {
                                    self.skip_inst[cast_i as usize] = true;
                                }
                            }
                        }
                    }
                }
            }
        }
        // Pass 4: single-use non-volatile scalar O_LOAD folding into same-block ALU/CMP/IMUL/EXT/FP/CMOV/BR.
        for q in 0..cr.lv.order.len() {
            let bk = b.blocks[cr.lv.order[q] as usize];
            for l in bk.start..bk.start + bk.len {
                let lt = b.insts[l as usize];
                if lt.op != O_LOAD || (lt.aux & MEM_VOLATILE) != 0 || self.use_cnt[l as usize] != 1 || self.res_relayed_load[l as usize] || self.res_sroa_load_slot[l as usize] != NONE || is_vec(
                    lt.ty,
                ) || lt.ty == T_I128 {
                    continue;
                }
                let lsz = type_bytes(lt.ty, 8);
                let lfp = is_float(lt.ty);
                let lim = (l + 1 + LDOP_WIN).min(bk.start + bk.len);
                let mut found: u32 = NONE;
                for u in l + 1..lim {
                    let ut = b.insts[u as usize];
                    let sel_ovf = ut.op == O_SELECT && (ut.a & VFLAG) != 0 && self.fold_ovf[(ut.a & ~VFLAG) as usize] == u;
                    if !self.skip_inst[u as usize] && !sel_ovf && inst_can_fold_load(ut, l, lsz, lfp, &self.fold_load) && !(ut.op == O_BR && edge_uses_val(
                        b,
                        ut,
                        l,
                    )) {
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
    }

    // Emit comparison for O_ICMP `ci` and return x64 condition code `CC_*`.
    fn emit_icmp(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, ci: u32) u32 {
        let b = cr.b();
        let t = b.insts[ci as usize];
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
        if (cond & (VPARAM | VFLAG)) == 0 && cond != VNONE && self.skip_inst[cond as usize] && cr.b().insts[cond as usize].op == O_AND {
            let b = cr.b();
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
        let np = b.pool[b.sig as usize];
        let rt = b.pool[b.sig as usize + 2];
        let e0 = b.blocks[0].param_start;
        // 1. SRET pointer (saved directly into a virtual register — zero forced stack slot!).
        if (rt & AGG) != 0 && cr.self_lay.ret.kind == ab::L_SRET {
            let sret_v = self.param_vreg[(e0 + np) as usize];
            self.emit_copy(sret_v, arg_gp(cfg.win, 0), 8, false);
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
                if !agg && b.params[p_idx] == T_I128 {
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
                let (size, _) = ab::size_align(b, pt, 8);
                let off = cr.slot_alloc(ab::align_up(size.max(8), 8), 16);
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
            if loc.kind == ab::L_REG && agg {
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
            let (size, _) = ab::size_align(b, rt, 8);
            let off = cr.slot_alloc(ab::align_up(size.max(8), 8), 16);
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
            cc = ast::pick(signed, x::CC_O, x::CC_B);
        }
        // Fuse overflow flag directly into `i + 1` or materialize via `MI_SETCC`.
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
        let is_tail = is_tail_shape(b, cr, cfg, bk, i, t, &self.call_lay);
        // Step 1: Stack arguments (`L_STACK`, `L_REF_STACK`) and Win64 `L_REF_REG` local copies.
        let mut ref_offs = Vector::<u32>::new();
        fill(&mut ref_offs, np as usize, NONE);
        for k in 0..np {
            let loc = self.call_lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            let pt = b.pool[(sig + 3 + k) as usize];
            let agg = (pt & AGG) != 0;
            if loc.kind == ab::L_STACK {
                let dst_m = MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: loc.off as i32 };
                if agg {
                    let src_m = self.resolve_addr(cr, mf, v, 0);
                    self.copy_mem_inline(mf, dst_m, src_m, loc.size, false);
                } else {
                    let vty = b.type_of(v);
                    if vty == T_I128 {
                        let mut st0 = m::minit(m::MI_STORE, 8);
                        st0.src0 = self.use_vreg(v);
                        st0.base = m::MEM_RSP;
                        st0.disp = loc.off as i32;
                        self.emit(st0);
                        let mut st1 = m::minit(m::MI_STORE, 8);
                        st1.src0 = self.use_vreg_hi(v);
                        st1.base = m::MEM_RSP;
                        st1.disp = loc.off as i32 + 8;
                        self.emit(st1);
                    } else {
                        let vsz = type_bytes(vty, 8) as u8;
                        if is_float(vty) {
                            let mut st = m::minit(m::MI_FP_STORE, vsz);
                            st.src0 = self.use_vreg(v);
                            st.base = m::MEM_RSP;
                            st.disp = loc.off as i32;
                            st.fl |= m::MIF_FP;
                            self.emit(st);
                        } else {
                            let mut imm: i32 = 0;
                            if imm32_of(b, v, vsz as u32 * 8, &mut imm) {
                                let mut sti = m::minit(m::MI_STOREI, vsz);
                                sti.base = m::MEM_RSP;
                                sti.disp = loc.off as i32;
                                sti.imm_idx = mf.push_imm(imm);
                                self.emit(sti);
                            } else {
                                let mut st = m::minit(m::MI_STORE, vsz);
                                st.src0 = self.use_vreg(v);
                                st.base = m::MEM_RSP;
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
                } else {
                    let l = (pt & ~AGG) as usize;
                    let sz = b.pool[l];
                    pass_direct = sz > p.arg_copy && !ab::int128(b, l);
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
                    st.base = m::MEM_RSP;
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
                        let tv = mf.new_vreg(true);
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
        if self.call_lay.ret.kind == ab::L_SRET {
            let sret_phys = arg_gp(cfg.win, 0) as u32;
            let sret_ptr = self.use_vreg(b.pool[(t.c + np) as usize]);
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
        let abi_clob = ast::pick(cfg.win, ABI_CLOB_WIN, ABI_CLOB_SYSV);
        let mut clob_mask = abi_clob | arg_mask | ret_mask;
        if !is_ind {
            let callee_sym = b.syms[t.a as usize];
            if place::preserve_most(p, callee_sym, b.pool[sig as usize + 1]) {
                let pm_m = bit(x::RAX) | bit(x::RDX) | bit(m::FP_BASE) | bit(m::FP_BASE + 1) | arg_mask | ret_mask;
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
                            clob_mask &= cm & 0xFFFFFFFFu64 | arg_mask | ret_mask;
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
        let call_idx = mf.calls.len() as u32;
        mf.calls.push(
            m::MirCall {
                sym: ast::pick(is_ind, NONE, t.a),
                ext_kind: 0,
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
        self.emit(ci);
        if is_tail {
            return true;
        }
        mf.called = true;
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
                    let tv = mf.new_vreg(pa.v);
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
                    for j in 0..rn {
                        let li = i + 1 + j;
                        let u = b.insts[li as usize];
                        let pq = place::result_part(&self.call_lay, cr.ptr, u);
                        let (rv_tmp, pa) = ret_tmps[pq as usize];
                        let rsz = if pa.v {
                            type_bytes(u.ty, 8) as u8
                        } else {
                            wsz(type_bits(u.ty, 8))
                        };
                        self.emit_copy(self.inst_vreg[li as usize], rv_tmp, rsz, pa.v);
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
        // Split at median `mid`: if equal -> case_tgts[mid]; else if < -> left_sb; else -> right_sb.
        let mid = lo + count / 2;
        let eq_tgt = case_tgts[mid];
        let cmp_hi = self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord);
        let left_sb = self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord);
        let right_sb = self.alloc_sb(m::NONE_BLK, freq, depth, 0, self.cur_ord);
        // `sb`: test == cases[mid]
        self.emit_switch_cmp(mf, val_v, bits, sz, cases[mid].val);
        self.emit_jcc(x::CC_E, eq_tgt);
        self.emit_jmp(cmp_hi);
        self.end_sb(eq_tgt, cmp_hi);
        // `cmp_hi`: branch unsigned below (<) to left_sb, else right_sb (cases sorted unsigned).
        self.begin_sb(cmp_hi);
        self.emit_switch_cmp(mf, val_v, bits, sz, cases[mid].val);
        self.emit_jcc(x::CC_B, left_sb);
        self.emit_jmp(right_sb);
        self.end_sb(left_sb, right_sb);
        // Recurse left and right.
        self.begin_sb(left_sb);
        self.emit_switch_tree(mf, left_sb, val_v, bits, sz, cases, case_tgts, lo, mid, def_tgt, freq, depth);
        self.begin_sb(right_sb);
        self.emit_switch_tree(mf, right_sb, val_v, bits, sz, cases, case_tgts, mid + 1, hi, def_tgt, freq, depth);
    }

    // Lower `O_SWITCH` into a binary-search decision tree (with deduplicated edge trampolines).
    fn lower_switch(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, t: Inst, freq: u32, depth: u16) {
        let b = cr.b();
        let n = t.aux as u32;
        let def_e = b.switch_edge(t, n);
        let ty = b.type_of(t.a);
        let bits = type_bits(ty, 8);
        let sz = (bits / 8) as u8;
        let val_v = self.use_vreg(t.a);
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
            self.emit_edge_copies(b, mf, def_e);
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
        let def_tgt = self.edge_target_or_tramp(b, mf, def_e, freq, depth);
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
                found = self.edge_target_or_tramp(b, mf, e, freq, depth);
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
    fn lower_ret(self: &mut Self, cr: &mut place::Core, mf: &mut m::MirFn, t: Inst) {
        let b = cr.b();
        let rl = cr.self_lay.ret;
        let rt = b.pool[b.sig as usize + 2];
        let np = b.pool[b.sig as usize];
        let e0 = b.blocks[0].param_start;
        if rl.kind == ab::L_SRET {
            // Return the sret pointer in RAX.
            let sret_v = self.param_vreg[(e0 + np) as usize];
            self.emit_copy(x::RAX, sret_v, 8, false);
            mf.ret_mask |= bit(x::RAX);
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
                        if rv != m::NO_REG {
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
                            if pa.size == 16 {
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
                        let tv = mf.new_vreg(pa.v);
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

const fn inst_can_fold_load(ut: Inst, l: u32, lsz: u32, lfp: bool, fold_load: &Vector<u32>) bool {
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
    if (op == O_ADD || op == O_AND || op == O_OR || op == O_XOR || op == O_MUL) && (lsz == 4 || lsz == 8) {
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
        return true;
    }
    if op == O_SUB && (lsz == 4 || lsz == 8) {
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
    if !is_eligible(cr, cfg) {
        return false;
    }
    mf.clear();
    let b = cr.b();
    let p = cr.p();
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
                    let pq = place::result_part(&rlay, cr.ptr, b.insts[(i + 1 + j) as usize]);
                    if pq == NONE || (pq & (place::HALF_LO | place::HALF_HI)) != 0 {
                        ok = false;
                        break;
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
                        ok = false;
                        break;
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
                        if vty == T_I128 || is_vec(vty) {
                            ok = false;
                            break;
                        }
                        let vsz = type_bytes(vty, 8);
                        let vfp = is_float(vty);
                        let mut hit = NONE;
                        for pq in 0..rl.n as u32 {
                            let pa = cr.self_lay.parts[(rl.p0 + pq) as usize];
                            if pa.v {
                                if t.c == pa.off && vfp && pa.size as u32 == vsz {
                                    hit = pq;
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
                        let bmask: u8 = if pa.v || vsz >= 8 {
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
            let al = 1u32 << (sl.align_log2 as u32).min(4);
            cx.slot_off[s] = cr.slot_alloc(sl.size.max(1), al);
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
            cx.param_vreg[pk as usize] = mf.new_vreg(is_xmm_ty(pty));
            if pty == T_I128 || is_vec32(pty) {
                cx.param_vreg_hi[pk as usize] = mf.new_vreg(is_vec32(pty));
            }
        }
    }
    // Pre-allocate virtual registers for value-producing instructions and used overflow flags.
    for q in 0..n_ord {
        let bk = b.blocks[cr.lv.order[q] as usize];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.ty != T_NONE && !cx.skip_inst[i as usize] && cx.fold_load[i as usize] == NONE && cx.fold_cmp[i as usize] == NONE && !cx.fold_cmp_multi[i as usize] {
                cx.inst_vreg[i as usize] = mf.new_vreg(is_xmm_ty(t.ty));
                if t.ty == T_I128 || is_vec32(t.ty) {
                    cx.inst_vreg_hi[i as usize] = mf.new_vreg(is_vec32(t.ty));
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
                let eb = type_bytes(lane_type(t.ty), 8);
                cx.emit_vec_cmp(mf, cx.inst_vreg[i as usize], eb, t.aux, cx.use_vreg(t.a), cx.use_vreg(t.b));
                continue;
            }
            if op == O_VSEL {
                let vm = cx.use_vreg(t.a);
                let va = cx.use_vreg(t.b);
                let vb = cx.use_vreg(t.c);
                let t1 = mf.new_vreg(true);
                cx.emit_vec_bin(m::FP_PAND, t1, vm, va);
                let t2 = mf.new_vreg(true);
                cx.emit_vec_bin(m::FP_PANDN, t2, vm, vb);
                cx.emit_vec_bin(m::FP_POR, cx.inst_vreg[i as usize], t1, t2);
                continue;
            }
            if op == O_VOP {
                let code = (t.aux & VOP_CODE) as u32;
                let c = (code - core::OP_SIMD) as u8;
                let sg = (t.aux & VOP_SIGNED) != 0;
                if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE {
                    let a0 = b.pool[t.a as usize];
                    let a1 = b.pool[t.a as usize + 1];
                    let eb = type_bytes(lane_type(b.type_of(a0)), 8);
                    let v0 = cx.use_vreg(a0);
                    let v1 = cx.use_vreg(a1);
                    if eb == 1 && (c == core::SIMD_CMP_EQ || c == core::SIMD_CMP_NE) {
                        let tmp = mf.new_vreg(true);
                        cx.emit_vec_bin(m::FP_PCMPEQB, tmp, v0, v1);
                        if c == core::SIMD_CMP_NE {
                            let mv = mf.new_vreg(false);
                            let mut mk = m::minit(m::MI_FP_CVT, 4);
                            mk.sub = m::CVT_PMOVMSKB;
                            mk.dst = mv;
                            mk.src0 = tmp;
                            mk.fl |= m::MIF_FP;
                            cx.emit(mk);
                            let mut xo = m::minit(m::MI_ALU_RI, 4);
                            xo.sub = x::XOR as u8;
                            xo.dst = cx.inst_vreg[i as usize];
                            xo.src0 = mv;
                            xo.imm_idx = mf.push_imm(0xFFFF);
                            xo.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(xo);
                        } else {
                            let mut mk = m::minit(m::MI_FP_CVT, 4);
                            mk.sub = m::CVT_PMOVMSKB;
                            mk.dst = cx.inst_vreg[i as usize];
                            mk.src0 = tmp;
                            mk.fl |= m::MIF_FP;
                            cx.emit(mk);
                        }
                    } else {
                        let cond = if c == core::SIMD_CMP_EQ {
                            C_EQ
                        } else if c == core::SIMD_CMP_NE {
                            C_NE
                        } else if c == core::SIMD_CMP_LT {
                            ast::pick(sg, C_SLT, C_ULT)
                        } else if c == core::SIMD_CMP_GT {
                            ast::pick(sg, C_SGT, C_UGT)
                        } else if c == core::SIMD_CMP_LE {
                            ast::pick(sg, C_SLE, C_ULE)
                        } else {
                            ast::pick(sg, C_SGE, C_UGE)
                        };
                        let mvec = mf.new_vreg(true);
                        cx.emit_vec_cmp(mf, mvec, eb, cond, v0, v1);
                        if eb == 1 {
                            let mut mk = m::minit(m::MI_FP_CVT, 4);
                            mk.sub = m::CVT_PMOVMSKB;
                            mk.dst = cx.inst_vreg[i as usize];
                            mk.src0 = mvec;
                            mk.fl |= m::MIF_FP;
                            cx.emit(mk);
                        } else if eb == 2 {
                            let pk = mf.new_vreg(true);
                            cx.emit_vec_bin(m::FP_PACKSSWB, pk, mvec, mvec);
                            let mv = mf.new_vreg(false);
                            let mut mk = m::minit(m::MI_FP_CVT, 4);
                            mk.sub = m::CVT_PMOVMSKB;
                            mk.dst = mv;
                            mk.src0 = pk;
                            mk.fl |= m::MIF_FP;
                            cx.emit(mk);
                            let mut an = m::minit(m::MI_ALU_RI, 4);
                            an.sub = x::AND as u8;
                            an.dst = cx.inst_vreg[i as usize];
                            an.src0 = mv;
                            an.imm_idx = mf.push_imm(0xFF);
                            an.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(an);
                        } else {
                            let mut mk = m::minit(m::MI_FP_CVT, 4);
                            mk.sub = ast::pick(eb == 8, m::CVT_MOVMSKPD, m::CVT_MOVMSKPS);
                            mk.dst = cx.inst_vreg[i as usize];
                            mk.src0 = mvec;
                            mk.fl |= m::MIF_FP;
                            cx.emit(mk);
                        }
                    }
                } else if c == core::SIMD_MIN || c == core::SIMD_MAX {
                    let v0 = cx.use_vreg(b.pool[t.a as usize]);
                    let v1 = cx.use_vreg(b.pool[t.a as usize + 1]);
                    let eb = type_bytes(lane_type(t.ty), 8);
                    cx.emit_vec_minmax(mf, cx.inst_vreg[i as usize], c == core::SIMD_MIN, sg, eb, v0, v1);
                } else if c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX {
                    let a0 = b.pool[t.a as usize];
                    let eb = type_bytes(lane_type(b.type_of(a0)), 8);
                    let v0 = cx.use_vreg(a0);
                    let lo = c == core::SIMD_REDUCE_MIN;
                    if eb == 8 {
                        let g0 = mf.new_vreg(false);
                        let mut ex0 = m::minit(m::MI_FP_CVT, 8);
                        ex0.sub = m::CVT_XMM_GP;
                        ex0.dst = g0;
                        ex0.src0 = v0;
                        ex0.fl |= m::MIF_FP;
                        cx.emit(ex0);
                        let sh = mf.new_vreg(true);
                        cx.emit_vec_shuf(m::FP_PSHUFD, sh, v0, 0x4E);
                        let g1 = mf.new_vreg(false);
                        let mut ex1 = m::minit(m::MI_FP_CVT, 8);
                        ex1.sub = m::CVT_XMM_GP;
                        ex1.dst = g1;
                        ex1.src0 = sh;
                        ex1.fl |= m::MIF_FP;
                        cx.emit(ex1);
                        let mut cmp = m::minit(m::MI_CMP_RR, 8);
                        cmp.src0 = g1;
                        cmp.src1 = g0;
                        cmp.fl |= m::MIF_WFLAGS;
                        cx.emit(cmp);
                        let mut cmv = m::minit(m::MI_CMOV_RR, 8);
                        cmv.sub = if lo {
                            ast::pick(sg, x::CC_L, x::CC_B)
                        } else {
                            ast::pick(sg, x::CC_G, x::CC_A)
                        } as u8;
                        cmv.dst = cx.inst_vreg[i as usize];
                        cmv.src0 = g0;
                        cmv.src1 = g1;
                        cmv.fl |= m::MIF_TIED | m::MIF_RFLAGS;
                        cx.emit(cmv);
                    } else {
                        let s1 = mf.new_vreg(true);
                        cx.emit_vec_shuf(m::FP_PSHUFD, s1, v0, 0x4E);
                        let mut acc = mf.new_vreg(true);
                        cx.emit_vec_minmax(mf, acc, lo, sg, eb, s1, v0);
                        if eb <= 4 {
                            let s2 = mf.new_vreg(true);
                            cx.emit_vec_shuf(m::FP_PSHUFD, s2, acc, 0xB1);
                            let a2 = mf.new_vreg(true);
                            cx.emit_vec_minmax(mf, a2, lo, sg, eb, acc, s2);
                            acc = a2;
                        }
                        if eb <= 2 {
                            let s3 = mf.new_vreg(true);
                            cx.emit_vec_shuf(m::FP_PSHUFLW, s3, acc, 0xB1);
                            let a3 = mf.new_vreg(true);
                            cx.emit_vec_minmax(mf, a3, lo, sg, eb, acc, s3);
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
                            cx.emit(sh);
                            let a4 = mf.new_vreg(true);
                            cx.emit_vec_minmax(mf, a4, lo, sg, eb, acc, s4);
                            acc = a4;
                        }
                        let mut ex = m::minit(m::MI_FP_CVT, 4);
                        ex.sub = m::CVT_XMM_GP;
                        ex.dst = cx.inst_vreg[i as usize];
                        ex.src0 = acc;
                        ex.fl |= m::MIF_FP;
                        cx.emit(ex);
                    }
                } else {
                    // SIMD_REDUCE_OR / AND / XOR / ADD / ADD_TREE on 16B integer vector.
                    let a0 = b.pool[t.a as usize];
                    let eb = type_bytes(lane_type(b.type_of(a0)), 8);
                    let v0 = cx.use_vreg(a0);
                    let rsub = if c == core::SIMD_REDUCE_OR {
                        m::FP_POR
                    } else if c == core::SIMD_REDUCE_AND {
                        m::FP_PAND
                    } else if c == core::SIMD_REDUCE_XOR {
                        m::FP_PXOR
                    } else if eb == 2 {
                        m::FP_PADDW
                    } else if eb == 4 {
                        m::FP_PADDD
                    } else {
                        m::FP_PADDQ
                    };
                    let s1 = mf.new_vreg(true);
                    cx.emit_vec_shuf(m::FP_PSHUFD, s1, v0, 0x4E);
                    let mut acc = mf.new_vreg(true);
                    cx.emit_vec_bin(rsub, acc, s1, v0);
                    if eb <= 4 {
                        let s2 = mf.new_vreg(true);
                        cx.emit_vec_shuf(m::FP_PSHUFD, s2, acc, 0xB1);
                        let a2 = mf.new_vreg(true);
                        cx.emit_vec_bin(rsub, a2, acc, s2);
                        acc = a2;
                    }
                    if eb <= 2 {
                        let s3 = mf.new_vreg(true);
                        cx.emit_vec_shuf(m::FP_PSHUFLW, s3, acc, 0xB1);
                        let a3 = mf.new_vreg(true);
                        cx.emit_vec_bin(rsub, a3, acc, s3);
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
                        cx.emit(sh);
                        let a4 = mf.new_vreg(true);
                        cx.emit_vec_bin(rsub, a4, acc, s4);
                        acc = a4;
                    }
                    let mut ex = m::minit(m::MI_FP_CVT, ast::pick(eb == 8, 8u8, 4u8));
                    ex.sub = m::CVT_XMM_GP;
                    ex.dst = cx.inst_vreg[i as usize];
                    ex.src0 = acc;
                    ex.fl |= m::MIF_FP;
                    cx.emit(ex);
                }
                continue;
            }
            if op == O_WCONST {
                let lo = b.words[t.a as usize];
                let hi = b.words[t.a as usize + 1];
                if t.ty == T_I128 {
                    cx.emit_movi(mf, cx.inst_vreg[i as usize], lo as i64, 8, true);
                    cx.emit_movi(mf, cx.inst_vreg_hi[i as usize], hi as i64, 8, true);
                    continue;
                }
                let mut ins = m::minit(m::MI_FP_MOVI, 16);
                ins.dst = cx.inst_vreg[i as usize];
                ins.imm_idx = mf.push_imm(lo as i64);
                let _ = mf.push_imm(hi as i64);
                ins.fl |= m::MIF_FP | m::MIF_REMAT;
                mf.vreg_remat[(ins.dst - m::VREG_BASE) as usize] = true;
                cx.emit(ins);
                if is_vec32(t.ty) {
                    let lo2 = b.words[t.a as usize + 2];
                    let hi2 = b.words[t.a as usize + 3];
                    let mut ins2 = m::minit(m::MI_FP_MOVI, 16);
                    ins2.dst = cx.inst_vreg_hi[i as usize];
                    ins2.imm_idx = mf.push_imm(lo2 as i64);
                    let _ = mf.push_imm(hi2 as i64);
                    ins2.fl |= m::MIF_FP | m::MIF_REMAT;
                    mf.vreg_remat[(ins2.dst - m::VREG_BASE) as usize] = true;
                    cx.emit(ins2);
                }
                continue;
            }
            if op == O_SPLAT {
                let lt = lane_type(t.ty);
                let eb = type_bytes(lt, 8) as u8;
                let mut cv: u64 = 0;
                if !is_float(lt) && lv::const_of(b, t.a, &mut cv) && cv == 0 {
                    let mut ins = m::minit(m::MI_FP_MOVI, 16);
                    ins.dst = cx.inst_vreg[i as usize];
                    ins.imm_idx = mf.push_imm(0);
                    let _ = mf.push_imm(0);
                    ins.fl |= m::MIF_FP | m::MIF_REMAT;
                    mf.vreg_remat[(ins.dst - m::VREG_BASE) as usize] = true;
                    cx.emit(ins);
                    if is_vec32(t.ty) {
                        let mut ins2 = m::minit(m::MI_FP_MOVI, 16);
                        ins2.dst = cx.inst_vreg_hi[i as usize];
                        ins2.imm_idx = mf.push_imm(0);
                        let _ = mf.push_imm(0);
                        ins2.fl |= m::MIF_FP | m::MIF_REMAT;
                        mf.vreg_remat[(ins2.dst - m::VREG_BASE) as usize] = true;
                        cx.emit(ins2);
                    }
                    continue;
                }
                let mut ins = m::minit(m::MI_FP_CVT, eb);
                ins.sub = ast::pick(is_float(lt), m::CVT_SPLAT_FP, m::CVT_SPLAT_GP);
                ins.scale = eb;
                ins.dst = cx.inst_vreg[i as usize];
                ins.src0 = cx.use_vreg(t.a);
                ins.fl |= m::MIF_FP;
                cx.emit(ins);
                if is_vec32(t.ty) {
                    cx.emit_copy(cx.inst_vreg_hi[i as usize], cx.inst_vreg[i as usize], 16, true);
                }
                continue;
            }
            if op == O_VINSERT {
                let eb = type_bytes(lane_type(t.ty), 8) as u8;
                if is_vec32(t.ty) {
                    let half = 16u32 / eb as u32;
                    let lane = t.aux as u32;
                    let slo = cx.use_vreg(t.a);
                    let shi = cx.use_vreg_hi(t.a);
                    let dlo = cx.inst_vreg[i as usize];
                    let dhi = cx.inst_vreg_hi[i as usize];
                    let mut ins = m::minit(m::MI_FP_ALU_RR, eb);
                    ins.sub = m::FP_PINSR;
                    ins.src1 = cx.use_vreg(t.b);
                    ins.fl |= m::MIF_FP | m::MIF_TIED;
                    if lane < half {
                        ins.dst = dlo;
                        ins.src0 = slo;
                        ins.disp = lane as i32;
                        cx.emit(ins);
                        cx.emit_copy(dhi, shi, 16, true);
                    } else {
                        cx.emit_copy(dlo, slo, 16, true);
                        ins.dst = dhi;
                        ins.src0 = shi;
                        ins.disp = (lane - half) as i32;
                        cx.emit(ins);
                    }
                    continue;
                }
                let mut ins = m::minit(m::MI_FP_ALU_RR, eb);
                ins.sub = m::FP_PINSR;
                ins.dst = cx.inst_vreg[i as usize];
                ins.src0 = cx.use_vreg(t.a);
                ins.src1 = cx.use_vreg(t.b);
                ins.disp = t.aux;
                ins.fl |= m::MIF_FP | m::MIF_TIED;
                cx.emit(ins);
                continue;
            }
            if op == O_VEXTRACT {
                let eb = type_bytes(t.ty, 8) as u8;
                let half = 16u32 / eb as u32;
                let raw_lane = t.aux as u32;
                let is_hi = is_vec32(b.type_of(t.a)) && raw_lane >= half;
                let lane = if is_hi {
                    raw_lane - half
                } else {
                    raw_lane
                };
                let vec = if is_hi {
                    cx.use_vreg_hi(t.a)
                } else {
                    cx.use_vreg(t.a)
                };
                let dst = cx.inst_vreg[i as usize];
                if lane == 0 && (eb == 4 || eb == 8) {
                    let mut ex = m::minit(m::MI_FP_CVT, eb);
                    ex.sub = m::CVT_XMM_GP;
                    ex.dst = dst;
                    ex.src0 = vec;
                    ex.fl |= m::MIF_FP;
                    cx.emit(ex);
                } else if eb == 2 || cfg.cpu.sse41 {
                    let mut ex = m::minit(m::MI_FP_CVT, eb);
                    ex.sub = m::CVT_VEXTRACT;
                    ex.dst = dst;
                    ex.src0 = vec;
                    ex.disp = lane as i32;
                    ex.fl |= m::MIF_FP;
                    cx.emit(ex);
                } else {
                    let imm = if eb == 8 {
                        2 * lane | 2 * lane + 1 << 2
                    } else {
                        lane
                    };
                    let tmp = mf.new_vreg(true);
                    cx.emit_vec_shuf(m::FP_PSHUFD, tmp, vec, imm as u8);
                    let mut ex = m::minit(m::MI_FP_CVT, eb);
                    ex.sub = m::CVT_XMM_GP;
                    ex.dst = dst;
                    ex.src0 = tmp;
                    ex.fl |= m::MIF_FP;
                    cx.emit(ex);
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
                        if sc > 0 && (odd == 2 || odd == 3 || odd == 5 || odd == 9) {
                            let k_sc: u8 = if odd == 2 {
                                0
                            } else if odd == 3 {
                                1
                            } else if odd == 5 {
                                2
                            } else {
                                3
                            };
                            let sv = mf.new_vreg(false);
                            cx.emit_lea(mf, sv, MemOp { base: idx64, idx: idx64, scale: k_sc, disp: 0 }, false);
                            cx.emit_lea(mf, dst, MemOp { base: b_reg, idx: sv, scale: p as u8, disp: b_disp }, false);
                        } else if (sc & sc - 1) == 0 {
                            let sh = sc.trailing_zeros() as u32 - 3;
                            let sv = mf.new_vreg(false);
                            let mut shi = m::minit(m::MI_SHIFT_RI, 8);
                            shi.sub = x::SHL as u8;
                            shi.dst = sv;
                            shi.src0 = idx64;
                            shi.imm_idx = mf.push_imm(sh);
                            shi.disp = sh as i32;
                            shi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            cx.emit(shi);
                            cx.emit_lea(mf, dst, MemOp { base: b_reg, idx: sv, scale: 3, disp: b_disp }, false);
                        } else {
                            let sv = mf.new_vreg(false);
                            let mut mul = m::minit(m::MI_IMUL_RRI, 8);
                            mul.dst = sv;
                            mul.src0 = idx64;
                            mul.imm_idx = mf.push_imm(sc);
                            mul.disp = sc as i32;
                            mul.fl |= m::MIF_WFLAGS;
                            cx.emit(mul);
                            cx.emit_lea(mf, dst, MemOp { base: b_reg, idx: sv, scale: 0, disp: b_disp }, false);
                        }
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
                if is_xmm16_vec(t.ty) {
                    let eb = type_bytes(lane_type(t.ty), 8);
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
                    cx.emit_vec_bin(vsub, cx.inst_vreg[i as usize], cx.use_vreg(t.a), cx.use_vreg(t.b));
                    continue;
                }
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
                    let mut i0 = m::minit(m::MI_ALU_RR, 8);
                    i0.sub = aop0;
                    i0.dst = dst_lo;
                    i0.src0 = cx.use_vreg(t.a);
                    i0.src1 = cx.use_vreg(t.b);
                    i0.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    cx.emit(i0);
                    let mut i1 = m::minit(m::MI_ALU_RR, 8);
                    i1.sub = aop1;
                    i1.dst = dst_hi;
                    i1.src0 = cx.use_vreg_hi(t.a);
                    i1.src1 = cx.use_vreg_hi(t.b);
                    i1.fl |= m::MIF_TIED | m::MIF_WFLAGS | ast::pick(op == O_ADD || op == O_SUB, m::MIF_RFLAGS, 0u16);
                    cx.emit(i1);
                    continue;
                }
                let bits = type_bits(t.ty, 8);
                let sz = wsz(bits);
                let aop = alu_of(op);
                let dst = cx.inst_vreg[i as usize];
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
                let sgn = op == O_MULHS;
                let bits = type_bits(t.ty, 8);
                if bits == 64 {
                    let ra = cx.use_vreg(t.a);
                    let rb = cx.use_vreg(t.b);
                    cx.emit_copy(x::RAX, ra, 8, false);
                    let mut mul = m::minit(m::MI_IDIV, 8);
                    mul.sub = ast::pick(sgn, m::DIV_SMUL, m::DIV_UMUL);
                    mul.src0 = rb;
                    mul.fl |= m::MIF_WFLAGS;
                    cx.emit(mul);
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
                // Define RDX immediately before MI_IDIV so greedy RA enforces RDX != div_v (`cqo`/`xor edx,edx` early-clobber).
                cx.emit_movi(mf, x::RDX, 0, 4, false);
                let mut dv = m::minit(m::MI_IDIV, sz);
                dv.sub = dsub;
                dv.src0 = div_v;
                dv.fl |= m::MIF_WFLAGS;
                cx.emit(dv);
                cx.emit_copy(cx.inst_vreg[i as usize], ast::pick(is_div, x::RAX, x::RDX), sz, false);
                continue;
            }
            if op == O_SHL || op == O_LSHR || op == O_ASHR {
                if is_xmm16_vec(t.ty) {
                    let eb = type_bytes(lane_type(t.ty), 8);
                    let amt = lv::vec_shift_amount(b, t);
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
                    sh.dst = cx.inst_vreg[i as usize];
                    sh.src0 = cx.use_vreg(t.a);
                    sh.disp = amt as i32;
                    sh.fl |= m::MIF_TIED | m::MIF_FP;
                    cx.emit(sh);
                    continue;
                }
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
                    if amt == 0 {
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
                if op == O_NOT && is_xmm16_vec(t.ty) {
                    let ones = cx.emit_vec_const16(mf, 0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFFFFFFFFFu64);
                    cx.emit_vec_bin(m::FP_PXOR, cx.inst_vreg[i as usize], cx.use_vreg(t.a), ones);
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
                        bi.sub = m::BIT_CLZ;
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
                        bi.sub = m::BIT_CTZ;
                        bi.dst = dst;
                        bi.src0 = masked;
                        bi.fl |= m::MIF_WFLAGS;
                        cx.emit(bi);
                    } else {
                        let mut bi = m::minit(m::MI_BIT, (bits / 8) as u8);
                        bi.sub = m::BIT_CTZ;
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
                let fp = is_float(t.ty);
                let sz = if fp {
                    type_bytes(t.ty, 8) as u8
                } else if op == O_TRUNC && (t.ty == T_I8 || t.ty == T_I16) {
                    // Narrow truncations only constrain low 8/16 bits (every i8/i16 consumer reads
                    // low 8/16 bits or emits movzbl/movzwl): emit as an 8-byte alias so
                    // `pre_ra_copy_prop` can eliminate the copy and free the duplicate vreg.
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
                if is_float(from) && !is_float(to) {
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
                let from_sz = type_bytes(b.type_of(t.a), 8) as u8;
                let to_sz = type_bytes(t.ty, 8) as u8;
                let dst = cx.inst_vreg[i as usize];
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
                let from_sz = type_bytes(b.type_of(t.a), 8) as u8;
                let to_sz = type_bytes(t.ty, 8) as u8;
                let mut ins = m::minit(m::MI_FP_CVT, to_sz);
                ins.sub = ast::pick(op == O_FPTOSI, m::CVT_F2SI, m::CVT_F2UI);
                ins.scale = from_sz;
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
                let mem = cx.resolve_addr(cr, mf, t.a, t.c as i32);
                if t.ty == T_I128 || is_vec32(t.ty) {
                    let is_v32 = is_vec32(t.ty);
                    let (b_reg, b_idx, b_sc, b_disp) = if mem.base == m::MEM_RIP {
                        let bv = mf.new_vreg(false);
                        cx.emit_lea(mf, bv, mem, false);
                        (bv, m::NO_REG, 0u8, 0i32)
                    } else {
                        (mem.base, mem.idx, mem.scale, mem.disp)
                    };
                    let lop = ast::pick(is_v32, m::MI_FP_LOAD, m::MI_LOAD);
                    let lsz: u8 = ast::pick(is_v32, 16u8, 8u8);
                    let lfl: u16 = ast::pick(is_v32, m::MIF_FP, 0u16);
                    let mut ld0 = m::minit(lop, lsz);
                    ld0.dst = cx.inst_vreg[i as usize];
                    ld0.base = b_reg;
                    ld0.idx = b_idx;
                    ld0.scale = b_sc;
                    ld0.disp = b_disp;
                    ld0.fl |= lfl;
                    cx.emit(ld0);
                    let mut ld1 = m::minit(lop, lsz);
                    ld1.dst = cx.inst_vreg_hi[i as usize];
                    ld1.base = b_reg;
                    ld1.idx = b_idx;
                    ld1.scale = b_sc;
                    ld1.disp = b_disp + lsz as i32;
                    ld1.fl |= lfl;
                    cx.emit(ld1);
                    continue;
                }
                let sz = type_bytes(t.ty, 8) as u8;
                let vol = ast::pick((t.aux & MEM_VOLATILE) != 0, m::MIF_VOLATILE, 0u16);
                let is_fp = is_xmm_ty(t.ty);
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
                        for pq in 0..rl.n as u32 {
                            let pa = cr.self_lay.parts[(rl.p0 + pq) as usize];
                            if pa.v {
                                if t.c == pa.off && vfp && pa.size == vsz {
                                    let dv = mf.new_vreg(true);
                                    cx.emit_copy(dv, cx.use_vreg(t.b), vsz, true);
                                    cx.ret_part_vregs[pq as usize] = dv;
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
                let mem = cx.resolve_addr(cr, mf, t.a, t.c as i32);
                let vty = b.type_of(t.b);
                if vty == T_I128 || is_vec32(vty) {
                    let is_v32 = is_vec32(vty);
                    let (b_reg, b_idx, b_sc, b_disp) = if mem.base == m::MEM_RIP {
                        let bv = mf.new_vreg(false);
                        cx.emit_lea(mf, bv, mem, false);
                        (bv, m::NO_REG, 0u8, 0i32)
                    } else {
                        (mem.base, mem.idx, mem.scale, mem.disp)
                    };
                    let sop = ast::pick(is_v32, m::MI_FP_STORE, m::MI_STORE);
                    let ssz: u8 = ast::pick(is_v32, 16u8, 8u8);
                    let sfl: u16 = ast::pick(is_v32, m::MIF_FP, 0u16);
                    let mut st0 = m::minit(sop, ssz);
                    st0.src0 = cx.use_vreg(t.b);
                    st0.base = b_reg;
                    st0.idx = b_idx;
                    st0.scale = b_sc;
                    st0.disp = b_disp;
                    st0.fl |= sfl;
                    cx.emit(st0);
                    let mut st1 = m::minit(sop, ssz);
                    st1.src0 = cx.use_vreg_hi(t.b);
                    st1.base = b_reg;
                    st1.idx = b_idx;
                    st1.scale = b_sc;
                    st1.disp = b_disp + ssz as i32;
                    st1.fl |= sfl;
                    cx.emit(st1);
                    continue;
                }
                let sz = type_bytes(vty, 8) as u8;
                let vol = ast::pick((t.aux & MEM_VOLATILE) != 0, m::MIF_VOLATILE, 0u16);
                if is_xmm_ty(vty) {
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
                    let use_stub = !cr.rare(i) && !place::cold_abi(
                        p.syms[cfg.sym as usize],
                        p.spell(p.syms[cfg.sym as usize].name),
                    );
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
                    let mut zxmm = m::NO_REG;
                    if use_xmm_zero {
                        zxmm = mf.new_vreg(true);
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
                            let mut st = m::minit(m::MI_FP_STORE, 16);
                            st.src0 = zxmm;
                            st.base = dst_m.base;
                            st.idx = dst_m.idx;
                            st.scale = dst_m.scale;
                            st.disp = dst_m.disp + at as i32;
                            st.fl |= m::MIF_FP;
                            cx.emit(st);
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
                    let mut kv: u64 = 0;
                    let is_zero_val = lv::const_of(b, t.b, &mut kv) && (kv & 0xFF) == 0;
                    let use_stub = !cr.rare(i) && !place::cold_abi(
                        p.syms[cfg.sym as usize],
                        p.spell(p.syms[cfg.sym as usize].name),
                    );
                    cx.emit_copy(a0, va, 8, false);
                    if is_zero_val {
                        cx.emit_movi(mf, a1, 0, 4, false);
                    } else {
                        let vb = mf.new_vreg(false);
                        cx.emit_movzx(vb, cx.use_vreg(t.b), 1, 4);
                        cx.emit_copy(a1, vb, 4, false);
                    }
                    cx.emit_copy(a2, vc, 8, false);
                    let amask = bit(a0) | bit(a1) | bit(a2);
                    let abi_clob = ast::pick(cfg.win, ABI_CLOB_WIN, ABI_CLOB_SYSV);
                    let ek: u8 = if use_stub {
                        ast::pick(is_zero_val, 9u8, 10u8)
                    } else {
                        2u8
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
            if op == O_FENCE {
                if (t.aux & 7) == MO_SEQ_CST {
                    let mut fi = m::minit(m::MI_FENCE, 0);
                    fi.fl |= m::MIF_VOLATILE;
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
                if is_xmm_ty(t.ty) {
                    // Lower FP/vector select via a clean CFG triangle split so every MBlock stays single-exit.
                    let is_v32 = is_vec32(t.ty);
                    let sz: u8 = if is_v32 {
                        16
                    } else {
                        type_bytes(t.ty, 8) as u8
                    };
                    let tv = cx.use_vreg(t.b);
                    let fv = cx.use_vreg(t.c);
                    cx.emit_copy(dst, tv, sz, true);
                    if is_v32 {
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
                    if is_v32 {
                        cx.emit_copy(cx.inst_vreg_hi[i as usize], cx.use_vreg_hi(t.c), 16, true);
                    }
                    cx.emit_jmp(join_sb);
                    cx.end_sb(join_sb, m::NONE_BLK);
                    cx.begin_sb(join_sb);
                } else {
                    let sbits = type_bits(t.ty, 8);
                    let csz = wsz(sbits);
                    let mut imm_b: i32 = 0;
                    let mut imm_c: i32 = 0;
                    if imm32_of(b, t.b, sbits, &mut imm_b) && imm32_of(b, t.c, sbits, &mut imm_c) && (imm_b == 1 && imm_c == 0 || imm_b == 0 && imm_c == 1) {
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
                        let (s0, s1, eff_cc) = if cx.dies_at(t.b, i) && !cx.dies_at(t.c, i) {
                            (cx.use_vreg(t.b), cx.use_vreg(t.c), x::invert(cc))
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
                        abi_clob & 0xFFFF0000u64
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
                continue;
            }
            // ---- Terminators ----
            if op == O_JMP {
                cx.emit_edge_copies(b, mf, t.a);
                let tgt = cx.lir_to_sb[b.edge_target(t.a) as usize];
                cx.emit_jmp(tgt);
                cx.end_sb(tgt, m::NONE_BLK);
                continue;
            }
            if op == O_BR {
                let has_t = cx.edge_has_copies(b, t.b);
                let has_f = cx.edge_has_copies(b, t.c);
                let real_t = cx.lir_to_sb[b.edge_target(t.b) as usize];
                let real_f = cx.lir_to_sb[b.edge_target(t.c) as usize];
                let is_brconj = (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && cx.skip_inst[t.a as usize] && (b.insts[t.a as usize].op == O_OR || b.insts[t.a as usize].op == O_AND);
                if is_brconj {
                    let op_k = b.insts[t.a as usize].op;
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
                        cx.emit_edge_copies(b, mf, t.b);
                        cx.emit_jmp(real_t);
                        cx.end_sb(real_t, m::NONE_BLK);
                    }
                    if has_f {
                        cx.begin_sb(tgt_f);
                        cx.emit_edge_copies(b, mf, t.c);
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
                    cx.emit_edge_copies(b, mf, t.b);
                    cx.emit_jmp(real_t);
                    cx.end_sb(real_t, m::NONE_BLK);
                }
                if has_f {
                    cx.begin_sb(tgt_f);
                    cx.emit_edge_copies(b, mf, t.c);
                    cx.emit_jmp(real_f);
                    cx.end_sb(real_f, m::NONE_BLK);
                }
                continue;
            }
            if op == O_SWITCH {
                cx.lower_switch(cr, mf, t, freq, depth);
                continue;
            }
            if op == O_RET {
                cx.lower_ret(cr, mf, t);
                cx.end_sb(m::NONE_BLK, m::NONE_BLK);
                continue;
            }
            if op == O_PANIC {
                let abi_clob = ast::pick(cfg.win, ABI_CLOB_WIN, ABI_CLOB_SYSV);
                let call_idx = mf.calls.len() as u32;
                mf.calls.push(
                    m::MirCall {
                        sym: t.a, // LIR body message index (`b.msgs[t.a]`)
                        ext_kind: 4, // __sc_panic
                        is_indirect: false,
                        is_tail: false,
                        is_noret: true,
                        has_al: false,
                        al_count: 0,
                        arg_mask: 0,
                        ret_mask: 0,
                        clob_mask: abi_clob,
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
        }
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
        return ins.sub == 0;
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
        if pbk.succ0 != h as u32 || pbk.succ1 != m::NONE_BLK || pbk.hi == pbk.lo || mf.insts[(pbk.hi - 1) as usize].op != m::MI_JMP {
            continue;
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
        if live_gp >= LICM_MAX_GP_LIVE {
            continue;
        }
        // Hoist pure loop-invariant definitions while staying within pressure budget (`<= 12`).
        for b in 0..nb {
            if !in_loop[b] || live_gp >= LICM_MAX_GP_LIVE {
                continue;
            }
            let bk = mf.blocks[b];
            for idx in bk.lo..bk.hi {
                if live_gp >= LICM_MAX_GP_LIVE {
                    break;
                }
                if moved[idx as usize] {
                    continue;
                }
                let ins = mf.insts[idx as usize];
                if is_licm_candidate(mf, idx, ins) {
                    moved[idx as usize] = true;
                    hoist_blk.push(pre);
                    hoist_inst.push(ins);
                    live_gp += 1;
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
            // If the barrier right after `w_hi` reads EFLAGS, keep the last flag-writing inst glued before it.
            let mut eff_hi = w_hi;
            if w_hi < bk.hi && (mf.insts[w_hi as usize].fl & m::MIF_RFLAGS) != 0 {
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

// Intra-block CSE for `MI_SYMADDR` (replaces duplicate RIP-relative symbol loads in the same
// block with `MI_COPY` so Greedy RA coalesces them into one `lea` relocation).
fn pre_ra_cse(mf: &mut m::MirFn) {
    let mut keys = Vector::<u64>::new();
    let mut vals = Vector::<u32>::new();
    let mut changed = false;
    for bi in 0..mf.blocks.len() {
        keys.truncate(0);
        vals.truncate(0);
        let lo = mf.blocks[bi].lo as usize;
        let hi = mf.blocks[bi].hi as usize;
        for i in lo..hi {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::MI_SYMADDR && is_vreg(ins.dst) && ins.disp as usize < mf.syms.len() {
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
            }
        }
    }
    if changed {
        rebuild_vreg_defs(mf);
    }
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
            let is_pure_remat = ins.op == m::MI_MOVI || ins.op == m::MI_FP_MOVI || ins.op == m::MI_SYMADDR && ins.sub == 0 || (ins.op == m::MI_LEA || ins.op == m::MI_LOAD || ins.op == m::MI_FP_LOAD) && ins.idx == m::NO_REG && (ins.base == m::MEM_FB || ins.op == m::MI_LEA && (ins.base == m::MEM_RSP || ins.base == m::MEM_RIP));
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
        }
    }
    if !any {
        return;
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
                if v >= nv || sink_kind[v] == 0 {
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
    let nb = mf.blocks.len();
    let nv = mf.nvregs as usize;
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
    for q in 0..mf.jtbls.len() {
        let jt = mf.jtbls[q];
        let in_warm = jt.def_blk != m::NONE_BLK && jt.def_blk as usize < first_after;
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
    // Collect single-region warm-defined vregs used inside `after`, and whether they are
    // defined solely in block 0 (entry params/consts that dominate every `after` entry).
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
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if is_vreg(ins.dst) {
                let v = (ins.dst - m::VREG_BASE) as usize;
                if is_a {
                    def_after[v] = true;
                } else {
                    def_warm[v] = true;
                    if b != 0 {
                        def_warm_non0[v] = true;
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
    let gp_cap: usize = if cfg.win {
        5usize
    } else {
        7usize
    };
    let fp_cap: usize = if cfg.win {
        4usize
    } else {
        12usize
    };
    let mut n_gp: usize = 0;
    let mut n_fp: usize = 0;
    let mut any_non0: bool = false;
    let mut is_split_v = Vector::<bool>::new();
    fill(&mut is_split_v, nv, false);
    for v in 0..nv {
        if def_warm[v] && !def_after[v] && use_after[v] && !mf.vreg_remat[v] {
            is_split_v[v] = true;
            if def_warm_non0[v] {
                any_non0 = true;
            }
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
        6
    } else {
        8
    };
    let max_warm_fp: i32 = if cfg.win {
        5
    } else {
        14
    };
    let mut cur_gp: i32 = 0;
    let mut cur_fp: i32 = 0;
    for i in 0..warm_end + 1 {
        cur_gp += d_gp[i];
        cur_fp += d_fp[i];
        if cur_gp > max_warm_gp || cur_fp > max_warm_fp {
            return;
        }
    }
    if n_gp + n_fp == 0 {
        mf.shrink_split = true;
        return;
    }
    // Determine which `after` blocks can reach any read of a split vreg (so cold panic/trap
    // targets that never read warm vregs do not require boundary copies or block splitting).
    let mut reach_use = Vector::<bool>::new();
    fill(&mut reach_use, nb, false);
    for b in first_after..nb {
        let bk = mf.blocks[b];
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            let hit = is_vreg(ins.src0) && is_split_v[(ins.src0 - m::VREG_BASE) as usize] || is_vreg(ins.src1) && is_split_v[(ins.src1 - m::VREG_BASE) as usize] || is_vreg(
                ins.base,
            ) && is_split_v[(ins.base - m::VREG_BASE) as usize] || is_vreg(ins.idx) && is_split_v[(ins.idx - m::VREG_BASE) as usize];
            if hit {
                reach_use[b] = true;
                break;
            }
        }
    }
    for _iter in 0..nb {
        let mut chg = false;
        let mut b = nb;
        while b > first_after {
            b -= 1;
            if reach_use[b] {
                continue;
            }
            let s0 = mf.blocks[b].succ0;
            let s1 = mf.blocks[b].succ1;
            if s0 != m::NONE_BLK && reach_use[s0 as usize] || s1 != m::NONE_BLK && reach_use[s1 as usize] {
                reach_use[b] = true;
                chg = true;
            }
        }
        for q in 0..mf.jtbls.len() {
            let jt = mf.jtbls[q];
            if jt.def_blk == m::NONE_BLK || jt.def_blk as usize < first_after || reach_use[jt.def_blk as usize] {
                continue;
            }
            for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
                if reach_use[mf.jt_targets[k as usize] as usize] {
                    reach_use[jt.def_blk as usize] = true;
                    chg = true;
                    break;
                }
            }
        }
        if !chg {
            break;
        }
    }
    let mut place_split = Vector::<bool>::new();
    fill(&mut place_split, nb, false);
    let mut n_place: usize = 0;
    for b in first_after..nb {
        if is_entry[b] && reach_use[b] {
            if has_after_pred[b] {
                return;
            }
            place_split[b] = true;
            n_place += 1;
        }
    }
    if n_place == 0 || n_place > 1 && any_non0 {
        return;
    }
    let mut split_map = Vector::<u32>::new();
    fill(&mut split_map, nv, m::NO_REG);
    let mut splits = Vector::<(u32, u32)>::new();
    for v in 0..nv {
        if is_split_v[v] {
            let vc = mf.new_vreg(mf.vreg_fp[v]);
            split_map[v] = vc;
            splits.push((m::VREG_BASE + v as u32, vc));
        }
    }
    // Rebuild `mf.insts` inserting non-coalescable boundary copies at every `place_split` entry
    // and rewriting all `after` reads to the cold clones so `warm` stays CSR-free.
    let mut new_insts = Vector::<m::MInst>::with_capacity(mf.insts.len() + splits.len() * n_place);
    for b in 0..nb {
        let bk = mf.blocks[b];
        let new_lo = new_insts.len() as u32;
        if place_split[b] {
            let line0 = if bk.lo < bk.hi {
                mf.insts[bk.lo as usize].line_idx
            } else {
                0u16
            };
            for s in 0..splits.len() {
                let (vw, vc) = splits[s];
                let fp = mf.vreg_fp[(vw - m::VREG_BASE) as usize];
                let mut cp = m::minit(m::MI_COPY, 8);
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
    fill(&mut def_cnt, nv, 0);
    fill(&mut def_idx, nv, m::NO_REG);
    for i in 0..ni {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if is_vreg(ins.dst) {
            let v = (ins.dst - m::VREG_BASE) as usize;
            def_cnt[v] += 1;
            def_idx[v] = i as u32;
        }
    }
    let mut alias = Vector::<u32>::new();
    fill(&mut alias, nv, m::NO_REG);
    let mut any = false;
    for i in 0..ni {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 || ins.op != m::MI_COPY || (ins.fl & m::MIF_NO_COALESCE) != 0 {
            continue;
        }
        if !is_vreg(ins.dst) || !is_vreg(ins.src0) || ins.dst == ins.src0 {
            continue;
        }
        let vd = (ins.dst - m::VREG_BASE) as usize;
        let vs = (ins.src0 - m::VREG_BASE) as usize;
        if def_cnt[vd] != 1 || def_cnt[vs] != 1 || mf.vreg_fp[vd] != mf.vreg_fp[vs] {
            continue;
        }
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
        alias[vd] = ins.src0;
        mf.insts.index_mut(i).fl |= m::MIF_DEAD;
        any = true;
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
    fill(&mut use_blk, nv, m::NONE_BLK);
    fill(&mut last_use, nv, 0);
    fill(&mut multi_blk, nv, false);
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
    fill(&mut def_blk, nv, m::NONE_BLK);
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
            let v0_dies = !multi_blk[v0] && def_blk[v0] == b as u32 && use_blk[v0] == b as u32 && last_use[v0] == i as u32;
            let v1_dies = !multi_blk[v1] && def_blk[v1] == b as u32 && use_blk[v1] == b as u32 && last_use[v1] == i as u32;
            if !v0_dies && v1_dies {
                let tmp = ins.src0;
                ins.src0 = ins.src1;
                ins.src1 = tmp;
                mf.insts[i] = ins;
            }
        }
    }
}

/// Run pre-RA virtual-register optimizations (DCE, copy-prop, CSE, remat sinking, pressure-bounded MachineLICM, scheduling, commute-swap, two-addr, shrink split).
pub(package) fn pre_ra_opt(mf: &mut m::MirFn, cfg: &m::MirCfg) {
    pre_ra_dce(mf);
    pre_ra_copy_prop(mf);
    pre_ra_cse(mf);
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
            m::MI_STOREI => {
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
            m::MI_ALU_RI | m::MI_UNARY | m::MI_SHIFT_RI | m::MI_IMUL_RRI | m::MI_BIT | m::MI_FP_CVT => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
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
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, x::RAX);
                if ins.sub != m::DIV_UMUL && ins.sub != m::DIV_SMUL {
                    push_rd(&mut ri, x::RDX);
                }
                push_wr(&mut ri, x::RAX);
                push_wr(&mut ri, x::RDX);
                ri.clob = bit(x::RAX) | bit(x::RDX);
            },
            m::MI_FP_ALU_RR => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                if ins.sub <= m::FP_DIV && ri.nrd >= 2 && is_vreg(ri.rd[1]) {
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
                ri.fix_rd = mc.arg_mask & 0xFFFFFFFFu64;
                ri.fix_wr = mc.ret_mask & 0xFFFFFFFFu64;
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
                ri.fix_rd = mf.ret_mask & 0xFFFFFFFFu64;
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
