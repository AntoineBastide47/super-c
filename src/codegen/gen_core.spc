// Shared native code generation engines used by both `target::a64gen` and `target::x64gen` via
// zero-cost monomorphized `NativeGen` hooks over `place::Core`.
import lir::ir as *;
import lir::switches as sws;
import ir::core as core;
import codegen::live as lv;
import codegen::abi as ab;
import codegen::obj as ob;
import codegen::place;
import codegen::place as *;
import ast::ast as ast;
import target::intrin as intrin;

/// A branch condition: `kind == 0` for flags (`cc`), or a target-specific register test (`a64gen`: cbz/tbz).
pub(package) struct BTest {
    pub(package) kind: u8,
    pub(package) cc: u32,
    pub(package) reg: u32,
}

extend BTest as Copy {}

/// Inline assembly operand classes shared by `a64gen` and `x64gen`.
pub(package) const AK_GP: u8 = 0;
pub(package) const AK_FP: u8 = 1;
pub(package) const AK_MEM: u8 = 2;
pub(package) const AK_IMM: u8 = 3;

/// Target hooks driving the shared native codegen engines.
pub(package) interface NativeGen {
    fn alloc(self: &mut Self, vreg: bool) u8;
    fn seg_take(self: &mut Self, x: u32) u8;
    fn def(self: &mut Self, v: Value) u8;
    fn reg(self: &mut Self, v: Value) u8;
    fn call_layout(self: &mut Self, t: Inst);
    fn lay_index(self: &mut Self, t: Inst) usize;
    fn frame_moves(self: &Self) bool;
    fn entry_code(self: &mut Self, e: u32) u32;
    fn ends_jump(self: &Self, q: u32) bool;
    fn begin_inst(self: &mut Self, i: u32);
    fn end_inst(self: &mut Self);
    fn inst(self: &mut Self, i: u32) bool;
    fn keeps_saved(self: &mut Self, i: u32) bool;
    fn save_scratch(self: &mut Self, i: u32) usize;
    fn restore_scratch(self: &mut Self, n: usize);
    fn cold_text(self: &Self) str<'static>;
    fn switch_term(self: &mut Self, t: Inst);
    fn forget_caller_saved(self: &mut Self);
    fn spill_around_call(self: &mut Self, keep: &Vector<u32>, back: bool);
    fn relay_result(self: &mut Self, i: u32);
    fn entry_flush(self: &mut Self, first: u32);
    fn tmp(self: &mut Self, vreg: bool) u8;
    fn need(self: &mut Self, i: u32) u32;
    fn remat_inst(self: &Self, v: Value) bool;
    fn gp_arg_x(self: &Self, k: u32) u8;
    fn elide_jump_x(self: &mut Self, q: u32, k: u32);
    fn block_enter_x(self: &mut Self, k: u32);
    fn skip_inst_x(self: &mut Self, i: u32) bool;
    fn mov_imm_32_x(self: &mut Self, r: u8, v: u64);
    fn ext_reg_x(self: &mut Self, signed: bool, bits: u32, dst: u8, src: u8);
    fn part_mem_x(self: &mut Self, load: bool, pa: ab::Part, base: u8, off: i64);
    fn copy_mem_x(self: &mut Self, db: u8, doff: i64, sb: u8, soff: i64, sz: u32);
    fn addr_x(self: &mut Self, v: Value, off: i32) (u8, i64);
    fn load_at_x(self: &mut Self, ty: u8, dst: u8, base: u8, off: i64);
    fn store_at_x(self: &mut Self, ty: u8, src: u8, base: u8, off: i64);
    fn save_slot_x(self: &mut Self, r: u8, off: i64, store: bool);
    fn lea_sp_x(self: &mut Self, dst: u8, off: i64);
    fn land_stub_x(self: &mut Self, pos: u32);
    fn call_sym_x(self: &mut Self, name: str);
    fn ret_span_hi_x(self: &mut Self, q: u32, v: Value);
    fn kept_low_x(self: &Self, r: u8, x: u32) bool;
    fn block_aux_x(self: &Self, i: u32) bool;
    fn swap_ecode_x(self: &mut Self, enter: bool) u32;
    fn span_join_x(self: &mut Self, r0: u8, r1: u8);
    fn pin_part_x(self: &mut Self, p: u32, r: u8);
    fn pass_blocked_x(self: &Self, start: u32, i: u32) bool;
    fn invert_btest_x(self: &Self, t: BTest) BTest;
    fn cbranch_x(self: &mut Self, t: BTest, k: u32);
    fn branch_over_x(self: &mut Self, t: BTest, k: u32, e: u32);
    fn branch_both_x(self: &mut Self, t: BTest, tt: u32, tf: u32, et: u32, ef: u32);
    fn keeps_test_x(self: &Self, t: BTest, e: u32) bool;
    fn early_moves_x(self: &Self, t: BTest, e: u32, o: u32) bool;
    fn early_ok_x(self: &Self, t: BTest, e: u32, o: u32) bool;
    fn moves_before_x(self: &mut Self, t: BTest, e: u32);
    fn note_zero_x(self: &mut Self, t: BTest, tt: u32, tf: u32, mt: bool, mf: bool);
    fn branch_cond_x(self: &mut Self, t: Inst) BTest;
    fn branch_conj_x(self: &mut Self, t: Inst) bool;
    fn ret_vreg_x(self: &mut Self, t: Inst, pa: ab::Part);
    fn ret_scalar_x(self: &mut Self, t: Inst, rt: u32, r: u8);
    fn ret_sret_x(self: &mut Self, t: Inst, rt: u32);
    fn emit_epi_jump_x(self: &mut Self);
    fn panic_x(self: &mut Self, t: Inst, m: str);
    fn trap_x(self: &mut Self);
    fn tick_emit_x(self: &mut Self, th: u32, both: bool, i: u32);
    fn tick_move_x(self: &mut Self, rd: u8, first: bool);
    fn tick_test_x(self: &mut Self, cmp_inst: u32, eq: bool);
    fn shrink_inst_x(self: &Self, i: u32, t: Inst) bool;
    fn asm_emit_x(self: &mut Self, text: str) bool;
    fn emit_naked_obj_x(self: &mut Self, sec: u8, k2: u32, fl: u8);
    fn sib_extra_ok_x(self: &Self, i: u32, t: Inst, k: u32, v: Value, mine: bool) bool;
    fn sib_post_x(self: &Self, t: Inst) bool;
    fn chain_step_clob_x(self: &Self, t: Inst, tpl: str, names: &mut u64) bool;
    fn chain_reg_ok_x(self: &Self, i: u32, r: u8, names: u64) bool;
    fn call_vren_step_x(self: &mut Self, i: u32, x: u32, vr: u8) (bool, u32);
    fn call_vren_pick_x(self: &mut Self, i: u32, free: u64, taken: u64, src: (u32, u32)) (u8, u32, bool);
    fn call_by_ref_x(self: &Self, t: Inst, k: u32) bool;
    fn call_arrived_x(self: &Self, x: u32, r: u8) bool;
    fn call_pin_reg_x(self: &Self, p: u32) u8;
    fn call_post_special_x(self: &mut Self, t: Inst, k: u32, v: Value, loc: ab::ALoc) bool;
    fn call_result_step_x(self: &mut Self, i: u32, rres: u8, stepped: u32, chained: bool);
    fn entry_param_step_x(self: &mut Self, k: u32);
    fn entry_ref_vec_x(self: &mut Self, x: u32, t: u8, r: u8) bool;
    fn entry_reg_x(self: &mut Self, x: u32, r: u8);
    fn plan_param_quiet_x(self: &Self, x: u32, k: u32, m: u64) (u64, u64);
    fn plan_part_quiet_x(self: &mut Self, i: u32, r: u8);
}

/// Define a local read-only symbol holding switch lookup table `lk`.
pub(package) fn table_sym(cr: &mut Core, lk: &sws::Lookup) u32 {
    return cr.rodata_sym("__sc_tab.", lk.bytes[0..lk.bytes.len()], lk.align_log2);
}

/// Plan dense switch jump table span and per-entry edges into `es`. Returns `(ok, min, span, cover)`.
pub(package) fn jump_table_plan(b: &Body, t: Inst, bits: u32, es: &mut Vector<u32>) (bool, u64, u32, u32) {
    let n = t.aux as u32;
    let d = b.switch_edge(t, n);
    let mut own: u32 = 0;
    for k in 0..n {
        let e = b.switch_edge(t, k);
        if b.edge_nargs(e) != 0 || b.edge_target(e) != b.edge_target(d) || b.edge_nargs(d) != 0 {
            own += 1;
        }
    }
    let mut min: u64 = 0;
    let mut span: u32 = 0;
    if own < sws::TABLE_MIN || !sws::switch_span(b, t, bits, &mut min, &mut span) {
        return (false, 0, 0, 0);
    }
    let cover = sws::covering_span(b, t, bits, 8, min, span);
    if cover != 0 {
        span = cover;
    }
    let m = if bits == 64 {
        ~0u64
    } else {
        (1u64 << bits as u64) - 1
    };
    es.truncate(0);
    es.reserve(span as usize);
    for _ in 0..span {
        es.push(d);
    }
    for k in 0..n {
        es[(b.words[(t.b + k) as usize].wrapping_sub(min) & m) as usize] = b.switch_edge(t, k);
    }
    return (true, min, span, cover);
}

/// Populate `cr.lv.cover` for every intrinsic call whose template writes its result over a vector argument.
pub(package) fn plan_cover<G: RegGen + NativeGen>(g: &mut G, a64: bool) {
    let b = g.cr_ref().b();
    let ni = b.insts.len();
    fill(&mut g.cr_mut().lv.cover, ni, NONE);
    for i in 0..ni {
        let t = b.insts[i];
        if t.op == O_CALL && g.cr_ref().intrinsic(t.a).len() != 0 {
            g.call_layout(t);
            let (k, pr) = place::call_over_arg(g.cr_ref(), t);
            let tpl = g.cr_ref().intrinsic(t.a);
            g.cr_mut().lv.cover[i] = ast::pick(k != NONE && intrin::vwrites(a64, tpl, pr), k, NONE);
        } else if t.op == O_CALL || t.op == O_CALLIND {
            g.cr_mut().lv.cover[i] = lv::COVER_ALL;
        }
    }
}

/// Compute `cr.rload` for every call returning an aggregate in registers.
pub(package) fn res_relays<G: RegGen + NativeGen>(g: &mut G) {
    let b = g.cr_ref().b();
    fill(&mut g.cr_mut().rload, b.insts.len(), 0);
    if b.slots.len() == 0 {
        return;
    }
    {
        let cr = g.cr_mut();
        place::slot_uses(b, &cr.lv, &mut cr.suse);
    }
    for i in 0..b.insts.len() as u32 {
        let t = b.insts[i as usize];
        if (t.op == O_CALL || t.op == O_CALLIND) && (b.pool[t.b as usize + 2] & AGG) != 0 {
            g.call_layout(t);
            let cr = g.cr_mut();
            cr.rload[i as usize] = place::result_loads(b, &cr.lv, &cr.lay, cr.ptr, &cr.suse, i);
        }
    }
}

/// Populate `cr.arrm`, `cr.lv.part_in`, `cr.lv.part_quiet`, `cr.lv.quiet_out` for `plan_homes`. Returns `quiet`.
pub(package) fn plan_homes_params<G: RegGen + NativeGen>(
    g: &mut G,
    clobbers: fn(&Body, Inst) bool,
    a64: bool,
    sret_reg: u8,
) u64 {
    let b = g.cr_ref().b();
    let n = g.cr_ref().lv.end.len();
    let ni = b.insts.len() as u32;
    let e0 = b.blocks[0].param_start;
    let np = b.pool[b.sig as usize];
    let v0 = g.vreg0();
    {
        let cr = g.cr_mut();
        cr.arrm.truncate(0);
        fill(&mut cr.lv.part_in, n, lv::REG_NONE);
        cr.lv.part_quiet = 0;
        cr.lv.quiet_out = 0;
    }
    let mut quiet: u64 = 0;
    for k in 0..np {
        let loc = g.cr_ref().self_lay.locs[k as usize];
        let x = ni + e0 + k;
        let mut m: u64 = 0;
        if loc.kind == ab::L_REG || loc.kind == ab::L_REF_REG {
            for q in 0..loc.n as u32 {
                let pa = g.cr_ref().self_lay.parts[(loc.p0 + q) as usize];
                m |= bit(pa.reg + ast::pick(pa.v, v0, 0));
            }
        }
        g.cr_mut().arrm.push(m);
        if a64 {
            let (q1, q2) = g.plan_param_quiet_x(x, k, m);
            quiet |= q1;
            g.cr_mut().lv.quiet_out |= q2;
        }
        let mark = g.cr_ref().taken.len();
        let took = if (b.pool[(b.sig + 3 + k) as usize] & AGG) != 0 && loc.kind == ab::L_REG {
            let cr = g.cr_mut();
            place::parts_taken(b, &cr.lv, &cr.self_lay, cr.ptr, clobbers, x, loc, &mut cr.taken, &mut cr.uses)
        } else {
            false
        };
        if took {
            let end = g.cr_ref().taken.len();
            for q in mark..end {
                let ent = g.cr_ref().taken[q];
                let i = ent as u32;
                let part = (ent >> 32) as u32;
                if (part & place::SPAN) != 0 {
                    continue;
                }
                let pa = g.cr_ref().self_lay.parts[(loc.p0 + part) as usize];
                let r = pa.reg + ast::pick(pa.v, v0, 0);
                g.cr_mut().lv.part_in[i as usize] = r;
                if a64 {
                    g.plan_part_quiet_x(i, r);
                }
            }
        }
        g.cr_mut().taken.truncate(mark);
    }
    if g.cr_ref().self_lay.ret.kind == ab::L_SRET && (!a64 || (b.pool[b.sig as usize + 2] & AGG) != 0) {
        g.cr_mut().arrm.push(bit(sret_reg));
    }
    return quiet;
}

/// Shared call-scanning phase of `frame_layout`: returns outgoing stack area and lays out LIR slots.
pub(package) fn frame_layout_scan<G: RegGen + NativeGen>(
    g: &mut G,
    a16: &mut Vector<bool>,
    mark_a16: bool,
    min_out: u32,
) (u32, u32) {
    let b = g.cr_ref().b();
    let mut out: u32 = 0;
    let mut out_align: u32 = 16;
    if mark_a16 {
        fill(a16, b.slots.len(), false);
    }
    for q in 0..g.cr_ref().lv.order.len() {
        let bk = b.blocks[g.cr_ref().lv.order[q] as usize];
        for k in bk.start..bk.start + bk.len {
            let t = b.insts[k as usize];
            if t.op == O_CALL && g.cr_ref().intrinsic(t.a).len() == 0 || t.op == O_CALLIND {
                g.call_layout(t);
                if g.cr_ref().lay.unknown {
                    let _ = g.cr_mut().refuse("a call passes an aggregate whose C class is unknown");
                }
                if g.cr_ref().lay.stack_bytes > out {
                    out = g.cr_ref().lay.stack_bytes;
                }
                for j in 0..b.pool[t.b as usize] {
                    let kd = g.cr_ref().lay.locs[j as usize].kind;
                    let pt = b.pool[(t.b + 3 + j) as usize];
                    if kd == ab::L_STACK {
                        let (_, al) = ab::size_align(b, pt, g.cr_ref().ptr);
                        if al > out_align {
                            out_align = al;
                        }
                    }
                    if mark_a16 && (kd == ab::L_REF_REG || kd == ab::L_REF_STACK) && (pt & AGG) != 0 && ab::int128(
                        b,
                        (pt & ~AGG) as usize,
                    ) {
                        let v = b.pool[(t.c + j) as usize];
                        if (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_SLOTADDR {
                            a16[b.insts[v as usize].a as usize] = true;
                        }
                    }
                }
            }
        }
    }
    if out < min_out {
        out = min_out;
    }
    {
        let cr = g.cr_mut();
        cr.max_align = out_align;
        cr.sret_off = -1;
    }
    res_relays(g);
    let at = if mark_a16 {
        place::slot_layout(g.cr_mut(), out, a16[0..a16.len()])
    } else {
        place::slot_layout(g.cr_mut(), out, [])
    };
    return (out, at);
}

/// Shared entry parameter and aggregate-result placement (`entry`).
pub(package) fn entry_params<G: RegGen + NativeGen>(
    g: &mut G,
    a64: bool,
    above: u32,
    sp_args: bool,
    clobbers: fn(&Body, Inst) bool,
) {
    let b = g.cr_ref().b();
    let np = b.pool[b.sig as usize];
    let ni = b.insts.len() as u32;
    let e0 = b.blocks[0].param_start;
    let sp = g.sp_reg();
    let fp = g.fp_reg();
    let v0 = g.vreg0();
    for k in 0..np {
        if a64 && k != 0 {
            g.entry_param_step_x(k);
        }
        let x = ni + e0 + k;
        let pt = b.pool[(b.sig + 3 + k) as usize];
        let loc = g.cr_ref().self_lay.locs[k as usize];
        let t = g.cr_ref().xty(x);
        let agg = (pt & AGG) != 0;
        if loc.kind == ab::L_STACK {
            let home = if !agg {
                H_ARG
            } else if sp_args {
                H_SPADDR
            } else {
                H_FPADDR
            };
            let va = g.cr_mut().va.index_mut(x as usize);
            va.home = home;
            va.off = (above + loc.off) as i32;
        } else if loc.kind == ab::L_REF_STACK || loc.kind == ab::L_REF_REG {
            if loc.kind == ab::L_REF_STACK && (agg || a64 && !in_mem(t)) {
                let va = g.cr_mut().va.index_mut(x as usize);
                va.home = H_ARG;
                va.off = (above + loc.off) as i32;
                continue;
            }
            let r = if loc.kind == ab::L_REF_REG {
                g.cr_ref().self_lay.parts[loc.p0 as usize].reg
            } else {
                // Scratch register holding the pointer loaded from the caller's stack (a64: IP1=17, x64: S1=11).
                let tmp_r: u8 = ast::pick(a64, 17u8, 11u8);
                g.load_at_x(T_PTR, tmp_r, fp, above + loc.off);
                tmp_r
            };
            if agg {
                g.entry_reg_x(x, r);
            } else if !a64 && g.entry_ref_vec_x(x, t, r) {
                continue;
            } else if g.cr_ref().stored_only(x) {
                let off = g.cr_mut().slot_alloc(8, 8);
                g.store_at_x(T_PTR, r, sp, off);
                let va = g.cr_mut().va.index_mut(x as usize);
                va.home = H_REF;
                va.off = off as i32;
            } else {
                let sz = type_bytes(t, g.cr_ref().ptr);
                let off = g.cr_mut().slot_alloc(sz, 16);
                g.copy_mem_x(sp, off, r, 0, sz);
                let va = g.cr_mut().va.index_mut(x as usize);
                va.home = H_SLOT;
                va.off = off as i32;
            }
        } else if agg && (g.cr_ref().va[x as usize].home == H_PASSED || parts_taken(g, x, loc, clobbers)) {
            continue;
        } else if agg || in_mem(t) && !g.cr_ref().self_lay.whole_vreg(loc, t) {
            let (size, al) = ab::size_align(b, pt, g.cr_ref().ptr);
            let off = g.cr_mut().slot_alloc(size + 7 & ~7u32, ast::pick(al > 16, al, 16u32));
            for q in 0..loc.n as u32 {
                let pa = g.cr_ref().self_lay.parts[(loc.p0 + q) as usize];
                g.part_mem_x(false, pa, sp, off + pa.off);
            }
            let va = g.cr_mut().va.index_mut(x as usize);
            va.home = ast::pick(agg, H_SPADDR, H_SLOT);
            va.off = off as i32;
        } else {
            let pa = g.cr_ref().self_lay.parts[loc.p0 as usize];
            g.entry_reg_x(x, pa.reg + ast::pick(pa.v, v0, 0));
        }
    }
}

/// Shared aggregate-return parameter placement at entry (`(rt & AGG) != 0`).
pub(package) fn entry_ret_agg<G: RegGen + NativeGen>(g: &mut G, sret_reg: u8) {
    let b = g.cr_ref().b();
    let rt = b.pool[b.sig as usize + 2];
    if (rt & AGG) == 0 {
        return;
    }
    let np = b.pool[b.sig as usize];
    let x = b.insts.len() as u32 + b.blocks[0].param_start + np;
    if g.cr_ref().self_lay.ret.kind == ab::L_SRET {
        g.entry_reg_x(x, sret_reg);
    } else if !g.cr_ref().ret_moved() {
        let (size, al) = ab::size_align(b, rt, g.cr_ref().ptr);
        let off = g.cr_mut().slot_alloc(size + 7 & ~7u32, ast::pick(al > 16, al, 16u32));
        let va = g.cr_mut().va.index_mut(x as usize);
        va.home = H_SPADDR;
        va.off = off as i32;
    }
}

/// Whether call `i` (`t`) is immediately followed by `O_RET` returning its result (a LIR tail call).
pub(package) const fn is_lir_tail_ret(b: &Body, blk: Block, i: u32, t: Inst) bool {
    let end = blk.start + blk.len;
    if i + 2 > end {
        return false;
    }
    let r = b.insts[end as usize - 1];
    if r.op != O_RET {
        return false;
    }
    if i + 2 == end {
        if r.a == i && t.ty != T_NONE || r.a == VNONE && t.ty == T_NONE {
            return true;
        }
        // Aggregate result written directly into caller's sret parameter (`fwd`).
        let rt = b.pool[t.b as usize + 2];
        let own = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
        return (rt & AGG) != 0 && rt == b.pool[b.sig as usize + 2] && t.ty == T_NONE && b.pool[(t.c + b.pool[t.b as usize]) as usize] == own;
    }
    let rt = b.pool[t.b as usize + 2];
    let own = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
    if (rt & AGG) == 0 || rt != b.pool[b.sig as usize + 2] || t.ty != T_NONE || r.a != VNONE {
        return false;
    }
    let dst = b.pool[(t.c + b.pool[t.b as usize]) as usize];
    let mut copied = false;
    for k in i + 1..end - 1 {
        let tk = b.insts[k as usize];
        if tk.op == O_MEMCPY && tk.a == own && tk.b == dst {
            copied = true;
            continue;
        }
        if tk.op == O_LOAD && tk.a == dst {
            continue;
        }
        if tk.op == O_STORE && tk.a == own && (tk.b & (VPARAM | VFLAG)) == 0 && tk.b > i && tk.b < k && b.insts[tk.b as usize].op == O_LOAD && b.insts[tk.b as usize].a == dst {
            copied = true;
            continue;
        }
        return false;
    }
    return copied;
}

/// Whether call `i` (`t`) has sibling-call shape (without marking `tail_ret`).
pub(package) fn sib_shape<G: RegGen + NativeGen>(g: &mut G, i: u32, t: Inst, no_variadic: bool) bool {
    let b = g.cr_ref().b();
    let bk = b.blocks[g.cr_ref().lv.def_blk[i as usize] as usize];
    if !g.cr_ref().tail_ok || i + 2 != bk.start + bk.len || no_variadic && (b.pool[t.b as usize + 1] & SIG_VARIADIC) != 0 {
        return false;
    }
    let r = b.insts[i as usize + 1];
    let rt = b.pool[t.b as usize + 2];
    let into0 = (rt & AGG) != 0 && b.pool[b.sig as usize + 2] == T_NONE as u32 && t.ty == T_NONE;
    let own = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
    let fwd = (rt & AGG) != 0 && rt == b.pool[b.sig as usize + 2] && t.ty == T_NONE && b.pool[(t.c + b.pool[t.b as usize]) as usize] == own && g.cr_ref().self_lay.ret.kind == ab::L_SRET;
    let into = into0 || fwd;
    if r.op != O_RET || !(r.a == i && t.ty != T_NONE || r.a == VNONE && t.ty == T_NONE) || (((rt ^ b.pool[b.sig as usize + 2]) & ~SIG_BOOL) != 0 || (rt & AGG) != 0) && !into {
        return false;
    }
    g.call_layout(t);
    if g.cr_ref().lay.ret.kind == ab::L_SRET != into {
        return false;
    }
    if !g.sib_post_x(t) {
        return false;
    }
    let np = b.pool[b.sig as usize];
    let e0 = b.blocks[0].param_start;
    let na = b.pool[t.b as usize];
    for k in 0..na + into as u32 {
        let v = b.pool[(t.c + k) as usize];
        let mut mine = false;
        if (v & VPARAM) != 0 && (v & ~VPARAM) >= e0 && (v & ~VPARAM) - e0 < np {
            let p = (v & ~VPARAM) - e0;
            mine = (b.pool[(b.sig + 3 + p) as usize] & AGG) != 0 && g.cr_ref().self_lay.locs[p as usize].kind == ab::L_REG;
        }
        if k == na {
            if mine {
                return false;
            }
            continue;
        }
        if !g.sib_extra_ok_x(i, t, k, v, mine) {
            return false;
        }
    }
    return true;
}

/// Bind instruction `i`'s result arriving in register `r`, or move it to its home.
pub(package) fn result_in<G: RegGen + NativeGen>(g: &mut G, i: u32, r: u8) {
    let x = g.cr_ref().vx(i);
    if !g.cr_ref().live_on(x) {
        return;
    }
    let old = g.cr_ref().owner[r as usize];
    let fixed_busy = old != NONE && old != x && old as usize < g.cr_ref().va.len() && g.cr_ref().va[old as usize].home == H_FIXED && g.cr_ref().va[old as usize].reg == r && g.cr_ref().live_on(
        old,
    );
    if fixed_busy || g.cr_ref().va[x as usize].home == H_FIXED || g.cr_ref().homed(x) {
        let rd = g.def(i);
        let ty = g.cr_ref().vt(i);
        g.move_reg(ty, rd, r);
        return;
    }
    g.cr_mut().bind(x, r);
}

/// Shared core of `next_reg`: find the register the next instruction in `v`'s block wants `v` in.
pub(package) fn next_reg_core<G: RegGen + NativeGen>(
    g: &mut G,
    v: Value,
    free: u64,
    alloc_mask: u64,
    flag: bool,
    st: bool,
    ret_narrow: bool,
    chain: bool,
    ws: u32,
) u8 {
    if (v & (VPARAM | VFLAG)) != 0 {
        return NOREG;
    }
    let v0 = g.vreg0();
    let rp = g.cr_ref().ret_part(v, v0);
    if rp != NOREG {
        let cr = g.cr_ref();
        return ast::pick(
            ((cr.held | cr.lock | cr.fixed_busy | cr.tmps) & ~free & bit(rp)) == 0 && (alloc_mask & bit(rp)) != 0,
            rp,
            NOREG,
        );
    }
    let b = g.cr_ref().b();
    let bk = b.blocks[g.cr_ref().lv.def_blk[v as usize] as usize];
    let tyv = g.cr_ref().vt(v);
    let bits = type_bits(tyv, g.cr_ref().ptr);
    let vv = in_vreg(tyv);
    let fv = tyv == T_F32 || tyv == T_F64 || vv;
    let ext = zext_returned(b, bk, v);
    let single_use = g.cr_ref().lv.uses[v as usize] == 1 + st as u32;
    if v + 1 >= bk.start + bk.len || g.cr_ref().lv.uses[v as usize] == 0 || g.cr_ref().lv.end[v as usize] != g.cr_ref().pos || !is_int(
        tyv,
    ) && tyv != T_PTR && !fv || bits > 64 && !vv || g.cr_ref().va[v as usize].home != H_NONE {
        return NOREG;
    }
    if !single_use && (ext || st || chain) {
        return NOREG;
    }
    let narrow_no_ret = bits < 32 && !flag && !ext && !ret_narrow && !chain;
    let end = bk.start + bk.len;
    let mut j0 = v + 1 + ext as u32 + st as u32;
    if !ext && !st {
        while j0 < end && g.cr_ref().zero_emit(j0) {
            j0 += 1;
        }
    }
    if j0 >= end {
        return NOREG;
    }
    let t = b.insts[j0 as usize];
    let w = j0;
    let keeps = t.op == O_ZEXT || t.op == O_SEXT || t.op == O_TRUNC || t.op == O_PTRTOINT || t.op == O_INTTOPTR || t.op == O_BITCAST || t.op == O_PTRADD && t.b == VNONE && t.c == 0;
    if single_use && !narrow_no_ret && !ext && !st && !chain && keeps && t.a == v && !fv && (is_int(t.ty) || t.ty == T_PTR) && type_bits(
        t.ty,
        g.cr_ref().ptr,
    ) <= 64 && g.cr_ref().homed(w) {
        let wa = g.cr_ref().va[w as usize];
        let r = if wa.home == H_FIXED {
            wa.reg
        } else if wa.home == H_NONE {
            g.seg_take(w)
        } else {
            NOREG
        };
        let cr = g.cr_ref();
        return ast::pick(r != NOREG && ((cr.lock | cr.tmps) & bit(r)) == 0, r, NOREG);
    }
    if single_use && !narrow_no_ret && !ext && !st && !chain && !fv && ws != NONE && (g.cr_ref().va[ws as usize].home == H_FIXED || g.cr_ref().homed(
        ws,
    )) {
        let wa = g.cr_ref().va[ws as usize];
        let r = if wa.home == H_FIXED {
            wa.reg
        } else {
            g.seg_take(ws)
        };
        let cr = g.cr_ref();
        return ast::pick(r != NOREG && ((cr.lock | cr.tmps) & bit(r)) == 0, r, NOREG);
    }
    let mut r = NOREG;
    if t.op == O_RET || chain {
        if !narrow_no_ret && (t.a == v + ext as u32 || chain) {
            r = place::next_ret_reg(g.cr_ref(), v, fv, vv, v0);
        }
    } else if t.op == O_CALL && g.cr_ref().intrinsic(t.a).len() == 0 || t.op == O_CALLIND && t.a != v {
        let li = g.lay_index(t);
        let cr = g.cr_ref();
        r = place::next_call_reg(cr, &cr.lays[li], t, v, fv, vv, v0);
    } else if !fv && (t.op == O_MEMSET || t.op == O_MEMCPY) {
        if t.a == v {
            r = g.gp_arg_x(0);
        } else if t.b == v {
            r = g.gp_arg_x(1);
        } else if t.c == v {
            r = g.gp_arg_x(2);
        }
    } else if t.op == O_JMP && single_use {
        let tg = b.edge_target(t.a);
        if g.cr_ref().lv.pos[tg as usize] != NONE && g.cr_ref().lv.pos[tg as usize] > g.cr_ref().pos {
            let tb = b.blocks[tg as usize];
            for q in 0..b.edge_nargs(t.a) {
                if b.edge_arg(t.a, q) == v {
                    place::param_home(g, b.insts.len() as u32 + tb.param_start + q);
                }
            }
        }
        let rj = g.cr_ref().jump_reg(b, t, v);
        if rj == NOREG {
            return NOREG;
        }
        let cr = g.cr_ref();
        if cr.crosses(tg) && (alloc_mask & bit(rj)) == 0 {
            return NOREG;
        }
        let o = cr.owner[rj as usize];
        if o == NONE || (free & bit(rj)) != 0 {
            return rj;
        }
        if cr.va[o as usize].home != H_FIXED || (cr.fixed_busy & bit(rj)) == 0 || cr.lv.seg_sink_at(o) {
            return NOREG;
        }
        for q in 0..b.edge_nargs(t.a) {
            if cr.vx(b.edge_arg(t.a, q)) == o {
                return NOREG;
            }
        }
        return rj;
    } else if !ext && !st && !chain {
        let two = g.cr_ref().lv.two;
        let lim = (j0 + 32).min(end);
        for j in j0..lim {
            let u = b.insts[j as usize];
            if u.op == O_RET {
                if !narrow_no_ret && u.a == v {
                    r = place::next_ret_reg(g.cr_ref(), v, fv, vv, v0);
                }
                break;
            }
            if u.op == O_CALL && g.cr_ref().intrinsic(u.a).len() == 0 || u.op == O_CALLIND && u.a != v {
                let li = g.lay_index(u);
                let cr = g.cr_ref();
                r = place::next_call_reg(cr, &cr.lays[li], u, v, fv, vv, v0);
                break;
            }
            if !fv && (u.op == O_MEMSET || u.op == O_MEMCPY) {
                if u.a == v {
                    r = g.gp_arg_x(0);
                } else if u.b == v {
                    r = g.gp_arg_x(1);
                } else if u.c == v {
                    r = g.gp_arg_x(2);
                }
                break;
            }
            if u.op == O_JMP {
                let tg = b.edge_target(u.a);
                if single_use && g.cr_ref().lv.pos[tg as usize] != NONE && g.cr_ref().lv.pos[tg as usize] > g.cr_ref().pos {
                    let tb = b.blocks[tg as usize];
                    for q in 0..b.edge_nargs(u.a) {
                        if b.edge_arg(u.a, q) == v {
                            place::param_home(g, b.insts.len() as u32 + tb.param_start + q);
                        }
                    }
                }
                r = g.cr_ref().jump_reg(b, u, v);
                break;
            }
            if u.op == O_BR || u.op == O_SWITCH {
                let cr = g.cr_ref();
                let mut br_r = NOREG;
                let ne = edge_count(u);
                for ei in 0..ne {
                    let ed = edge_of(b, u, ei);
                    let tg = b.edge_target(ed);
                    if cr.lv.pos[tg as usize] == NONE {
                        continue;
                    }
                    let tb = b.blocks[tg as usize];
                    for q in 0..b.edge_nargs(ed) {
                        if b.edge_arg(ed, q) == v {
                            let pva = cr.pva(b.insts.len() as u32 + tb.param_start + q);
                            if pva.home == H_FIXED && (alloc_mask & bit(pva.reg)) != 0 {
                                br_r = pva.reg;
                                break;
                            }
                        }
                    }
                    if br_r != NOREG {
                        break;
                    }
                }
                r = br_r;
                break;
            }
            if is_terminator(u.op) || u.op == O_CALL || u.op == O_CALLIND || u.op == O_ASM || u.op == O_SYS || u.op == O_MEMSET || u.op == O_MEMCPY || two && (u.op >= O_SDIV && u.op <= O_UREM || u.op >= O_SHL && u.op <= O_ASHR) {
                break;
            }
        }
    }
    let cr = g.cr_ref();
    if r == NOREG || ((cr.held | cr.lock | cr.fixed_busy | cr.tmps) & ~free & bit(r)) != 0 || (alloc_mask & bit(r)) == 0 {
        return NOREG;
    }
    return r;
}

/// Bind `x` to `n` (handling jump-parameter homes) or allocate a fresh register of file `vr`.
pub(package) fn def_finish<G: RegGen + NativeGen>(g: &mut G, x: u32, vr: bool, n: u8) u8 {
    if n != NOREG && (g.cr_ref().fixed_busy & bit(n)) != 0 {
        let cr = g.cr_mut();
        cr.lock |= bit(n);
        let va = cr.va.index_mut(x as usize);
        va.reg = n;
        va.dirty = true;
        va.clean = false;
        return n;
    }
    if n != NOREG {
        g.cr_mut().bind(x, n);
        return n;
    }
    let r2 = g.alloc(vr);
    g.cr_mut().bind(x, r2);
    return r2;
}

/// Locate `v` in a register: returns its held register, reloads from stack/arg, or rematerializes into a temp.
pub(package) fn reg<G: RegGen + NativeGen>(g: &mut G, v: Value, vreg_mem: bool, cache_remat: bool, msg: str) u8 {
    if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && g.cr_ref().lv.pfold[v as usize] {
        let w = lv::lane0_of(g.cr_ref().b(), v);
        if w != VNONE {
            let s = if g.cr_ref().va[g.cr_ref().vx(w) as usize].reg != NOREG {
                NOREG
            } else {
                g.tmp(true)
            };
            return vec_use(g, w, s);
        }
    }
    let x = g.cr_ref().vx(v);
    let va = g.cr_ref().va[x as usize];
    if va.reg != NOREG {
        g.cr_mut().lock |= bit(va.reg);
        return va.reg;
    }
    let t = g.cr_ref().vt(g.cr_ref().lv.seen(v));
    let vfile = is_v(t) || vreg_mem && in_vreg(t);
    if va.home == H_REMAT || va.home == H_SPADDR || va.home == H_FPADDR {
        if cache_remat {
            let cr = g.cr_ref();
            for k in 0..cr.remat.len() {
                let e = cr.remat[k];
                if (e >> 8) as u32 == x && (cr.tmps & bit(e as u8)) != 0 {
                    return e as u8;
                }
            }
        }
        let r = g.tmp(vfile);
        g.materialize(v, r);
        if cache_remat {
            g.cr_mut().remat.push(x as u64 << 8 | r as u64);
        }
        return r;
    }
    let r = g.alloc(vfile);
    if va.home == H_SLOT || va.home == H_ARG {
        g.ld_frame_x(t, r, va.home == H_ARG, va.off);
    } else {
        assert(false, msg);
    }
    let cr = g.cr_mut();
    cr.bind(x, r);
    cr.va.index_mut(x as usize).dirty = false;
    return r;
}

/// Materialize narrow integer `v` (`bits` = 8 or 16) into `r`, extended to 32 bits.
pub(package) fn materialize_ext<G: RegGen + NativeGen>(
    g: &mut G,
    v: Value,
    r: u8,
    signed: bool,
    bits: u32,
    arrived_clean: bool,
) {
    let mut k: u64 = 0;
    if g.cr_ref().const_of(v, &mut k) {
        g.mov_imm_32_x(r, place::extend_const(k, signed, bits));
        return;
    }
    let x = g.cr_ref().vx(v);
    let va = g.cr_ref().va[x as usize];
    let clean = va.reg != NOREG && va.clean && !g.cr_ref().narrow(v) || va.reg == NOREG && (va.home == H_SLOT || va.home == H_ARG) || g.cr_ref().lv.zero_param(
        g.cr_ref().b(),
        v,
    ) || arrived_clean || g.cr_ref().is_clean_z(v, false);
    if va.reg != NOREG && va.reg < g.vreg0() && (signed || !clean) {
        g.ext_reg_x(signed, bits, r, va.reg);
        return;
    }
    g.materialize(v, r);
    if signed || !clean {
        g.ext_reg_x(signed, bits, r, r);
    }
}

/// Header parameter index whose register intrinsic result `i` takes along its cover chain; NONE when none.
pub(package) fn chain_home_param<G: RegGen + NativeGen>(g: &mut G, i: u32, allow_bsl: bool, skip_vmem: bool) u32 {
    let cr = g.cr_ref();
    let b = cr.b();
    let ni = b.insts.len() as u32;
    let k = cr.lv.def_blk[i as usize];
    if cr.lv.end[i as usize] != cr.pos || cr.lv.pos[k as usize] != cr.pos || cr.va[i as usize].home != H_NONE || cr.lv.seg_val(
        i,
    ) || skip_vmem && cr.vmem[i as usize] {
        return NONE;
    }
    let bk = b.blocks[k as usize];
    let last = bk.start + bk.len - 1;
    let mut us = Vector::<Value>::with_capacity(4);
    let mut cur = i;
    let mut names: u64 = 0;
    for u in i + 1..last {
        let t = b.insts[u as usize];
        let tpl = if t.op == O_CALL {
            cr.intrinsic(t.a)
        } else {
            ""
        };
        if !g.chain_step_clob_x(t, tpl, &mut names) {
            return NONE;
        }
        lv::each_use(b, t, &mut us);
        let mut n: u32 = 0;
        for q in 0..us.len() {
            n += (cr.lv.seen(us[q]) == cur) as u32;
        }
        if n == 0 {
            continue;
        }
        let c = if tpl.len() != 0 && u as usize < cr.lv.cover.len() {
            cr.lv.cover[u as usize]
        } else {
            NONE
        };
        let over = c != NONE && cr.lv.seen(b.pool[(t.c + c) as usize]) == cur || allow_bsl && tpl.starts_with("bsl ") && b.pool[t.b as usize] == 3;
        if n != 1 || !over || cr.lv.uses[cur as usize] != 1 || cr.lv.pfold[u as usize] || cr.lv.end[u as usize] != cr.pos {
            return NONE;
        }
        cur = u;
    }
    let px = cr.lv.back_param(b, b.insts[last as usize], cur, cr.pos);
    if px == NONE {
        return NONE;
    }
    let va = cr.va[px as usize];
    let pv = VPARAM | px - ni;
    if va.home != H_FIXED || va.reg == NOREG || cr.owner[va.reg as usize] != px || cr.lv.end[px as usize] < cr.pos || !g.chain_reg_ok_x(
        i,
        va.reg,
        names,
    ) {
        return NONE;
    }
    if g.cr_mut().lv.reads_after(b, k, i, pv) {
        return NONE;
    }
    let cr2 = g.cr_ref();
    let rs = cr2.lv.uses_of(i);
    for q in 0..rs.len() {
        if rs[q] == cr2.lv.seen(pv) {
            return NONE;
        }
    }
    return px;
}

/// Bind entry parameter value index `x` arriving in register `r`.
pub(package) fn entry_reg<G: RegGen + NativeGen>(g: &mut G, x: u32, r: u8, bind_seg: bool, max_arr: u8) {
    if g.cr_ref().lv.uses[x as usize] == 0 {
        return;
    }
    let t = g.cr_ref().xty(x);
    let f = if x as usize < g.cr_ref().b().insts.len() {
        NOREG
    } else {
        g.seg_take(x)
    };
    if f != NOREG {
        if bind_seg {
            let s = g.cr_ref().lv.seg_of(x, g.cr_ref().pos);
            place::seg_bind(g, s);
        }
        g.move_reg(t, f, r);
        if max_arr != 0 && r <= max_arr {
            g.cr_mut().arrived[r as usize] = x;
        }
        return;
    }
    let cr = g.cr_mut();
    cr.set_owner(r, x);
    let va = cr.va.index_mut(x as usize);
    va.reg = r;
    va.dirty = true;
}

/// Entry aggregate parameter `x` (`loc`) whose loads in the entry block take its part registers directly.
pub(package) fn parts_taken<G: RegGen + NativeGen>(g: &mut G, x: u32, loc: ab::ALoc, clobbers: fn(&Body, Inst) bool) bool {
    let mark = g.cr_ref().taken.len();
    let ok = {
        let cr = g.cr_mut();
        place::parts_taken(cr.b(), &cr.lv, &cr.self_lay, cr.ptr, clobbers, x, loc, &mut cr.taken, &mut cr.uses)
    };
    if !ok {
        return false;
    }
    let v0 = g.vreg0();
    let end = g.cr_ref().taken.len();
    for q in mark..end {
        let ent = g.cr_ref().taken[q];
        let i = ent as u32;
        let part = (ent >> 32) as u32;
        let pa = g.cr_ref().self_lay.parts[(loc.p0 + (part & ~place::SPAN)) as usize];
        if (part & place::SPAN) != 0 {
            let p1 = g.cr_ref().self_lay.parts[(loc.p0 + (part & ~place::SPAN) + 1) as usize];
            g.span_join_x(pa.reg, p1.reg);
        }
        g.entry_reg_x(i, pa.reg + ast::pick(pa.v, v0, 0));
    }
    return true;
}

/// Pin register-passed aggregate parameters forwarded unchanged to a single call (`H_PASSED`).
pub(package) fn pass_parts<G: RegGen + NativeGen>(g: &mut G, clobbers: fn(&Body, Inst) bool, max_gp: u32, xalloc: u64) {
    let b = g.cr_ref().b();
    g.cr_mut().pin = 0;
    let ni = b.insts.len() as u32;
    let e0 = b.blocks[0].param_start;
    let v0 = g.vreg0();
    for k in 0..b.pool[b.sig as usize] {
        let pl = g.cr_ref().self_lay.locs[k as usize];
        let x = ni + e0 + k;
        if (b.pool[(b.sig + 3 + k) as usize] & AGG) == 0 || pl.kind != ab::L_REG {
            continue;
        }
        let i = {
            let cr = g.cr_mut();
            place::parts_passed(b, &cr.lv, clobbers, x, &mut cr.uses)
        };
        if i == NONE {
            continue;
        }
        let t = b.insts[i as usize];
        if t.op == O_CALL && g.cr_ref().intrinsic(t.a).len() != 0 || g.pass_blocked_x(b.blocks[0].start, i) {
            continue;
        }
        g.call_layout(t);
        if !place::same_agg_parts(g.cr_ref(), t, k, e0, pl) {
            continue;
        }
        if max_gp != 0 {
            let mut gp = (g.cr_ref().pin & xalloc).count_ones() as u32;
            for p in pl.p0..pl.p0 + pl.n as u32 {
                gp += (!g.cr_ref().self_lay.parts[p as usize].v) as u32;
            }
            if gp > max_gp {
                continue;
            }
        }
        for p in pl.p0..pl.p0 + pl.n as u32 {
            let ps = g.cr_ref().self_lay.parts[p as usize];
            let r = ps.reg + ast::pick(ps.v, v0, 0);
            g.pin_part_x(p, r);
            g.cr_mut().pin |= bit(r);
        }
        let cr = g.cr_mut();
        cr.va.index_mut(x as usize).home = H_PASSED;
        cr.va.index_mut(x as usize).off = k as i32;
    }
    let cr = g.cr_mut();
    cr.fixed_busy |= cr.pin;
}

/// Emit edge `e` into the framed-entry code buffer (`ecode`/`ec`) when its moves need the frame.
pub(package) fn entry_code<G: RegGen + Mover + NativeGen>(g: &mut G, e: u32, max_left: u8) u32 {
    if !g.cr_ref().frame_edge(e) || !place::edge_list(g, e) || !g.frame_moves() {
        return NONE;
    }
    let at = g.cr_ref().blk_at.len() as u32;
    g.cr_mut().blk_at.push(NONE);
    let epos = g.swap_ecode_x(true);
    g.cr_mut().eat.push(epos);
    let nf = g.cr_ref().fix.len();
    let nr = g.cr_ref().rels.len();
    let k = g.cr_ref().b().edge_target(e);
    place::record_left(g.cr_mut(), k, max_left);
    g.cr_mut().framing = true;
    resolve_moves(g);
    g.goto(k, true);
    let cr = g.cr_mut();
    cr.framing = false;
    for j in nf..cr.fix.len() {
        let f = cr.fix[j];
        cr.efix.push(f);
    }
    cr.fix.truncate(nf);
    for j in nr..cr.rels.len() {
        let r = cr.rels[j];
        cr.erels.push(r);
    }
    cr.rels.truncate(nr);
    let _ = g.swap_ecode_x(false);
    return at;
}

/// Late edge stub or frame-entry stub for edge `e`; NONE when `e` branches to its target directly.
pub(package) fn stub_of<G: RegGen + NativeGen>(g: &mut G, e: u32) u32 {
    let cr = g.cr_ref();
    let li = cr.lv.late_index(cr.lv.order[cr.pos as usize], e);
    if li != NONE {
        return cr.b().blocks.len() as u32 + li;
    }
    return g.entry_code(e);
}

/// Emit edge `e`'s parallel moves; fail shrink-wrapping if a warm edge needs the frame.
pub(package) fn edge_moves<G: RegGen + Mover + NativeGen>(g: &mut G, e: u32) {
    if !place::edge_list(g, e) {
        return;
    }
    if !g.cr_ref().framing && g.cr_ref().frame_edge(e) && g.frame_moves() {
        g.cr_mut().shrink_bad = true;
    }
    resolve_moves(g);
}

/// Emit edge `e`'s moves (or jump to its entry stub) and branch to its target.
pub(package) fn edge_jump<G: RegGen + Mover + NativeGen>(g: &mut G, e: u32, force: bool) {
    let s = g.entry_code(e);
    if s != NONE {
        g.goto(s, true);
        return;
    }
    edge_moves(g, e);
    let tg = g.cr_ref().b().edge_target(e);
    g.goto(tg, force);
}

/// Whether rare-block call `i` can keep the currently saved scratch homes (`cr.csave`/`cr.csown`) saved.
pub(package) fn keeps_saved(cr: &mut Core, i: u32, m0: u64, wide_mask: u64, wide_max: u32) bool {
    if !cr.rarec[i as usize] {
        return false;
    }
    let us = cr.lv.uses_of(i);
    for q in 0..us.len() {
        let x = cr.vx(us[q]);
        for k in 0..cr.csown.len() {
            if cr.csown[k] == x {
                return false;
            }
        }
        for k in 0..cr.crel_x.len() {
            if cr.crel_x[k] == x {
                return false;
            }
        }
    }
    let b = cr.b();
    let mut m = m0;
    // Each step clears one register's bit: at most 64 steps.
    while m != 0 {
        let r = m.trailing_zeros() as u8;
        m &= m - 1;
        let x = cr.owner[r as usize];
        if !cr.live_on(x) || cr.lv.dead_past(b, x, i) || (wide_mask & bit(r)) != 0 && type_bytes(cr.xty(x), cr.ptr) <= wide_max {
            continue;
        }
        let mut found = false;
        for k in 0..cr.csave.len() {
            found = found || cr.csave[k] == r && cr.csown[k] == x;
        }
        for k in 0..cr.crel_r.len() {
            found = found || cr.crel_r[k] == r && cr.crel_x[k] == x;
        }
        if !found {
            return false;
        }
    }
    return true;
}

/// Compile every block in layout order, release trailing segments, and emit late stubs.
pub(package) fn emit_blocks<G: RegGen + Mover + NativeGen>(g: &mut G, n_arr: usize, leak_msg: str) bool {
    let nb = g.cr_ref().lv.order.len();
    for q in 0..nb {
        let k = g.cr_ref().lv.order[q];
        if g.cr_ref().shrink && g.cr_ref().fat == NONE && g.cr_ref().lv.after[k as usize] {
            g.entry_flush(k);
        }
        if !block(g, q as u32, n_arr) {
            return false;
        }
    }
    if g.cr_ref().lv.segd.len() != 0 {
        g.cr_mut().seg_leave(nb as u32);
    }
    let cr = g.cr_mut();
    cr.fixed_busy &= cr.pin;
    assert(cr.fixed_busy == 0, leak_msg);
    if !g.cr_ref().stubs_out {
        place::late_stubs(g);
    }
    return true;
}

/// Compile the block at layout position `q`.
pub(package) fn block<G: RegGen + Mover + NativeGen>(g: &mut G, q: u32, n_arr: usize) bool {
    if !g.cr_ref().stubs_out && g.ends_jump(q) && g.cr_ref().late_ready(q) {
        place::late_stubs(g);
    }
    let b = g.cr_ref().b();
    let k = g.cr_ref().lv.order[q as usize];
    g.elide_jump_x(q, k);
    let at = g.code_pos();
    {
        let cr = g.cr_mut();
        cr.pos = q;
        cr.btest_x = NONE;
        cr.blk_at[k as usize] = at;
        cr.fixed_busy = cr.fixed_busy & cr.pin | cr.lv.bmask[q as usize];
        if !cr.lv.continues(b, q) {
            cr.clear_non_fixed(q, k);
        }
    }
    if g.cr_ref().lv.segd.len() != 0 {
        place::seg_block(g, q, k);
    }
    g.cr_mut().save_late_va(k);
    g.block_enter_x(k);
    let at2 = g.code_pos();
    place::seed_left(g.cr_mut(), k, at2, n_arr);
    let bk = b.blocks[k as usize];
    let dbg = g.cr_ref().p().debug;
    let mut kept: usize = 0;
    for i in bk.start..bk.start + bk.len {
        if kept != 0 && !g.keeps_saved(i) {
            g.restore_scratch(kept);
            kept = 0;
        }
        if dbg {
            let pos = g.code_pos() as u64;
            place::row(&mut g.cr_mut().rows, pos, b.locs[i as usize]);
        }
        let ist = g.code_pos();
        g.cr_mut().ist = ist;
        g.begin_inst(i);
        if g.skip_inst_x(i) {
            g.end_inst();
            continue;
        }
        let fresh = g.code_pos() == g.cr_ref().arr_at;
        let saved = if kept != 0 {
            kept
        } else {
            g.save_scratch(i)
        };
        kept = 0;
        if fresh {
            let pos = g.code_pos();
            g.cr_mut().arr_at = pos;
        }
        if !g.inst(i) {
            return false;
        }
        if saved != 0 && g.cr_ref().rarec[i as usize] && i + 1 < bk.start + bk.len && g.cr_ref().rarec[i as usize + 1] {
            kept = saved;
        } else {
            g.restore_scratch(saved);
        }
        g.end_inst();
    }
    g.cr_mut().release_ends(q);
    return true;
}

/// Shared two-way branch emitter: `test` takes edge `et`, else `ef`.
pub(package) fn branch2<G: RegGen + Mover + NativeGen>(g: &mut G, test: BTest, et: u32, ef: u32) {
    let b = g.cr_ref().b();
    let st = stub_of(g, et);
    let sf = stub_of(g, ef);
    let cur_blk = g.cr_ref().lv.order[g.cr_ref().pos as usize];
    if st != NONE && g.cr_ref().lv.late_index(cur_blk, et) != NONE {
        g.cr_mut().join_note(b.edge_target(et));
    }
    if sf != NONE && g.cr_ref().lv.late_index(cur_blk, ef) != NONE {
        g.cr_mut().join_note(b.edge_target(ef));
    }
    let mt = st == NONE && g.cr_ref().moves_needed(et);
    let mf = sf == NONE && g.cr_ref().moves_needed(ef);
    let tt = ast::pick(st != NONE, st, b.edge_target(et));
    let tf = ast::pick(sf != NONE, sf, b.edge_target(ef));
    let q = g.cr_ref().pos as usize + 1;
    let next = if q < g.cr_ref().lv.order.len() && !g.cr_ref().crosses(g.cr_ref().lv.order[q]) {
        g.cr_ref().lv.order[q]
    } else {
        NONE
    };
    g.note_zero_x(test, tt, tf, mt, mf);
    let inv = g.invert_btest_x(test);
    let sp = g.sp_reg();
    let fp = g.fp_reg();
    let both_free_et = mt && mf && g.cr_ref().moves_within(et, ef) && g.keeps_test_x(test, ef) && g.cr_ref().homes_free(
        ef,
        et,
        true,
        sp,
        fp,
    );
    let both_free_ef = mt && mf && g.cr_ref().moves_within(ef, et) && g.keeps_test_x(test, et) && g.cr_ref().homes_free(
        et,
        ef,
        true,
        sp,
        fp,
    );
    if !mt && !mf || mt && mf && test.kind == 0 && g.cr_ref().same_moves(et, ef) || both_free_et || both_free_ef {
        if mt && mf && test.kind == 0 && g.cr_ref().same_moves(et, ef) {
            g.moves_before_x(test, et);
        } else if both_free_et || both_free_ef {
            g.moves_before_x(test, ast::pick(both_free_et, ef, et));
        }
        if tt == next {
            g.cr_mut().join_note(tt);
            g.cbranch_x(inv, tf);
        } else if tf != next && g.cr_ref().colder(et, ef) {
            g.cbranch_x(inv, tf);
            g.goto(tt, false);
        } else {
            g.cbranch_x(test, tt);
            g.goto(tf, false);
        }
    } else if mt && !mf && !g.cr_ref().colder(et, ef) && (tt != next && g.early_ok_x(test, et, ef) || g.early_moves_x(
        test,
        et,
        ef,
    )) {
        g.moves_before_x(test, et);
        if tt == next {
            g.cr_mut().join_note(tt);
            g.cbranch_x(inv, tf);
        } else {
            g.cbranch_x(test, tt);
            g.goto(tf, false);
        }
    } else if !mt && mf && !g.cr_ref().colder(ef, et) && (tf != next && g.early_ok_x(test, ef, et) || g.early_moves_x(
        test,
        ef,
        et,
    )) {
        g.moves_before_x(test, ef);
        if tf == next {
            g.cr_mut().join_note(tf);
            g.cbranch_x(test, tt);
        } else {
            g.cbranch_x(inv, tf);
            g.goto(tt, false);
        }
    } else if mt && mf && tt != next && !g.cr_ref().colder(et, ef) && g.early_ok_x(test, et, ef) {
        g.moves_before_x(test, et);
        g.branch_over_x(test, tt, ef);
    } else if mt && mf && tf != next && !g.cr_ref().colder(ef, et) && g.early_ok_x(test, ef, et) {
        g.moves_before_x(test, ef);
        g.branch_over_x(inv, tf, et);
    } else if mt && !mf {
        g.branch_over_x(inv, tf, et);
    } else if !mt && mf {
        g.branch_over_x(test, tt, ef);
    } else {
        g.branch_both_x(test, tt, tf, et, ef);
    }
}

/// Shared terminator dispatcher (`O_JMP`, `O_BR`, `O_SWITCH`, `O_RET`, `O_PANIC`, `O_UNREACHABLE`).
pub(package) fn terminator<G: RegGen + Mover + NativeGen>(g: &mut G, i: u32, t: Inst, msg: str) bool {
    let op = t.op;
    let b = g.cr_ref().b();
    place::edge_homes(g, t);
    if op == O_JMP {
        place::spill_live_out(g);
        let st = stub_of(g, t.a);
        if st != NONE {
            let cur_blk = g.cr_ref().lv.order[g.cr_ref().pos as usize];
            if g.cr_ref().lv.late_index(cur_blk, t.a) != NONE {
                g.cr_mut().join_note(b.edge_target(t.a));
            }
            g.goto(st, true);
            return true;
        }
        edge_moves(g, t.a);
        g.goto(b.edge_target(t.a), false);
        return true;
    }
    if op == O_BR {
        if g.branch_conj_x(t) {
            return true;
        }
        let test = g.branch_cond_x(t);
        place::spill_live_out(g);
        branch2(g, test, t.b, t.c);
        return true;
    }
    if op == O_SWITCH {
        g.switch_term(t);
        return true;
    }
    if op == O_RET {
        if i != g.cr_ref().tail_ret {
            ret(g, t);
        }
        return true;
    }
    if op == O_PANIC {
        let p = g.cr_ref().p();
        let m = p.spell(p.msgs[b.msgs[t.a as usize] as usize]);
        g.panic_x(t, m);
        return true;
    }
    if op == O_UNREACHABLE {
        // A non-intrinsic call right before `unreachable` never returns: omit the dead trap instruction
        // (`brk #1` / `ud2`); unwinders look up `LR - 1` / `RIP - 1`, which stays inside the call.
        let bk = b.blocks[g.cr_ref().lv.def_blk[i as usize] as usize];
        if i > bk.start {
            let prev = b.insts[i as usize - 1];
            if prev.op == O_CALL && g.cr_ref().intrinsic(prev.a).len() == 0 || prev.op == O_CALLIND {
                return true;
            }
        }
        g.trap_x();
        return true;
    }
    assert(false, msg);
    return false;
}

/// Shared return emitter: place result in ABI registers or sret memory, then jump to epilogue.
pub(package) fn ret<G: RegGen + NativeGen>(g: &mut G, t: Inst) {
    let b = g.cr_ref().b();
    let rl = g.cr_ref().self_lay.ret;
    let rt = b.pool[b.sig as usize + 2];
    let np = b.pool[b.sig as usize];
    if rl.kind == ab::L_REG {
        let i = g.cr_ref().cur;
        let def_blk = g.cr_ref().lv.def_blk[i as usize] as usize;
        if (rt & AGG) != 0 && i > b.blocks[def_blk].start && g.cr_ref().rstore[i as usize - 1] != 0 {
            // Already in part registers (`ret_moves`).
        } else if (rt & AGG) != 0 {
            let pv = VPARAM | b.blocks[0].param_start + np;
            let (base, off) = g.addr_x(pv, 0);
            for q in 0..rl.n as u32 {
                let pa = g.cr_ref().self_lay.parts[(rl.p0 + q) as usize];
                g.part_mem_x(true, pa, base, off + pa.off);
            }
        } else if g.cr_ref().ret_in_vreg(t.a) {
            let pa = g.cr_ref().self_lay.parts[rl.p0 as usize];
            g.ret_vreg_x(t, pa);
        } else if in_mem(g.cr_ref().vt(t.a)) {
            let (base, off) = mloc(g, t.a);
            for q in 0..rl.n as u32 {
                let pa = g.cr_ref().self_lay.parts[(rl.p0 + q) as usize];
                g.part_mem_x(true, pa, base, off + pa.off);
            }
        } else {
            let pa = g.cr_ref().self_lay.parts[rl.p0 as usize];
            let r = pa.reg + ast::pick(pa.v, g.vreg0(), 0);
            g.ret_scalar_x(t, rt, r);
        }
    } else {
        g.ret_sret_x(t, rt);
    }
    g.emit_epi_jump_x();
}

/// Shared tick-thunk call emitter (`TK_PRE`, `TK_BOTH`), choosing GP-only thunks when no vector register
/// is held or reserved at instruction `i`.
pub(package) fn tick_call<G: RegGen + NativeGen>(g: &mut G, i: u32) bool {
    let both = g.cr_ref().tick[i as usize] == place::TK_BOTH;
    let vmask = ~0u64 << g.vreg0() as u64;
    let gp_only = {
        let cr = g.cr_ref();
        ((cr.held | cr.fixed_busy | cr.lock | cr.tmps) & vmask) == 0
    };
    let sym = if both {
        ast::pick(gp_only, place::TK_BOTH_GP_SYM, place::TK_BOTH_SYM)
    } else {
        ast::pick(gp_only, place::TK_PRE_GP_SYM, place::TK_PRE_SYM)
    };
    let th = g.cr_ref().obj().sym(sym);
    let u0 = g.cr_ref().lv.uses[i as usize] != 0;
    let u1 = both && g.cr_ref().lv.uses[i as usize + 1] != 0;
    // Detect single-use tick result consumed only by an adjacent `icmp eq/ne ..., 0` feeding `br`/`select`:
    // test the thunk's scratch result (`r11d`/`w16`) directly in flags, skipping destination register alloc + copy.
    let mut fuse_cmp: u32 = NONE;
    let mut fuse_eq = false;
    let prim_idx = ast::pick(both, i + 1, i);
    let prim_used = ast::pick(both, u1, u0);
    if prim_used && g.cr_ref().lv.uses[prim_idx as usize] == 1 && g.cr_ref().va[prim_idx as usize].home == H_NONE && !g.cr_ref().homed(
        prim_idx,
    ) && g.cr_ref().lv.seen(prim_idx) == prim_idx {
        let b = g.cr_ref().b();
        let bk = b.blocks[g.cr_ref().lv.def_blk[i as usize] as usize];
        let nxt = prim_idx + 1;
        if nxt < bk.start + bk.len {
            let u = b.insts[nxt as usize];
            if u.op == O_ICMP && (u.aux == C_EQ || u.aux == C_NE) && !g.cr_ref().lv.pfold[nxt as usize] && g.cr_ref().lv.conj[nxt as usize] == 0 && g.cr_ref().va[nxt as usize].home == H_NONE && !g.cr_ref().homed(
                nxt,
            ) && g.cr_ref().lv.seen(nxt) == nxt && g.cr_ref().fusable(nxt, nxt) {
                let mut k: u64 = 1;
                if u.a == prim_idx && g.cr_ref().const_of(u.b, &mut k) && k == 0 || u.b == prim_idx && g.cr_ref().const_of(
                    u.a,
                    &mut k,
                ) && k == 0 {
                    fuse_cmp = nxt;
                    fuse_eq = u.aux == C_EQ;
                }
            }
        }
    }
    let need_rd0 = u0 && (both || fuse_cmp == NONE);
    let need_rd1 = u1 && fuse_cmp == NONE;
    // Allocate destination registers before emitting the call so any eviction/spill happens while the
    // thunk's result scratch registers (`IP0`/`IP1` or `r10`/`r11`) are free. Lock `rd0` while allocating
    // `rd1` so `def(i + 1)` cannot evict or alias `rd0` before `tick_emit_x` writes it.
    let l0 = g.cr_ref().lock;
    let rd0 = if need_rd0 {
        let r = g.def(i);
        g.cr_mut().lock |= bit(r);
        r
    } else {
        NOREG
    };
    let rd1 = if need_rd1 {
        g.def(i + 1)
    } else {
        NOREG
    };
    g.cr_mut().lock = l0;
    g.tick_emit_x(th, both, i);
    if rd0 != NOREG {
        g.tick_move_x(rd0, both);
    }
    if rd1 != NOREG {
        g.tick_move_x(rd1, false);
    }
    if fuse_cmp != NONE {
        g.tick_test_x(fuse_cmp, fuse_eq);
    }
    return true;
}

/// Shared shrink-wrapping feasibility check (`a64gen` and `x64gen`).
pub(package) fn shrinkable<G: RegGen + NativeGen>(g: &mut G, width: u32, relayout: bool, check_rpo: bool) (bool, bool) {
    let b = g.cr_ref().b();
    if g.cr_ref().prot || g.cr_ref().opf != 0 {
        return (false, false);
    }
    for k in 0..b.slots.len() {
        if b.slots[k].align_log2 > 4 {
            return (false, false);
        }
    }
    let mut framed = Vector::<bool>::new();
    framed.resize_default(b.blocks.len());
    let mut any = false;
    let mut warm = Vector::<u32>::new();
    let mut more = false;
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        let d = g.cr_ref().lv.def_blk[i];
        let dead = d == NONE || if check_rpo {
            g.cr_ref().lv.rpo[d as usize] == NONE
        } else {
            g.cr_ref().lv.pos[d as usize] == NONE
        };
        if dead || !g.shrink_inst_x(i as u32, t) {
            continue;
        }
        if !g.cr_ref().lv.rare[d as usize] {
            if warm.len() as u32 < lv::WARM_CALLS {
                warm.push(i as u32);
            } else if b.insts.len() as u32 > lv::WARM_SIZE {
                return (false, false);
            } else {
                more = true;
            }
        }
        framed[d as usize] = true;
        any = true;
    }
    if !any {
        return (false, false);
    }
    return place::shrink_eval(g.cr_mut(), &framed, &warm, more, width, relayout);
}

/// Shared naked function emitter: assemble each `O_ASM` template and define the function symbol.
pub(package) fn naked<G: RegGen + NativeGen>(g: &mut G, s: u32) bool {
    let b = g.cr_ref().b();
    let p = g.cr_ref().p();
    for i in 0..b.insts.len() {
        if b.insts[i].op != O_ASM {
            continue;
        }
        let tpl = String::from_str(p.spell(p.msgs[b.msgs[asm_template(b, b.insts[i].c) as usize] as usize]));
        if !g.asm_emit_x(&tpl) {
            return false;
        }
    }
    let ps = p.syms[s as usize];
    let cold = g.cold_text();
    let o = g.cr_ref().obj();
    let k2 = o.sym(p.spell(ps.name));
    let sec = place::text_section(o, p, ps, cold);
    if sec == ob::NOSEC {
        return g.cr_mut().refuse("too many sections");
    }
    let fl = place::func_flags(ps, !g.cr_ref().local, true);
    g.emit_naked_obj_x(sec, k2, fl);
    return true;
}

/// Move values `vs` into registers `rs` via one parallel move, then materialize constants/addresses.
pub(package) fn args_to<G: RegGen + Mover>(g: &mut G, vs: []Value, rs: []u8) {
    let sp = g.sp_reg();
    let fp = g.fp_reg();
    let v0 = g.vreg0();
    g.cr_mut().mv.truncate(0);
    for k in 0..vs.len() {
        let src = place::loc_of(&g.cr_ref().va, g.cr_ref().vx(vs[k]), sp, fp);
        if src.kind != LC_VAL {
            let bytes = type_bytes(g.cr_ref().vt(vs[k]), g.cr_ref().ptr);
            g.cr_mut().push_mv_reg(src, rs[k], rs[k] >= v0, bytes);
        }
    }
    resolve_moves(g);
    for k in 0..vs.len() {
        if place::loc_of(&g.cr_ref().va, g.cr_ref().vx(vs[k]), sp, fp).kind == LC_VAL {
            g.materialize(vs[k], rs[k]);
        }
    }
}

/// Prepare C runtime-call arguments `vs` into registers `rs` with narrow-integer zero extension.
pub(package) fn rt_args<G: RegGen + Mover + NativeGen>(g: &mut G, vs: []Value, rs: []u8, a64: bool) {
    let mut keep = Vector::<u32>::with_capacity(vs.len());
    for k in 0..vs.len() {
        let x = g.cr_ref().vx(vs[k]);
        if g.cr_ref().va[x as usize].reg != NOREG {
            keep.push(x);
        }
    }
    g.cr_mut().clob = ~0u64;
    g.spill_around_call(&keep, true);
    if a64 {
        let sp = g.sp_reg();
        let fp = g.fp_reg();
        let mut vals = Vector::<bool>::with_capacity(vs.len());
        g.cr_mut().mv.truncate(0);
        for k in 0..vs.len() {
            let src = place::loc_of(&g.cr_ref().va, g.cr_ref().vx(vs[k]), sp, fp);
            vals.push(src.kind == LC_VAL);
            if src.kind != LC_VAL {
                let bytes = type_bytes(g.cr_ref().vt(vs[k]), g.cr_ref().ptr);
                g.cr_mut().push_mv_reg(src, rs[k], false, bytes);
            }
        }
        resolve_moves(g);
        g.forget_caller_saved();
        for k in 0..vs.len() {
            if vals[k] {
                g.materialize(vs[k], rs[k]);
            }
        }
    } else {
        args_to(g, vs, rs);
    }
    for k in 0..vs.len() {
        let ty = g.cr_ref().vt(vs[k]);
        let nb = type_bytes(ty, g.cr_ref().ptr);
        let mut c: u64 = 0;
        if nb < 8 && !(a64 && g.cr_ref().const_of(vs[k], &mut c) && c >> (nb * 8) as u64 == 0) {
            g.ext_reg_x(false, nb * 8, rs[k], rs[k]);
        }
    }
    if !a64 {
        g.forget_caller_saved();
    }
}

/// Shared intrinsic template immediate expansion (`call`).
pub(package) fn call_expand(cr: &mut Core, t: Inst, tpl: str, text: &mut String) bool {
    if tpl.len() == 0 {
        return true;
    }
    let b = cr.b();
    let np = b.pool[t.b as usize];
    cr.cimm.truncate(0);
    cr.cknown.truncate(0);
    for k in 0..np {
        let mut u: u64 = 0;
        let kn = cr.const_of(b.pool[(t.c + k) as usize], &mut u);
        cr.cknown.push(kn);
        cr.cimm.push(u as i64);
    }
    if !intrin::expand(tpl, cr.cimm[0..cr.cimm.len()], cr.cknown[0..cr.cknown.len()], text) {
        return cr.refuse("an intrinsic's immediate argument of no constant value");
    }
    return true;
}

/// Shared 2-round intrinsic vector argument & result renaming (`call`).
/// Returns `(rres, rmov, stepped, chained, to_mask)`.
pub(package) fn call_vrename<G: RegGen + NativeGen>(
    g: &mut G,
    i: u32,
    t: Inst,
    tpl: str,
    text: &mut String,
    a64: bool,
    rreg: u32,
    valloc: u64,
) (u8, u32, u32, bool, u64) {
    let b = g.cr_ref().b();
    let np = b.pool[t.b as usize];
    let v0 = g.vreg0();
    let tx = text.as_str();
    fill(&mut g.cr_mut().cren, np as usize, false);
    if tpl.len() == 0 {
        if !a64 {
            for k in 0..np {
                let loc = g.cr_ref().lay.locs[k as usize];
                if g.cr_ref().lay.imm_arg(loc, g.cr_ref().clob) {
                    g.cr_mut().cren[k as usize] = true;
                }
            }
        }
        return (NOREG, NONE, NONE, false, 0);
    }
    let mut wait = Vector::<bool>::new();
    fill(&mut wait, np as usize, false);
    let mut from = Vector::<u32>::new();
    let mut to = Vector::<u32>::new();
    let mut rres = NOREG;
    let mut stepped = NONE;
    let mut chained = false;
    let mut src: (u32, u32) = (99, 99);
    for round in 0..2u32 {
        for k in 0..np {
            let loc = g.cr_ref().lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            let x = g.cr_ref().vx(v);
            let vr = g.cr_ref().va[x as usize].reg;
            let mut ok = tpl.len() != 0 && g.cr_ref().lay.whole_vreg(loc, g.cr_ref().vt(v)) && vr != NOREG && vr >= v0;
            let named = ok && (g.cr_ref().clob & bit(vr)) != 0 && vr != v0 + g.cr_ref().lay.parts[loc.p0 as usize].reg;
            if round == 0 && named {
                wait[k as usize] = true;
                continue;
            }
            if round == 1 && !wait[k as usize] {
                continue;
            }
            ok = ok && !named && (a64 || !intrin::vfixed(tx, g.cr_ref().lay.parts[loc.p0 as usize].reg));
            for j in 0..to.len() {
                ok = ok && to[j] != (vr - v0) as u32;
            }
            let pr = if ok {
                g.cr_ref().lay.parts[loc.p0 as usize].reg as u32
            } else {
                0u32
            };
            if a64 {
                ok = ok && !intrin::vlisted(tx, pr);
            }
            let mut split = false;
            if ok && intrin::vwrites(a64, tx, pr) {
                let rl = g.cr_ref().lay.ret;
                let whole = rres == NOREG && g.cr_ref().lay.whole_vreg(rl, t.ty);
                if whole && rreg == pr && g.cr_ref().dies(x) {
                    rres = vr;
                } else if whole && rreg == pr {
                    let (st_ok, st_val) = g.call_vren_step_x(i, x, vr);
                    if st_ok {
                        rres = vr;
                        stepped = st_val;
                    } else {
                        split = src.0 == 99 && vr != v0 + pr as u8 && intrin::vsplit_dest(a64, tx, pr);
                        ok = split;
                    }
                } else {
                    split = src.0 == 99 && vr != v0 + pr as u8 && intrin::vsplit_dest(a64, tx, pr);
                    ok = split;
                }
            }
            let imm_ok = !a64 && g.cr_ref().lay.imm_arg(loc, g.cr_ref().clob);
            g.cr_mut().cren[k as usize] = ok || imm_ok;
            if split {
                src = (pr, vr - v0);
            } else if ok {
                from.push(pr);
                to.push(vr - v0);
                g.cr_mut().clob &= ~bit(v0 + pr as u8);
            }
        }
    }
    let mut rmov = NONE;
    let rl = g.cr_ref().lay.ret;
    if tpl.len() != 0 && rres == NOREG && g.cr_ref().lay.whole_vreg(rl, t.ty) && g.cr_ref().live_on(g.cr_ref().vx(i)) && if a64 {
        !intrin::vlisted(tx, rreg)
    } else {
        !intrin::vfixed(tx, rreg as u8)
    } {
        let mut taken = g.cr_ref().clob | g.cr_ref().lock | g.cr_ref().tmps;
        for j in 0..to.len() {
            taken |= bit(v0 + to[j] as u8);
        }
        let free = valloc & ~taken & ~g.cr_ref().held;
        let (f, st, ch) = g.call_vren_pick_x(i, free, taken, src);
        if f != NOREG {
            if st != NONE {
                stepped = st;
            }
            chained = ch;
            rmov = rreg;
            rres = f;
            from.push(rreg);
            to.push(f - v0);
            let cr = g.cr_mut();
            cr.clob &= ~bit(v0 + rreg as u8);
            cr.clob |= bit(f);
        }
    }
    if !a64 && rmov != NONE {
        for k in 0..np {
            let loc = g.cr_ref().lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            let vr = g.cr_ref().va[g.cr_ref().vx(v) as usize].reg;
            if g.cr_ref().cren[k as usize] || vr != v0 + rmov as u8 || !g.cr_ref().lay.whole_vreg(loc, g.cr_ref().vt(v)) {
                continue;
            }
            let pa = g.cr_ref().lay.parts[loc.p0 as usize].reg as u32;
            let mut named = pa == rmov || intrin::vwrites(false, tx, pa);
            for j in 0..from.len() {
                named = named || from[j] == pa;
            }
            if !named {
                g.cr_mut().cren[k as usize] = true;
                from.push(pa);
                to.push(rmov);
                g.cr_mut().clob &= ~bit(v0 + pa as u8);
            }
        }
    }
    let mut to_mask: u64 = 0;
    for j in 0..to.len() {
        to_mask |= bit(v0 + to[j] as u8);
    }
    if from.len() != 0 || src.0 != 99 {
        let mut renamed = String::new();
        intrin::vrename(a64, tx, from[0..from.len()], to[0..to.len()], src, &mut renamed);
        *text = renamed;
        if rres != NOREG {
            g.cr_mut().clob |= bit(rres);
        }
    }
    return (rres, rmov, stepped, chained, to_mask);
}

/// Shared call operand classification (`other`, `late`, `crefmv`, `keep`, `resmv`).
pub(package) fn call_collect_keep<G: RegGen + NativeGen>(
    g: &mut G,
    i: u32,
    t: Inst,
    tpl_len: usize,
    a64: bool,
    late: &mut Vector<u32>,
    keep: &mut Vector<u32>,
    crefmv: &mut Vector<bool>,
) bool {
    late.truncate(0);
    keep.truncate(0);
    let mut other = replace(&mut g.cr_mut().cother, Vector::<u32>::new());
    other.truncate(0);
    let cr = g.cr_ref();
    let b = cr.b();
    let sig = t.b;
    let np = b.pool[sig as usize];
    let rt = b.pool[sig as usize + 2];
    let nops = np + ((rt & AGG) != 0) as u32;
    let v0 = g.vreg0();
    for k in 0..nops {
        let v = b.pool[(t.c + k) as usize];
        let ref_agg = !a64 && k < np && cr.lay.locs[k as usize].kind == ab::L_REF_REG && g.call_by_ref_x(t, k);
        if !ref_agg && (k == np || cr.lay.locs[k as usize].kind != ab::L_REG || (b.pool[(sig + 3 + k) as usize] & AGG) != 0) {
            other.push(cr.vx(v));
        }
        if k == np || cr.lay.locs[k as usize].kind == ab::L_REF_REG && !g.call_by_ref_x(t, k) {
            late.push(cr.vx(v));
        }
    }
    if t.op == O_CALLIND {
        other.push(cr.vx(t.a));
        late.push(cr.vx(t.a));
    }
    let mut resmv = false;
    if a64 {
        crefmv.truncate(0);
        for k in 0..nops {
            let x = cr.vx(b.pool[(t.c + k) as usize]);
            let mut n = (t.op == O_CALLIND && cr.vx(t.a) == x) as u32;
            for q in 0..nops {
                n += (cr.vx(b.pool[(t.c + q) as usize]) == x) as u32;
            }
            let by_ref = if k == np {
                cr.lay.ret.kind == ab::L_SRET
            } else {
                cr.lay.locs[k as usize].kind == ab::L_REF_REG && (b.pool[(sig + 3 + k) as usize] & AGG) != 0
            };
            crefmv.push(tpl_len == 0 && by_ref && cr.va[x as usize].reg != NOREG && n == 1);
        }
        resmv = nops > np && crefmv[np as usize];
        // A by-reference argument handled in `call_reg_moves` (`crefmv[k]`, `n == 1`) is never read in
        // `call_post_args`, so `late_away` need not relocate it out of argument registers.
        for k in 0..np {
            if crefmv[k as usize] {
                let x = cr.vx(b.pool[(t.c + k) as usize]);
                let mut w: usize = 0;
                for q in 0..late.len() {
                    if late[q] != x {
                        late[w] = late[q];
                        w += 1;
                    }
                }
                late.truncate(w);
            }
        }
    } else if tpl_len == 0 && nops > np && cr.lay.ret.kind == ab::L_SRET {
        let x = cr.vx(b.pool[(t.c + np) as usize]);
        let mut n = (t.op == O_CALLIND && cr.vx(t.a) == x) as u32;
        for q in 0..nops {
            n += (cr.vx(b.pool[(t.c + q) as usize]) == x) as u32;
        }
        resmv = n == 1 && cr.va[x as usize].reg != NOREG;
    }
    if resmv {
        keep.push(cr.vx(b.pool[(t.c + np) as usize]));
    }
    for k in 0..np {
        let v = b.pool[(t.c + k) as usize];
        let x = cr.vx(v);
        let mut shared = false;
        for q in 0..other.len() {
            shared = shared || other[q] == x;
        }
        let mut after = false;
        for q in 0..late.len() {
            after = after || late[q] == x;
        }
        let vty = cr.vt(v);
        let loc = cr.lay.locs[k as usize];
        let agg = (b.pool[(sig + 3 + k) as usize] & AGG) != 0;
        let pm = tpl_len == 0 && agg && cr.parts_moved(v, loc, late, v0, cr.frame_addr(v, g.sp_reg(), g.fp_reg(), 0).0);
        if pm || a64 && crefmv[k as usize] || loc.kind == ab::L_STACK && !after && cr.va[x as usize].reg != NOREG {
            keep.push(x);
            continue;
        }
        let ref_agg = !a64 && loc.kind == ab::L_REF_REG && g.call_by_ref_x(t, k);
        if !shared && (ref_agg || loc.kind == ab::L_REG && !agg && (!in_mem(vty) || cr.lay.whole_vreg(loc, vty))) && cr.va[x as usize].reg != NOREG {
            keep.push(x);
        }
    }
    let (lo, hi) = cr.lv.relayed_of(i);
    for q in lo..hi {
        let x = cr.vx(b.insts[(cr.lv.relayed[q as usize] & 0xFFFFFFFF) as usize].b);
        if cr.va[x as usize].reg != NOREG {
            keep.push(x);
        }
    }
    g.cr_mut().cother = other;
    return resmv;
}

/// Shared parallel register-argument move phase of `call`.
pub(package) fn call_reg_moves<G: RegGen + Mover + NativeGen>(
    g: &mut G,
    i: u32,
    t: Inst,
    tpl_len: usize,
    a64: bool,
    rmov: u32,
    rres: u8,
    resmv: bool,
    sret_reg: u8,
    ctarget: u8,
    late: &Vector<u32>,
    crefmv: &Vector<bool>,
) {
    let b = g.cr_ref().b();
    let sig = t.b;
    let np = b.pool[sig as usize];
    let sp = g.sp_reg();
    let fp = g.fp_reg();
    let v0 = g.vreg0();
    let mut rvals = Vector::<u64>::new();
    {
        let cr = g.cr_mut();
        cr.mv.truncate(0);
        cr.cmoved.truncate(0);
        cr.cclean.truncate(0);
        cr.crelay.truncate(0);
    }
    for k in 0..np {
        let loc = g.cr_ref().lay.locs[k as usize];
        let v = b.pool[(t.c + k) as usize];
        let vty = g.cr_ref().vt(v);
        let x = g.cr_ref().vx(v);
        let va = g.cr_ref().va[x as usize];
        let src = place::loc_of(&g.cr_ref().va, x, sp, fp);
        let agg = (b.pool[(sig + 3 + k) as usize] & AGG) != 0;
        if a64 && tpl_len != 0 && g.cr_ref().lay.imm_arg(loc, g.cr_ref().clob) {
            g.cr_mut().push_call_flags(true, true, true);
            continue;
        }
        if a64 && crefmv[k as usize] {
            let pr = g.cr_ref().lay.parts[loc.p0 as usize].reg;
            if !g.call_arrived_x(x, pr) {
                g.cr_mut().push_mv_reg(src, pr, false, 8);
            }
            g.cr_mut().push_call_flags(true, true, true);
            continue;
        }
        if va.home == H_PASSED {
            let pl = g.cr_ref().self_lay.locs[va.off as usize];
            for q in 0..loc.n as u32 {
                let pa = g.cr_ref().lay.parts[(loc.p0 + q) as usize];
                let sr = g.call_pin_reg_x(pl.p0 + q);
                g.cr_mut().push_mv_reg(
                    lc_reg(sr),
                    pa.reg + ast::pick(pa.v, v0, 0),
                    pa.v,
                    ast::pick(pa.v && pa.size > 8, 16u32, 8u32),
                );
            }
            g.cr_mut().push_call_flags(true, true, true);
            continue;
        }
        if loc.kind == ab::L_REG && agg && place::relay_parts(g, i, v, loc, &mut rvals) {
            g.cr_mut().push_call_flags(true, true, true);
            continue;
        }
        if tpl_len == 0 && loc.kind == ab::L_REG && agg && g.cr_ref().parts_moved(
            v,
            loc,
            late,
            v0,
            g.cr_ref().frame_addr(v, sp, fp, 0).0,
        ) {
            for q in 0..loc.n as u32 {
                let pa = g.cr_ref().lay.parts[(loc.p0 + q) as usize];
                g.cr_mut().push_mv_reg(lc_mem(va.reg, pa.off as i32), pa.reg + ast::pick(pa.v, v0, 0), pa.v, pa.size);
            }
            g.cr_mut().push_call_flags(true, true, true);
            continue;
        }
        if !a64 && loc.kind == ab::L_REF_REG && g.call_by_ref_x(t, k) {
            let moved = src.kind != LC_VAL;
            if moved {
                let pr = g.cr_ref().lay.parts[loc.p0 as usize].reg;
                g.cr_mut().push_mv_reg(src, pr, false, 8);
            }
            g.cr_mut().push_call_flags(moved, false, moved);
            continue;
        }
        let mv = loc.kind == ab::L_REG && !agg && (!in_mem(vty) || g.cr_ref().lay.whole_vreg(loc, vty)) && src.kind != LC_VAL;
        let ren = g.cr_ref().cren[k as usize];
        let clean = !ren && (va.reg != NOREG && va.clean && !g.cr_ref().narrow(v) || va.reg == NOREG && (va.home == H_SLOT || va.home == H_ARG) || g.cr_ref().lv.zero_param(
            b,
            v,
        ) || g.cr_ref().arrived_ext(v, false) || g.cr_ref().is_clean_z(v, false));
        g.cr_mut().push_call_flags(mv || ren, clean, false);
        if !mv || ren {
            continue;
        }
        let pa = g.cr_ref().lay.parts[loc.p0 as usize];
        let dst_r = if pa.v && pa.reg as u32 == rmov {
            rres
        } else {
            pa.reg + ast::pick(pa.v, v0, 0)
        };
        if !pa.v && g.call_arrived_x(x, dst_r) {
            continue;
        }
        let bytes = type_bytes(vty, g.cr_ref().ptr);
        g.cr_mut().push_mv_reg(src, dst_r, pa.v, bytes);
    }
    if resmv {
        let src = place::loc_of(&g.cr_ref().va, g.cr_ref().vx(b.pool[(t.c + np) as usize]), sp, fp);
        g.cr_mut().push_mv_reg(src, sret_reg, false, 8);
    }
    resolve_moves(g);
    g.forget_caller_saved();
    {
        let cr = g.cr_mut();
        cr.fixed_busy &= ~cr.pin;
        cr.pin = 0;
        if ctarget != NOREG {
            cr.lock |= bit(ctarget);
        }
    }
    for q in 0..rvals.len() {
        g.materialize(rvals[q] as u32, (rvals[q] >> 32) as u8);
    }
}

/// Shared post-move argument setup and sret pointer setup (`call`).
pub(package) fn call_post_args<G: RegGen + NativeGen>(
    g: &mut G,
    i: u32,
    t: Inst,
    rmov: u32,
    rres: u8,
    resmv: bool,
    sret_reg: u8,
    agg_tmp: u8,
) {
    let b = g.cr_ref().b();
    let sig = t.b;
    let np = b.pool[sig as usize];
    let rt = b.pool[sig as usize + 2];
    let v0 = g.vreg0();
    for k in 0..np {
        if g.cr_ref().crelay[k as usize] {
            continue;
        }
        let loc = g.cr_ref().lay.locs[k as usize];
        let v = b.pool[(t.c + k) as usize];
        let pt = b.pool[(sig + 3 + k) as usize];
        let agg = (pt & AGG) != 0;
        let vty = g.cr_ref().vt(v);
        if g.call_post_special_x(t, k, v, loc) {
            continue;
        }
        if loc.kind != ab::L_REG {
            continue;
        }
        if g.cr_ref().cmoved[k as usize] {
            let r = g.cr_ref().lay.parts[loc.p0 as usize].reg;
            if loc.ext == 2 {
                g.ext_reg_x(true, type_bits(vty, g.cr_ref().ptr), r, r);
            } else if loc.ext != 0 && !g.cr_ref().cclean[k as usize] {
                g.ext_reg_x(false, type_bits(vty, g.cr_ref().ptr), r, r);
            }
            continue;
        }
        if agg {
            let (fr, base, off) = g.cr_ref().frame_addr(v, g.sp_reg(), g.fp_reg(), agg_tmp);
            if !fr {
                g.materialize(v, agg_tmp);
            }
            for q in 0..loc.n as u32 {
                let pa = g.cr_ref().lay.parts[(loc.p0 + q) as usize];
                g.part_mem_x(true, pa, base, off + pa.off);
            }
        } else if in_mem(vty) && !(g.cr_ref().lay.whole_vreg(loc, vty) && g.cr_ref().va[g.cr_ref().vx(v) as usize].home == H_REMAT) {
            let (base, off) = mloc(g, v);
            for q in 0..loc.n as u32 {
                let mut pa = g.cr_ref().lay.parts[(loc.p0 + q) as usize];
                if pa.v && pa.reg as u32 == rmov {
                    pa.reg = rres - v0;
                }
                g.part_mem_x(true, pa, base, off + pa.off);
            }
        } else {
            let pa = g.cr_ref().lay.parts[loc.p0 as usize];
            let r = if pa.v && pa.reg as u32 == rmov {
                rres
            } else {
                pa.reg + ast::pick(pa.v, v0, 0)
            };
            if loc.ext != 0 {
                let arr = g.cr_ref().arrived_ext(v, loc.ext == 2);
                materialize_ext(g, v, r, loc.ext == 2, type_bits(vty, g.cr_ref().ptr), arr);
            } else {
                g.materialize(v, r);
            }
        }
    }
    if g.cr_ref().lay.ret.kind == ab::L_SRET && !resmv {
        if (rt & AGG) != 0 {
            g.materialize(b.pool[(t.c + np) as usize], sret_reg);
        } else {
            let d = g.cr_mut().call_result_into(i);
            g.lea_sp_x(sret_reg, d);
        }
    }
}

/// Shared call return-value placement (`call`).
pub(package) fn call_result<G: RegGen + NativeGen>(
    g: &mut G,
    i: u32,
    t: Inst,
    _a64: bool,
    rreg: u32,
    rres: u8,
    stepped: u32,
    chained: bool,
    agg_tmp: u8,
) {
    let b = g.cr_ref().b();
    let np = b.pool[t.b as usize];
    let rt = b.pool[t.b as usize + 2];
    let rl = g.cr_ref().lay.ret;
    if rl.kind != ab::L_REG {
        return;
    }
    if (rt & AGG) != 0 && g.cr_ref().rload[i as usize] != 0 {
        g.relay_result(i);
        return;
    }
    if (rt & AGG) != 0 {
        let rv = b.pool[(t.c + np) as usize];
        let (base, off) = if (rv & (VPARAM | VFLAG)) == 0 && b.insts[rv as usize].op == O_SLOTADDR && g.cr_ref().salias[b.insts[rv as usize].a as usize] == NONE {
            (g.sp_reg(), g.cr_ref().slot_off[b.insts[rv as usize].a as usize] as i64)
        } else {
            g.materialize(rv, agg_tmp);
            (agg_tmp, 0i64)
        };
        for q in 0..rl.n as u32 {
            let pa = g.cr_ref().lay.parts[(rl.p0 + q) as usize];
            g.part_mem_x(false, pa, base, off + pa.off as i64);
        }
        return;
    }
    if stepped != NONE || chained {
        g.call_result_step_x(i, rres, stepped, chained);
        return;
    }
    let v0 = g.vreg0();
    if g.cr_ref().lay.whole_vreg(rl, t.ty) {
        let r = if rres != NOREG {
            rres
        } else {
            v0 + rreg as u8
        };
        result_in(g, i, r);
        return;
    }
    if in_mem(t.ty) {
        let d = g.cr_mut().mdef(i);
        let sp = g.sp_reg();
        for q in 0..rl.n as u32 {
            let pa = g.cr_ref().lay.parts[(rl.p0 + q) as usize];
            g.part_mem_x(false, pa, sp, d + pa.off);
        }
        return;
    }
    let pa = g.cr_ref().lay.parts[rl.p0 as usize];
    result_in(g, i, pa.reg + ast::pick(pa.v, v0, 0));
}

/// Shared inline-assembly lowering (`asm_inst`) for both `a64gen` (`x64 == false`) and `x64gen` (`x64 == true`).
pub(package) fn asm_inst<G: RegGen + NativeGen>(
    g: &mut G,
    i: u32,
    t: Inst,
    x64: bool,
    clob_fn: fn(str) u8,
    fmt_fn: fn(&mut String, u8, u8, u8, i64, u8, bool) bool,
    ev_mask: u64,
    keep_mask: u64,
    gp_pool: u64,
    fp_pool: u64,
    scratch_gp: u8,
    scratch_fp: u8,
    scratch_out: u8,
) bool {
    let b = g.cr_ref().b();
    let p = g.cr_ref().p();
    let r = t.c;
    let no = asm_nout(b, r);
    let n = no + asm_nin(b, r);
    let mut clob: u64 = 0;
    for k in 0..asm_nclob(b, r) {
        let cname = p.spell(p.msgs[b.msgs[asm_clob(b, r, k) as usize] as usize]);
        if !x64 {
            if cname == "sp" || cname == "wsp" || cname == "fp" || cname == "x29" || cname == "w29" || cname == "x31" || cname == "w31" || (cname == "x18" || cname == "w18") && (gp_pool & bit(
                18,
            )) == 0 {
                return g.cr_mut().refuse("an asm clobber names a reserved register");
            }
        }
        let cr = clob_fn(cname);
        if cr != NOREG {
            clob |= bit(cr);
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
            g.cr_ref().vt(v)
        };
        let mut c: u8 = 0xFF;
        let mut rg: u8 = NOREG;
        let mut pl = false;
        let mut ec = false;
        let mut tie: u32 = NONE;
        for j in 0..con.len() {
            let ch = con.byte_at(j);
            if ch == b'+' {
                pl = true;
            } else if x64 && ch == b'&' {
                ec = true;
            } else if x64 && (ch == b'a' || ch == b'b' || ch == b'c' || ch == b'd' || ch == b'S' || ch == b'D') {
                c = AK_GP;
                rg = (switch ch {
                    b'a' => 0u8,
                    b'b' => 3u8,
                    b'c' => 1u8,
                    b'd' => 2u8,
                    b'S' => 6u8,
                    _ => 7u8,
                });
            } else if ch == b'r' || x64 && (ch == b'q' || ch == b'Q' || ch == b'R' || ch == b'g') {
                c = AK_GP;
            } else if !x64 && ch == b'w' || x64 && (ch == b'x' || ch == b'v') {
                c = AK_FP;
            } else if ch == b'm' || !x64 && ch == b'Q' || x64 && ch == b'o' {
                c = AK_MEM;
            } else if ch == b'i' || ch == b'n' || x64 && ch == b'e' || ch >= b'I' && ch <= b'N' {
                c = AK_IMM;
            } else if ch >= b'0' && ch <= b'9' && k >= no {
                tie = ch - b'0';
            }
        }
        if tie != NONE {
            if tie >= no || cls[tie as usize] == AK_MEM {
                return g.cr_mut().refuse("an asm input matches no register output");
            }
            c = cls[tie as usize];
            rg = reg[tie as usize];
        }
        if c == 0xFF {
            return g.cr_mut().refuse("an asm constraint this generator does not take");
        }
        if c == AK_FP && !is_float(ty) || k < no && c == AK_IMM || c == AK_GP && is_float(ty) {
            return g.cr_mut().refuse("an asm operand of the wrong class for its type");
        }
        if x64 {
            if rg != NOREG && tie == NONE && k >= no && (taken & ~clob & bit(rg)) != 0 && (in_named & bit(rg)) == 0 {
                for j in 0..no {
                    if reg[j as usize] == rg && !early[j as usize] && !plus[j as usize] {
                        tie = j;
                    }
                }
            }
            if rg != NOREG && tie == NONE {
                if (taken & bit(rg)) != 0 {
                    return g.cr_mut().refuse("two asm operands name one register, or a clobbered one");
                }
                taken |= bit(rg);
                if k >= no {
                    in_named |= bit(rg);
                }
            }
        } else if tie == NONE && c != AK_IMM {
            let free = ast::pick(c == AK_FP, fp_pool, gp_pool) & ~taken;
            if free == 0 {
                return g.cr_mut().refuse("an asm with more register operands than the free registers");
            }
            rg = free.trailing_zeros() as u8;
            taken |= bit(rg);
        }
        let mut kv: u64 = 0;
        if c == AK_IMM && !g.cr_ref().const_of(v, &mut kv) {
            return g.cr_mut().refuse("an asm immediate operand of no constant value");
        }
        cls.push(c);
        reg.push(rg);
        tys.push(ty);
        imm.push(kv as i64);
        plus.push(pl);
        ties.push(tie);
        early.push(ec);
    }
    if x64 {
        for k in 0..n as usize {
            let c = cls[k];
            if ties[k] != NONE {
                reg.set(k, reg[ties[k] as usize]);
                continue;
            }
            if reg[k] != NOREG || c == AK_IMM || c == AK_MEM && k >= no as usize {
                continue;
            }
            let free = ast::pick(c == AK_FP, fp_pool, gp_pool) & ~taken;
            if free == 0 {
                return g.cr_mut().refuse("an asm with more register operands than the free registers");
            }
            let rg = free.trailing_zeros() as u8;
            taken |= bit(rg);
            reg.set(k, rg);
        }
    }
    let mut ev = taken & ev_mask;
    // Each step clears one register's bit: at most 64 steps.
    while ev != 0 {
        let er = ev.trailing_zeros() as u8;
        ev &= ev - 1;
        place::evict(g, er);
    }
    let keep = taken & keep_mask;
    g.cr_mut().csr |= keep;
    let mut saved = Vector::<(u8, i64)>::new();
    let mut m = keep & g.cr_ref().held;
    // Each step clears one register's bit: at most 64 steps.
    while m != 0 {
        let cr = m.trailing_zeros() as u8;
        m &= m - 1;
        let off = g.cr_mut().slot_alloc(16, 16) as i64;
        g.save_slot_x(cr, off, true);
        saved.push((cr, off));
    }
    let sp = g.sp_reg();
    let mut mem_slots = Vector::<i64>::new();
    let passes = ast::pick(x64, 2u32, 1u32);
    for pass in 0..passes {
        for k in 0..n {
            let rg = reg[k as usize];
            if x64 && (rg != NOREG && (keep & bit(rg)) != 0) != (pass == 1) {
                continue;
            }
            let v = b.pool[(t.a + k) as usize];
            let c = cls[k as usize];
            if k < no {
                if c == AK_MEM {
                    g.materialize(v, rg);
                } else if plus[k as usize] {
                    g.materialize(v, scratch_gp);
                    g.load_at_x(tys[k as usize], rg, scratch_gp, 0);
                }
                continue;
            }
            if c == AK_MEM {
                let off = g.cr_mut().slot_alloc(16, 16) as i64;
                let tr = ast::pick(is_float(tys[k as usize]), scratch_fp, scratch_gp);
                g.materialize(v, tr);
                g.store_at_x(tys[k as usize], tr, sp, off);
                if x64 {
                    imm.set(k as usize, off);
                } else {
                    g.lea_sp_x(rg, off);
                }
                mem_slots.push(off);
            } else if c != AK_IMM {
                g.materialize(v, rg);
            }
        }
    }
    let tpl = p.spell(p.msgs[b.msgs[asm_template(b, r) as usize] as usize]);
    let mut text = String::new();
    let why = place::format_asm_tpl(i, tpl, no, n, x64, &cls, &reg, &tys, &imm, fmt_fn, &mut text);
    if why.len() != 0 {
        return g.cr_mut().refuse(why);
    }
    if !g.asm_emit_x(&text) {
        return false;
    }
    if x64 {
        for k in 0..mem_slots.len() {
            g.cr_mut().free_slots.push(16u64 << 32 | (mem_slots[k] as u32) as u64);
        }
    }
    let mut out_slot = Vector::<i64>::new();
    if x64 {
        for k in 0..no {
            let rg = reg[k as usize];
            if cls[k as usize] != AK_MEM && (keep & bit(rg)) != 0 {
                let off = g.cr_mut().slot_alloc(16, 16) as i64;
                g.store_at_x(tys[k as usize], rg, sp, off);
                out_slot.push(off);
            } else {
                out_slot.push(-1);
            }
        }
    }
    for k in 0..saved.len() {
        let (cr, off) = saved[k];
        g.save_slot_x(cr, off, false);
        g.cr_mut().free_slots.push(16u64 << 32 | (off as u32) as u64);
    }
    if !x64 {
        for k in 0..mem_slots.len() {
            g.cr_mut().free_slots.push(16u64 << 32 | (mem_slots[k] as u32) as u64);
        }
    }
    for k in 0..no {
        if cls[k as usize] == AK_MEM {
            continue;
        }
        let ty = tys[k as usize];
        g.materialize(b.pool[(t.a + k) as usize], scratch_gp);
        let mut rg = reg[k as usize];
        if x64 && out_slot[k as usize] >= 0 {
            let os = out_slot[k as usize];
            rg = scratch_out;
            g.load_at_x(ty, rg, sp, os);
            g.cr_mut().free_slots.push(16u64 << 32 | (os as u32) as u64);
        }
        g.store_at_x(ty, rg, scratch_gp, 0);
    }
    return true;
}

/// Shared `O_TRUNC` and `O_BITCAST` branches of `convert128`; returns true if handled.
pub(package) fn convert128_mem<G: RegGen + NativeGen>(g: &mut G, i: u32, t: Inst) bool {
    if t.op == O_TRUNC {
        let h = lv::pair_high(g.cr_ref().b(), &g.cr_ref().lv.pfold, i);
        let (base, off) = mloc(g, ast::pick(h == VNONE, t.a, h));
        let rd = g.def(i);
        g.load_at_x(T_I64, rd, base, off + ast::pick(h == VNONE, 0i64, 8i64));
        return true;
    }
    if t.op == O_BITCAST {
        let (base, off) = mloc(g, t.a);
        let d = g.cr_mut().mdef(i);
        let sp = g.sp_reg();
        g.copy_mem_x(sp, d, base, off, 16);
        return true;
    }
    return false;
}

/// Shared memory-to-memory and vector<->scalar `O_BITCAST` branches of `convert`.
pub(package) fn convert_vec_mem<G: RegGen + NativeGen>(g: &mut G, i: u32, t: Inst, from: u8, to: u8) bool {
    if t.op != O_BITCAST {
        return false;
    }
    let sp = g.sp_reg();
    if in_mem(from) && in_mem(to) {
        let (base, off) = mloc(g, t.a);
        let d = g.cr_mut().mdef(i);
        g.copy_mem_x(sp, d, base, off, type_bytes(to, g.cr_ref().ptr));
        return true;
    }
    if in_mem(from) {
        let (base, off) = mloc(g, t.a);
        let rd = g.def(i);
        g.load_at_x(to, rd, base, off);
    } else {
        let ra = g.reg(t.a);
        let d = g.cr_mut().mdef(i);
        g.store_at_x(from, ra, sp, d);
    }
    return true;
}

/// Name of the C library memory block routine (`memset`, `memmove`, `memcpy`).
pub(package) const fn mem_block_name(t: Inst, overlap: bool) str<'static> {
    if t.op == O_MEMSET {
        return "memset";
    }
    return ast::pick(overlap, "memmove", "memcpy");
}

/// Vector `v` in a vector register: its held register, else loaded into `scratch`.
pub(package) fn vec_use<G: RegGen + NativeGen>(g: &mut G, v: Value, scratch: u8) u8 {
    let r = g.cr_ref().va[g.cr_ref().vx(v) as usize].reg;
    if r != NOREG {
        g.cr_mut().lock |= bit(r);
        return r;
    }
    let (base, off) = mloc(g, v);
    g.load_at_x(g.cr_ref().vt(v), scratch, base, off);
    return scratch;
}

/// Where memory value `v` lives: `(base, off)`, spilling any dirty register copy first.
pub(package) fn mloc<G: RegGen + NativeGen>(g: &mut G, v: Value) (u8, i64) {
    let x = g.cr_ref().vx(v);
    place::spill(g, x);
    let va = g.cr_ref().va[x as usize];
    if va.home == H_ARG {
        return (g.fp_reg(), va.off);
    }
    if va.home == H_REF {
        let s: u8 = ast::pick(g.vreg0() == 32, 17u8, 11u8);
        let sp = g.sp_reg();
        g.load_at_x(T_PTR, s, sp, va.off);
        return (s, 0);
    }
    assert(va.home == H_SLOT, "gen_core: a memory value without a slot");
    return (g.sp_reg(), va.off);
}

/// Load i128 memory value `v` into two fresh temporaries `(lo, hi)`.
pub(package) fn load128<G: RegGen + NativeGen>(g: &mut G, v: Value) (u8, u8) {
    let lo = g.tmp(false);
    let hi = g.tmp(false);
    let (base, off) = mloc(g, v);
    g.load_at_x(T_I64, lo, base, off);
    g.load_at_x(T_I64, hi, base, off + 8);
    return (lo, hi);
}

/// Store `(lo, hi)` as i128 instruction `i`'s memory value.
pub(package) fn store128<G: RegGen + NativeGen>(g: &mut G, i: u32, lo: u8, hi: u8) {
    let off = g.cr_mut().mdef(i);
    let sp = g.sp_reg();
    g.store_at_x(T_I64, lo, sp, off);
    g.store_at_x(T_I64, hi, sp, off + 8);
}

/// Spill any vector operand in `ops` (whose width <= `max_vbytes`) with a dirty register copy.
pub(package) fn sync_ops<G: RegGen>(g: &mut G, ops: &[Value; 4], max_vbytes: u32) {
    for k in 0..4 {
        let v = ops[k];
        if v != VNONE {
            let t = g.cr_ref().vt(v);
            if is_vec(t) && (type_bytes(t, 8) == 8 || type_bytes(t, 8) <= max_vbytes && type_bytes(t, 8) >= 16) {
                place::spill(g, g.cr_ref().vx(v));
            }
        }
    }
}

/// Shared parallel-move execution (`Mover::do_move`) for both backends.
pub(package) fn do_move<G: RegGen + NativeGen>(
    g: &mut G,
    src: Lc,
    dst: Lc,
    v: bool,
    bytes: u32,
    scratch_v: u8,
    scratch_gp: u8,
) {
    if src.kind == LC_MEM && dst.kind == LC_MEM {
        g.copy_mem_x(dst.reg, dst.off, src.reg, src.off, bytes);
        return;
    }
    let t = if v && bytes == 4 {
        T_F32
    } else if v && bytes == 8 {
        T_F64
    } else if v && bytes == 16 {
        vec_type(T_I64, 2)
    } else if v && bytes == 32 {
        vec_type(T_I64, 4)
    } else if v && bytes == 64 {
        vec_type(T_I64, 8)
    } else {
        int_type(bytes)
    };
    if dst.kind == LC_REG {
        if src.kind == LC_REG {
            g.move_reg(t, dst.reg, src.reg);
        } else if src.kind == LC_MEM {
            g.load_at_x(t, dst.reg, src.reg, src.off);
        } else {
            g.materialize(g.cr_ref().xval(src.val), dst.reg);
        }
        return;
    }
    let s = ast::pick(v, scratch_v, scratch_gp);
    let mut k: u64 = 1;
    let r = if src.kind == LC_REG {
        src.reg
    } else if g.vreg0() == 32 && !v && g.cr_ref().const_of(g.cr_ref().xval(src.val), &mut k) && k == 0 {
        31u8
    } else {
        g.materialize(g.cr_ref().xval(src.val), s);
        s
    };
    g.store_at_x(t, r, dst.reg, dst.off);
}

/// Shared settle/seg_store/advance prefix of `end_inst`.
pub(package) fn end_inst_pre<G: RegGen>(g: &mut G) {
    let cur = g.cr_ref().cur;
    if g.cr_ref().va[cur as usize].home != H_FIXED {
        place::settle(g, cur);
    }
    g.cr_mut().stepping = false;
    place::seg_store(g);
    let cr = g.cr_mut();
    let b = cr.b();
    cr.lv.advance(b, cur);
}

/// Shared result-store parallel move (`ret_moves`); returns `[lo, hi]` half values (for x64 vector halves).
pub(package) fn ret_moves<G: RegGen + Mover + NativeGen>(g: &mut G, i: u32, has_halves: bool) [Value; 2] {
    let b = g.cr_ref().b();
    let bk = b.blocks[g.cr_ref().lv.def_blk[i as usize] as usize];
    let end = bk.start + bk.len - 1;
    let rl = g.cr_ref().self_lay.ret;
    let sp = g.sp_reg();
    let fp = g.fp_reg();
    let v0 = g.vreg0();
    g.cr_mut().mv.truncate(0);
    let mut seen: u32 = 0;
    let mut vals = Vector::<u64>::new();
    let mut halves: [Value; 2] = [VNONE, VNONE];
    let mut j = end;
    while j > i {
        j -= 1;
        let sq = g.cr_ref().rstore[j as usize] - 1;
        let q = sq & ~place::SPAN;
        let v = b.insts[j as usize].b;
        if has_halves && (sq & (place::HALF_LO | place::HALF_HI)) != 0 {
            let h = ((sq & place::HALF_HI) != 0) as usize;
            if halves[h] == VNONE {
                halves[h] = v;
            }
            continue;
        }
        if has_halves && (sq & place::SPAN) != 0 && (seen >> q + 1 & 1) == 0 {
            seen |= 1u32 << q + 1;
            g.ret_span_hi_x(q, v);
        }
        if (seen >> q & 1) != 0 {
            continue;
        }
        seen |= 1u32 << q;
        let pa = g.cr_ref().self_lay.parts[(rl.p0 + q) as usize];
        let r = pa.reg + ast::pick(pa.v, v0, 0);
        let src = place::loc_of(&g.cr_ref().va, g.cr_ref().vx(v), sp, fp);
        if src.kind == LC_VAL {
            vals.push(r as u64 << 32 | v as u64);
            continue;
        }
        let vsz = type_bytes(g.cr_ref().vt(v), g.cr_ref().ptr);
        g.cr_mut().push_mv_reg(src, r, pa.v, ast::pick(pa.v, pa.size, vsz.min(pa.size)));
    }
    resolve_moves(g);
    for k in 0..vals.len() {
        g.materialize(vals[k] as u32, (vals[k] >> 32) as u8);
    }
    return halves;
}

const fn relay_home_ready(cr: &place::Core, i: u32, x: u32) bool {
    if cr.va[x as usize].home == H_FIXED {
        return true;
    }
    if !cr.homed(x) {
        return false;
    }
    let s = cr.lv.seg_of(x, cr.lv.pos[cr.lv.def_blk[x as usize] as usize]);
    if s == NONE {
        return false;
    }
    let r = cr.seg_reg[s as usize];
    let o = cr.owner[r as usize];
    if o != NONE && o != x && cr.read_now(o) {
        return false;
    }
    return cr.early(i, x, r);
}

/// Shared aggregate call-result relay (`relay_result`) for both backends.
pub(package) fn relay_result<G: RegGen + Mover + NativeGen>(g: &mut G, i: u32, two_pass: bool) {
    let b = g.cr_ref().b();
    let rl = g.cr_ref().lay.ret;
    let v0 = g.vreg0();
    let mut ret_lock: u64 = 0;
    for k in 1..g.cr_ref().rload[i as usize] + 1 {
        let j = i + k;
        g.cr_mut().taken.push(j);
        let x = g.cr_ref().vx(j);
        if !g.cr_ref().live_on(x) {
            continue;
        }
        let pa = g.cr_ref().lay.parts[(rl.p0 + place::result_part(&g.cr_ref().lay, g.cr_ref().ptr, b.insts[j as usize])) as usize];
        let rb = bit(pa.reg + ast::pick(pa.v, v0, 0));
        ret_lock |= rb;
        g.cr_mut().lock |= rb;
    }
    if !two_pass {
        let mut bound: u64 = 0;
        for k in 1..g.cr_ref().rload[i as usize] + 1 {
            let j = i + k;
            let pa = g.cr_ref().lay.parts[(rl.p0 + place::result_part(
                &g.cr_ref().lay,
                g.cr_ref().ptr,
                b.insts[j as usize],
            )) as usize];
            let r = pa.reg + ast::pick(pa.v, v0, 0);
            let x = g.cr_ref().vx(j);
            if !g.cr_ref().live_on(x) {
                continue;
            }
            if relay_home_ready(g.cr_ref(), i, x) || ((bound | g.cr_ref().fixed_busy) & bit(r)) != 0 {
                let rd = g.def(j);
                g.move_reg(g.cr_ref().vt(j), rd, r);
            } else {
                g.cr_mut().bind(x, r);
                bound |= 1u64 << r as u64;
            }
        }
        return;
    }
    g.cr_mut().mv.truncate(0);
    let mut homes: u64 = 0;
    let mut bound: u64 = 0;
    let mut pass0: u32 = 0;
    for pass in 0..2u32 {
        for k in 1..g.cr_ref().rload[i as usize] + 1 {
            let j = i + k;
            let pa = g.cr_ref().lay.parts[(rl.p0 + place::result_part(
                &g.cr_ref().lay,
                g.cr_ref().ptr,
                b.insts[j as usize],
            )) as usize];
            let r = pa.reg + ast::pick(pa.v, v0, 0);
            let x = g.cr_ref().vx(j);
            if !g.cr_ref().live_on(x) {
                continue;
            }
            let fixed = if pass == 0 {
                let ok = relay_home_ready(g.cr_ref(), i, x);
                if ok {
                    pass0 |= 1u32 << k - 1;
                }
                ok
            } else {
                (pass0 >> k - 1 & 1) != 0
            };
            if fixed != (pass == 0) {
                continue;
            }
            if !fixed && ((homes | bound | g.cr_ref().fixed_busy) & bit(r)) == 0 {
                g.cr_mut().bind(x, r);
                bound |= bit(r);
                continue;
            }
            let rd = g.def(j);
            homes |= bit(rd);
            g.cr_mut().push_mv_reg(lc_reg(r), rd, pa.v, 8);
        }
    }
    resolve_moves(g);
    g.cr_mut().lock &= ~(ret_lock & ~(homes | bound));
}

/// Shared compiler-rt i128/float call (`rt_call128`) for arm64 and System V x86-64.
pub(package) fn rt_call128<G: RegGen + Mover + NativeGen>(
    g: &mut G,
    i: u32,
    name: str,
    xa: Value,
    ya: Value,
    gp_arg: fn(u32) u8,
    ret_lo: u8,
    ret_hi: u8,
    a64: bool,
) bool {
    let v0 = g.vreg0();
    let mut gr: u32 = 0;
    let mut vs = Vector::<Value>::with_capacity(2);
    let mut rs = Vector::<u8>::with_capacity(2);
    for k in 0..2 {
        let v = ast::pick(k == 0, xa, ya);
        if v == VNONE {
            continue;
        }
        let ty = g.cr_ref().vt(v);
        if ty == T_I128 {
            gr += 2;
        } else {
            vs.push(v);
            rs.push(ast::pick(is_v(ty), v0, gp_arg(gr)));
            gr += (!is_v(ty)) as u32;
        }
    }
    if vs.len() != 0 {
        args_to(g, vs[0..vs.len()], rs[0..rs.len()]);
    }
    gr = 0;
    for k in 0..2 {
        let v = ast::pick(k == 0, xa, ya);
        if v == VNONE {
            continue;
        }
        let ty = g.cr_ref().vt(v);
        if ty == T_I128 {
            let (base, off) = mloc(g, v);
            g.load_at_x(T_I64, gp_arg(gr), base, off);
            g.load_at_x(T_I64, gp_arg(gr + 1), base, off + 8);
            gr += 2;
        } else if !is_v(ty) {
            gr += 1;
        }
    }
    g.call_sym_x(name);
    let ty = g.cr_ref().b().insts[i as usize].ty;
    if ty == T_I128 {
        store128(g, i, ret_lo, ret_hi);
    } else {
        let rr = ast::pick(is_v(ty), v0, ret_lo);
        if a64 {
            let x2 = g.cr_ref().vx(i);
            if g.cr_ref().live_on(x2) {
                if g.cr_ref().homed(x2) {
                    let rd = g.def(i);
                    g.move_reg(ty, rd, rr);
                } else {
                    g.cr_mut().bind(x2, rr);
                }
            }
        } else {
            result_in(g, i, rr);
        }
    }
    return true;
}

/// Collect frequency-weighted ABI call-argument, call-return, memset/memcpy, and return hints
/// into `cr.lv.ch_at`/`cr.lv.ch_val` using exact cached `CallLayout`s (`g.lay_index`), covering
/// loops, multi-use values, block/entry params, aggregate-bearing calls, and indirect calls.
pub(package) fn plan_call_hints<G: RegGen + NativeGen>(g: &mut G) {
    let b = g.cr_ref().b();
    let ni = b.insts.len();
    let nv = ni + b.params.len();
    let v0 = g.vreg0();
    let mut pairs = replace(&mut g.cr_mut().lv.ch_pairs, Vector::<u64>::new());
    let mut freqs = replace(&mut g.cr_mut().lv.ch_freqs, Vector::<u64>::new());
    pairs.truncate(0);
    freqs.truncate(0);
    for i in 0..ni {
        let db = g.cr_ref().lv.def_blk[i];
        if db == NONE || g.cr_ref().lv.pos[db as usize] == NONE {
            continue;
        }
        let t = b.insts[i];
        let f = g.cr_ref().lv.freq[db as usize].max(1).min(lv::SEG_WT);
        if t.op == O_MEMSET || t.op == O_MEMCPY {
            let args: [Value; 3] = [t.a, t.b, t.c];
            for k in 0..3u32 {
                let v = args[k as usize];
                if v == VNONE || (v & VFLAG) != 0 {
                    continue;
                }
                let ax = g.cr_ref().vx(v) as usize;
                if ax < nv && !in_mem(g.cr_ref().vt(v)) {
                    let r = g.gp_arg_x(k);
                    pairs.push(ax as u64 << 8 | r as u64);
                    freqs.push(f);
                }
            }
            continue;
        }
        if t.op != O_CALL && t.op != O_CALLIND {
            continue;
        }
        if t.op == O_CALL && g.cr_ref().intrinsic(t.a).len() != 0 {
            continue;
        }
        let li = g.lay_index(t);
        let cr = g.cr_ref();
        let lay = &cr.lays[li];
        if lay.ret.kind == ab::L_REG && lay.ret.n == 1 && t.ty != T_NONE && t.ty != T_I128 && !in_mem(t.ty) {
            let pa = lay.parts[lay.ret.p0 as usize];
            if is_v(t.ty) == pa.v {
                let r = pa.reg + ast::pick(pa.v, v0, 0);
                pairs.push(i as u64 << 8 | r as u64);
                freqs.push(f);
            }
        }
        let np = b.pool[t.b as usize] as usize;
        for k in 0..np.min(lay.locs.len()) {
            let loc = lay.locs[k];
            if loc.kind != ab::L_REG && loc.kind != ab::L_REF_REG || loc.n != 1 {
                continue;
            }
            let v = b.pool[t.c as usize + k];
            if v == VNONE || (v & VFLAG) != 0 {
                continue;
            }
            let ax = cr.vx(v) as usize;
            if ax >= nv {
                continue;
            }
            let ty = cr.vt(v);
            if loc.kind == ab::L_REG && (in_mem(ty) || ty == T_I128) {
                continue;
            }
            let pa = lay.parts[loc.p0 as usize];
            if loc.kind == ab::L_REG && is_v(ty) != pa.v {
                continue;
            }
            let r = pa.reg + ast::pick(pa.v, v0, 0);
            pairs.push(ax as u64 << 8 | r as u64);
            freqs.push(f);
        }
    }
    let cr = g.cr_mut();
    cr.lv.ch_at.truncate(0);
    cr.lv.ch_val.truncate(0);
    if pairs.len() == 0 {
        cr.lv.ch_pairs = pairs;
        cr.lv.ch_freqs = freqs;
        return;
    }
    fill(&mut cr.lv.ch_cnt, nv, 0);
    for p in 0..pairs.len() {
        cr.lv.ch_cnt[(pairs[p] >> 8) as usize] += 1;
    }
    cr.lv.ch_at.reserve(nv + 1);
    let mut tot: u32 = 0;
    for x in 0..nv {
        cr.lv.ch_at.push(tot);
        tot += cr.lv.ch_cnt[x];
    }
    cr.lv.ch_at.push(tot);
    cr.lv.ch_val.resize_default(tot as usize);
    cr.lv.ch_cur.truncate(0);
    cr.lv.ch_cur.reserve(nv);
    for x in 0..nv {
        cr.lv.ch_cur.push(cr.lv.ch_at[x]);
    }
    for p in 0..pairs.len() {
        let ax = (pairs[p] >> 8) as usize;
        let reg = pairs[p] & 0xFF;
        let f = freqs[p];
        let a = cr.lv.ch_at[ax] as usize;
        let e = cr.lv.ch_cur[ax] as usize;
        let mut merged = false;
        for q in a..e {
            if (cr.lv.ch_val[q] & 0xFF) == reg {
                let w = ((cr.lv.ch_val[q] >> 8) + f).min(lv::SEG_WT);
                cr.lv.ch_val[q] = w << 8 | reg;
                merged = true;
                break;
            }
        }
        if !merged {
            cr.lv.ch_val[e] = f << 8 | reg;
            cr.lv.ch_cur[ax] += 1;
        }
    }
    // Compact out any slots left empty by merging duplicate `(val, reg)` hints.
    let mut w: usize = 0;
    for x in 0..nv {
        let a = cr.lv.ch_at[x] as usize;
        let e = cr.lv.ch_cur[x] as usize;
        cr.lv.ch_at[x] = w as u32;
        for q in a..e {
            cr.lv.ch_val[w] = cr.lv.ch_val[q];
            w += 1;
        }
    }
    cr.lv.ch_at[nv] = w as u32;
    cr.lv.ch_val.truncate(w);
    cr.lv.ch_pairs = pairs;
    cr.lv.ch_freqs = freqs;
}

/// Shared per-block call and register-capacity summary loop of `plan_homes`.
pub(package) fn plan_block_calls<G: RegGen + NativeGen>(
    g: &mut G,
    need_min: u32,
    pins: u32,
    xtotal: u32,
    a64: bool,
    clobbers: fn(&Body, Inst) bool,
) {
    let b = g.cr_ref().b();
    let ni = b.insts.len();
    {
        let cr = g.cr_mut();
        cr.lv.cfirst.truncate(0);
        cr.lv.rcall.truncate(0);
        cr.lv.rat.truncate(0);
        cr.lv.clast.truncate(0);
        if a64 {
            cr.lv.scap.truncate(0);
            cr.lv.wfirst.truncate(0);
            cr.lv.wlast.truncate(0);
        } else {
            cr.lv.jcap.truncate(0);
            cr.lv.tcap.truncate(0);
            cr.lv.vfirst.truncate(0);
            cr.lv.vlast.truncate(0);
        }
    }
    let nq = g.cr_ref().lv.order.len();
    for p in 0..nq {
        let k = g.cr_ref().lv.order[p] as usize;
        let bk = b.blocks[k];
        let mut bn = need_min;
        let mut tn = need_min;
        let mut calls = false;
        let mut cf = NONE;
        let mut cl = NONE;
        let mut af = NONE;
        let mut al = NONE;
        let rlen = g.cr_ref().lv.rcall.len() as u32;
        g.cr_mut().lv.rat.push(rlen);
        for i in bk.start..bk.start + bk.len {
            let nd = g.need(i);
            if g.cr_ref().rarec[i as usize] {
                g.cr_mut().lv.rcall.push(i);
            }
            if a64 {
                bn = bn.max(nd);
            } else {
                tn = need_min.max(nd + ast::pick(k == 0 && !calls, pins, 0));
                bn = bn.max(tn);
                calls = calls || clobbers(b, b.insts[i as usize]);
            }
            if g.cr_ref().cpre[i as usize + 1] != g.cr_ref().cpre[i as usize] {
                cf = ast::pick(cf == NONE, i, cf);
                cl = i;
            }
            if g.block_aux_x(i) {
                af = ast::pick(af == NONE, i, af);
                al = i;
            }
        }
        let cr = g.cr_mut();
        if a64 && cr.lv.inner[k] != NONE && (bk.flags & (BLOCK_COLD | BLOCK_UNLIKELY | BLOCK_RARE)) == 0 && cf == NONE && bk.len <= 128 && cr.want.len() >= ni + b.params.len() {
            let mut die = [0u8; 128];
            let end_i = bk.start + bk.len;
            let mut seen = [NONE; 16];
            let mut nhot: u32 = 0;
            for q in 0..bk.param_len as u32 {
                let x = ni as u32 + bk.param_start + q;
                let w = cr.want[x as usize];
                if w != 0 && (w & lv::WANT_V) == 0 && nhot < 16 {
                    seen[nhot as usize] = x;
                    nhot += 1;
                }
            }
            for i in bk.start..end_i {
                let t = b.insts[i as usize];
                let gp = is_int(t.ty) || t.ty == T_PTR;
                let remat = t.op == O_ICONST || t.op == O_SYMADDR || t.op == O_SLOTADDR;
                if !cr.lv.pfold[i as usize] && !remat && gp && cr.want[i as usize] == 0 {
                    let last = cr.lv.last[i as usize];
                    if last > i && last < end_i {
                        die[(last - bk.start) as usize] += ast::pick(t.ty == T_I128, 2u8, 1u8);
                    }
                }
                let ua = cr.lv.ua[i as usize];
                let un = cr.lv.un[i as usize];
                for u in ua..ua + un {
                    let v = cr.lv.uv[u as usize];
                    if v == VNONE || (v & VFLAG) != 0 {
                        continue;
                    }
                    let x = ast::pick((v & VPARAM) != 0, ni as u32 + (v & ~VPARAM), v);
                    if x < cr.want.len() as u32 {
                        let w = cr.want[x as usize];
                        if w != 0 && (w & lv::WANT_V) == 0 && nhot < 16 {
                            let mut dup = false;
                            for j in 0..nhot as usize {
                                if seen[j] == x {
                                    dup = true;
                                    break;
                                }
                            }
                            if !dup {
                                seen[nhot as usize] = x;
                                nhot += 1;
                            }
                        }
                    }
                }
            }
            let mut cur: u32 = 0;
            let mut peak: u32 = 0;
            for i in bk.start..end_i {
                let t = b.insts[i as usize];
                let gp = is_int(t.ty) || t.ty == T_PTR;
                let remat = t.op == O_ICONST || t.op == O_SYMADDR || t.op == O_SLOTADDR;
                if !cr.lv.pfold[i as usize] && !remat && gp && cr.want[i as usize] == 0 {
                    let last = cr.lv.last[i as usize];
                    if last > i && last < end_i {
                        cur += ast::pick(t.ty == T_I128, 2u32, 1u32);
                        peak = peak.max(cur);
                    }
                }
                let d = die[(i - bk.start) as usize] as u32;
                cur = cur.saturating_sub(d);
            }
            let room = xtotal.saturating_sub(nhot);
            bn = bn.max(peak.min(room));
        }
        cr.lv.cfirst.push(cf);
        cr.lv.clast.push(cl);
        if a64 {
            cr.lv.scap.push(xtotal - bn.min(xtotal));
            cr.lv.wfirst.push(af);
            cr.lv.wlast.push(al);
        } else {
            cr.lv.vfirst.push(af);
            cr.lv.vlast.push(al);
            cr.lv.jcap.push(xtotal - bn);
            cr.lv.tcap.push(xtotal - tn);
        }
    }
    {
        let cr = g.cr_mut();
        let rlen = cr.lv.rcall.len() as u32;
        cr.lv.rat.push(rlen);
        cr.lv.ccount.truncate(0);
        cr.lv.ccount.extend_copy(&cr.cpre);
        if a64 {
            fill(&mut cr.lv.wcount, ni + 1, 0);
        }
    }
    if a64 {
        for i in 0..ni {
            let w = g.block_aux_x(i as u32) as u32;
            let prev = g.cr_ref().lv.wcount[i];
            g.cr_mut().lv.wcount[i + 1] = prev + w;
        }
    }
}

/// Collect caller-saved homes live past instruction `i` into `cr.csave`/`cr.csown`. Returns count of GP regs.
pub(package) fn save_scratch_collect<G: RegGen + NativeGen>(g: &mut G, i: u32, mut m: u64, wide: u64, all: bool) u32 {
    let v0 = g.vreg0();
    let mut nx: u32 = 0;
    while m != 0 {
        let r = m.trailing_zeros() as u8;
        m &= m - 1;
        let x = g.cr_ref().owner[r as usize];
        if g.kept_low_x(r, x) {
            continue;
        }
        let cr = g.cr_mut();
        let b = cr.b();
        let lives = if all {
            cr.live_on(x) && !cr.lv.dead_past(b, x, i)
        } else {
            cr.lv.seg_past[x as usize] && cr.seg_lives_past(x, i)
        };
        if !lives || (wide & bit(r)) != 0 && type_bytes(cr.xty(x), cr.ptr) <= 16 {
            continue;
        }
        if cr.can_reload_scratch(x) {
            cr.crel_r.push(r);
            cr.crel_x.push(x);
            continue;
        }
        cr.csave.push(r);
        cr.csown.push(x);
        nx += (r < v0) as u32;
    }
    return nx;
}

/// Reload caller-saved segment homes that skipped pre-call stores (`crel_r`/`crel_x`) directly
/// from their rematerializable expression or clean stack home (`H_ARG` / written `H_SLOT`).
pub(package) fn restore_reloaded<G: RegGen + NativeGen>(g: &mut G) {
    let nr = g.cr_ref().crel_r.len();
    for k in 0..nr {
        let r = g.cr_ref().crel_r[k];
        let x = g.cr_ref().crel_x[k];
        if g.cr_ref().owner[r as usize] != x || g.cr_ref().va[g.cr_ref().cur as usize].reg == r {
            continue;
        }
        let h = g.cr_ref().sv_home[x as usize];
        if h == H_REMAT {
            let was = g.cr_ref().va[x as usize];
            let v = g.cr_ref().xval(x);
            g.cr_mut().va.set(x as usize, Va { reg: NOREG, home: H_REMAT, dirty: false, clean: false, off: 0 });
            g.materialize(v, r);
            g.cr_mut().va.set(x as usize, was);
        } else {
            let ty = g.cr_ref().xty(x);
            let off = g.cr_ref().sv_off[x as usize];
            g.ld_frame_x(ty, r, h == H_ARG, off);
        }
    }
    g.cr_mut().crel_r.truncate(0);
    g.cr_mut().crel_x.truncate(0);
}

/// Shared body reset + `H_REMAT` marking phase of `func_once` / `func_body`.
pub(package) fn func_reset_phase<G: RegGen + NativeGen>(g: &mut G, nregs: usize) {
    {
        let cr = g.cr_mut();
        cr.shrink_bad = false;
        cr.eat.truncate(0);
        cr.efix.truncate(0);
        cr.erels.truncate(0);
        cr.fat = NONE;
        if cr.shrink {
            cr.lv.late.truncate(0);
        }
        cr.reset_body(nregs);
    }
    let ni = g.cr_ref().b().insts.len();
    for k in 0..ni {
        if g.remat_inst(k as u32) {
            g.cr_mut().va.index_mut(k).home = H_REMAT;
        }
    }
}

/// Shared stub-landing tail for `switch_term`.
pub(package) fn switch_stubs<G: RegGen + Mover + NativeGen>(g: &mut G, d: u32, stubs: &Vector<u64>) {
    edge_jump(g, d, stubs.len() != 0);
    for k in 0..stubs.len() {
        g.land_stub_x((stubs[k] >> 32) as u32);
        edge_jump(g, stubs[k] as u32, k + 1 < stubs.len());
    }
}

/// Shared tail for switch `lookup`: jump to `to`, then emit default edge for any out-of-range/hole stubs.
pub(package) fn lookup_end<G: RegGen + Mover + NativeGen>(g: &mut G, to: u32, d: u32, stubs: &Vector<u32>) {
    g.goto(to, stubs.len() != 0);
    if stubs.len() != 0 {
        for q in 0..stubs.len() {
            g.land_stub_x(stubs[q]);
        }
        edge_jump(g, d, false);
    }
}

/// Unpack up to 4 operands of `O_VOP` instruction `t` into `ops`/`tys`. Returns `(code, signed)`.
pub(package) const fn vop_unpack(cr: &Core, t: Inst, ops: &mut [Value; 4], tys: &mut [u8; 4]) (u32, bool) {
    let n = ast::pick(t.b < 4, t.b, 4u32);
    for k in 0..n {
        let v = cr.b().pool[(t.a + k) as usize];
        ops[k as usize] = v;
        tys[k as usize] = cr.vt(v);
    }
    return ((t.aux & VOP_CODE) as u32, (t.aux & VOP_SIGNED) != 0);
}

/// Compute `(rule, vt, lt, eb, n, nb)` for `vlanes`.
pub(package) const fn vlanes_meta(t: Inst, c: u8, tys: &[u8; 4]) (u8, u8, u8, u32, u32, u32) {
    let rule = core::simd_op(c).rule;
    let vt = if rule == core::SR_CHOOSE || rule == core::SR_MASKED {
        tys[1]
    } else if rule == core::SR_ANY {
        t.ty
    } else {
        tys[0]
    };
    let lt = lane_type(vt);
    let eb = type_bytes(lt, 8);
    let n = lanes(vt);
    return (rule, vt, lt, eb, n, n * eb);
}

/// Emit all four safepoint tick thunks (`TK_PRE_SYM`, `TK_BOTH_SYM`, `TK_PRE_GP_SYM`, `TK_BOTH_GP_SYM`)
/// via target `emit_fn`.
pub(package) fn tick_thunks(
    o: &mut ob::Obj,
    flag: bool,
    cold: str,
    emit_fn: fn(&mut ob::Obj, bool, str, str, []str, bool),
) {
    let pre: []str = ["__sc_preempt_check"];
    let both: []str = ["__sc_preempt_check", "__sc_cancel_tick"];
    emit_fn(o, flag, cold, place::TK_PRE_SYM, pre, false);
    emit_fn(o, flag, cold, place::TK_BOTH_SYM, both, false);
    emit_fn(o, flag, cold, place::TK_PRE_GP_SYM, pre, true);
    emit_fn(o, flag, cold, place::TK_BOTH_GP_SYM, both, true);
}

/// Shared hookless instruction prelude and terminator dispatch across `a64gen` and `x64gen`.
/// Returns `0` (failed), `1` (compiled), or `2` (target-specific body needed).
pub(package) fn inst_pre<G: RegGen + Mover + NativeGen>(g: &mut G, i: u32, term_msg: str) u8 {
    let cr = g.cr_ref();
    let t = cr.b().insts[i as usize];
    let op = t.op;
    if cr.va[i as usize].home == H_REMAT || cr.lv.seen(i) != i || op == O_VAEND {
        return 1;
    }
    if (op == O_SPLAT || op == O_WCONST || op == O_VEXTRACT) && cr.lv.pfold[i as usize] {
        return 1;
    }
    let cy = cr.lv.carry[i as usize];
    if cy == lv::CARRY_PART || cy == lv::CARRY_JOIN && cr.lv.pfold[i as usize] {
        return 1;
    }
    if op == O_RETADDR {
        let rd = g.def(i);
        g.load_at_x(T_I64, rd, g.fp_reg(), 8);
        return 1;
    }
    if is_terminator(op) {
        return terminator(g, i, t, term_msg) as u8;
    }
    return 2;
}

/// Spill all caller-saved registers before a C/runtime call and forget them.
pub(package) fn spill_for_call<G: RegGen + NativeGen>(g: &mut G) {
    let none = Vector::<u32>::new();
    g.cr_mut().clob = ~0u64;
    g.spill_around_call(&none, true);
    g.forget_caller_saved();
}

/// Load instruction `i`'s result of type `ty` from `base + off` (copying to stack slot if `in_mem`).
pub(package) fn load_result_at<G: RegGen + NativeGen>(g: &mut G, i: u32, ty: u8, base: u8, off: i64) {
    if in_mem(ty) {
        let d = g.cr_mut().mdef(i);
        g.copy_mem_x(g.sp_reg(), d, base, off, type_bytes(ty, g.cr_ref().ptr));
    } else {
        let rd = g.def(i);
        g.load_at_x(ty, rd, base, off);
    }
}

/// Compute a 512-byte-capped stack window `[win_lo..win_hi)`, `pre_bad` (fully escaped slots), and
/// `call_bad` (slots only passed to `nocapture` direct calls — safe to forward/DSE between calls).
pub(package) fn postreg_slot_window<G: RegGen + NativeGen>(g: &mut G, out_size: u32, excl0: i64, excl1: i64, excl2: i64) (
    i32,
    i32,
    u64,
    u64
) {
    let b = g.cr_ref().b();
    let ns = b.slots.len();
    let ni = b.insts.len();
    let base_lo = g.cr_ref().spill_base as i32 + 7 & ~7i32;
    let base_hi = if g.cr_ref().spill_top != 0 {
        (g.cr_ref().spill_base + g.cr_ref().spill_top + 7) as i32 & ~7i32
    } else {
        base_lo
    };
    let mut escaped = Vector::<bool>::new();
    let mut call_esc = Vector::<bool>::new();
    fill(&mut escaped, ns, false);
    fill(&mut call_esc, ns, false);
    {
        let cr = g.cr_ref();
        for s in 0..ns {
            let sz = b.slots[s].size;
            let off = if s < cr.slot_off.len() {
                cr.slot_off[s]
            } else {
                0u32
            };
            if sz == 0 || sz > 512 || off < out_size || (off & 7) != 0 || s < cr.salias.len() && cr.salias[s] != NONE || s < cr.rslot.len() && cr.rslot[s] || cr.lv.relays_slot(
                b,
                s as u32,
            ) {
                escaped[s] = true;
            }
        }
    }
    if ns != 0 {
        let mut slot_of = Vector::<u32>::new();
        fill(&mut slot_of, ni, NONE);
        for j in 0..ni {
            let t0 = b.insts[j];
            if t0.op == O_SLOTADDR && t0.a as usize < ns {
                slot_of[j] = t0.a;
            }
        }
        // Follow constant-offset `O_PTRADD(base, O_ICONST)` chains from `O_SLOTADDR`.
        for j in 0..ni {
            let t0 = b.insts[j];
            if t0.op != O_PTRADD || (t0.a & (VPARAM | VFLAG)) != 0 || (t0.b & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            if b.insts[t0.b as usize].op != O_ICONST {
                continue;
            }
            let mut v = t0.a;
            for _ in 0..8u32 {
                let sv = slot_of[v as usize];
                if sv != NONE {
                    slot_of[j] = sv;
                    break;
                }
                let tv = b.insts[v as usize];
                if tv.op != O_PTRADD || (tv.a & (VPARAM | VFLAG)) != 0 || (tv.b & (VPARAM | VFLAG)) != 0 || b.insts[tv.b as usize].op != O_ICONST {
                    break;
                }
                v = tv.a;
            }
        }
        let mut us = Vector::<Value>::new();
        for j in 0..ni {
            let t = b.insts[j];
            let op = t.op;
            if op == O_SLOTADDR {
                continue;
            }
            if op == O_LOAD {
                continue;
            }
            if op == O_STORE {
                if (t.b & (VPARAM | VFLAG)) == 0 && slot_of[t.b as usize] != NONE {
                    escaped[slot_of[t.b as usize] as usize] = true;
                }
                continue;
            }
            if op == O_PTRADD && slot_of[j] != NONE {
                if (t.b & (VPARAM | VFLAG)) == 0 && slot_of[t.b as usize] != NONE {
                    escaped[slot_of[t.b as usize] as usize] = true;
                }
                continue;
            }
            if op == O_CALL {
                let sym = g.cr_ref().p().syms[b.syms[t.a as usize] as usize];
                let np = b.pool[t.b as usize];
                let has_agg = (b.pool[t.b as usize + 2] & AGG) != 0;
                let mut reg_ret = false;
                if has_agg {
                    let rv = b.pool[(t.c + np) as usize];
                    let direct_rv = (rv & (VPARAM | VFLAG)) == 0 && b.insts[rv as usize].op == O_SLOTADDR && (b.insts[rv as usize].a as usize >= g.cr_ref().salias.len() || g.cr_ref().salias[b.insts[rv as usize].a as usize] == NONE);
                    if direct_rv {
                        g.call_layout(t);
                        reg_ret = g.cr_ref().lay.ret.kind == ab::L_REG;
                    }
                    if !reg_ret && (rv & (VPARAM | VFLAG)) == 0 && rv as usize < ni && slot_of[rv as usize] != NONE {
                        escaped[slot_of[rv as usize] as usize] = true;
                    }
                }
                for k in 0..np {
                    let v = b.pool[(t.c + k) as usize];
                    if (v & (VPARAM | VFLAG)) == 0 && v as usize < ni && slot_of[v as usize] != NONE {
                        let sl = slot_of[v as usize] as usize;
                        if k < 64 && (sym.esc >> k as u64 & 1) == 0 {
                            call_esc[sl] = true;
                        } else {
                            escaped[sl] = true;
                        }
                    }
                }
                continue;
            }
            if op == O_CALLIND && (b.pool[t.b as usize + 2] & AGG) != 0 {
                let np = b.pool[t.b as usize];
                let rv = b.pool[(t.c + np) as usize];
                let direct_rv = (rv & (VPARAM | VFLAG)) == 0 && b.insts[rv as usize].op == O_SLOTADDR && (b.insts[rv as usize].a as usize >= g.cr_ref().salias.len() || g.cr_ref().salias[b.insts[rv as usize].a as usize] == NONE);
                if direct_rv {
                    g.call_layout(t);
                    if g.cr_ref().lay.ret.kind == ab::L_REG {
                        if (t.a & (VPARAM | VFLAG)) == 0 && t.a as usize < ni && slot_of[t.a as usize] != NONE {
                            escaped[slot_of[t.a as usize] as usize] = true;
                        }
                        for k in 0..np {
                            let v = b.pool[(t.c + k) as usize];
                            if (v & (VPARAM | VFLAG)) == 0 && v as usize < ni && slot_of[v as usize] != NONE {
                                escaped[slot_of[v as usize] as usize] = true;
                            }
                        }
                        continue;
                    }
                }
            }
            lv::each_use(b, t, &mut us);
            for q in 0..us.len() {
                let v = us[q];
                if (v & (VPARAM | VFLAG)) == 0 && v as usize < ni && slot_of[v as usize] != NONE {
                    escaped[slot_of[v as usize] as usize] = true;
                }
            }
        }
    }
    let cr = g.cr_ref();
    let mut min_loc: i32 = 0x7FFFFFFF;
    let mut max_loc: i32 = 0;
    for s in 0..ns {
        if !escaped[s] && s < cr.slot_off.len() && s < cr.lv.slot_al.len() && cr.lv.slot_al[s] != 0 {
            let o = cr.slot_off[s] as i32;
            let e = (cr.slot_off[s] + b.slots[s].size + 7) as i32 & ~7i32;
            if o < min_loc {
                min_loc = o;
            }
            if e > max_loc {
                max_loc = e;
            }
        }
    }
    let has_loc = min_loc < max_loc;
    let has_sp = base_hi > base_lo;
    if !has_loc && !has_sp {
        return (0, 0, ~0u64, 0u64);
    }
    let mut win_lo: i32 = 0;
    let mut win_hi: i32 = 0;
    if has_sp {
        win_lo = base_lo;
        win_hi = base_hi.min(base_lo + 512);
        if has_loc && win_hi - win_lo < 512 && min_loc < base_lo {
            let want_lo = (min_loc & ~7i32).max((win_hi - 512).max(out_size as i32 + 7 & ~7i32));
            if want_lo < win_lo {
                win_lo = want_lo;
            }
        }
    } else {
        win_lo = min_loc & ~7i32;
        win_hi = max_loc.min(win_lo + 512);
    }
    if win_hi <= win_lo {
        return (0, 0, ~0u64, 0u64);
    }
    let mut pre_bad: u64 = ~0u64;
    let mut call_bad: u64 = 0u64;
    // Mark compiler spill area valid.
    if has_sp {
        let slo = base_lo.max(win_lo);
        let shi = base_hi.min(win_hi);
        let mut off = slo;
        while off < shi {
            let bit = (off - win_lo >> 3) as u64;
            if bit < 64 {
                pre_bad &= ~(1u64 << bit);
            }
            off += 8;
        }
    }
    // Mark provably non-escaped local slots valid (and track nocapture call-addressed slots in `call_bad`).
    for s in 0..ns {
        if !escaped[s] && s < cr.slot_off.len() && s < cr.lv.slot_al.len() && cr.lv.slot_al[s] != 0 {
            let slo = (cr.slot_off[s] as i32).max(win_lo);
            let shi = ((cr.slot_off[s] + b.slots[s].size + 7) as i32 & ~7i32).min(win_hi);
            let mut off = slo;
            while off < shi {
                let bit = (off - win_lo >> 3) as u64;
                if bit < 64 {
                    pre_bad &= ~(1u64 << bit);
                    if call_esc[s] {
                        call_bad |= 1u64 << bit;
                    }
                }
                off += 8;
            }
        }
    }
    // Re-mark any escaped slot (in case `place_slots` overlapped lifetimes at the same offset) as bad.
    for s in 0..ns {
        if escaped[s] && s < cr.slot_off.len() && s < cr.lv.slot_al.len() && cr.lv.slot_al[s] != 0 && b.slots[s].size != 0 {
            let slo = (cr.slot_off[s] as i32 & ~7i32).max(win_lo);
            let shi = ((cr.slot_off[s] + b.slots[s].size + 7) as i32 & ~7i32).min(win_hi);
            let mut off = slo;
            while off < shi {
                let bit = (off - win_lo >> 3) as u64;
                if bit < 64 {
                    pre_bad |= 1u64 << bit;
                }
                off += 8;
            }
        }
    }
    // Mark by-value register-passed aggregate parameter and aggregate return home slots (`H_SPADDR`) as
    // bad: their addresses are formed via `add r, sp, #off` and passed to callees or indexed dynamically.
    if b.sig != NONE {
        let np = b.pool[b.sig as usize];
        let ni = b.insts.len() as u32;
        let e0 = b.blocks[0].param_start;
        for k in 0..np {
            let x = (ni + e0 + k) as usize;
            if x < cr.va.len() && cr.va[x].home == H_SPADDR && cr.va[x].off >= 0 {
                let pt = b.pool[(b.sig + 3 + k) as usize];
                let (sz, _) = ab::size_align(b, pt, cr.ptr);
                let slo = (cr.va[x].off & ~7i32).max(win_lo);
                let shi = (cr.va[x].off + sz as i32 + 7 & ~7i32).min(win_hi);
                let mut off = slo;
                while off < shi {
                    let bit = (off - win_lo >> 3) as u64;
                    if bit < 64 {
                        pre_bad |= 1u64 << bit;
                    }
                    off += 8;
                }
            }
        }
        let rt = b.pool[b.sig as usize + 2];
        if (rt & AGG) != 0 {
            let x = (ni + e0 + np) as usize;
            if x < cr.va.len() && cr.va[x].home == H_SPADDR && cr.va[x].off >= 0 {
                let (sz, _) = ab::size_align(b, rt, cr.ptr);
                let slo = (cr.va[x].off & ~7i32).max(win_lo);
                let shi = (cr.va[x].off + sz as i32 + 7 & ~7i32).min(win_hi);
                let mut off = slo;
                while off < shi {
                    let bit = (off - win_lo >> 3) as u64;
                    if bit < 64 {
                        pre_bad |= 1u64 << bit;
                    }
                    off += 8;
                }
            }
        }
    }
    // Exclude special frame words (canary, dit, sret_off).
    let excls: [i64; 3] = [excl0, excl1, excl2];
    for q in 0..3usize {
        let ex = excls[q];
        if ex >= 0 && ex >= win_lo as i64 && ex < win_hi as i64 {
            let bit = (ex as i32 - win_lo >> 3) as u64;
            if bit < 64 {
                pre_bad |= 1u64 << bit;
            }
        }
    }
    return (win_lo, win_hi, pre_bad, call_bad & ~pre_bad);
}
