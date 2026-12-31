// x86-64 LIR-to-MIR main lowering driver.
import lir::ir as *;
import lir::ir as ir;
import codegen::live as lv;
import codegen::abi as ab;
import codegen::place as place;
import target::x64 as x;
import target::x64mir as m;
import target::x64mir_simd as xsimd;
import target::sysv as cc;
import ast::ast as ast;
import target::x64mir_isel::core as *;
import target::x64mir_isel::analyze as *;
import target::x64mir_isel::abi_calls as *;
import target::x64mir_isel::simd as *;

/// Lower `cr.b()` into virtual-register `mf` under `cfg`; return false if any LIR operation is unsupported.
/// Runs frame-slot layout, `Isel::analyze`, block-by-block LIR opcode selection
/// across scalar/128-bit/FP/SIMD/atomic/control-flow ops, RPO staging linearization,
/// and the pre-RA MIR optimization pipeline (`pre_ra_licm`, `pre_ra_sink_remat`,
/// `pre_ra_shrink_split`, `pre_ra_copy_prop`, `pre_ra_kill_narrow_alias`, schedule).
fn fma_operand_dies(cx: &Isel, b: &Body, k: u32, bk: Block, i: u32, v: Value, uses: &mut Vector<Value>) bool {
    if v == VNONE || (v & VFLAG) != 0 {
        return false;
    }
    if (v & VPARAM) != 0 && (v & ~VPARAM) < b.blocks[0].param_len as u32 {
        if k != 0 || b.blocks.len() != 1 {
            return false;
        }
        for j in i + 1..bk.start + bk.len {
            lv::each_use(b, b.insts[j as usize], uses);
            for ui in 0..uses.len() {
                if uses[ui] == v {
                    return false;
                }
            }
        }
        return true;
    }
    return cx.dies_at(v, i);
}

pub(package) fn lower(cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn) bool {
    // Phase 1: check eligibility, allocate frame/stack slots, and run `Isel::analyze`.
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
                        if !(pa0.v && pa1.v && pa0.size == 8 && pa1.size == 8 && is_vec(lt.ty) && type_bytes(lt.ty, 8) == 16 && xsimd::in_reg_of(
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
    cx.use_avx = cfg.avx;
    cx.analyze(cr, cfg);
    let n_blks_z = b.blocks.len();
    for kz in 1..n_blks_z {
        if cr.lv.pos[kz] == NONE || cr.lv.pat[kz] == cr.lv.pat[kz + 1] {
            continue;
        }
        let bkz = b.blocks[kz];
        for qz in 0..bkz.param_len as usize {
            let p_idx = bkz.param_start as usize + qz;
            let pty = b.params[p_idx];
            if is_int(pty) && pty != T_PTR && type_bytes(pty, 8) == 4 {
                cx.param_zext32[p_idx] = true;
            }
        }
    }
    for _iter_z in 0..b.params.len() + 1 {
        let mut chg_z = false;
        for kz in 1..n_blks_z {
            if cr.lv.pos[kz] == NONE || cr.lv.pat[kz] == cr.lv.pat[kz + 1] {
                continue;
            }
            let bkz = b.blocks[kz];
            for qz in 0..bkz.param_len as u32 {
                let p_idx = (bkz.param_start + qz) as usize;
                if !cx.param_zext32[p_idx] {
                    continue;
                }
                let mut all_ok = true;
                for pi in cr.lv.pat[kz]..cr.lv.pat[kz + 1] {
                    let pred = cr.lv.preds[pi as usize];
                    if cr.lv.pos[pred as usize] == NONE {
                        continue;
                    }
                    let pt = term(b, pred);
                    for ei in 0..edge_count(pt) {
                        let ed = edge_of(b, pt, ei);
                        if b.edge_target(ed) != kz as u32 || qz >= b.edge_nargs(ed) {
                            continue;
                        }
                        if !is_val_zext32(b, &cx, b.edge_arg(ed, qz)) {
                            all_ok = false;
                            break;
                        }
                    }
                    if !all_ok {
                        break;
                    }
                }
                if !all_ok {
                    cx.param_zext32[p_idx] = false;
                    chg_z = true;
                }
            }
        }
        if !chg_z {
            break;
        }
    }
    let mut avx_st = BlkAvxState::new();
    let ni = b.insts.len();
    fill(&mut avx_st.vsel_malu, ni, NONE);
    fill(&mut avx_st.andn_vcmp, ni, NONE);
    let n_ord = cr.lv.order.len();
    for q in 0..n_ord {
        let k = cr.lv.order[q];
        let bk = b.blocks[k as usize];
        let b_lo = bk.start;
        let b_hi = bk.start + bk.len;
        for i in b_lo..b_hi {
            if cx.skip_inst[i as usize] {
                continue;
            }
            let t = b.insts[i as usize];
            if cfg.cpu.vector == 64 && t.op == O_VSEL && is_vec(t.ty) {
                let nb = type_bytes(t.ty, 8);
                if (nb == 16 || nb == 32) && cx.vsel_kcmp[i as usize] == NONE {
                    let mv = t.a;
                    if mv != VNONE && (mv & (VPARAM | VFLAG)) == 0 && mv >= b_lo && mv < b_hi && cx.use_cnt[mv as usize] == 1 && !cx.skip_inst[mv as usize] && cx.fold_load[mv as usize] == NONE && b.insts[mv as usize].op == O_VCMP && b.type_of(
                        b.insts[mv as usize].a,
                    ) == t.ty {
                        let mt = b.insts[mv as usize];
                        let fa_ok = mt.a == VNONE || (mt.a & (VPARAM | VFLAG)) != 0 || cx.fold_load[mt.a as usize] != mv;
                        let fb_ok = mt.b == VNONE || (mt.b & (VPARAM | VFLAG)) != 0 || cx.fold_load[mt.b as usize] != mv;
                        if fa_ok && fb_ok {
                            cx.vsel_kcmp[i as usize] = mv;
                            cx.skip_inst[mv as usize] = true;
                        }
                    }
                }
                if (nb == 16 || nb == 32 || nb == 64) && cx.vsel_kcmp[i as usize] != NONE {
                    let bv = t.b;
                    if bv != VNONE && (bv & (VPARAM | VFLAG)) == 0 && bv >= b_lo && bv < b_hi && cx.use_cnt[bv as usize] == 1 && !cx.skip_inst[bv as usize] && cx.bcst_load[bv as usize] == NONE {
                        let bt = b.insts[bv as usize];
                        let alu_ok = bt.ty == t.ty && (bt.op == O_ADD || bt.op == O_SUB || bt.op == O_FADD || bt.op == O_FSUB || bt.op == O_FMUL || bt.op == O_FDIV);
                        let comm = bt.op == O_ADD;
                        if alu_ok && bt.a != bt.b && (bt.a == t.c || comm && bt.b == t.c) {
                            let fa_ok = bt.a == VNONE || (bt.a & (VPARAM | VFLAG)) != 0 || cx.fold_load[bt.a as usize] != bv;
                            let fb_ok = bt.b == VNONE || (bt.b & (VPARAM | VFLAG)) != 0 || cx.fold_load[bt.b as usize] != bv;
                            if fa_ok && fb_ok {
                                avx_st.vsel_malu[i as usize] = bv;
                                cx.skip_inst[bv as usize] = true;
                            }
                        }
                    }
                }
            } else if t.op == O_AND && is_vec(t.ty) && !is_float(lane_type(t.ty)) && t.a != t.b {
                let nb = type_bytes(t.ty, 8);
                if nb == 16 || cfg.avx && nb == 32 {
                    for side in 0..2u32 {
                        let cand = ast::pick(side == 0, t.b, t.a);
                        let other = ast::pick(side == 0, t.a, t.b);
                        let other_ok = other == VNONE || (other & (VPARAM | VFLAG)) != 0 || cx.fold_load[other as usize] != i;
                        if other_ok && cand != VNONE && (cand & (VPARAM | VFLAG)) == 0 && cand >= b_lo && cand < b_hi && cx.use_cnt[cand as usize] == 1 && !cx.skip_inst[cand as usize] && cx.fold_load[cand as usize] == NONE {
                            let ct = b.insts[cand as usize];
                            if ct.op == O_VCMP && ct.aux == C_NE && ct.ty == t.ty && !is_float(
                                lane_type(b.type_of(ct.a)),
                            ) {
                                avx_st.andn_vcmp[i as usize] = cand;
                                cx.skip_inst[cand as usize] = true;
                                break;
                            }
                        }
                    }
                }
            }
        }
    }
    let nblks = b.blocks.len();
    let mut blk_ord = Vector::<u32>::new();
    fill(&mut blk_ord, nblks, NONE);
    for q in 0..n_ord {
        blk_ord[cr.lv.order[q] as usize] = q as u32;
    }
    let mut hoist_ones16_at = Vector::<u32>::new();
    let mut hoist_ones32_at = Vector::<u32>::new();
    let mut blk_ones16 = Vector::<u32>::new();
    let mut blk_ones32 = Vector::<u32>::new();
    fill(&mut hoist_ones16_at, nblks, m::NO_REG);
    fill(&mut hoist_ones32_at, nblks, m::NO_REG);
    fill(&mut blk_ones16, nblks, m::NO_REG);
    fill(&mut blk_ones32, nblks, m::NO_REG);
    // Phase 2: create staging blocks in RPO order and pre-allocate vregs for
    // every block parameter and non-skipped LIR instruction result.
    for q in 0..n_ord {
        let k = cr.lv.order[q];
        let bk = b.blocks[k as usize];
        let f64_w = if k as usize < cr.lv.freq.len() {
            cr.lv.freq[k as usize]
        } else {
            1u64
        };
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
            } else if xsimd::in_reg_of(cfg.cpu, pty) {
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
    for q in 0..n_ord {
        let bk = b.blocks[cr.lv.order[q] as usize];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.ty != T_NONE && !cx.skip_inst[i as usize] && cx.fold_load[i as usize] == NONE && cx.fold_cmp[i as usize] == NONE && !cx.fold_cmp_multi[i as usize] {
                if vec_in_mem(cfg.cpu, t.ty) {
                    let nb = type_bytes(t.ty, 8);
                    cx.inst_vec_slot[i as usize] = cr.slot_alloc(nb, nb.min(64));
                } else if xsimd::in_reg_of(cfg.cpu, t.ty) {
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
    if cfg.avx {
        for q in 0..n_ord {
            let h = cr.lv.order[q];
            let hd = loop_depth_of(&cr.lv, h, nblks);
            if hd == 0 {
                continue;
            }
            let hbk = b.blocks[h as usize];
            let mut need16 = false;
            let mut need32 = false;
            for i in hbk.start..hbk.start + hbk.len {
                if cx.skip_inst[i as usize] {
                    continue;
                }
                let t = b.insts[i as usize];
                if t.op == O_VCMP && t.aux == C_NE && !is_float(lane_type(b.type_of(t.a))) {
                    let nb = type_bytes(b.type_of(t.a), 8);
                    if nb == 16 {
                        need16 = true;
                    } else if nb == 32 {
                        need32 = true;
                    }
                }
            }
            if !need16 && !need32 || h as usize >= cr.lv.npred.len() {
                continue;
            }
            let np = cr.lv.npred[h as usize];
            let p0 = cr.lv.pat[h as usize] as usize;
            let mut ph: u32 = NONE;
            let mut out_cnt: u32 = 0;
            for pi in 0..np as usize {
                let p = cr.lv.preds[p0 + pi];
                if loop_depth_of(&cr.lv, p, nblks) < hd {
                    ph = p;
                    out_cnt += 1;
                }
            }
            if out_cnt == 1 && ph != NONE && blk_ord[ph as usize] < blk_ord[h as usize] {
                let pbk = b.blocks[ph as usize];
                if pbk.len > 0 && b.insts[(pbk.start + pbk.len - 1) as usize].op == O_JMP {
                    if need16 && hoist_ones16_at[ph as usize] == m::NO_REG {
                        let v = mf.new_vec_vreg(16);
                        hoist_ones16_at[ph as usize] = v;
                        blk_ones16[h as usize] = v;
                    }
                    if need32 && hoist_ones32_at[ph as usize] == m::NO_REG {
                        let v = mf.new_vec_vreg(32);
                        hoist_ones32_at[ph as usize] = v;
                        blk_ones32[h as usize] = v;
                    }
                }
            }
        }
    }
    // Phase 3: lower each LIR block in RPO order into staged MIR instructions.
    let mut zcache = ZeroVecCache::new();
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
        avx_st.reset_blk(bk.start + bk.len, blk_ones16[k as usize], blk_ones32[k as usize]);
        cx.begin_sb(sb);
        zcache.reset(sb, cx.sinsts.len());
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
                if bits == 0 {
                    cx.inst_vreg[i as usize] = zcache.get(&mut cx, mf, 16, m::NO_REG);
                    continue;
                }
                let mut ins = m::minit(m::MI_FP_MOVI, type_bytes(t.ty, 8) as u8);
                ins.dst = cx.inst_vreg[i as usize];
                ins.imm_idx = mf.push_imm(bits as i64);
                ins.fl |= m::MIF_FP | m::MIF_REMAT;
                mf.vreg_remat[(ins.dst - m::VREG_BASE) as usize] = true;
                cx.emit(ins);
                continue;
            }
            if op == O_VCMP {
                cx.lower_vec_vcmp(cr, cfg, mf, i, t, &mut avx_st);
                continue;
            }
            if op == O_VSEL {
                cx.lower_vec_vsel(cr, cfg, mf, i, t, &avx_st);
                continue;
            }
            if op == O_VINSERT || op == O_VEXTRACT {
                cx.lower_vec_lane(cr, cfg, mf, i, t, &mut avx_st);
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
                cx.lower_vec_vop(cr, cfg, mf, i, t, &mut avx_st);
                continue;
            }
            if is_vec(t.ty) && (op >= O_ADD && op <= O_NOT || op >= O_FADD && op <= O_FNEG || op == O_FSQRT || op == O_FMA || op == O_MULHS || op == O_MULHU) {
                cx.lower_vec_arith(cr, cfg, mf, i, t, &mut avx_st);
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
                if xsimd::in_reg_of(cfg.cpu, t.ty) {
                    let mut all_zero = true;
                    for wi in 0..nw {
                        if b.words[t.a as usize + wi] != 0 {
                            all_zero = false;
                            break;
                        }
                    }
                    if all_zero {
                        cx.inst_vreg[i as usize] = zcache.get(&mut cx, mf, nb, cx.inst_vreg[i as usize]);
                        continue;
                    }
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
                    let w0 = b.words[t.a as usize];
                    let w1 = b.words[t.a as usize + 1];
                    let w2 = b.words[t.a as usize + 2];
                    let w3 = b.words[t.a as usize + 3];
                    if w0 == 0 && w1 == 0 {
                        cx.inst_vreg[i as usize] = zcache.get(&mut cx, mf, 16, cx.inst_vreg[i as usize]);
                    } else {
                        let mut ins = m::minit(m::MI_FP_MOVI, 16);
                        ins.dst = cx.inst_vreg[i as usize];
                        ins.imm_idx = mf.push_imm(w0 as i64);
                        let _ = mf.push_imm(w1 as i64);
                        ins.fl |= m::MIF_FP | m::MIF_REMAT;
                        mf.vreg_remat[(ins.dst - m::VREG_BASE) as usize] = true;
                        cx.emit(ins);
                    }
                    if w2 == 0 && w3 == 0 {
                        cx.inst_vreg_hi[i as usize] = zcache.get(&mut cx, mf, 16, cx.inst_vreg_hi[i as usize]);
                    } else {
                        let mut ins2 = m::minit(m::MI_FP_MOVI, 16);
                        ins2.dst = cx.inst_vreg_hi[i as usize];
                        ins2.imm_idx = mf.push_imm(w2 as i64);
                        let _ = mf.push_imm(w3 as i64);
                        ins2.fl |= m::MIF_FP | m::MIF_REMAT;
                        mf.vreg_remat[(ins2.dst - m::VREG_BASE) as usize] = true;
                        cx.emit(ins2);
                    }
                    continue;
                }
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
                let mut cv: u64 = 0;
                let splat_zero = !is_float(lt) && lv::const_of(b, t.a, &mut cv) && cv == 0 || is_float(lt) && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_FCONST && (b.insts[t.a as usize].b as u64 << 32 | b.insts[t.a as usize].a as u64) == 0;
                if xsimd::in_reg_of(cfg.cpu, t.ty) {
                    if splat_zero {
                        cx.inst_vreg[i as usize] = zcache.get(&mut cx, mf, nb, cx.inst_vreg[i as usize]);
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
                    if splat_zero {
                        let zv = zcache.get(&mut cx, mf, 16, cx.inst_vreg[i as usize]);
                        cx.inst_vreg[i as usize] = zv;
                        cx.inst_vreg_hi[i as usize] = zv;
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
                    let ex = cx.add_lea_extra[i as usize];
                    let st = b.insts[sv as usize];
                    let ov = if sv == t.b {
                        t.a
                    } else {
                        t.b
                    };
                    let mem = if ex != NONE {
                        let et = b.insts[ex as usize];
                        if st.op == O_SHL || st.op == O_MUL {
                            let (idx_v, sc) = lea_scaled_parts(b, st);
                            let (base_v, disp) = lea_disp_parts(b, et, bits);
                            MemOp { base: cx.use_vreg(base_v), idx: cx.use_vreg(idx_v), scale: sc, disp: disp }
                        } else {
                            let (idx_v, sc) = lea_scaled_parts(b, et);
                            let (rv, disp) = lea_disp_parts(b, st, bits);
                            let base_v = if st.a == ex || st.b == ex {
                                ov
                            } else {
                                rv
                            };
                            MemOp { base: cx.use_vreg(base_v), idx: cx.use_vreg(idx_v), scale: sc, disp: disp }
                        }
                    } else if st.op == O_ADD && cx.add_lea_shl[sv as usize] != NONE {
                        let sh_v = cx.add_lea_shl[sv as usize];
                        let base_v = if sh_v == st.b {
                            st.a
                        } else {
                            st.b
                        };
                        let (idx_v, sc) = lea_scaled_parts(b, b.insts[sh_v as usize]);
                        let mut imm: i32 = 0;
                        let _ = imm32_of(b, ov, bits, &mut imm);
                        let disp = if op == O_SUB {
                            -imm
                        } else {
                            imm
                        };
                        MemOp { base: cx.use_vreg(base_v), idx: cx.use_vreg(idx_v), scale: sc, disp: disp }
                    } else if st.op == O_SHL || st.op == O_MUL {
                        let (idx_v, sc) = lea_scaled_parts(b, st);
                        MemOp { base: cx.use_vreg(ov), idx: cx.use_vreg(idx_v), scale: sc, disp: 0 }
                    } else {
                        let mut imm: i32 = 0;
                        if st.op == O_ADD && imm32_of(b, ov, bits, &mut imm) {
                            let disp = if op == O_SUB {
                                -imm
                            } else {
                                imm
                            };
                            MemOp { base: cx.use_vreg(st.a), idx: cx.use_vreg(st.b), scale: 0, disp: disp }
                        } else {
                            let (rv, disp) = lea_disp_parts(b, st, bits);
                            MemOp { base: cx.use_vreg(ov), idx: cx.use_vreg(rv), scale: 0, disp: disp }
                        }
                    };
                    cx.emit_lea_sz(mf, dst, mem, sz, false);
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
                    if bits >= 32 && (op == O_SUB || op == O_ADD) {
                        cx.last_sub_res = i;
                        cx.last_sub_ty = t.ty;
                        if op == O_SUB {
                            cx.last_sub_a = t.a;
                            cx.last_sub_b = t.b;
                        }
                    }
                    continue;
                }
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
                    if bits >= 32 && (op == O_SUB || op == O_ADD) {
                        cx.last_sub_res = i;
                        cx.last_sub_ty = t.ty;
                        if op == O_SUB {
                            cx.last_sub_a = t.a;
                            cx.last_sub_b = t.b;
                        }
                    }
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
                if bits >= 32 && (op == O_SUB || op == O_ADD) {
                    cx.last_sub_res = i;
                    cx.last_sub_ty = t.ty;
                    if op == O_SUB {
                        cx.last_sub_a = t.a;
                        cx.last_sub_b = t.b;
                    }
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
                    cx.emit_wide_mul64(cr, mf, b, i, t, b.insts[tj_i as usize].op == O_MULHS);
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
                    ins.fl |= m::MIF_WFLAGS;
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
                    cx.emit_wide_mul64(cr, mf, b, i, t, sgn);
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
                if is_div && cx.div_from_rem[i as usize] != NONE {
                    let ri = cx.div_from_rem[i as usize] as usize;
                    if cx.rem_q_vreg[ri] != m::NO_REG {
                        cx.emit_copy(cx.inst_vreg[i as usize], cx.rem_q_vreg[ri], sz, false);
                        continue;
                    }
                }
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
                if !is_div && cx.rem_save_q[i as usize] {
                    let qv = mf.new_vreg(false);
                    cx.rem_q_vreg[i as usize] = qv;
                    cx.emit_copy(qv, x::RAX, sz, false);
                }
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
                } else if bits == 16 {
                    let mut sh = m::minit(m::MI_SHIFT_RI, 2);
                    sh.sub = x::ROL as u8;
                    sh.dst = dst;
                    sh.src0 = src;
                    sh.imm_idx = mf.push_imm(8);
                    sh.disp = 8;
                    sh.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    cx.emit(sh);
                } else {
                    let mut bi = m::minit(m::MI_BIT, (bits / 8) as u8);
                    bi.sub = m::BIT_BSWAP;
                    bi.dst = dst;
                    bi.src0 = src;
                    cx.emit(bi);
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
                    let already_zext = from_sz == 4 && is_val_zext32(b, &cx, t.a) || (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && {
                        let st = b.insts[t.a as usize];
                        let sop = st.op;
                        let base_ok = sop == O_ICMP || sop == O_FCMP || (sop == O_LOAD || sop == O_ALOAD) && from_sz <= 4 && !cx.res_relayed_load[t.a as usize] && cx.res_sroa_load_slot[t.a as usize] == NONE;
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
                    if xsimd::in_reg_of(cfg.cpu, from) && xsimd::in_reg_of(cfg.cpu, to) {
                        cx.emit_copy(dst, src, sz, true);
                    } else if vec_is_pair(cfg.cpu, from) && vec_is_pair(cfg.cpu, to) {
                        cx.emit_copy(dst, src, 16, true);
                        cx.emit_copy(cx.inst_vreg_hi[i as usize], cx.use_vreg_hi(t.a), 16, true);
                    } else if xsimd::in_reg_of(cfg.cpu, from) && type_bytes(from, 8) == 8 && !is_vec(to) && !is_float(
                        to,
                    ) {
                        let mut c0 = m::minit(m::MI_FP_CVT, 8);
                        c0.sub = m::CVT_XMM_GP;
                        c0.scale = 8;
                        c0.dst = dst;
                        c0.src0 = src;
                        c0.fl |= m::MIF_FP;
                        cx.emit(c0);
                    } else if !is_vec(from) && !is_float(from) && xsimd::in_reg_of(cfg.cpu, to) && type_bytes(to, 8) == 8 {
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
                let c_dies = fma_operand_dies(&cx, b, k, bk, i, t.c, &mut cr.uses);
                let a_dies = !c_dies && fma_operand_dies(&cx, b, k, bk, i, t.a, &mut cr.uses);
                let b_dies = !c_dies && !a_dies && fma_operand_dies(&cx, b, k, bk, i, t.b, &mut cr.uses);
                if c_dies || !a_dies && !b_dies {
                    ins.sub = 0;
                    ins.src0 = cx.use_vreg(t.c);
                    ins.src1 = cx.use_vreg(t.a);
                    ins.base = cx.use_vreg(t.b);
                } else if a_dies {
                    ins.sub = 1;
                    ins.src0 = cx.use_vreg(t.a);
                    ins.src1 = cx.use_vreg(t.b);
                    ins.base = cx.use_vreg(t.c);
                } else {
                    ins.sub = 1;
                    ins.src0 = cx.use_vreg(t.b);
                    ins.src1 = cx.use_vreg(t.a);
                    ins.base = cx.use_vreg(t.c);
                }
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
                        cx.emit_sysv_va_overflow(cr, mf, ra, ty, sz, addr_v);
                        cx.emit_jmp(done_sb);
                        cx.end_sb(done_sb, m::NONE_BLK);
                        cx.begin_sb(done_sb);
                    } else {
                        cx.emit_sysv_va_overflow(cr, mf, ra, ty, sz, addr_v);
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
            // Scalar floating-point arithmetic, sqrt/neg, and int<->float conversions.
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
                    ins.fl |= m::MIF_FP | ast::pick(!cfg.avx, m::MIF_TIED, 0u16);
                    cx.emit(ins);
                } else {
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
                        ins.fl |= m::MIF_FP | ast::pick(!cfg.avx, m::MIF_TIED, 0u16);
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
                    ins.fl |= m::MIF_FP | ast::pick(!cfg.avx, m::MIF_TIED, 0u16);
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
                ins.fl |= m::MIF_FP | ast::pick(op == O_FNEG && !cfg.avx, m::MIF_TIED, 0u16);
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
            // Memory loads, stores, and inline `memcpy`/`memset` expansions.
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
                        zxmm = zcache.get_for_store(&mut cx, mf, zstep);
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
            // Memory fences and atomic load/store/RMW/CAS operations.
            if op == O_FENCE {
                if (t.aux & 7) == MO_SEQ_CST {
                    let lo = cx.sblks[cx.cur_sb as usize].insts_lo as usize;
                    let mut elide = false;
                    let mut idx = cx.sinsts.len();
                    while idx > lo {
                        idx -= 1;
                        let prev = cx.sinsts[idx];
                        if prev.op == m::MI_ATOMIC && prev.sub <= m::AT_LOCK_XOR {
                            elide = true;
                            break;
                        }
                        let skip_reg_only = (prev.fl & m::MIF_VOLATILE) == 0 && (prev.op == m::MI_COPY || prev.op == m::MI_SETCC || prev.op == m::MI_MOVI || prev.op == m::MI_LEA || prev.op == m::MI_MOVSX || prev.op == m::MI_MOVZX);
                        if !skip_reg_only {
                            break;
                        }
                    }
                    if !elide {
                        let mut fi = m::minit(m::MI_FENCE, 0);
                        fi.fl |= m::MIF_VOLATILE | m::MIF_WFLAGS;
                        cx.emit(fi);
                    }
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
            // Integer/float comparisons, conditional selects, and calls.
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
                    if (t.ty == T_F32 || t.ty == T_F64) && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_FCMP {
                        let fc = b.insts[t.a as usize];
                        let fa_ok = fc.a == VNONE || (fc.a & (VPARAM | VFLAG)) != 0 || cx.fold_load[fc.a as usize] != t.a;
                        let fb_ok = fc.b == VNONE || (fc.b & (VPARAM | VFLAG)) != 0 || cx.fold_load[fc.b as usize] != t.a;
                        if fa_ok && fb_ok && b.type_of(fc.a) == t.ty {
                            let (mm_aux, s0_v, s1_v) = if fc.aux == C_OGT && fc.a == t.b && fc.b == t.c {
                                (0x102u32, t.b, t.c)
                            } else if fc.aux == C_OLT && fc.b == t.b && fc.a == t.c {
                                (0x102u32, t.b, t.c)
                            } else if fc.aux == C_OLT && fc.a == t.b && fc.b == t.c {
                                (0x101u32, t.b, t.c)
                            } else if fc.aux == C_OGT && fc.b == t.b && fc.a == t.c {
                                (0x101u32, t.b, t.c)
                            } else {
                                (0u32, VNONE, VNONE)
                            };
                            if mm_aux != 0 {
                                let ms = m::MirSimd {
                                    kind: m::MS_VEC_BIN,
                                    ty: t.ty,
                                    src_ty: t.ty,
                                    src_ty2: T_NONE,
                                    aux: mm_aux,
                                    clob: 0,
                                    imm0: 0,
                                    imm1: 0,
                                    w_lo: 0,
                                    w_len: 0,
                                };
                                cx.emit_simd(
                                    mf,
                                    ms,
                                    type_bytes(t.ty, 8) as u8,
                                    dst,
                                    cx.use_vreg(s0_v),
                                    cx.use_vreg(s1_v),
                                    m::NO_REG,
                                    m::NO_REG,
                                    m::MIF_FP | ast::pick(!cfg.avx, m::MIF_TIED, 0u16),
                                );
                                continue;
                            }
                        }
                    }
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
            // Block terminators: jumps, conditional branches, switches, returns, traps.
            if op == O_JMP {
                if hoist_ones16_at[k as usize] != m::NO_REG {
                    let mut oi = m::minit(m::MI_FP_MOVI, 16);
                    oi.dst = hoist_ones16_at[k as usize];
                    let base_idx = mf.imm_pool.len() as u32;
                    let _ = mf.push_imm(-1);
                    let _ = mf.push_imm(-1);
                    oi.imm_idx = base_idx;
                    oi.fl |= m::MIF_FP | m::MIF_REMAT;
                    mf.vreg_remat[(oi.dst - m::VREG_BASE) as usize] = true;
                    cx.emit(oi);
                }
                if hoist_ones32_at[k as usize] != m::NO_REG {
                    let mut oi = m::minit(m::MI_FP_MOVI, 32);
                    oi.dst = hoist_ones32_at[k as usize];
                    let base_idx = mf.imm_pool.len() as u32;
                    for _ in 0..4usize {
                        let _ = mf.push_imm(-1);
                    }
                    oi.imm_idx = base_idx;
                    oi.fl |= m::MIF_FP | m::MIF_REMAT;
                    mf.vreg_remat[(oi.dst - m::VREG_BASE) as usize] = true;
                    cx.emit(oi);
                }
                cx.emit_edge_copies(cr, cfg, b, mf, t.a);
                let tgt = cx.lir_to_sb[b.edge_target(t.a) as usize];
                cx.emit_jmp(tgt);
                cx.end_sb(tgt, m::NONE_BLK);
                continue;
            }
            if op == O_BR {
                let mut has_t = cx.edge_has_copies(cfg, b, t.b);
                let mut has_f = cx.edge_has_copies(cfg, b, t.c);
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
                if has_t && cx.edge_can_hoist(cr, cfg, b, k, t.b, t.c, t.a, depth) {
                    cx.emit_edge_copies(cr, cfg, b, mf, t.b);
                    has_t = false;
                }
                if has_f && cx.sblks[real_f as usize].parent_ord != cx.sblks[cx.lir_to_sb[k as usize] as usize].parent_ord + 1 && cx.edge_can_hoist(
                    cr,
                    cfg,
                    b,
                    k,
                    t.c,
                    t.b,
                    t.a,
                    depth,
                ) {
                    cx.emit_edge_copies(cr, cfg, b, mf, t.c);
                    has_f = false;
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
                        sym: t.a,
                        ext_kind: ek,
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
    // Phase 4: finalize stack alignment, linearize staging blocks into `mf`,
    // and run pre-RA MIR cleanup/scheduling passes.
    if cr.spill_top > 0 && mf.max_slot_align < 16 {
        mf.max_slot_align = 16;
    }
    let aligned_top = ab::align_up(cr.spill_top, 16);
    cr.spill_top = aligned_top;
    mf.spill_base = cr.spill_base + cr.spill_top;
    cx.finalize(cr, mf);
    return true;
}

const fn lea_scaled_parts(b: &Body, st: Inst) (Value, u8) {
    if st.op == O_SHL {
        let mut sh_k: u64 = 0;
        let _ = lv::const_of(b, st.b, &mut sh_k);
        return (st.a, sh_k as u8);
    }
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
    return (mv, sc);
}

// Per-block cache of materialized read-only zero vector vregs, invalidated
// on staging-block switches and call/asm/sys clobber boundaries.
struct ZeroVecCache {
    sb: u32,
    scan_hi: usize,
    xmm: u32,
    ymm: u32,
    zmm: u32,
}

extend ZeroVecCache {
    const fn new() ZeroVecCache {
        return ZeroVecCache { sb: m::NONE_BLK, scan_hi: 0, xmm: m::NO_REG, ymm: m::NO_REG, zmm: m::NO_REG };
    }

    const fn reset(self: &mut Self, sb: u32, sinsts_len: usize) {
        self.sb = sb;
        self.scan_hi = sinsts_len;
        self.xmm = m::NO_REG;
        self.ymm = m::NO_REG;
        self.zmm = m::NO_REG;
    }

    const fn sync(self: &mut Self, cx: &Isel) {
        if cx.cur_sb != self.sb {
            self.reset(cx.cur_sb, cx.sinsts.len());
            return;
        }
        let n = cx.sinsts.len();
        for k in self.scan_hi..n {
            let op = cx.sinsts[k].op;
            if op == m::MI_CALL || op == m::MI_TAILCALL || op == m::MI_ASM || op == m::MI_SYS {
                self.xmm = m::NO_REG;
                self.ymm = m::NO_REG;
                self.zmm = m::NO_REG;
                break;
            }
        }
        self.scan_hi = n;
    }

    fn get(self: &mut Self, cx: &mut Isel, mf: &mut m::MirFn, bytes: u32, prefer_vreg: u32) u32 {
        self.sync(cx);
        let width: u32 = if bytes >= 64 {
            64
        } else if bytes >= 32 {
            32
        } else {
            16
        };
        if width == 64 && self.zmm != m::NO_REG {
            return self.zmm;
        }
        if width == 32 && self.ymm != m::NO_REG {
            return self.ymm;
        }
        if width == 16 && self.xmm != m::NO_REG {
            return self.xmm;
        }
        let use_pref = prefer_vreg != m::NO_REG && prefer_vreg >= m::VREG_BASE && (prefer_vreg - m::VREG_BASE) as usize < mf.vreg_vec_sz.len() && mf.vreg_vec_sz[(prefer_vreg - m::VREG_BASE) as usize] == width as u8;
        let dst = if use_pref {
            prefer_vreg
        } else {
            mf.new_vec_vreg(width as u8)
        };
        let mut zi = m::minit(m::MI_FP_MOVI, width as u8);
        zi.dst = dst;
        let base_idx = mf.imm_pool.len() as u32;
        for _ in 0..(width / 8) as usize {
            let _ = mf.push_imm(0);
        }
        zi.imm_idx = base_idx;
        zi.fl |= m::MIF_FP | m::MIF_REMAT;
        mf.vreg_remat[(dst - m::VREG_BASE) as usize] = true;
        cx.emit(zi);
        self.scan_hi = cx.sinsts.len();
        if width == 64 {
            self.zmm = dst;
        } else if width == 32 {
            self.ymm = dst;
        } else {
            self.xmm = dst;
        }
        return dst;
    }

    fn get_for_store(self: &mut Self, cx: &mut Isel, mf: &mut m::MirFn, bytes: u32) u32 {
        self.sync(cx);
        if bytes <= 16 {
            if self.xmm != m::NO_REG {
                return self.xmm;
            }
            if self.ymm != m::NO_REG {
                return self.ymm;
            }
            if self.zmm != m::NO_REG {
                return self.zmm;
            }
            return self.get(cx, mf, 16, m::NO_REG);
        }
        if bytes <= 32 {
            if self.ymm != m::NO_REG {
                return self.ymm;
            }
            if self.zmm != m::NO_REG {
                return self.zmm;
            }
            return self.get(cx, mf, 32, m::NO_REG);
        }
        return self.get(cx, mf, 64, m::NO_REG);
    }
}

const fn lea_disp_parts(b: &Body, st: Inst, bits: u32) (Value, i32) {
    let mut imm: i32 = 0;
    if st.op == O_SUB {
        let _ = imm32_of(b, st.b, bits, &mut imm);
        return (st.a, -imm);
    }
    let ib = imm32_of(b, st.b, bits, &mut imm);
    if !ib {
        let _ = imm32_of(b, st.a, bits, &mut imm);
    }
    return (ast::pick(ib, st.a, st.b), imm);
}
