// Comprehensive unit test suite for `codegen::greedy_ra`.
import codegen::greedy_ra as gra;

const fn mk_inst() gra::RaInst {
    return gra::RaInst {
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
}

fn add_vreg(f: &mut gra::RaFunc, is_fp: bool, is_remat: bool) u32 {
    let id = f.nvregs;
    f.nvregs += 1;
    f.vreg_fp.push(is_fp);
    f.vreg_remat.push(is_remat);
    f.vreg_def.push(gra::NO_REG);
    return gra::VREG_BASE + id;
}

const fn record_vreg_def(f: &mut gra::RaFunc, dst: u32, idx: u32) {
    if dst >= gra::VREG_BASE && dst != gra::NO_REG {
        let v = (dst - gra::VREG_BASE) as usize;
        if f.vreg_def[v] == gra::NO_REG {
            f.vreg_def[v] = idx;
        }
    }
}

fn push_def(f: &mut gra::RaFunc, dst: u32, fl: u16) u32 {
    let idx = f.insts.len() as u32;
    let mut ins = mk_inst();
    ins.wr[0] = dst;
    ins.nwr = 1;
    ins.fl = fl;
    f.insts.push(ins);
    record_vreg_def(f, dst, idx);
    return idx;
}

fn push_copy(f: &mut gra::RaFunc, dst: u32, src: u32, is_fp: bool) u32 {
    let idx = f.insts.len() as u32;
    let mut ins = mk_inst();
    ins.wr[0] = dst;
    ins.rd[0] = src;
    ins.nwr = 1;
    ins.nrd = 1;
    ins.fl = gra::RAF_COPY | if is_fp {
        gra::RAF_FP
    } else {
        0
    };
    f.insts.push(ins);
    record_vreg_def(f, dst, idx);
    return idx;
}

fn push_alu_tied(f: &mut gra::RaFunc, dst: u32, src0: u32, src1: u32, fold_idx: i8, is_fp: bool) u32 {
    let idx = f.insts.len() as u32;
    let mut ins = mk_inst();
    ins.wr[0] = dst;
    ins.rd[0] = src0;
    ins.rd[1] = src1;
    ins.nwr = 1;
    ins.nrd = 2;
    ins.fold_idx = fold_idx;
    ins.fl = gra::RAF_TIED | if is_fp {
        gra::RAF_FP
    } else {
        0
    };
    f.insts.push(ins);
    record_vreg_def(f, dst, idx);
    return idx;
}

fn push_use1(f: &mut gra::RaFunc, src: u32, fold_idx: i8) u32 {
    let idx = f.insts.len() as u32;
    let mut ins = mk_inst();
    ins.rd[0] = src;
    ins.nrd = 1;
    ins.fold_idx = fold_idx;
    f.insts.push(ins);
    return idx;
}

fn push_use2(f: &mut gra::RaFunc, s0: u32, s1: u32, fold_idx: i8) u32 {
    let idx = f.insts.len() as u32;
    let mut ins = mk_inst();
    ins.rd[0] = s0;
    ins.rd[1] = s1;
    ins.nrd = 2;
    ins.fold_idx = fold_idx;
    f.insts.push(ins);
    return idx;
}

const fn sysv_cfg() gra::RaConfig {
    // 14 GP regs (0..15 minus rsp=4, rbp=5), 16 XMM regs (16..31).
    let gp_alloc: u64 = 0xFFFFu64 & ~(1u64 << 4) & ~(1u64 << 5);
    let gp_caller: u64 = 0x0FC7u64 & gp_alloc; // rax,rcx,rdx,rsi,rdi,r8..r11 (9 regs)
    let gp_callee: u64 = gp_alloc & ~gp_caller; // rbx,r12..r15 (5 regs)
    let fp_alloc: u64 = 0xFFFF0000u64;
    return gra::RaConfig {
        gp_alloc: gp_alloc,
        gp_caller: gp_caller,
        gp_callee: gp_callee,
        fp_alloc: fp_alloc,
        fp_caller: fp_alloc,
        fp_callee: 0,
        fp_base: 16,
        csr_cost: 6,
        allow_split: true,
        allow_remat: true,
        allow_fold: true,
    };
}

const fn win64_cfg() gra::RaConfig {
    // 14 GP regs (0..15 minus rsp=4, rbp=5), 16 XMM regs (xmm0..5 caller, xmm6..15 callee).
    let gp_alloc: u64 = 0xFFFFu64 & ~(1u64 << 4) & ~(1u64 << 5);
    let gp_caller: u64 = 0x0F07u64 & gp_alloc; // rax,rcx,rdx,r8..r11 (7 regs)
    let gp_callee: u64 = gp_alloc & ~gp_caller; // rbx,rsi,rdi,r12..r15 (7 regs)
    let fp_alloc: u64 = 0xFFFF0000u64;
    let fp_caller: u64 = 0x003F0000u64; // xmm0..xmm5
    let fp_callee: u64 = fp_alloc & ~fp_caller; // xmm6..xmm15
    return gra::RaConfig {
        gp_alloc: gp_alloc,
        gp_caller: gp_caller,
        gp_callee: gp_callee,
        fp_alloc: fp_alloc,
        fp_caller: fp_caller,
        fp_callee: fp_callee,
        fp_base: 16,
        csr_cost: 6,
        allow_split: true,
        allow_remat: true,
        allow_fold: true,
    };
}

@test
fn greedy_ra_high_pressure_22_live_vregs_14_gp() {
    // 22 simultaneous live GP vregs on 14 GP regs:
    // v0..v13 are hot (multiple uses), v14..v21 are cold (single use) -> eviction + spill + slot coloring.
    let mut f = gra::RaFunc::new();
    let mut vs = Vector::<u32>::new();
    for _i in 0..22 {
        vs.push(add_vreg(&mut f, false, false));
    }
    for i in 0usize..22usize {
        push_def(&mut f, vs[i], 0);
    }
    // Use hot vregs 0..13 multiple times so they get higher spill weights than cold vregs 14..21.
    for _rep in 0..4 {
        for i in 0usize..14usize {
            push_use1(&mut f, vs[i], -1);
        }
    }
    // Use all 22 vregs at the end so all 22 are simultaneously live.
    for i in 0usize..22usize {
        push_use1(&mut f, vs[i], -1);
    }
    f.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 10,
            loop_depth: 0,
            flags: 0,
        },
    );

    let cfg = sysv_cfg();
    let mut res = gra::RaResult::new();
    assert(gra::solve(&mut f, &cfg, &mut res));
    assert(gra::verify(&f, &res, &cfg));
    assert(res.spills >= 8);
    assert(res.evictions > 0);
    assert(res.num_slots > 0);
    assert_eq(res.spill_bytes, res.num_slots * 8);
}

@test
fn greedy_ra_two_address_copy_and_tied_coalescing() {
    // rdi -> v0 -> v1 (RAF_COPY) -> v2 = add v1, v3 (RAF_TIED, v1 dies) -> rax = v2 (RAF_COPY).
    let mut f = gra::RaFunc::new();
    let v0 = add_vreg(&mut f, false, false);
    let v1 = add_vreg(&mut f, false, false);
    let v2 = add_vreg(&mut f, false, false);
    let v3 = add_vreg(&mut f, false, false);

    let i_in = push_copy(&mut f, v0, 7, false); // v0 = rdi(7)
    let _ = push_def(&mut f, v3, 0);
    let i_cp = push_copy(&mut f, v1, v0, false); // v1 = v0 (coalescable!)
    let i_add = push_alu_tied(&mut f, v2, v1, v3, 1, false); // v2 = add v1, v3 (coalescable!)
    let i_out = push_copy(&mut f, 0, v2, false); // rax(0) = v2 (hintable!)

    // ret reads rax(0)
    let mut ret_i = mk_inst();
    ret_i.rd[0] = 0;
    ret_i.nrd = 1;
    f.insts.push(ret_i);

    f.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 10,
            loop_depth: 0,
            flags: 0,
        },
    );

    let cfg = sysv_cfg();
    let mut res = gra::RaResult::new();
    assert(gra::solve(&mut f, &cfg, &mut res));
    assert(gra::verify(&f, &res, &cfg));

    // Coalescing must eliminate v1=v0, tie v2=v1, and eliminate at least one physreg ABI copy.
    assert(res.coalesced >= 3);
    assert_eq(res.inst_wr[i_add as usize][0], res.inst_rd[i_add as usize][0]);
    assert_eq(res.num_slots, 0);

    let mut del_cp = false;
    let mut del_abi = false;
    let mut any_tied_copy = false;
    for ei in 0..res.edits.len() {
        let e = res.edits[ei];
        if e.kind == gra::EDIT_DEL_COPY && e.inst == i_cp {
            del_cp = true;
        }
        if e.kind == gra::EDIT_DEL_COPY && (e.inst == i_in || e.inst == i_out) {
            del_abi = true;
        }
        if e.kind == gra::EDIT_COPY && e.inst == i_add {
            any_tied_copy = true;
        }
    }
    assert(del_cp);
    assert(del_abi);
    assert(!any_tied_copy);
}

@test
fn greedy_ra_tied_operand_collision_resolution() {
    // Force `RAF_TIED` collision: v2 = add v0, v1 where v0 is STILL LIVE after the add,
    // v1 dies at the add, and only 3 GP regs (rax, rcx, rdx) are allocatable!
    let mut f = gra::RaFunc::new();
    let v0 = add_vreg(&mut f, false, false);
    let v1 = add_vreg(&mut f, false, false);
    let v2 = add_vreg(&mut f, false, false);

    push_def(&mut f, v0, 0);
    push_def(&mut f, v1, 0);
    let i_add = push_alu_tied(&mut f, v2, v0, v1, -1, false); // v2 = add v0, v1 (v1 dies, v0 lives)
    push_use2(&mut f, v0, v2, -1); // both v0 and v2 live after add!

    f.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 10,
            loop_depth: 0,
            flags: 0,
        },
    );

    // Restrict GP pool to 3 regs (rax=0, rcx=1, rdx=2); v2 gets rcx (colliding with dying v1) or rdx.
    let mut cfg = sysv_cfg();
    cfg.gp_alloc = 0x7u64;
    cfg.gp_caller = 0x7u64;
    cfg.gp_callee = 0;

    let mut res = gra::RaResult::new();
    assert(gra::solve(&mut f, &cfg, &mut res));
    assert(gra::verify(&f, &res, &cfg));
    assert_eq(res.inst_wr[i_add as usize][0], res.inst_rd[i_add as usize][0]);
    assert_ne(res.inst_rd[i_add as usize][0], res.inst_rd[i_add as usize][1]);

    // Now force exact collision with a 2-reg-live + 1-free-temp scenario where v2 is hinted to v1's reg!
    let mut f2 = gra::RaFunc::new();
    let a0 = add_vreg(&mut f2, false, false);
    let a1 = add_vreg(&mut f2, false, false);
    let a2 = add_vreg(&mut f2, false, false);
    push_copy(&mut f2, a0, 0, false); // a0 = rax(0)
    push_copy(&mut f2, a1, 1, false); // a1 = rcx(1)
    let i_add2 = push_alu_tied(&mut f2, a2, a0, a1, -1, false); // a2 = add a0, a1
    push_copy(&mut f2, 1, a2, false); // rcx(1) = a2 -> strongly hints a2 to rcx(1), colliding with a1!
    push_use1(&mut f2, a0, -1); // a0 stays live!
    let mut ret2 = mk_inst();
    ret2.rd[0] = 1;
    ret2.nrd = 1;
    f2.insts.push(ret2);
    f2.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f2.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 10,
            loop_depth: 0,
            flags: 0,
        },
    );

    let mut res2 = gra::RaResult::new();
    assert(gra::solve(&mut f2, &cfg, &mut res2));
    assert(gra::verify(&f2, &res2, &cfg));
    assert_eq(res2.inst_wr[i_add2 as usize][0], res2.inst_rd[i_add2 as usize][0]);
    assert_ne(res2.inst_rd[i_add2 as usize][0], res2.inst_rd[i_add2 as usize][1]);
}

@test
fn greedy_ra_fixed_reg_clobbers_idiv_shl_and_calls() {
    // Test `shl cl` (fixed rcx=1), `idiv` (fixed rax=0, rdx=2), and SysV/Win64 `RAF_CALL` clobbers.
    let mut f = gra::RaFunc::new();
    let v_across = add_vreg(&mut f, false, false); // live across shl, idiv, and call!
    let v_arg = add_vreg(&mut f, false, false); // read at call, dead after call (may use caller-saved!)
    let v_shl_val = add_vreg(&mut f, false, false);
    let v_shl_out = add_vreg(&mut f, false, false);
    let v_div_in = add_vreg(&mut f, false, false);
    let v_div_q = add_vreg(&mut f, false, false);

    push_def(&mut f, v_across, 0);
    push_def(&mut f, v_shl_val, 0);
    // Setup fixed rcx(1) for `shl v_shl_out(tied=v_shl_val), rcx`.
    let mut set_cl = mk_inst();
    set_cl.wr[0] = 1;
    set_cl.nwr = 1;
    f.insts.push(set_cl);

    let mut shl_i = mk_inst();
    shl_i.wr[0] = v_shl_out;
    shl_i.rd[0] = v_shl_val;
    shl_i.rd[1] = 1; // fixed rcx
    shl_i.nwr = 1;
    shl_i.nrd = 2;
    shl_i.fl = gra::RAF_TIED;
    f.insts.push(shl_i);

    // Setup fixed rax(0), rdx(2) + divisor `v_div_in` for `idiv`.
    push_def(&mut f, v_div_in, 0);
    push_copy(&mut f, 0, v_shl_out, false); // rax = v_shl_out
    let mut set_rdx = mk_inst();
    set_rdx.wr[0] = 2;
    set_rdx.nwr = 1;
    f.insts.push(set_rdx);

    let mut idiv_i = mk_inst();
    idiv_i.rd[0] = 0; // rax
    idiv_i.rd[1] = 2; // rdx
    idiv_i.rd[2] = v_div_in;
    idiv_i.nrd = 3;
    idiv_i.wr[0] = 0; // quotient in rax
    idiv_i.nwr = 1;
    idiv_i.clob = 1u64 << 0 | 1u64 << 2;
    f.insts.push(idiv_i);

    push_copy(&mut f, v_div_q, 0, false);

    // Define `v_arg`, pass directly as read operand to `RAF_CALL` (dead after call -> no clob conflict!).
    let i_arg_def = push_def(&mut f, v_arg, 0);
    let cfg_sysv = sysv_cfg();
    let i_call = f.insts.len() as u32;
    let mut call_i = mk_inst();
    call_i.rd[0] = v_arg;
    call_i.nrd = 1;
    call_i.fl = gra::RAF_CALL;
    call_i.clob = cfg_sysv.gp_caller | cfg_sysv.fp_caller;
    f.insts.push(call_i);

    // Use `v_across` and `v_div_q` after the call (hot so they get CSRs).
    let i_post = push_use2(&mut f, v_across, v_div_q, -1);

    f.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 20,
            loop_depth: 1,
            flags: 0,
        },
    );

    let mut res = gra::RaResult::new();
    assert(gra::solve(&mut f, &cfg_sysv, &mut res));
    assert(gra::verify(&f, &res, &cfg_sysv));

    // `v_across` and `v_div_q` cross the call, so they MUST be in callee-saved regs.
    let p_across = res.inst_rd[i_post as usize][0];
    let p_divq = res.inst_rd[i_post as usize][1];
    assert((cfg_sysv.gp_callee >> p_across & 1u64) != 0);
    assert((cfg_sysv.gp_callee >> p_divq & 1u64) != 0);
    // `v_arg` dies at the call (read at 2*i_call, clob at [2*i_call+1, 2*i_call+2)), so it gets a caller-saved reg!
    let p_arg = res.inst_wr[i_arg_def as usize][0];
    assert((cfg_sysv.gp_caller >> p_arg & 1u64) != 0);
    assert_eq(res.inst_rd[i_call as usize][0], p_arg);
    assert_eq(res.num_slots, 0);

    // Re-test with Win64 call clobbers too.
    let cfg_win = win64_cfg();
    let mut f_win = gra::RaFunc::new();
    let w_live = add_vreg(&mut f_win, false, false);
    let w_fp_live = add_vreg(&mut f_win, true, false);
    let w_arg = add_vreg(&mut f_win, false, false);
    push_def(&mut f_win, w_live, 0);
    push_def(&mut f_win, w_fp_live, gra::RAF_FP);
    let wi_arg = push_def(&mut f_win, w_arg, 0);
    let mut wcall = mk_inst();
    wcall.rd[0] = w_arg;
    wcall.nrd = 1;
    wcall.fl = gra::RAF_CALL;
    wcall.clob = cfg_win.gp_caller | cfg_win.fp_caller;
    f_win.insts.push(wcall);
    let wi_use = push_use2(&mut f_win, w_live, w_fp_live, -1);
    f_win.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f_win.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 20,
            loop_depth: 1,
            flags: 0,
        },
    );

    let mut res_win = gra::RaResult::new();
    assert(gra::solve(&mut f_win, &cfg_win, &mut res_win));
    assert(gra::verify(&f_win, &res_win, &cfg_win));
    assert((cfg_win.gp_callee >> res_win.inst_rd[wi_use as usize][0] & 1u64) != 0);
    assert((cfg_win.fp_callee >> res_win.inst_rd[wi_use as usize][1] & 1u64) != 0);
    assert((cfg_win.gp_caller >> res_win.inst_wr[wi_arg as usize][0] & 1u64) != 0);
    assert_eq(res_win.num_slots, 0);
}

@test
fn greedy_ra_rematerialization_zero_spill_slots() {
    // Case A: 13 hot non-remat GP vregs + 6 cold rematerializable GP vregs simultaneously live on 14 GP regs.
    // The 13 hot vregs stay in 13 regs while all remat vregs rematerialize into the 14th reg with ZERO spill slots!
    let mut f = gra::RaFunc::new();
    let mut hot = Vector::<u32>::new();
    let mut rem = Vector::<u32>::new();
    for _i in 0..13 {
        hot.push(add_vreg(&mut f, false, false));
    }
    for _i in 0..6 {
        rem.push(add_vreg(&mut f, false, true));
    }
    let mut rem_defs = Vector::<u32>::new();
    for i in 0usize..6usize {
        rem_defs.push(push_def(&mut f, rem[i], gra::RAF_REMAT));
    }
    for i in 0usize..13usize {
        push_def(&mut f, hot[i], 0);
    }
    // Make `hot` vregs much heavier than `rem` vregs.
    for _rep in 0..6 {
        for i in 0usize..13usize {
            push_use1(&mut f, hot[i], -1);
        }
    }
    // Use remat vregs at the end while all 13 hot vregs remain live.
    for i in 0usize..6usize {
        push_use1(&mut f, rem[i], -1);
    }
    for i in 0usize..13usize {
        push_use1(&mut f, hot[i], -1);
    }
    f.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 10,
            loop_depth: 0,
            flags: 0,
        },
    );

    let cfg = sysv_cfg();
    let mut res = gra::RaResult::new();
    assert(gra::solve(&mut f, &cfg, &mut res));
    assert(gra::verify(&f, &res, &cfg));
    assert(res.remats >= 5);
    assert_eq(res.num_slots, 0);
    assert_eq(res.spill_bytes, 0);
    assert_eq(res.spills, 0);

    // Original remat defining instructions must be deleted via `EDIT_DEL_COPY`, and `EDIT_REMAT` emitted.
    let mut remat_edits: u32 = 0;
    let mut del_rem_defs: u32 = 0;
    for ei in 0..res.edits.len() {
        let e = res.edits[ei];
        if e.kind == gra::EDIT_REMAT {
            remat_edits += 1;
        }
        if e.kind == gra::EDIT_DEL_COPY {
            for k in 0..rem_defs.len() {
                if e.inst == rem_defs[k] {
                    del_rem_defs += 1;
                }
            }
        }
    }
    assert(remat_edits >= 5);
    assert(del_rem_defs >= 5);

    // Case B: 4 cold remat vregs spanning a call (`raw_cost = 2 <= csr_cost = 6`) -> all 4 remat, 0 slots, 0 CSR!
    let mut f2 = gra::RaFunc::new();
    let mut r2 = Vector::<u32>::new();
    for _i in 0..4 {
        r2.push(add_vreg(&mut f2, false, true));
    }
    for i in 0usize..4usize {
        push_def(&mut f2, r2[i], gra::RAF_REMAT);
    }
    let mut call_i = mk_inst();
    call_i.fl = gra::RAF_CALL;
    call_i.clob = cfg.gp_caller | cfg.fp_caller;
    f2.insts.push(call_i);
    for i in 0usize..4usize {
        push_use1(&mut f2, r2[i], -1);
    }
    f2.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f2.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 1,
            loop_depth: 0,
            flags: 0,
        },
    );
    let mut res2 = gra::RaResult::new();
    assert(gra::solve(&mut f2, &cfg, &mut res2));
    assert(gra::verify(&f2, &res2, &cfg));
    assert_eq(res2.remats, 4);
    assert_eq(res2.num_slots, 0);
    assert_eq(res2.spills, 0);
    assert_eq(res2.used_csr, 0);
}

@test
fn greedy_ra_spill_to_memory_folding() {
    // 14 hot vregs + 3 cold vregs simultaneously live on 14 GP regs.
    // Cold vregs are read at `fold_idx = 1` of tied ALU ops -> folded to `PHYS_FOLDED` + `EDIT_FOLD_MEM`.
    // Also include a tied op with `fold_idx = 0` on a spilled vreg -> MUST NOT fold tied `rd[0]`!
    let mut f = gra::RaFunc::new();
    let mut hot = Vector::<u32>::new();
    let mut cold = Vector::<u32>::new();
    for _i in 0..14 {
        hot.push(add_vreg(&mut f, false, false));
    }
    for _i in 0..3 {
        cold.push(add_vreg(&mut f, false, false));
    }
    for i in 0usize..3usize {
        push_def(&mut f, cold[i], 0);
    }
    for i in 0usize..14usize {
        push_def(&mut f, hot[i], 0);
    }
    for _rep in 0..6 {
        for i in 0usize..14usize {
            push_use1(&mut f, hot[i], -1);
        }
    }
    // Fold-eligible uses at `rd[1]` (`fold_idx = 1`).
    let mut fold_insts = Vector::<u32>::new();
    for i in 0usize..3usize {
        fold_insts.push(push_alu_tied(&mut f, hot[i], hot[i], cold[i], 1, false));
    }
    // Non-foldable tied `rd[0]` (`fold_idx = 0` on `RAF_TIED` MUST be ignored!).
    let i_tied0 = push_alu_tied(&mut f, cold[0], cold[0], hot[0], 0, false);
    for i in 0usize..14usize {
        push_use1(&mut f, hot[i], -1);
    }
    push_use1(&mut f, cold[0], -1);

    f.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 10,
            loop_depth: 0,
            flags: 0,
        },
    );

    let cfg = sysv_cfg();
    let mut res = gra::RaResult::new();
    assert(gra::solve(&mut f, &cfg, &mut res));
    assert(gra::verify(&f, &res, &cfg));
    assert(res.folded >= 2);
    assert_ne(res.inst_rd[i_tied0 as usize][0], gra::PHYS_FOLDED);
    assert_eq(res.inst_wr[i_tied0 as usize][0], res.inst_rd[i_tied0 as usize][0]);

    let mut folded_ops: u32 = 0;
    for k in 0..fold_insts.len() {
        if res.inst_rd[fold_insts[k] as usize][1] == gra::PHYS_FOLDED {
            folded_ops += 1;
        }
    }
    assert(folded_ops >= 2);
}

@test
fn greedy_ra_disjoint_spill_slot_coloring() {
    // Small 4-GP-reg pool: Phase 1 has 5 live GP vregs (1 spills), all die;
    // Phase 2 has 5 new live GP vregs (1 spills). Both spill intervals are disjoint -> `num_slots == 1`!
    let mut f = gra::RaFunc::new();
    let mut p1 = Vector::<u32>::new();
    let mut p2 = Vector::<u32>::new();
    for _i in 0..5 {
        p1.push(add_vreg(&mut f, false, false));
    }
    for i in 0usize..5usize {
        push_def(&mut f, p1[i], 0);
    }
    for _rep in 0..4 {
        for i in 0usize..3usize {
            push_use1(&mut f, p1[i], -1);
        }
    }
    for i in 0usize..5usize {
        push_use1(&mut f, p1[i], -1);
    }

    // Disjoint Phase 2.
    for _i in 0..5 {
        p2.push(add_vreg(&mut f, false, false));
    }
    for i in 0usize..5usize {
        push_def(&mut f, p2[i], 0);
    }
    for _rep in 0..4 {
        for i in 0usize..3usize {
            push_use1(&mut f, p2[i], -1);
        }
    }
    for i in 0usize..5usize {
        push_use1(&mut f, p2[i], -1);
    }

    f.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 10,
            loop_depth: 0,
            flags: 0,
        },
    );

    let mut cfg = sysv_cfg();
    cfg.gp_alloc = 0x0Fu64; // 4 GP regs (0, 1, 2, 3)
    cfg.gp_caller = 0x0Fu64;
    cfg.gp_callee = 0;
    cfg.allow_split = false;

    let mut res = gra::RaResult::new();
    assert(gra::solve(&mut f, &cfg, &mut res));
    assert(gra::verify(&f, &res, &cfg));
    // With 4 regs and 5 simultaneously live vregs in each disjoint phase, at least 1 vreg spills
    // per phase (`res.spills >= 2`), sharing slots across the two disjoint phases (`num_slots < spills`).
    assert(res.spills >= 2);
    assert(res.num_slots <= 2);
    assert(res.num_slots < res.spills);

    // Exact 1-slot case: 2 disjoint cold values spanning 2 disjoint calls with 0 CSRs -> exactly 2 spills, 1 slot!
    let mut f1 = gra::RaFunc::new();
    let s0 = add_vreg(&mut f1, false, false);
    let s1 = add_vreg(&mut f1, false, false);
    let fp0 = add_vreg(&mut f1, true, false);
    let fp1 = add_vreg(&mut f1, true, false);

    push_def(&mut f1, s0, 0);
    push_def(&mut f1, fp0, gra::RAF_FP);
    let mut c1 = mk_inst();
    c1.fl = gra::RAF_CALL;
    c1.clob = 0xFFFFFFFFu64;
    f1.insts.push(c1);
    push_use2(&mut f1, s0, fp0, -1);

    push_def(&mut f1, s1, 0);
    push_def(&mut f1, fp1, gra::RAF_FP);
    let mut c2 = mk_inst();
    c2.fl = gra::RAF_CALL;
    c2.clob = 0xFFFFFFFFu64;
    f1.insts.push(c2);
    push_use2(&mut f1, s1, fp1, -1);

    f1.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f1.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 1,
            loop_depth: 0,
            flags: 0,
        },
    );

    let mut cfg1 = sysv_cfg();
    cfg1.gp_callee = 0;
    cfg1.fp_callee = 0;
    cfg1.allow_split = false;

    let mut res1 = gra::RaResult::new();
    assert(gra::solve(&mut f1, &cfg1, &mut res1));
    assert(gra::verify(&f1, &res1, &cfg1));
    assert_eq(res1.spills, 4);
    // 2 disjoint FP spills -> 1 16B slot at off 0; 2 disjoint GP spills -> 1 8B slot at off 16!
    assert_eq(res1.num_slots, 2);
    assert_eq(res1.slot_size[0], 16);
    assert_eq(res1.slot_off[0], 0);
    assert_eq(res1.slot_size[1], 8);
    assert_eq(res1.slot_off[1], 16);
    assert_eq(res1.spill_bytes, 24);
}

@test
fn greedy_ra_win64_csr_cost_gating() {
    let cfg = win64_cfg();

    // Case A: Cold single-def, single-use GP and FP values across a Win64 call (`raw_cost = 2 <= csr_cost = 6`).
    // Must NOT open any GP or XMM callee-saved register!
    let mut f_cold = gra::RaFunc::new();
    let cg = add_vreg(&mut f_cold, false, false);
    let cf = add_vreg(&mut f_cold, true, false);
    push_def(&mut f_cold, cg, 0);
    push_def(&mut f_cold, cf, gra::RAF_FP);
    let mut call_c = mk_inst();
    call_c.fl = gra::RAF_CALL;
    call_c.clob = cfg.gp_caller | cfg.fp_caller;
    f_cold.insts.push(call_c);
    push_use2(&mut f_cold, cg, cf, -1);
    f_cold.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f_cold.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 1,
            loop_depth: 0,
            flags: 0,
        },
    );

    let mut res_cold = gra::RaResult::new();
    assert(gra::solve(&mut f_cold, &cfg, &mut res_cold));
    assert(gra::verify(&f_cold, &res_cold, &cfg));
    assert_eq(res_cold.used_csr, 0);
    assert_eq(res_cold.spills, 2);

    // Case B: Hot loop GP and FP values across a Win64 call (`raw_cost >> csr_cost = 6`).
    // Must allocate into Win64 GP CSR and XMM6..XMM15 CSR with ZERO spills!
    let mut f_hot = gra::RaFunc::new();
    let hg = add_vreg(&mut f_hot, false, false);
    let hf = add_vreg(&mut f_hot, true, false);
    push_def(&mut f_hot, hg, 0);
    push_def(&mut f_hot, hf, gra::RAF_FP);
    let mut call_h = mk_inst();
    call_h.fl = gra::RAF_CALL;
    call_h.clob = cfg.gp_caller | cfg.fp_caller;
    f_hot.insts.push(call_h);
    push_use2(&mut f_hot, hg, hf, -1);
    f_hot.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f_hot.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 10,
            loop_depth: 1,
            flags: 0,
        },
    );

    let mut res_hot = gra::RaResult::new();
    assert(gra::solve(&mut f_hot, &cfg, &mut res_hot));
    assert(gra::verify(&f_hot, &res_hot, &cfg));
    assert_ne(res_hot.used_csr & cfg.gp_callee, 0);
    assert_ne(res_hot.used_csr & cfg.fp_callee, 0);
    assert_eq(res_hot.spills, 0);
    assert_eq(res_hot.num_slots, 0);
}

@test
fn greedy_ra_live_range_splitting_call_and_loop() {
    // 1. Intra-block split around a call when CSRs are unavailable:
    //    `v` has 3 uses before the call and 3 uses after the call -> split produces 1 store + 1 reload instead of 6 reloads!
    let mut f = gra::RaFunc::new();
    let v = add_vreg(&mut f, false, false);
    push_def(&mut f, v, 0);
    push_use1(&mut f, v, -1);
    push_use1(&mut f, v, -1);
    push_use1(&mut f, v, -1);
    let mut call_i = mk_inst();
    call_i.fl = gra::RAF_CALL;
    call_i.clob = 0xFFFFu64;
    f.insts.push(call_i);
    push_use1(&mut f, v, -1);
    push_use1(&mut f, v, -1);
    push_use1(&mut f, v, -1);
    f.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 10,
            loop_depth: 0,
            flags: 0,
        },
    );

    let mut cfg = sysv_cfg();
    cfg.gp_callee = 0; // force caller-only so `v` cannot span the call without splitting!
    cfg.gp_alloc = cfg.gp_caller;

    let mut res = gra::RaResult::new();
    assert(gra::solve(&mut f, &cfg, &mut res));
    assert(gra::verify(&f, &res, &cfg));
    assert_eq(res.splits, 1);
    let mut reloads: u32 = 0;
    let mut stores: u32 = 0;
    for ei in 0..res.edits.len() {
        if res.edits[ei].kind == gra::EDIT_RELOAD {
            reloads += 1;
        }
        if res.edits[ei].kind == gra::EDIT_STORE {
            stores += 1;
        }
    }
    assert_eq(stores, 1);
    assert_eq(reloads, 1);

    // 2. Multi-block hot-loop split: `v` defined in b0, clobbered by call in b0, then used 3 times in call-free b1 (loop)!
    let mut f2 = gra::RaFunc::new();
    let vl = add_vreg(&mut f2, false, false);
    push_def(&mut f2, vl, 0);
    let mut c0 = mk_inst();
    c0.fl = gra::RAF_CALL;
    c0.clob = cfg.gp_caller;
    f2.insts.push(c0);
    let b1_lo = f2.insts.len() as u32;
    push_use1(&mut f2, vl, -1);
    push_use1(&mut f2, vl, -1);
    push_use1(&mut f2, vl, -1);
    let b1_hi = f2.insts.len() as u32;
    f2.blocks.push(gra::RaBlock { lo: 0, hi: b1_lo, succ0: 1, succ1: gra::NO_REG, freq: 1, loop_depth: 0, flags: 0 });
    f2.blocks.push(
        gra::RaBlock { lo: b1_lo, hi: b1_hi, succ0: 1, succ1: gra::NO_REG, freq: 100, loop_depth: 1, flags: 0 },
    );

    let mut res2 = gra::RaResult::new();
    assert(gra::solve(&mut f2, &cfg, &mut res2));
    assert(gra::verify(&f2, &res2, &cfg));
    assert_eq(res2.splits, 1);
    let mut reloads2: u32 = 0;
    for ei in 0..res2.edits.len() {
        if res2.edits[ei].kind == gra::EDIT_RELOAD {
            reloads2 += 1;
        }
    }
    assert_eq(reloads2, 1);
}

@test
fn greedy_ra_cfg_diamond_and_loop_multi_def() {
    // Diamond + loop CFG:
    // b0: def v_live, def v_phi -> b1, b2
    // b1: def v_b1, use v_b1, v_phi = add v_phi, v_b1 -> b3
    // b2: def v_b2, use v_b2, v_phi = add v_phi, v_b2 -> b3
    // b3 (loop): use v_live, v_phi = add v_phi, v_live -> b3, b4
    // b4: use v_phi, v_live
    let mut f = gra::RaFunc::new();
    let v_live = add_vreg(&mut f, false, false);
    let v_phi = add_vreg(&mut f, false, false);
    let v_b1 = add_vreg(&mut f, false, false);
    let v_b2 = add_vreg(&mut f, false, false);

    // b0
    let b0_lo = f.insts.len() as u32;
    push_def(&mut f, v_live, 0);
    push_def(&mut f, v_phi, 0);
    let b0_hi = f.insts.len() as u32;

    // b1
    let b1_lo = f.insts.len() as u32;
    push_def(&mut f, v_b1, 0);
    push_alu_tied(&mut f, v_phi, v_phi, v_b1, -1, false);
    let b1_hi = f.insts.len() as u32;

    // b2
    let b2_lo = f.insts.len() as u32;
    push_def(&mut f, v_b2, 0);
    push_alu_tied(&mut f, v_phi, v_phi, v_b2, -1, false);
    let b2_hi = f.insts.len() as u32;

    // b3 (loop header)
    let b3_lo = f.insts.len() as u32;
    push_alu_tied(&mut f, v_phi, v_phi, v_live, -1, false);
    let b3_hi = f.insts.len() as u32;

    // b4 (exit)
    let b4_lo = f.insts.len() as u32;
    push_use2(&mut f, v_phi, v_live, -1);
    let b4_hi = f.insts.len() as u32;

    f.blocks.push(gra::RaBlock { lo: b0_lo, hi: b0_hi, succ0: 1, succ1: 2, freq: 1, loop_depth: 0, flags: 0 });
    f.blocks.push(gra::RaBlock { lo: b1_lo, hi: b1_hi, succ0: 3, succ1: gra::NO_REG, freq: 1, loop_depth: 0, flags: 0 });
    f.blocks.push(gra::RaBlock { lo: b2_lo, hi: b2_hi, succ0: 3, succ1: gra::NO_REG, freq: 1, loop_depth: 0, flags: 0 });
    f.blocks.push(gra::RaBlock { lo: b3_lo, hi: b3_hi, succ0: 3, succ1: 4, freq: 50, loop_depth: 1, flags: 0 });
    f.blocks.push(
        gra::RaBlock { lo: b4_lo, hi: b4_hi, succ0: gra::NO_REG, succ1: gra::NO_REG, freq: 1, loop_depth: 0, flags: 0 },
    );

    let cfg = sysv_cfg();
    let mut res = gra::RaResult::new();
    assert(gra::solve(&mut f, &cfg, &mut res));
    assert(gra::verify(&f, &res, &cfg));
    assert_eq(res.num_slots, 0);
    assert_ne(res.inst_rd[b4_lo as usize][0], res.inst_rd[b4_lo as usize][1]);
}

@test
fn greedy_ra_determinism_and_verifier_catches_corruptions() {
    // Build a non-trivial function with copies, tied ops, calls, and spills; verify identical output across two runs.
    let cfg = sysv_cfg();
    let mut res1 = gra::RaResult::new();
    let mut res2 = gra::RaResult::new();
    let mut f_saved = gra::RaFunc::new();

    for run in 0..2 {
        let mut f = gra::RaFunc::new();
        let mut vs = Vector::<u32>::new();
        for _i in 0..18 {
            vs.push(add_vreg(&mut f, false, false));
        }
        for i in 0usize..18usize {
            push_def(&mut f, vs[i], 0);
        }
        push_alu_tied(&mut f, vs[0], vs[0], vs[17], 1, false);
        let mut call_i = mk_inst();
        call_i.fl = gra::RAF_CALL;
        call_i.clob = cfg.gp_caller;
        f.insts.push(call_i);
        for i in 0usize..18usize {
            push_use1(&mut f, vs[i], -1);
        }
        f.blocks.push(
            gra::RaBlock {
                lo: 0,
                hi: f.insts.len() as u32,
                succ0: gra::NO_REG,
                succ1: gra::NO_REG,
                freq: 10,
                loop_depth: 0,
                flags: 0,
            },
        );
        if run == 0 {
            assert(gra::solve(&mut f, &cfg, &mut res1));
            assert(gra::verify(&f, &res1, &cfg));
            f_saved = f;
        } else {
            assert(gra::solve(&mut f, &cfg, &mut res2));
            assert(gra::verify(&f, &res2, &cfg));
        }
    }

    assert_eq(res1.inst_rd.len(), res2.inst_rd.len());
    for i in 0..res1.inst_rd.len() {
        for k in 0..4 {
            assert_eq(res1.inst_rd[i][k], res2.inst_rd[i][k]);
        }
        for k in 0..2 {
            assert_eq(res1.inst_wr[i][k], res2.inst_wr[i][k]);
        }
    }
    assert_eq(res1.edits.len(), res2.edits.len());
    for i in 0..res1.edits.len() {
        assert_eq(res1.edits[i].inst, res2.edits[i].inst);
        assert_eq(res1.edits[i].kind, res2.edits[i].kind);
        assert_eq(res1.edits[i].phys, res2.edits[i].phys);
        assert_eq(res1.edits[i].slot, res2.edits[i].slot);
    }
    assert_eq(res1.used_regs, res2.used_regs);
    assert_eq(res1.used_csr, res2.used_csr);
    assert_eq(res1.num_slots, res2.num_slots);

    // Negative verifier tests: corruptions MUST be rejected by `verify()`.
    // 1. Corrupt a `RAF_TIED` instruction so `wr[0] != rd[0]`.
    let mut bad1 = gra::RaResult::new();
    let mut f_bad1 = gra::RaFunc::new();
    let x0 = add_vreg(&mut f_bad1, false, false);
    let x1 = add_vreg(&mut f_bad1, false, false);
    push_def(&mut f_bad1, x0, 0);
    push_def(&mut f_bad1, x1, 0);
    let it = push_alu_tied(&mut f_bad1, x0, x0, x1, -1, false);
    push_use1(&mut f_bad1, x0, -1);
    f_bad1.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f_bad1.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 1,
            loop_depth: 0,
            flags: 0,
        },
    );
    assert(gra::solve(&mut f_bad1, &cfg, &mut bad1));
    assert(gra::verify(&f_bad1, &bad1, &cfg));
    bad1.inst_wr[it as usize][0] = if bad1.inst_rd[it as usize][0] == 0 {
        1
    } else {
        0
    };
    assert(!gra::verify(&f_bad1, &bad1, &cfg));

    // 2. Introduce direct interference: two live vregs assigned the exact same physical register.
    let mut bad2 = gra::RaResult::new();
    let mut f_bad2 = gra::RaFunc::new();
    let y0 = add_vreg(&mut f_bad2, false, false);
    let y1 = add_vreg(&mut f_bad2, false, false);
    let d0 = push_def(&mut f_bad2, y0, 0);
    let d1 = push_def(&mut f_bad2, y1, 0);
    let u0 = push_use2(&mut f_bad2, y0, y1, -1);
    f_bad2.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f_bad2.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 1,
            loop_depth: 0,
            flags: 0,
        },
    );
    assert(gra::solve(&mut f_bad2, &cfg, &mut bad2));
    assert(gra::verify(&f_bad2, &bad2, &cfg));
    bad2.inst_wr[d0 as usize][0] = 0;
    bad2.inst_wr[d1 as usize][0] = 0;
    bad2.inst_rd[u0 as usize][0] = 0;
    bad2.inst_rd[u0 as usize][1] = 0;
    assert(!gra::verify(&f_bad2, &bad2, &cfg));

    // 3. Violate `clob`: keep vreg across call in clobbered `rax(0)`.
    let mut bad3 = gra::RaResult::new();
    let mut f_bad3 = gra::RaFunc::new();
    let z0 = add_vreg(&mut f_bad3, false, false);
    let dz = push_def(&mut f_bad3, z0, 0);
    let mut cl = mk_inst();
    cl.fl = gra::RAF_CALL;
    cl.clob = 1u64 << 0;
    f_bad3.insts.push(cl);
    let uz = push_use1(&mut f_bad3, z0, -1);
    f_bad3.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f_bad3.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 20,
            loop_depth: 1,
            flags: 0,
        },
    );
    assert(gra::solve(&mut f_bad3, &cfg, &mut bad3));
    assert(gra::verify(&f_bad3, &bad3, &cfg));
    bad3.inst_wr[dz as usize][0] = 0;
    bad3.inst_rd[uz as usize][0] = 0;
    assert(!gra::verify(&f_bad3, &bad3, &cfg));

    // 4. Corrupt edit ordering in `res1` -> `verify()` must reject!
    assert(res1.edits.len() >= 2, "expected at least two edits to test ordering");
    let last = res1.edits.len() - 1;
    assert(res1.edits[0].inst < res1.edits[last].inst, "expected edits at distinct instructions");
    let tmp = res1.edits[0];
    res1.edits[0] = res1.edits[last];
    res1.edits[last] = tmp;
    assert(!gra::verify(&f_saved, &res1, &cfg));
}

@test
fn greedy_ra_large_multiword_bitset_160_vregs_cfg() {
    // Exercise multi-word u64 bitset liveness (`32 + 160 = 192` regs -> `nwords = 3`) across a 3-block loop CFG,
    // mixing GP and FP vregs, copies, tied ops, remats, dead defs, and fold candidates.
    let mut f = gra::RaFunc::new();
    let mut gps = Vector::<u32>::new();
    let mut fps = Vector::<u32>::new();
    for i in 0usize..120usize {
        gps.push(add_vreg(&mut f, false, i % 15 == 0));
    }
    for _i in 0usize..40usize {
        fps.push(add_vreg(&mut f, true, false));
    }

    // b0: define initial GP & FP batches (some dead defs, some remat defs, some live into loop).
    let b0_lo = f.insts.len() as u32;
    for i in 0usize..30usize {
        let fl: u16 = if i % 15 == 0 {
            gra::RAF_REMAT
        } else {
            0
        };
        push_def(&mut f, gps[i], fl);
    }
    for i in 0usize..20usize {
        push_def(&mut f, fps[i], gra::RAF_FP);
    }
    // Dead def in b0 (never used).
    push_def(&mut f, gps[119], 0);
    // Dead instruction (must be ignored completely).
    let mut dead_i = mk_inst();
    dead_i.wr[0] = gps[118];
    dead_i.nwr = 1;
    dead_i.fl = gra::RAF_DEAD;
    f.insts.push(dead_i);
    let b0_hi = f.insts.len() as u32;

    // b1 (loop): chain of copies + tied ALU + FP tied ALU + high pressure over remaining vregs.
    let b1_lo = f.insts.len() as u32;
    for i in 30usize..50usize {
        push_def(&mut f, gps[i], 0);
    }
    for i in 0usize..20usize {
        push_copy(&mut f, gps[80 + i], gps[30 + i], false);
    }
    for i in 0usize..20usize {
        push_alu_tied(&mut f, gps[100 + i % 18], gps[80 + i], gps[i], 1, false);
    }
    for i in 20usize..40usize {
        push_def(&mut f, fps[i], gra::RAF_FP);
        push_alu_tied(&mut f, fps[i], fps[i], fps[i - 20], 1, true);
    }
    let b1_hi = f.insts.len() as u32;

    // b2 (exit): use surviving live-through values, then run a disjoint high-pressure batch so spill slots are reused.
    let b2_lo = f.insts.len() as u32;
    for i in 0usize..30usize {
        push_use1(&mut f, gps[i], 0);
    }
    for i in 0usize..20usize {
        push_use1(&mut f, fps[i], 0);
    }
    for i in 50usize..70usize {
        push_def(&mut f, gps[i], 0);
    }
    for i in 50usize..70usize {
        push_use1(&mut f, gps[i], 0);
    }
    let b2_hi = f.insts.len() as u32;

    f.blocks.push(gra::RaBlock { lo: b0_lo, hi: b0_hi, succ0: 1, succ1: gra::NO_REG, freq: 1, loop_depth: 0, flags: 0 });
    f.blocks.push(gra::RaBlock { lo: b1_lo, hi: b1_hi, succ0: 1, succ1: 2, freq: 20, loop_depth: 1, flags: 0 });
    f.blocks.push(
        gra::RaBlock { lo: b2_lo, hi: b2_hi, succ0: gra::NO_REG, succ1: gra::NO_REG, freq: 1, loop_depth: 0, flags: 0 },
    );

    let cfg = win64_cfg();
    let mut res = gra::RaResult::new();
    assert(gra::solve(&mut f, &cfg, &mut res));
    assert(gra::verify(&f, &res, &cfg));
    assert(res.coalesced >= 20);
    assert(res.spills > 0);
    assert(res.folded > 0);
    assert(res.num_slots < res.spills);
}

@test
fn greedy_ra_split_respects_early_clob_and_clob() {
    // Regression test: C.1a / C.2 live-range splitting must extend a split child's end slot to
    // `2*inst + 2` when its last use is `RAF_EARLY_CLOB` (or non-rd[0] `RAF_TIED`), so a split
    // operand never aliases `wr[0]` or `clob` (`xmm3`/`xmm4`) at the early-clobbering instruction.
    let mut f = gra::RaFunc::new();
    let mut fps: [u32; 22] = [0; 22];
    for i in 0usize..22usize {
        fps[i] = add_vreg(&mut f, true, false);
    }
    let out_v = add_vreg(&mut f, true, false);

    // b0: define 22 FP vregs across a call so C.1a / C.2 splitting triggers under SysV pressure.
    let b0_lo = f.insts.len() as u32;
    for i in 0usize..22usize {
        push_def(&mut f, fps[i], gra::RAF_FP);
    }
    // Pre-call use of all 22.
    for i in 0usize..22usize {
        push_use1(&mut f, fps[i], -1);
    }
    // Call clobbering all XMM regs (forces C.1a / C.2 splitting).
    let mut cl = mk_inst();
    cl.fl = gra::RAF_CALL | gra::RAF_VOLATILE;
    cl.clob = 0xFFFF0000u64;
    f.insts.push(cl);
    // Post-call uses ending with an `RAF_EARLY_CLOB` instruction that clobbers xmm3|xmm4 (`0x180000`).
    for i in 0usize..20usize {
        push_use1(&mut f, fps[i], -1);
    }
    let mut ec = mk_inst();
    ec.wr[0] = out_v;
    ec.nwr = 1;
    ec.rd[0] = fps[20];
    ec.rd[1] = fps[21];
    ec.nrd = 2;
    ec.clob = 1u64 << 19 | 1u64 << 20;
    ec.fl = gra::RAF_FP | gra::RAF_EARLY_CLOB;
    let ec_idx = f.insts.len();
    f.insts.push(ec);
    push_use1(&mut f, out_v, -1);
    let b0_hi = f.insts.len() as u32;

    f.blocks.push(
        gra::RaBlock { lo: b0_lo, hi: b0_hi, succ0: gra::NO_REG, succ1: gra::NO_REG, freq: 1, loop_depth: 0, flags: 0 },
    );
    let cfg = sysv_cfg();
    let mut res = gra::RaResult::new();
    assert(gra::solve(&mut f, &cfg, &mut res));
    assert(gra::verify_code(&f, &res, &cfg) == 0);
    let pw = res.inst_wr[ec_idx][0];
    let p0 = res.inst_rd[ec_idx][0];
    let p1 = res.inst_rd[ec_idx][1];
    assert(p0 != pw && p1 != pw, "early-clob read aliased dst");
    assert(p0 != 19 && p0 != 20 && p1 != 19 && p1 != 20, "early-clob read aliased clobbered scratch");
}

const fn aarch64_cfg() gra::RaConfig {
    // ARM64: GP x0..x15, x19..x28 (26 regs, excluding x16/x17/x18/x29/x30/sp),
    // FP/SIMD v0..v31 (bits 32..63, fp_base = 32; v8..v15 low-64b callee-saved).
    let gp_caller: u64 = 0xFFFFu64; // x0..x15
    let gp_callee: u64 = 0x1FF80000u64; // x19..x28
    let gp_alloc: u64 = gp_caller | gp_callee;
    let fp_callee: u64 = 0xFFu64 << 40; // v8..v15 (phys 40..47)
    let fp_alloc: u64 = 0xFFFFFFFF00000000u64; // v0..v31 (phys 32..63)
    let fp_caller: u64 = fp_alloc & ~fp_callee;
    return gra::RaConfig {
        gp_alloc: gp_alloc,
        gp_caller: gp_caller,
        gp_callee: gp_callee,
        fp_alloc: fp_alloc,
        fp_caller: fp_caller,
        fp_callee: fp_callee,
        fp_base: 32,
        csr_cost: 6,
        allow_split: true,
        allow_remat: true,
        allow_fold: false,
    };
}

@test
fn greedy_ra_arm64_64_phys_regs_zero_spills_and_high_pressure() {
    // 1. 20 live GP + 24 live FP/SIMD vregs fit cleanly in ARM64's 26 GP + 32 FP regs with 0 spills.
    let mut f = gra::RaFunc::new();
    let mut gps: [u32; 20] = [0; 20];
    let mut fps: [u32; 24] = [0; 24];
    for i in 0usize..20usize {
        gps[i] = add_vreg(&mut f, false, false);
    }
    for i in 0usize..24usize {
        fps[i] = add_vreg(&mut f, true, false);
    }
    let lo = f.insts.len() as u32;
    for i in 0usize..20usize {
        push_def(&mut f, gps[i], 0);
    }
    for i in 0usize..24usize {
        push_def(&mut f, fps[i], gra::RAF_FP);
    }
    for i in 0usize..20usize {
        push_use1(&mut f, gps[i], -1);
    }
    for i in 0usize..24usize {
        push_use1(&mut f, fps[i], -1);
    }
    let hi = f.insts.len() as u32;
    f.blocks.push(
        gra::RaBlock { lo: lo, hi: hi, succ0: gra::NO_REG, succ1: gra::NO_REG, freq: 10, loop_depth: 1, flags: 0 },
    );
    let cfg = aarch64_cfg();
    let mut res = gra::RaResult::new();
    assert(gra::solve(&mut f, &cfg, &mut res));
    assert_eq(gra::verify_code(&f, &res, &cfg), 0u32);
    assert_eq(res.spills, 0u32);
    assert_eq(res.num_slots, 0u32);
    // Confirm upper FP registers (v16..v31 = phys 48..63) were allocated.
    assert((res.used_regs & 0xFFFF000000000000u64) != 0, "expected v16..v31 (phys 48..63) to be used");

    // 2. 36 simultaneous live FP vregs on 32 FP phys regs must spill cleanly and verify.
    let mut f2 = gra::RaFunc::new();
    let mut fps2: [u32; 36] = [0; 36];
    for i in 0usize..36usize {
        fps2[i] = add_vreg(&mut f2, true, false);
    }
    let lo2 = f2.insts.len() as u32;
    for i in 0usize..36usize {
        push_def(&mut f2, fps2[i], gra::RAF_FP);
    }
    for i in 0usize..36usize {
        push_use1(&mut f2, fps2[i], -1);
    }
    let hi2 = f2.insts.len() as u32;
    f2.blocks.push(
        gra::RaBlock { lo: lo2, hi: hi2, succ0: gra::NO_REG, succ1: gra::NO_REG, freq: 1, loop_depth: 0, flags: 0 },
    );
    let mut res2 = gra::RaResult::new();
    assert(gra::solve(&mut f2, &cfg, &mut res2));
    assert_eq(gra::verify_code(&f2, &res2, &cfg), 0u32);
    assert(res2.spills > 0 && res2.num_slots > 0);
}

@test
fn greedy_ra_scratch_reuse_and_fast_path_invariants() {
    let mut sc = gra::RaScratch::new();
    let cfg = sysv_cfg();

    // 1. Pollute `sc` with a high-pressure spilling function (slow path).
    let mut f_spill = gra::RaFunc::new();
    let mut vs: [u32; 20] = [0; 20];
    for i in 0usize..20usize {
        vs[i] = add_vreg(&mut f_spill, false, false);
    }
    for i in 0usize..20usize {
        push_def(&mut f_spill, vs[i], 0);
    }
    for i in 0usize..20usize {
        push_use1(&mut f_spill, vs[i], -1);
    }
    f_spill.blocks.push(
        gra::RaBlock {
            lo: 0,
            hi: f_spill.insts.len() as u32,
            succ0: gra::NO_REG,
            succ1: gra::NO_REG,
            freq: 1,
            loop_depth: 0,
            flags: 0,
        },
    );
    let mut res_spill = gra::RaResult::new();
    assert(gra::solve_with(&mut f_spill, &cfg, &mut res_spill, &mut sc));
    assert_eq(gra::verify_code(&f_spill, &res_spill, &cfg), 0u32);
    assert(res_spill.spills > 0);

    // 2. Acyclic diamond with multi-def phi copies across both arms, reusing `sc` (fast path).
    let mut f_dia1 = gra::RaFunc::new();
    let v_a = add_vreg(&mut f_dia1, false, false);
    let v_b = add_vreg(&mut f_dia1, false, false);
    let v_phi = add_vreg(&mut f_dia1, false, false);
    // B0: entry branch
    let b0_lo = f_dia1.insts.len() as u32;
    let mut br = mk_inst();
    br.fl = gra::RAF_BRANCH;
    f_dia1.insts.push(br);
    let b0_hi = f_dia1.insts.len() as u32;
    // B1: v_a = def; v_phi = copy v_a
    let b1_lo = f_dia1.insts.len() as u32;
    push_def(&mut f_dia1, v_a, 0);
    let cp1 = push_copy(&mut f_dia1, v_phi, v_a, false);
    let b1_hi = f_dia1.insts.len() as u32;
    // B2: v_b = def; v_phi = copy v_b
    let b2_lo = f_dia1.insts.len() as u32;
    push_def(&mut f_dia1, v_b, 0);
    let cp2 = push_copy(&mut f_dia1, v_phi, v_b, false);
    let b2_hi = f_dia1.insts.len() as u32;
    // B3: rax(0) = copy v_phi; ret
    let b3_lo = f_dia1.insts.len() as u32;
    let cp_ret = push_copy(&mut f_dia1, 0, v_phi, false);
    let mut ret_i = mk_inst();
    ret_i.rd[0] = 0;
    ret_i.nrd = 1;
    f_dia1.insts.push(ret_i);
    let b3_hi = f_dia1.insts.len() as u32;

    f_dia1.blocks.push(gra::RaBlock { lo: b0_lo, hi: b0_hi, succ0: 1, succ1: 2, freq: 10, loop_depth: 0, flags: 0 });
    f_dia1.blocks.push(
        gra::RaBlock { lo: b1_lo, hi: b1_hi, succ0: 3, succ1: gra::NO_REG, freq: 5, loop_depth: 0, flags: 0 },
    );
    f_dia1.blocks.push(
        gra::RaBlock { lo: b2_lo, hi: b2_hi, succ0: 3, succ1: gra::NO_REG, freq: 5, loop_depth: 0, flags: 0 },
    );
    f_dia1.blocks.push(
        gra::RaBlock { lo: b3_lo, hi: b3_hi, succ0: gra::NO_REG, succ1: gra::NO_REG, freq: 10, loop_depth: 0, flags: 0 },
    );

    // Clone for fresh `solve` comparison to prove `RaScratch` reuse is 100% deterministic.
    let mut f_dia2 = gra::RaFunc::new();
    for i in 0..f_dia1.insts.len() {
        f_dia2.insts.push(f_dia1.insts[i]);
    }
    for b in 0..f_dia1.blocks.len() {
        f_dia2.blocks.push(f_dia1.blocks[b]);
    }
    f_dia2.nvregs = f_dia1.nvregs;
    for v in 0..f_dia1.nvregs as usize {
        f_dia2.vreg_fp.push(f_dia1.vreg_fp[v]);
        f_dia2.vreg_remat.push(f_dia1.vreg_remat[v]);
        f_dia2.vreg_def.push(f_dia1.vreg_def[v]);
    }

    let mut res_reused = gra::RaResult::new();
    let mut res_fresh = gra::RaResult::new();
    assert(gra::solve_with(&mut f_dia1, &cfg, &mut res_reused, &mut sc));
    assert(gra::solve(&mut f_dia2, &cfg, &mut res_fresh));
    assert_eq(gra::verify_code(&f_dia1, &res_reused, &cfg), 0u32);
    assert_eq(gra::verify_code(&f_dia2, &res_fresh, &cfg), 0u32);
    assert_eq(res_reused.used_csr, 0u64);
    assert_eq(res_reused.num_slots, 0u32);
    assert_eq(res_reused.used_regs, res_fresh.used_regs);
    assert_eq(res_reused.coalesced, res_fresh.coalesced);
    assert_eq(res_reused.edits.len(), res_fresh.edits.len());
    // All 3 copies (both phi arms + return copy) must be coalesced into rax(0).
    let mut del_mask: u32 = 0;
    for ei in 0..res_reused.edits.len() {
        let e = res_reused.edits[ei];
        assert_eq(e.inst, res_fresh.edits[ei].inst);
        assert_eq(e.kind, res_fresh.edits[ei].kind);
        if e.kind == gra::EDIT_DEL_COPY {
            if e.inst == cp1 {
                del_mask |= 1;
            } else if e.inst == cp2 {
                del_mask |= 2;
            } else if e.inst == cp_ret {
                del_mask |= 4;
            }
        }
    }
    assert_eq(del_mask, 7u32);

    // 3. Explicit `sc.clear()` followed by another solve works cleanly.
    sc.clear();
    let mut res_after_clear = gra::RaResult::new();
    assert(gra::solve_with(&mut f_dia1, &cfg, &mut res_after_clear, &mut sc));
    assert_eq(gra::verify_code(&f_dia1, &res_after_clear, &cfg), 0u32);
    assert_eq(res_after_clear.used_regs, res_fresh.used_regs);
}
