// x86-64 MIR greedy register allocation, IPRA, LICM, shrink-wrapping, tail merging,
// `pre_ra_opt`, and `post_ra_opt` optimization tests.
import tests::codegen::x64mir_test::helpers as *;
import lir::ir as *;
import lir::parse as lparse;
import codegen::obj as ob;
import codegen::place as place;
import codegen::greedy_ra as gra;
import target::x64 as x;
import target::x64asm as xa;
import target::x64mir as m;
import target::x64mir_isel as isel;
import target::x64mir_emit as emit;
import target::x64gen as x64gen;
import target::sysv as cc;
import std::float as fl;

@test
fn mir_high_gp_pressure_20_live_across_loop() {
    // 20 values simultaneously live across a loop: exercises 14-15 GP allocation, eviction,
    // spill-slot coloring, and verifies minimal spill count (far fewer than 12-reg allocation).
    let src = M"(lir ptr 8
sym @high_pressure fn global
fn @high_pressure
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 3
  v4 = iconst.i64 5
  v5 = iconst.i64 7
  v6 = iconst.i64 11
  v7 = iconst.i64 13
  v8 = iconst.i64 17
  v9 = iconst.i64 19
  v10 = add.i64 v0, v2
  v11 = add.i64 v0, v3
  v12 = add.i64 v0, v4
  v13 = add.i64 v0, v5
  v14 = add.i64 v0, v6
  v15 = add.i64 v0, v7
  v16 = add.i64 v0, v8
  v17 = add.i64 v0, v9
  v18 = xor.i64 v10, v11
  v19 = xor.i64 v12, v13
  v20 = xor.i64 v14, v15
  v21 = xor.i64 v16, v17
  v22 = add.i64 v18, v12
  v23 = add.i64 v19, v14
  v24 = add.i64 v20, v16
  v25 = add.i64 v21, v10
  v26 = sub.i64 v22, v13
  v27 = sub.i64 v23, v15
  v28 = sub.i64 v24, v17
  v29 = sub.i64 v25, v11
  v30 = iconst.i64 0
  jmp b1(v30, v0)
b1(v31: i64, v32: i64):
  v33 = icmp.ult v31, v1
  br v33, b2, b3
b2:
  v34 = add.i64 v32, v10
  v35 = xor.i64 v34, v11
  v36 = add.i64 v35, v12
  v37 = xor.i64 v36, v13
  v38 = add.i64 v37, v14
  v39 = xor.i64 v38, v15
  v40 = add.i64 v39, v16
  v41 = xor.i64 v40, v17
  v42 = add.i64 v41, v18
  v43 = xor.i64 v42, v19
  v44 = add.i64 v43, v20
  v45 = xor.i64 v44, v21
  v46 = add.i64 v45, v22
  v47 = xor.i64 v46, v23
  v48 = add.i64 v47, v24
  v49 = xor.i64 v48, v25
  v50 = add.i64 v49, v26
  v51 = xor.i64 v50, v27
  v52 = add.i64 v51, v28
  v53 = xor.i64 v52, v29
  v54 = iconst.i64 1
  v55 = add.i64 v31, v54
  jmp b1(v55, v53)
b3:
  ret v32
)";
    let (s_sysv, s_win) = check_mir_both_abis(src, "high_pressure", [42u64, 15u64]);
    // With 14-15 allocatable GP regs + 22 simultaneous live values (20 loop invariants + i + acc + n),
    // greedy RA should spill at most 11 values (far fewer than a 12-reg naive allocator).
    assert(s_sysv.spills <= 11, format("SysV high_pressure spills too high: {}", s_sysv.spills).as_str());
    assert(s_win.spills <= 11, format("Win64 high_pressure spills too high: {}", s_win.spills).as_str());
}

@test
fn mir_fixed_reg_clobbers_inside_high_pressure_loop() {
    // Fixed-reg clobbers (`sdiv`/`srem` -> rax/rdx, variable `shl`/`ashr` -> rcx) inside a loop
    // with 12 live values carried across every iteration.
    let src = M"(lir ptr 8
sym @clobber_loop fn global
fn @clobber_loop
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 3
  v4 = iconst.i64 5
  v5 = iconst.i64 7
  v6 = add.i64 v0, v3
  v7 = add.i64 v0, v4
  v8 = add.i64 v0, v5
  v9 = xor.i64 v6, v1
  v10 = xor.i64 v7, v1
  v11 = xor.i64 v8, v1
  v12 = add.i64 v9, v10
  v13 = sub.i64 v10, v11
  v14 = add.i64 v11, v6
  v15 = iconst.i64 0
  jmp b1(v15, v0, v1)
b1(v16: i64, v17: i64, v18: i64):
  v19 = icmp.ult v16, v2
  br v19, b2, b3
b2:
  v20 = iconst.i64 15
  v21 = and.i64 v16, v20
  v22 = iconst.i64 1
  v23 = add.i64 v21, v22
  v24 = sdiv.i64 v17, v23
  v25 = srem.i64 v18, v23
  v26 = iconst.i64 7
  v27 = and.i64 v16, v26
  v28 = shl.i64 v24, v27
  v29 = ashr.i64 v18, v27
  v30 = add.i64 v28, v29
  v31 = xor.i64 v30, v25
  v32 = add.i64 v31, v6
  v33 = xor.i64 v32, v7
  v34 = add.i64 v33, v8
  v35 = xor.i64 v34, v9
  v36 = add.i64 v35, v10
  v37 = xor.i64 v36, v11
  v38 = add.i64 v37, v12
  v39 = xor.i64 v38, v13
  v40 = add.i64 v39, v14
  v41 = add.i64 v16, v22
  v42 = add.i64 v18, v24
  jmp b1(v41, v40, v42)
b3:
  v43 = add.i64 v17, v18
  ret v43
)";
    let _ = check_mir_both_abis(src, "clobber_loop", [987654u64, 123456u64, 25u64]);
}

@test
fn mir_two_address_coalescing_and_rematerialization() {
    // Long two-address accumulation loop (should coalesce copies) plus rematerializable constants
    // and `slotaddr` addresses kept alive under GP pressure.
    let src = M"(lir ptr 8
sym @coalesce_remat fn global
fn @coalesce_remat
  sig (i64, i64) -> i64
  slot s0 size 8 align 3
  slot s1 size 8 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  store v0, v2 align 3
  store v1, v3 align 3
  v4 = iconst.i64 286331153
  v5 = iconst.i64 572662306
  v6 = iconst.i64 858993459
  v7 = iconst.i64 1145324612
  v8 = iconst.i64 1431655765
  v9 = iconst.i64 1717986918
  v10 = iconst.i64 2004318071
  v11 = add.i64 v0, v1
  v12 = sub.i64 v0, v1
  v13 = xor.i64 v11, v12
  v14 = add.i64 v13, v11
  v15 = add.i64 v14, v12
  v16 = xor.i64 v15, v0
  v17 = add.i64 v16, v1
  v18 = xor.i64 v17, v11
  v19 = add.i64 v18, v12
  v20 = iconst.i64 0
  jmp b1(v20, v0, v1)
b1(v21: i64, v22: i64, v23: i64):
  v24 = icmp.ult v21, v1
  br v24, b2, b3
b2:
  v25 = add.i64 v22, v23
  v26 = xor.i64 v25, v11
  v27 = add.i64 v26, v12
  v28 = xor.i64 v27, v13
  v29 = add.i64 v28, v14
  v30 = xor.i64 v29, v15
  v31 = add.i64 v30, v16
  v32 = xor.i64 v31, v17
  v33 = add.i64 v32, v18
  v34 = xor.i64 v33, v19
  v35 = add.i64 v34, v4
  v36 = xor.i64 v35, v5
  v37 = add.i64 v36, v6
  v38 = xor.i64 v37, v7
  v39 = add.i64 v38, v8
  v40 = xor.i64 v39, v9
  v41 = add.i64 v40, v10
  v42 = load.i64 v2 align 3
  v43 = load.i64 v3 align 3
  v44 = add.i64 v41, v42
  v45 = add.i64 v23, v43
  v46 = iconst.i64 1
  v47 = add.i64 v21, v46
  jmp b1(v47, v44, v45)
b3:
  v48 = add.i64 v22, v23
  ret v48
)";
    let (s_sysv, s_win) = check_mir_both_abis(src, "coalesce_remat", [17u64, 12u64]);
    assert(s_sysv.coalesced > 0, "expected copy coalescing on SysV");
    assert(s_win.coalesced > 0, "expected copy coalescing on Win64");
    assert(
        s_sysv.remats > 0 || s_sysv.spills <= 4,
        "expected rematerialization to avoid spilling constants/slotaddrs on SysV",
    );
    assert(
        s_win.remats > 0 || s_win.spills <= 4,
        "expected rematerialization to avoid spilling constants/slotaddrs on Win64",
    );
}

@test
fn mir_spill_to_memory_folding_under_extreme_pressure() {
    // 26 non-rematerializable live values all consumed as RHS of two-address ALU/IMUL ops,
    // forcing spills and verifying spill-to-memory folding (`ra_res.folded > 0`) + exact semantics.
    let src = M"(lir ptr 8
sym @extreme_fold fn global
fn @extreme_fold
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  v3 = sub.i64 v0, v1
  v4 = xor.i64 v2, v3
  v5 = add.i64 v4, v0
  v6 = sub.i64 v5, v1
  v7 = mul.i64 v2, v3
  v8 = add.i64 v7, v4
  v9 = xor.i64 v8, v5
  v10 = add.i64 v9, v6
  v11 = sub.i64 v10, v7
  v12 = xor.i64 v11, v8
  v13 = add.i64 v12, v9
  v14 = sub.i64 v13, v10
  v15 = xor.i64 v14, v11
  v16 = add.i64 v15, v12
  v17 = sub.i64 v16, v13
  v18 = xor.i64 v17, v14
  v19 = add.i64 v18, v15
  v20 = sub.i64 v19, v16
  v21 = xor.i64 v20, v17
  v22 = add.i64 v21, v18
  v23 = sub.i64 v22, v19
  v24 = xor.i64 v23, v20
  v25 = add.i64 v24, v21
  v26 = sub.i64 v25, v22
  v27 = xor.i64 v26, v23
  v28 = add.i64 v27, v2
  v29 = add.i64 v28, v3
  v30 = add.i64 v29, v4
  v31 = add.i64 v30, v5
  v32 = add.i64 v31, v6
  v33 = add.i64 v32, v7
  v34 = add.i64 v33, v8
  v35 = add.i64 v34, v9
  v36 = add.i64 v35, v10
  v37 = add.i64 v36, v11
  v38 = add.i64 v37, v12
  v39 = add.i64 v38, v13
  v40 = add.i64 v39, v14
  v41 = add.i64 v40, v15
  v42 = add.i64 v41, v16
  v43 = add.i64 v42, v17
  v44 = add.i64 v43, v18
  v45 = add.i64 v44, v19
  v46 = add.i64 v45, v20
  v47 = add.i64 v46, v21
  v48 = add.i64 v47, v22
  v49 = add.i64 v48, v23
  v50 = add.i64 v49, v24
  v51 = add.i64 v50, v25
  v52 = add.i64 v51, v26
  v53 = mul.i64 v52, v2
  v54 = add.i64 v53, v3
  ret v54
)";
    let (s_sysv, s_win) = check_mir_both_abis(src, "extreme_fold", [314159u64, 271828u64]);
    assert(s_sysv.folded > 0, "expected spill-to-memory folding under extreme GP pressure on SysV");
    assert(s_win.folded > 0, "expected spill-to-memory folding under extreme GP pressure on Win64");
}

@test
fn mir_critical_edge_block_param_cycle_swap() {
    // Critical edges + simultaneous 2-cycle (`a, b = b, a`) and 3-cycle (`x, y, z = y, z, x`)
    // parallel block-parameter swaps inside a loop!
    let src = M"(lir ptr 8
sym @phi_cycle fn global
fn @phi_cycle
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 0
  jmp b1(v4, v0, v1, v2, v3)
b1(v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = iconst.i64 11
  v11 = icmp.ult v5, v10
  br v11, b2, b3
b2:
  v12 = iconst.i64 1
  v13 = add.i64 v5, v12
  v14 = and.i64 v5, v12
  v15 = iconst.i64 0
  v16 = icmp.eq v14, v15
  br v16, b1(v13, v7, v6, v9, v8), b1(v13, v8, v9, v6, v7)
b3:
  v17 = iconst.i64 3
  v18 = iconst.i64 7
  v19 = mul.i64 v6, v17
  v20 = mul.i64 v7, v18
  v21 = add.i64 v19, v20
  v22 = xor.i64 v21, v8
  v23 = add.i64 v22, v9
  ret v23
)";
    let _ = check_mir_both_abis(src, "phi_cycle", [11u64, 29u64, 47u64, 83u64]);
}

@test
fn mir_disassembly_regression_vs_legacy_linux_and_windows() {
    // High-pressure multi-loop kernel with 12 simultaneous live values (fits in 14-15 GP regs
    // with greedy RA + copy coalescing, whereas legacy single-pass 12-reg emission spills and
    // emits redundant reg-to-reg shuffles on block edges).
    let src = M"(lir ptr 8
sym @bench_kernel fn global
fn @bench_kernel
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 1
  v4 = iconst.i64 3
  v5 = iconst.i64 5
  v6 = iconst.i64 7
  v7 = add.i64 v0, v3
  v8 = add.i64 v0, v4
  v9 = add.i64 v0, v5
  v10 = add.i64 v0, v6
  v11 = xor.i64 v7, v1
  v12 = xor.i64 v8, v1
  v13 = xor.i64 v9, v1
  v14 = xor.i64 v10, v1
  v15 = add.i64 v11, v12
  v16 = add.i64 v13, v14
  v17 = iconst.i64 0
  jmp b1(v17, v0, v1)
b1(v18: i64, v19: i64, v20: i64):
  v21 = icmp.ult v18, v2
  br v21, b2, b3
b2:
  v22 = add.i64 v19, v7
  v23 = xor.i64 v22, v8
  v24 = add.i64 v23, v9
  v25 = xor.i64 v24, v10
  v26 = add.i64 v25, v11
  v27 = xor.i64 v26, v12
  v28 = add.i64 v27, v13
  v29 = xor.i64 v28, v14
  v30 = add.i64 v29, v15
  v31 = xor.i64 v30, v16
  v32 = add.i64 v20, v31
  v33 = iconst.i64 1
  v34 = add.i64 v18, v33
  jmp b1(v34, v31, v32)
b3:
  v35 = iconst.i64 0
  jmp b4(v35, v19, v20)
b4(v36: i64, v37: i64, v38: i64):
  v39 = icmp.ult v36, v2
  br v39, b5, b6
b5:
  v40 = sub.i64 v37, v7
  v41 = xor.i64 v40, v9
  v42 = add.i64 v41, v11
  v43 = xor.i64 v42, v13
  v44 = add.i64 v43, v15
  v45 = add.i64 v38, v44
  v46 = iconst.i64 1
  v47 = add.i64 v36, v46
  jmp b4(v47, v44, v45)
b6:
  v48 = add.i64 v37, v38
  ret v48
)";
    // First confirm semantic equivalence on both ABIs.
    let _ = check_mir_both_abis(src, "bench_kernel", [13u64, 29u64, 20u64]);

    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let sym = p.find_symbol("bench_kernel");

    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(sym, false), "x64gen::func failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "bench_kernel");

        let mut stack_ops: u32 = 0;
        let mut reg_movs: u32 = 0;
        let mut at: usize = 0;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            let s = line.as_str();
            if s.contains("(%rsp)") || s.contains("(%rbp)") {
                stack_ops += 1;
            } else if (s.starts_with("movq %") || s.starts_with("movl %")) && !s.contains("(") && !s.contains("$") {
                reg_movs += 1;
            }
            at += len;
        }
        assert(stack_ops == 0, format("expected 0 stack ops (got {}) for win={}", stack_ops, win).as_str());
        assert(reg_movs <= 10, format("expected <= 10 reg-to-reg movs (got {}) for win={}", reg_movs, win).as_str());
    }
}

@test
fn mir_slotaddr_indexed_ptradd_and_high_vreg_remat() {
    // Regression test for two critical bugs:
    // 1. `resolve_mem` preserving `idx`+`scale` on `MEM_RSP` (`ptradd(slotaddr, idx)`).
    // 2. `emit_before_edit` `EDIT_REMAT` indexing 0-based `e.vreg` when `nvregs > 40` (vreg >= 32).
    let src = M"(lir ptr 8
sym @slot_idx fn global
fn @slot_idx
  sig (i64, i64) -> i64
  slot s0 size 64 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 8
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v5
  br v7, b2, b3
b2:
  v8 = ptradd v2, v6 * 8
  v9 = add.i64 v0, v6
  v10 = mul.i64 v9, v1
  store v10, v8 align 3
  v11 = add.i64 v6, v4
  jmp b1(v11)
b3:
  v12 = iconst.i64 7
  v13 = and.i64 v0, v12
  v14 = ptradd v2, v13 * 8
  v15 = load.i64 v14 align 3
  v16 = iconst.i64 3
  v17 = ptradd v2, v16 * 8
  v18 = load.i64 v17 align 3
  v19 = add.i64 v15, v18
  ret v19
)";
    let _ = check_mir_both_abis(src, "slot_idx", [5u64, 17u64]);

    // Verify the emitted machine code for `ptradd(slotaddr, idx)` actually encodes a SIB index
    // (i.e. NOT `lea disp(%rsp)` with SIB 0x24 = no index!).
    let p = parse_and_verify(src);
    let sym = p.find_symbol("slot_idx");
    let cf = compile_fn_mir(&p, sym, false);
    let mut has_indexed_rsp = false;
    let bs = cf.code.b[0..cf.code.b.len()];
    let mut off: usize = 0;
    let mut line = String::new();
    while off < bs.len() {
        line.clear();
        let len = xa::disassemble(bs, off, &mut line) as usize;
        assert(len > 0, "disassemble slot_idx");
        if line.as_str().contains("(%rsp,%") {
            has_indexed_rsp = true;
        }
        off += len;
    }
    assert(has_indexed_rsp, "emits indexed [rsp + idx*scale] addressing mode");
}

@test
fn mir_indirect_call_reports_has_ind_call_for_ipra() {
    let src = M"(lir ptr 8
sym @ind_caller fn local
fn @ind_caller
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = call.ind.i64 v0(v1) : (i64) -> i64
  v3 = add.i64 v2, v1
  ret v3
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let sym = p.find_symbol("ind_caller");
    let mut clob = Vector::<u64>::new();
    clob.push(~0u64);
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        g.set_ipra(clob.as_ptr(), clob.len(), null, null, 0, NONE, 0);
        assert(g.func(sym, true), "x64gen::func failed");
        assert_eq(g.last_clob(), ~0u64);
    }
}

@test
fn mir_licm_respects_jtbl_and_cold_block_join() {
    // Regression test for `pre_ra_licm` ignoring `MI_JTBL` jump-table edges when a cold switch arm
    // is laid out after a join block (`resolver__Resolver__resolve_item`).
    let src = M"(lir ptr 8
sym @jtbl_join fn global
fn @jtbl_join
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  switch v0 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4, 4 -> b5, 5 -> b6, 6 -> b7, 7 -> b8] else b10
b1:
  v2 = iconst.i64 10
  jmp b9(v2)
b2:
  v3 = iconst.i64 20
  jmp b9(v3)
b3:
  v4 = iconst.i64 30
  jmp b9(v4)
b4:
  v5 = iconst.i64 40
  jmp b9(v5)
b5:
  v6 = iconst.i64 50
  jmp b9(v6)
b6:
  v7 = iconst.i64 60
  jmp b9(v7)
b7:
  v8 = iconst.i64 70
  jmp b9(v8)
b8:
  v9 = iconst.i64 80
  jmp b9(v9)
b9(v10: i64):
  v11 = iconst.i64 123456789
  v12 = add.i64 v10, v11
  v13 = xor.i64 v12, v1
  ret v13
b10:
  v14 = iconst.i64 99
  jmp b9(v14)
)";
    let _ = check_mir_both_abis(src, "jtbl_join", [0u64, 7u64]);
    let _ = check_mir_both_abis(src, "jtbl_join", [99u64, 7u64]);
}

@test
fn mir_uses_bottom_up_ipra_across_leaf_call() {
    // Verify `x64gen::populate_mir_ipra` feeds bottom-up IPRA masks into `x64mir_isel::lower_call`
    // so caller values stay in caller-saved registers across a small leaf call without CSR saves.
    let src = M"(lir ptr 8
sym @leaf fn local
sym @caller fn local
fn @leaf
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = add.i64 v0, v1
  ret v2
fn @caller
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = call.i64 @leaf(v0) : (i64) -> i64
  v4 = add.i64 v3, v1
  v5 = add.i64 v4, v2
  ret v5
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let s_leaf = p.find_symbol("leaf");
    let s_caller = p.find_symbol("caller");
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        let mut clob = Vector::<u64>::new();
        clob.resize_default(p.syms.len());
        for k in 0..clob.len() {
            clob.set(k, ~0u64);
        }
        g.set_ipra(clob.as_ptr(), clob.len(), null, null, 0, NONE, 0);
        assert(g.func(s_leaf, true), "leaf func failed");
        let lc = g.last_clob();
        assert(lc != ~0u64, "leaf should produce a narrow IPRA mask");
        clob.set(s_leaf as usize, lc);
        assert(g.func(s_caller, false), "caller func failed");
        // With IPRA, `caller` keeps `v1`/`v2` in caller-saved registers across `leaf` (no CSR saves).
        let cc = g.last_clob();
        assert(cc != ~0u64, "caller should also produce a narrow IPRA mask");
        assert((cc & abi_csr_mask(win)) == 0, "caller with IPRA must not clobber CSRs");
        let ipra_len = obj.secs[ob::S_TEXT as usize].bytes.len();
        // Without IPRA (`~0u64` callee clobber), `caller` must spill/save CSRs, emitting more bytes.
        let mut obj_no = ob::Obj::new();
        let mut g_no = x64gen::Gen::new(&p, &mut obj_no, win);
        assert(g_no.func(s_leaf, true), "leaf func (no ipra) failed");
        assert(g_no.func(s_caller, false), "caller func (no ipra) failed");
        assert(
            ipra_len < obj_no.secs[ob::S_TEXT as usize].bytes.len(),
            "IPRA caller should omit CSR saves and be smaller",
        );
    }
}

@test
fn mir_copy_spill_fold_and_tied_reload_retarget() {
    // High GP pressure across calls forces spills of both i64 and i32 live values that are copied
    // into fixed call-arg registers and fed into two-address ops; verify `MI_COPY` spill folding
    // (`fold_idx=0`) and tied-reload retargeting match `lir::eval` on both SysV and Win64.
    let src = M"(lir ptr 8
sym @mix4 fn local
sym @pressure_calls fn global
fn @mix4
  sig (i64, i32, i64, i32) -> i64
b0(v0: i64, v1: i32, v2: i64, v3: i32):
  v4 = zext.i64 v1
  v5 = zext.i64 v3
  v6 = add.i64 v0, v4
  v7 = xor.i64 v2, v5
  v8 = sub.i64 v6, v7
  ret v8
fn @pressure_calls
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 4581298449
  v5 = iconst.i64 9162596899
  v6 = iconst.i64 13743895349
  v7 = iconst.i64 18325193799
  v8 = add.i64 v0, v4
  v9 = xor.i64 v1, v5
  v10 = sub.i64 v2, v6
  v11 = add.i64 v3, v7
  v12 = xor.i64 v8, v9
  v13 = add.i64 v10, v11
  v14 = sub.i64 v12, v10
  v15 = xor.i64 v13, v8
  v16 = add.i64 v14, v11
  v17 = sub.i64 v15, v9
  v18 = xor.i64 v16, v17
  v19 = add.i64 v18, v12
  v20 = trunc.i32 v8
  v21 = trunc.i32 v9
  v22 = trunc.i32 v10
  v23 = trunc.i32 v11
  v24 = trunc.i32 v12
  v25 = trunc.i32 v13
  v26 = call.i64 @mix4(v8, v21, v10, v23) : (i64, i32, i64, i32) -> i64
  v27 = call.i64 @mix4(v12, v25, v14, v20) : (i64, i32, i64, i32) -> i64
  v28 = call.i64 @mix4(v15, v22, v16, v24) : (i64, i32, i64, i32) -> i64
  v29 = call.i64 @mix4(v17, v21, v18, v23) : (i64, i32, i64, i32) -> i64
  v30 = sub.i64 v19, v26
  v31 = sub.i64 v14, v27
  v32 = sub.i64 v16, v28
  v33 = sub.i64 v8, v29
  v34 = add.i64 v30, v31
  v35 = xor.i64 v32, v33
  v36 = add.i64 v34, v35
  v37 = add.i64 v36, v13
  v38 = xor.i64 v37, v17
  ret v38
)";
    let args: [u64; 4] = [0x0123456789ABCDEFu64, 0xFEDCBA9876543210u64, 0x0011223344556677u64, 0x8899AABBCCDDEEFFu64];
    let (sysv, win) = check_mir_both_abis(src, "pressure_calls", args[0..4]);
    assert(sysv.folded > 0, "expected MI_COPY spill folds on SysV");
    assert(win.folded > 0, "expected MI_COPY spill folds on Win64");
}

@test
fn mir_dead_trailing_e9_preserves_ret_epilogue() {
    // Regression for `@parser__Parser__need_header`: when `postcfg_cleanup_branches` inverts
    // `jcc ret_blk; jmp tail_blk` at the end of the body into `j!cc tail_blk` + dead `jmp tail_blk`,
    // `finish_in` must treat the dead trailing `E9` as fallthrough so the `ret` epilogue is kept
    // instead of falling straight into the sibling tail-call stub.
    let src = M"(lir ptr 8
sym @helper fn global
sym @cold_tail fn global
sym @need_hdr fn local
fn @need_hdr
  sig (i64, i32, i32, i64, i64) -> void
b0(v0: i64, v1: i32, v2: i32, v3: i64, v4: i64):
  v5 = iconst.i32 0
  v6 = icmp.eq v1, v5
  br v6, b1, b2
b1:
  call @cold_tail(v0, v2, v3, v4) : (i64, i32, i64, i64) -> void
  ret
b2:
  v7 = call.i32 @helper(v0, v1) : (i64, i32) -> i32
  v8 = iconst.i32 2
  v9 = icmp.ugt v7, v8
  br v9, b3, b1
b3:
  ret
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let s_fn = p.find_symbol("need_hdr");
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(s_fn, false), "need_hdr emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "need_hdr");
        let mut at: usize = 0;
        let mut rets: u32 = 0;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            if line.as_str() == "retq" || line.as_str() == "ret" {
                rets += 1;
            }
            at += len;
        }
        assert(rets > 0, format("expected ret epilogue after dead trailing E9 inversion (win={})", win).as_str());
    }
}

@test
fn mir_greedy_ra_loop_region_cold_call_split() {
    // High CSR pressure with a natural loop containing back-to-back cold calls (regression for
    // `pending_reload` between consecutive calls in Step C.1b); verify `gra::verify`, `x64asm` decode,
    // and semantic equivalence vs `lir::eval` on both SysV and Win64.
    let src = M"(lir ptr 8
sym @cold_bump fn local
fn @cold_bump
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = xor.i64 v0, v1
  v3 = iconst.i64 3
  v4 = add.i64 v2, v3
  ret v4
sym @loop_split fn local
fn @loop_split
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = add.i64 v0, v1
  v5 = sub.i64 v0, v2
  v6 = xor.i64 v1, v3
  v7 = add.i64 v2, v3
  v8 = xor.i64 v4, v5
  v9 = add.i64 v6, v7
  v10 = sub.i64 v8, v9
  v11 = add.i64 v4, v7
  v12 = xor.i64 v5, v6
  v13 = iconst.i64 0
  jmp b1(v13, v0)
b1(v14: i64, v15: i64):
  v16 = icmp.slt v14, v1
  br v16, b2, b5
b2:
  v17 = add.i64 v15, v4
  v18 = xor.i64 v17, v5
  v19 = add.i64 v18, v6
  v20 = sub.i64 v19, v7
  v21 = xor.i64 v20, v8
  v22 = add.i64 v21, v9
  v23 = sub.i64 v22, v10
  v24 = xor.i64 v23, v11
  v25 = add.i64 v24, v12
  v26 = iconst.i64 3
  v27 = and.i64 v14, v26
  v28 = icmp.eq v27, v26
  br v28, b3, b4(v25)
b3:
  v29 = call.i64 @cold_bump(v25, v14) : (i64, i64) -> i64
  v30 = call.i64 @cold_bump(v29, v2) : (i64, i64) -> i64
  v31 = xor.i64 v30, v4
  jmp b4(v31)
b4(v32: i64):
  v33 = iconst.i64 1
  v34 = add.i64 v14, v33
  jmp b1(v34, v32)
b5:
  v35 = add.i64 v15, v4
  v36 = xor.i64 v35, v5
  v37 = add.i64 v36, v6
  v38 = sub.i64 v37, v7
  v39 = xor.i64 v38, v8
  v40 = add.i64 v39, v9
  v41 = sub.i64 v40, v10
  v42 = xor.i64 v41, v11
  v43 = add.i64 v42, v12
  ret v43
)";
    let args: [u64; 4] = [7, 10, 19, 31];
    let _ = check_mir_both_abis(src, "loop_split", args[0..4]);
}

@test
fn mir_post_ra_live_out_load_fold_and_stack_param_remat() {
    // 1. Inter-block `live_out` folds `MI_LOAD + MI_CMP_RI/MI_TEST_RI/MI_ALU_RR` across a block-ending
    // branch when the loaded register is dead in all successors.
    let fold_src = M"(lir ptr 8
sym @load_fold fn local
fn @load_fold
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0 align 3
  v3 = iconst.i64 42
  v4 = icmp.eq v2, v3
  br v4, b1, b2
b1:
  v5 = load.i64 v0+8 align 3
  v6 = add.i64 v1, v5
  ret v6
b2:
  v7 = load.i64 v0+16 align 3
  v8 = iconst.i64 4
  v9 = and.i64 v7, v8
  v10 = iconst.i64 0
  v11 = icmp.ne v9, v10
  br v11, b3, b4
b3:
  v12 = iconst.i64 100
  v13 = add.i64 v1, v12
  ret v13
b4:
  ret v1
)";
    let mut p = parse_and_verify(fold_src);
    p.tail = true;
    p.omit_fp = true;
    let sym = p.find_symbol("load_fold");
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(sym, false), "load_fold emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "load_fold");
        let mut at: usize = 0;
        let mut has_cmp_m = false;
        let mut has_test_m = false;
        let mut has_add_m = false;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            let s = line.as_str();
            if s.starts_with("cmp") && s.find("(") >= 0 {
                has_cmp_m = true;
            }
            if s.starts_with("test") && s.find("(") >= 0 {
                has_test_m = true;
            }
            if s.starts_with("add") && s.find("(") >= 0 {
                has_add_m = true;
            }
            at += len;
        }
        assert(has_cmp_m, format("expected memory-folded cmp across branch (win={})", win).as_str());
        assert(has_test_m, format("expected memory-folded test across branch (win={})", win).as_str());
        assert(has_add_m, format("expected memory-folded add (win={})", win).as_str());
    }

    // 2. Scalar stack-param rematerialization (`MEM_FB` + `MIF_REMAT`) under high pressure across calls
    // preserves exact values on both SysV (8 args: 2 on stack) and Win64 (8 args: 4 on stack).
    let remat_src = M"(lir ptr 8
sym @bump fn local
fn @bump
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 5
  v2 = add.i64 v0, v1
  ret v2
sym @stk_remat fn local
fn @stk_remat
  sig (i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64):
  v8 = call.i64 @bump(v0) : (i64) -> i64
  v9 = add.i64 v8, v1
  v10 = xor.i64 v9, v2
  v11 = add.i64 v10, v3
  v12 = sub.i64 v11, v4
  v13 = xor.i64 v12, v5
  v14 = add.i64 v13, v6
  v15 = add.i64 v14, v7
  v16 = call.i64 @bump(v15) : (i64) -> i64
  v17 = add.i64 v16, v6
  v18 = xor.i64 v17, v7
  ret v18
)";
    let args: [u64; 8] = [11, 22, 33, 44, 55, 66, 77, 88];
    let _ = check_mir_both_abis(remat_src, "stk_remat", args[0..8]);
}

@test
fn mir_pass2_adc_sbb_and_pass3_backward_copy_retarget() {
    // Verify Pass 2 `setb + add/sub -> adc/sbb $0` and Pass 3 backward copy-destination retargeting
    // preserve exact semantics against `lir::eval` on both SysV and Win64 and emit `adc`/`sbb`.
    let src = M"(lir ptr 8
sym @carry_step fn global
fn @carry_step
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 17
  v5 = xor.i64 v2, v4
  v6 = xor.i64 v3, v4
  v7 = icmp.ult v0, v1
  v8 = zext.i64 v7
  v9 = add.i64 v5, v8
  v10 = icmp.ult v1, v0
  v11 = zext.i64 v10
  v12 = sub.i64 v6, v11
  v13 = xor.i64 v9, v12
  ret v13
)";
    let cases: [[u64; 4]; 4] = [
        [3, 10, 100, 200],
        [10, 3, 100, 200],
        [7, 7, 100, 200],
        [0, 0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFFFFFFFFFu64, 0],
    ];
    for c in 0..4usize {
        let _ = check_mir_both_abis(src, "carry_step", cases[c][0..4]);
    }
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let s_cs = p.find_symbol("carry_step");
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(s_cs, false), "carry_step emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "carry_step");
        let mut at: usize = 0;
        let mut has_adc = false;
        let mut has_sbb = false;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            if line.as_str().starts_with("adc") {
                has_adc = true;
            }
            if line.as_str().starts_with("sbb") {
                has_sbb = true;
            }
            at += len;
        }
        assert(has_adc && has_sbb, format("expected adc and sbb (win={})", win).as_str());
    }
}

@test
fn mir_shrink_rejects_after_to_warm_csr_clobber() {
    // Regression for Linux x86-64 hang: on SysV (`win=false`), `shrinkable()` allows an `after`
    // block to jump back to a `warm` block (emitting a `f.leave` CSR-restore stub). Because
    // `greedy_ra` can hold a value in a CSR across `after -> warm -> after`, `x64mir_emit` must
    // disable shrink-wrapping whenever any `after` block branches back to a non-exit `warm` block.
    let src = M"(lir ptr 8
sym @ext_fn fn global
sym @after_to_warm fn global
fn @after_to_warm
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = icmp.eq v0, v3
  br v4, b1(v1), b4
b1(v5: i64):
  v6 = add.i64 v5, v2
  v7 = icmp.slt v6, v3
  br v7, b2, b3
b2:
  v8 = sub.i64 v3, v6
  ret v8
b3:
  ret v6
b4:
  v9 = call.i64 @ext_fn(v0, v1) : (i64, i64) -> i64
  v10 = add.i64 v9, v2
  jmp b1(v10)
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let s_fn = p.find_symbol("after_to_warm");
    let mut obj = ob::Obj::new();
    let mut g = x64gen::Gen::new(&p, &mut obj, false);
    assert(g.func(s_fn, false), "after_to_warm emission failed");
    let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
    verify_x64asm_decode(code, "after_to_warm");
    // On SysV (`win=false`), `after_to_warm` may shrink-wrap safely when live values across the
    // `after -> warm` merge are kept out of CSRs (`!push_after_jcc`): either no CSR pushes are
    // needed at all, or any CSR pushes stay in a normal entry prologue before the initial branch.
    let mut at: usize = 0;
    let mut saw_jcc = false;
    let mut push_after_jcc = false;
    let mut line = String::new();
    while at < code.len() {
        line.clear();
        let len = xa::disassemble(code, at, &mut line) as usize;
        assert(len > 0, "disassemble failed");
        let s = line.as_str();
        if s.starts_with("push") {
            if saw_jcc {
                push_after_jcc = true;
            }
        } else if s.starts_with("j") && !s.starts_with("jmp") {
            saw_jcc = true;
        }
        at += len;
    }
    assert(!push_after_jcc, "x64mir must not push a live CSR inside shrink-wrapped after_to_warm");
}

@test
fn mir_pass29_loop_latch_copy_retarget_and_gep_lea2() {
    // Exercises Pass 2.9 (retarget load/producer through copy + trailing read-only cmp into loop phi)
    // and 2-LEA GEP scaling (`scale = 24` -> `lea (i,i,2) + lea (base,t,8)` with zero `imul`).
    let src = M"(lir ptr 8
sym @probe_chain fn global
fn @probe_chain
  sig (ptr, i64, i32) -> i64
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i32 -1
  v4 = icmp.ne v2, v3
  br v4, b1(v2), b4
b1(v5: i32):
  v6 = zext.i64 v5
  v7 = ptradd v0, v6 * 24
  v8 = load.i64 v7 align 8
  v9 = icmp.eq v8, v1
  br v9, b2, b3
b2:
  v10 = load.i64 v7 +8 align 8
  ret v10
b3:
  v11 = load.i32 v7 +16 align 4
  v12 = icmp.ne v11, v3
  br v12, b1(v11), b4
b4:
  v13 = iconst.i64 0
  ret v13
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let s_fn = p.find_symbol("probe_chain");
    for w in 0..2u32 {
        let win = w != 0;
        let _ = compile_fn_mir(&p, s_fn, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(s_fn, false), "probe_chain emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "probe_chain");
        let mut at: usize = 0;
        let mut has_imul = false;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            if line.as_str().starts_with("imul") {
                has_imul = true;
            }
            at += len;
        }
        assert(!has_imul, "scale-24 GEP should lower via 2 LEAs without imul");
    }
}

@test
fn mir_stlf_storei_invalidation_and_cross_block_cmp_folding() {
    // 1. Regression: `MI_STOREI` (store of immediate 0) to `[MEM_RSP + disp]` or via pointer must
    // invalidate cached `[MEM_RSP + disp]` STLF entries, and 4-byte load over an 8-byte store
    // must preserve zero-extension of upper 32 bits.
    let stlf_src = M"(lir ptr 8
sym @stlf_inv fn global
fn @stlf_inv
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  store v0, v2 align 3
  v3 = iconst.i64 0
  store v3, v2 align 3
  v4 = load.i64 v2 align 3
  store v1, v2 +8 align 3
  v5 = load.i32 v2 +8 align 2
  v6 = zext.i64 v5
  v7 = add.i64 v4, v6
  ret v7
)";
    let stlf_cases: [[u64; 2]; 3] = [
        [0x123456789ABCDEF0u64, 0xCAFEBABE0000002Au64],
        [999u64, 0xFFFFFFFF00000001u64],
        [0u64, 0x0000000180000000u64],
    ];
    for c in 0..3usize {
        let _ = check_mir_both_abis(stlf_src, "stlf_inv", stlf_cases[c][0..2]);
    }

    // 2. Cross-block hoisted `O_ICMP` folding into `O_BR` and `O_SELECT` (single-use and multi-use).
    let xcmp_src = M"(lir ptr 8
sym @xcmp_loop fn global
fn @xcmp_loop
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 7
  v4 = icmp.eq v1, v3
  v5 = iconst.i64 0
  v6 = icmp.ne v2, v5
  v7 = iconst.i64 0
  jmp b1(v7, v5)
b1(v8: i64, v9: i64):
  v10 = icmp.ult v8, v0
  br v10, b2, b5
b2:
  br v4, b3, b4
b3:
  v11 = iconst.i64 10
  v12 = iconst.i64 3
  v13 = select.i64 v6, v11, v12
  v14 = add.i64 v9, v13
  v15 = iconst.i64 1
  v16 = add.i64 v8, v15
  jmp b1(v16, v14)
b4:
  v17 = iconst.i64 2
  v18 = iconst.i64 1
  v19 = select.i64 v6, v17, v18
  v20 = add.i64 v9, v19
  v21 = add.i64 v8, v18
  jmp b1(v21, v20)
b5:
  ret v9
)";
    let xcmp_cases: [[u64; 3]; 4] = [[5, 7, 1], [5, 7, 0], [5, 3, 1], [5, 3, 0]];
    for c in 0..4usize {
        let _ = check_mir_both_abis(xcmp_src, "xcmp_loop", xcmp_cases[c][0..3]);
    }
}

@test
fn mir_tail_merge_preserves_distinct_mem_cmp_immediates() {
    // Pass 4a identical edge-stub tail merging must compare `imm_pool[imm_idx]` on memory-immediate
    // `MI_CMP_RM` (`cmpb $imm, (%reg)`) and `MI_TEST_RM` (`testb $imm, (%reg)`), never merging arms
    // whose memory-immediate operands differ (reproducer for `IoErrorKind__eq`).
    let src = M"(lir ptr 8
sym @enum_eq fn global
fn @enum_eq
  sig (i8, i8) -> i8
  slot s0 size 1 align 1
b0(v0: i8, v1: i8):
  v2 = slotaddr s0
  store v1, v2 align 0
  v3 = iconst.i8 0
  v4 = icmp.eq v0, v3
  br v4, b1, b2
b1:
  v5 = load.i8 v2 align 0
  v6 = icmp.eq v5, v3
  ret v6
b2:
  v7 = iconst.i8 6
  v8 = icmp.eq v0, v7
  br v8, b3, b4
b3:
  v9 = load.i8 v2 align 0
  v10 = icmp.eq v9, v7
  ret v10
b4:
  v11 = iconst.i8 8
  v12 = icmp.eq v0, v11
  br v12, b5, b6
b5:
  v13 = load.i8 v2 align 0
  v14 = icmp.eq v13, v11
  ret v14
b6:
  v15 = iconst.i8 0
  ret v15
)";
    let pairs: [[u64; 2]; 7] = [[0, 0], [0, 6], [6, 6], [6, 0], [8, 8], [8, 6], [3, 3]];
    for w in 0..2usize {
        for p in 0..7usize {
            let _ = check_mir_vs_eval(src, "enum_eq", pairs[p][0..2], w == 1);
        }
    }
}

@test
fn mir_pre_ra_copy_prop_phi_copy_chain() {
    // A chained copy `vd = copy v_phi; vd2 = copy vd` where `v_phi` is a multi-def loop PHI and
    // `vd2` is used in another block must never leave `vd2` aliased to a dead `vd` or to a clobbered `v_phi`.
    let src = M"(lir ptr 8
sym @phi_chain fn global
fn @phi_chain
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  jmp b1(v0, v2)
b1(v3: i64, v4: i64):
  v5 = trunc.i32 v3
  v6 = zext.i64 v5
  v7 = iconst.i64 1
  v8 = add.i64 v3, v7
  v9 = add.i64 v4, v6
  v10 = icmp.ult v8, v1
  br v10, b1(v8, v9), b2(v6, v9)
b2(v11: i64, v12: i64):
  v13 = add.i64 v11, v12
  ret v13
)";
    let args: [u64; 2] = [5, 12];
    for w in 0..2usize {
        let _ = check_mir_vs_eval(src, "phi_chain", args[0..2], w == 1);
    }
}

@test
fn mir_shrink_wrap_warm_fallthrough_emits_inline_prologue() {
    // When shrink-wrapping places the first framed block immediately after a warm block that falls
    // through into it (with no warm jump targeting the first framed block), `x64gen::finish` must
    // still insert the inline prologue (`sub rsp, N`) so the framed epilogue (`add rsp, N`) balances.
    let src = M"(lir ptr 8
sym @cold_callee fn global
sym @sw_fall fn global
fn @sw_fall
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  ret v1
b2:
  v3 = slotaddr s0
  store v0, v3 align 3
  v4 = call.i64 @cold_callee(v0) : (i64) -> i64
  v5 = load.i64 v3 align 3
  v6 = add.i64 v4, v5
  ret v6
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    let sym = pk.find_symbol("sw_fall");
    pk.bodies.index_mut(pk.syms[sym as usize].def as usize).blocks.index_mut(2).flags |= BLOCK_RARE;
    for w in 0..2usize {
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&pk, &mut obj, w == 1);
        assert(g.func(sym, false), format("sw_fall compile failed (win={})", w == 1).as_str());
        let sec = &obj.secs[ob::S_TEXT as usize];
        let code = sec.bytes[0..sec.bytes.len()];
        verify_x64asm_decode(code, "sw_fall");
        let mut at: usize = 0;
        let mut line = String::new();
        let mut saw_sub = false;
        let mut saw_add = false;
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            let s = line.as_str();
            if s.starts_with("subq $") && s.ends_with(", %rsp") {
                saw_sub = true;
            }
            if s.starts_with("addq $") && s.ends_with(", %rsp") {
                saw_add = true;
            }
            at += len;
        }
        assert(saw_sub == saw_add, format("unbalanced rsp sub={} add={} (win={})", saw_sub, saw_add, w == 1).as_str());
    }
}

@test
fn mir_shrink_split_jtbl_propagates_live_params() {
    // Regression test for `pre_ra_shrink_split` with `MI_JTBL`: a warm-defined parameter (`v0`)
    // used ONLY inside jump-table case arms in the `after` region must be marked live-in at the
    // `warm -> after` boundary so its split copy is emitted and `v0_cold` is defined (no `code=39`).
    let src = M"(lir ptr 8
sym @leaf_add fn local
sym @sw_jtbl fn global
fn @leaf_add
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  ret v2
fn @sw_jtbl
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b1, b2
b1:
  v4 = iconst.i64 0
  ret v4
b2:
  switch v1 [1 -> b3, 2 -> b4, 3 -> b5, 4 -> b6, 5 -> b7, 6 -> b8, 7 -> b9, 8 -> b10] else b11
b3:
  v5 = iconst.i64 10
  v6 = call.i64 @leaf_add(v0, v5) : (i64, i64) -> i64
  v7 = add.i64 v6, v0
  ret v7
b4:
  v8 = iconst.i64 20
  v9 = call.i64 @leaf_add(v0, v8) : (i64, i64) -> i64
  v10 = add.i64 v9, v0
  ret v10
b5:
  v11 = iconst.i64 30
  v12 = call.i64 @leaf_add(v0, v11) : (i64, i64) -> i64
  v13 = add.i64 v12, v0
  ret v13
b6:
  v14 = iconst.i64 40
  v15 = call.i64 @leaf_add(v0, v14) : (i64, i64) -> i64
  v16 = add.i64 v15, v0
  ret v16
b7:
  v17 = iconst.i64 50
  v18 = call.i64 @leaf_add(v0, v17) : (i64, i64) -> i64
  v19 = add.i64 v18, v0
  ret v19
b8:
  v20 = iconst.i64 60
  v21 = call.i64 @leaf_add(v0, v20) : (i64, i64) -> i64
  v22 = add.i64 v21, v0
  ret v22
b9:
  v23 = iconst.i64 70
  v24 = call.i64 @leaf_add(v0, v23) : (i64, i64) -> i64
  v25 = add.i64 v24, v0
  ret v25
b10:
  v26 = iconst.i64 80
  v27 = call.i64 @leaf_add(v0, v26) : (i64, i64) -> i64
  v28 = add.i64 v27, v0
  ret v28
b11:
  v29 = iconst.i64 99
  ret v29
)";
    let cases: [[u64; 2]; 5] = [[123, 0], [123, 1], [123, 5], [123, 8], [123, 99]];
    for c in 0..5usize {
        let _ = check_mir_both_abis(src, "sw_jtbl", cases[c][0..2]);
    }
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    let sym = pk.find_symbol("sw_jtbl");
    for w in 0..2usize {
        let win = w == 1;
        let _ = compile_fn_mir(&pk, sym, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&pk, &mut obj, win);
        assert(g.func(sym, false), format("sw_jtbl compile failed (win={})", win).as_str());
        let sec = &obj.secs[ob::S_TEXT as usize];
        verify_x64asm_decode(sec.bytes[0..sec.bytes.len()], "sw_jtbl");
    }
}

@test
fn mir_pass3_jmp_preserves_flags_live_out_for_cross_block_flag_reuse() {
    // Regression test: when Pass 2 deletes a zero-test in single-pred successor `b2` by reusing
    // flags from an ALU op (`and.i64`) at the end of `b1` (setting `flags_live_out[b1] = true`),
    // Pass 3's backward walk over `MI_JMP b2` MUST preserve `flags_dead = !flags_live_out[b1]`
    // so the dead-dest `and.i64` in `b1` is NOT deleted (or turned into dead flags).
    let src = M"(lir ptr 8
sym @cross_flag fn global
fn @cross_flag
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = icmp.eq v0, v3
  br v4, b1, b4
b1:
  v5 = and.i64 v1, v2
  jmp b2
b2:
  v6 = icmp.ne v5, v3
  br v6, b3, b4
b3:
  v7 = iconst.i64 77
  ret v7
b4:
  v8 = iconst.i64 11
  ret v8
)";
    let cases: [[u64; 3]; 5] = [[0, 0xFF, 0x0F], [0, 0xF0, 0x0F], [0, 0, 0], [1, 0xFF, 0xFF], [0, 0x100, 0x100]];
    for c in 0..5usize {
        let _ = check_mir_both_abis(src, "cross_flag", cases[c][0..3]);
    }
}

@test
fn mir_spill_compaction_preserves_ymm_zmm_slot_widths() {
    // Regression test: Pass 3 spill-slot compaction in `x64mir_emit::post_ra_opt` must preserve
    // 32-byte (YMM) and 64-byte (ZMM) spill slot widths instead of clamping `ins.sz > 8` to 16 B,
    // which previously caused `vmovdqu64 %zmm, off(%rsp)` / `vmovdqu %ymm, off(%rsp)` to overwrite
    // adjacent GP spill slots in `blast__Blaster__simulate` and `prove__Prover__instantiate`.
    let src = M"(lir ptr 8
sym @ext_clob fn global
sym @zmm_spill_overlap fn global
fn @zmm_spill_overlap
  sig (ptr, ptr, i64, i64, i64, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64, v3: i64, v4: i64, v5: i64):
  v6 = load.v16i32 v0 align 0
  v7 = load.v16i32 v0 +64 align 0
  v8 = load.v8i32 v0 +128 align 0
  v9 = add.i64 v2, v3
  v10 = add.i64 v4, v5
  v11 = xor.i64 v9, v4
  v12 = xor.i64 v10, v2
  v13 = sub.i64 v9, v5
  v14 = sub.i64 v10, v3
  v15 = add.i64 v11, v13
  v16 = add.i64 v12, v14
  v17 = call.i64 @ext_clob(v2) : (i64) -> i64
  v18 = add.v16i32 v6, v7
  store v18, v1 align 0
  store v8, v1 +64 align 0
  v19 = add.i64 v17, v9
  v20 = add.i64 v19, v10
  v21 = add.i64 v20, v11
  v22 = add.i64 v21, v12
  v23 = add.i64 v22, v13
  v24 = add.i64 v23, v14
  v25 = add.i64 v24, v15
  v26 = add.i64 v25, v16
  ret v26
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    pk.cpu.vector = 64;
    pk.cpu.sse41 = true;
    let sym = pk.find_symbol("zmm_spill_overlap");
    for w in 0..2usize {
        let win = w == 1;
        let cf = compile_fn_mir(&pk, sym, win);
        let nslots = cf.mf.slot_off.len();
        let mut ssz = Vector::<u32>::new();
        ssz.resize_default(nslots);
        let mut saw_wide = false;
        for i in 0..cf.mf.insts.len() {
            let ins = cf.mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if (ins.op == m::MI_SPILL_LD || ins.op == m::MI_SPILL_ST || ins.base == m::MEM_SPILL) && ins.disp >= 0 && ins.disp as usize < nslots {
                let s = ins.disp as usize;
                let w_bytes: u32 = if ins.sz == 0 {
                    8
                } else {
                    ins.sz
                };
                if w_bytes > ssz[s] {
                    ssz[s] = w_bytes;
                }
                if w_bytes >= 32 {
                    saw_wide = true;
                }
            }
        }
        assert(saw_wide, "expected at least one 32/64-byte vector spill across call");
        for a in 0..nslots {
            if ssz[a] == 0 {
                continue;
            }
            let a0 = cf.mf.slot_off[a];
            let a1 = a0 + ssz[a];
            assert(a1 <= cf.mf.spill_bytes, "spill slot exceeds mf.spill_bytes");
            for b in a + 1..nslots {
                if ssz[b] == 0 {
                    continue;
                }
                let b0 = cf.mf.slot_off[b];
                let b1 = b0 + ssz[b];
                assert(a1 <= b0 || b1 <= a0, "compacted spill slots overlap");
            }
        }
    }
}

@test
fn mir_post_ra_copy_prop_respects_simd_clob_and_early_clob() {
    // Regression test: `x64mir_emit::post_ra_opt` Pass 1c forward copy propagation must not
    // propagate a copy from a `MI_SIMD` scratch-clobbered register (`SV0 = xmm3`, `SV1 = xmm4`)
    // or `dst` into an `MIF_EARLY_CLOB` / `MI_SIMD` read operand.
    let mut mf = m::MirFn::new();
    let xmm3 = m::FP_BASE + 3; // SV0
    let xmm5 = m::FP_BASE + 5;
    let xmm6 = m::FP_BASE + 6;
    let xmm7 = m::FP_BASE + 7;
    // Copy xmm3 -> xmm5 (created by RA to move operand out of SV0 before early-clobbering MI_SIMD).
    let mut cp = m::minit(m::MI_COPY, 16);
    cp.dst = xmm5;
    cp.src0 = xmm3;
    cp.fl = m::MIF_FP;
    mf.insts.push(cp);
    // MI_SIMD with clob = xmm3|xmm4 and MIF_EARLY_CLOB, reading src0=xmm5, src1=xmm6, writing dst=xmm7.
    let ms = m::MirSimd {
        kind: m::MS_VOP_IDIOM,
        ty: vec_type(T_I32, 4),
        src_ty: vec_type(T_I32, 4),
        src_ty2: T_NONE,
        aux: 0,
        clob: 1u64 << xmm3 as u64 | 1u64 << (m::FP_BASE + 4) as u64,
        imm0: 8,
        imm1: 0,
        w_lo: 0,
        w_len: 0,
    };
    let sidx = mf.simds.len() as u32;
    mf.simds.push(ms);
    let mut si = m::minit(m::MI_SIMD, 16);
    si.dst = xmm7;
    si.src0 = xmm5;
    si.src1 = xmm6;
    si.imm_idx = sidx;
    si.fl = m::MIF_FP | m::MIF_EARLY_CLOB;
    let si_idx = mf.insts.len();
    mf.insts.push(si);
    // Return xmm7 so MI_SIMD stays live.
    let mut rcp = m::minit(m::MI_COPY, 16);
    rcp.dst = m::FP_BASE;
    rcp.src0 = xmm7;
    rcp.fl = m::MIF_FP;
    mf.insts.push(rcp);
    let ret = m::minit(m::MI_RET, 0);
    mf.insts.push(ret);
    let b0_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock { lo: 0, hi: b0_hi, succ0: m::NO_REG, succ1: m::NO_REG, lir_blk: 0, freq: 1, loop_depth: 0, flags: 0 },
    );
    mf.ret_mask = 1u64 << m::FP_BASE as u64;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: true,
        cpu: Package::new(8).cpu,
        fb: x::IN,
        max_align: 16,
        out_size: 0,
        tail_ok: false,
        opt_tail: true,
        verify: true,
    };
    emit::post_ra_opt(&mut mf, &cfg);
    let after = mf.insts[si_idx];
    assert(after.src0 == xmm5, "Pass 1c must not propagate SV0 (xmm3) into MI_SIMD.src0");
}

@test
fn mir_post_ra_spill_store_sinking_and_dead_elim() {
    // Directly test Pass 3.2 in `x64mir_emit::post_ra_opt`:
    //   b0: spill_st [slot0], rdi; spill_st [slot1], rsi; test rdx, rdx; jcc E, b2; jmp b1
    //   b1 (slow, pred=1): spill_ld rax, [slot0]; ret
    //   b2 (fast exit, pred=1): mov rax, 42; ret
    // Expected:
    //   - `slot1` is never read in any successor -> dead-eliminated (MIF_DEAD) and compacted away.
    //   - `slot0` is read ONLY in `b1` (not `b2`), `rdi` is live & unclobbered -> sunk from `b0` to start of `b1`.
    let mut mf = m::MirFn::new();
    mf.slot_off.push(0);
    mf.slot_off.push(8);
    mf.spill_bytes = 16;

    // b0
    let b0_lo = mf.insts.len() as u32;
    let mut st0 = m::minit(m::MI_SPILL_ST, 8);
    st0.src0 = x::RDI;
    st0.disp = 0;
    mf.insts.push(st0);
    let mut st1 = m::minit(m::MI_SPILL_ST, 8);
    st1.src0 = x::RSI;
    st1.disp = 1;
    mf.insts.push(st1);
    let mut tst = m::minit(m::MI_TEST_RR, 8);
    tst.src0 = x::RDX;
    tst.src1 = x::RDX;
    tst.fl = m::MIF_WFLAGS;
    mf.insts.push(tst);
    let mut jcc = m::minit(m::MI_JCC, 0);
    jcc.sub = x::CC_E as u8;
    jcc.disp = 2;
    jcc.fl = m::MIF_RFLAGS;
    mf.insts.push(jcc);
    let mut jmp = m::minit(m::MI_JMP, 0);
    jmp.disp = 1;
    mf.insts.push(jmp);
    let b0_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock { lo: b0_lo, hi: b0_hi, succ0: 2, succ1: 1, lir_blk: 0, freq: 100, loop_depth: 0, flags: 0 },
    );

    // b1 (slow path reads slot0)
    let b1_lo = mf.insts.len() as u32;
    let mut ld0 = m::minit(m::MI_SPILL_LD, 8);
    ld0.dst = x::RAX;
    ld0.disp = 0;
    mf.insts.push(ld0);
    mf.insts.push(m::minit(m::MI_RET, 8));
    let b1_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock {
            lo: b1_lo,
            hi: b1_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 1,
            freq: 10,
            loop_depth: 0,
            flags: 0,
        },
    );

    // b2 (fast exit reads neither slot)
    let b2_lo = mf.insts.len() as u32;
    let mut mi = m::minit(m::MI_MOVI, 8);
    mi.dst = x::RAX;
    mi.imm_idx = mf.push_imm(42);
    mi.disp = 42;
    mf.insts.push(mi);
    mf.insts.push(m::minit(m::MI_RET, 8));
    let b2_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock {
            lo: b2_lo,
            hi: b2_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 2,
            freq: 90,
            loop_depth: 0,
            flags: 0,
        },
    );

    mf.ret_mask = 1u64 << x::RAX as u64;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: false,
        cpu: Package::new(8).cpu,
        fb: x::IN,
        max_align: 8,
        out_size: 0,
        tail_ok: false,
        opt_tail: true,
        verify: true,
    };
    emit::post_ra_opt(&mut mf, &cfg);
    // b0 must have 0 live MI_SPILL_ST instructions (slot1 killed, slot0 sunk into b1).
    let mut b0_st: u32 = 0;
    for i in mf.blocks[0].lo as usize..mf.blocks[0].hi as usize {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) == 0 && ins.op == m::MI_SPILL_ST {
            b0_st += 1;
        }
    }
    assert(b0_st == 0, "b0 must have 0 live MI_SPILL_ST after Pass 3.2 dead-elim and sinking");
    // b1 must now contain the sunk MI_SPILL_ST for slot0 before MI_SPILL_LD (or forwarded directly to RAX).
    assert(mf.spill_bytes <= 8, "dead slot1 must be reclaimed by Pass 3.5 compaction");
}

@test
fn mir_post_ra_diamond_spill_sink_and_local_rename() {
    // Verify Pass 3.2 sinks a spill store across a 2-predecessor short-circuit diamond
    // (`b0 -> {b1(mid), b3(slow)}`, `b1 -> {b2(fast), b3(slow)}`) even when `b1` clobbers the
    // spilled register with a dead local `MI_MOVI`, AND forwards sole-predecessor `MI_SPILL_LD`s.
    let mut mf = m::MirFn::new();
    mf.slot_off.push(0);
    mf.slot_off.push(8);
    mf.spill_bytes = 16;
    mf.used_csr = 1u64 << x::RBX as u64;

    // b0: spill R10 -> slot0, spill RSI -> slot1, cmp RDI, 5; ja b3(slow); jmp b1(mid)
    let b0_lo = mf.insts.len() as u32;
    let mut st0 = m::minit(m::MI_SPILL_ST, 8);
    st0.src0 = x::R10;
    st0.disp = 0;
    mf.insts.push(st0);
    let mut st1 = m::minit(m::MI_SPILL_ST, 8);
    st1.src0 = x::RSI;
    st1.disp = 1;
    mf.insts.push(st1);
    let mut cmp0 = m::minit(m::MI_CMP_RI, 4);
    cmp0.src0 = x::RDI;
    cmp0.imm_idx = mf.push_imm(5);
    cmp0.disp = 5;
    cmp0.fl |= m::MIF_WFLAGS;
    mf.insts.push(cmp0);
    let mut j0 = m::minit(m::MI_JCC, 0);
    j0.sub = x::CC_A as u8;
    j0.disp = 3;
    mf.insts.push(j0);
    let mut jmp0 = m::minit(m::MI_JMP, 0);
    jmp0.disp = 1;
    mf.insts.push(jmp0);
    let b0_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock { lo: b0_lo, hi: b0_hi, succ0: 3, succ1: 1, lir_blk: 0, freq: 100, loop_depth: 0, flags: 0 },
    );

    // b1 (mid): clobbers R10 with `mov $0x26, R10d; bt RDI, R10d; jb b2(fast); jmp b3(slow)`
    let b1_lo = mf.insts.len() as u32;
    let mut m_imm = m::minit(m::MI_MOVI, 4);
    m_imm.dst = x::R10;
    m_imm.imm_idx = mf.push_imm(0x26);
    m_imm.disp = 0x26;
    mf.insts.push(m_imm);
    let mut bt = m::minit(m::MI_BT_RR, 4);
    bt.src0 = x::R10;
    bt.src1 = x::RDI;
    bt.fl |= m::MIF_WFLAGS;
    mf.insts.push(bt);
    let mut j1 = m::minit(m::MI_JCC, 0);
    j1.sub = x::CC_B as u8;
    j1.disp = 2;
    mf.insts.push(j1);
    let mut jmp1 = m::minit(m::MI_JMP, 0);
    jmp1.disp = 3;
    mf.insts.push(jmp1);
    let b1_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock { lo: b1_lo, hi: b1_hi, succ0: 2, succ1: 3, lir_blk: 1, freq: 30, loop_depth: 0, flags: 0 },
    );

    // b2 (fast): reloads slot1 into RSI (sole-pred forwarded -> dead!), returns RAX = RSI
    let b2_lo = mf.insts.len() as u32;
    let mut ld1_f = m::minit(m::MI_SPILL_LD, 8);
    ld1_f.dst = x::RSI;
    ld1_f.disp = 1;
    mf.insts.push(ld1_f);
    let mut cp_f = m::minit(m::MI_COPY, 8);
    cp_f.dst = x::RAX;
    cp_f.src0 = x::RSI;
    mf.insts.push(cp_f);
    mf.insts.push(m::minit(m::MI_RET, 8));
    let b2_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock {
            lo: b2_lo,
            hi: b2_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 2,
            freq: 20,
            loop_depth: 0,
            flags: 0,
        },
    );

    // b3 (slow): reads both slot0 and slot1, returns sum in RAX
    let b3_lo = mf.insts.len() as u32;
    let mut ld0 = m::minit(m::MI_SPILL_LD, 8);
    ld0.dst = x::RAX;
    ld0.disp = 0;
    mf.insts.push(ld0);
    let mut ld1 = m::minit(m::MI_SPILL_LD, 8);
    ld1.dst = x::RCX;
    ld1.disp = 1;
    mf.insts.push(ld1);
    let mut add = m::minit(m::MI_ALU_RR, 8);
    add.sub = x::ADD as u8;
    add.dst = x::RAX;
    add.src0 = x::RAX;
    add.src1 = x::RCX;
    add.fl |= m::MIF_TIED | m::MIF_WFLAGS;
    mf.insts.push(add);
    mf.insts.push(m::minit(m::MI_RET, 8));
    let b3_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock {
            lo: b3_lo,
            hi: b3_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 3,
            freq: 80,
            loop_depth: 0,
            flags: 0,
        },
    );

    mf.ret_mask = 1u64 << x::RAX as u64;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: false,
        cpu: Package::new(8).cpu,
        fb: x::IN,
        max_align: 8,
        out_size: 0,
        tail_ok: false,
        opt_tail: true,
        verify: true,
    };
    emit::post_ra_opt(&mut mf, &cfg);
    // b0 must have 0 live MI_SPILL_ST (both slot0 and slot1 sunk past the diamond into b3),
    // and b2 (fast) must have 0 live MI_SPILL_LD (slot1 forwarded across b0 -> b1 -> b2).
    let mut b0_st: u32 = 0;
    for i in mf.blocks[0].lo as usize..mf.blocks[0].hi as usize {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) == 0 && ins.op == m::MI_SPILL_ST {
            b0_st += 1;
        }
    }
    let mut b2_ld: u32 = 0;
    for i in mf.blocks[2].lo as usize..mf.blocks[2].hi as usize {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) == 0 && ins.op == m::MI_SPILL_LD {
            b2_ld += 1;
        }
    }
    assert(b0_st == 0, "both entry spill stores must sink past the short-circuit diamond into b3");
    assert(b2_ld == 0, "fast-path sole-predecessor spill load must be forwarded and deleted");
}

@test
fn test_post_ra_opt_spills_below_slots_shifts_low_disp_indexed_local() {
    // Regression test: when Pass 3.5 swaps RA spills ahead of local LIR slots (`[out_size..)`),
    // an indexed local-slot access folded with a negative constant offset (e.g. `a[i - 1]` ->
    // `[MEM_RSP + idx*8 + (slot_off - 8)]`, where `disp < out_size`) MUST still be shifted by
    // `sp_al`, while outgoing call args (`MEM_OUT`) MUST remain unshifted at `[0..out_size)`.
    let mut mf = m::MirFn::new();
    mf.spill_base = 0x100; // out_size = 0x50, local slots = [0x50..0x100)
    mf.slot_off.push(0);
    mf.slot_off.push(8);
    mf.nvregs = m::VREG_BASE;

    let b0_lo = mf.insts.len() as u32;
    // Hot spill store + reload of slot 0 (at spill_base=0x100 >= 128, moves to 0x50 < 128 -> disp8_gain > 0).
    let mut sst = m::minit(m::MI_SPILL_ST, 8);
    sst.src0 = x::RDI;
    sst.disp = 0;
    mf.insts.push(sst);
    // Outgoing stack arg at [MEM_OUT + 0x48] (< out_size = 0x50): must NOT shift!
    let mut ost = m::minit(m::MI_STORE, 8);
    ost.src0 = x::RSI;
    ost.base = m::MEM_OUT;
    ost.disp = 0x48;
    mf.insts.push(ost);
    // Call clobbers RDI so slot 0 stays live across the call and Pass 3.5 swaps spills below slots.
    mf.calls.push(
        m::MirCall {
            sym: 0,
            ext_kind: 0,
            is_indirect: false,
            is_tail: false,
            is_noret: false,
            has_al: false,
            al_count: 0,
            arg_mask: 1u64 << x::RDI as u64,
            ret_mask: 1u64 << x::RAX as u64,
            clob_mask: 1u64 << x::RDI as u64 | 1u64 << x::RSI as u64 | 1u64 << x::RCX as u64,
        },
    );
    let mut call = m::minit(m::MI_CALL, 8);
    call.imm_idx = 0;
    mf.insts.push(call);
    // Indexed local-slot load at [MEM_RSP + r8*8 + 0x48] (slot_off=0x50, offset=-8 -> disp=0x48 < out_size!): MUST shift!
    let mut lld = m::minit(m::MI_LOAD, 8);
    lld.dst = x::RAX;
    lld.base = m::MEM_RSP;
    lld.idx = x::R8;
    lld.scale = 3;
    lld.disp = 0x48;
    mf.insts.push(lld);
    let mut sld = m::minit(m::MI_SPILL_LD, 8);
    sld.dst = x::RCX;
    sld.disp = 0;
    mf.insts.push(sld);
    let mut add = m::minit(m::MI_ALU_RR, 8);
    add.sub = x::ADD as u8;
    add.dst = x::RAX;
    add.src0 = x::RAX;
    add.src1 = x::RCX;
    add.fl |= m::MIF_TIED | m::MIF_WFLAGS;
    mf.insts.push(add);
    mf.insts.push(m::minit(m::MI_RET, 8));
    let b0_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock {
            lo: b0_lo,
            hi: b0_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 0,
            freq: 1000,
            loop_depth: 1,
            flags: 0,
        },
    );

    mf.ret_mask = 1u64 << x::RAX as u64;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: false,
        cpu: Package::new(8).cpu,
        fb: x::IN,
        max_align: 16,
        out_size: 0x50,
        tail_ok: false,
        opt_tail: true,
        verify: true,
    };
    emit::post_ra_opt(&mut mf, &cfg);
    assert(mf.spill_base == 0x50, "Pass 3.5 must swap spills below local slots (spill_base = out_size)");
    assert(mf.frame_bytes == 0x110, "frame_bytes must grow by sp_al (0x10)");
    let mut checked_out = false;
    let mut checked_loc = false;
    for i in mf.blocks[0].lo as usize..mf.blocks[0].hi as usize {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if ins.op == m::MI_STORE && ins.base == m::MEM_OUT {
            assert(ins.disp == 0x48, "outgoing call arg MEM_OUT must remain unshifted at 0x48");
            checked_out = true;
        }
        if ins.op == m::MI_LOAD && ins.base == m::MEM_RSP {
            assert(
                ins.disp == 0x58,
                "indexed local slot MEM_RSP (disp=0x48 < out_size) must shift by sp_al (+0x10 -> 0x58)",
            );
            checked_loc = true;
        }
    }
    assert(checked_out && checked_loc, "both MEM_OUT and indexed MEM_RSP instructions must be present");
}

@test
fn post_ra_opt_pass29_does_not_rewrite_past_simd_write() {
    let mut mf = m::MirFn::new();
    let b0_lo = mf.insts.len() as u32;
    let imm16 = mf.push_imm(16);
    let mut mov16 = m::minit(m::MI_MOVI, 4);
    mov16.dst = x::RCX;
    mov16.imm_idx = imm16;
    mf.insts.push(mov16);
    let mut cp = m::minit(m::MI_COPY, 4);
    cp.dst = x::RBX;
    cp.src0 = x::RCX;
    mf.insts.push(cp);
    // `MI_SIMD` overwrites GP `RCX` (e.g. `vmovmskpd %ymm0, %ecx`): Pass 2.9 must not scan past it
    // and rewrite the trailing `MI_MOVZX RCX, RCX` to read `RBX`.
    let simd_idx = mf.simds.len() as u32;
    mf.simds.push(
        m::MirSimd {
            kind: m::MS_VOP_MASK,
            ty: 0,
            src_ty: 0,
            src_ty2: 0,
            aux: 0,
            clob: 0,
            imm0: 0,
            imm1: 0,
            w_lo: 0,
            w_len: 0,
        },
    );
    let mut mask = m::minit(m::MI_SIMD, 4);
    mask.dst = x::RCX;
    mask.src0 = 16;
    mask.src1 = 17;
    mask.imm_idx = simd_idx;
    mf.insts.push(mask);
    let mut zext = m::minit(m::MI_MOVZX, 8);
    zext.sub = 1;
    zext.dst = x::RCX;
    zext.src0 = x::RCX;
    mf.insts.push(zext);
    let mut add = m::minit(m::MI_ALU_RR, 8);
    add.sub = x::ADD as u8;
    add.dst = x::RAX;
    add.src0 = x::RAX;
    add.src1 = x::RCX;
    add.fl |= m::MIF_TIED | m::MIF_WFLAGS;
    mf.insts.push(add);
    let mut add2 = m::minit(m::MI_ALU_RR, 8);
    add2.sub = x::ADD as u8;
    add2.dst = x::RAX;
    add2.src0 = x::RAX;
    add2.src1 = x::RBX;
    add2.fl |= m::MIF_TIED | m::MIF_WFLAGS;
    mf.insts.push(add2);
    mf.insts.push(m::minit(m::MI_RET, 8));
    let b0_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock {
            lo: b0_lo,
            hi: b0_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 0,
            freq: 1000,
            loop_depth: 0,
            flags: 0,
        },
    );
    mf.ret_mask = 1u64 << x::RAX as u64;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: true,
        cpu: Package::new(8).cpu,
        fb: x::IN,
        max_align: 16,
        out_size: 0,
        tail_ok: false,
        opt_tail: true,
        verify: true,
    };
    emit::post_ra_opt(&mut mf, &cfg);
    let mut found_zext = false;
    for i in mf.blocks[0].lo as usize..mf.blocks[0].hi as usize {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if ins.op == m::MI_MOVZX {
            assert(ins.src0 == x::RCX, "MI_MOVZX after MI_SIMD must still read RCX, not RBX");
            found_zext = true;
        }
    }
    assert(found_zext, "MI_MOVZX after MI_SIMD must survive post_ra_opt");
}

// Regression test: `post_ra_opt` Pass 3 backward copy-destination retargeting must not rewrite an
// early-clobber / scratch-clobbering `BIT_POPCNT` destination into its scratch clobbers (`R10`,
// `R11`) or its read operand (`src0`), while still retargeting into a non-clobbered register.
@test
fn post_ra_opt_popcnt_early_clob_does_not_retarget_into_scratch() {
    let mut cpu = Package::new(8).cpu;
    cpu.vector = 16;
    cpu.popcnt = false;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: false,
        cpu: cpu,
        fb: x::IN,
        max_align: 16,
        out_size: 0,
        tail_ok: false,
        opt_tail: false,
        verify: false,
    };

    // Case 1 & 2: `popcnt rdx, rdi` followed by `copy r10, rdx` (and `copy r11, rdx`) must keep
    // `popcnt.dst == rdx` and keep the copy alive.
    for target_reg in [x::R10 as u32, x::R11 as u32, x::RDI as u32] {
        let mut mf = m::MirFn::new();
        let mut p = m::minit(m::MI_BIT, 8);
        p.sub = m::BIT_POPCNT;
        p.dst = x::RDX;
        p.src0 = x::RDI;
        p.fl |= m::MIF_EARLY_CLOB | m::MIF_WFLAGS;
        mf.insts.push(p);

        let mut cp = m::minit(m::MI_COPY, 8);
        cp.dst = target_reg;
        cp.src0 = x::RDX;
        mf.insts.push(cp);

        mf.insts.push(m::minit(m::MI_RET, 8));
        mf.blocks.push(
            m::MBlock {
                lo: 0,
                hi: mf.insts.len() as u32,
                succ0: m::NONE_BLK,
                succ1: m::NONE_BLK,
                lir_blk: 0,
                freq: 1,
                loop_depth: 0,
                flags: 0,
            },
        );
        mf.ret_mask = 1u64 << target_reg as u64;

        emit::post_ra_opt(&mut mf, &cfg);
        assert_eq(mf.insts[0].dst, x::RDX as u32);
        assert((mf.insts[1].fl & m::MIF_DEAD) == 0, "copy into scratch/src must not be deleted");
    }

    // Case 3: `popcnt rdx, rdi; copy rcx, rdx; ret` (rcx live out) safely retargets into `rcx`.
    {
        let mut mf = m::MirFn::new();
        let mut p = m::minit(m::MI_BIT, 8);
        p.sub = m::BIT_POPCNT;
        p.dst = x::RDX;
        p.src0 = x::RDI;
        p.fl |= m::MIF_EARLY_CLOB | m::MIF_WFLAGS;
        mf.insts.push(p);

        let mut cp = m::minit(m::MI_COPY, 8);
        cp.dst = x::RCX;
        cp.src0 = x::RDX;
        mf.insts.push(cp);

        mf.insts.push(m::minit(m::MI_RET, 8));
        mf.blocks.push(
            m::MBlock {
                lo: 0,
                hi: mf.insts.len() as u32,
                succ0: m::NONE_BLK,
                succ1: m::NONE_BLK,
                lir_blk: 0,
                freq: 1,
                loop_depth: 0,
                flags: 0,
            },
        );
        mf.ret_mask = 1u64 << x::RCX as u64;

        emit::post_ra_opt(&mut mf, &cfg);
        assert_eq(mf.insts[0].dst, x::RCX as u32);
        assert((mf.insts[1].fl & m::MIF_DEAD) != 0, "copy into safe reg should be retargeted");
    }
}

// Regression test: `post_ra_opt` Pass 1c forward copy propagation must not substitute a scratch
// clobber register (`R10`/`R11` for `CVT_UI2F` u64->f64, `SV0` for `CVT_F2UI` f64->u64) into `src0`.
@test
fn post_ra_opt_pass1c_respects_fp_cvt_scratch_clobbers() {
    let mut cpu = Package::new(8).cpu;
    cpu.vector = 16;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: false,
        cpu: cpu,
        fb: x::IN,
        max_align: 16,
        out_size: 0,
        tail_ok: false,
        opt_tail: false,
        verify: false,
    };

    // `copy rax, r10; cvt_ui2f xmm0, rax (scale=8)` must NOT propagate `r10` into `cvt.src0`.
    let mut mf = m::MirFn::new();
    let mut cp = m::minit(m::MI_COPY, 8);
    cp.dst = x::RAX;
    cp.src0 = x::R10;
    mf.insts.push(cp);

    let mut cvt = m::minit(m::MI_FP_CVT, 8);
    cvt.sub = m::CVT_UI2F;
    cvt.scale = 8;
    cvt.dst = m::FP_BASE;
    cvt.src0 = x::RAX;
    cvt.fl |= m::MIF_FP | m::MIF_WFLAGS;
    mf.insts.push(cvt);

    mf.insts.push(m::minit(m::MI_RET, 8));
    mf.blocks.push(
        m::MBlock {
            lo: 0,
            hi: mf.insts.len() as u32,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 0,
            freq: 1,
            loop_depth: 0,
            flags: 0,
        },
    );
    mf.ret_mask = 1u64 << m::FP_BASE as u64;

    emit::post_ra_opt(&mut mf, &cfg);
    assert_eq(mf.insts[1].src0, x::RAX as u32);
}

@test
fn x64mir_post_ra_opt_diamond_cse_64bit_movi_and_symaddr() {
    // Diamond CFG: b0 materializes 64-bit imm in RAX and symbol addr in RCX, branches to b1/b2
    // (neither clobbers RAX/RCX), merges at b3 which re-materializes the exact same 64-bit imm
    // into RAX (becomes dead) and same symbol addr into RDX (becomes 3-byte `MI_COPY RDX, RCX`).
    let mut mf = m::MirFn::new();
    let imm_big: i64 = 0x123456789ABCDEF0;
    let imm_i = mf.imm_pool.len() as u32;
    mf.imm_pool.push(imm_big);
    let sym_i = mf.syms.len() as u32;
    mf.syms.push(m::MirSym { lir_sym: 7, addend: 16, is_got: false });

    // b0: movabs rax, imm_big; lea rcx, [rip + sym7 + 16]; test rdi, rdi; jz b2
    let b0_lo = mf.insts.len() as u32;
    let mut i0 = m::minit(m::MI_MOVI, 8);
    i0.dst = x::RAX;
    i0.imm_idx = imm_i;
    mf.insts.push(i0);
    let mut i1 = m::minit(m::MI_SYMADDR, 8);
    i1.dst = x::RCX;
    i1.sub = 0;
    i1.disp = sym_i as i32;
    mf.insts.push(i1);
    let mut i2 = m::minit(m::MI_TEST_RR, 8);
    i2.src0 = x::RDI;
    i2.src1 = x::RDI;
    mf.insts.push(i2);
    let mut i3 = m::minit(m::MI_JCC, 0);
    i3.sub = x::CC_E as u8;
    i3.disp = 2;
    mf.insts.push(i3);
    let b0_hi = mf.insts.len() as u32;

    // b1: add rdi, 1; jmp b3
    let b1_lo = mf.insts.len() as u32;
    let mut i4 = m::minit(m::MI_ALU_RI, 8);
    i4.sub = x::ADD as u8;
    i4.dst = x::RDI;
    i4.src0 = x::RDI;
    i4.disp = 1;
    mf.insts.push(i4);
    let mut i5 = m::minit(m::MI_JMP, 0);
    i5.disp = 3;
    mf.insts.push(i5);
    let b1_hi = mf.insts.len() as u32;

    // b2: add rdi, 2; jmp b3
    let b2_lo = mf.insts.len() as u32;
    let mut i6 = m::minit(m::MI_ALU_RI, 8);
    i6.sub = x::ADD as u8;
    i6.dst = x::RDI;
    i6.src0 = x::RDI;
    i6.disp = 2;
    mf.insts.push(i6);
    let mut i7 = m::minit(m::MI_JMP, 0);
    i7.disp = 3;
    mf.insts.push(i7);
    let b2_hi = mf.insts.len() as u32;

    // b3: duplicate movabs rax, imm_big (must die); duplicate symaddr rdx (must become copy rdx, rcx);
    // add rax, rdx; ret
    let b3_lo = mf.insts.len() as u32;
    let dup_movi = mf.insts.len();
    let mut i8 = m::minit(m::MI_MOVI, 8);
    i8.dst = x::RAX;
    i8.imm_idx = imm_i;
    mf.insts.push(i8);
    let dup_sym = mf.insts.len();
    let mut i9 = m::minit(m::MI_SYMADDR, 8);
    i9.dst = x::RDX;
    i9.sub = 0;
    i9.disp = sym_i as i32;
    mf.insts.push(i9);
    let mut i10 = m::minit(m::MI_ALU_RR, 8);
    i10.sub = x::ADD as u8;
    i10.dst = x::RAX;
    i10.src0 = x::RAX;
    i10.src1 = x::RDX;
    mf.insts.push(i10);
    let i11 = m::minit(m::MI_RET, 8);
    mf.insts.push(i11);
    let b3_hi = mf.insts.len() as u32;

    mf.blocks.push(m::MBlock { lo: b0_lo, hi: b0_hi, succ0: 1, succ1: 2, lir_blk: 0, freq: 1, loop_depth: 0, flags: 0 });
    mf.blocks.push(
        m::MBlock { lo: b1_lo, hi: b1_hi, succ0: 3, succ1: m::NONE_BLK, lir_blk: 1, freq: 1, loop_depth: 0, flags: 0 },
    );
    mf.blocks.push(
        m::MBlock { lo: b2_lo, hi: b2_hi, succ0: 3, succ1: m::NONE_BLK, lir_blk: 2, freq: 1, loop_depth: 0, flags: 0 },
    );
    mf.blocks.push(
        m::MBlock {
            lo: b3_lo,
            hi: b3_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 3,
            freq: 1,
            loop_depth: 0,
            flags: 0,
        },
    );
    mf.ret_mask = 1u64 << x::RAX as u64;

    let mut cpu = Package::new(8).cpu;
    cpu.vector = 16;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: false,
        cpu: cpu,
        fb: x::IN,
        max_align: 16,
        out_size: 0,
        tail_ok: false,
        opt_tail: false,
        verify: false,
    };
    emit::post_ra_opt(&mut mf, &cfg);

    assert((mf.insts[dup_movi].fl & m::MIF_DEAD) != 0, "duplicate 64-bit MI_MOVI across diamond merge must be deleted");
    assert_eq(mf.insts[dup_sym].op, m::MI_COPY);
    assert_eq(mf.insts[dup_sym].dst, x::RDX as u32);
    assert_eq(mf.insts[dup_sym].src0, x::RCX as u32);
}

// Verify scalar FP spill slots stay 8 bytes (never padded to 16-byte XMM slots) and
// `pre_ra_copy_prop` folds `MI_MOVZX`/`MI_MOVSX` of single-def `MI_MOVI` into direct `MI_MOVI`.
@test
fn mir_scalar_fp_spill_8b_and_movzx_movsx_const_fold() {
    let mut mf = m::MirFn::new();
    let v_src = mf.new_vreg(false);
    let v_neg = mf.new_vreg(false);
    let v_fp = mf.new_vreg(true);

    let b0_lo = mf.insts.len() as u32;
    let mut i0 = m::minit(m::MI_MOVI, 4);
    i0.dst = v_src;
    i0.imm_idx = mf.push_imm(0x120);
    i0.disp = 0x120;
    mf.insts.push(i0);

    let mut i1 = m::minit(m::MI_MOVI, 4);
    i1.dst = v_neg;
    i1.imm_idx = mf.push_imm(0xFF);
    i1.disp = 0xFF;
    mf.insts.push(i1);

    let zx_idx = mf.insts.len();
    let mut i2 = m::minit(m::MI_MOVZX, 4);
    i2.sub = 1;
    i2.dst = x::RSI;
    i2.src0 = v_src;
    mf.insts.push(i2);

    let sx32_idx = mf.insts.len();
    let mut i3 = m::minit(m::MI_MOVSX, 4);
    i3.sub = 1;
    i3.dst = x::RDX;
    i3.src0 = v_neg;
    mf.insts.push(i3);

    let sx64_idx = mf.insts.len();
    let mut i4 = m::minit(m::MI_MOVSX, 8);
    i4.sub = 1;
    i4.dst = x::RCX;
    i4.src0 = v_neg;
    mf.insts.push(i4);

    let mut i5 = m::minit(m::MI_COPY, 8);
    i5.dst = v_fp;
    i5.src0 = m::FP_BASE;
    i5.fl |= m::MIF_FP;
    mf.insts.push(i5);

    let ci = mf.calls.len() as u32;
    mf.calls.push(
        m::MirCall {
            sym: 0,
            ext_kind: 0,
            is_indirect: false,
            is_tail: false,
            is_noret: false,
            has_al: false,
            al_count: 0,
            arg_mask: 1u64 << x::RSI as u64 | 1u64 << x::RDX as u64 | 1u64 << x::RCX as u64,
            ret_mask: 0,
            clob_mask: 0xFFFF_0000u64,
        },
    );
    let mut i6 = m::minit(m::MI_CALL, 0);
    i6.imm_idx = ci;
    i6.fl |= m::MIF_WFLAGS;
    mf.insts.push(i6);

    let mut i7 = m::minit(m::MI_COPY, 8);
    i7.dst = m::FP_BASE;
    i7.src0 = v_fp;
    i7.fl |= m::MIF_FP;
    mf.insts.push(i7);

    let i8 = m::minit(m::MI_RET, 8);
    mf.insts.push(i8);
    let b0_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock {
            lo: b0_lo,
            hi: b0_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 0,
            freq: 1,
            loop_depth: 0,
            flags: 0,
        },
    );
    mf.ret_mask = 1u64 << m::FP_BASE as u64;

    let mut cpu = Package::new(8).cpu;
    cpu.vector = 16;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: false,
        cpu: cpu,
        fb: x::IN,
        max_align: 16,
        out_size: 0,
        tail_ok: false,
        opt_tail: false,
        verify: true,
    };
    isel::pre_ra_opt(&mut mf, &cfg);
    assert_eq(mf.insts[zx_idx].op, m::MI_MOVI);
    assert_eq(mf.imm_pool[mf.insts[zx_idx].imm_idx as usize], 0x20i64);
    assert_eq(mf.insts[sx32_idx].op, m::MI_MOVI);
    assert_eq(mf.imm_pool[mf.insts[sx32_idx].imm_idx as usize] as u64, 0xFFFFFFFFu64);
    assert_eq(mf.insts[sx64_idx].op, m::MI_MOVI);
    assert_eq(mf.imm_pool[mf.insts[sx64_idx].imm_idx as usize], -1i64);

    let mut ra_fn = gra::RaFunc::new();
    let mut ra_res = gra::RaResult::new();
    isel::build_ra_func(&mf, &mut ra_fn);
    let ra_cfg = m::build_ra_config(&mf, &cfg);
    assert(gra::solve(&mut ra_fn, &ra_cfg, &mut ra_res), "greedy_ra::solve succeeded");
    assert(gra::verify(&ra_fn, &ra_res, &ra_cfg), "greedy_ra::verify succeeded");
    assert_eq(ra_res.num_slots, 1u32);
    assert_eq(ra_res.slot_size[0], 8u8);
}

// Pure scalar branch edge copies to a strictly-forward non-rare, non-loop block hoist before
// `emit_cond` even when the other edge also has copies, avoiding a split edge trampoline block.
@test
fn test_branch_edge_copy_hoisting_x64() {
    let src = M"(lir ptr 8
sym @sink fn global
sym @guard_both_copies fn global
fn @guard_both_copies
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 0
  v3 = icmp.slt v0, v1
  br v3, b2(v2), b1(v1, v2)
b1(v4: i64, v5: i64):
  v6 = call.i64 @sink(v4, v5) : (i64, i64) -> i64
  jmp b2(v6)
b2(v7: i64):
  ret v7
)";
    let mut err = String::new();
    let pk_opt = lparse::parse(src, &mut err);
    assert(pk_opt.is_some(), err.as_str());
    let pk = pk_opt.unwrap();
    let sym = pk.find_symbol("guard_both_copies");
    // 3 LIR blocks + at most 1 edge block (for the fallthrough `b1` copies); the hoisted `b2`
    // edge must NOT allocate a 5th block.
    let cf_sysv = compile_fn_mir(&pk, sym, false);
    assert(cf_sysv.mf.blocks.len() <= 4, format("got {} blocks", cf_sysv.mf.blocks.len()).as_str());
    let cf_win = compile_fn_mir(&pk, sym, true);
    assert(cf_win.mf.blocks.len() <= 4, format("got {} blocks", cf_win.mf.blocks.len()).as_str());
}

// Scalar `copysign` lowers to `FP_ANDNPS`/`FP_ANDPS`/`FP_ORPS` (3-operand VEX/EVEX under AVX,
// 2-operand `MIF_TIED` under SSE). Both `apply_ra` (including `dst == src1` on `FP_ANDNPS` under
// AVX) and `pre_ra_two_addr` (non-commutative `FP_ANDNPS` under SSE) must succeed and decode.
@test
fn test_x64_copysign_avx_and_sse_apply_ra() {
    let src = M"(lir ptr 8
sym @cs_f32 fn global
sym @cs_f64 fn global
fn @cs_f32
  sig (f32, f32, f32, f32) -> f32
b0(v0: f32, v1: f32, v2: f32, v3: f32):
  v4 = fadd.f32 v0, v2
  v5 = fsub.f32 v1, v3
  v6 = bitcast.i32 v4
  v7 = iconst.i32 2147483647
  v8 = and.i32 v6, v7
  v9 = bitcast.i32 v5
  v10 = iconst.i32 -2147483648
  v11 = and.i32 v9, v10
  v12 = or.i32 v8, v11
  v13 = bitcast.f32 v12
  v14 = bitcast.i32 v2
  v15 = and.i32 v14, v7
  v16 = bitcast.i32 v0
  v17 = and.i32 v16, v10
  v18 = or.i32 v15, v17
  v19 = bitcast.f32 v18
  v20 = fadd.f32 v13, v19
  v21 = fadd.f32 v20, v5
  ret v21
fn @cs_f64
  sig (f64, f64, f64, f64) -> f64
b0(v0: f64, v1: f64, v2: f64, v3: f64):
  v4 = fadd.f64 v0, v2
  v5 = fsub.f64 v1, v3
  v6 = bitcast.i64 v4
  v7 = iconst.i64 9223372036854775807
  v8 = and.i64 v6, v7
  v9 = bitcast.i64 v5
  v10 = iconst.i64 -9223372036854775808
  v11 = and.i64 v9, v10
  v12 = or.i64 v8, v11
  v13 = bitcast.f64 v12
  v14 = bitcast.i64 v2
  v15 = and.i64 v14, v7
  v16 = bitcast.i64 v0
  v17 = and.i64 v16, v10
  v18 = or.i64 v15, v17
  v19 = bitcast.f64 v18
  v20 = fadd.f64 v13, v19
  v21 = fadd.f64 v20, v5
  ret v21
)";
    let mut err = String::new();
    let pk_opt = lparse::parse(src, &mut err);
    assert(pk_opt.is_some(), err.as_str());
    let mut pk = pk_opt.unwrap();
    let s32 = pk.find_symbol("cs_f32");
    let s64 = pk.find_symbol("cs_f64");
    for vec_w in [16u8, 32u8, 64u8] {
        pk.cpu.vector = vec_w;
        for win in [false, true] {
            if vec_w == 64 && win {
                // Win64 with AVX-512 allocates caller-saved `xmm16..31` EVEX registers (which
                // `x64asm::disassemble` does not decode); run the full MIR + RA + verify + emit pipeline.
                for sym in [s32, s64] {
                    let mut obj = ob::Obj::new();
                    let mut cr = place::Core::new(&pk, &mut obj, 48);
                    let b = &pk.bodies[pk.syms[sym as usize].def as usize];
                    cr.bp = b;
                    classify_sig(true, false, false, b, b.sig, cr.ptr, cr.vregs, &mut cr.self_lay);
                    cr.lv.fold_max = 8;
                    cr.lv.three = true;
                    cr.lv.two = true;
                    cr.lv.ret_regs = 32;
                    cr.lv.run(b);
                    let cfg = m::MirCfg {
                        sym: sym,
                        win: true,
                        sc_self: false,
                        sc_wide_self: false,
                        pm: false,
                        omit_fp: true,
                        avx: true,
                        cpu: pk.cpu,
                        fb: x::IN,
                        max_align: 16,
                        out_size: 0,
                        tail_ok: false,
                        opt_tail: true,
                        verify: true,
                    };
                    let mut mf = m::MirFn::new();
                    let mut ra_fn = gra::RaFunc::new();
                    let mut ra_res = gra::RaResult::new();
                    assert(isel::lower(&mut cr, &cfg, &mut mf), "avx512 win64 copysign lower failed");
                    isel::pre_ra_opt(&mut mf, &cfg);
                    isel::build_ra_func(&mf, &mut ra_fn);
                    let ra_cfg = m::build_ra_config(&mf, &cfg);
                    assert(gra::solve(&mut ra_fn, &ra_cfg, &mut ra_res), "avx512 win64 copysign solve failed");
                    assert(gra::verify(&ra_fn, &ra_res, &ra_cfg), "avx512 win64 copysign verify failed");
                    assert(emit::apply_ra(&mut mf, &ra_res, &cfg), "avx512 win64 copysign apply_ra failed");
                    emit::post_ra_opt(&mut mf, &cfg);
                    let mut code = x::Code::new();
                    let mut calls = Vector::<ob::OCall>::new();
                    let mut jt = Vector::<(u32, u32, u32, u32)>::new();
                    let mut cjt = Vector::<(u32, u32, u32, u32, u32, u32)>::new();
                    let mut mem_stubs: [u32; 5] = [0; 5];
                    let mut noret_rels = Vector::<u32>::new();
                    let mut out = m::MirOut {
                        called: false,
                        has_ind_call: false,
                        uses_ymm: false,
                        warm_fall: false,
                        stop: NONE,
                        used_csr: 0,
                        warm_csr: 0,
                        spill_top: 0,
                        frame_bytes: 0,
                    };
                    assert(
                        emit::emit(
                            &mf,
                            &mut cr,
                            &mut code,
                            &mut calls,
                            &mut jt,
                            &mut cjt,
                            &mut mem_stubs,
                            &mut noret_rels,
                            &cfg,
                            &mut out,
                        ),
                        "avx512 win64 copysign emit failed",
                    );
                    assert(code.b.len() > 0, "avx512 win64 copysign code empty");
                }
                continue;
            }
            let cf32 = compile_fn_mir(&pk, s32, win);
            let cf64 = compile_fn_mir(&pk, s64, win);
            // Verify `try_lower_copysign` actually fired (`FP_ANDNPS` present).
            let mut saw_andnps = false;
            for k in 0..cf32.mf.insts.len() {
                let ins = cf32.mf.insts[k];
                if (ins.fl & m::MIF_DEAD) == 0 && ins.op == m::MI_FP_ALU_RR && ins.sub == m::FP_ANDNPS {
                    saw_andnps = true;
                }
            }
            assert(saw_andnps, "expected FP_ANDNPS in cs_f32 MIR");
            let mut saw_andnps64 = false;
            for k in 0..cf64.mf.insts.len() {
                let ins = cf64.mf.insts[k];
                if (ins.fl & m::MIF_DEAD) == 0 && ins.op == m::MI_FP_ALU_RR && ins.sub == m::FP_ANDNPS {
                    saw_andnps64 = true;
                }
            }
            assert(saw_andnps64, "expected FP_ANDNPS in cs_f64 MIR");
        }
    }
    // Also verify exact semantic equivalence against LIR eval on SSE2 (`Sim` oracle).
    let _ = check_mir_both_abis(
        src,
        "cs_f32",
        [
            fl::f32_bits(-3.5f32) as u64,
            fl::f32_bits(1.25f32) as u64,
            fl::f32_bits(2.0f32) as u64,
            fl::f32_bits(4.5f32) as u64,
        ],
    );
    let _ = check_mir_both_abis(
        src,
        "cs_f64",
        [fl::f64_bits(-3.5f64), fl::f64_bits(1.25f64), fl::f64_bits(2.0f64), fl::f64_bits(4.5f64)],
    );
}
