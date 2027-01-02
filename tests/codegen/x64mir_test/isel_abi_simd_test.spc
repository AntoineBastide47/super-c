// x86-64 MIR instruction selection, ABI/calling-convention, aggregate/SROA, scalar FP,
// and SSE2/AVX2/AVX-512 SIMD lowering tests.
import tests::codegen::x64mir_test::helpers as *;
import lir::ir as *;
import lir::eval as lev;
import codegen::place as place;
import codegen::obj as ob;
import target::x64 as x;
import target::x64asm as xa;
import target::x64mir as m;
import target::x64mir_emit as emit;
import target::x64gen as x64gen;
import target::win64 as w64;
import std::float as fl;

@test
fn mir_basic_int_alu_and_bitwise() {
    let src = M"(lir ptr 8
sym @alu_mix fn global
fn @alu_mix
  sig (i64, i64, i32) -> i64
b0(v0: i64, v1: i64, v2: i32):
  v3 = add.i64 v0, v1
  v4 = sub.i64 v0, v1
  v5 = and.i64 v3, v4
  v6 = or.i64 v3, v1
  v7 = xor.i64 v5, v6
  v8 = neg.i64 v4
  v9 = not.i64 v7
  v10 = add.i64 v8, v9
  v11 = neg.i32 v2
  v12 = not.i32 v11
  v13 = iconst.i32 74565
  v14 = xor.i32 v12, v13
  v15 = zext.i64 v14
  v16 = add.i64 v10, v15
  ret v16
)";
    let _ = check_mir_both_abis(src, "alu_mix", [123456789u64, 987654321u64, 0x7FFF_FFFFu64]);
    let _ = check_mir_vs_eval(src, "alu_mix", [0u64, 0xFFFF_FFFF_FFFF_FFFFu64, 0x8000_0000u64], false);
    let _ = check_mir_vs_eval(src, "alu_mix", [0u64, 0xFFFF_FFFF_FFFF_FFFFu64, 0x8000_0000u64], true);
}

@test
fn mir_shifts_const_and_variable_cl() {
    let src = M"(lir ptr 8
sym @shift_test fn global
fn @shift_test
  sig (i64, i64, i32, i32) -> i64
b0(v0: i64, v1: i64, v2: i32, v3: i32):
  v4 = iconst.i64 5
  v5 = shl.i64 v0, v4
  v6 = lshr.i64 v0, v1
  v7 = ashr.i64 v0, v1
  v8 = shl.i64 v5, v1
  v9 = xor.i64 v6, v7
  v10 = add.i64 v8, v9
  v11 = iconst.i32 3
  v12 = shl.i32 v2, v11
  v13 = ashr.i32 v2, v3
  v14 = lshr.i32 v12, v3
  v15 = xor.i32 v13, v14
  v16 = sext.i64 v15
  v17 = add.i64 v10, v16
  ret v17
)";
    let _ = check_mir_both_abis(src, "shift_test", [0x8123_4567_89AB_CDEFu64, 7u64, 0xFEDC_BA98u64, 5u64]);
    let _ = check_mir_vs_eval(src, "shift_test", [0xF000_0000_0000_0001u64, 0u64, 0x8000_0001u64, 31u64], false);
    let _ = check_mir_vs_eval(src, "shift_test", [0xF000_0000_0000_0001u64, 0u64, 0x8000_0001u64, 31u64], true);
}

@test
fn mir_imul_sdiv_udiv_srem_urem() {
    let src = M"(lir ptr 8
sym @mul_div_test fn global
fn @mul_div_test
  sig (i64, i64, i32, i32) -> i64
b0(v0: i64, v1: i64, v2: i32, v3: i32):
  v4 = mul.i64 v0, v1
  v5 = iconst.i64 13
  v6 = mul.i64 v4, v5
  v7 = sdiv.i64 v0, v1
  v8 = srem.i64 v0, v1
  v9 = udiv.i64 v0, v1
  v10 = urem.i64 v0, v1
  v11 = add.i64 v6, v7
  v12 = add.i64 v11, v8
  v13 = xor.i64 v9, v10
  v14 = add.i64 v12, v13
  v15 = sdiv.i32 v2, v3
  v16 = srem.i32 v2, v3
  v17 = udiv.i32 v2, v3
  v18 = urem.i32 v2, v3
  v19 = add.i32 v15, v16
  v20 = xor.i32 v17, v18
  v21 = add.i32 v19, v20
  v22 = sext.i64 v21
  v23 = add.i64 v14, v22
  ret v23
)";
    let _ = check_mir_both_abis(src, "mul_div_test", [(-1000003i64) as u64, 97u64, ((-50000i32) as u32) as u64, 13u64]);
    let _ = check_mir_vs_eval(
        src,
        "mul_div_test",
        [999999999u64, (-37i64) as u64, 123456u64, ((-7i32) as u32) as u64],
        false,
    );
    let _ = check_mir_vs_eval(
        src,
        "mul_div_test",
        [999999999u64, (-37i64) as u64, 123456u64, ((-7i32) as u32) as u64],
        true,
    );
}

@test
fn mir_sext_zext_trunc_and_narrow_loads() {
    let src = M"(lir ptr 8
sym @ext_narrow fn global
fn @ext_narrow
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = load.i8 v1 align 0
  v3 = sext.i64 v2
  v4 = zext.i64 v2
  v5 = load.i16 v1 +2 align 1
  v6 = sext.i64 v5
  v7 = zext.i64 v5
  v8 = load.i32 v1 +4 align 2
  v9 = sext.i64 v8
  v10 = zext.i64 v8
  v11 = trunc.i16 v0
  v12 = trunc.i8 v11
  v13 = sext.i32 v12
  v14 = zext.i64 v13
  v15 = add.i64 v3, v4
  v16 = add.i64 v6, v7
  v17 = add.i64 v9, v10
  v18 = add.i64 v15, v16
  v19 = add.i64 v18, v17
  v20 = xor.i64 v19, v14
  ret v20
)";
    let _ = check_mir_both_abis(src, "ext_narrow", [0x8192_A3B4_C5D6_E7F8u64]);
    let _ = check_mir_vs_eval(src, "ext_narrow", [0x0102_8003_7FFF_007Fu64], false);
    let _ = check_mir_vs_eval(src, "ext_narrow", [0x0102_8003_7FFF_007Fu64], true);
}

@test
fn mir_bitops_clz_ctz_popcnt_bswap() {
    let src = M"(lir ptr 8
sym @bitops_fn fn global
fn @bitops_fn
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = clz.i64 v0
  v3 = ctz.i64 v0
  v4 = popcnt.i64 v0
  v5 = bswap.i64 v0
  v6 = clz.i32 v1
  v7 = ctz.i32 v1
  v8 = popcnt.i32 v1
  v9 = bswap.i32 v1
  v10 = zext.i64 v6
  v11 = zext.i64 v7
  v12 = zext.i64 v8
  v13 = zext.i64 v9
  v14 = add.i64 v2, v3
  v15 = add.i64 v14, v4
  v16 = xor.i64 v15, v5
  v17 = add.i64 v10, v11
  v18 = add.i64 v17, v12
  v19 = xor.i64 v18, v13
  v20 = add.i64 v16, v19
  ret v20
)";
    let _ = check_mir_both_abis(src, "bitops_fn", [0x0012_3456_789A_BC00u64, 0x00F0_0A00u64]);
    let _ = check_mir_vs_eval(src, "bitops_fn", [0u64, 0u64], false);
    let _ = check_mir_vs_eval(src, "bitops_fn", [0u64, 0u64], true);
    let _ = check_mir_vs_eval(src, "bitops_fn", [0x8000_0000_0000_0001u64, 0x8000_0001u64], false);
    let _ = check_mir_vs_eval(src, "bitops_fn", [0x8000_0000_0000_0001u64, 0x8000_0001u64], true);
}

@test
fn mir_multi_arg_calls_6_to_10_args_and_win64_shadow() {
    // 10-arg callee exercises SysV 6 reg + 4 stack args AND Win64 4 reg + 32B shadow + 6 stack args.
    let src = M"(lir ptr 8
sym @sum10 fn local
sym @driver fn global
fn @sum10
  sig (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = iconst.i64 2
  v11 = iconst.i64 3
  v12 = mul.i64 v1, v10
  v13 = add.i64 v0, v12
  v14 = mul.i64 v2, v11
  v15 = add.i64 v13, v14
  v16 = add.i64 v15, v3
  v17 = xor.i64 v16, v4
  v18 = add.i64 v17, v5
  v19 = mul.i64 v6, v10
  v20 = add.i64 v18, v19
  v21 = sub.i64 v20, v7
  v22 = mul.i64 v8, v11
  v23 = add.i64 v21, v22
  v24 = add.i64 v23, v9
  ret v24
fn @driver
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  v3 = sub.i64 v0, v1
  v4 = xor.i64 v0, v1
  v5 = add.i64 v2, v3
  v6 = add.i64 v3, v4
  v7 = add.i64 v4, v5
  v8 = add.i64 v5, v6
  v9 = add.i64 v6, v7
  v10 = call.i64 @sum10(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9) : (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
  v11 = add.i64 v10, v8
  v12 = add.i64 v11, v9
  ret v12
)";
    let _ = check_mir_both_abis(src, "driver", [100u64, 37u64]);
}

@test
fn mir_nested_calls_and_csr_preservation() {
    // 3-level call chain (`outer -> mid -> leaf`) where every level keeps many values live across calls.
    let src = M"(lir ptr 8
sym @leaf fn local
sym @mid fn local
sym @outer fn global
fn @leaf
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = mul.i64 v0, v1
  v4 = add.i64 v3, v2
  v5 = xor.i64 v4, v0
  ret v5
fn @mid
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  v3 = sub.i64 v0, v1
  v4 = xor.i64 v0, v1
  v5 = mul.i64 v2, v3
  v6 = call.i64 @leaf(v2, v3, v4) : (i64, i64, i64) -> i64
  v7 = call.i64 @leaf(v6, v5, v2) : (i64, i64, i64) -> i64
  v8 = add.i64 v7, v3
  v9 = add.i64 v8, v4
  v10 = add.i64 v9, v5
  ret v10
fn @outer
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  v3 = sub.i64 v0, v1
  v4 = xor.i64 v2, v3
  v5 = add.i64 v4, v0
  v6 = sub.i64 v5, v1
  v7 = add.i64 v6, v2
  v8 = call.i64 @mid(v0, v1) : (i64, i64) -> i64
  v9 = call.i64 @mid(v8, v2) : (i64, i64) -> i64
  v10 = add.i64 v9, v3
  v11 = add.i64 v10, v4
  v12 = add.i64 v11, v5
  v13 = add.i64 v12, v6
  v14 = add.i64 v13, v7
  ret v14
)";
    let _ = check_mir_both_abis(src, "outer", [53u64, 19u64]);
}

@test
fn mir_aggregates_sret_sc_conv_16b_odd_and_sc_wide_ret_24b_32b() {
    // Exercises:
    //   1. `sc_conv` 16B aggregate return (rax:rdx)
    //   2. Odd-sized 12B aggregate return (8B + 4B pair under sc_conv)
    //   3. `sc_wide_ret` 24B (3 regs) and 32B (4 regs) aggregate returns
    //   4. 40B `sret` aggregate return (hidden pointer arg)
    let src = M"(lir ptr 8
sym @mk_pair16 fn local
sym @mk_odd12 fn local
sym @mk_wide24 fn local
sym @mk_wide32 fn local
sym @mk_sret40 fn local
sym @agg_driver fn global
fn @mk_pair16
  layout l0 size 16 align 8 [0 i64, 8 i64]
  sig (i64, i64) -> l0
b0(v0: i64, v1: i64, v2: ptr):
  v3 = add.i64 v0, v1
  v4 = sub.i64 v0, v1
  store v3, v2 align 3
  store v4, v2 +8 align 3
  ret
fn @mk_odd12
  layout l0 size 12 align 4 [0 i32, 4 i32, 8 i32]
  sig (i32, i32) -> l0
b0(v0: i32, v1: i32, v2: ptr):
  v3 = iconst.i32 5
  v4 = add.i32 v0, v3
  v5 = iconst.i32 7
  v6 = add.i32 v1, v5
  v7 = xor.i32 v4, v6
  store v4, v2 align 2
  store v6, v2 +4 align 2
  store v7, v2 +8 align 2
  ret
fn @mk_wide24
  layout l0 size 24 align 8 [0 i64, 8 i64, 16 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 11
  v3 = iconst.i64 22
  v4 = add.i64 v0, v2
  v5 = add.i64 v4, v3
  store v0, v1 align 3
  store v4, v1 +8 align 3
  store v5, v1 +16 align 3
  ret
fn @mk_wide32
  layout l0 size 32 align 8 [0 i64, 8 i64, 16 i64, 24 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 1
  v3 = iconst.i64 2
  v4 = iconst.i64 3
  v5 = add.i64 v0, v2
  v6 = add.i64 v5, v3
  v7 = add.i64 v6, v4
  store v0, v1 align 3
  store v5, v1 +8 align 3
  store v6, v1 +16 align 3
  store v7, v1 +24 align 3
  ret
fn @mk_sret40
  layout l0 size 40 align 8 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 10
  v3 = add.i64 v0, v2
  v4 = add.i64 v3, v2
  v5 = add.i64 v4, v2
  v6 = add.i64 v5, v2
  store v0, v1 align 3
  store v3, v1 +8 align 3
  store v4, v1 +16 align 3
  store v5, v1 +24 align 3
  store v6, v1 +32 align 3
  ret
fn @agg_driver
  layout l0 size 16 align 8 [0 i64, 8 i64]
  layout l1 size 12 align 4 [0 i32, 4 i32, 8 i32]
  layout l2 size 24 align 8 [0 i64, 8 i64, 16 i64]
  layout l3 size 32 align 8 [0 i64, 8 i64, 16 i64, 24 i64]
  layout l4 size 40 align 8 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64]
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 12 align 2
  slot s2 size 24 align 3
  slot s3 size 32 align 3
  slot s4 size 40 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  call @mk_pair16(v0, v1, v2) : (i64, i64) -> l0
  v3 = load.i64 v2 align 3
  v4 = load.i64 v2 +8 align 3
  v5 = add.i64 v3, v4
  v6 = slotaddr s1
  v7 = trunc.i32 v5
  v8 = trunc.i32 v1
  call @mk_odd12(v7, v8, v6) : (i32, i32) -> l1
  v9 = load.i32 v6 align 2
  v10 = load.i32 v6 +4 align 2
  v11 = load.i32 v6 +8 align 2
  v12 = add.i32 v9, v10
  v13 = add.i32 v12, v11
  v14 = sext.i64 v13
  v15 = add.i64 v5, v14
  v16 = slotaddr s2
  call @mk_wide24(v15, v16) : (i64) -> l2
  v17 = load.i64 v16 align 3
  v18 = load.i64 v16 +8 align 3
  v19 = load.i64 v16 +16 align 3
  v20 = add.i64 v17, v18
  v21 = add.i64 v20, v19
  v22 = slotaddr s3
  call @mk_wide32(v21, v22) : (i64) -> l3
  v23 = load.i64 v22 align 3
  v24 = load.i64 v22 +8 align 3
  v25 = load.i64 v22 +16 align 3
  v26 = load.i64 v22 +24 align 3
  v27 = add.i64 v23, v24
  v28 = add.i64 v25, v26
  v29 = add.i64 v27, v28
  v30 = slotaddr s4
  call @mk_sret40(v29, v30) : (i64) -> l4
  v31 = load.i64 v30 align 3
  v32 = load.i64 v30 +16 align 3
  v33 = load.i64 v30 +32 align 3
  v34 = add.i64 v31, v32
  v35 = add.i64 v34, v33
  ret v35
)";
    let _ = check_mir_both_abis(src, "agg_driver", [41u64, 13u64]);
}

@test
fn mir_control_flow_diamonds_nested_loops_and_cmov_select() {
    let src = M"(lir ptr 8
sym @cfg_cmov fn global
fn @cfg_cmov
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  jmp b1(v2, v2)
b1(v3: i64, v4: i64):
  v5 = icmp.slt v3, v0
  br v5, b2, b9
b2:
  v6 = iconst.i64 0
  jmp b3(v6, v4)
b3(v7: i64, v8: i64):
  v9 = icmp.slt v7, v1
  br v9, b4, b8
b4:
  v10 = add.i64 v3, v7
  v11 = iconst.i64 1
  v12 = and.i64 v10, v11
  v13 = iconst.i64 0
  v14 = icmp.eq v12, v13
  br v14, b5, b6
b5:
  v15 = add.i64 v8, v10
  jmp b7(v15)
b6:
  v16 = sub.i64 v8, v7
  jmp b7(v16)
b7(v17: i64):
  v18 = icmp.sgt v17, v8
  v19 = add.i64 v17, v3
  v20 = sub.i64 v17, v11
  v21 = select.i64 v18, v19, v20
  v22 = add.i64 v7, v11
  jmp b3(v22, v21)
b8:
  v23 = iconst.i64 1
  v24 = add.i64 v3, v23
  jmp b1(v24, v8)
b9:
  ret v4
)";
    let _ = check_mir_both_abis(src, "cfg_cmov", [6u64, 7u64]);
}

@test
fn mir_switch_jump_table() {
    let src = M"(lir ptr 8
sym @sw_table fn global
fn @sw_table
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  switch v0 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4, 4 -> b5, 5 -> b6, 6 -> b7, 7 -> b8, 8 -> b9, 9 -> b10, 10 -> b11, 11 -> b12] else b13
b1:
  v2 = iconst.i64 101
  v3 = add.i64 v1, v2
  ret v3
b2:
  v4 = iconst.i64 202
  v5 = sub.i64 v1, v4
  ret v5
b3:
  v6 = iconst.i64 3
  v7 = mul.i64 v1, v6
  ret v7
b4:
  v8 = iconst.i64 404
  v9 = xor.i64 v1, v8
  ret v9
b5:
  v10 = iconst.i64 5
  v11 = shl.i64 v1, v10
  ret v11
b6:
  v12 = iconst.i64 606
  v13 = add.i64 v1, v12
  ret v13
b7:
  v14 = iconst.i64 7
  v15 = mul.i64 v1, v14
  ret v15
b8:
  v16 = iconst.i64 808
  v17 = sub.i64 v16, v1
  ret v17
b9:
  v18 = iconst.i64 909
  v19 = or.i64 v1, v18
  ret v19
b10:
  v20 = iconst.i64 1010
  v21 = and.i64 v1, v20
  ret v21
b11:
  v22 = iconst.i64 1111
  v23 = add.i64 v1, v22
  ret v23
b12:
  v24 = iconst.i64 12
  v25 = mul.i64 v1, v24
  ret v25
b13:
  v26 = iconst.i64 9999
  v27 = xor.i64 v1, v26
  ret v27
)";
    let _ = check_mir_both_abis(src, "sw_table", [0u64, 50u64]);
    for arm in 1..14u64 {
        let _ = check_mir_vs_eval(src, "sw_table", [arm, 50u64 + arm], false);
        let _ = check_mir_vs_eval(src, "sw_table", [arm, 50u64 + arm], true);
    }
    let _ = check_mir_vs_eval(src, "sw_table", [999u64, 77u64], false);
    let _ = check_mir_vs_eval(src, "sw_table", [999u64, 77u64], true);
}

@test
fn mir_overflow_ops_addo_subo_mulo() {
    let src = M"(lir ptr 8
sym @ovf_all fn global
fn @ovf_all
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2, v3 = addo.s.i64 v0, v1
  v4, v5 = subo.s.i64 v0, v1
  v6, v7 = mulo.s.i64 v0, v1
  v8, v9 = addo.u.i64 v0, v1
  v10, v11 = subo.u.i64 v0, v1
  v12, v13 = mulo.u.i64 v0, v1
  v14 = zext.i64 v3
  v15 = zext.i64 v5
  v16 = zext.i64 v7
  v17 = zext.i64 v9
  v18 = zext.i64 v11
  v19 = zext.i64 v13
  v20 = iconst.i64 1
  v21 = iconst.i64 2
  v22 = iconst.i64 3
  v23 = iconst.i64 4
  v24 = iconst.i64 5
  v25 = shl.i64 v15, v20
  v26 = shl.i64 v16, v21
  v27 = shl.i64 v17, v22
  v28 = shl.i64 v18, v23
  v29 = shl.i64 v19, v24
  v30 = or.i64 v14, v25
  v31 = or.i64 v30, v26
  v32 = or.i64 v31, v27
  v33 = or.i64 v32, v28
  v34 = or.i64 v33, v29
  v35 = xor.i64 v2, v4
  v36 = xor.i64 v35, v6
  v37 = xor.i64 v36, v8
  v38 = xor.i64 v37, v10
  v39 = xor.i64 v38, v12
  v40 = iconst.i64 8
  v41 = shl.i64 v39, v40
  v42 = xor.i64 v41, v34
  ret v42
)";
    // Non-overflowing
    let _ = check_mir_both_abis(src, "ovf_all", [100u64, 25u64]);
    // Signed add/mul overflow: INT64_MAX + 5
    let _ = check_mir_vs_eval(src, "ovf_all", [0x7FFF_FFFF_FFFF_FFFFu64, 5u64], false);
    let _ = check_mir_vs_eval(src, "ovf_all", [0x7FFF_FFFF_FFFF_FFFFu64, 5u64], true);
    // Unsigned add/sub/mul overflow: 10 - 20 and big * big
    let _ = check_mir_vs_eval(src, "ovf_all", [10u64, 20u64], false);
    let _ = check_mir_vs_eval(src, "ovf_all", [10u64, 20u64], true);
    let _ = check_mir_vs_eval(src, "ovf_all", [0xFFFF_FFFF_FFFF_FFFEu64, 10u64], false);
    let _ = check_mir_vs_eval(src, "ovf_all", [0xFFFF_FFFF_FFFF_FFFEu64, 10u64], true);
}

@test
fn mir_scalar_fp_f32_f64_arith_and_cmp() {
    let src = M"(lir ptr 8
sym @fp_arith_cmp fn global
fn @fp_arith_cmp
  sig (f64, f64, f32, f32) -> i64
b0(v0: f64, v1: f64, v2: f32, v3: f32):
  v4 = fadd.f64 v0, v1
  v5 = fsub.f64 v0, v1
  v6 = fmul.f64 v4, v5
  v7 = fdiv.f64 v6, v1
  v8 = fneg.f64 v7
  v9 = fconst.f64 0x4022000000000000
  v10 = fsqrt.f64 v9
  v11 = fadd.f64 v8, v10
  v12 = fadd.f32 v2, v3
  v13 = fmul.f32 v12, v3
  v14 = fdiv.f32 v13, v2
  v15 = fneg.f32 v14
  v16 = fcmp.olt v0, v1
  v17 = fcmp.oge v0, v1
  v18 = fcmp.uno v0, v1
  v19 = fcmp.oeq v2, v3
  v20 = fcmp.une v2, v3
  v21 = zext.i64 v16
  v22 = zext.i64 v17
  v23 = zext.i64 v18
  v24 = zext.i64 v19
  v25 = zext.i64 v20
  v26 = iconst.i64 1
  v27 = iconst.i64 2
  v28 = iconst.i64 3
  v29 = iconst.i64 4
  v30 = shl.i64 v22, v26
  v31 = shl.i64 v23, v27
  v32 = shl.i64 v24, v28
  v33 = shl.i64 v25, v29
  v34 = or.i64 v21, v30
  v35 = or.i64 v34, v31
  v36 = or.i64 v35, v32
  v37 = or.i64 v36, v33
  v38 = bitcast.i64 v11
  v39 = bitcast.i32 v15
  v40 = zext.i64 v39
  v41 = xor.i64 v38, v40
  v42 = xor.i64 v41, v37
  ret v42
)";
    let a64 = fl::f64_bits(7.5);
    let b64 = fl::f64_bits(2.5);
    let a32 = fl::f32_bits(4.25f32) as u64;
    let b32 = fl::f32_bits(1.5f32) as u64;
    let _ = check_mir_both_abis(src, "fp_arith_cmp", [a64, b64, a32, b32]);
    // Unordered NaN comparison check on both ABIs.
    let nan64: u64 = 0x7FF8_0000_0000_0000u64;
    let _ = check_mir_vs_eval(src, "fp_arith_cmp", [nan64, b64, a32, a32], false);
    let _ = check_mir_vs_eval(src, "fp_arith_cmp", [nan64, b64, a32, a32], true);
}

@test
fn mir_fp_conversions_and_bitcasts() {
    let src = M"(lir ptr 8
sym @fp_cvt_all fn global
fn @fp_cvt_all
  sig (i64, i32, f64, f32) -> i64
b0(v0: i64, v1: i32, v2: f64, v3: f32):
  v4 = sitofp.f64 v0
  v5 = uitofp.f64 v0
  v6 = sitofp.f32 v1
  v7 = fpext.f64 v6
  v8 = fadd.f64 v4, v5
  v9 = fadd.f64 v8, v7
  v10 = fadd.f64 v9, v2
  v11 = fptrunc.f32 v10
  v12 = fadd.f32 v11, v3
  v13 = fptosi.i64 v10
  v14 = fptoui.i32 v12
  v15 = zext.i64 v14
  v16 = bitcast.i64 v10
  v17 = bitcast.i32 v12
  v18 = zext.i64 v17
  v19 = xor.i64 v13, v15
  v20 = xor.i64 v19, v16
  v21 = add.i64 v20, v18
  ret v21
)";
    let _ = check_mir_both_abis(
        src,
        "fp_cvt_all",
        [42u64, ((-17i32) as u32) as u64, fl::f64_bits(12.75), fl::f32_bits(3.5f32) as u64],
    );
}

@test
fn mir_fp_live_across_calls_win64_csr_vs_sysv_caller_saved() {
    // 10 live `f64` values held across an internal FP call:
    //   - On Win64, `xmm6..xmm15` are callee-saved (so RA can keep values in CSR XMMs across the call
    //     and `Sim` verifies every untouched `xmm6..xmm15` CSR!).
    //   - On SysV, all XMM regs are caller-saved (so RA must spill/reload across the call and `Sim`'s
    //     caller-saved poison catches any bug!).
    let src = M"(lir ptr 8
sym @fp_callee fn local
sym @fp_across_call fn global
fn @fp_callee
  sig (f64, f64) -> f64
b0(v0: f64, v1: f64):
  v2 = fmul.f64 v0, v1
  v3 = fadd.f64 v2, v0
  v4 = fsub.f64 v3, v1
  ret v4
fn @fp_across_call
  sig (f64, f64) -> f64
b0(v0: f64, v1: f64):
  v2 = fadd.f64 v0, v1
  v3 = fsub.f64 v0, v1
  v4 = fmul.f64 v0, v1
  v5 = fadd.f64 v2, v0
  v6 = fadd.f64 v3, v1
  v7 = fmul.f64 v2, v3
  v8 = fadd.f64 v4, v5
  v9 = fsub.f64 v6, v7
  v10 = fadd.f64 v8, v9
  v11 = fmul.f64 v5, v6
  v12 = call.f64 @fp_callee(v10, v11) : (f64, f64) -> f64
  v13 = fadd.f64 v12, v2
  v14 = fadd.f64 v13, v3
  v15 = fadd.f64 v14, v4
  v16 = fadd.f64 v15, v5
  v17 = fadd.f64 v16, v6
  v18 = fadd.f64 v17, v7
  v19 = fadd.f64 v18, v8
  v20 = fadd.f64 v19, v9
  v21 = fadd.f64 v20, v10
  v22 = fadd.f64 v21, v11
  ret v22
)";
    let _ = check_mir_both_abis(src, "fp_across_call", [fl::f64_bits(3.25), fl::f64_bits(1.75)]);
}

@test
fn mir_stack_slots_addressing_modes_memcpy_memset() {
    // Exercises `O_SLOTADDR`, scaled indexed `[base + idx*8 + disp]` array loop, `memset`, and `memcpy`.
    let src = M"(lir ptr 8
sym @slot_mem_ops fn global
fn @slot_mem_ops
  sig (i64, i64) -> i64
  slot s0 size 64 align 3
  slot s1 size 64 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i8 90
  v5 = iconst.i64 64
  memset v2, v4, v5
  v6 = iconst.i64 0
  v7 = iconst.i64 8
  jmp b1(v6)
b1(v8: i64):
  v9 = icmp.ult v8, v7
  br v9, b2, b3
b2:
  v10 = mul.i64 v8, v1
  v11 = add.i64 v0, v10
  v12 = ptradd v2, v8 * 8
  store v11, v12 align 3
  v13 = iconst.i64 1
  v14 = add.i64 v8, v13
  jmp b1(v14)
b3:
  memcpy v3, v2, v5
  v15 = iconst.i64 0
  jmp b4(v15, v15)
b4(v16: i64, v17: i64):
  v18 = icmp.ult v16, v7
  br v18, b5, b6
b5:
  v19 = ptradd v3, v16 * 8
  v20 = load.i64 v19 align 3
  v21 = add.i64 v17, v20
  v22 = iconst.i64 1
  v23 = add.i64 v16, v22
  jmp b4(v23, v21)
b6:
  ret v17
)";
    let _ = check_mir_both_abis(src, "slot_mem_ops", [1000u64, 37u64]);
}

@test
fn mir_atomics_load_store_rmw_cas_fence() {
    let src = M"(lir ptr 8
sym @atom_ops fn global
fn @atom_ops
  sig (i64, i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  astore v0, v2 seq_cst
  fence seq_cst
  v3 = aload.i64 v2 acquire
  v4 = armw.add.i64 v1, v2 acq_rel
  v5 = armw.sub.i64 v0, v2 acq_rel
  v6 = armw.or.i64 v1, v2 acq_rel
  v7 = armw.and.i64 v6, v2 acq_rel
  v8 = armw.xor.i64 v1, v2 acq_rel
  v9 = armw.xchg.i64 v0, v2 seq_cst
  v10 = acas v2, v0, v1 seq_cst seq_cst
  v11 = zext.i64 v10
  v12 = aload.i64 v2 relaxed
  v13 = add.i64 v3, v4
  v14 = add.i64 v13, v5
  v15 = add.i64 v14, v6
  v16 = add.i64 v15, v7
  v17 = add.i64 v16, v8
  v18 = add.i64 v17, v9
  v19 = add.i64 v18, v11
  v20 = add.i64 v19, v12
  ret v20
)";
    let _ = check_mir_both_abis(src, "atom_ops", [0x1234u64, 0x5678u64]);
}

@test
fn mir_zext32_negative_iconst_and_trunc_add_zero() {
    // Regression: `already_zext` must not elide `O_ZEXT(i32 -> i64)` on negative `i32` constants
    // or coalescable `O_ADD(O_TRUNC(x), 0)` copies, which would leave bits 32..63 non-zero.
    let src = M"(lir ptr 8
sym @zext_neg fn global
fn @zext_neg
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i32 4294967295
  v2 = zext.i64 v1
  v3 = trunc.i32 v0
  v4 = iconst.i32 0
  v5 = add.i32 v3, v4
  v6 = zext.i64 v5
  v7 = add.i64 v2, v6
  ret v7
)";
    let _ = check_mir_both_abis(src, "zext_neg", [0x123456789ABCDEF0u64]);
}

@test
fn mir_xmm16_vec_load_store_wconst_and_splat() {
    // Verify 16-byte XMM vector data movement (`O_LOAD`, `O_STORE`, zero/non-zero `O_WCONST`,
    // GP/FP `O_SPLAT`, and vector block params) compiles through `x64mir` (no legacy fallback)
    // and decodes cleanly on both SysV and Win64.
    let src = M"(lir ptr 8
sym @vec_ops fn global
fn @vec_ops
  sig (ptr, ptr, i64, i32, f32, f64, i32) -> void
b0(v0: ptr, v1: ptr, v2: i64, v3: i32, v4: f32, v5: f64, v6: i32):
  v7 = wconst.v2i64 0x0, 0x0
  v8 = wconst.v2i64 0x0123456789abcdef, 0xfedcba9876543210
  v9 = splat.v2i64 v2
  v10 = splat.v4i32 v3
  v11 = trunc.i16 v3
  v12 = splat.v8i16 v11
  v13 = trunc.i8 v3
  v14 = splat.v16i8 v13
  v15 = splat.v4f32 v4
  v16 = splat.v2f64 v5
  v17 = load.v2i64 v1 align 0
  v18 = iconst.i32 0
  v19 = icmp.ne v6, v18
  br v19, b1(v8), b1(v17)
b1(v20: v2i64):
  v21 = iconst.i64 16
  store v7, v0 align 0
  v22 = ptradd v0, v21 * 1
  v23 = select.v2i64 v19, v20, v9
  store v23, v22 align 0
  v24 = ptradd v22, v21 * 1
  store v9, v24 align 0
  v25 = ptradd v24, v21 * 1
  store v10, v25 align 0
  v26 = ptradd v25, v21 * 1
  store v12, v26 align 0
  v27 = ptradd v26, v21 * 1
  store v14, v27 align 0
  v28 = ptradd v27, v21 * 1
  store v15, v28 align 0
  v29 = ptradd v28, v21 * 1
  store v16, v29 align 0
  ret
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let sym = p.find_symbol("vec_ops");
    for w in 0..2u32 {
        let _ = compile_fn_mir(&p, sym, w != 0);
    }
}

@test
fn mir_fold_brconj_or_and_short_circuit() {
    // Verify `FOLD_BRCONJ` short-circuits `br (or/and (icmp, icmp))` into two direct conditional
    // branches without emitting `setcc` materialization, matching `lir::eval` across all 4 truth combinations.
    let src = M"(lir ptr 8
sym @brconj fn local
fn @brconj
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = icmp.slt v0, v1
  v5 = icmp.sgt v2, v3
  v6 = or.i8 v4, v5
  br v6, b1, b2
b1:
  v7 = icmp.eq v0, v2
  v8 = icmp.ne v1, v3
  v9 = and.i8 v7, v8
  br v9, b3, b4
b2:
  v10 = iconst.i64 11
  ret v10
b3:
  v11 = iconst.i64 22
  ret v11
b4:
  v12 = iconst.i64 33
  ret v12
)";
    let cases: [[u64; 4]; 5] = [
        [1, 5, 1, 9], // or T (v4=T), and T (v7=T, v8=T) -> 22
        [1, 5, 1, 5], // or T (v4=T), and F (v8=F) -> 33
        [9, 5, 9, 1], // or T (v5=T), and T (v7=T, v8=T) -> 22
        [9, 5, 2, 1], // or T (v5=T), and F (v7=F) -> 33
        [9, 5, 1, 5], // or F -> 11
    ];
    for c in 0..5usize {
        let _ = check_mir_both_abis(src, "brconj", cases[c][0..4]);
    }
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let s_fn = p.find_symbol("brconj");
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(s_fn, false), "brconj emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "brconj");
        let mut at: usize = 0;
        let mut setccs: u32 = 0;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            if line.as_str().starts_with("set") {
                setccs += 1;
            }
            at += len;
        }
        assert(setccs == 0, format("expected 0 setcc with FOLD_BRCONJ (got {}, win={})", setccs, win).as_str());
    }
}

@test
fn mir_simd_v16i8_pcmpeqb_pmovmskb_swiss() {
    // Verify Swiss-table `v16i8` `O_VCMP` EQ (`pcmpeqb`) and `O_VOP` `cmp_eq`/`cmp_ne` (`pcmpeqb` + `pmovmskb`)
    // lower cleanly through `x64mir` + `greedy_ra` + `x64asm` decode on both SysV and Win64.
    let src = M"(lir ptr 8
sym @swiss fn local
fn @swiss
  sig (ptr, i8, ptr) -> i32
b0(v0: ptr, v1: i8, v2: ptr):
  v3 = load.v16i8 v0 align 0
  v4 = splat.v16i8 v1
  v5 = vcmp.eq.v16i8 v3, v4
  store v5, v2 align 0
  v6 = vop.eq.i16 (v3, v4)
  v7 = vop.ne.i16 (v3, v4)
  v8 = zext.i32 v6
  v9 = zext.i32 v7
  v10 = shl.i32 v9, v8
  v11 = xor.i32 v8, v10
  ret v11
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let sym = p.find_symbol("swiss");
    for w in 0..2u32 {
        let win = w != 0;
        let _ = compile_fn_mir(&p, sym, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(sym, false), "swiss emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "swiss");
        let mut at: usize = 0;
        let mut has_pcmpeqb = false;
        let mut has_pmovmskb = false;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            if line.as_str().contains("pcmpeqb") {
                has_pcmpeqb = true;
            }
            if line.as_str().contains("pmovmskb") {
                has_pmovmskb = true;
            }
            at += len;
        }
        assert(has_pcmpeqb && has_pmovmskb, format("expected pcmpeqb + pmovmskb (win={})", win).as_str());
    }
}

@test
fn mir_avx2_mem_stubs_decode_cleanly() {
    // Verify AVX2 `ensure_mem_stub` (`cpu.vector == 32`) emits valid VEX 256-bit `vpxor`/`vpbroadcastb`/
    // `vmovdqu`/`vzeroupper` sequences for all 4 stubs on both SysV and Win64.
    let src = M"(lir ptr 8
sym @mem_ops fn local
fn @mem_ops
  sig (ptr, ptr, i8, i64) -> void
b0(v0: ptr, v1: ptr, v2: i8, v3: i64):
  v4 = iconst.i8 0
  memset v0, v4, v3
  memset v0, v2, v3
  memcpy v0, v1, v3
  memcpy.overlap v0, v1, v3
  ret
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    p.cpu.vector = 32;
    let sym = p.find_symbol("mem_ops");
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(sym, false), "mem_ops emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        let mut vzerouppers: u32 = 0;
        let mut has_vpxor = false;
        let mut has_vbroadcast = false;
        let mut vmovdqu_256: u32 = 0;
        for k in 0..code.len() {
            // `vzeroupper`: C5 F8 77
            if k + 2 < code.len() && code[k] == 0xC5u8 && code[k + 1] == 0xF8u8 && code[k + 2] == 0x77u8 {
                vzerouppers += 1;
            }
            // `vpxor ymm0, ymm0, ymm0`: C5 FD EF C0
            if k + 3 < code.len() && code[k] == 0xC5u8 && code[k + 1] == 0xFDu8 && code[k + 2] == 0xEFu8 && code[k + 3] == 0xC0u8 {
                has_vpxor = true;
            }
            // `vpbroadcastb ymm0, xmm0`: C4 E2 7D 78 C0
            if k + 4 < code.len() && code[k] == 0xC4u8 && code[k + 1] == 0xE2u8 && code[k + 2] == 0x7Du8 && code[k + 3] == 0x78u8 && code[k + 4] == 0xC0u8 {
                has_vbroadcast = true;
            }
            // `vmovdqu ymm, m256` / `m256, ymm`: C5 FE 6F / C5 FE 7F (or C4 C1 7E ...)
            if k + 2 < code.len() && code[k] == 0xC5u8 && code[k + 1] == 0xFEu8 && (code[k + 2] == 0x6Fu8 || code[k + 2] == 0x7Fu8) {
                vmovdqu_256 += 1;
            }
        }
        assert(has_vpxor, format("expected vpxor ymm0, ymm0, ymm0 in AVX2 mset0 (win={})", win).as_str());
        assert(has_vbroadcast, format("expected vpbroadcastb ymm0, xmm0 in AVX2 mset (win={})", win).as_str());
        assert(vzerouppers >= 8, format("expected AVX2 vzeroupper returns (got {}, win={})", vzerouppers, win).as_str());
        assert(
            vmovdqu_256 >= 20,
            format("expected AVX2 256-bit vmovdqu ops (got {}, win={})", vmovdqu_256, win).as_str(),
        );
    }
}

@test
fn mir_i128_pairs_and_setcc_flag_reuse() {
    // 1. Verify T_I128 pair lowering (entry param, wconst, zext/sext, shl/lshr 64, or/xor, trunc,
    // select, load/store, udiv/srem, call, ret) is eligible and emits clean x64mir on SysV & Win64.
    let i128_src = M"(lir ptr 8
sym @id128 fn local
fn @id128
  sig (i128) -> i128
b0(v0: i128):
  v1 = wconst.i128 0x40, 0x0
  v2 = lshr.i128 v0, v1
  v3 = trunc.i64 v0
  v4 = trunc.i64 v2
  v5 = zext.i128 v3
  v6 = zext.i128 v4
  v7 = shl.i128 v6, v1
  v8 = or.i128 v7, v5
  ret v8
sym @use128 fn local
fn @use128
  sig (i128, ptr, i64) -> i64
b0(v0: i128, v1: ptr, v2: i64):
  v3 = call.i128 @id128(v0) : (i128) -> i128
  v4 = load.i128 v1 align 4
  v5 = iconst.i64 0
  v6 = icmp.ne v2, v5
  v7 = select.i128 v6, v3, v4
  v8 = udiv.i128 v7, v4
  store v8, v1 align 4
  v9 = trunc.i64 v8
  ret v9
)";
    let mut p = parse_and_verify(i128_src);
    p.tail = true;
    p.omit_fp = true;
    let s_id = p.find_symbol("id128");
    let s_use = p.find_symbol("use128");
    for w in 0..2u32 {
        let win = w != 0;
        let _ = compile_fn_mir(&p, s_id, win);
        let _ = compile_fn_mir(&p, s_use, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(s_id, false), "id128 emission failed");
        assert(g.func(s_use, false), "use128 emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "i128_pairs");
    }

    // 2. Verify Pass 2 `MI_SETCC` flag reuse eliminates redundant `testb %r, %r` after storing a
    // bool computed by `setcc`, reusing EFLAGS directly for the conditional branch.
    let setcc_src = M"(lir ptr 8
sym @setcc_reuse fn local
fn @setcc_reuse
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 2
  v3 = icmp.eq v0, v2
  store v3, v1 align 0
  br v3, b1, b2
b1:
  v4 = iconst.i64 11
  ret v4
b2:
  v5 = iconst.i64 22
  ret v5
)";
    let mut p2 = parse_and_verify(setcc_src);
    p2.tail = true;
    p2.omit_fp = true;
    let s_sc = p2.find_symbol("setcc_reuse");
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p2, &mut obj, win);
        assert(g.func(s_sc, false), "setcc_reuse emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "setcc_reuse");
        let mut at: usize = 0;
        let mut tests: u32 = 0;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            if line.as_str().starts_with("test") {
                tests += 1;
            }
            at += len;
        }
        assert(tests == 0, format("expected 0 redundant test after setcc+store (got {}, win={})", tests, win).as_str());
    }
}

@test
fn mir_ret_direct_option_sroa_and_shift_flag_reuse() {
    // 1. Verify generalized `ret_direct` SROA for padded/sub-field `Option<u64>`, `Option<u32>`,
    // and `(u32, i64)` returns: matches `lir::eval` across Some/None branches on both SysV and
    // Win64, and avoids any stack buffer / partial store-to-load forwarding in the callees.
    let opt_src = M"(lir ptr 8
sym @mk_opt64 fn local
sym @mk_opt32 fn local
sym @mk_pair32_64 fn local
sym @opt_driver fn global
fn @mk_opt64
  layout l0 size 16 align 3 [0 i8, 8 i64]
  sig (i64, i64) -> l0
b0(v0: i64, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = icmp.ne v0, v3
  br v4, b1, b2
b1:
  v5 = iconst.i8 1
  store v5, v2 align 0
  v6 = add.i64 v1, v0
  store v6, v2 +8 align 3
  ret
b2:
  v7 = iconst.i8 0
  store v7, v2 align 0
  ret
fn @mk_opt32
  layout l0 size 8 align 2 [0 i8, 4 i32]
  sig (i64, i32) -> l0
b0(v0: i64, v1: i32, v2: ptr):
  v3 = iconst.i64 0
  v4 = icmp.ne v0, v3
  br v4, b1, b2
b1:
  v5 = iconst.i8 1
  store v5, v2 align 0
  v6 = iconst.i32 7
  v7 = add.i32 v1, v6
  store v7, v2 +4 align 2
  ret
b2:
  v8 = iconst.i8 0
  store v8, v2 align 0
  ret
fn @mk_pair32_64
  layout l0 size 16 align 3 [0 i32, 8 i64]
  sig (i32, i64) -> l0
b0(v0: i32, v1: i64, v2: ptr):
  store v0, v2 align 2
  store v1, v2 +8 align 3
  ret
fn @opt_driver
  layout l0 size 16 align 3 [0 i8, 8 i64]
  layout l1 size 8 align 2 [0 i8, 4 i32]
  layout l2 size 16 align 3 [0 i32, 8 i64]
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 8 align 2
  slot s2 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  call @mk_opt64(v0, v1, v2) : (i64, i64) -> l0
  v3 = load.i8 v2 align 0
  v4 = zext.i64 v3
  v5 = load.i64 v2 +8 align 3
  v6 = slotaddr s1
  v7 = trunc.i32 v1
  call @mk_opt32(v0, v7, v6) : (i64, i32) -> l1
  v8 = load.i8 v6 align 0
  v9 = zext.i64 v8
  v10 = load.i32 v6 +4 align 2
  v11 = zext.i64 v10
  v12 = slotaddr s2
  call @mk_pair32_64(v7, v1, v12) : (i32, i64) -> l2
  v13 = load.i32 v12 align 2
  v14 = zext.i64 v13
  v15 = load.i64 v12 +8 align 3
  v16 = add.i64 v4, v5
  v17 = add.i64 v16, v9
  v18 = add.i64 v17, v11
  v19 = add.i64 v18, v14
  v20 = add.i64 v19, v15
  ret v20
)";
    let cases: [[u64; 2]; 3] = [[1, 0x123456789ABCDEF0u64], [0, 0xCAFEBABEu64], [42, 0xFFFFFFFFu64]];
    for c in 0..3usize {
        let _ = check_mir_both_abis(opt_src, "opt_driver", cases[c][0..2]);
    }
    let mut p = parse_and_verify(opt_src);
    p.tail = true;
    p.omit_fp = true;
    let syms = [p.find_symbol("mk_opt64"), p.find_symbol("mk_opt32"), p.find_symbol("mk_pair32_64")];
    for w in 0..2u32 {
        let win = w != 0;
        for si in 0..3usize {
            let mut obj = ob::Obj::new();
            let mut g = x64gen::Gen::new(&p, &mut obj, win);
            assert(g.func(syms[si], false), "opt ret_direct emission failed");
            let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
            verify_x64asm_decode(code, "opt_ret_direct");
            let mut at: usize = 0;
            let mut rsp_ops: u32 = 0;
            let mut line = String::new();
            while at < code.len() {
                line.clear();
                let len = xa::disassemble(code, at, &mut line) as usize;
                assert(len > 0, "disassemble failed");
                if line.as_str().contains("%rsp") {
                    rsp_ops += 1;
                }
                at += len;
            }
            assert(
                rsp_ops == 0,
                format("expected 0 stack ops with Option ret_direct SROA (got {}, si={}, win={})", rsp_ops, si, win).as_str(),
            );
        }
    }

    // 2. Verify Pass 2 `MI_SHIFT_RI` flag reuse eliminates redundant `testq %r, %r` after
    // `shrq $32, %r` before a zero/non-zero conditional branch.
    let shift_src = M"(lir ptr 8
sym @shr_nz fn local
fn @shr_nz
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 32
  v2 = lshr.i64 v0, v1
  v3 = iconst.i64 0
  v4 = icmp.ne v2, v3
  br v4, b1, b2
b1:
  v5 = iconst.i64 1
  ret v5
b2:
  v6 = iconst.i64 0
  ret v6
)";
    let scases: [[u64; 1]; 3] = [[0], [0xFFFFFFFFu64], [0x100000000u64]];
    for c in 0..3usize {
        let _ = check_mir_both_abis(shift_src, "shr_nz", scases[c][0..1]);
    }
    let mut p2 = parse_and_verify(shift_src);
    p2.tail = true;
    p2.omit_fp = true;
    let s_sh = p2.find_symbol("shr_nz");
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p2, &mut obj, win);
        assert(g.func(s_sh, false), "shr_nz emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "shr_nz");
        let mut at: usize = 0;
        let mut tests: u32 = 0;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            if line.as_str().starts_with("test") {
                tests += 1;
            }
            at += len;
        }
        assert(tests == 0, format("expected 0 redundant test after shrq $32 (got {}, win={})", tests, win).as_str());
    }
}

@test
fn mir_simd_128_int_ops_and_reductions() {
    // Verify 128-bit XMM integer SIMD ops (bitwise, add/sub, const shift, vcmp, vsel,
    // SIMD_CMP_*, SIMD_MIN/MAX, SIMD_REDUCE_OR/AND/XOR/ADD/MIN/MAX across i8/i16/i32/i64)
    // lower cleanly through `x64mir` + `greedy_ra` + `x64asm` decode on both SysV and Win64.
    let src = M"(lir ptr 8
sym @simd128 fn local
fn @simd128
  sig (ptr, ptr, ptr) -> i64
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4i32 v0 align 0
  v4 = load.v4i32 v1 align 0
  v5 = add.v4i32 v3, v4
  v6 = sub.v4i32 v5, v4
  v7 = xor.v4i32 v6, v3
  v8 = or.v4i32 v7, v4
  v9 = and.v4i32 v8, v3
  v10 = not.v4i32 v9
  v11 = iconst.i32 3
  v12 = splat.v4i32 v11
  v13 = shl.v4i32 v10, v12
  v14 = ashr.v4i32 v13, v12
  v15 = vcmp.ult.v4i32 v14, v4
  v16 = vsel.v4i32 v15, v3, v4
  v17 = vop.min.s.v4i32 (v16, v4)
  v18 = vop.max.v4i32 (v17, v3)
  store v18, v2 align 0
  v19 = vop.reduce_or.i32 (v18)
  v20 = vop.reduce_max.i32 (v18)
  v21 = vop.reduce_add.i32 (v18)
  v22 = vop.lt.s.i8 (v3, v4)
  v23 = load.v2i64 v0 align 0
  v24 = load.v2i64 v1 align 0
  v25 = vcmp.eq.v2i64 v23, v24
  v26 = vop.reduce_min.s.i64 (v25)
  v27 = zext.i64 v19
  v28 = zext.i64 v20
  v29 = zext.i64 v21
  v30 = zext.i64 v22
  v31 = xor.i64 v26, v27
  v32 = xor.i64 v31, v28
  v33 = xor.i64 v32, v29
  v34 = xor.i64 v33, v30
  ret v34
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let sym = p.find_symbol("simd128");
    for w in 0..2u32 {
        let win = w != 0;
        let _ = compile_fn_mir(&p, sym, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(sym, false), "simd128 emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "simd128");
    }
}

@test
fn mir_cross_block_res_sroa_option_and_overlap_memmove() {
    // 1. Verify cross-block `res_sroa` elides the `Option<u64>` and `Option<u32>` call-result
    // stack slots even when tag is checked in b0 and payload is loaded in a dominated b1 block.
    let src = M"(lir ptr 8
sym @ret_opt64 fn local
sym @ret_opt32 fn local
sym @use_opts fn global
fn @ret_opt64
  layout l0 size 16 align 8 [0 i8, 8 i64]
  sig (i64, i64) -> l0
b0(v0: i64, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = icmp.ne v0, v3
  br v4, b1, b2
b1:
  v5 = iconst.i8 1
  store v5, v2 align 0
  store v1, v2 +8 align 3
  ret
b2:
  v6 = iconst.i8 0
  store v6, v2 align 0
  ret
fn @ret_opt32
  layout l0 size 8 align 4 [0 i8, 4 i32]
  sig (i64, i32) -> l0
b0(v0: i64, v1: i32, v2: ptr):
  v3 = iconst.i64 0
  v4 = icmp.ne v0, v3
  br v4, b1, b2
b1:
  v5 = iconst.i8 1
  store v5, v2 align 0
  store v1, v2 +4 align 2
  ret
b2:
  v6 = iconst.i8 0
  store v6, v2 align 0
  ret
fn @use_opts
  layout l0 size 16 align 8 [0 i8, 8 i64]
  layout l1 size 8 align 4 [0 i8, 4 i32]
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 8 align 2
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  call @ret_opt64(v0, v1, v2) : (i64, i64) -> l0
  v3 = load.i8 v2 align 0
  v4 = iconst.i8 0
  v5 = icmp.ne v3, v4
  br v5, b1, b3
b1:
  v6 = load.i64 v2 +8 align 3
  v7 = slotaddr s1
  v8 = trunc.i32 v1
  call @ret_opt32(v0, v8, v7) : (i64, i32) -> l1
  v9 = load.i8 v7 align 0
  v10 = icmp.ne v9, v4
  br v10, b2, b3
b2:
  v11 = load.i32 v7 +4 align 2
  v12 = zext.i64 v11
  v13 = add.i64 v6, v12
  ret v13
b3:
  v14 = iconst.i64 99
  ret v14
)";
    let cases: [[u64; 2]; 3] = [[1, 0x1122334455667788u64], [0, 12345u64], [7, 0xCAFEBABEu64]];
    for c in 0..3usize {
        let _ = check_mir_both_abis(src, "use_opts", cases[c][0..2]);
    }
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let s_u = p.find_symbol("use_opts");
    // On SysV, `use_opts` has 0 stack slots and 0 stack accesses (only CSR push/pop if any).
    let mut obj = ob::Obj::new();
    let mut g = x64gen::Gen::new(&p, &mut obj, false);
    assert(g.func(s_u, false), "use_opts SysV emission failed");
    let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
    verify_x64asm_decode(code, "use_opts");
    let mut at: usize = 0;
    let mut mem_rsp: u32 = 0;
    let mut line = String::new();
    while at < code.len() {
        line.clear();
        let len = xa::disassemble(code, at, &mut line) as usize;
        assert(len > 0, "disassemble failed");
        if line.as_str().contains("(%rsp)") {
            mem_rsp += 1;
        }
        at += len;
    }
    assert(mem_rsp == 0, format("expected 0 (%rsp) ops with cross-block res_sroa (got {})", mem_rsp).as_str());

    // 2. Verify 40-byte overlapping `memcpy.overlap` inlines with 0 calls (`movdqu` + `movq` load-all-then-store-all).
    let mv_src = M"(lir ptr 8
sym @mv40 fn local
fn @mv40
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 40
  memcpy.overlap v0, v1, v2
  ret
)";
    let mut pm = parse_and_verify(mv_src);
    pm.tail = true;
    pm.omit_fp = true;
    let s_mv = pm.find_symbol("mv40");
    for w in 0..2u32 {
        let win = w != 0;
        let _ = compile_fn_mir(&pm, s_mv, win);
        let mut obj2 = ob::Obj::new();
        let mut g2 = x64gen::Gen::new(&pm, &mut obj2, win);
        assert(g2.func(s_mv, false), "mv40 emission failed");
        let code2 = obj2.secs[0].bytes[0..obj2.secs[0].bytes.len()];
        verify_x64asm_decode(code2, "mv40");
        let mut at2: usize = 0;
        let mut calls2: u32 = 0;
        while at2 < code2.len() {
            line.clear();
            let len = xa::disassemble(code2, at2, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            if line.as_str().starts_with("call") {
                calls2 += 1;
            }
            at2 += len;
        }
        assert(calls2 == 0, format("expected 0 calls for 40B overlap memcpy (got {}, win={})", calls2, win).as_str());
    }
}

@test
fn mir_i128_add_sub_eq_and_tls_symaddr() {
    // Verify 128-bit `O_ADD`, `O_SUB`, `O_ICMP(eq/ne)` lower cleanly in `x64mir` with exact semantics
    // against `lir::eval` on both SysV and Win64, and TLS `O_SYMADDR` emits valid Win64/Linux local-exec code.
    let src = M"(lir ptr 8
sym @i128_arith fn global
fn @i128_arith
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = wconst.i128 0x40, 0x0
  v5 = zext.i128 v1
  v6 = shl.i128 v5, v4
  v7 = zext.i128 v0
  v8 = or.i128 v6, v7
  v9 = zext.i128 v3
  v10 = shl.i128 v9, v4
  v11 = zext.i128 v2
  v12 = or.i128 v10, v11
  v13 = add.i128 v8, v12
  v14 = sub.i128 v13, v12
  v15 = icmp.eq v14, v8
  v16 = icmp.ne v13, v8
  v17 = lshr.i128 v13, v4
  v18 = trunc.i64 v17
  v19 = trunc.i64 v13
  v20 = zext.i64 v15
  v21 = zext.i64 v16
  v22 = xor.i64 v18, v19
  v23 = add.i64 v22, v20
  v24 = add.i64 v23, v21
  ret v24
)";
    let cases: [[u64; 4]; 3] = [
        [0xFFFFFFFFFFFFFFFFu64, 1, 1, 2],
        [0x8000000000000000u64, 0, 0x8000000000000000u64, 0],
        [0x123456789ABCDEF0u64, 5, 0, 0],
    ];
    for c in 0..3usize {
        let _ = check_mir_both_abis(src, "i128_arith", cases[c][0..4]);
    }
    let tls_src = M"(lir ptr 8
sym @tl_var tls local
data @tl_var size 8 align 3 bytes 0000000000000000
sym @get_tls fn global
fn @get_tls
  sig () -> ptr
b0:
  v0 = symaddr @tl_var
  ret v0
)";
    let mut pt = parse_and_verify(tls_src);
    pt.tail = true;
    pt.omit_fp = true;
    let s_tls = pt.find_symbol("get_tls");
    for w in 0..2u32 {
        let win = w != 0;
        let _ = compile_fn_mir(&pt, s_tls, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&pt, &mut obj, win);
        assert(g.func(s_tls, false), "get_tls emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "get_tls");
    }
}

@test
fn mir_vinsert_vextract_128b() {
    // Verify 128-bit integer XMM `O_VINSERT` (`pinsrb/w/d/q`) and `O_VEXTRACT` (`pextrb/w/d/q`,
    // `movd/q`, `pshufd+movd/q`) lower cleanly in `x64mir` under both SSE4.1/AVX2 and baseline SSE2.
    let src_sse41 = M"(lir ptr 8
sym @vlanes fn global
fn @vlanes
  sig (i8, i16, i32, i64) -> i64
b0(v0: i8, v1: i16, v2: i32, v3: i64):
  v4 = wconst.v16i8 0x0, 0x0
  v5 = vinsert.3.v16i8 v4, v0
  v6 = vextract.3.i8 v5
  v7 = wconst.v8i16 0x0, 0x0
  v8 = vinsert.5.v8i16 v7, v1
  v9 = vextract.5.i16 v8
  v10 = wconst.v4i32 0x0, 0x0
  v11 = vinsert.2.v4i32 v10, v2
  v12 = vextract.2.i32 v11
  v13 = wconst.v2i64 0x0, 0x0
  v14 = vinsert.1.v2i64 v13, v3
  v15 = vextract.1.i64 v14
  v16 = zext.i64 v6
  v17 = zext.i64 v9
  v18 = zext.i64 v12
  v19 = add.i64 v16, v17
  v20 = add.i64 v19, v18
  v21 = add.i64 v20, v15
  ret v21
)";
    let mut p = parse_and_verify(src_sse41);
    p.tail = true;
    p.omit_fp = true;
    p.cpu.sse41 = true;
    let s_fn = p.find_symbol("vlanes");
    for mode in 0..2u32 {
        p.cpu.vector = if mode == 1 {
            32
        } else {
            16
        };
        for w in 0..2u32 {
            let win = w != 0;
            let _ = compile_fn_mir(&p, s_fn, win);
            let mut obj = ob::Obj::new();
            let mut g = x64gen::Gen::new(&p, &mut obj, win);
            assert(g.func(s_fn, false), "vlanes emission failed");
            let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
            verify_x64asm_decode(code, "vlanes");
        }
    }
    let src_sse2 = M"(lir ptr 8
sym @vlanes_sse2 fn global
fn @vlanes_sse2
  sig (i16, ptr) -> i64
b0(v0: i16, v1: ptr):
  v2 = wconst.v8i16 0x0, 0x0
  v3 = vinsert.4.v8i16 v2, v0
  v4 = vextract.4.i16 v3
  v5 = load.v4i32 v1 align 4
  v6 = vextract.3.i32 v5
  v7 = zext.i64 v4
  v8 = zext.i64 v6
  v9 = add.i64 v7, v8
  ret v9
)";
    let mut p2 = parse_and_verify(src_sse2);
    p2.tail = true;
    p2.omit_fp = true;
    let s2 = p2.find_symbol("vlanes_sse2");
    for w in 0..2u32 {
        let win = w != 0;
        let _ = compile_fn_mir(&p2, s2, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p2, &mut obj, win);
        assert(g.func(s2, false), "vlanes_sse2 emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "vlanes_sse2");
    }
}

@test
fn mir_vec32_load_store_wconst_splat_select() {
    // Verify 32-byte vectors (`v4i64`) lower cleanly via paired 16B XMM virtual registers in `x64mir`
    // for `O_LOAD`, `O_STORE`, `O_WCONST`, `O_SPLAT`, `O_SELECT`, and block parameters.
    let src = M"(lir ptr 8
sym @vec32_ops fn global
fn @vec32_ops
  sig (ptr, ptr, i32) -> void
b0(v0: ptr, v1: ptr, v2: i32):
  v3 = load.v4i64 v0 align 8
  v4 = wconst.v4i64 0x1, 0x2, 0x3, 0x4
  v5 = iconst.i32 0
  v6 = icmp.ne v2, v5
  v7 = select.v4i64 v6, v3, v4
  jmp b1(v7)
b1(v8: v4i64):
  v9 = vextract.2.i64 v8
  v10 = add.i64 v9, v9
  v11 = vinsert.3.v4i64 v8, v10
  v12 = vextract.3.i64 v11
  v13 = vinsert.1.v4i64 v11, v12
  store v13, v1 align 8
  ret
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    p.cpu.sse41 = true;
    p.cpu.vector = 32;
    let s_fn = p.find_symbol("vec32_ops");
    for w in 0..2u32 {
        let win = w != 0;
        let _ = compile_fn_mir(&p, s_fn, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(s_fn, false), "vec32_ops emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "vec32_ops");
    }
}

@test
fn mir_i128_ordered_icmp_mul_shifts_neg_not_and_ovf() {
    // Exercises ALL ordered 128-bit O_ICMP conditions (reg-reg + small wconst), O_MUL (general,
    // sext*sext widening, zext*zext widening), O_NEG, O_NOT, const & variable O_SHL/O_LSHR/O_ASHR,
    // and O_ADDO/O_SUBO (signed & unsigned) against `lir::eval` on both SysV and Win64.
    let src_cmp = M"(lir ptr 8
sym @i128_cmp_all fn global
fn @i128_cmp_all
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = wconst.i128 0x40, 0x0
  v5 = zext.i128 v1
  v6 = shl.i128 v5, v4
  v7 = zext.i128 v0
  v8 = or.i128 v6, v7
  v9 = zext.i128 v3
  v10 = shl.i128 v9, v4
  v11 = zext.i128 v2
  v12 = or.i128 v10, v11
  v13 = icmp.eq v8, v12
  v14 = icmp.ne v8, v12
  v15 = icmp.slt v8, v12
  v16 = icmp.sle v8, v12
  v17 = icmp.sgt v8, v12
  v18 = icmp.sge v8, v12
  v19 = icmp.ult v8, v12
  v20 = icmp.ule v8, v12
  v21 = icmp.ugt v8, v12
  v22 = icmp.uge v8, v12
  v23 = wconst.i128 0x0, 0x0
  v24 = icmp.eq v8, v23
  v25 = icmp.slt v8, v23
  v26 = wconst.i128 0xfffffffffffffffb, 0xffffffffffffffff
  v27 = icmp.sge v8, v26
  v28 = zext.i64 v13
  v29 = zext.i64 v14
  v30 = zext.i64 v15
  v31 = zext.i64 v16
  v32 = zext.i64 v17
  v33 = zext.i64 v18
  v34 = zext.i64 v19
  v35 = zext.i64 v20
  v36 = zext.i64 v21
  v37 = zext.i64 v22
  v38 = zext.i64 v24
  v39 = zext.i64 v25
  v40 = zext.i64 v27
  v41 = iconst.i64 1
  v42 = shl.i64 v29, v41
  v43 = or.i64 v28, v42
  v44 = iconst.i64 2
  v45 = shl.i64 v30, v44
  v46 = or.i64 v43, v45
  v47 = iconst.i64 3
  v48 = shl.i64 v31, v47
  v49 = or.i64 v46, v48
  v50 = iconst.i64 4
  v51 = shl.i64 v32, v50
  v52 = or.i64 v49, v51
  v53 = iconst.i64 5
  v54 = shl.i64 v33, v53
  v55 = or.i64 v52, v54
  v56 = iconst.i64 6
  v57 = shl.i64 v34, v56
  v58 = or.i64 v55, v57
  v59 = iconst.i64 7
  v60 = shl.i64 v35, v59
  v61 = or.i64 v58, v60
  v62 = iconst.i64 8
  v63 = shl.i64 v36, v62
  v64 = or.i64 v61, v63
  v65 = iconst.i64 9
  v66 = shl.i64 v37, v65
  v67 = or.i64 v64, v66
  v68 = iconst.i64 10
  v69 = shl.i64 v38, v68
  v70 = or.i64 v67, v69
  v71 = iconst.i64 11
  v72 = shl.i64 v39, v71
  v73 = or.i64 v70, v72
  v74 = iconst.i64 12
  v75 = shl.i64 v40, v74
  v76 = or.i64 v73, v75
  ret v76
)";
    let cmp_cases: [[u64; 4]; 8] = [
        [0, 0, 0, 0],
        [0xFFFFFFFFFFFFFFFFu64, 0, 0, 1],
        [0, 0x8000000000000000u64, 0xFFFFFFFFFFFFFFFFu64, 0x7FFFFFFFFFFFFFFFu64],
        [0xFFFFFFFFFFFFFFFBu64, 0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFFFFFFFFCu64, 0xFFFFFFFFFFFFFFFFu64],
        [1, 0x8000000000000000u64, 0, 0x8000000000000000u64],
        [0, 0, 0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFFFFFFFFFu64],
        [42, 7, 42, 7],
        [41, 7, 42, 7],
    ];
    for c in 0..8usize {
        let _ = check_mir_both_abis(src_cmp, "i128_cmp_all", cmp_cases[c][0..4]);
    }

    let src_ops = M"(lir ptr 8
sym @i128_mul_neg_sh fn global
fn @i128_mul_neg_sh
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = wconst.i128 0x40, 0x0
  v5 = zext.i128 v1
  v6 = shl.i128 v5, v4
  v7 = zext.i128 v0
  v8 = or.i128 v6, v7
  v9 = zext.i128 v3
  v10 = shl.i128 v9, v4
  v11 = zext.i128 v2
  v12 = or.i128 v10, v11
  v13 = mul.i128 v8, v12
  v14 = sext.i128 v0
  v15 = sext.i128 v2
  v16 = mul.i128 v14, v15
  v17 = mul.i128 v7, v11
  v18 = neg.i128 v8
  v19 = not.i128 v12
  v20 = wconst.i128 0x13, 0x0
  v21 = shl.i128 v13, v20
  v22 = lshr.i128 v16, v20
  v23 = ashr.i128 v18, v20
  v24 = wconst.i128 0x45, 0x0
  v25 = shl.i128 v17, v24
  v26 = lshr.i128 v19, v24
  v27 = ashr.i128 v18, v24
  v28 = shl.i128 v8, v11
  v29 = lshr.i128 v8, v11
  v30 = ashr.i128 v8, v11
  v31 = xor.i128 v21, v22
  v32 = xor.i128 v31, v23
  v33 = xor.i128 v32, v25
  v34 = xor.i128 v33, v26
  v35 = xor.i128 v34, v27
  v36 = xor.i128 v35, v28
  v37 = xor.i128 v36, v29
  v38 = xor.i128 v37, v30
  v39 = lshr.i128 v38, v4
  v40 = trunc.i64 v39
  v41 = trunc.i64 v38
  v42 = xor.i64 v40, v41
  ret v42
)";
    let op_cases: [[u64; 4]; 7] = [
        [0, 0, 0, 0],
        [1, 0, 1, 0],
        [0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFFFFFFFFFu64, 63, 2],
        [0x8000000000000000u64, 0x8000000000000000u64, 64, 0xFFFFFFFFFFFFFFFDu64],
        [0x123456789ABCDEF0u64, 0xFEDCBA9876543210u64, 65, 5],
        [0xDEADBEEFCAFEBABEu64, 0x8000000000000001u64, 127, 0x7FFFFFFFFFFFFFFFu64],
        [0x7FFFFFFFFFFFFFFFu64, 0, 0, 0x8000000000000000u64],
    ];
    for c in 0..7usize {
        let _ = check_mir_both_abis(src_ops, "i128_mul_neg_sh", op_cases[c][0..4]);
    }

    let src_br = M"(lir ptr 8
sym @i128_br_sel fn global
fn @i128_br_sel
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = wconst.i128 0x40, 0x0
  v5 = zext.i128 v1
  v6 = shl.i128 v5, v4
  v7 = zext.i128 v0
  v8 = or.i128 v6, v7
  v9 = zext.i128 v3
  v10 = shl.i128 v9, v4
  v11 = zext.i128 v2
  v12 = or.i128 v10, v11
  v13 = icmp.slt v8, v12
  v14 = select.i64 v13, v0, v2
  v15 = select.i64 v13, v1, v3
  br v13, b1(v14), b2(v15)
b1(v16: i64):
  v17 = icmp.ugt v8, v12
  br v17, b3, b4
b2(v18: i64):
  ret v18
b3:
  v19 = add.i64 v16, v1
  ret v19
b4:
  v20 = sub.i64 v16, v3
  ret v20
)";
    let br_cases: [[u64; 4]; 5] = [
        [0, 0x8000000000000000u64, 0, 0],
        [0xFFFFFFFFFFFFFFFFu64, 0, 0, 1],
        [100, 2, 50, 1],
        [0, 0, 0, 0],
        [5, 0xFFFFFFFFFFFFFFFFu64, 6, 0xFFFFFFFFFFFFFFFFu64],
    ];
    for c in 0..5usize {
        let _ = check_mir_both_abis(src_br, "i128_br_sel", br_cases[c][0..4]);
    }
}

@test
fn mir_bmi1_bmi2_and_32bit_mul_lea() {
    // Verify BMI1 (`blsr`, `blsi`, `blsmsk`, `andn`), BMI2 (`shlx`, `shrx`, `sarx`, `rorx`), and
    // 32-bit `O_MUL` by 3/5/9 -> `leal` match `lir::eval` bit-for-bit in the MIR simulator and emit
    // valid x86-64 VEX machine code on both SysV and Win64.
    let src = M"(lir ptr 8
sym @bmi_ops fn global
fn @bmi_ops
  sig (i64, i64, i64, i32) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i32):
  v4 = iconst.i64 1
  v5 = sub.i64 v0, v4
  v6 = and.i64 v0, v5
  v7 = iconst.i64 0
  v8 = sub.i64 v7, v0
  v9 = and.i64 v0, v8
  v10 = sub.i64 v1, v4
  v11 = xor.i64 v1, v10
  v12 = not.i64 v0
  v13 = and.i64 v12, v1
  v14 = shl.i64 v6, v2
  v15 = lshr.i64 v9, v2
  v16 = ashr.i64 v11, v2
  v17 = iconst.i64 13
  v18 = iconst.i64 51
  v19 = shl.i64 v13, v17
  v20 = lshr.i64 v13, v18
  v21 = or.i64 v19, v20
  v22 = iconst.i32 3
  v23 = mul.i32 v3, v22
  v24 = iconst.i32 5
  v25 = mul.i32 v23, v24
  v26 = iconst.i32 9
  v27 = mul.i32 v25, v26
  v28 = zext.i64 v27
  v29 = xor.i64 v14, v15
  v30 = xor.i64 v29, v16
  v31 = xor.i64 v30, v21
  v32 = add.i64 v31, v28
  ret v32
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    p.cpu.bmi1 = true;
    p.cpu.bmi2 = true;
    let sym = p.find_symbol("bmi_ops");
    let cases: [[u64; 4]; 5] = [
        [0, 0, 0, 0],
        [0x123456789ABCDEF0u64, 0xFEDCBA9876543210u64, 7, 17],
        [0x8000000000000000u64, 0x7FFFFFFFFFFFFFFFu64, 63, 0xFFFFFFFFu64],
        [0xFFFFFFFFFFFFFFFFu64, 0x00FF00FF00FF00FFu64, 1, 123456],
        [0x0000000000000040u64, 0x0000000000000080u64, 19, 999],
    ];
    for w in 0..2u32 {
        let win = w != 0;
        let cf = compile_fn_mir(&p, sym, win);
        let mut has_shx = false;
        let mut has_andn = false;
        let mut has_blsr = false;
        let mut has_rorx = false;
        for ii in 0..cf.mf.insts.len() {
            let ins = cf.mf.insts[ii];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::MI_SHX {
                if ins.sub == m::SHX_ANDN {
                    has_andn = true;
                } else {
                    has_shx = true;
                }
            } else if ins.op == m::MI_BIT {
                if ins.sub == m::BIT_BLSR {
                    has_blsr = true;
                } else if ins.sub == m::BIT_RORX {
                    has_rorx = true;
                }
            }
        }
        assert(has_shx && has_andn && has_blsr && has_rorx, format("expected BMI1/BMI2 MIR ops (win={})", win).as_str());
        let mut fns = Vector::<CompiledFn>::new();
        fns.push(cf);
        for c in 0..5usize {
            let mut ev = lev::Eval::new(&p);
            let er = ev.run(sym, cases[c][0..4]);
            assert(er.kind == lev::EV_OK, format("bmi_ops eval failed (case={})", c).as_str());
            let mut sim = Sim::new(win);
            sim.init_package(&p, &fns);
            let sr = sim.run_entry(&fns, 0, cases[c][0..4]);
            assert(sr.is_some(), format("bmi_ops sim failed (win={} case={}): {}", win, c, sim.err).as_str());
            assert_eq(sr.unwrap(), er.value);
        }
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(sym, false), "bmi_ops emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "bmi_ops");
    }
}

@test
fn mir_zext64_of_trunc32_preserves_zero_extension_when_src_lives() {
    // Regression: `already_zext` must never elide `zext.i64` over `trunc.i32`, shift-by-0, or
    // `mulo.u32`, because `MI_COPY(sz=4)` may be coalesced away by `greedy_ra`, leaking dirty
    // upper 32 bits of a live 64-bit source into 64-bit consumers.
    let src = M"(lir ptr 8
sym @packed_zext fn global
fn @packed_zext
  sig (i64, i32, i32) -> i64
b0(v0: i64, v1: i32, v2: i32):
  v3 = trunc.i32 v0
  v4 = zext.i64 v3
  v5 = iconst.i64 5
  v6 = add.i64 v4, v5
  v7 = iconst.i32 0
  v8 = shl.i32 v3, v7
  v9 = zext.i64 v8
  v10, v11 = mulo.u.i32 v1, v2
  v12 = zext.i64 v10
  v13 = iconst.i64 32
  v14 = lshr.i64 v0, v13
  v15 = add.i64 v6, v9
  v16 = add.i64 v15, v12
  v17 = add.i64 v16, v14
  ret v17
)";
    let cases: [[u64; 3]; 4] = [
        [0x7500000500000010u64, 0x10000u64, 0x10001u64],
        [0xFFFFFFFF00000000u64, 0xFFFFFFFFu64, 0xFFFFFFFFu64],
        [0x0000000180000007u64, 7u64, 9u64],
        [0xDEADBEEFCAFEBABEu64, 0x80000000u64, 2u64],
    ];
    for c in 0..4usize {
        let _ = check_mir_both_abis(src, "packed_zext", cases[c][0..3]);
    }
}

@test
fn mir_bit_test_bt_rr_and_bt_ri_and_mem_fb_cache() {
    // 1. `(word >> (bit & 63)) & 1 != 0`, `(word & (1 << bit)) != 0`, `(word >> 37) & 1 != 0`,
    // and `x & 0xFFFFFFFF` -> `MI_BT_RR`, `MI_BT_RI`, and `MI_MOVZX(4, 8)`.
    let bt_src = M"(lir ptr 8
sym @bt_ops fn global
fn @bt_ops
  sig (i64, i32, i64) -> i64
b0(v0: i64, v1: i32, v2: i64):
  v3 = iconst.i32 63
  v4 = and.i32 v1, v3
  v5 = zext.i64 v4
  v6 = lshr.i64 v0, v5
  v7 = iconst.i64 1
  v8 = and.i64 v6, v7
  v9 = iconst.i64 0
  v10 = icmp.ne v8, v9
  br v10, b1, b2
b1:
  v11 = zext.i64 v1
  v12 = shl.i64 v7, v11
  v13 = and.i64 v2, v12
  v14 = icmp.eq v13, v9
  v15 = iconst.i64 100
  v16 = iconst.i64 200
  v17 = select.i64 v14, v15, v16
  jmp b3(v17)
b2:
  v18 = iconst.i64 37
  v19 = lshr.i64 v0, v18
  v20 = and.i64 v19, v7
  v21 = icmp.ne v20, v9
  v22 = iconst.i64 300
  v23 = iconst.i64 400
  v24 = select.i64 v21, v22, v23
  jmp b3(v24)
b3(v25: i64):
  v26 = iconst.i64 4294967295
  v27 = and.i64 v0, v26
  v28 = add.i64 v25, v27
  ret v28
)";
    let bt_cases: [[u64; 3]; 5] = [
        [0x0000002000000005u64, 0u64, 0x1u64],
        [0x0000002000000005u64, 2u64, 0x0u64],
        [0x0000002000000005u64, 1u64, 0x2u64],
        [0x0000000000000005u64, 1u64, 0x0u64],
        [0x8000000012345678u64, 63u64, 0x8000000000000000u64],
    ];
    for c in 0..5usize {
        let _ = check_mir_both_abis(bt_src, "bt_ops", bt_cases[c][0..3]);
    }
    // Verify `MI_BT_RR` and `MI_BT_RI` were actually emitted and decode cleanly.
    let pk = parse_and_verify(bt_src);
    let bt_sym = pk.find_symbol("bt_ops");
    assert(bt_sym != NONE);
    let cf = compile_fn_mir(&pk, bt_sym, false);
    verify_x64asm_decode(&cf.code.b, "bt_ops");
    let mut has_bt_rr = false;
    let mut has_bt_ri = false;
    for i in 0..cf.mf.insts.len() {
        let ins = cf.mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if ins.op == m::MI_BT_RR {
            has_bt_rr = true;
        }
        if ins.op == m::MI_BT_RI {
            has_bt_ri = true;
        }
    }
    assert(has_bt_rr);
    assert(has_bt_ri);

    // 2. 6-arg Win64 incoming stack-arg (`MEM_FB`) caching across single-pred blocks.
    let fb_src = M"(lir ptr 8
sym @fb_cache fn global
fn @fb_cache
  sig (i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64):
  v6 = icmp.eq v0, v4
  br v6, b1, b3
b1:
  v7 = icmp.ne v1, v4
  br v7, b2, b3
b2:
  v8 = add.i64 v4, v5
  v9 = add.i64 v8, v2
  ret v9
b3:
  v10 = add.i64 v4, v3
  v11 = add.i64 v10, v5
  ret v11
)";
    let fb_cases: [[u64; 6]; 3] = [[10, 20, 30, 40, 10, 50], [10, 10, 30, 40, 10, 50], [99, 20, 30, 40, 10, 50]];
    for c in 0..3usize {
        let _ = check_mir_both_abis(fb_src, "fb_cache", fb_cases[c][0..6]);
    }
}

@test
fn mir_tls_storei_uses_tpoff_and_bit_hi8_never_encodes_rex_high_byte() {
    // 1. Constant store to local-exec Linux TLS (`SK_TLS`) must emit `fs:` + `R_TPOFF32`, never `R_PC32`.
    let tls_src = M"(lir ptr 8
sym @tls_flag tls local
data @tls_flag size 1 align 1
sym @set_tls fn global
fn @set_tls
  sig () -> void
b0:
  v0 = symaddr @tls_flag
  v1 = iconst.i8 1
  store v1, v0 align 0
  ret
)";
    let pk = parse_and_verify(tls_src);
    let sym = pk.find_symbol("set_tls");
    assert(sym != NONE);
    let mut obj = ob::Obj::new();
    let mut gx = x64gen::Gen::new(&pk, &mut obj, false);
    assert(gx.func(sym, false), "set_tls x64gen failed");
    let mut saw_tpoff = false;
    let mut saw_pc32 = false;
    for r in 0..obj.rels.len() {
        let rk = obj.rels[r].kind;
        if rk == x::R_TPOFF32 {
            saw_tpoff = true;
        }
        if rk == x::R_PC32 {
            saw_pc32 = true;
        }
    }
    assert(saw_tpoff, "TLS constant store must emit R_TPOFF32");
    assert(!saw_pc32, "TLS constant store must not emit R_PC32");
    let mut has_fs = false;
    for b in 0..obj.secs[0].bytes.len() {
        if obj.secs[0].bytes[b] == 0x64 {
            has_fs = true;
        }
    }
    assert(has_fs, "TLS constant store must emit fs: prefix (0x64)");

    // 2. `(x >> 8) & 255` (`BIT_HI8`) must never emit `[REX] 0F B6 C4..C7` (which decodes as spl/bpl/sil/dil).
    let hi8_src = M"(lir ptr 8
sym @hi8_many fn global
fn @hi8_many
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 8
  v5 = iconst.i64 255
  v6 = lshr.i64 v0, v4
  v7 = and.i64 v6, v5
  v8 = lshr.i64 v1, v4
  v9 = and.i64 v8, v5
  v10 = lshr.i64 v2, v4
  v11 = and.i64 v10, v5
  v12 = lshr.i64 v3, v4
  v13 = and.i64 v12, v5
  v14 = add.i64 v0, v1
  v15 = add.i64 v2, v3
  v16 = add.i64 v7, v9
  v17 = add.i64 v11, v13
  v18 = add.i64 v14, v15
  v19 = add.i64 v16, v17
  v20 = add.i64 v18, v19
  ret v20
)";
    let hpk = parse_and_verify(hi8_src);
    let hsym = hpk.find_symbol("hi8_many");
    for w in 0..2usize {
        let cf = compile_fn_mir(&hpk, hsym, w == 1);
        verify_x64asm_decode(&cf.code.b, "hi8_many");
        let bs = &cf.code.b;
        for bi in 0..bs.len() {
            if bi + 3 < bs.len() && (bs[bi] & 0xF0) == 0x40 && bs[bi + 1] == 0x0F && bs[bi + 2] == 0xB6 && (bs[bi + 3] & 0xC0) == 0xC0 {
                let rm = bs[bi + 3] & 7;
                assert(rm < 4, "REX + 0F B6 with rm=4..7 reads spl/bpl/sil/dil, not ah/ch/dh/bh");
            }
        }
    }
    let hargs: [u64; 4] = [0x112233u64, 0x445566u64, 0x778899u64, 0xAABBCCu64];
    let _ = check_mir_both_abis(hi8_src, "hi8_many", hargs[0..4]);
}

@test
fn mir_sse2_unaligned_vec_load_not_folded_into_alu() {
    // Legacy SSE2 memory-operand vector ALU (`pxor [mem], xmm`) raises #GP on unaligned addresses;
    // unaligned `load.v16i8` must stay a separate `movdqu` load under SSE2 (`!cfg.avx`), while
    // 16-byte aligned (`align 4`) loads may fold into `pxor [mem], xmm`.
    let unaligned_src = M"(lir ptr 8
sym @xor_unaligned fn global
fn @xor_unaligned
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i8 v0 align 0
  v4 = load.v16i8 v1 align 0
  v5 = xor.v16i8 v3, v4
  store v5, v2 align 0
  ret
)";
    let mut pk = parse_and_verify(unaligned_src);
    pk.tail = true;
    pk.omit_fp = true;
    let sym = pk.find_symbol("xor_unaligned");
    for w in 0..2usize {
        let cf = compile_fn_mir(&pk, sym, w == 1);
        let code = cf.code.b[0..cf.code.b.len()];
        verify_x64asm_decode(code, "xor_unaligned");
        let mut at: usize = 0;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            let s = line.as_str();
            assert(
                !(s.starts_with("pxor ") && s.contains("(")),
                format("SSE2 unaligned load folded into pxor memory operand: {}", s).as_str(),
            );
            at += len;
        }
    }
}

@test
fn mir_sys_cpuid_preserves_r11_out_ptr() {
    // `SYS_CPUID` uses `r11` to preserve callee-saved `rbx` across `cpuid`. When `out_ptr` (`ins.src0`)
    // is allocated to `r11`, `x64mir_emit` must move it to `r10` BEFORE `mov r11, rbx`, never storing
    // cpuid results through `(%r11)`.
    let src = M"(lir ptr 8
sym @cpuid_many fn global
fn @cpuid_many
  sig (i64, i64, i64, i64, i64, i64, i32, i32) -> i64
  slot s0 size 16 align 2
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i32, v7: i32):
  v8 = slotaddr s0
  sys.cpuid v8, v6, v7
  v9 = load.i32 v8 align 2
  v10 = zext.i64 v9
  v11 = add.i64 v0, v1
  v12 = add.i64 v11, v2
  v13 = add.i64 v12, v3
  v14 = add.i64 v13, v4
  v15 = add.i64 v14, v5
  v16 = add.i64 v15, v10
  ret v16
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    let sym = pk.find_symbol("cpuid_many");
    for w in 0..2usize {
        let cf = compile_fn_mir(&pk, sym, w == 1);
        let code = cf.code.b[0..cf.code.b.len()];
        verify_x64asm_decode(code, "cpuid_many");
        let mut at: usize = 0;
        let mut line = String::new();
        let mut saw_cpuid = false;
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            let s = line.as_str();
            if s == "cpuid" {
                saw_cpuid = true;
            }
            if saw_cpuid {
                assert(!s.contains("(%r11)"), format("cpuid stored through clobbered r11: {}", s).as_str());
            }
            at += len;
        }
        assert(saw_cpuid, "cpuid emitted");
    }
}

@test
fn mir_xmm_zero_preserves_nonzero_high_qword_128b_const() {
    // A 128-bit `MI_FP_MOVI` whose low 64 bits are 0 and high 64 bits are non-zero (e.g.
    // `[0, 0, 2, 2]` in `simd_sort_small_v2`) must NOT mark `xmm_zero`: a copy from it must not
    // become `MI_FP_MOVI 0` (`xorps`), and a subsequent all-zero `MI_FP_MOVI` must not be deleted.
    let mut mf = m::MirFn::new();
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: false,
        cpu: Cpu::none(),
        fb: x::IN,
        max_align: 16,
    };
    let i_nz = mf.push_imm(0);
    let _ = mf.push_imm(0x0000000200000002i64);
    let mut ins0 = m::minit(m::MI_FP_MOVI, 16);
    ins0.dst = m::FP_BASE;
    ins0.imm_idx = i_nz;
    ins0.fl = m::MIF_FP | m::MIF_REMAT;
    mf.insts.push(ins0);
    // Keep `xmm6` busy before `ins1` so backward copy retargeting cannot fold `ins0` into `xmm6`.
    let mut use6 = m::minit(m::MI_FP_STORE, 16);
    use6.src0 = m::FP_BASE + 6;
    use6.base = m::MEM_RSP;
    use6.disp = 16;
    use6.fl = m::MIF_FP | m::MIF_VOLATILE;
    mf.insts.push(use6);
    let mut ins1 = m::minit(m::MI_COPY, 16);
    ins1.dst = m::FP_BASE + 6;
    ins1.src0 = m::FP_BASE;
    ins1.fl = m::MIF_FP;
    mf.insts.push(ins1);
    let mut keep = m::minit(m::MI_FP_STORE, 16);
    keep.src0 = m::FP_BASE;
    keep.base = m::MEM_RSP;
    keep.disp = 0;
    keep.fl = m::MIF_FP | m::MIF_VOLATILE;
    mf.insts.push(keep);
    let i_z = mf.push_imm(0);
    let _ = mf.push_imm(0);
    let mut ins2 = m::minit(m::MI_FP_MOVI, 16);
    ins2.dst = m::FP_BASE;
    ins2.imm_idx = i_z;
    ins2.fl = m::MIF_FP | m::MIF_REMAT;
    mf.insts.push(ins2);
    let mut ret = m::minit(m::MI_RET, 0);
    ret.src0 = m::FP_BASE + 6;
    ret.src1 = m::FP_BASE;
    mf.insts.push(ret);
    mf.ret_mask = 1u64 << m::FP_BASE | 1u64 << m::FP_BASE + 6;
    mf.blocks.push(
        m::MBlock { lo: 0, hi: 6, succ0: m::NONE_BLK, succ1: m::NONE_BLK, lir_blk: 0, freq: 1, loop_depth: 0, flags: 0 },
    );
    emit::post_ra_opt(&mut mf, &cfg);
    assert(
        mf.insts[2].op == m::MI_COPY && (mf.insts[2].fl & m::MIF_DEAD) == 0,
        format("128b [0, nz] inst2 op={} fl={} imm={}", mf.insts[2].op, mf.insts[2].fl, mf.insts[2].imm_idx).as_str(),
    );
    assert((mf.insts[4].fl & m::MIF_DEAD) == 0, "subsequent all-zero load after [0, nz] was wrongly deleted");
}

@test
fn mir_vop_mask_unsigned_cmp_does_not_clobber_sv0() {
    // `emit_vop_mask` calls `emit_vcmp_reg(..., rd = SV0, rx, ry)`. For unsigned integer compares
    // (`C_ULT..C_UGE`), `emit_vcmp_reg` must NOT splat the sign-bit flip mask into `SV0` (which
    // `rd = SV0` immediately overwrites, turning `vpcmpgtd` into `vpcmpgtd %xmm3, %xmm3, %xmm3`).
    let src = M"(lir ptr 8
sym @u32_gt_mask fn global
fn @u32_gt_mask
  sig (v4i32, v4i32) -> i8
b0(v0: v4i32, v1: v4i32):
  v2 = vop.gt.i8 (v0, v1)
  ret v2
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    pk.cpu.vector = 32;
    pk.cpu.sse41 = true;
    let sym = pk.find_symbol("u32_gt_mask");
    for w in 0..2usize {
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&pk, &mut obj, w == 1);
        assert(g.func(sym, false), format("u32_gt_mask compile failed (win={})", w == 1).as_str());
        let sec = &obj.secs[ob::S_TEXT as usize];
        let code = sec.bytes[0..sec.bytes.len()];
        verify_x64asm_decode(code, "u32_gt_mask");
        let mut at: usize = 0;
        let mut line = String::new();
        let mut saw_cmp = false;
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            let s = line.as_str();
            if s.contains("pcmpgtd") {
                saw_cmp = true;
                assert(!s.contains("%xmm3, %xmm3, %xmm3"), format("SV0 clobber in unsigned vcmp: {}", s).as_str());
            }
            at += len;
        }
        assert(saw_cmp, "expected vpcmpgtd");
    }
}

@test
fn mir_win64_ymm_saves_xmm6_xmm15_csrs() {
    // Regression test: on Win64, a function that uses 256-bit YMM vectors (`mf.uses_ymm = true`)
    // MUST still save and restore the low 128 bits of any written `xmm6..xmm15` (`fp_callee`),
    // rather than treating them as caller-saved.
    let src = M"(lir ptr 8
sym @ymm_csr fn global
fn @ymm_csr
  sig (ptr, ptr, ptr, ptr, ptr) -> i64
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr, v4: ptr):
  v5 = load.v8i32 v0 align 0
  v6 = load.v8i32 v1 align 0
  v7 = load.v8i32 v2 align 0
  v8 = load.v8i32 v3 align 0
  v9 = add.v8i32 v5, v6
  v10 = add.v8i32 v6, v7
  v11 = add.v8i32 v7, v8
  v12 = add.v8i32 v8, v5
  v13 = xor.v8i32 v9, v10
  v14 = xor.v8i32 v11, v12
  v15 = add.v8i32 v13, v5
  v16 = add.v8i32 v14, v6
  v17 = add.v8i32 v15, v7
  v18 = add.v8i32 v16, v8
  v19 = add.v8i32 v17, v9
  v20 = add.v8i32 v18, v10
  v21 = add.v8i32 v19, v11
  v22 = add.v8i32 v20, v12
  v23 = add.v8i32 v21, v22
  store v23, v4 align 0
  v24 = iconst.i64 0
  ret v24
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    pk.cpu.vector = 32;
    pk.cpu.sse41 = true;
    let sym = pk.find_symbol("ymm_csr");
    let mut obj = ob::Obj::new();
    let mut g = x64gen::Gen::new(&pk, &mut obj, true);
    assert(g.func(sym, false), "ymm_csr win64 compile failed");
    assert((g.cr.csr & 0xFFC00000u64) != 0, "expected ymm_csr to save allocated Win64 xmm6..xmm15 CSRs");
}

@test
fn mir_vunzip_sse_i16_clobbers_sv0() {
    // Regression test: SSE2 `O_VUNZIP` on 8-bit/16-bit lanes (`eb < 4`) always uses `SV0` (`xmm3`)
    // as scratch for `packssdw`/`packsswb`. `x64mir_isel` must declare `CLOB_V1` + `MIF_EARLY_CLOB`
    // so `greedy_ra` never keeps another live vector in `xmm3` across `O_VUNZIP` (which previously
    // corrupted `emit__sort_big_first` on Linux and Windows x86-64).
    let src = M"(lir ptr 8
sym @vunzip_u16 fn global
fn @vunzip_u16
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.v8i16 v0 align 0
  v3 = load.v8i16 v0 +16 align 0
  v4 = load.v8i16 v0 +32 align 0
  v5 = load.v8i16 v0 +48 align 0
  v6 = load.v8i16 v0 +64 align 0
  v7 = load.v8i16 v0 +80 align 0
  v8 = load.v8i16 v0 +96 align 0
  v9 = load.v8i16 v0 +112 align 0
  v10 = vunzip.v8i16 v2, v3
  v11 = vunzip.v8i16 v4, v5
  v12 = vunzip.odd.v8i16 v6, v7
  v13 = vunzip.odd.v8i16 v8, v9
  v14 = vunzip.v8i16 v10, v11
  v15 = vunzip.v8i16 v12, v13
  v16 = add.v8i16 v14, v15
  store v16, v1 align 0
  v17 = iconst.i64 0
  ret v17
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    pk.cpu.vector = 16;
    pk.cpu.sse41 = false;
    let sym = pk.find_symbol("vunzip_u16");
    for w in 0..2usize {
        let win = w == 1;
        let cf = compile_fn_mir(&pk, sym, win);
        // Every `MI_SIMD` `MS_VUNZIP` on `v8i16` must declare `CLOB_V1` (bit `FP_BASE + 3`)
        // and no `MS_VUNZIP` input may be allocated to `xmm3` (`FP_BASE + 3`).
        let sv0 = m::FP_BASE + 3;
        let mut saw_vunzip = false;
        for i in 0..cf.mf.insts.len() {
            let ins = cf.mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 || ins.op != m::MI_SIMD {
                continue;
            }
            let ms = cf.mf.simds[ins.imm_idx as usize];
            if ms.kind == m::MS_VUNZIP {
                saw_vunzip = true;
                assert((ms.clob & 1u64 << sv0 as u64) != 0, "MS_VUNZIP v8i16 must clobber SV0 (xmm3)");
                assert(ins.dst != sv0 && ins.src0 != sv0 && ins.src1 != sv0, "MS_VUNZIP v8i16 operand aliased SV0");
            }
        }
        assert(saw_vunzip, "expected MS_VUNZIP");
    }
}

@test
fn mir_vextract_sse2_pair_low_and_high_lanes() {
    // Regression test: SSE2 256-bit pair `O_VEXTRACT` must not underflow `raw_lane - half` when
    // extracting a low-half lane (`lane < half`), and must decode cleanly on both SysV and Win64.
    let src = M"(lir ptr 8
sym @vext_pair fn global
fn @vext_pair
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.v4i64 v0 align 0
  v2 = vextract.0.i64 v1
  v3 = vextract.1.i64 v1
  v4 = vextract.2.i64 v1
  v5 = vextract.3.i64 v1
  v6 = add.i64 v2, v3
  v7 = add.i64 v4, v5
  v8 = add.i64 v6, v7
  v9 = load.v8f32 v0 align 0
  v10 = vextract.0.f32 v9
  v11 = vextract.4.f32 v9
  v12 = fadd.f32 v10, v11
  v13 = fptosi.i64 v12
  v14 = add.i64 v8, v13
  ret v14
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    pk.cpu.vector = 16;
    pk.cpu.sse41 = false;
    let sym = pk.find_symbol("vext_pair");
    for w in 0..2usize {
        let win = w == 1;
        let _ = compile_fn_mir(&pk, sym, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&pk, &mut obj, win);
        assert(g.func(sym, false), "vext_pair emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "vext_pair");
    }
}

@test
fn mir_bit_btc_ri_preserves_tied_src_before_copy_ret() {
    // Regression test: `MI_BIT(BIT_BTC_RI)` is a tied read-modify-write (`btc dst, imm8`).
    // Pass 3 backward copy-destination retargeting and `can_rewrite_read_reg` must never retarget
    // `BIT_BTC_RI`'s `dst` independently of `src0` (which previously turned `movq %r9, %rax;
    // btcq $63, %rax` into a bare `btcq $63, %rax` operating on uninitialized `%rax`).
    let src = M"(lir ptr 8
sym @flip_sign64 fn global
fn @flip_sign64
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 5
  v5 = icmp.eq v1, v4
  br v5, b1, b2
b1:
  v6 = iconst.i64 -9223372036854775808
  v7 = xor.i64 v3, v6
  ret v7
b2:
  v8 = add.i64 v0, v2
  ret v8
)";
    let _ = check_mir_both_abis(src, "flip_sign64", [1, 5, 2, 0x4034_0000_0000_0000u64]);
    let _ = check_mir_both_abis(src, "flip_sign64", [1, 5, 2, 0u64]);
    let _ = check_mir_both_abis(src, "flip_sign64", [7, 1, 9, 0x1234u64]);
}

@test
fn mir_narrow_i16_sub_no_flag_reuse_and_idiv_early_clob() {
    // Regression for narrow `i16` `O_SUB` flag reuse (`abs_diff` on signed `i16`):
    // `sub.i16` emits a 32-bit `subl` on zero-extended operands, so a following signed `icmp.slt`
    // MUST emit its own 16-bit `cmpw` rather than reusing `subl`'s flags.
    // Also tests `urem.i32` (`MI_IDIV`) under `greedy_ra::verify_code` (`fix_rd=RAX`, `RAF_EARLY_CLOB`).
    let src = M"(lir ptr 8
sym @narrow_sub_and_urem fn global
fn @narrow_sub_and_urem
  sig (i16, i16, i32, i32) -> i64
b0(v0: i16, v1: i16, v2: i32, v3: i32):
  v4 = sub.i16 v0, v1
  v5 = sub.i16 v1, v0
  v6 = icmp.slt v0, v1
  v7 = select.i16 v6, v5, v4
  v8 = zext.i64 v7
  v9 = urem.i32 v2, v3
  v10 = zext.i64 v9
  v11 = add.i64 v8, v10
  ret v11
)";
    // a = -8i16 (0xFFF8), b = 7i16 -> |(-8) - 7| = 15; 100u32 % 7u32 = 2 -> 17.
    let _ = check_mir_both_abis(src, "narrow_sub_and_urem", [0xFFF8u64, 7u64, 100u64, 7u64]);
    let _ = check_mir_both_abis(src, "narrow_sub_and_urem", [7u64, 0xFFF8u64, 100u64, 7u64]);
    let _ = check_mir_both_abis(src, "narrow_sub_and_urem", [0x8000u64, 0x7FFFu64, 100u64, 7u64]);
}

@test
fn mir_bmi1_andn_shift_mask_and_subcluster_switch() {
    // Regression for BMI1 `ANDN` vs shift-count-mask pass ordering:
    // `O_SHL(x, O_ZEXT(O_AND(O_NOT(s), 63)))` under `bmi1 + bmi2` must elide `& 63` without
    // leaving `O_NOT` skipped (`NO_REG` in `MI_SHX.src1`).
    let sh_src = M"(lir ptr 8
sym @shx_not_mask fn global
fn @shx_not_mask
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = not.i32 v1
  v3 = iconst.i32 63
  v4 = and.i32 v2, v3
  v5 = zext.i64 v4
  v6 = shl.i64 v0, v5
  ret v6
)";
    let mut p = parse_and_verify(sh_src);
    p.cpu.bmi1 = true;
    p.cpu.bmi2 = true;
    p.cpu.vector = 32;
    verify_elf_coff_objects(&p);
    let _ = check_mir_both_abis(sh_src, "shx_not_mask", [0x123456789ABCDEF0u64, 5u64]);
    let _ = check_mir_both_abis(sh_src, "shx_not_mask", [1u64, 63u64]);

    // Regression for sparse switch containing a dense sub-cluster (`10..=17` + outliers `0`, `200`, `900`):
    // exercises `emit_switch_tree` sub-cluster jump table and single-compare binary split.
    let sw_src = M"(lir ptr 8
sym @subcluster_sw fn global
fn @subcluster_sw
  sig (i64) -> i64
b0(v0: i64):
  switch v0 [0 -> b1, 10 -> b2, 11 -> b3, 12 -> b4, 13 -> b5, 14 -> b6, 15 -> b7, 16 -> b8, 17 -> b9, 200 -> b10, 900 -> b11] else b12
b1:
  v1 = iconst.i64 101
  ret v1
b2:
  v2 = iconst.i64 110
  ret v2
b3:
  v3 = iconst.i64 111
  ret v3
b4:
  v4 = iconst.i64 112
  ret v4
b5:
  v5 = iconst.i64 113
  ret v5
b6:
  v6 = iconst.i64 114
  ret v6
b7:
  v7 = iconst.i64 115
  ret v7
b8:
  v8 = iconst.i64 116
  ret v8
b9:
  v9 = iconst.i64 117
  ret v9
b10:
  v10 = iconst.i64 200
  ret v10
b11:
  v11 = iconst.i64 900
  ret v11
b12:
  v12 = iconst.i64 999
  ret v12
)";
    for k in [0u64, 1u64, 9u64, 10u64, 13u64, 17u64, 18u64, 200u64, 500u64, 900u64] {
        let _ = check_mir_both_abis(sw_src, "subcluster_sw", [k]);
    }
}

@test
fn mir_bitset_switch_bt_short_circuit() {
    // Ranged bitset switch `O_BR(O_AND(O_ICMP(ule, x, 5), O_TRUNC(O_LSHR(0x26, x & 63))))` and
    // unranged `O_BR(O_AND(O_TRUNC(O_LSHR(mask, x)), 1))` must short-circuit via `MI_BT_RR` with
    // zero `MI_SHIFT_CL` (`shrq %cl`) instructions.
    let src = M"(lir ptr 8
sym @ranged_bt fn global
sym @unranged_bt fn global
fn @ranged_bt
  sig (i8) -> i64
b0(v0: i8):
  v1 = zext.i64 v0
  v2 = iconst.i64 63
  v3 = and.i64 v1, v2
  v4 = iconst.i64 38
  v5 = lshr.i64 v4, v3
  v6 = trunc.i8 v5
  v7 = iconst.i8 5
  v8 = icmp.ule v0, v7
  v9 = and.i8 v8, v6
  br v9, b1, b2
b1:
  v10 = iconst.i64 111
  ret v10
b2:
  v11 = iconst.i64 222
  ret v11
fn @unranged_bt
  sig (i8) -> i64
b0(v0: i8):
  v1 = zext.i64 v0
  v2 = iconst.i64 1099511627814
  v3 = lshr.i64 v2, v1
  v4 = trunc.i8 v3
  v5 = iconst.i8 1
  v6 = and.i8 v4, v5
  br v6, b1, b2
b1:
  v7 = iconst.i64 7
  ret v7
b2:
  v8 = iconst.i64 9
  ret v8
)";
    let pk = parse_and_verify(src);
    for wi in 0..2u32 {
        let win = wi == 1;
        for name in ["ranged_bt", "unranged_bt"] {
            let sym = pk.find_symbol(name);
            assert(sym != NONE);
            let cf = compile_fn_mir(&pk, sym, win);
            verify_x64asm_decode(&cf.code.b, name);
            let mut has_bt = false;
            let mut has_shcl = false;
            for i in 0..cf.mf.insts.len() {
                let ins = cf.mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if ins.op == m::MI_BT_RR {
                    has_bt = true;
                }
                if ins.op == m::MI_SHIFT_CL {
                    has_shcl = true;
                }
            }
            assert(has_bt, "bitset switch must emit MI_BT_RR");
            assert(!has_shcl, "bitset switch must not emit variable shift-by-cl");
        }
    }
    let r_cases: [u64; 10] = [0, 1, 2, 3, 4, 5, 6, 33, 65, 255];
    for c in r_cases {
        let args: [u64; 1] = [c];
        let _ = check_mir_both_abis(src, "ranged_bt", args[0..1]);
    }
    let u_cases: [u64; 8] = [0, 1, 2, 5, 39, 40, 41, 63];
    for c in u_cases {
        let args: [u64; 1] = [c];
        let _ = check_mir_both_abis(src, "unranged_bt", args[0..1]);
    }
}

@test
fn avx512_k1_cache_invalidates_across_intervening_vcmp() {
    let src = M"(lir ptr 8
sym @k1_clobber fn global
fn @k1_clobber
  sig (ptr, ptr, ptr) -> i64
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i32 v0 align 0
  v4 = load.v16i32 v1 align 0
  v5 = vcmp.ult.v16i32 v3, v4
  v6 = vsel.v16i32 v5, v3, v4
  v7 = vcmp.ne.v16i32 v6, v4
  v8 = add.v16i32 v6, v7
  v9 = vcmp.ult.v16i32 v3, v4
  v10 = vsel.v16i32 v9, v8, v6
  store v10, v2 align 0
  v11 = iconst.i64 0
  ret v11
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    pk.cpu.vector = 64;
    pk.cpu.sse41 = true;
    let sym = pk.find_symbol("k1_clobber");
    let cf = compile_fn_mir(&pk, sym, false);
    let mut k1_cmps: u32 = 0;
    let mut vsels: u32 = 0;
    let mut masked_bins: u32 = 0;
    for i in 0..cf.mf.insts.len() {
        let ins = cf.mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 || ins.op != m::MI_SIMD || ins.imm_idx as usize >= cf.mf.simds.len() {
            continue;
        }
        let ms = cf.mf.simds[ins.imm_idx as usize];
        if ms.kind == m::MS_K1_CMP {
            k1_cmps += 1;
        } else if ms.kind == m::MS_VSEL && (ms.aux & 2) != 0 {
            vsels += 1;
        } else if ms.kind == m::MS_VEC_BIN && (ms.aux & 0x400) != 0 {
            masked_bins += 1;
        }
    }
    assert_eq(vsels, 1);
    assert_eq(masked_bins, 1);
    assert_eq(k1_cmps, 1);
}

@test
fn mir_vextract_sse2_uses_sv0_not_sv1() {
    // Regression test: SSE2 non-zero-lane integer `emit_vextract` must use `SV0` (`xmm3`,
    // matching `CLOB_V1`) rather than `SV1` (`xmm4`), so live vectors allocated to `xmm4`
    // are never silently clobbered.
    let src = M"(lir ptr 8
sym @vext_sse2_live fn global
fn @vext_sse2_live
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v0 align 0
  v3 = load.v4i32 v0 +16 align 0
  v4 = load.v4i32 v0 +32 align 0
  v5 = load.v4i32 v0 +48 align 0
  v6 = load.v4i32 v0 +64 align 0
  v7 = load.v2i64 v0 +80 align 0
  v8 = vextract.1.i32 v2
  v9 = vextract.2.i32 v3
  v10 = vextract.3.i32 v4
  v11 = vextract.1.i32 v5
  v12 = vextract.2.i32 v6
  v13 = vextract.1.i64 v7
  v14 = add.v4i32 v2, v3
  v15 = add.v4i32 v4, v5
  v16 = add.v4i32 v14, v15
  v17 = add.v4i32 v16, v6
  store v17, v1 align 0
  store v7, v1 +16 align 0
  v18 = add.i32 v8, v9
  v19 = add.i32 v10, v11
  v20 = add.i32 v18, v19
  v21 = add.i32 v20, v12
  v22 = sext.i64 v21
  v23 = add.i64 v22, v13
  ret v23
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    pk.cpu.vector = 16;
    pk.cpu.sse41 = false;
    let sym = pk.find_symbol("vext_sse2_live");
    let sv0 = m::FP_BASE + 3;
    let clob_v1 = 1u64 << sv0 as u64;
    for w in 0..2usize {
        let win = w == 1;
        let cf = compile_fn_mir(&pk, sym, win);
        let mut saw_vextract: u32 = 0;
        for i in 0..cf.mf.insts.len() {
            let ins = cf.mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 || ins.op != m::MI_SIMD {
                continue;
            }
            let ms = cf.mf.simds[ins.imm_idx as usize];
            if ms.kind == m::MS_VEXTRACT {
                saw_vextract += 1;
                assert_eq(ms.clob, clob_v1);
                assert(ins.src0 != sv0, "MS_VEXTRACT input aliased SV0");
            }
        }
        assert_eq(saw_vextract, 6);

        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&pk, &mut obj, win);
        assert(g.func(sym, false), "vext_sse2_live emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        let mut at: usize = 0;
        let mut line = String::new();
        let mut saw_pshufd_xmm3 = false;
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "x64asm decode failed");
            let s = line.as_str();
            if s.starts_with("pshufd ") && s.ends_with(", %xmm3") {
                saw_pshufd_xmm3 = true;
            }
            assert(
                !(s.starts_with("pshufd ") && s.ends_with(", %xmm4")),
                format("SSE2 vextract clobbered SV1 (xmm4): {}", s).as_str(),
            );
            at += len;
        }
        assert(saw_pshufd_xmm3, "expected SSE2 vextract to use SV0 (xmm3)");
    }

    // AVX2 `nb > 16` `MS_VEXTRACT` also only requires `CLOB_V1`.
    let src_avx = M"(lir ptr 8
sym @vext_avx2 fn global
fn @vext_avx2
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.v8i32 v0 align 0
  v2 = vextract.5.i32 v1
  ret v2
)";
    let mut pk2 = parse_and_verify(src_avx);
    pk2.tail = true;
    pk2.omit_fp = true;
    pk2.cpu.vector = 32;
    pk2.cpu.sse41 = true;
    let sym2 = pk2.find_symbol("vext_avx2");
    let cf2 = compile_fn_mir(&pk2, sym2, false);
    let mut saw_avx_ext = false;
    for i in 0..cf2.mf.insts.len() {
        let ins = cf2.mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 || ins.op != m::MI_SIMD {
            continue;
        }
        let ms = cf2.mf.simds[ins.imm_idx as usize];
        if ms.kind == m::MS_VEXTRACT {
            saw_avx_ext = true;
            assert_eq(ms.clob, clob_v1);
        }
    }
    assert(saw_avx_ext, "expected AVX2 MS_VEXTRACT");
}

@test
fn mir_vsel_const_mask_avx512_upper_uses_sg1() {
    // Regression test: `MS_VSEL` (`aux == 4`, constant mask) declares `CLOB_G1` (`SG1 = r11`)
    // on AVX-512; its upper-register path in `emit_vsel` must write `r11`, not `SG0` (`r10`).
    let src = M"(lir ptr 8
sym @vsel_dummy fn global
fn @vsel_dummy
  sig () -> i64
b0:
  v0 = iconst.i64 0
  ret v0
)";
    let mut pk = parse_and_verify(src);
    pk.cpu.vector = 64;
    pk.cpu.sse41 = true;
    let sym = pk.find_symbol("vsel_dummy");
    let mut obj = ob::Obj::new();
    let mut cr = place::Core::new(&pk, &mut obj, 48);
    let b = &pk.bodies[pk.syms[sym as usize].def as usize];
    cr.bp = b;

    let mut mf = m::MirFn::new();
    let ms = m::MirSimd {
        kind: m::MS_VSEL,
        ty: vec_type(T_I32, 8),
        src_ty: vec_type(T_I32, 8),
        src_ty2: T_NONE,
        aux: 4,
        clob: 1u64 << x::R11 as u64,
        imm0: 0xAA,
        imm1: 0,
        w_lo: 0,
        w_len: 0,
    };
    let sidx = mf.simds.len() as u32;
    mf.simds.push(ms);
    let mut ins = m::minit(m::MI_SIMD, 32);
    ins.dst = m::FP_BASE + 16;
    ins.src1 = m::FP_BASE + 1;
    ins.base = m::FP_BASE + 2;
    ins.imm_idx = sidx;
    ins.fl = m::MIF_FP;
    mf.insts.push(ins);
    mf.insts.push(m::minit(m::MI_RET, 0));
    mf.blocks.push(
        m::MBlock { lo: 0, hi: 2, succ0: m::NONE_BLK, succ1: m::NONE_BLK, lir_blk: 0, freq: 1, loop_depth: 0, flags: 0 },
    );

    let cfg = m::MirCfg {
        sym: sym,
        win: false,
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
        opt_tail: false,
        verify: false,
    };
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
        "emit_vsel upper path emission failed",
    );
    let bs = code.b[0..code.b.len()];
    // 1. `mov $0xaa, %r11d` (writes `SG1 = r11`, matching `CLOB_G1`; must not touch `SG0 = r10`).
    let mut line = String::new();
    let len0 = xa::disassemble(bs, 0, &mut line) as usize;
    assert(len0 > 0, "x64asm decode failed on mov_ri");
    let s0 = line.as_str();
    assert(s0.contains("r11"), format("expected emit_vsel upper path to write SG1 (r11), got: {}", s0).as_str());
    assert(!s0.contains("r10"), format("emit_vsel upper path clobbered SG0 (r10): {}", s0).as_str());
    // 2. `kmovb %r11d, %k1`: 3-byte VEX `C4 C1 79 92 CB` (R=1, X=1, B=0 -> r8..r15; ModRM 0xCB -> k1, r11).
    assert(len0 + 5 < bs.len(), "expected kmovb after mov_ri");
    assert_eq(bs[len0], 0xC4u8);
    assert_eq(bs[len0 + 1] & 0x20u8, 0u8); // VEX.B = 0 => high GP register (r8..r15)
    assert_eq(bs[len0 + 3], 0x92u8); // kmov{b,w,d,q} k, r32
    assert_eq(bs[len0 + 4] & 7u8, x::R11 & 7u8); // r/m == r11 (SG1), not r10 (SG0)
    // 3. `vpblendmd %ymm1, %ymm2, %ymm16 {%k1}`: 6-byte EVEX `62 E2 6D 29 64 C1`.
    let ev = len0 + 5;
    assert(ev + 6 <= bs.len(), "expected 6-byte EVEX vpblendmd after kmovb");
    assert_eq(bs[ev], 0x62u8); // EVEX prefix
    assert_eq(bs[ev + 1] & 0x10u8, 0u8); // R' = 0 => upper dst (ymm16..31)
    assert_eq(bs[ev + 3] & 7u8, 1u8); // opmask k1
    assert_eq(bs[ev + 4], 0x64u8); // vpblendmd
}

@test
fn mir_cvt_f2ui_preserves_full_ymm_zmm_scratch() {
    // Regression test: `CVT_F2UI` 64-bit slow path uses RA-clobbered scratch `SV0` (`xmm3`) rather than
    // spilling a live `xmm0`/`xmm1` onto the stack (which would otherwise zero upper YMM/ZMM lanes or
    // touch RSP in a red-zone / frame-pointerless function).
    let src = M"(lir ptr 8
sym @f2ui_dummy fn global
fn @f2ui_dummy
  sig () -> i64
b0:
  v0 = iconst.i64 0
  ret v0
)";
    let widths: [u32; 2] = [32, 64];
    for wi in 0..2usize {
        let vw = widths[wi];
        let mut pk = parse_and_verify(src);
        pk.cpu.vector = vw as u8;
        pk.cpu.sse41 = true;
        let sym = pk.find_symbol("f2ui_dummy");
        let mut obj = ob::Obj::new();
        let mut cr = place::Core::new(&pk, &mut obj, 48);
        let b = &pk.bodies[pk.syms[sym as usize].def as usize];
        cr.bp = b;

        let mut mf = m::MirFn::new();
        mf.uses_ymm = true;
        mf.uses_zmm = vw == 64;
        let mut ins = m::minit(m::MI_FP_CVT, 8);
        ins.sub = m::CVT_F2UI;
        ins.scale = 8;
        ins.dst = x::R8;
        ins.src0 = m::FP_BASE + 2;
        ins.disp = 1;
        mf.insts.push(ins);
        mf.insts.push(m::minit(m::MI_RET, 0));
        mf.blocks.push(
            m::MBlock {
                lo: 0,
                hi: 2,
                succ0: m::NONE_BLK,
                succ1: m::NONE_BLK,
                lir_blk: 0,
                freq: 1,
                loop_depth: 0,
                flags: 0,
            },
        );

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
            opt_tail: false,
            verify: false,
        };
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
            max_slot_align: 0,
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
            "CVT_F2UI emission failed",
        );
        let bs = code.b[0..code.b.len()];
        // Verify no `sub $imm8, %rsp` (`48 83 EC`) or `add $imm8, %rsp` (`48 83 C4`) scratch spill is emitted.
        let mut saw_rsp_adj = false;
        let mut off: usize = 0;
        while off + 3 <= bs.len() {
            if bs[off] == 0x48u8 && bs[off + 1] == 0x83u8 && (bs[off + 2] == 0xECu8 || bs[off + 2] == 0xC4u8) {
                saw_rsp_adj = true;
            }
            off += 1;
        }
        assert(!saw_rsp_adj, "CVT_F2UI should use SV0 scratch without touching rsp");
    }
}

// `fold_tail_sret_copies` must not fold when `s0` is passed as an explicit argument to the tail
// call or when `sret_param` has a derived `ptradd`/escape; `align_cabi_tail_callees` must not flip
// `SL_GLOBAL` callees to C-ABI.
@test
fn test_win64_tail_sret_and_align_cabi_guards() {
    let src = M"(lir ptr 8
sym @callee_s0 fn global
sym @callee_alias fn global
sym @global_helper fn global
sym @wrap_s0 fn global used
sym @wrap_alias fn global used
sym @wrap_global fn global used
fn @global_helper
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  store v0, v1 align 3
  store v0, v1+8 align 3
  store v0, v1+16 align 3
  ret
fn @wrap_s0
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig () -> l0
  slot s0 size 24 align 3
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = iconst.i64 24
  call @callee_s0(v1, v1) : (ptr) -> l0
  memcpy v0, v1, v2
  ret
fn @wrap_alias
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig () -> l0
  slot s0 size 24 align 3
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = ptradd v0 +8
  v3 = iconst.i64 24
  call @callee_alias(v2, v1) : (ptr) -> l0
  memcpy v0, v1, v3
  ret
fn @wrap_global
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  call @global_helper(v0, v1) : (i64) -> l0
  ret
)";
    let mut pk = parse_and_verify(src);
    w64::fold_tail_sret_copies(&mut pk, w64::THUNK_WIN64);
    w64::align_cabi_tail_callees(&mut pk, w64::THUNK_WIN64);

    // Neither `wrap_s0` nor `wrap_alias` may eliminate its `memcpy` copy.
    for nm in ["wrap_s0", "wrap_alias"] {
        let b = &pk.bodies[pk.syms[pk.find_symbol(nm) as usize].def as usize];
        let mut saw_memcpy = false;
        for i in 0..b.insts.len() {
            if b.insts[i].op == O_MEMCPY {
                saw_memcpy = true;
            }
        }
        assert(saw_memcpy, format("{}: unsound tail-sret fold eliminated memcpy", nm).as_str());
    }
    // `SL_GLOBAL` helper must NOT have `used` flipped locally (cross-unit callers expect `sc_conv`).
    let gh = pk.find_symbol("global_helper") as usize;
    assert(!pk.syms[gh].used, "align_cabi_tail_callees must not flip SL_GLOBAL callee to used");
}

// Win64 `pass_direct` for by-value `L_REF_REG`/`L_REF_STACK` aggregate args must NOT elide the
// caller-side copy when `O_SLOTADDR(s)` escaped earlier in the same block.
@test
fn test_win64_pass_direct_rejects_earlier_same_block_escape() {
    let src = M"(lir ptr 8
sym @escape_sink fn global
sym @take_agg fn global
sym @caller_escape fn global
fn @caller_escape
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (i64) -> i64
  slot s0 size 24 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  store v0, v1+8 align 3
  store v0, v1+16 align 3
  call @escape_sink(v1) : (ptr) -> void
  v2 = call.i64 @take_agg(v1) : (l0) -> i64
  ret v2
)";
    let pk = parse_and_verify(src);
    let sym = pk.find_symbol("caller_escape");
    let cf = compile_fn_mir(&pk, sym, true);
    // Because `v1` escaped to `@escape_sink`, `take_agg` must copy the 24-byte aggregate into a
    // fresh outgoing stack copy (24 bytes = 3 qword stores or XMM+qword copy before the second call).
    // Check that the frame allocated space beyond `s0` (spill/copy slot > 24B).
    let mut stores_to_rsp: u32 = 0;
    for i in 0..cf.mf.insts.len() {
        let ins = cf.mf.insts[i];
        if (ins.fl & m::MIF_DEAD) == 0 && (ins.op == m::MI_STORE || ins.op == m::MI_FP_STORE) && ins.base == m::MEM_RSP {
            stores_to_rsp += 1;
        }
    }
    assert(stores_to_rsp >= 2, "expected caller-side copy of escaped by-value aggregate on Win64");
}
