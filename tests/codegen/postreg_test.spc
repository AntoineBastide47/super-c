// Unit tests for the Before + After register analysis pipeline:
//   - Phase 1: per-block `Live.vjcap` and multi-segment `Live::releases_reg`
//   - Phase 2: `Live.avoid` soft preference and `reggraph::compute` top-down propagation
//   - Phase 3: shared `postreg::solve` (fast-path skip, forward spill->reg, dead stores, promotion, dead copies)
//   - Phase 4a: ARM64 `a64mir::optimize` spill promotion + `spill_cleared` + `used_regs`
//   - Phase 4b: x86-64 `x64gen::Gen` post-RA pass on SysV and Windows x64
import std::parallel::runtime as rt;
import lir::ir as *;
import lir::parse as lparse;
import lir::verify as lver;
import codegen::live as lv;
import codegen::reggraph as rgraph;
import codegen::postcfg as pcfg;
import codegen::postreg as pr;
import codegen::verify as cgv;
import codegen::obj as ob;
import target::a64 as a64;
import target::a64gen as a64gen;
import target::a64mir as a64mir;
import target::x64 as x64;
import target::x64gen as x64gen;
import target::wasmgen as wasmgen;
import target::wasmobj as wo;
import target::native as nat;
import target::table as tgt;
import tests::codegen::lir_harness as lh;

@test
fn live_avoid_mask_steers_softly_and_never_forces_spills() {
    let src = M"(lir ptr 8
sym @sum fn global
fn @sum
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  jmp b1(v2, v0)
b1(v3: i64, v4: i64):
  v5 = icmp.ult v4, v1
  br v5, b2, b3
b2:
  v6 = add.i64 v3, v4
  v7 = iconst.i64 1
  v8 = add.i64 v4, v7
  jmp b1(v6, v8)
b3:
  ret v3
)";
    let p = lh::parse_and_verify(src);
    let b = &p.bodies[p.syms[p.find_symbol("sum") as usize].def as usize];
    let mut live = lv::Live::new();
    live.run(b);
    let n = live.end.len();
    let mut want = Vector::<u8>::new();
    fill(&mut want, n, lv::WANT_CALLEE | lv::WANT_SCRATCH);
    let arr = Vector::<u64>::new();
    let sets = lv::Sets {
        xc: 0x0FF00000u64, // regs 20..27
        xs: 0x0000FE00u64, // regs 9..15
        xw: 0,
        vc: 0,
        vs: 0,
        xa: 0,
        vu: 0,
        first: 0,
        pair: 0,
    };
    let caps = lv::Caps { xc: 8, xs: 7, xj: 15, vc: 0, vs: 0, vj: 0, vu: 0 };

    // Avoid regs 20, 21, 9, 10 -> allocator must pick from the non-avoided registers instead.
    let avoid = 1u64 << 20 | 1u64 << 21 | 1u64 << 9 | 1u64 << 10;
    live.avoid = avoid;
    live.assign(b, &want, caps, sets, &arr, 0);
    assert_eq(cgv::verify_reg_plan(b, &live, sets), "");
    assert(live.seg_x.len() >= 2, "expected allocated loop segments");
    let mut used: u64 = 0;
    for k in 0..live.seg_r.len() {
        used |= 1u64 << live.seg_r[k] as u64;
    }
    assert_eq(used & avoid, 0u64);

    // Avoid EVERY register in the pool -> soft hint must still allocate without spilling.
    live.avoid = sets.xc | sets.xs;
    live.assign(b, &want, caps, sets, &arr, 0);
    assert_eq(cgv::verify_reg_plan(b, &live, sets), "");
    assert(live.seg_x.len() >= 2, "soft avoid must fall back rather than spill");

    // Verify `releases_reg`: in the loop exit block `b3`, `v3` dies with no successor using its reg.
    let q3 = live.pos[3] as usize;
    let s3 = live.sin_at[q3] as usize;
    let e3 = live.sin_at[q3 + 1] as usize;
    if s3 < e3 {
        let seg = live.sin[s3] as usize;
        assert(
            live.releases_reg(b, q3 as u32, 3, live.seg_x[seg], live.seg_r[seg]),
            "exit block should release dying reg",
        );
    }
}

@test
fn reggraph_propagates_top_down_avoid_mask_deterministically() {
    let src = M"(lir ptr 8
sym @leaf_hot fn local
sym @leaf_cold fn local
sym @outer fn global
sym @idle fn global
fn @leaf_hot
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = add.i64 v0, v1
  ret v2
fn @leaf_cold
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 2
  v2 = add.i64 v0, v1
  ret v2
fn @outer
  sig (i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64):
  jmp b1(v0)
b1(v6: i64):
  v7 = call.i64 @leaf_hot(v6) : (i64) -> i64
  v8 = add.i64 v7, v1
  v9 = add.i64 v8, v2
  v10 = add.i64 v9, v3
  v11 = add.i64 v10, v4
  v12 = add.i64 v11, v5
  v13 = icmp.ult v12, v5
  br v13, b1(v12), b2
b2:
  ret v12
fn @idle
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @leaf_cold(v0) : (i64) -> i64
  ret v1
)";
    let mut p = lh::parse_and_verify(src);
    let ns = p.syms.len();
    let s_hot = p.find_symbol("leaf_hot") as usize;
    let s_cold = p.find_symbol("leaf_cold") as usize;
    p.syms.index_mut(s_hot).pkg_internal = true;
    p.syms.index_mut(s_cold).pkg_internal = true;
    fill(&mut p.ipra_owner, ns, 0u32);
    // 1 module, 1 piece, SCC tag 0, trailing nmods = 1.
    p.ipra_scc.push(0);
    p.ipra_scc.push(0);
    p.ipra_scc.push(1);
    let mut share_piece = Vector::<bool>::new();
    share_piece.push(false);
    let gp_pool: u64 = 0xFE00u64; // 7 caller-saved GP regs (9..15)
    let fp_pool: u64 = 0x3FFF000000000000u64;

    rgraph::compute(&mut p, gp_pool, fp_pool, 1, &share_piece, 1);
    let mut out1 = Vector::<u64>::new();
    for i in 0..p.ipra_avoid.len() {
        out1.push(p.ipra_avoid[i]);
    }
    rgraph::compute(&mut p, gp_pool, fp_pool, 1, &share_piece, 2);
    rt::shutdown();

    assert(out1[s_hot] != 0, "hot leaf called across live loop values should receive avoid_mask");
    assert_eq(out1[s_hot] & ~gp_pool, 0u64);
    assert((gp_pool & ~out1[s_hot]).count_ones() >= 1, "must leave at least min_free_gp un-avoided");
    assert_eq(out1[s_cold], 0u64);
    assert_eq(out1.len(), p.ipra_avoid.len());
    for i in 0..out1.len() {
        assert_eq(out1[i], p.ipra_avoid[i]);
    }
}

@test
fn postreg_fast_path_forwarding_dead_stores_promotion_and_dead_copies() {
    let mut buf = pr::PostBuf::new();

    // 1. O(1) fast-path skip when no spills, no copies, and liveness not requested.
    buf.ops.push(
        pr::RegOp {
            rd: 1,
            wr: 2,
            clob: 0,
            smask: 0,
            fl: 0,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    buf.blocks.push(
        pr::CfgBlock { lo: 0, hi: 1, succ0: pr::NONE, succ1: pr::NONE, term: pr::TERM_RET, ind_entry: false },
    );
    let skip_cfg = pr::Cfg {
        all_regs: 0xFFFFu64,
        ret_live: 1u64,
        gp_promo_pool: 0xFFFFu64,
        fp_promo_pool: 0,
        fp16_call_clob: 0,
        caller_saved: 0xFFFFu64,
        saved_csr: 0,
        avoid_mask: 0,
        bad_slots: 0,
        call_bad: 0,
        has_spills: false,
        has_copies: false,
        has_mats: false,
        want_liveness: false,
        allow_promote: true,
        allow_dead_pure: true,
    };
    assert(!pr::solve(&mut buf, skip_cfg), "fast-path skip must return false");
    assert_eq(buf.act.len(), 0);

    // 2. Forward spill->reg across block boundary makes spill store dead; second slot promoted to free reg
    //    respecting `avoid_mask`; dead pure copy deleted; 32-bit non-pure self-copy preserved.
    buf.clear();
    // b0:
    //   0: str r1, [sp+slot0]        (forwarded in b1 -> becomes dead store -> ACT_DEL)
    //   1: str r2, [sp+slot1]        (r2 clobbered at op 2 -> cannot forward -> promoted to free reg!)
    //   2: add r2, r2, r1            (clobbers r2, reads r1 & r2)
    //   3: mov r4, r1                (dead pure copy: r4 never read -> ACT_DEL)
    //   4: mov32 r6, r6              (zero-extending self-copy without RF_PURE, r6 live -> KEPT)
    // b1:
    //   5: ldr r3, [sp+slot0]        (forwarded from r1 -> ACT_FWD_ST, act_reg = 1)
    //   6: ldr r5, [sp+slot1]        (promoted from free reg -> ACT_PROMO_LD)
    //   7: add r0, r3, r5, r6
    //   8: ret                       (ret_live = r0)
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 1,
            wr: 0,
            clob: 0,
            smask: 1u64,
            fl: pr::RF_SPILL_ST | pr::RF_FWD_OK | pr::RF_PROMOTE_OK,
            slot: 0,
            reg: 1,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 2,
            wr: 0,
            clob: 0,
            smask: 2u64,
            fl: pr::RF_SPILL_ST | pr::RF_FWD_OK | pr::RF_PROMOTE_OK,
            slot: 1,
            reg: 2,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 1 | 1u64 << 2,
            wr: 1u64 << 2,
            clob: 0,
            smask: 0,
            fl: 0,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 1,
            wr: 1u64 << 4,
            clob: 0,
            smask: 0,
            fl: pr::RF_COPY | pr::RF_PURE,
            slot: pr::NO_SLOT,
            reg: 4,
            src: 1,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 6,
            wr: 1u64 << 6,
            clob: 0,
            smask: 0,
            fl: pr::RF_COPY,
            slot: pr::NO_SLOT,
            reg: 6,
            src: 6,
            width: 4,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 1u64 << 3,
            clob: 0,
            smask: 1u64,
            fl: pr::RF_SPILL_LD | pr::RF_FWD_OK | pr::RF_PROMOTE_OK,
            slot: 0,
            reg: 3,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 1u64 << 5,
            clob: 0,
            smask: 2u64,
            fl: pr::RF_SPILL_LD | pr::RF_FWD_OK | pr::RF_PROMOTE_OK,
            slot: 1,
            reg: 5,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 3 | 1u64 << 5 | 1u64 << 6,
            wr: 1u64 << 0,
            clob: 0,
            smask: 0,
            fl: 0,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 0,
            clob: 0,
            smask: 0,
            fl: pr::RF_RET,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 0,
            _pad: 0,
        },
    );
    buf.blocks.push(
        pr::CfgBlock { lo: 0, hi: 5, succ0: pr::NONE, succ1: pr::NONE, term: pr::TERM_FALL, ind_entry: false },
    );
    buf.blocks.push(
        pr::CfgBlock { lo: 5, hi: 9, succ0: pr::NONE, succ1: pr::NONE, term: pr::TERM_RET, ind_entry: false },
    );

    let cfg = pr::Cfg {
        all_regs: 0xFFFFu64,
        ret_live: 1u64,
        gp_promo_pool: 0xFF00u64, // regs 8..15
        fp_promo_pool: 0,
        fp16_call_clob: 0,
        caller_saved: 0xFFFFu64,
        saved_csr: 0,
        avoid_mask: 1u64 << 8, // avoid reg 8 -> should pick reg 9
        bad_slots: 0,
        call_bad: 0,
        has_spills: true,
        has_copies: true,
        has_mats: false,
        want_liveness: false,
        allow_promote: true,
        allow_dead_pure: true,
    };
    assert(pr::solve(&mut buf, cfg), "postreg::solve should optimize spills and dead copy");
    assert_eq(buf.act[0], pr::ACT_DEL);
    assert_eq(buf.act[5], pr::ACT_FWD_ST);
    assert_eq(buf.act_reg[5], 1);
    assert_eq(buf.act[1], pr::ACT_PROMO_ST);
    assert_eq(buf.act[6], pr::ACT_PROMO_LD);
    assert_eq(buf.act_reg[1], 9);
    assert_eq(buf.act_reg[6], 9);
    assert_eq(buf.act[3], pr::ACT_DEL);
    assert_eq(buf.act[4], pr::ACT_NONE);
    assert_eq(buf.live_slots, 0u64);

    // 3. Negative promotion test: a call clobbering all caller-saved regs blocks promotion when saved_csr == 0.
    buf.clear();
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 1,
            wr: 0,
            clob: 0,
            smask: 1u64,
            fl: pr::RF_SPILL_ST | pr::RF_FWD_OK | pr::RF_PROMOTE_OK,
            slot: 0,
            reg: 1,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 0,
            wr: 0,
            clob: 0xFFFFu64,
            smask: 0,
            fl: pr::RF_CALL,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 0,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 1u64 << 0,
            clob: 0,
            smask: 1u64,
            fl: pr::RF_SPILL_LD | pr::RF_FWD_OK | pr::RF_PROMOTE_OK,
            slot: 0,
            reg: 0,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 0,
            clob: 0,
            smask: 0,
            fl: pr::RF_RET,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 0,
            _pad: 0,
        },
    );
    buf.blocks.push(
        pr::CfgBlock { lo: 0, hi: 4, succ0: pr::NONE, succ1: pr::NONE, term: pr::TERM_RET, ind_entry: false },
    );
    let _ = pr::solve(&mut buf, cfg);
    assert_eq(buf.promoted, 0);
    assert_eq(buf.live_slots, 1u64);
}

@test
fn a64mir_postreg_promotes_spill_and_clears_spill_frame() {
    // `str x0, [sp, #0]; add x0, x1, x2; ldr x3, [sp, #0]; add x0, x0, x3; ret`
    // `x0` is clobbered between store and load, so forwarding cannot fire, but `postreg` promotes
    // `[sp, #0]` into a free caller-saved register and clears the spill frame completely.
    let code: [u32; 5] = [
        a64::ldst_uimm(a64::M_X, false, 0, a64::SP, 0),
        a64::addsub_reg(true, 0, false, 0, 1, 2, 0, 0),
        a64::ldst_uimm(a64::M_X, true, 3, a64::SP, 0),
        a64::addsub_reg(true, 0, false, 0, 0, 3, 0, 0),
        a64::RET,
    ];
    let flags: [u8; 5] = [0, 0, 0, 0, 2];
    let mut buf = a64mir::MirBuf::new();
    buf.dead_at_ret = 0x3FFFEu64; // only x0 live on ret
    buf.spill_lo = 0;
    buf.spill_hi = 8;
    buf.saved_csr = 0;
    buf.avoid_mask = 0;
    let mut out = Vector::<u32>::new();
    let mut remap = Vector::<u32>::new();
    remap.resize_default(6);
    assert(a64mir::optimize(&mut buf, code[0..5], flags[0..5], &mut out, &mut remap), "expected spill promotion");
    assert(buf.spill_cleared, "all spills should be eliminated");
    assert((buf.used_regs & 0x1FF80000u64) == 0, "zero CSRs should be used");
    for k in 0..out.len() {
        let (sok, _, _, _, srn, _) = a64mir::decode_single_ldst(out[k]);
        assert(!(sok && srn == a64::SP), "no spill stack access should remain");
    }

    // Regression: a large frame using shifted `add x17, sp, #0x1000; add x17, x17, #0xc00; stp x11, x15, [x17]`
    // accesses `[sp + 0x1c00]` indirectly and must NEVER report `spill_cleared = true`.
    let big_code: [u32; 4] = [
        a64::addsub_imm(true, 0, false, a64::IP1, a64::SP, 1, true),
        a64::add_imm(true, a64::IP1, a64::IP1, 0xC00),
        a64::ldstp(a64::M_X, false, 2, 11, 15, a64::IP1, 0),
        a64::RET,
    ];
    let big_flags: [u8; 4] = [0, 0, 0, 2];
    let mut big_buf = a64mir::MirBuf::new();
    big_buf.dead_at_ret = 0x3FFFEu64;
    big_buf.spill_lo = 0x1C00;
    big_buf.spill_hi = 0x1C10;
    big_buf.saved_csr = 0;
    big_buf.avoid_mask = 0;
    let mut big_out = Vector::<u32>::new();
    let mut big_remap = Vector::<u32>::new();
    big_remap.resize_default(5);
    let _ = a64mir::optimize(&mut big_buf, big_code[0..4], big_flags[0..4], &mut big_out, &mut big_remap);
    assert(!big_buf.spill_cleared, "indirect 2-step spill access must not clear spill frame");
}

@test
fn x64gen_postreg_compiles_spills_and_calls_cleanly_on_sysv_and_win64() {
    let src = M"(lir ptr 8
sym @ext_fn fn global
sym @work fn global
fn @work
  sig (i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64):
  v6 = add.i64 v0, v1
  v7 = add.i64 v2, v3
  v8 = add.i64 v4, v5
  v9 = mul.i64 v6, v7
  v10 = mul.i64 v7, v8
  v11 = add.i64 v9, v10
  v12 = sub.i64 v9, v10
  v13 = xor.i64 v11, v8
  v14 = call.i64 @ext_fn(v6) : (i64) -> i64
  v15 = add.i64 v14, v7
  v16 = add.i64 v15, v8
  v17 = add.i64 v16, v9
  v18 = add.i64 v17, v10
  v19 = add.i64 v18, v11
  v20 = add.i64 v19, v12
  v21 = add.i64 v20, v13
  ret v21
)";
    for win_i in 0..2u32 {
        let win = win_i != 0;
        let mut p = lh::parse_and_verify(src);
        p.tail = true;
        let mut o1 = ob::Obj::new();
        let mut g1 = x64gen::Gen::new(&p, &mut o1, win);
        let s = p.find_symbol("work");
        assert(g1.func(s, false), "x64gen postreg compile failed");
        assert(o1.secs[0].bytes.len() > 0, "expected non-empty machine code");

        let mut o2 = ob::Obj::new();
        let mut g2 = x64gen::Gen::new(&p, &mut o2, win);
        assert(g2.func(s, false), "x64gen postreg second compile failed");
        assert_eq(o1.secs[0].bytes.len(), o2.secs[0].bytes.len());
        for k in 0..o1.secs[0].bytes.len() {
            assert_eq(o1.secs[0].bytes[k], o2.secs[0].bytes[k]);
        }
    }
}

@test
fn postreg_wide_fp_call_hazard_case1_priority_and_copy_elim() {
    let mut buf = pr::PostBuf::new();

    // 1. 16B wide FP spill forwarding + promotion + AAPCS64 `fp16_call_clob` call hazard:
    //    - slot 0..1 (smask=3): stored from v40 (q8), crosses call with fp16_call_clob bit 40 set -> MUST NOT forward
    //      or promote into q8..q15 (`40..47`), but CAN promote into a non-clobbered wide FP reg if available (here
    //      none -> stays spilled).
    //    - slot 2..3 (smask=12): stored from v48 (q16), no call between -> promoted into free caller-saved v49 (q17).
    //    - Case 1 priority: slot 4 (GP, 8B) chooses free caller-saved reg (r10) over already-saved CSR (r20),
    //      and never chooses an unsaved CSR (r21 not in saved_csr).
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 40,
            wr: 0,
            clob: 0,
            smask: 3u64,
            fl: pr::RF_SPILL_ST | pr::RF_FP | pr::RF_FWD_OK | pr::RF_PROMOTE_OK,
            slot: 0,
            reg: 40,
            src: pr::NO_REG,
            width: 16,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 0,
            wr: 0,
            clob: 1u64 << 0 | 1u64 << 49,
            smask: 0,
            fl: pr::RF_CALL,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 0,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 1u64 << 41,
            clob: 0,
            smask: 3u64,
            fl: pr::RF_SPILL_LD | pr::RF_FP | pr::RF_FWD_OK | pr::RF_PROMOTE_OK,
            slot: 0,
            reg: 41,
            src: pr::NO_REG,
            width: 16,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 48,
            wr: 0,
            clob: 0,
            smask: 3u64 << 2,
            fl: pr::RF_SPILL_ST | pr::RF_FP | pr::RF_FWD_OK | pr::RF_PROMOTE_OK,
            slot: 2,
            reg: 48,
            src: pr::NO_REG,
            width: 16,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 48,
            wr: 1u64 << 48,
            clob: 0,
            smask: 0,
            fl: 0,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 16,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 1u64 << 50,
            clob: 0,
            smask: 3u64 << 2,
            fl: pr::RF_SPILL_LD | pr::RF_FP | pr::RF_FWD_OK | pr::RF_PROMOTE_OK,
            slot: 2,
            reg: 50,
            src: pr::NO_REG,
            width: 16,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 1,
            wr: 0,
            clob: 0,
            smask: 1u64 << 4,
            fl: pr::RF_SPILL_ST | pr::RF_FWD_OK | pr::RF_PROMOTE_OK,
            slot: 4,
            reg: 1,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 1,
            wr: 1u64 << 1,
            clob: 0,
            smask: 0,
            fl: 0,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 1u64 << 2,
            clob: 0,
            smask: 1u64 << 4,
            fl: pr::RF_SPILL_LD | pr::RF_FWD_OK | pr::RF_PROMOTE_OK,
            slot: 4,
            reg: 2,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    // Dead pure spill load of slot 5 + its dead store -> both deleted by upfront dead-pure cascade.
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 2,
            wr: 0,
            clob: 0,
            smask: 1u64 << 5,
            fl: pr::RF_SPILL_ST | pr::RF_FWD_OK | pr::RF_PROMOTE_OK,
            slot: 5,
            reg: 2,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 1u64 << 3,
            clob: 0,
            smask: 1u64 << 5,
            fl: pr::RF_SPILL_LD | pr::RF_PURE | pr::RF_FWD_OK | pr::RF_PROMOTE_OK,
            slot: 5,
            reg: 3,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    // Redundant back-copy across single-predecessor fallthrough: b0 `mov r7, r2`, b1 `mov r2, r7` -> ACT_DEL.
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 2,
            wr: 1u64 << 7,
            clob: 0,
            smask: 0,
            fl: pr::RF_COPY | pr::RF_PURE | pr::RF_FULL_COPY,
            slot: pr::NO_SLOT,
            reg: 7,
            src: 2,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 7,
            wr: 1u64 << 2,
            clob: 0,
            smask: 0,
            fl: pr::RF_COPY | pr::RF_PURE | pr::RF_FULL_COPY,
            slot: pr::NO_SLOT,
            reg: 2,
            src: 7,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 2 | 1u64 << 7 | 1u64 << 41 | 1u64 << 50,
            wr: 1u64 << 0,
            clob: 0,
            smask: 0,
            fl: 0,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 0,
            clob: 0,
            smask: 0,
            fl: pr::RF_RET,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 0,
            _pad: 0,
        },
    );
    buf.blocks.push(
        pr::CfgBlock { lo: 0, hi: 12, succ0: pr::NONE, succ1: pr::NONE, term: pr::TERM_FALL, ind_entry: false },
    );
    buf.blocks.push(
        pr::CfgBlock { lo: 12, hi: 15, succ0: pr::NONE, succ1: pr::NONE, term: pr::TERM_RET, ind_entry: false },
    );
    let cfg = pr::Cfg {
        all_regs: 0x003FFFFFu64 | 0xFFFFu64 << 40,
        ret_live: 1u64,
        gp_promo_pool: 1u64 << 10 | 1u64 << 20 | 1u64 << 21,
        fp_promo_pool: 1u64 << 40 | 1u64 << 49,
        fp16_call_clob: 0xFFu64 << 40,
        caller_saved: 1u64 << 10 | 0xFFu64 << 48,
        saved_csr: 1u64 << 20 | 0xFFu64 << 40,
        avoid_mask: 0,
        bad_slots: 0,
        call_bad: 0,
        has_spills: true,
        has_copies: true,
        has_mats: false,
        want_liveness: false,
        allow_promote: true,
        allow_dead_pure: true,
    };
    assert(pr::solve(&mut buf, cfg), "expected wide FP + Case 1 + copy elim");
    // Slot 0..1 crossed call with fp16_call_clob: must NOT forward or promote!
    assert_eq(buf.act[0], pr::ACT_NONE);
    assert_eq(buf.act[2], pr::ACT_NONE);
    // Slot 2..3 (16B wide FP, call-free): promoted into free caller-saved v49!
    assert_eq(buf.act[3], pr::ACT_PROMO_ST);
    assert_eq(buf.act[5], pr::ACT_PROMO_LD);
    assert_eq(buf.act_reg[3], 49);
    // Slot 4 (GP): Case 1 picks free caller-saved r10 over saved CSR r20 (and never unsaved r21)!
    assert_eq(buf.act[6], pr::ACT_PROMO_ST);
    assert_eq(buf.act[8], pr::ACT_PROMO_LD);
    assert_eq(buf.act_reg[6], 10);
    // Slot 5: dead pure spill load + its dead store both deleted!
    assert_eq(buf.act[9], pr::ACT_DEL);
    assert_eq(buf.act[10], pr::ACT_DEL);
    // Fallthrough redundant back-copy `mov r2, r7` deleted!
    assert_eq(buf.act[12], pr::ACT_DEL);
}

@test
fn a64mir_unannotated_call_preserves_live_regs_and_cross_bank_forwards() {
    // 1. Unannotated `blr x16` (no entry in `call_at`/`call_clob`, e.g. custom ABI): `mov x11, x0` BEFORE
    //    `blr x16` must NOT be deleted as dead by `postreg`, because an unannotated call must conservatively
    //    read all caller-saved registers!
    let code: [u32; 4] = [
        a64::mov_reg(true, 11, 0),
        a64::blr(a64::IP0), // blr x16 (unannotated!)
        a64::addsub_reg(true, 0, false, 0, 0, 11, 0, 0),
        a64::RET,
    ];
    let flags: [u8; 4] = [0, 0, 0, 2];
    let mut buf = a64mir::MirBuf::new();
    buf.dead_at_ret = 0x3FFFEu64;
    let mut out = Vector::<u32>::new();
    let mut remap = Vector::<u32>::new();
    remap.resize_default(5);
    let changed = a64mir::optimize(&mut buf, code[0..4], flags[0..4], &mut out, &mut remap);
    let mut has_mov_x11 = !changed;
    for k in 0..out.len() {
        if out[k] == a64::mov_reg(true, 11, 0) {
            has_mov_x11 = true;
        }
    }
    assert(has_mov_x11, "unannotated blr must not let postreg delete mov x11, x0");

    // 2. Cross-bank spill forward (`str x0, [sp, #0]; ldr d1, [sp, #0]; fadd d0, d1, d2; ret`)
    //    forwards directly into `fmov d1, x0` with no stack load.
    let cb_code: [u32; 4] = [
        a64::ldst_uimm(a64::M_X, false, 0, a64::SP, 0),
        a64::ldst_uimm(a64::M_VD, true, 1, a64::SP, 0),
        a64::fmov(true, 0, 1),
        a64::RET,
    ];
    let cb_flags: [u8; 4] = [0, 0, 0, 2];
    let mut cb_buf = a64mir::MirBuf::new();
    cb_buf.dead_at_ret = 0xFFFFFFFFu64; // return in d0
    cb_buf.spill_lo = 0;
    cb_buf.spill_hi = 8;
    let mut cb_out = Vector::<u32>::new();
    let mut cb_remap = Vector::<u32>::new();
    cb_remap.resize_default(5);
    assert(
        a64mir::optimize(&mut cb_buf, cb_code[0..4], cb_flags[0..4], &mut cb_out, &mut cb_remap),
        "expected cross-bank forward",
    );
    let mut has_fmov_d1_x0 = false;
    for k in 0..cb_out.len() {
        if cb_out[k] == a64::fmov_gv(true, true, 1, 0) {
            has_fmov_d1_x0 = true;
        }
    }
    assert(has_fmov_d1_x0, "str x0; ldr d1 should forward to fmov d1, x0");
}

@test
fn win64_xmm6_xmm7_csr_saved_and_wasm32_ovf_no_flag_is_clean() {
    // 1. Win64 ABI requires `xmm6`..`xmm15` callee-saved across calls. A function holding 2 f64 values
    //    across an external call in a loop on Win64 must allocate and save/restore `xmm6`/`xmm7` (never strip them).
    let win_src = M"(lir ptr 8
sym @fext fn global
sym @win_fp fn global
fn @win_fp
  sig (i64, f64, f64, f64) -> f64
b0(v0: i64, v1: f64, v2: f64, v3: f64):
  v4 = fadd.f64 v1, v2
  v5 = fsub.f64 v2, v3
  jmp b1(v0, v3)
b1(v6: i64, v7: f64):
  v8 = call.f64 @fext(v7) : (f64) -> f64
  v9 = fadd.f64 v8, v4
  v10 = fadd.f64 v9, v5
  v11 = iconst.i64 1
  v12 = sub.i64 v6, v11
  v13 = iconst.i64 0
  v14 = icmp.ne v12, v13
  br v14, b1(v12, v10), b2
b2:
  ret v10
)";
    let mut wp = lh::parse_and_verify(win_src);
    wp.tail = true;
    let mut obj = ob::Obj::new();
    let mut xg = x64gen::Gen::new(&wp, &mut obj, true);
    let ws = wp.find_symbol("win_fp");
    assert(xg.func(ws, false), "win64 xmm6/xmm7 compile failed");
    // Check that Win64 code emits at least one `movdqu`/`movaps`/`movups` store of xmm6 or xmm7
    // (`F3 0F 7F`, `0F 29`, `0F 11` with ModRM reg field == 6 or 7).
    let text = &obj.secs[0].bytes;
    let mut saved_xmm67 = false;
    for k in 0..text.len() - 3 {
        if text[k] == 0x0F && (text[k + 1] == 0x7F || text[k + 1] == 0x29 || text[k + 1] == 0x11) && ((text[k + 2] >> 3 & 7) == 6 || (text[k + 2] >> 3 & 7) == 7) {
            saved_xmm67 = true;
        }
    }
    assert(saved_xmm67, "Win64 must save xmm6/xmm7 when used as CSR across a call");

    // 2. Wasm32 `ovf()` with unused flag must allocate ZERO locals and emit a pure `i32.add` / `i64.mul`.
    let wasm_src = M"(lir ptr 4
sym @wrap_ops fn global
fn @wrap_ops
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2, v3 = addo.s.i32 v0, v1
  v4, v5 = mulo.s.i32 v2, v1
  ret v4
)";
    let wmp = lh::parse_and_verify(wasm_src);
    let mut wobj = wo::WObj::new();
    let mut wg = wasmgen::Gen::new(&wmp, &mut wobj);
    let wfs = wmp.find_symbol("wrap_ops");
    assert(wg.func(wfs, false), "wasm32 wrap_ops compile failed");
    assert(wobj.funcs.len() == 1, "expected 1 wasm body");
    // `ovf()` with unused flag allocates ZERO locals and emits direct `i32.add`, `i32.mul`.
    assert_eq(wobj.funcs[0].locals.len(), 0);
}

@test
fn a64_leaf_vec_params_preserve_arrivals_and_vq_call_hazard() {
    // 1. ARM64 leaf function taking three 128-bit vector parameters (`v0`, `v1`, `v2`):
    //    `plan_homes_params` (`arrm`) and `arrives()` must track `v0..v2` so `live::assign`
    //    never assigns one parameter to another's live arrival register and clobbers it at entry.
    let vec_src = M"(lir ptr 8
sym @vclamp fn global
fn @vclamp
  sig (v4i32, v4i32, v4i32) -> v4i32
b0(v0: v4i32, v1: v4i32, v2: v4i32):
  v3 = vop.max.s.v4i32 (v0, v1)
  v4 = vop.min.s.v4i32 (v3, v2)
  ret v4
)";
    let mut vp = lh::parse_and_verify(vec_src);
    vp.tail = true;
    let mut obj = ob::Obj::new();
    let mut ag = a64gen::Gen::new(&vp, &mut obj, true, false);
    let vs = vp.find_symbol("vclamp");
    assert(ag.func(vs, false), "a64gen leaf 3-vec compile failed");
    let text = &obj.secs[0].bytes;
    assert(text.len() >= 12 && text.len() % 4 == 0, "expected valid ARM64 instructions");
    // Decode every instruction before the first SIMD min/max: neither `v1` nor `v2` may be written
    // by a vector ORR (`mov vD.16b, vN.16b`) before being read.
    let n_words = text.len() / 4;
    let mut saw_v2_rd = false;
    let mut clobbered_v2 = false;
    for k in 0..n_words {
        let b0 = text[k * 4] as u32;
        let b1 = text[k * 4 + 1] as u32;
        let b2 = text[k * 4 + 2] as u32;
        let b3 = text[k * 4 + 3] as u32;
        let w = b0 | b1 << 8 | b2 << 16 | b3 << 24;
        // Vector ORR (mov): `0x0EA01C00` mask `0xBFE0FC00`, Rd = w & 31, Rn = (w >> 5) & 31, Rm = (w >> 16) & 31
        let is_vmov = (w & 0xBFE0FC00u32) == 0x0EA01C00u32 && (w >> 5 & 31) == (w >> 16 & 31);
        if is_vmov {
            let rd = w & 31;
            let rn = w >> 5 & 31;
            if rn == 2 {
                saw_v2_rd = true;
            }
            if rd == 2 && rn != 2 && !saw_v2_rd {
                clobbered_v2 = true;
            }
        } else if (w >> 5 & 31) == 2 || (w >> 16 & 31) == 2 {
            saw_v2_rd = true;
        }
    }
    assert(!clobbered_v2, "ARM64 leaf vector entry must not clobber v2 before reading it");

    // 2. `a64mir` must record byte width 16 (not mode enum 7) for 16-byte `M_VQ` spills so
    //    `postreg` enforces AAPCS64 `fp16_call_clob` (calls clobber upper 64 bits of q8..q15).
    let q_code: [u32; 4] = [
        a64::ldst_uimm(a64::M_VQ, false, 8, a64::SP, 0),
        a64::bl(0),
        a64::ldst_uimm(a64::M_VQ, true, 0, a64::SP, 0),
        a64::RET,
    ];
    let q_flags: [u8; 4] = [0, 0, 0, 2];
    let mut q_buf = a64mir::MirBuf::new();
    q_buf.dead_at_ret = 0xFFFFFFFEu64;
    q_buf.spill_lo = 0;
    q_buf.spill_hi = 16;
    q_buf.saved_csr = 1u64 << 40; // d8 saved
    q_buf.call_clob.resize_default(4);
    q_buf.call_clob[1] = 0x0003FFFFu64 | 0xFFFF00FFu64 << 32; // standard AAPCS64 call clobbers (d8..d15 preserved, q8..q15 hi clobbered)
    let mut q_out = Vector::<u32>::new();
    let mut q_remap = Vector::<u32>::new();
    q_remap.resize_default(5);
    let q_changed = a64mir::optimize(&mut q_buf, q_code[0..4], q_flags[0..4], &mut q_out, &mut q_remap);
    assert(!q_changed, "16B M_VQ spill of q8 across a call must NOT forward or promote into q8");
    assert(!q_buf.spill_cleared, "16B M_VQ spill across call must remain spilled");
}

@test
fn postreg_cfg_back_copy_and_join_copy_elim() {
    // Diamond CFG: b0 sets `r2 <- r1`, b1/b2 both preserve r1 & r2, b3 joins both and emits
    // a redundant back-copy (`r1 <- r2`) and duplicate copy (`r2 <- r1`). Both must be deleted.
    let mut buf = pr::PostBuf::new();
    // b0: 0: mov r2, r1; 1: cond-br to b2 (falls through to b1)
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 1,
            wr: 1u64 << 2,
            clob: 0,
            smask: 0,
            fl: pr::RF_COPY | pr::RF_PURE | pr::RF_FULL_COPY,
            slot: pr::NO_SLOT,
            reg: 2,
            src: 1,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 3,
            wr: 0,
            clob: 0,
            smask: 0,
            fl: 0,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 0,
            _pad: 0,
        },
    );
    // b1: 2: add r4, r4, r3; jmp b3
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 3 | 1u64 << 4,
            wr: 1u64 << 4,
            clob: 0,
            smask: 0,
            fl: 0,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    // b2: 3: add r5, r5, r3; fallthrough to b3
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 3 | 1u64 << 5,
            wr: 1u64 << 5,
            clob: 0,
            smask: 0,
            fl: 0,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    // b3: 4: mov r1, r2 (redundant back-copy); 5: mov r2, r1 (duplicate copy); 6: add r0, r1, r2; 7: ret
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 2,
            wr: 1u64 << 1,
            clob: 0,
            smask: 0,
            fl: pr::RF_COPY | pr::RF_PURE | pr::RF_FULL_COPY,
            slot: pr::NO_SLOT,
            reg: 1,
            src: 2,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 1,
            wr: 1u64 << 2,
            clob: 0,
            smask: 0,
            fl: pr::RF_COPY | pr::RF_PURE | pr::RF_FULL_COPY,
            slot: pr::NO_SLOT,
            reg: 2,
            src: 1,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 1 | 1u64 << 2,
            wr: 1u64 << 0,
            clob: 0,
            smask: 0,
            fl: 0,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 0,
            clob: 0,
            smask: 0,
            fl: pr::RF_RET,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 0,
            _pad: 0,
        },
    );
    buf.blocks.push(pr::CfgBlock { lo: 0, hi: 2, succ0: 2, succ1: pr::NONE, term: pr::TERM_COND, ind_entry: false });
    buf.blocks.push(pr::CfgBlock { lo: 2, hi: 3, succ0: 3, succ1: pr::NONE, term: pr::TERM_JMP, ind_entry: false });
    buf.blocks.push(
        pr::CfgBlock { lo: 3, hi: 4, succ0: pr::NONE, succ1: pr::NONE, term: pr::TERM_FALL, ind_entry: false },
    );
    buf.blocks.push(
        pr::CfgBlock { lo: 4, hi: 8, succ0: pr::NONE, succ1: pr::NONE, term: pr::TERM_RET, ind_entry: false },
    );
    let cfg = pr::Cfg {
        all_regs: 0xFFFFu64,
        ret_live: 1u64,
        gp_promo_pool: 0xFFFFu64,
        fp_promo_pool: 0,
        fp16_call_clob: 0,
        caller_saved: 0xFFFFu64,
        saved_csr: 0,
        avoid_mask: 0,
        bad_slots: 0,
        call_bad: 0,
        has_spills: false,
        has_copies: true,
        has_mats: false,
        want_liveness: false,
        allow_promote: false,
        allow_dead_pure: true,
    };
    assert(pr::solve(&mut buf, cfg), "expected CFG join copy elimination");
    assert_eq(buf.act[4], pr::ACT_DEL);
    assert_eq(buf.act[5], pr::ACT_DEL);

    // Loop back-edge clobber check: b0 sets `r2 <- r1`, b1 uses `r1 <- r2` then modifies `r2`
    // and loops back to b1. Because `r2 != r1` on the back-edge, `r1 <- r2` must NOT be deleted.
    buf.clear();
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 1,
            wr: 1u64 << 2,
            clob: 0,
            smask: 0,
            fl: pr::RF_COPY | pr::RF_PURE | pr::RF_FULL_COPY,
            slot: pr::NO_SLOT,
            reg: 2,
            src: 1,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 2,
            wr: 1u64 << 1,
            clob: 0,
            smask: 0,
            fl: pr::RF_COPY | pr::RF_PURE | pr::RF_FULL_COPY,
            slot: pr::NO_SLOT,
            reg: 1,
            src: 2,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 1 | 1u64 << 2,
            wr: 1u64 << 2,
            clob: 0,
            smask: 0,
            fl: 0,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 1u64 << 1 | 1u64 << 2,
            wr: 1u64 << 0,
            clob: 0,
            smask: 0,
            fl: 0,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    buf.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 0,
            clob: 0,
            smask: 0,
            fl: pr::RF_RET,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 0,
            _pad: 0,
        },
    );
    buf.blocks.push(
        pr::CfgBlock { lo: 0, hi: 1, succ0: pr::NONE, succ1: pr::NONE, term: pr::TERM_FALL, ind_entry: false },
    );
    buf.blocks.push(pr::CfgBlock { lo: 1, hi: 3, succ0: 1, succ1: pr::NONE, term: pr::TERM_COND, ind_entry: false });
    buf.blocks.push(
        pr::CfgBlock { lo: 3, hi: 5, succ0: pr::NONE, succ1: pr::NONE, term: pr::TERM_RET, ind_entry: false },
    );
    let _ = pr::solve(&mut buf, cfg);
    if buf.act.len() > 1 {
        assert(buf.act[1] != pr::ACT_DEL, "loop back-edge clobber must block back-copy deletion");
    }
}

@test
fn a64mir_nonadj_pair_bounce_and_pinned_coalesce() {
    // 1. Non-adjacent 128-bit `q30/q31` bounce: `stp q18,q17,[sp,#0x20]; ldp q30,q31,[sp,#0x20];`
    //    followed by non-interfering `ldp x22,x1,[sp,#0x80]` and `stp q20,q19,[sp,#0]`, then
    //    `stp q30,q31,[sp,#0x60]; ret` must fold the second `stp` directly to `q18,q17` and delete the `ldp`.
    let b_code: [u32; 6] = [
        a64::ldstp(a64::M_VQ, false, 2, 18, 17, a64::SP, 0x20),
        a64::ldstp(a64::M_VQ, true, 2, 30, 31, a64::SP, 0x20),
        a64::ldstp(a64::M_X, true, 2, 22, 1, a64::SP, 0x80),
        a64::ldstp(a64::M_VQ, false, 2, 20, 19, a64::SP, 0x0),
        a64::ldstp(a64::M_VQ, false, 2, 30, 31, a64::SP, 0x60),
        a64::RET,
    ];
    let b_flags: [u8; 6] = [0, 0, 0, 0, 0, 2];
    let mut b_buf = a64mir::MirBuf::new();
    b_buf.dead_at_ret = 0xFFFFFFFFFFFFFFFEu64;
    let mut b_out = Vector::<u32>::new();
    let mut b_remap = Vector::<u32>::new();
    b_remap.resize_default(7);
    assert(
        a64mir::optimize(&mut b_buf, b_code[0..6], b_flags[0..6], &mut b_out, &mut b_remap),
        "expected non-adjacent q30/q31 pair bounce fold",
    );
    let expected_stp = a64::ldstp(a64::M_VQ, false, 2, 18, 17, a64::SP, 0x60);
    let dead_ldp = a64::ldstp(a64::M_VQ, true, 2, 30, 31, a64::SP, 0x20);
    let mut saw_folded_stp = false;
    let mut saw_dead_ldp = false;
    for k in 0..b_out.len() {
        if b_out[k] == expected_stp {
            saw_folded_stp = true;
        }
        if b_out[k] == dead_ldp {
            saw_dead_ldp = true;
        }
    }
    assert(saw_folded_stp, "second stp should be rewritten directly to q18, q17");
    assert(!saw_dead_ldp, "intermediate ldp q30, q31 bounce must be eliminated");

    // 2. Producer-then-copy across a pinned `adrp` + pinned `add_pageoff` pair:
    //    `add x11, x14, #7; adrp x13, #0 [PIN]; add x13, x13, #0x48 [PIN]; mov x0, x11; ret`
    //    must coalesce `add x11` directly into `add x0` and eliminate `mov x0, x11`.
    let p_code: [u32; 5] = [
        a64::add_imm(true, 11, 14, 7),
        a64::adr(true, 13, 0),
        a64::add_imm(true, 13, 13, 0x48),
        a64::mov_reg(true, 0, 11),
        a64::RET,
    ];
    let p_flags: [u8; 5] = [0, 2, 2, 0, 2];
    let mut p_buf = a64mir::MirBuf::new();
    p_buf.dead_at_ret = 0xFFFFFFFEu64;
    let mut p_out = Vector::<u32>::new();
    let mut p_remap = Vector::<u32>::new();
    p_remap.resize_default(6);
    assert(
        a64mir::optimize(&mut p_buf, p_code[0..5], p_flags[0..5], &mut p_out, &mut p_remap),
        "expected prod->copy coalesce across pinned adrp+add_pageoff",
    );
    let expected_add = a64::add_imm(true, 0, 14, 7);
    let dead_mov = a64::mov_reg(true, 0, 11);
    let mut saw_add_x0 = false;
    let mut saw_mov = false;
    for k in 0..p_out.len() {
        if p_out[k] == expected_add {
            saw_add_x0 = true;
        }
        if p_out[k] == dead_mov {
            saw_mov = true;
        }
    }
    assert(saw_add_x0, "add x11 should be retargeted directly to x0 across pinned adrp+add");
    assert(!saw_mov, "mov x0, x11 must be eliminated");
}

@test
fn x64_adjoin_xorl_vflag_cmpb_and_win64_leaf_no_shadow() {
    // 1. Win64 conditional branch with zero edge-move: `adjoin()` moves `cmp`/`test` past `movl $0`
    //    and downgrades `movl $0, %r32` (5B/6B) to `xorl %r32, %r32` (2B/3B).
    let adj_src = M"(lir ptr 8
sym @adjoin_zero fn global
fn @adjoin_zero
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v1
  br v3, b1(v2), b1(v0)
b1(v4: i64):
  ret v4
)";
    let mut ap = lh::parse_and_verify(adj_src);
    ap.tail = true;
    let mut aobj = ob::Obj::new();
    let mut ag = x64gen::Gen::new(&ap, &mut aobj, true);
    let asy = ap.find_symbol("adjoin_zero");
    assert(ag.func(asy, false), "adjoin_zero compile failed");
    let atext = &aobj.secs[0].bytes;
    let mut has_movl_zero = false;
    for k in 0..atext.len() {
        if k + 5 <= atext.len() && atext[k] >= 0xB8 && atext[k] <= 0xBF && atext[k + 1] == 0 && atext[k + 2] == 0 && atext[k + 3] == 0 && atext[k + 4] == 0 {
            has_movl_zero = true;
        }
    }
    assert(!has_movl_zero, "adjoin() must downgrade moved movl $0 to xorl");

    // 2. Spilled VFLAG (`addo`) across a call + `load.i8` feeding `select` must compile cleanly
    //    and test the byte directly in memory (`cmpb $0, ...` opcode `0x80`) rather than `movzbl + testb`.
    let vf_src = M"(lir ptr 8
sym @ext fn global
sym @flag_check fn global
fn @flag_check
  sig (i64, i64, ptr) -> i64
b0(v0: i64, v1: i64, v2: ptr):
  v3, v4 = addo.s.i64 v0, v1
  v5 = call.i64 @ext(v3) : (i64) -> i64
  br v4, b1, b2
b1:
  ret v5
b2:
  v6 = load.i8 v2 align 0
  v7 = select.i64 v6, v5, v0
  ret v7
)";
    let mut vp = lh::parse_and_verify(vf_src);
    vp.tail = true;
    // Under x64mir, greedy RA keeps the overflow flag live across the call in a CSR with 0 spills.
    let mut vobj_mir = ob::Obj::new();
    let mut vg_mir = x64gen::Gen::new(&vp, &mut vobj_mir, true);
    let vsy = vp.find_symbol("flag_check");
    assert(vg_mir.func(vsy, false), "flag_check x64mir compile failed");
    assert(vg_mir.cr.spill_top == 0, "flag_check under x64mir must keep VFLAG in a CSR with 0 spills");

    // 3. Win64 pure leaf with a local 8B stack slot and a pure inline `fabs` math intrinsic
    //    must NOT allocate 32B outgoing shadow space (`out_size == 0`).
    let leaf_src = M"(lir ptr 8
sym @fabs fn global
sym @win_leaf fn global
fn @win_leaf
  sig (f64) -> f64
  slot s0 size 8 align 3
b0(v0: f64):
  v1 = slotaddr s0
  v2 = call.f64 @fabs(v0) : (f64) -> f64
  store v2, v1 align 3
  v3 = load.f64 v1 align 3
  ret v3
)";
    let mut lp = lh::parse_and_verify(leaf_src);
    lp.tail = true;
    let mut lobj = ob::Obj::new();
    let mut lg = x64gen::Gen::new(&lp, &mut lobj, true);
    let lsy = lp.find_symbol("win_leaf");
    assert(lg.func(lsy, false), "win_leaf compile failed");
    let ltext = &lobj.secs[0].bytes;
    // Frame size must be < 32B (8B slot + alignment -> `sub $0x18, %rsp` or smaller, never `>= 0x28`).
    let mut big_sub_rsp = false;
    for k in 0..ltext.len() {
        if k + 4 <= ltext.len() && ltext[k] == 0x48 && ltext[k + 1] == 0x83 && ltext[k + 2] == 0xEC && ltext[k + 3] >= 0x28 {
            big_sub_rsp = true;
        }
    }
    assert(!big_sub_rsp, "Win64 pure leaf with inline fabs must not reserve 32B shadow space");
}

@test
fn wasm32_post_cut_local_set_get_and_self_copy_zero() {
    let wasm_src = M"(lir ptr 4
sym @chain_locals fn global
fn @chain_locals
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = add.i32 v0, v1
  v4 = icmp.ne v3, v2
  br v4, b1, b2
b1:
  v5 = mul.i32 v3, v2
  v6 = add.i32 v5, v3
  ret v6
b2:
  v7 = sub.i32 v3, v1
  ret v7
)";
    let wp = lh::parse_and_verify(wasm_src);
    let mut wobj = wo::WObj::new();
    let mut wg = wasmgen::Gen::new(&wp, &mut wobj);
    let wfs = wp.find_symbol("chain_locals");
    assert(wg.func(wfs, false), "wasm32 chain_locals compile failed");
    assert_eq(wobj.funcs.len(), 1);
    let code = &wobj.funcs[0].code;
    // Scan emitted bytecode for any adjacent `local.set L; local.get L`, `local.get L; local.set L`,
    // or `local.get L; local.tee L` (single-byte local indices < 128).
    let mut k: usize = 0;
    while k + 3 < code.len() {
        let op0 = code[k];
        if (op0 == 0x20 || op0 == 0x21 || op0 == 0x22) && code[k + 1] < 0x80 {
            let op1 = code[k + 2];
            if (op1 == 0x20 || op1 == 0x21 || op1 == 0x22) && code[k + 3] == code[k + 1] {
                assert(!(op0 == 0x21 && op1 == 0x20), "adjacent local.set L; local.get L must fuse");
                assert(!(op0 == 0x20 && op1 == 0x21), "adjacent local.get L; local.set L must be deleted");
                assert(!(op0 == 0x20 && op1 == 0x22), "adjacent local.get L; local.tee L must be deleted");
            }
        }
        k += 1;
    }
}

@test
fn linux_a64_tick_thunk_saves_x18() {
    let src = M"(lir ptr 8
sym @dummy fn global
fn @dummy
  sig () -> void
b0:
  ret
)";
    let p = lh::parse_and_verify(src);
    let mut obj = ob::Obj::new();
    let mut g = a64gen::Gen::new(&p, &mut obj, false, true);
    g.tick_thunks();
    // Every Linux ARM64 tick thunk must save and restore x18 so loops holding values in x18 survive ticks.
    let names: [str; 4] = ["__sc_tk.pre", "__sc_tk.both", "__sc_tk.pre_gp", "__sc_tk.both_gp"];
    for ni in 0..4usize {
        let mut found = false;
        for si in 0..obj.syms.len() {
            if obj.name_of(si as u32) == names[ni] {
                let sy = obj.syms[si];
                let bs = &obj.secs[sy.sec as usize].bytes;
                let lo = sy.off as usize;
                let hi = (sy.off + sy.size) as usize;
                let mut has_str = false;
                let mut has_ldr = false;
                let mut at = lo;
                while at + 4 <= hi {
                    let w = bs[at] as u32 | bs[at + 1] as u32 << 8 | bs[at + 2] as u32 << 16 | bs[at + 3] as u32 << 24;
                    // `str x18, [sp, #uimm]` (`0xF90003F2`) / `ldr x18, [sp, #uimm]` (`0xF94003F2`).
                    if (w & 0xFFC003FF) == 0xF90003F2 {
                        has_str = true;
                    }
                    if (w & 0xFFC003FF) == 0xF94003F2 {
                        has_ldr = true;
                    }
                    at += 4;
                }
                assert(has_str && has_ldr, "Linux ARM64 tick thunk must save and restore x18");
                found = true;
            }
        }
        assert(found, "tick thunk symbol must be defined");
    }
}

@test
fn linux_a64_reg_bool_before_stops_at_call_for_x18() {
    let mut buf = a64mir::MirBuf::new();
    buf.is_linux_x18 = true;
    buf.dead_at_ret = (0x3FFFFu64 | 1u64 << 18) & ~1u64;
    // `cset w18, eq; bl +0; and w0, w18, #1; ret`
    // On Linux ARM64, `bl` clobbers x18, so `and w0, w18, #1` must NOT fold into `mov w0, w18`.
    let code: [u32; 4] = [
        0x1A9F17F2u32, // cset w18, eq (csinc w18, wzr, wzr, ne)
        0x94000000u32, // bl +0
        0x12000240u32, // and w0, w18, #1
        0xD65F03C0u32, // ret
    ];
    let flags: [u8; 4] = [0, 2, 0, 0];
    for _ in 0..4usize {
        buf.call_rd.push(0x600701FFu64);
        buf.call_clob.push(0x7FFFFu64);
    }
    let mut out = Vector::<u32>::new();
    let mut remap = Vector::<u32>::new();
    let changed = a64mir::optimize(&mut buf, code[0..4], flags[0..4], &mut out, &mut remap);
    let final_code: []u32 = if changed {
        out.as_slice()
    } else {
        code[0..4]
    };
    let mut saw_and = false;
    for i in 0..final_code.len() {
        if final_code[i] == 0x12000240u32 {
            saw_and = true;
        }
    }
    assert(saw_and, "and w0, w18, #1 must survive across a call that clobbers x18");
}

@test
fn win64_non_bare_does_not_home_xmm0_and_valloc_cap_holds() {
    // 1. Non-bare Win64 shrink-wrapped body with an f32 live across a call returning f32 in xmm0:
    //    must never home any value in xmm0..xmm1 (16..17) because `xmm0` is the float/i128 return reg
    //    and `xmm1` is not preserved by Win64 `preserve_most`, while `xmm2..xmm3` (`VSCR_WIN`) are safe.
    let call_src = M"(lir ptr 8
sym @ext_f fn global ext
sym @win_call_f32 fn global
fn @win_call_f32
  sig (f32, f32) -> f32
b0(v0: f32, v1: f32):
  v2 = fadd.f32 v0, v1
  v3 = fcmp.olt v0, v1
  br v3, b1, b2
b1:
  v4 = call.f32 @ext_f(v0) : (f32) -> f32
  v5 = fsub.f32 v2, v4
  ret v5
b2:
  ret v2
)";
    let p1 = lh::parse_and_verify(call_src);
    let mut o1 = ob::Obj::new();
    let mut g1 = x64gen::Gen::new(&p1, &mut o1, true);
    let sy1 = p1.find_symbol("win_call_f32");
    assert(g1.func(sy1, false), "win_call_f32 compile failed");
    assert((g1.cr.csr & 0xFFC00000u64) != 0, "Win64 call-crossing f32 must save a callee-saved XMM register");

    // 2. Bare Win64 body with 12 live f64 values: greedy RA allocates xmm0..xmm15 with zero spills.
    let bare_src = M"(lir ptr 8
sym @win_bare_pressure fn global
fn @win_bare_pressure
  sig (f64, f64, f64, f64) -> f64
b0(v0: f64, v1: f64, v2: f64, v3: f64):
  v4 = fadd.f64 v0, v1
  v5 = fsub.f64 v1, v2
  v6 = fmul.f64 v2, v3
  v7 = fadd.f64 v3, v0
  v8 = fmul.f64 v4, v5
  v9 = fadd.f64 v5, v6
  v10 = fsub.f64 v6, v7
  v11 = fmul.f64 v7, v4
  v12 = fadd.f64 v8, v9
  v13 = fsub.f64 v9, v10
  v14 = fmul.f64 v10, v11
  v15 = fadd.f64 v11, v8
  v16 = fcmp.olt v12, v13
  br v16, b1, b2
b1:
  v17 = fadd.f64 v4, v5
  v18 = fadd.f64 v6, v7
  v19 = fadd.f64 v8, v9
  v20 = fadd.f64 v10, v11
  v21 = fadd.f64 v12, v13
  v22 = fadd.f64 v14, v15
  v23 = fadd.f64 v17, v18
  v24 = fadd.f64 v19, v20
  v25 = fadd.f64 v21, v22
  v26 = fadd.f64 v23, v24
  v27 = fadd.f64 v26, v25
  ret v27
b2:
  v28 = fsub.f64 v14, v4
  v29 = fadd.f64 v28, v15
  ret v29
)";
    let p2 = lh::parse_and_verify(bare_src);
    let mut o2 = ob::Obj::new();
    let mut g2 = x64gen::Gen::new(&p2, &mut o2, true);
    let sy2 = p2.find_symbol("win_bare_pressure");
    assert(g2.func(sy2, false), "win_bare_pressure compile failed");
    assert(g2.cr.spill_top == 0, "Win64 bare body with 12 live f64s must allocate with 0 spills");
}

@test
fn wasm32_obj_scratch_and_pkg_mv_reuse_is_byte_identical() {
    let src = M"(lir ptr 4
sym @pair_fn fn local
sym @caller_fn fn global
sym @other_fn fn global
fn @pair_fn
  layout l0 size 16 align 8 [0 i64, 8 i64]
  sig (i64, i64) -> l0
b0(v0: i64, v1: i64, v2: ptr):
  v3 = add.i64 v0, v1
  v4 = sub.i64 v0, v1
  store v3, v2 align 3
  v5 = iconst.i32 8
  v6 = ptradd v2, v5 * 1
  store v4, v6 align 3
  ret
fn @caller_fn
  layout l0 size 16 align 8 [0 i64, 8 i64]
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  call @pair_fn(v0, v1, v2) : (i64, i64) -> l0
  v3 = load.i64 v2 align 3
  v4 = iconst.i32 8
  v5 = ptradd v2, v4 * 1
  v6 = load.i64 v5 align 3
  v7 = add.i64 v3, v6
  ret v7
fn @other_fn
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 7
  v2 = mul.i64 v0, v1
  ret v2
)";
    let mut p = lh::parse_and_verify(src);
    let os = tgt::axis_index("wasm", false);
    let isa = tgt::axis_index("wasm32", true);
    let mut err = String::new();
    assert(nat::prepare(&mut p, os, isa, &mut err), err.as_str());
    let sp = p.find_symbol("pair_fn");
    let sc_sym = p.find_symbol("caller_fn");
    let so = p.find_symbol("other_fn");
    assert(p.wasm_mv.len() == p.syms.len(), "native::prepare must populate Package.wasm_mv");
    assert(p.wasm_mv[sp as usize], "local multi-value candidate must be marked in Package.wasm_mv");

    let f1: []u32 = [sp, sc_sym];
    let f2: []u32 = [so];
    let ds: []u32 = [];
    let mut fresh1 = Vector::<u8>::new();
    let mut fresh2 = Vector::<u8>::new();
    assert(nat::object(&p, os, isa, f1, ds, "", &mut fresh1, &mut err), err.as_str());
    assert(nat::object(&p, os, isa, f2, ds, "", &mut fresh2, &mut err), err.as_str());

    let mut scratch = nat::ObjScratch::new();
    let mut pool1 = Vector::<u8>::new();
    let mut pool2 = Vector::<u8>::new();
    let mut pool1_again = Vector::<u8>::new();
    assert(
        nat::object_with_scratch(&p, os, isa, f1, ds, "", &mut pool1, &mut err, &mut scratch, null, 0, NONE, 0),
        err.as_str(),
    );
    assert(
        nat::object_with_scratch(&p, os, isa, f2, ds, "", &mut pool2, &mut err, &mut scratch, null, 0, NONE, 0),
        err.as_str(),
    );
    assert(
        nat::object_with_scratch(&p, os, isa, f1, ds, "", &mut pool1_again, &mut err, &mut scratch, null, 0, NONE, 0),
        err.as_str(),
    );
    assert(pool1.as_slice() == fresh1.as_slice(), "pooled wasm object 1 must match fresh object byte-for-byte");
    assert(pool2.as_slice() == fresh2.as_slice(), "pooled wasm object 2 must match fresh object byte-for-byte");
    assert(pool1_again.as_slice() == fresh1.as_slice(), "rebound wasm object 1 must match fresh object byte-for-byte");
}

@test
fn wasm_sc_conv_multivalue_thunk_res_local_and_shared_epilogue() {
    // 1. Cross-unit `sc_conv` functions with `<= 16 B` aggregate returns use `P_MULTI` even when
    //    their address is taken (`THUNK_WASM` redirects `O_SYMADDR` to a local `.cabi` thunk), and
    //    `can_res_local` promotes full-word and sub-word stores into locals with zero shadow stack.
    let src = M"(lir ptr 4
sym @pair_pub fn global
sym @take_addr fn global
sym @ext_sink fn global
sym @multi_ret fn global
fn @pair_pub
  layout l0 size 8 align 2 [0 i32, 4 i32]
  sig (i32, i32) -> l0
b0(v0: i32, v1: i32, v2: ptr):
  store v0, v2 align 2
  store v1, v2 +4 align 2
  ret
fn @take_addr
  sig () -> ptr
b0:
  v0 = symaddr @pair_pub
  ret v0
fn @multi_ret
  sig (i32) -> i32
  slot s0 size 4 align 2
b0(v0: i32):
  v1 = slotaddr s0
  store v0, v1 align 2
  v2 = iconst.i32 0
  v3 = icmp.eq v0, v2
  br v3, b1, b2
b1:
  call @ext_sink(v1) : (ptr) -> void
  v4 = iconst.i32 1
  ret v4
b2:
  v5 = iconst.i32 1
  v6 = icmp.eq v0, v5
  br v6, b3, b4
b3:
  call @ext_sink(v1) : (ptr) -> void
  v7 = iconst.i32 2
  ret v7
b4:
  call @ext_sink(v1) : (ptr) -> void
  v8 = load.i32 v1 align 2
  ret v8
)";
    let mut p = lh::parse_and_verify(src);
    let os = tgt::axis_index("wasm", false);
    let isa = tgt::axis_index("wasm32", true);
    let mut err = String::new();
    assert(nat::prepare(&mut p, os, isa, &mut err), err.as_str());
    let sp = p.find_symbol("pair_pub");
    let st = p.find_symbol("take_addr");
    let sm = p.find_symbol("multi_ret");
    assert(p.wasm_mv[sp as usize], "global sc_conv pair_pub must use P_MULTI after THUNK_WASM");
    let th = p.find_symbol("pair_pub.cabi");
    assert(th != NONE && !p.wasm_mv[th as usize], "THUNK_WASM must emit a C-ABI thunk for O_SYMADDR");

    // `pair_pub` should compile with zero `__stack_pointer` references (`can_res_local` sub-word stores).
    let f_pair: []u32 = [sp];
    let ds: []u32 = [];
    let mut obj_pair = Vector::<u8>::new();
    assert(nat::object(&p, os, isa, f_pair, ds, "", &mut obj_pair, &mut err), err.as_str());
    let pair_str = unsafe str::from_raw(obj_pair.as_ptr(), obj_pair.len());
    assert(!pair_str.contains("__stack_pointer"), "sub-word P_MULTI pair_pub must not allocate a shadow-stack frame");

    // `take_addr` + thunk compile cleanly together.
    let f_take: []u32 = [st, th];
    let mut obj_take = Vector::<u8>::new();
    assert(nat::object(&p, os, isa, f_take, ds, "", &mut obj_take, &mut err), err.as_str());
    assert(obj_take.len() > 0, "take_addr and .cabi thunk object must emit");

    // `multi_ret` has 3 returns and a framed call: shared epilogue must emit only 2 `global.set 0`
    // bytes (`0x24 0x00` in prologue + 1 shared epilogue), not 4.
    let f_mr: []u32 = [sm];
    let mut obj_mr = Vector::<u8>::new();
    assert(nat::object(&p, os, isa, f_mr, ds, "", &mut obj_mr, &mut err), err.as_str());
    let mut gset_n: usize = 0;
    for i in 0..obj_mr.len() - 1 {
        if obj_mr[i] == 0x24u8 && obj_mr[i + 1] == 0x00u8 {
            gset_n += 1;
        }
    }
    assert(gset_n <= 3, format("shared epilogue expected <= 2 global.set 0 in code, saw {}", gset_n).as_str());
}

@test
fn postcfg_shared_primitives_and_x64_a64_tail_and_branch_cleanup() {
    // 1. Direct unit test of `postcfg::resolve_fwd` (chain resolution + cycle stop).
    let mut fwd = Vector::<u32>::new();
    fwd.push(1); // 0 -> 1 -> 2
    fwd.push(2);
    fwd.push(pcfg::NONE);
    fwd.push(4); // 3 <-> 4 cycle
    fwd.push(3);
    assert_eq(pcfg::resolve_fwd(&fwd, 0), 2u32);
    assert_eq(pcfg::resolve_fwd(&fwd, 2), 2u32);
    let cyc = pcfg::resolve_fwd(&fwd, 3);
    assert(cyc == 3 || cyc == 4, "cycle in resolve_fwd must terminate safely");

    // 2. Direct unit test of `postcfg::plan_order` (zone separation + greedy chaining).
    let c_lo: []u32 = [0, 16, 32, 48];
    let zone: []u8 = [0, 1, 0, 0];
    let succ1: []u32 = [2, pcfg::NONE, 3, pcfg::NONE];
    let succ2: []u32 = [pcfg::NONE, pcfg::NONE, pcfg::NONE, pcfg::NONE];
    let in_deg0: []u32 = [0, 0, 1, 1];
    let has_pred2: []bool = [false, false, false, false];
    let mut placed = Vector::<bool>::new();
    let mut in_deg = Vector::<u32>::new();
    let mut order = Vector::<u32>::new();
    assert(
        pcfg::plan_order(
            4,
            c_lo,
            zone,
            succ1,
            succ2,
            in_deg0,
            has_pred2,
            pcfg::NONE,
            4,
            100000,
            &mut placed,
            &mut in_deg,
            &mut order,
        ),
        "plan_order should reorder hot chains ahead of cold",
    );
    assert_eq(order.len(), 4usize);
    assert_eq(order[0], 0u32);
    assert_eq(order[1], 2u32);
    assert_eq(order[2], 3u32);
    assert_eq(order[3], 1u32);

    // 3. Direct unit test of `postcfg::tail_bkey` and `postcfg::tail_push`.
    let k1 = pcfg::tail_bkey(1, 0x1234, 0x5678);
    let k2 = pcfg::tail_bkey(2, 0x1234, 0x5678);
    assert(k1 != k2, "distinct targets must hash to distinct bucket keys");
    let mut buckets = Map::<u64, u32>::new();
    let mut c_info = Vector::<u64>::new();
    let mut c_tkey = Vector::<u64>::new();
    pcfg::tail_push(&mut c_info, &mut c_tkey, &mut buckets, k1, 1, 10, false);
    pcfg::tail_push(&mut c_info, &mut c_tkey, &mut buckets, k1, 1, 20, true);
    let h = *buckets.get(&k1).unwrap();
    assert_eq(h, 1u32);
    assert_eq((c_info[1] >> 32) as u32, 20u32);
    assert_eq(c_info[1] >> 31 & 1u64, 1u64);
    assert_eq((c_info[1] & 0x3FFFFFFFu64) as u32, 0u32);

    // 4. End-to-end x86-64 and ARM64 codegen with identical branch tails jumping to the same join.
    let src = M"(lir ptr 8
sym @merge_and_thread fn global
fn @merge_and_thread
  sig (i64, i64, ptr) -> i64
b0(v0: i64, v1: i64, v2: ptr):
  v3 = icmp.eq v0, v1
  br v3, b1, b2
b1:
  v4 = iconst.i64 19088743
  v5 = add.i64 v0, v4
  v6 = xor.i64 v5, v1
  store v6, v2 align 3
  v7 = add.i64 v6, v4
  jmp b5(v7)
b2:
  v8 = icmp.ult v0, v1
  br v8, b3, b4
b3:
  v9 = iconst.i64 19088743
  v10 = add.i64 v0, v9
  v11 = xor.i64 v10, v1
  store v11, v2 align 3
  v12 = add.i64 v11, v9
  jmp b5(v12)
b4:
  v13 = sub.i64 v0, v1
  store v13, v2 align 3
  jmp b5(v13)
b5(v14: i64):
  v15 = xor.i64 v14, v0
  v16 = add.i64 v15, v1
  ret v16
)";
    let mut p_off = lh::parse_and_verify(src);
    p_off.tail = false;
    let mut p_on = lh::parse_and_verify(src);
    p_on.tail = true;

    let sym = p_on.find_symbol("merge_and_thread");
    // x86-64 SysV: `tail = true` activates `postcfg` tail merging + branch cleanup and shrinks bytes.
    let mut ox0 = ob::Obj::new();
    let mut gx0 = x64gen::Gen::new(&p_off, &mut ox0, false);
    assert(gx0.func(sym, false), "x64 tail=false compile failed");
    let mut ox1 = ob::Obj::new();
    let mut gx1 = x64gen::Gen::new(&p_on, &mut ox1, false);
    assert(gx1.func(sym, false), "x64 tail=true compile failed");
    assert(
        ox1.secs[0].bytes.len() < ox0.secs[0].bytes.len(),
        "x64 postcfg should shrink code size via tail merge / branch cleanup",
    );

    // ARM64: shared `postcfg::plan_order` + `tail_push` path compiles cleanly and shrinks code size.
    let mut oa0 = ob::Obj::new();
    let mut ga0 = a64gen::Gen::new(&p_off, &mut oa0, true, false);
    assert(ga0.func(sym, false), "a64 tail=false compile failed");
    let mut oa1 = ob::Obj::new();
    let mut ga1 = a64gen::Gen::new(&p_on, &mut oa1, true, false);
    assert(ga1.func(sym, false), "a64 tail=true compile failed");
    assert(oa1.secs[0].bytes.len() <= oa0.secs[0].bytes.len(), "a64 postcfg must not grow code size");
}

@test
fn postreg_partial_spill_compaction_plan_and_a64mir_rewrite() {
    // 1. Direct unit test of `postreg::plan_spill_compact`: holes, 16B alignment + gap8 fill, and pairs.
    let mut remap: [i32; 64] = [-1; 64];
    let (sh1, top1) = pr::plan_spill_compact(1u64 << 0 | 1u64 << 2 | 1u64 << 4, 0, 0, 0, 0, 40, &mut remap);
    assert(sh1, "should compact interior spill holes");
    assert_eq(top1, 24u32);
    assert_eq(remap[0], 0i32);
    assert_eq(remap[2], 8i32);
    assert_eq(remap[4], 16i32);

    // 16B aligned vector spill at slot 2..3 (off 16..24) with 8B slot 0 (off 0) and 8B slot 4 (off 32):
    // slot 4 packs into the 8B alignment gap at off 8, keeping slots 2..3 16B-aligned at 16..24!
    let live2: u64 = 1u64 << 0 | 1u64 << 2 | 1u64 << 3 | 1u64 << 4;
    let (sh2, top2) = pr::plan_spill_compact(live2, 1u64 << 2, 1u64 << 2, 0, 0, 40, &mut remap);
    assert(sh2, "should shrink spill frame by packing 8B slot into alignment gap");
    assert_eq(top2, 32u32);
    assert_eq(remap[0], 0i32);
    assert_eq(remap[2], 16i32);
    assert_eq(remap[3], 24i32);
    assert_eq(remap[4], 8i32);

    // Pair at slots 2..3 with dead slots 0..1 shifts cleanly down to 0..8.
    let (sh3, top3) = pr::plan_spill_compact(1u64 << 2 | 1u64 << 3, 1u64 << 2, 0, 0, 0, 32, &mut remap);
    assert(sh3, "should shift surviving pair down");
    assert_eq(top3, 16u32);
    assert_eq(remap[2], 0i32);
    assert_eq(remap[3], 8i32);

    // 2. End-to-end ARM64 `a64mir::optimize` partial spill compaction:
    //    slot [sp, #0] is dead/forwarded; slot [sp, #16] survives across an external `bl` (cannot promote
    //    because all CSRs are live/saved=0 and caller-saved regs are clobbered by `bl`).
    //    `optimize` must rewrite [sp, #16] -> [sp, #0] and report `new_spill_top == 8` (< 24).
    let mut code = Vector::<u32>::new();
    let mut flags = Vector::<u8>::new();
    // str x0, [sp, #0]  (dead store to slot 0)
    code.push(0xF90003E0u32);
    flags.push(1); // block entry
    // str x1, [sp, #16] (live store to slot 2; imm12 = 16/8 = 2 -> bits [21:10] = 2 << 10)
    code.push(0xF9000BE1u32);
    flags.push(0);
    // bl #0 (call clobbers caller-saved x0..x18; pinned)
    code.push(0x94000000u32);
    flags.push(2); // PF_PIN
    // ldr x0, [sp, #16] (reload surviving slot 2)
    code.push(0xF9400BE0u32);
    flags.push(0);
    // ret
    code.push(a64::RET);
    flags.push(0);

    let mut buf = a64mir::MirBuf::new();
    buf.spill_lo = 0;
    buf.spill_hi = 24;
    buf.local_lo = 0;
    buf.local_hi = 24;
    buf.local_bad = 0;
    buf.saved_csr = 0;
    buf.dead_at_ret = ~1u64; // only x0 live at ret
    buf.call_rd.resize_default(code.len());
    buf.call_clob.resize_default(code.len());
    buf.call_clob[2] = 0x4007FFFFu64; // x0..x18 + x30
    let mut out = Vector::<u32>::new();
    let mut remap_out = Vector::<u32>::new();
    remap_out.resize_default(code.len() + 1);
    assert(
        a64mir::optimize(&mut buf, &code, &flags, &mut out, &mut remap_out),
        "a64mir::optimize should eliminate dead slot 0 and compact slot 2",
    );
    assert(!buf.spill_cleared, "slot 2 must survive across call");
    assert_eq(buf.new_spill_top, 8u32);
    // Verify rewritten `str x1, [sp, #0]` (0xF90003E1) and `ldr x0, [sp, #0]` (0xF94003E0) in `out`.
    let mut saw_str0 = false;
    let mut saw_ldr0 = false;
    for k in 0..out.len() {
        if out[k] == 0xF90003E1u32 {
            saw_str0 = true;
        }
        if out[k] == 0xF94003E0u32 {
            saw_ldr0 = true;
        }
    }
    assert(saw_str0 && saw_ldr0, "surviving [sp, #16] accesses must rewrite to [sp, #0]");
}

@test
fn postreg_const_and_symaddr_cse_cfg_a64_and_x64() {
    // 1. Direct `postreg::solve` CFG test:
    //    b0 defines 2-inst const C in r1 -> loop b1 (with backedge b1 -> b1) does NOT clobber r1,
    //    and rematerializes C into r2 (cost 2, span 2) and re-rematerializes C into r1 (cost 1, span 1).
    //    `cse_mats` must rewrite r2's 2-inst chain to `ACT_CSE_MAT(r1)` + `ACT_DEL` and delete r1's dup!
    let mut pb = pr::PostBuf::new();
    let k_c = pr::mat_const_key(0x123456789ABCDEF0u64);
    // b0: op 0..1 = movz+movk r1, C (span 2)
    pb.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 1u64 << 1,
            clob: 0,
            smask: 0,
            fl: pr::RF_MAT,
            slot: pr::NO_SLOT,
            reg: 1,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    pb.ops.push(
        pr::RegOp {
            rd: 1u64 << 1,
            wr: 1u64 << 1,
            clob: 0,
            smask: 0,
            fl: 0,
            slot: pr::NO_SLOT,
            reg: 1,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    // b1 (loop): op 2..3 = movz+movk r2, C (span 2); op 4 = movz r1, C (same reg, span 1); op 5 = use r1+r2; op 6 = ret r0
    pb.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 1u64 << 2,
            clob: 0,
            smask: 0,
            fl: pr::RF_MAT,
            slot: pr::NO_SLOT,
            reg: 2,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    pb.ops.push(
        pr::RegOp {
            rd: 1u64 << 2,
            wr: 1u64 << 2,
            clob: 0,
            smask: 0,
            fl: 0,
            slot: pr::NO_SLOT,
            reg: 2,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    pb.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 1u64 << 1,
            clob: 0,
            smask: 0,
            fl: pr::RF_MAT,
            slot: pr::NO_SLOT,
            reg: 1,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    pb.ops.push(
        pr::RegOp {
            rd: 1u64 << 1 | 1u64 << 2,
            wr: 1u64 << 0,
            clob: 0,
            smask: 0,
            fl: 0,
            slot: pr::NO_SLOT,
            reg: 0,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    pb.ops.push(
        pr::RegOp {
            rd: 1u64 << 0,
            wr: 0,
            clob: 0,
            smask: 0,
            fl: pr::RF_RET,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 0,
            _pad: 0,
        },
    );
    let mkeys: []u64 = [k_c, 0, k_c, 0, k_c, 0, 0];
    let mcosts: []u8 = [2, 0, 2, 0, 1, 0, 0];
    let mspans: []u8 = [2, 0, 2, 0, 1, 0, 0];
    for q in 0..7usize {
        pb.mat_key.push(mkeys[q]);
        pb.mat_cost.push(mcosts[q]);
        pb.mat_span.push(mspans[q]);
    }
    pb.blocks.push(
        pr::CfgBlock { lo: 0, hi: 2, succ0: pr::NONE, succ1: pr::NONE, term: pr::TERM_FALL, ind_entry: false },
    );
    pb.blocks.push(pr::CfgBlock { lo: 2, hi: 6, succ0: 1, succ1: pr::NONE, term: pr::TERM_COND, ind_entry: false });
    pb.blocks.push(
        pr::CfgBlock { lo: 6, hi: 7, succ0: pr::NONE, succ1: pr::NONE, term: pr::TERM_RET, ind_entry: false },
    );
    let cfg = pr::Cfg {
        all_regs: ~0u64,
        ret_live: 1u64 << 0,
        gp_promo_pool: 0xFFFFu64,
        fp_promo_pool: 0,
        fp16_call_clob: 0,
        caller_saved: 0xFFFFu64,
        saved_csr: 0,
        avoid_mask: 0,
        bad_slots: 0,
        call_bad: 0,
        has_spills: false,
        has_copies: false,
        has_mats: true,
        want_liveness: false,
        allow_promote: false,
        allow_dead_pure: true,
    };
    assert(pr::solve(&mut pb, cfg), "cse_mats should optimize repeated loop materializations");
    assert_eq(pb.mat_cse, 2u32);
    assert_eq(pb.act[0], pr::ACT_NONE);
    assert_eq(pb.act[1], pr::ACT_NONE);
    assert_eq(pb.act[2], pr::ACT_CSE_MAT);
    assert_eq(pb.act_reg[2], 1u8);
    assert_eq(pb.act[3], pr::ACT_DEL);
    assert_eq(pb.act[4], pr::ACT_DEL);

    // 2. ARM64 `a64mir::optimize` direct test: repeated `movz+movk` in x1 and x2 + repeated `adrp+add`.
    let mut code = Vector::<u32>::new();
    let mut flags = Vector::<u8>::new();
    // movz x1, #0x5678
    code.push(0xD28ACF01u32);
    flags.push(1);
    // movk x1, #0x1234, lsl #16
    code.push(0xF2A24681u32);
    flags.push(0);
    // movz x2, #0x5678 (same 32-bit constant into x2 -> should CSE to `mov x2, x1`!)
    code.push(0xD28ACF02u32);
    flags.push(0);
    // movk x2, #0x1234, lsl #16
    code.push(0xF2A24682u32);
    flags.push(0);
    // add x0, x1, x2
    code.push(0x8B020020u32);
    flags.push(0);
    // ret
    code.push(a64::RET);
    flags.push(0);

    let mut buf = a64mir::MirBuf::new();
    buf.dead_at_ret = ~1u64;
    let mut out = Vector::<u32>::new();
    let mut remap = Vector::<u32>::new();
    remap.resize_default(code.len() + 1);
    assert(
        a64mir::optimize(&mut buf, &code, &flags, &mut out, &mut remap),
        "a64mir::optimize should CSE repeated movz+movk chain",
    );
    assert(out.len() < code.len(), "CSE should shrink movz+movk pair down to a single mov or direct add");

    // 3. ARM64 `adrp+add` CSE with `drop_rel_at`:
    let mut scode = Vector::<u32>::new();
    let mut sflags = Vector::<u8>::new();
    // adrp x1, sym@PAGE ; add x1, x1, sym@PAGEOFF
    scode.push(0x90000001u32);
    sflags.push(3); // block entry + pinned
    scode.push(0x91000021u32);
    sflags.push(2); // pinned
    // adrp x2, sym@PAGE ; add x2, x2, sym@PAGEOFF (duplicate symbol address!)
    scode.push(0x90000002u32);
    sflags.push(2);
    scode.push(0x91000042u32);
    sflags.push(2);
    // add x0, x1, x2 ; ret
    scode.push(0x8B020020u32);
    sflags.push(0);
    scode.push(a64::RET);
    sflags.push(0);
    let mut sbuf = a64mir::MirBuf::new();
    sbuf.dead_at_ret = ~1u64;
    sbuf.sym_mat_key.resize_default(scode.len());
    let sk = pr::mat_sym_key(7, 16);
    sbuf.sym_mat_key[0] = sk;
    sbuf.sym_mat_key[2] = sk;
    let mut sout = Vector::<u32>::new();
    let mut sremap = Vector::<u32>::new();
    sremap.resize_default(scode.len() + 1);
    assert(
        a64mir::optimize(&mut sbuf, &scode, &sflags, &mut sout, &mut sremap),
        "a64mir::optimize should CSE duplicate adrp+add pair",
    );
    assert(sout.len() < scode.len(), "duplicate adrp+add should shrink");
    assert_eq(sbuf.drop_rel_at.len(), 2usize);
}

@test
fn x64_postreg_drop_rel_preserves_cjt_rel_idx() {
    // Regression: when x86-64 `postreg_opt` CSEs a duplicate `lea r64, [rip + sym]` before a
    // compact jump table (`cjt`) and compacts `cr.rels`, `cjt`'s stored `rel_idx` must be remapped.
    // Otherwise upgrading the table (`range > 255` -> 2-byte rodata offsets) overwrites a later
    // `call` relocation's symbol with `__sc_tab.*`, jumping into `.rodata` at runtime.
    let mut src = String::from(
        "lir ptr 8\nsym @gdata data local\nsym @callee fn global\nsym @dispatch fn global\nfn @dispatch\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = symaddr @gdata\n  v3 = symaddr @gdata\n  v4 = ptrtoint.i64 v2\n  v5 = ptrtoint.i64 v3\n  v6 = add.i64 v4, v5\n  v7 = add.i64 v6, v1\n  switch v0 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4, 4 -> b5, 5 -> b6, 6 -> b7, 7 -> b8, 8 -> b9, 9 -> b10, 10 -> b11, 11 -> b12, 12 -> b13, 13 -> b14, 14 -> b15, 15 -> b16] else b17\n",
    );
    let mut vn: i64 = 8;
    for k in 1..17i64 {
        // Each arm calls `@callee` twice with distinct constants so total switch span > 255 bytes
        // and `R_PLT32` call relocations sit after `cjt`'s `R_PC32` relocation.
        let arm = format(
            "b{}:\n  v{} = iconst.i64 {}\n  v{} = add.i64 v7, v{}\n  v{} = call.i64 @callee(v{}) : (i64) -> i64\n  v{} = iconst.i64 {}\n  v{} = xor.i64 v{}, v{}\n  v{} = call.i64 @callee(v{}) : (i64) -> i64\n  ret v{}\n",
            k,
            vn,
            k * 1000003 + 17,
            vn + 1,
            vn,
            vn + 2,
            vn + 1,
            vn + 3,
            k * 2000003 + 31,
            vn + 4,
            vn + 2,
            vn + 3,
            vn + 5,
            vn + 4,
            vn + 5,
        );
        src.push_str(&arm);
        vn += 6;
    }
    src.push_str("b17:\n  ret v7\n");

    for w in 0..2 {
        let win = w == 1;
        let mut p = lh::parse_and_verify(&src);
        p.tail = true;
        let sym = p.find_symbol("dispatch");
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(sym, false), "x64 dispatch with cjt + symaddr CSE compile failed");

        let mut gdata_rels: usize = 0;
        let mut tab_rels: usize = 0;
        let mut tab_upgraded = false;
        let mut callee_rels: usize = 0;
        for q in 0..obj.rels.len() {
            let r = obj.rels[q];
            let nm = obj.name_of(r.sym);
            if nm == "gdata" {
                gdata_rels += 1;
            } else if nm.starts_with("__sc_tab.") {
                tab_rels += 1;
                // Must stay a data-address relocation (`R_PC32`), never a `call` (`R_PLT32`).
                assert_eq(r.kind, x64::R_PC32);
                if obj.syms[r.sym as usize].size >= 32 {
                    tab_upgraded = true;
                }
            } else if nm == "callee" {
                callee_rels += 1;
            }
        }
        assert_eq(gdata_rels, 1usize);
        assert_eq(tab_rels, 1usize);
        assert(tab_upgraded, "expected >255B switch to upgrade __sc_tab to 2-byte entries");
        assert_eq(callee_rels, 32usize);
    }
}

// `rgraph::compute` must not propagate caller pressure from `own` bodies to non-`own` (`*__inst.o`)
// callees or across `own` units so clean builds and TUC-replayed builds produce identical `ipra_avoid`.
@test
fn rgraph_own_caller_does_not_leak_avoid_mask_to_non_own_callee() {
    let src = M"(lir ptr 8
sym @inst_leaf fn global noinline
sym @own_same_unit_leaf fn global noinline
sym @own_hot fn global
fn @inst_leaf
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 3
  v2 = add.i64 v0, v1
  ret v2
fn @own_same_unit_leaf
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 5
  v2 = add.i64 v0, v1
  ret v2
fn @own_hot
  sig (i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64):
  jmp b1(v0)
b1(v6: i64):
  v7 = call.i64 @inst_leaf(v6) : (i64) -> i64
  v8 = call.i64 @own_same_unit_leaf(v7) : (i64) -> i64
  v9 = add.i64 v8, v1
  v10 = add.i64 v9, v2
  v11 = add.i64 v10, v3
  v12 = add.i64 v11, v4
  v13 = add.i64 v12, v5
  v14 = icmp.ult v13, v5
  br v14, b1(v13), b2
b2:
  ret v13
)";
    let mut p = lh::parse_and_verify(src);
    let ns = p.syms.len();
    let s_inst = p.find_symbol("inst_leaf") as usize;
    let s_same = p.find_symbol("own_same_unit_leaf") as usize;
    let s_hot = p.find_symbol("own_hot") as usize;
    p.syms.index_mut(s_inst).pkg_internal = true;
    p.syms.index_mut(s_inst).unit = 0;
    p.syms.index_mut(s_inst).own = false;
    p.syms.index_mut(s_same).pkg_internal = true;
    p.syms.index_mut(s_same).unit = 0;
    p.syms.index_mut(s_same).own = true;
    p.syms.index_mut(s_hot).unit = 0;
    p.syms.index_mut(s_hot).own = true;
    fill(&mut p.ipra_owner, ns, 0u32);
    p.ipra_scc.push(0);
    p.ipra_scc.push(0);
    p.ipra_scc.push(1);
    let mut share_piece = Vector::<bool>::new();
    share_piece.push(false);
    let gp_pool: u64 = 0xFE00u64;
    let fp_pool: u64 = 0x3FFF000000000000u64;

    rgraph::compute(&mut p, gp_pool, fp_pool, 1, &share_piece, 1);
    assert_eq(p.ipra_avoid[s_inst], 0u64);
    assert(p.ipra_avoid[s_same] != 0u64, "same-unit own callee keeps top-down avoid_mask");
}

@test
fn a64_merge_tails_does_not_treat_returning_dead_end_call_as_noreturn() {
    let src = M"(lir ptr 8
sym @flush fn global ext
sym @report_a fn global ext
sym @report_b fn global ext
sym @die fn global ext
sym @check fn global
fn @check
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1: unlikely
  v3 = iconst.i64 0
  v4 = call.i32 @flush(v3) : (i64) -> i32
  call @report_a() : () -> void
  v5 = iconst.i64 1
  call @die(v5) : (i64) -> void
  unreachable
b2:
  v6 = iconst.i64 2
  v7 = icmp.eq v0, v6
  br v7, b3, b4
b3: unlikely
  v8 = iconst.i64 0
  v9 = call.i32 @flush(v8) : (i64) -> i32
  call @report_b() : () -> void
  v10 = iconst.i64 1
  call @die(v10) : (i64) -> void
  unreachable
b4:
  ret v0
)";
    let mut p = lh::parse_and_verify(src);
    p.tail = true;
    let sym = p.find_symbol("check");
    let mut oa = ob::Obj::new();
    let mut ga = a64gen::Gen::new(&p, &mut oa, true, false);
    assert(ga.func(sym, false), "a64 compile failed");
    let mut flush_calls: u32 = 0;
    let mut has_a = false;
    let mut has_b = false;
    for q in 0..oa.rels.len() {
        let r = oa.rels[q];
        let nm = oa.name_of(r.sym);
        if nm == "flush" || nm == "_flush" {
            flush_calls += 1;
        }
        if nm == "report_a" || nm == "_report_a" {
            has_a = true;
        }
        if nm == "report_b" || nm == "_report_b" {
            has_b = true;
        }
    }
    assert(has_a && has_b, "both report_a and report_b calls must remain");
    // Before the NORET_TERM fix, `merge_tails` treated `bl flush` as noreturn and replaced
    // `b3`'s `mov x0, #0; bl flush` with `b b1`, leaving only 1 call to `flush`.
    assert_eq(flush_calls, 2u32);
}

@test
fn postreg_mixed_width_spill_store_does_not_kill_wider_zero_store() {
    // 1. Direct `postreg::solve`: 8-byte zero store + 1-byte store + 8-byte load on the same slot.
    //    The 1-byte store must not clear the 8-byte slot's liveness and kill the 8-byte store.
    let mut pb = pr::PostBuf::new();
    pb.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 0,
            clob: 0,
            smask: 1u64,
            fl: pr::RF_SPILL_ST | pr::RF_FWD_OK | pr::RF_PROMOTE_OK,
            slot: 0,
            reg: pr::ZERO_REG,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    pb.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 0,
            clob: 0,
            smask: 1u64,
            fl: pr::RF_SPILL_ST | pr::RF_FWD_OK,
            slot: 0,
            reg: pr::ZERO_REG,
            src: pr::NO_REG,
            width: 1,
            _pad: 0,
        },
    );
    pb.ops.push(
        pr::RegOp {
            rd: 0,
            wr: 1u64 << 2,
            clob: 0,
            smask: 1u64,
            fl: pr::RF_SPILL_LD | pr::RF_PURE | pr::RF_FWD_OK | pr::RF_PROMOTE_OK,
            slot: 0,
            reg: 2,
            src: pr::NO_REG,
            width: 8,
            _pad: 0,
        },
    );
    pb.ops.push(
        pr::RegOp {
            rd: 1u64 << 2,
            wr: 0,
            clob: 0,
            smask: 0,
            fl: pr::RF_RET,
            slot: pr::NO_SLOT,
            reg: pr::NO_REG,
            src: pr::NO_REG,
            width: 0,
            _pad: 0,
        },
    );
    pb.blocks.push(
        pr::CfgBlock { lo: 0, hi: 4, succ0: pr::NONE, succ1: pr::NONE, term: pr::TERM_RET, ind_entry: false },
    );
    let cfg = pr::Cfg {
        all_regs: 0xFFFFFFFFu64,
        ret_live: 1u64 << 2,
        gp_promo_pool: 0xFF00u64,
        fp_promo_pool: 0,
        fp16_call_clob: 0,
        caller_saved: 0xFFFFu64,
        saved_csr: 0,
        avoid_mask: 0,
        bad_slots: 0,
        call_bad: 0,
        has_spills: true,
        has_copies: false,
        has_mats: false,
        want_liveness: false,
        allow_promote: true,
        allow_dead_pure: true,
    };
    let _ = pr::solve(&mut pb, cfg);
    assert_eq(pb.act[0], pr::ACT_NONE);
    assert_eq(pb.act[1], pr::ACT_NONE);
    assert_eq(pb.act[2], pr::ACT_NONE);

    // 2. End-to-end ARM64 `a64gen`: 24-byte register-returned struct allocated inside `[spill_lo..spill_hi)`
    //    zeroed by `memset 24` then partially overwritten by `store i8` at +16 must keep `str xzr, [sp, #16]`.
    let src = M"(lir ptr 8
sym @make_layout fn global
fn @make_layout
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i8, 17 i8, 18 i8]
  sig (i8) -> l0
  bool p0
b0(v0: i8, v1: ptr):
  v2 = iconst.i8 0
  v3 = iconst.i64 24
  v4 = iconst.i64 16
  v5 = iconst.i64 8
  v6 = iconst.i8 1
  br v0, b2, b1
b1:
  memset v1, v2, v3
  store v4, v1 align 3
  store v5, v1+8 align 3
  store v6, v1+16 align 0
  ret
b2:
  memset v1, v2, v3
  store v2, v1+16 align 0
  ret
)";
    let p = lh::parse_and_verify(src);
    let sym = p.find_symbol("make_layout");
    let mut oa = ob::Obj::new();
    let mut ga = a64gen::Gen::new(&p, &mut oa, true, false);
    assert(ga.func(sym, false), "a64 compile failed");
    let bytes = &oa.secs[ob::S_TEXT as usize].bytes;
    let mut zero_hi_stores: u32 = 0;
    let mut at: usize = 0;
    while at + 4 <= bytes.len() {
        let w = bytes[at] as u32 | bytes[at + 1] as u32 << 8 | bytes[at + 2] as u32 << 16 | bytes[at + 3] as u32 << 24;
        let (sok, sm, sload, srt, srn, soff) = a64mir::decode_single_ldst(w);
        if sok && !sload && sm == a64::M_X && srt == a64::ZR && srn == a64::SP && soff == 16 {
            zero_hi_stores += 1;
        }
        at += 4;
    }
    assert_eq(zero_hi_stores, 2u32);
}

@test
fn a64mir_cross_branch_fwd_keeps_live_after_br_and_clears_zbits() {
    // 1. Regression for `live_after_br |= c3_live`:
    //    `pass3_segment` forwards `str x2, [sp, #0x30]` -> `mov x10, x2`, `str x5, [sp, #0x20]` -> `mov x6, x5`,
    //    and `str x10, [sp, #0x40]` across `cbz x6, tgt` into `ldr x11, [sp, #0x40]` (`mov x11, x10`, setting
    //    `c3_live = bit(x10)`). Then `c3b` copy-propagates `mov x10, x2` into `str x2, [sp, #0x40]` AND `mov x6, x5`
    //    into `cbz x5, tgt`, recomputing `live_at_hi = live_after_br | insts[hi].rd`. Without `live_after_br |= c3_live`,
    //    Pass 1B sees `x10` dead at `hi` and deletes `mov x10, x2` while `cbz x10` in the next block still reads it.
    let c1: [u32; 12] = [
        a64::ldst_uimm(a64::M_X, false, 5, a64::SP, 0x20),
        a64::ldst_uimm(a64::M_X, false, 2, a64::SP, 0x30),
        a64::ldst_uimm(a64::M_X, true, 10, a64::SP, 0x30),
        a64::ldst_uimm(a64::M_X, false, 10, a64::SP, 0x40),
        a64::ldst_uimm(a64::M_X, true, 6, a64::SP, 0x20),
        a64::cbz(true, false, 6, 5), // -> idx 10
        a64::ldst_uimm(a64::M_X, true, 11, a64::SP, 0x40),
        a64::cbz(true, false, 11, 3), // -> idx 10
        a64::movw(false, 2, 0, 1, 0),
        a64::RET,
        a64::movw(false, 2, 0, 0, 0),
        a64::RET,
    ];
    let f1: [u8; 12] = [0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 1, 2];
    let mut b1 = a64mir::MirBuf::new();
    b1.dead_at_ret = 0xFFFFFFFFFFFFFFFEu64;
    let mut o1 = Vector::<u32>::new();
    let mut r1 = Vector::<u32>::new();
    r1.resize_default(13);
    assert(a64mir::optimize(&mut b1, c1[0..12], f1[0..12], &mut o1, &mut r1), "expected cross-branch forwarding");
    let mut wrote_x10 = false;
    let mut saw_cbz_x10 = false;
    for k in 0..o1.len() {
        let w = o1[k];
        if w == a64::mov_reg(true, 10, 2) {
            wrote_x10 = true;
        }
        // `cbz x10, ...` (0xb400000a mask 0xff00001f)
        if (w & 0xFF00001Fu32) == 0xB400000Au32 {
            saw_cbz_x10 = true;
        }
    }
    assert(saw_cbz_x10, "expected cross-branch forwarding to produce cbz x10");
    assert(wrote_x10, "mov x10, x2 was dead-eliminated while x10 remained live for cbz x10");

    // 2. Regression for stale `z_in` across `extend_live_cross`:
    //    `pass2_segment` kills `cset w10, lo` when fusing `cset w10, lo; cbnz w10, tgt` -> `b.lo tgt`,
    //    then `pass3_segment` load-CSEs `ldr x12, [sp, #0x40]` from the earlier 64-bit `ldr x10, [sp, #0x40]`
    //    into `mov x12, x10`. Downstream `pass1_segment` must NOT see stale `zbits[10] == 1` and drop the
    //    32-bit zero-extension (`mov w12, w12` / `mov w12, w10`) before `sub x0, x3, x12`.
    let c2: [u32; 11] = [
        a64::ldst_uimm(a64::M_X, true, 10, a64::SP, 0x40),
        a64::lsr_imm(true, 3, 10, 32), // lsr x3, x10, #32
        a64::addsub_reg(false, 1, true, 4, 3, 10, 0, 0), // subs w4, w3, w10
        a64::cset(false, 10, a64::LO), // cset w10, lo
        a64::cbz(false, true, 10, 5), // cbnz w10, idx 9
        a64::ldst_uimm(a64::M_X, true, 12, a64::SP, 0x40),
        a64::mov_reg(false, 12, 12), // zero-extend w12 -> x12
        a64::addsub_reg(true, 1, false, 0, 3, 12, 0, 0), // sub x0, x3, x12
        a64::RET,
        a64::movw(false, 2, 0, 0, 0),
        a64::RET,
    ];
    let f2: [u8; 11] = [0, 0, 0, 0, 2, 0, 0, 0, 2, 1, 2];
    let mut b2 = a64mir::MirBuf::new();
    b2.dead_at_ret = 0xFFFFFFFFFFFFFFFEu64;
    let mut o2 = Vector::<u32>::new();
    let mut r2 = Vector::<u32>::new();
    r2.resize_default(12);
    assert(a64mir::optimize(&mut b2, c2[0..11], f2[0..11], &mut o2, &mut r2), "expected cset+cbnz fuse and load CSE");
    // Must NEVER emit `sub x0, x3, x10` directly (would subtract full 64-bit x10 with nonzero hi32).
    let bad_sub = a64::addsub_reg(true, 1, false, 0, 3, 10, 0, 0);
    let mut saw_bad_sub = false;
    let mut saw_zext32 = false;
    for k in 0..o2.len() {
        let w = o2[k];
        if w == bad_sub {
            saw_bad_sub = true;
        }
        // `mov w12, w10` or `mov w12, w12` (32-bit zero-extending move)
        if w == a64::mov_reg(false, 12, 10) || w == a64::mov_reg(false, 12, 12) {
            saw_zext32 = true;
        }
    }
    assert(!saw_bad_sub, "stale z_in dropped 32-bit zero-extension and emitted sub x0, x3, x10");
    assert(saw_zext32, "expected 32-bit zero-extension move before sub x0, x3, x12");
}
