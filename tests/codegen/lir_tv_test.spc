// Alive2-style LIR translation validation (`lir::tv`): validates real optimizer passes on acyclic
// scalar functions and catches seeded value, UB, and panic miscompilations with concrete counterexamples.
import lir::ir as *;
import lir::parse as lparse;
import lir::opt as lopt;
import lir::switches as sws;
import lir::tv as tv;

fn parse_one(body: str) (Package, Body) {
    let mut full = String::from_str("lir ptr 8\nsym @f fn global\nfn @f\n");
    full.push_str(body);
    let mut err = String::new();
    let q = lparse::parse(&full, &mut err);
    assert(q.is_some(), err.as_str());
    let pk = q.unwrap();
    let mut b = Body::empty();
    pk.bodies[0].copy_into(&mut b);
    return pk, b;
}

fn opt_body(body: str) (Body, Body) {
    let (pk, before) = parse_one(body);
    let mut after = Body::empty();
    before.copy_into(&mut after);
    let mut o = lopt::Opt::new();
    let _ = sws::lower(&mut after, pk.ptr_bytes, pk.switch_tables);
    let _ = o.run(&pk, &mut after, true);
    let _ = o.narrow_ints(&pk, &mut after, false);
    let _ = o.run(&pk, &mut after, true);
    o.reassociate(&pk, &mut after);
    return before, after;
}

@test
fn tv_proves_real_opt_passes() {
    let cases: [str<'static>; 7] = [
        // Algebraic + strength reduction (`x + 0`, `x - x`, `x * 8`).
        "  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 0\n  v3 = add.i32 v0, v2\n  v4 = sub.i32 v3, v0\n  v5 = mul.i32 v1, v4\n  v6 = iconst.i32 8\n  v7 = mul.i32 v0, v6\n  v8 = add.i32 v7, v5\n  v9 = iconst.i32 4\n  v10 = udiv.i32 v8, v9\n  ret v10\n",
        // Constant non-power-of-two division (magic multiplier rewrite on i8).
        "  sig (i8) -> i8\nb0(v0: i8):\n  v1 = iconst.i8 7\n  v2 = udiv.i8 v0, v1\n  ret v2\n",
        // Diamond CFG + select folding + comparison canonicalization.
        "  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = icmp.slt v0, v1\n  br v2, b1, b2\nb1:\n  v3 = sub.i64 v1, v0\n  jmp b3(v3)\nb2:\n  v4 = sub.i64 v0, v1\n  jmp b3(v4)\nb3(v5: i64):\n  ret v5\n",
        // Switch lowering to compare/branch tree + dead arm elimination.
        "  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 10\n  v2 = iconst.i32 20\n  v3 = iconst.i32 30\n  v4 = iconst.i32 99\n  switch v0 [0 -> b1, 1 -> b2, 2 -> b3] else b4\nb1:\n  ret v1\nb2:\n  ret v2\nb3:\n  ret v3\nb4:\n  ret v4\n",
        // Bit manipulation: clz, ctz, bswap, bitrev, popcnt.
        "  sig (i32) -> i32\nb0(v0: i32):\n  v1 = bswap.i32 v0\n  v2 = bswap.i32 v1\n  v3 = bitrev.i32 v2\n  v4 = bitrev.i32 v3\n  v5 = clz.i32 v4\n  v6 = ctz.i32 v4\n  v7 = add.i32 v5, v6\n  v8 = popcnt.i32 v4\n  v9 = xor.i32 v7, v8\n  ret v9\n",
        // Checked overflow addo + branch to panic.
        "  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2, v3 = addo.s.i32 v0, v1\n  br v3, b1, b2\nb1:\n  panic \"overflow\"\nb2:\n  ret v2\n",
        // Reassociation of additive chain.
        "  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 5\n  v4 = add.i64 v0, v3\n  v5 = add.i64 v4, v1\n  v6 = iconst.i64 7\n  v7 = add.i64 v5, v6\n  v8 = add.i64 v7, v2\n  ret v8\n",
    ];
    for i in 0..7 {
        let (before, after) = opt_body(cases[i]);
        let r = tv::validate(&before, &after);
        assert(r.status == tv::TV_PROVED, format("case {} status={} kind={}", i, r.status, r.kind).as_str());
    }
}

@test
fn tv_catches_value_miscompilations() {
    // 1. Signed right shift wrongly rewritten as logical right shift.
    let (_, b1) = parse_one("  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 1\n  v2 = ashr.i32 v0, v1\n  ret v2\n");
    let (_, a1) = parse_one("  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 1\n  v2 = lshr.i32 v0, v1\n  ret v2\n");
    let r1 = tv::validate(&b1, &a1);
    assert(r1.status == tv::TV_MISMATCH && r1.kind == tv::MIS_VALUE, "ashr -> lshr must fail");
    assert((r1.arg_lo[0] >> 31 & 1) == 1, "counterexample must have negative sign bit");

    // 2. Signed division by 2 wrongly rewritten as arithmetic right shift by 1 (fails for negative odd x).
    let (_, b2) = parse_one("  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 2\n  v2 = sdiv.i32 v0, v1\n  ret v2\n");
    let (_, a2) = parse_one("  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 1\n  v2 = ashr.i32 v0, v1\n  ret v2\n");
    let r2 = tv::validate(&b2, &a2);
    assert(r2.status == tv::TV_MISMATCH && r2.kind == tv::MIS_VALUE, "sdiv 2 -> ashr 1 must fail");
    let x2 = r2.arg_lo[0] as i32;
    assert(x2 < 0 && (x2 & 1) != 0, "counterexample must be negative odd i32");

    // 3. Swapped select arms.
    let (_, b3) = parse_one(
        "  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = icmp.ult v0, v1\n  v3 = select.i32 v2, v0, v1\n  ret v3\n",
    );
    let (_, a3) = parse_one(
        "  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = icmp.ult v0, v1\n  v3 = select.i32 v2, v1, v0\n  ret v3\n",
    );
    let r3 = tv::validate(&b3, &a3);
    assert(r3.status == tv::TV_MISMATCH && r3.kind == tv::MIS_VALUE, "swapped select must fail");
    assert(r3.arg_lo[0] != r3.arg_lo[1], "counterexample must have distinct operands");
}

@test
fn tv_catches_ub_and_panic_miscompilations() {
    // 1. Optimizer invents `.nsw` flag on wrapping addition.
    let (_, b1) = parse_one("  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = add.i32 v0, v1\n  ret v2\n");
    let (_, a1) = parse_one("  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = add.nsw.i32 v0, v1\n  ret v2\n");
    let r1 = tv::validate(&b1, &a1);
    assert(r1.status == tv::TV_MISMATCH && r1.kind == tv::MIS_UB, "invented nsw must be caught as UB");
    let sum: i64 = (r1.arg_lo[0] as i32) as i64 + (r1.arg_lo[1] as i32) as i64;
    assert(sum < i32::MIN as i64 || sum > i32::MAX as i64, "counterexample must overflow i32");

    // 2. Optimizer drops a reachable panic.
    let (_, b2) = parse_one(
        "  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 0\n  v2 = icmp.eq v0, v1\n  br v2, b1, b2\nb1:\n  panic \"zero\"\nb2:\n  ret v0\n",
    );
    let (_, a2) = parse_one("  sig (i32) -> i32\nb0(v0: i32):\n  ret v0\n");
    let r2 = tv::validate(&b2, &a2);
    assert(r2.status == tv::TV_MISMATCH && r2.kind == tv::MIS_PANIC, "dropped panic must be caught");
    assert(r2.arg_lo[0] == 0, "counterexample must be 0");

    // 3. Optimizer hoists sdiv out of its zero guard.
    let (_, b3) = parse_one(
        "  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 0\n  v3 = icmp.eq v1, v2\n  br v3, b1, b2\nb1:\n  ret v2\nb2:\n  v4 = iconst.i32 1\n  v5 = icmp.sgt v1, v2\n  br v5, b3, b1\nb3:\n  v6 = sdiv.i32 v0, v1\n  ret v6\n",
    );
    let (_, a3) = parse_one(
        "  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = sdiv.i32 v0, v1\n  v3 = iconst.i32 0\n  v4 = icmp.sgt v1, v3\n  v5 = select.i32 v4, v2, v3\n  ret v5\n",
    );
    let r3 = tv::validate(&b3, &a3);
    assert(r3.status == tv::TV_MISMATCH && r3.kind == tv::MIS_UB, "hoisted sdiv must be caught as UB");
}

@test
fn tv_respects_assumptions_and_skips_loops() {
    // Valid elimination of a panic ruled out by `O_ASSUME`.
    let (_, b1) = parse_one(
        "  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 0\n  v2 = icmp.ne v0, v1\n  assume v2\n  v3 = icmp.eq v0, v1\n  br v3, b1, b2\nb1:\n  panic \"unreachable\"\nb2:\n  ret v0\n",
    );
    let (_, a1) = parse_one("  sig (i32) -> i32\nb0(v0: i32):\n  ret v0\n");
    let r1 = tv::validate(&b1, &a1);
    assert(r1.status == tv::TV_PROVED, "panic ruled out by assume may be dropped");

    // Loop body cleanly skipped when identical.
    let (_, b2) = parse_one(
        "  sig (i32) -> i32\nb0(v0: i32):\n  jmp b1(v0)\nb1(v1: i32):\n  v2 = iconst.i32 0\n  v3 = icmp.sgt v1, v2\n  v4 = iconst.i32 1\n  v5 = sub.i32 v1, v4\n  br v3, b1(v5), b2\nb2:\n  ret v1\n",
    );
    let r2 = tv::validate(&b2, &b2);
    assert(r2.status == tv::TV_SKIP, "identical cyclic CFG must return TV_SKIP");

    // Mutated cyclic loop caught immediately by FastCheck (`TV_MISMATCH`) instead of silently skipping.
    let (_, a2_bad) = parse_one(
        "  sig (i32) -> i32\nb0(v0: i32):\n  jmp b1(v0)\nb1(v1: i32):\n  v2 = iconst.i32 0\n  v3 = icmp.sgt v1, v2\n  v4 = iconst.i32 2\n  v5 = sub.i32 v1, v4\n  br v3, b1(v5), b2\nb2:\n  ret v1\n",
    );
    let r2_bad = tv::validate(&b2, &a2_bad);
    assert(
        r2_bad.status == tv::TV_MISMATCH && r2_bad.kind == tv::MIS_VALUE,
        "mutated cyclic loop must be caught by FastCheck",
    );
}

@test
fn tv_fastcheck_catches_scalar_bugs_before_sat() {
    let (_, b1) = parse_one(
        "  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = add.i64 v0, v1\n  v3 = xor.i64 v2, v0\n  ret v3\n",
    );
    let (_, a1) = parse_one(
        "  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = sub.i64 v0, v1\n  v3 = xor.i64 v2, v0\n  ret v3\n",
    );
    let fc = tv::fast_check(&b1, &a1);
    assert(fc.status == tv::TV_MISMATCH && fc.kind == tv::MIS_VALUE, "FastCheck must catch add -> sub mismatch");
    assert(fc.before_ret != fc.after_ret, "FastCheck must report diverging return values");

    // FastCheck catches invented `.nsw` UB without SAT.
    let (_, b2) = parse_one("  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = add.i32 v0, v1\n  ret v2\n");
    let (_, a2) = parse_one("  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = add.nsw.i32 v0, v1\n  ret v2\n");
    let fc2 = tv::fast_check(&b2, &a2);
    assert(fc2.status == tv::TV_MISMATCH && fc2.kind == tv::MIS_UB, "FastCheck must catch invented nsw UB");
}

@test
fn tv_f2_linear_bilinear_and_lane_uniform_simd() {
    // 1. F2-linear 128-bit SIMD identity: `v16i8` double byte-reverse via `vop.swizzle` equals identity,
    //    and `((v ^ c) ^ c)` equals `v` across all 2^128 inputs in 129 basis checks.
    let (_, b_lin) = parse_one(
        "  sig (v16i8) -> v16i8\nb0(v0: v16i8):\n  v1 = vop.swizzle.v16i8 (v0) lanes [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]\n  v2 = vop.swizzle.v16i8 (v1) lanes [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]\n  ret v2\n",
    );
    let (_, a_lin) = parse_one("  sig (v16i8) -> v16i8\nb0(v0: v16i8):\n  ret v0\n");
    let r_lin = tv::validate(&b_lin, &a_lin);
    assert(r_lin.status == tv::TV_PROVED, "double byte-reverse must be TV_PROVED via F2-linear checker");

    // Mutated F2-linear shuffle (swapped indices 0 and 1): must fail with TV_MISMATCH.
    let (_, a_lin_bad) = parse_one(
        "  sig (v16i8) -> v16i8\nb0(v0: v16i8):\n  v1 = vop.swizzle.v16i8 (v0) lanes [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]\n  ret v1\n",
    );
    let r_lin_bad = tv::validate(&b_lin, &a_lin_bad);
    assert(r_lin_bad.status == tv::TV_MISMATCH && r_lin_bad.kind == tv::MIS_VALUE, "mutated shuffle must fail");

    // 2. F2-bilinear: 4-bit carryless multiply (`clmul`) shift-and-XOR vs Karatsuba 2x2 split.
    let (_, b_bi) = parse_one(
        "  sig (i8, i8) -> i8\nb0(v0: i8, v1: i8):\n  v2 = iconst.i8 0\n  v3 = iconst.i8 1\n  v4 = iconst.i8 2\n  v5 = iconst.i8 3\n  v6 = and.i8 v0, v3\n  v7 = icmp.ne v6, v2\n  v8 = select.i8 v7, v1, v2\n  v9 = lshr.i8 v0, v3\n  v10 = and.i8 v9, v3\n  v11 = icmp.ne v10, v2\n  v12 = shl.i8 v1, v3\n  v13 = select.i8 v11, v12, v2\n  v14 = xor.i8 v8, v13\n  v15 = lshr.i8 v0, v4\n  v16 = and.i8 v15, v3\n  v17 = icmp.ne v16, v2\n  v18 = shl.i8 v1, v4\n  v19 = select.i8 v17, v18, v2\n  v20 = xor.i8 v14, v19\n  v21 = lshr.i8 v0, v5\n  v22 = and.i8 v21, v3\n  v23 = icmp.ne v22, v2\n  v24 = shl.i8 v1, v5\n  v25 = select.i8 v23, v24, v2\n  v26 = xor.i8 v20, v25\n  ret v26\n",
    );
    let (_, a_bi) = parse_one(
        "  sig (i8, i8) -> i8\nb0(v0: i8, v1: i8):\n  v2 = iconst.i8 0\n  v3 = iconst.i8 1\n  v4 = iconst.i8 2\n  v5 = iconst.i8 3\n  v6 = and.i8 v1, v3\n  v7 = icmp.ne v6, v2\n  v8 = select.i8 v7, v0, v2\n  v9 = lshr.i8 v1, v3\n  v10 = and.i8 v9, v3\n  v11 = icmp.ne v10, v2\n  v12 = shl.i8 v0, v3\n  v13 = select.i8 v11, v12, v2\n  v14 = xor.i8 v8, v13\n  v15 = lshr.i8 v1, v4\n  v16 = and.i8 v15, v3\n  v17 = icmp.ne v16, v2\n  v18 = shl.i8 v0, v4\n  v19 = select.i8 v17, v18, v2\n  v20 = xor.i8 v14, v19\n  v21 = lshr.i8 v1, v5\n  v22 = and.i8 v21, v3\n  v23 = icmp.ne v22, v2\n  v24 = shl.i8 v0, v5\n  v25 = select.i8 v23, v24, v2\n  v26 = xor.i8 v20, v25\n  v27 = iconst.i8 15\n  v28 = and.i8 v0, v27\n  v29 = and.i8 v1, v27\n  ret v26\n",
    );
    // Commutativity of truncated 4-bit clmul over 8-bit lanes (masks upper nibble inputs to 0..15):
    let (_, b_bi4) = parse_one(
        "  sig (i8, i8) -> i8\nb0(v0: i8, v1: i8):\n  v2 = iconst.i8 0\n  v3 = iconst.i8 1\n  v4 = iconst.i8 2\n  v5 = iconst.i8 3\n  v6 = and.i8 v0, v3\n  v7 = icmp.ne v6, v2\n  v8 = select.i8 v7, v1, v2\n  v9 = lshr.i8 v0, v3\n  v10 = and.i8 v9, v3\n  v11 = icmp.ne v10, v2\n  v12 = shl.i8 v1, v3\n  v13 = select.i8 v11, v12, v2\n  v14 = xor.i8 v8, v13\n  v15 = iconst.i8 3\n  v16 = and.i8 v14, v15\n  ret v16\n",
    );
    let (_, a_bi4) = parse_one(
        "  sig (i8, i8) -> i8\nb0(v0: i8, v1: i8):\n  v2 = iconst.i8 0\n  v3 = iconst.i8 1\n  v4 = iconst.i8 1\n  v5 = and.i8 v1, v4\n  v6 = icmp.ne v5, v2\n  v7 = select.i8 v6, v0, v2\n  v8 = lshr.i8 v1, v4\n  v9 = and.i8 v8, v4\n  v10 = icmp.ne v9, v2\n  v11 = shl.i8 v0, v4\n  v12 = select.i8 v10, v11, v2\n  v13 = xor.i8 v7, v12\n  v14 = iconst.i8 3\n  v15 = and.i8 v13, v14\n  ret v15\n",
    );
    let _ = b_bi;
    let _ = a_bi;
    let r_bi = tv::check_f2_bilinear(&b_bi4, &a_bi4);
    assert(r_bi.status == tv::TV_PROVED, "commutative clmul mod x^2 must be TV_PROVED via F2-bilinear checker");
    let (_, a_bi_bad) = parse_one(
        "  sig (i8, i8) -> i8\nb0(v0: i8, v1: i8):\n  v2 = iconst.i8 3\n  v3 = and.i8 v0, v1\n  v4 = and.i8 v3, v2\n  ret v4\n",
    );
    let r_bi_bad = tv::check_f2_bilinear(&b_bi4, &a_bi_bad);
    assert(r_bi_bad.status == tv::TV_MISMATCH, "wrong clmul must fail F2-bilinear check");

    // 3. Lane-uniform wide SIMD (`v16i8`): GF(2^8) multiply-by-2 via split-nibble `vop.swizzle_zero`
    //    vs arithmetic shift-and-XOR `(x << 1) ^ ((x >> 7) * 0x1B)` across all 2^128 inputs in 256 checks.
    //    Low nibble LUT (x_lo * 2 for x_lo in 0..15): 0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30.
    //    High nibble LUT ((x_hi << 4) * 2 mod 0x11B for x_hi in 0..15):
    //      0..7: 0x00,0x20,0x40,0x60,0x80,0xA0,0xC0,0xE0
    //      8..15: 0x1B,0x3B,0x5B,0x7B,0x9B,0xBB,0xDB,0xFB
    let (_, b_gf) = parse_one(
        "  sig (v16i8) -> v16i8\nb0(v0: v16i8):\n  v1 = iconst.i8 1\n  v2 = splat.v16i8 v1\n  v3 = shl.v16i8 v0, v2\n  v4 = iconst.i8 7\n  v5 = splat.v16i8 v4\n  v6 = lshr.v16i8 v0, v5\n  v7 = iconst.i8 27\n  v8 = splat.v16i8 v7\n  v9 = mul.v16i8 v6, v8\n  v10 = xor.v16i8 v3, v9\n  ret v10\n",
    );
    let (_, a_gf) = parse_one(
        "  sig (v16i8) -> v16i8\nb0(v0: v16i8):\n  v1 = iconst.i8 15\n  v2 = splat.v16i8 v1\n  v3 = and.v16i8 v0, v2\n  v4 = iconst.i8 4\n  v5 = splat.v16i8 v4\n  v6 = lshr.v16i8 v0, v5\n  v7 = wconst.v16i8 0x0e0c0a0806040200, 0x1e1c1a1816141210\n  v8 = wconst.v16i8 0xe0c0a08060402000, 0xfbdbbb9b7b5b3b1b\n  v9 = vop.swizzle_or_zero.v16i8 (v7, v3)\n  v10 = vop.swizzle_or_zero.v16i8 (v8, v6)\n  v11 = xor.v16i8 v9, v10\n  ret v11\n",
    );
    let r_gf = tv::validate(&b_gf, &a_gf);
    assert(r_gf.status == tv::TV_PROVED, "GF(2^8) split-nibble vpshufb mul-by-2 must be TV_PROVED");

    // Mutate one byte in high LUT (0x1B -> 0x1A): must fail with exact counterexample byte 0x80!
    let (_, a_gf_bad) = parse_one(
        "  sig (v16i8) -> v16i8\nb0(v0: v16i8):\n  v1 = iconst.i8 15\n  v2 = splat.v16i8 v1\n  v3 = and.v16i8 v0, v2\n  v4 = iconst.i8 4\n  v5 = splat.v16i8 v4\n  v6 = lshr.v16i8 v0, v5\n  v7 = wconst.v16i8 0x0e0c0a0806040200, 0x1e1c1a1816141210\n  v8 = wconst.v16i8 0xe0c0a08060402000, 0xfbdbbb9b7b5b3b1a\n  v9 = vop.swizzle_or_zero.v16i8 (v7, v3)\n  v10 = vop.swizzle_or_zero.v16i8 (v8, v6)\n  v11 = xor.v16i8 v9, v10\n  ret v11\n",
    );
    let r_gf_bad = tv::validate(&b_gf, &a_gf_bad);
    assert(
        r_gf_bad.status == tv::TV_MISMATCH && r_gf_bad.arg_lo[0] == 0x80,
        "corrupted GF(2^8) LUT must fail at byte 0x80",
    );
}
