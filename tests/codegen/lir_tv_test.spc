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

    // Loop body cleanly skipped.
    let (_, b2) = parse_one(
        "  sig (i32) -> i32\nb0(v0: i32):\n  jmp b1(v0)\nb1(v1: i32):\n  v2 = iconst.i32 0\n  v3 = icmp.sgt v1, v2\n  v4 = iconst.i32 1\n  v5 = sub.i32 v1, v4\n  br v3, b1(v5), b2\nb2:\n  ret v1\n",
    );
    let r2 = tv::validate(&b2, &b2);
    assert(r2.status == tv::TV_SKIP, "cyclic CFG must return TV_SKIP");
}
