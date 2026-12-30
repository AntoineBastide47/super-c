// LIR loop mask/flag lane-accumulator counts, masked tail iterations,
// SVE/AVX-512 predication, and side if-conversion tests.
import tests::codegen::lir_loops_test::helpers as *;
import lir::ir as *;
import lir::verify as verify;
import lir::parse as lparse;
import lir::eval as leval;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;

// Loops that add the count of a mask's set lanes to an integer each iteration, the masks comparisons of
// the counter's bits with constants (a lane of all ones counts every iteration, so its accumulator wraps
// when an inner run is one iteration too long). `bytes`: byte lanes, a bound the step need not divide.
// `quads`: four masks summed first, the bound a multiple of the step. `words`: 2-byte lanes, a step of 1.
// `ints`: a 4-byte counter and sum, the count through 8 bytes. `fours`: lanes as wide as their sum. `two`:
// two sums of different lanes, the second taken from its start. `signed`, `ne`: a `<s` and a `!=` test.
// `range`: a mask and another's complement.
const LANE_COUNTS: str = M"(lir ptr 8
sym @range fn global
sym @bytes fn global
sym @quads fn global
sym @words fn global
sym @ints fn global
sym @fours fn global
sym @two fn global
sym @signed fn global
sym @ne fn global
fn @bytes
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 16
  v4 = iconst.i64 4
  v5 = wconst.v16i8 0x8040201003020100, 0x7ffeffffff55aa11
  jmp b1(v0, v2)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v1
  br v8, b2, b3
b2:
  v9 = lshr.i64 v6, v4
  v10 = trunc.i8 v9
  v11 = splat.v16i8 v10
  v12 = vcmp.ule.v16i8 v11, v5
  v13 = vop.reduce_add.i8 (v12)
  v14 = sext.i64 v13
  v15 = sub.i64 v7, v14
  v16 = add.i64 v6, v3
  jmp b1(v16, v15)
b3:
  ret v7
fn @quads
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 64
  v3 = iconst.i64 -64
  v4 = iconst.i64 6
  v5 = wconst.v16i8 0x8040201003020100, 0x7ffeffffff55aa11
  v6 = wconst.v16i8 0xff00ff00ff00ff00, 0x0102030405060708
  v7 = and.i64 v0, v3
  jmp b1(v1, v1)
b1(v8: i64, v9: i64):
  v10 = icmp.ult v8, v7
  br v10, b2, b3
b2:
  v11 = lshr.i64 v8, v4
  v12 = trunc.i8 v11
  v13 = splat.v16i8 v12
  v14 = vcmp.ule.v16i8 v13, v5
  v15 = vcmp.eq.v16i8 v13, v6
  v16 = vcmp.ugt.v16i8 v13, v6
  v17 = vcmp.ult.v16i8 v13, v5
  v18 = add.v16i8 v14, v16
  v19 = add.v16i8 v15, v17
  v20 = add.v16i8 v18, v19
  v21 = vop.reduce_add.i8 (v20)
  v22 = sext.i16 v21
  v23 = neg.i16 v22
  v24 = zext.i64 v23
  v25 = add.i64 v9, v24
  v26 = add.i64 v8, v2
  jmp b1(v26, v25)
b3:
  ret v9
fn @words
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = wconst.v8i16 0xffff7fff00010000, 0xffff00ff1234fffe
  jmp b1(v1, v1)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v0
  br v6, b2, b3
b2:
  v7 = trunc.i16 v4
  v8 = splat.v8i16 v7
  v9 = vcmp.ule.v8i16 v8, v3
  v10 = vop.reduce_add.i16 (v9)
  v11 = sext.i32 v10
  v12 = neg.i32 v11
  v13 = zext.i64 v12
  v14 = add.i64 v5, v13
  v15 = add.i64 v4, v2
  jmp b1(v15, v14)
b3:
  ret v5
fn @ints
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 2
  v3 = wconst.v16i8 0x8040201003020100, 0x7ffeffffff55aa11
  jmp b1(v1, v1)
b1(v4: i32, v5: i32):
  v6 = icmp.ult v4, v0
  br v6, b2, b3
b2:
  v7 = trunc.i8 v4
  v8 = splat.v16i8 v7
  v9 = vcmp.ule.v16i8 v8, v3
  v10 = vop.reduce_add.i8 (v9)
  v11 = sext.i64 v10
  v12 = neg.i64 v11
  v13 = trunc.i32 v12
  v14 = add.i32 v5, v13
  v15 = add.i32 v4, v2
  jmp b1(v15, v14)
b3:
  ret v5
fn @fours
  sig (i64) -> i32
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 4
  v3 = iconst.i32 0
  v4 = wconst.v4i32 0x0000000300000000, 0xffffffff00000100
  jmp b1(v1, v3)
b1(v5: i64, v6: i32):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = trunc.i32 v5
  v9 = splat.v4i32 v8
  v10 = vcmp.ule.v4i32 v9, v4
  v11 = vop.reduce_add.i32 (v10)
  v12 = sub.i32 v6, v11
  v13 = add.i64 v5, v2
  jmp b1(v13, v12)
b3:
  ret v6
fn @two
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 1000000
  v4 = wconst.v16i8 0x8040201003020100, 0x7ffeffffff55aa11
  v5 = wconst.v8i16 0xffff7fff00010000, 0xffff00ff1234fffe
  v6 = iconst.i64 20
  jmp b1(v1, v1, v3)
b1(v7: i64, v8: i64, v9: i64):
  v10 = icmp.ult v7, v0
  br v10, b2, b3
b2:
  v11 = trunc.i8 v7
  v12 = splat.v16i8 v11
  v13 = vcmp.ule.v16i8 v12, v4
  v14 = vop.reduce_add.i8 (v13)
  v15 = sext.i64 v14
  v16 = sub.i64 v8, v15
  v17 = trunc.i16 v7
  v18 = splat.v8i16 v17
  v19 = vcmp.ult.v8i16 v18, v5
  v20 = vop.reduce_add.i16 (v19)
  v21 = sext.i64 v20
  v22 = add.i64 v9, v21
  v23 = add.i64 v7, v2
  jmp b1(v23, v16, v22)
b3:
  v24 = shl.i64 v8, v6
  v25 = xor.i64 v24, v9
  ret v25
fn @signed
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  v4 = wconst.v16i8 0x8040201003020100, 0x7ffeffffff55aa11
  jmp b1(v0, v2)
b1(v5: i64, v6: i64):
  v7 = icmp.slt v5, v1
  br v7, b2, b3
b2:
  v8 = trunc.i8 v5
  v9 = splat.v16i8 v8
  v10 = vcmp.ule.v16i8 v9, v4
  v11 = vop.reduce_add.i8 (v10)
  v12 = sext.i64 v11
  v13 = sub.i64 v6, v12
  v14 = add.i64 v5, v3
  jmp b1(v14, v13)
b3:
  ret v6
fn @ne
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = wconst.v16i8 0x8040201003020100, 0x7ffeffffff55aa11
  jmp b1(v0, v2)
b1(v5: i64, v6: i64):
  v7 = icmp.ne v5, v1
  br v7, b2, b3
b2:
  v8 = trunc.i8 v5
  v9 = splat.v16i8 v8
  v10 = vcmp.ule.v16i8 v9, v4
  v11 = vop.reduce_add.i8 (v10)
  v12 = sext.i64 v11
  v13 = sub.i64 v6, v12
  v14 = add.i64 v5, v3
  jmp b1(v14, v13)
b3:
  ret v6
fn @range
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = wconst.v16i8 0x8040201003020100, 0x7ffeffffff55aa11
  v4 = wconst.v16i8 0xff00ff00ff00ff00, 0x0102030405060708
  jmp b1(v1, v1)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = trunc.i8 v5
  v9 = splat.v16i8 v8
  v10 = vcmp.ule.v16i8 v9, v3
  v11 = vcmp.eq.v16i8 v9, v4
  v12 = not.v16i8 v11
  v13 = and.v16i8 v10, v12
  v14 = vop.reduce_add.i8 (v13)
  v15 = sext.i64 v14
  v16 = sub.i64 v6, v15
  v17 = add.i64 v5, v2
  jmp b1(v17, v16)
b3:
  ret v6
)";

// Exact native result of `LANE_COUNTS::words` for trip count `n`.
const fn lane_words_ref(n: u64) u64 {
    let lanes: [u64; 8] = [0x0000, 0x0001, 0x7fff, 0xffff, 0xfffe, 0x1234, 0x00ff, 0xffff];
    let q = n / 65536;
    let r = n % 65536;
    let mut sum: u64 = 0;
    for l in lanes {
        let m = l + 1;
        sum += q * m + if r < m {
            r
        } else {
            m
        };
    }
    return sum;
}

// A sum of mask counts stays in lane accumulators (`count_lanes`): an inner loop adds each mask to a vector,
// at most as many iterations per run as the lanes count (255 for bytes, 65535 for 2-byte lanes, the bound a
// constant of that many steps), and a block adds the lanes to the sum by a widening sum between the runs. A
// loop whose counter cannot pass the bound by part of a step keeps no copy of the `reduce_add` per
// iteration; lanes as wide as their sum take no bound and no widening sum. Every trip count around a
// run's most iterations gives the loop's sum.
@test
fn sums_of_mask_counts_stay_in_lane_accumulators() {
    let (b, a) = optimized(LANE_COUNTS, VECTOR);
    let t = text_of(&a, "bytes");
    assert(t.contains("iconst.i64 4080") && t.contains("vsumw.v2i64") && t.contains(": v16i8"), t.as_str());
    assert_eq(count(&t, "vop.reduce_add.i8"), 1);
    let q = text_of(&a, "quads");
    assert(q.contains("iconst.i64 16320") && count(&q, ": v16i8") >= 4 && !q.contains("vop.reduce_add.i8"), q.as_str());
    let w = text_of(&a, "words");
    assert(w.contains("iconst.i64 65535") && w.contains("vsumw.v2i64") && !w.contains("vop.reduce_add.i16"), w.as_str());
    let i = text_of(&a, "ints");
    assert(i.contains("iconst.i32 510") && i.contains("vsumw.v2i64") && i.contains(": v16i8"), i.as_str());
    let f = text_of(&a, "fours");
    assert(f.contains(": v4i32") && !f.contains("vsumw") && !f.contains("select"), f.as_str());
    let two = text_of(&a, "two");
    assert(two.contains("iconst.i64 255") && two.contains(": v16i8") && two.contains(": v8i16"), two.as_str());
    assert(text_of(&a, "signed").contains("vsumw.v2i64") && text_of(&a, "ne").contains("vsumw.v2i64"), "the tests");
    let r = text_of(&a, "range");
    assert(r.contains("vsumw.v2i64") && count(&r, ": v16i8") >= 1 && !r.contains("vop.reduce_add.i8"), r.as_str());
    // The iterations: none, one, and around one and two runs of 255.
    let trips: [u64; 9] = [0, 1, 254, 255, 256, 257, 510, 511, 1000];
    for n in trips {
        let whole: [u64; 2] = [0, 16 * n];
        same_as(&b, &a, "bytes", whole);
        // A start and a bound the step does not divide: the loop runs the last iteration.
        let part: [u64; 2] = [7, 16 * n + 2];
        same_as(&b, &a, "bytes", part);
        let one: [u64; 1] = [64 * n + 63];
        same_as(&b, &a, "quads", one);
        let half: [u64; 1] = [2 * n + 1];
        same_as(&b, &a, "ints", half);
        let four: [u64; 1] = [4 * n + 3];
        same_as(&b, &a, "fours", four);
        let each: [u64; 1] = [n];
        same_as(&b, &a, "two", each);
        same_as(&b, &a, "range", each);
        let below: [u64; 2] = [0u64.wrapping_sub(2 * n), 5];
        same_as(&b, &a, "signed", below);
        let from: [u64; 2] = [9, 9 + n];
        same_as(&b, &a, "ne", from);
    }
    // A start past the bound runs nothing.
    let past: [u64; 2] = [48, 16];
    same_outcome(&b, &a, "bytes", past, 0, false);
    same_outcome(&b, &a, "signed", past, 0, false);
    // 2-byte lanes: verify reference formula on small counts, then check around one run of 65535.
    for n in [0u64, 1, 5, 256, 511] {
        let each: [u64; 1] = [n];
        let want = lane_words_ref(n);
        assert_eq(run_value(&b, "words", each), want);
        assert_eq(run_value(&a, "words", each), want);
    }
    let long: [u64; 3] = [65535, 65536, 65537];
    for n in long {
        let each: [u64; 1] = [n];
        assert_eq(run_value(&a, "words", each), lane_words_ref(n));
    }
    let (_, off) = optimized(LANE_COUNTS, NO_LOOPS);
    assert(!text_of(&off, "bytes").contains("vsumw"), "no lane accumulators without the budget");
    // With partial unrolling too, the inner loop unrolls as any counted loop (copies of the body and the
    // loop for the rest), and its accumulators count as before.
    let (_, un) = optimized(
        LANE_COUNTS,
        lu::Budgets {
            peel: 0,
            partial: 32,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 2,
            interleave: 2,
            fin: 0,
        },
    );
    let ur = text_of(&un, "range");
    assert(ur.contains("vsumw.v2i64") && count(&ur, "not.v16i8") >= 3, ur.as_str());
    for n in trips {
        let each: [u64; 1] = [n];
        same_as(&b, &un, "range", each);
        same_as(&b, &un, "two", each);
    }
    // A target without widening sums: the lanes widen by halves interleaved with zeros, up to 8 bytes.
    let (_, z) = optimized_with(LANE_COUNTS, VECTOR, 16, VOPS_ALL, 0, true);
    let zb = text_of(&z, "bytes");
    assert(zb.contains("vziplo.v16i8") && zb.contains("vziphi.v4i32") && !zb.contains("vsumw"), zb.as_str());
    for n in trips {
        let whole: [u64; 2] = [0, 16 * n];
        same_as(&b, &z, "bytes", whole);
        let each: [u64; 1] = [n];
        same_as(&b, &z, "two", each);
    }
}

// Loops `count_lanes` leaves, each the loop of `takes` (which it takes) but for one fact: the sum read by
// another value (`reads`), a zero extension of the negated count (`unsigned`: no count), an exit at the
// body's end (`leaves`), a step that is no power of 2 (`thirds`), a `reduce_add` of other lanes than a
// mask's (`plain`), a count two values read (`twice`), and masks of 128 lanes together, whose count's
// negation no byte holds (`many`).
@test
fn other_sums_keep_their_loops() {
    // Each function: a loop from 0 while `i <u n` of sum `v7` and a second value `v8`; its body follows
    // the mask `v12` of the counter and defines `v13` to `v18`.
    let open = M"(
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 3
  v4 = iconst.i64 900
  v5 = wconst.v16i8 0x8040201003020100, 0x7ffeffffff55aa11
  jmp b1(v1, v1, v1)
b1(v6: i64, v7: i64, v8: i64):
  v9 = icmp.ult v6, v0
  br v9, b2, b3
b2:
  v10 = trunc.i8 v6
  v11 = splat.v16i8 v10
  v12 = vcmp.ule.v16i8 v11, v5
)";
    let close = M"(b3:
  v19 = xor.i64 v7, v8
  ret v19
)";
    let bodies: [(str, str); 7] = [
        (
            "takes",
            M"(  v13 = vop.reduce_add.i8 (v12)
  v14 = sext.i64 v13
  v15 = sub.i64 v7, v14
  v16 = add.i64 v8, v2
  v17 = add.i64 v6, v2
  v18 = add.i64 v16, v2
  jmp b1(v17, v15, v18)
)"
        ),
        (
            "reads",
            M"(  v13 = vop.reduce_add.i8 (v12)
  v14 = sext.i64 v13
  v15 = sub.i64 v7, v14
  v16 = xor.i64 v8, v7
  v17 = add.i64 v6, v2
  v18 = add.i64 v16, v2
  jmp b1(v17, v15, v18)
)"
        ),
        (
            "unsigned",
            M"(  v13 = vop.reduce_add.i8 (v12)
  v14 = zext.i64 v13
  v15 = add.i64 v7, v14
  v16 = add.i64 v8, v2
  v17 = add.i64 v6, v2
  v18 = add.i64 v16, v2
  jmp b1(v17, v15, v18)
)"
        ),
        (
            "leaves",
            M"(  v13 = vop.reduce_add.i8 (v12)
  v14 = sext.i64 v13
  v15 = sub.i64 v7, v14
  v16 = add.i64 v8, v2
  v17 = add.i64 v6, v2
  v18 = icmp.ult v15, v4
  br v18, b1(v17, v15, v16), b3
)"
        ),
        (
            "thirds",
            M"(  v13 = vop.reduce_add.i8 (v12)
  v14 = sext.i64 v13
  v15 = sub.i64 v7, v14
  v16 = add.i64 v8, v2
  v17 = add.i64 v6, v3
  v18 = add.i64 v16, v2
  jmp b1(v17, v15, v18)
)"
        ),
        (
            "plain",
            M"(  v13 = vop.reduce_add.i8 (v11)
  v14 = sext.i64 v13
  v15 = sub.i64 v7, v14
  v16 = add.i64 v8, v2
  v17 = add.i64 v6, v2
  v18 = add.i64 v16, v2
  jmp b1(v17, v15, v18)
)"
        ),
        (
            "twice",
            M"(  v13 = vop.reduce_add.i8 (v12)
  v14 = sext.i64 v13
  v15 = sub.i64 v7, v14
  v16 = add.i64 v8, v14
  v17 = add.i64 v6, v2
  v18 = add.i64 v16, v2
  jmp b1(v17, v15, v18)
)"
        ),
    ];
    let mut src = String::from_str("lir ptr 8\n");
    for q in 0..7usize {
        src.format_into("sym @{} fn global\n", unsafe bodies[q].0);
    }
    src.push_str("sym @many fn global\n");
    for q in 0..7usize {
        let (name, body) = unsafe bodies[q];
        src.format_into("fn @{}{}{}{}", name, open, body, close);
    }
    src.format_into(
        "fn @many{}{}",
        open,
        M"(  v13 = vcmp.ult.v16i8 v11, v5
  v14 = vcmp.uge.v16i8 v11, v5
  v15 = vcmp.ugt.v16i8 v11, v5
  v16 = vcmp.eq.v16i8 v11, v5
  v17 = vcmp.ne.v16i8 v11, v5
  v18 = vcmp.slt.v16i8 v11, v5
  v19 = vcmp.sle.v16i8 v11, v5
  v20 = add.v16i8 v12, v13
  v21 = add.v16i8 v14, v15
  v22 = add.v16i8 v16, v17
  v23 = add.v16i8 v18, v19
  v24 = add.v16i8 v20, v21
  v25 = add.v16i8 v22, v23
  v26 = add.v16i8 v24, v25
  v27 = vop.reduce_add.i8 (v26)
  v28 = sext.i64 v27
  v29 = sub.i64 v7, v28
  v30 = add.i64 v8, v2
  v31 = add.i64 v6, v2
  jmp b1(v31, v29, v30)
b3:
  v32 = xor.i64 v7, v8
  ret v32
)",
    );
    let (b, a) = optimized(&src, VECTOR);
    let names: [str; 8] = ["takes", "reads", "unsigned", "leaves", "thirds", "plain", "twice", "many"];
    let ns: [u64; 4] = [0, 1, 300, 777];
    for q in 0..8usize {
        let name = unsafe names[q];
        let t = text_of(&a, name);
        assert_eq(t.contains("vsumw") && t.contains(": v16i8"), q == 0);
        assert_eq(!t.contains("vsumw") && !t.contains(": v16i8"), q != 0);
        for n in ns {
            let args: [u64; 1] = [n];
            same_as(&b, &a, name, args);
        }
    }
}

// Scalar loops whose sum counts flags, the lanes from the counter (iteration `i` compares `i` cut to the
// lane's width, so a lane of a byte vector counts in every vector iteration): `flag` adds a flag extended;
// `step` steps the sum by 1 on a flag (a branch around the step, which `linearize` makes a select) and
// `skip` steps it by -1 where the flag is 0; `both`, `either` and `neither` add a flag chosen by another
// (`a && b`, the first sign-extended, `a || b`, `!(a && b)`); `narrow` adds a flag of 4-byte lanes to a 1-byte sum, `words` one of
// 2-byte lanes to a 4-byte sum; `two` counts twice (one count taken from its sum) beside an `xor` of the
// lanes; `ints` counts 4-byte lanes with a 4-byte counter; `down` counts down to 0; `leave` leaves at the
// first iteration whose low 16 bits are `v2`; `short` runs at most 4095 iterations; `few` adds the count
// of a mask's lanes (`count_lanes`) in at most 127; `longs` adds a flag of 4-byte lanes to an 8-byte sum.
const FLAG_COUNTS: str = M"(lir ptr 8
sym @flag fn global
sym @step fn global
sym @skip fn global
sym @both fn global
sym @either fn global
sym @neither fn global
sym @narrow fn global
sym @words fn global
sym @two fn global
sym @ints fn global
sym @down fn global
sym @leave fn global
sym @short fn global
sym @few fn global
sym @longs fn global
fn @flag
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v0
  br v6, b2, b3
b2:
  v7 = trunc.i8 v4
  v8 = icmp.ult v7, v1
  v9 = zext.i64 v8
  v10 = add.i64 v5, v9
  v11 = add.i64 v4, v3
  jmp b1(v11, v10)
b3:
  ret v5
fn @step
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v0
  br v6, b2, b5
b2:
  v7 = trunc.i8 v4
  v8 = icmp.ult v7, v1
  br v8, b3, b4(v5)
b3:
  v9 = add.i64 v5, v3
  jmp b4(v9)
b4(v10: i64):
  v11 = add.i64 v4, v3
  jmp b1(v11, v10)
b5:
  ret v5
fn @skip
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 -1
  jmp b1(v2, v2)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b5
b2:
  v8 = trunc.i8 v5
  v9 = icmp.ult v8, v1
  br v9, b4(v6), b3
b3:
  v10 = add.i64 v6, v4
  jmp b4(v10)
b4(v11: i64):
  v12 = add.i64 v5, v3
  jmp b1(v12, v11)
b5:
  ret v6
fn @both
  sig (i64, i8, i8) -> i64
b0(v0: i64, v1: i8, v2: i8):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = trunc.i8 v5
  v9 = icmp.ult v8, v1
  v10 = sext.i64 v9
  v11 = icmp.ugt v8, v2
  v12 = select.i64 v11, v10, v3
  v13 = add.i64 v6, v12
  v14 = add.i64 v5, v4
  jmp b1(v14, v13)
b3:
  ret v6
fn @either
  sig (i64, i8, i8) -> i64
b0(v0: i64, v1: i8, v2: i8):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = trunc.i8 v5
  v9 = icmp.ugt v8, v1
  v10 = zext.i64 v9
  v11 = icmp.ult v8, v2
  v12 = select.i64 v11, v4, v10
  v13 = add.i64 v6, v12
  v14 = add.i64 v5, v4
  jmp b1(v14, v13)
b3:
  ret v6
fn @neither
  sig (i64, i8, i8) -> i64
b0(v0: i64, v1: i8, v2: i8):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = trunc.i8 v5
  v9 = icmp.ult v8, v1
  v10 = icmp.ugt v8, v2
  v11 = and.i8 v9, v10
  v12 = select.i64 v11, v3, v4
  v13 = add.i64 v6, v12
  v14 = add.i64 v5, v4
  jmp b1(v14, v13)
b3:
  ret v6
fn @narrow
  sig (i64, i32) -> i8
b0(v0: i64, v1: i32):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i8 0
  jmp b1(v2, v4)
b1(v5: i64, v6: i8):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = trunc.i32 v5
  v9 = icmp.ult v8, v1
  v10 = add.i8 v6, v9
  v11 = add.i64 v5, v3
  jmp b1(v11, v10)
b3:
  ret v6
fn @words
  sig (i64, i16) -> i32
b0(v0: i64, v1: i16):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 9
  jmp b1(v2, v4)
b1(v5: i64, v6: i32):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = trunc.i16 v5
  v9 = icmp.ult v8, v1
  v10 = zext.i32 v9
  v11 = add.i32 v6, v10
  v12 = add.i64 v5, v3
  jmp b1(v12, v11)
b3:
  ret v6
fn @two
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 20
  v5 = iconst.i8 0
  jmp b1(v2, v2, v2, v5)
b1(v6: i64, v7: i64, v8: i64, v9: i8):
  v10 = icmp.ult v6, v0
  br v10, b2, b3
b2:
  v11 = trunc.i8 v6
  v12 = icmp.ult v11, v1
  v13 = zext.i64 v12
  v14 = add.i64 v7, v13
  v15 = icmp.ugt v11, v1
  v16 = zext.i64 v15
  v17 = sub.i64 v8, v16
  v18 = xor.i8 v9, v11
  v19 = add.i64 v6, v3
  jmp b1(v19, v14, v17, v18)
b3:
  v20 = shl.i64 v7, v4
  v21 = add.i64 v20, v8
  v22 = zext.i64 v9
  v23 = xor.i64 v21, v22
  ret v23
fn @ints
  sig (i32, i32) -> i64
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = iconst.i64 0
  v5 = iconst.i32 7
  jmp b1(v2, v4)
b1(v6: i32, v7: i64):
  v8 = icmp.ult v6, v0
  br v8, b2, b3
b2:
  v9 = and.i32 v6, v5
  v10 = icmp.ult v9, v1
  v11 = zext.i64 v10
  v12 = add.i64 v7, v11
  v13 = add.i32 v6, v3
  jmp b1(v13, v12)
b3:
  ret v7
fn @down
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v0, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.ne v4, v2
  br v6, b2, b3
b2:
  v7 = sub.i64 v4, v3
  v8 = trunc.i8 v4
  v9 = icmp.ult v8, v1
  v10 = zext.i64 v9
  v11 = add.i64 v5, v10
  jmp b1(v7, v11)
b3:
  ret v5
fn @leave
  sig (i64, i8, i16) -> i64
b0(v0: i64, v1: i8, v2: i16):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b4
b2:
  v8 = trunc.i16 v5
  v9 = icmp.eq v8, v2
  br v9, b4, b3
b3:
  v10 = trunc.i8 v5
  v11 = icmp.ult v10, v1
  v12 = zext.i64 v11
  v13 = add.i64 v6, v12
  v14 = add.i64 v5, v4
  jmp b1(v14, v13)
b4:
  ret v6
fn @short
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 4095
  v5 = and.i64 v0, v4
  jmp b1(v2, v2)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v5
  br v8, b2, b3
b2:
  v9 = trunc.i8 v6
  v10 = icmp.ult v9, v1
  v11 = zext.i64 v10
  v12 = add.i64 v7, v11
  v13 = add.i64 v6, v3
  jmp b1(v13, v12)
b3:
  ret v7
fn @few
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 127
  v4 = wconst.v16i8 0x8040201003020100, 0x7ffeffffff55aa11
  v5 = and.i64 v0, v3
  jmp b1(v1, v1)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v5
  br v8, b2, b3
b2:
  v9 = trunc.i8 v6
  v10 = splat.v16i8 v9
  v11 = vcmp.ule.v16i8 v10, v4
  v12 = vop.reduce_add.i8 (v11)
  v13 = sext.i64 v12
  v14 = sub.i64 v7, v13
  v15 = add.i64 v6, v2
  jmp b1(v15, v14)
b3:
  ret v7
fn @longs
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v0
  br v6, b2, b3
b2:
  v7 = trunc.i32 v4
  v8 = icmp.ult v7, v1
  v9 = zext.i64 v8
  v10 = add.i64 v5, v9
  v11 = add.i64 v4, v3
  jmp b1(v11, v10)
b3:
  ret v5
)";

// Exact native result of `FLAG_COUNTS` function `name` on `args`.
const fn flag_count_ref(name: str, args: []u64) u64 {
    let t = args[0];
    let k = args[1] & 255;
    if name == "narrow" {
        let k32 = args[1] & 0xffffffff;
        let c = if t < k32 {
            t
        } else {
            k32
        };
        return c & 0xff;
    }
    if name == "ints" {
        let t32 = t & 0xffffffff;
        let k32 = args[1] & 0xffffffff;
        let m = if k32 < 8 {
            k32
        } else {
            8
        };
        let r = t32 % 8;
        return t32 / 8 * m + if r < m {
            r
        } else {
            m
        };
    }
    if name == "leave" {
        let stop = args[2] & 0xffff;
        let eff = if stop < t {
            stop
        } else {
            t
        };
        let q = eff / 256;
        let r = eff % 256;
        return q * k + if r < k {
            r
        } else {
            k
        };
    }
    let q = t / 256;
    let r = t % 256;
    if name == "flag" || name == "step" {
        return q * k + if r < k {
            r
        } else {
            k
        };
    }
    if name == "skip" {
        let hit = q * k + if r < k {
            r
        } else {
            k
        };
        return 0u64.wrapping_sub(t - hit);
    }
    if name == "down" {
        let mut s: u64 = 0;
        for x in 0..256u64 {
            if x < k {
                s += q + if x >= 1 && x <= r {
                    1u64
                } else {
                    0
                };
            }
        }
        return s;
    }
    if name == "two" {
        let mut lt: u64 = 0;
        let mut gt: u64 = 0;
        let mut xr: u64 = 0;
        for x in 0..256u64 {
            let c = q + if x < r {
                1u64
            } else {
                0
            };
            if x < k {
                lt += c;
            }
            if x > k {
                gt += c;
            }
            if x < r {
                xr ^= x;
            }
        }
        let v8 = 0u64.wrapping_sub(gt);
        return (lt << 20).wrapping_add(v8) ^ xr;
    }
    let m = args[2] & 255;
    let mut s: u64 = 0;
    for x in 0..256u64 {
        let c = q + if x < r {
            1u64
        } else {
            0
        };
        let hit = if name == "both" {
            x < k && x > m
        } else if name == "either" {
            x < m || x > k
        } else {
            !(x < k && x > m)
        };
        if hit {
            s += c;
        }
    }
    return s;
}

// The vectorizer keeps a count of flags in lanes as wide as the flags' masks: each vector iteration adds
// the mask to an accumulator, and the vector loop's exit adds the lanes, negated, to the sum. Lanes
// narrower than the sum hold at most their greatest value of masks, so the guard bounds the vector
// iterations of one entry (255 times the copies' lanes for bytes: 8160 with two copies of 16 lanes, 4080
// for the loop of one copy that runs their rest) and the exit enters the guard again after a full run.
// Lanes at least as wide as the sum, a counter whose type holds no more iterations, and a loop whose bound's
// greatest value is no more, take no bound.
// Every trip count around the bounds gives the loop's count, with and without widening sums.
@test
fn sums_of_flags_count_in_lane_accumulators() {
    let (b, a) = optimized_for(FLAG_COUNTS, VECTOR, 16, VOPS_ALL);
    let f = text_of(&a, "flag");
    assert(f.contains("iconst.i64 8160") && !f.contains("iconst.i64 4080") && count(&f, "add.v16i8 ") >= 2, f.as_str());
    // The widening sums are the exits' alone: two accumulators, then one.
    assert(count(&f, "vsumw.v2i64") == 3 && count(&f, "neg.v16i8") == 3 && !f.contains("sext.v"), f.as_str());
    let st = text_of(&a, "step");
    assert(st.contains("iconst.i64 8160") && count(&st, "vsumw.v2i64") == 3 && !st.contains("vsel"), st.as_str());
    let sk = text_of(&a, "skip");
    assert(sk.contains("iconst.i64 8160") && sk.contains("not.v16i8") && !sk.contains("vsel"), sk.as_str());
    assert(text_of(&a, "both").contains("and.v16i8") && text_of(&a, "either").contains("or.v16i8"), "the chains");
    let ne = text_of(&a, "neither");
    assert(ne.contains("and.v16i8") && ne.contains("not.v16i8") && ne.contains("iconst.i64 8160"), ne.as_str());
    // Lanes wider than the sum, and a 4-byte counter of 4-byte lanes: no bound, no test of a full run.
    let n = text_of(&a, "narrow");
    assert(n.contains("vop.reduce_add.i32") && n.contains(": v4i32") && !n.contains("icmp.eq"), n.as_str());
    let i = text_of(&a, "ints");
    assert(i.contains(": v4i32") && i.contains("vsumw.v2i64") && !i.contains("icmp.eq"), i.as_str());
    let w = text_of(&a, "words");
    assert(w.contains("iconst.i64 1048560") && w.contains(": v8i16") && w.contains("trunc.i32"), w.as_str());
    // 4-byte lanes under an 8-byte sum and counter: 4294967295 vector iterations of two copies of 4 lanes.
    let lg = text_of(&a, "longs");
    assert(lg.contains("iconst.i64 34359738360") && lg.contains(": v4i32") && lg.contains("vsumw.v2i64"), lg.as_str());
    let two = text_of(&a, "two");
    assert(count(&two, "vsumw.v2i64") == 6 && two.contains("vop.reduce_xor.i8"), two.as_str());
    assert(text_of(&a, "down").contains("iconst.i64 8160"), text_of(&a, "down").as_str());
    // Vectors of 8 lanes beside the exit's 2-byte lanes: the bytes' accumulators fill half a register.
    let l = text_of(&a, "leave");
    assert(l.contains(": v8i8") && l.contains("iconst.i64 4080") && l.contains("vop.reduce_or.i16"), l.as_str());
    // At most 4095 iterations: no bound for the two copies, the bound of 4080 for the single copy after them.
    let sh = text_of(&a, "short");
    assert(!sh.contains("iconst.i64 8160") && sh.contains("iconst.i64 4080") && count(&sh, "icmp.eq") == 1, sh.as_str());
    // At most 127 iterations of a mask's count: one run.
    let few = text_of(&a, "few");
    assert(few.contains(": v16i8") && few.contains("vsumw.v2i64") && !few.contains("iconst.i64 255"), few.as_str());
    for t in [0u64, 1, 126, 127, 128, 4079, 4080, 4095, 4096, 5000] {
        let x: []u64 = [t, 255];
        let sx: []u64 = [t & 4095, 255];
        let want_s = flag_count_ref("flag", sx);
        if t <= 128 {
            assert_eq(run_value(&b, "short", x), want_s);
        }
        assert_eq(run_value(&a, "short", x), want_s);
        let y: []u64 = [t];
        assert_eq(run_value(&a, "few", y), run_value(&b, "few", y));
    }
    // A target without widening sums: the same accumulators, their lanes interleaved with zeros at the exit.
    let (_, z) = optimized_with(FLAG_COUNTS, VECTOR, 16, VOPS_ALL, 0, true);
    let zf = text_of(&z, "flag");
    assert(zf.contains("iconst.i64 8160") && zf.contains("vziplo.v16i8") && !zf.contains("vsumw"), zf.as_str());
    let zi = text_of(&z, "ints");
    assert(zi.contains(": v4i32") && zi.contains("vziplo.v4i32") && !zi.contains("sext.v"), zi.as_str());
    // The iterations: around one and two runs of the two copies, and those with a run of the single copy.
    let trips: [u64; 16] = [0, 1, 15, 16, 33, 4079, 4080, 4081, 8159, 8160, 8161, 8192, 12241, 16320, 16321, 20000];
    for t in trips {
        // 255: lane 1 counts in every vector iteration. 0: every lane does where the flag is negated.
        for k in [255u64, 0] {
            let x: []u64 = [t, k];
            for name in ["flag", "step", "skip", "two", "down"] {
                let want = flag_count_ref(name, x);
                if t <= 33 {
                    assert_eq(run_value(&b, name, x), want);
                }
                assert_eq(run_value(&a, name, x), want);
                assert_eq(run_value(&z, name, x), want);
            }
            let y: []u64 = [t, k, 255 - k];
            for name in ["both", "either", "neither"] {
                let want = flag_count_ref(name, y);
                if t <= 33 {
                    assert_eq(run_value(&b, name, y), want);
                }
                assert_eq(run_value(&a, name, y), want);
            }
        }
        let all: []u64 = [t, 0xffffffff];
        let want_n = flag_count_ref("narrow", all);
        if t <= 33 {
            assert_eq(run_value(&b, "narrow", all), want_n);
        }
        assert_eq(run_value(&a, "narrow", all), want_n);
        assert_eq(run_value(&a, "longs", all), t);
        let some: []u64 = [t, 5];
        let want = flag_count_ref("ints", some);
        if t <= 33 {
            assert_eq(run_value(&b, "ints", some), want);
        }
        assert_eq(run_value(&a, "ints", some), want);
        assert_eq(run_value(&z, "ints", some), want);
        // The loop leaves at an iteration before, at and after a bound, and at none.
        for stop in [5u64, 4085, 8160, 8170, 60000] {
            let v: []u64 = [t, 255, stop];
            let want_l = flag_count_ref("leave", v);
            if t <= 33 {
                assert_eq(run_value(&b, "leave", v), want_l);
            }
            assert_eq(run_value(&a, "leave", v), want_l);
        }
    }
    // 2-byte lanes: around one run of 65535 vector iterations of the two copies, then one of the single
    // copy. Every iteration counts but those whose low 16 bits are all ones.
    let long: [u64; 5] = [1048559, 1048560, 1048561, 1048576, 1572850];
    for t in long {
        let x: []u64 = [t, 0xffff];
        assert_eq(run_value(&a, "words", x), 9 + t - (t + 1) / 65536);
        assert_eq(run_value(&z, "words", x), 9 + t - (t + 1) / 65536);
    }
    let (_, off) = optimized(FLAG_COUNTS, NO_LOOPS);
    assert(!text_of(&off, "flag").contains(": v16i8"), "no lane accumulators without the budget");
}

// Loops that call where a count or a bounds check would be (what calls left in place, as with inlining
// off, give): `count` steps its sum by a select of a call's result, `scan` tests a call's result in its
// header, whose other edge enters a cold block. A call's signature index is no value: the vectorizer and
// the bounds-check versioning read no operand of the call, each loop stays, and both compute as before.
const CALLS_IN_LOOPS: str = M"(lir ptr 8
sym @pad fn global noinline
sym @pick fn global noinline
sym @ok fn global noinline
sym @count fn global
sym @scan fn global
fn @pad
  sig (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64, v10: i64, v11: i64):
  ret v11
fn @pick
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 3
  v2 = mul.i64 v0, v1
  ret v2
fn @ok
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 1000
  v2 = icmp.ult v0, v1
  ret v2
fn @count
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = call.i64 @pad(v0, v0, v0, v0, v0, v0, v0, v0, v0, v0, v0, v0) : (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
  jmp b1(v2, v4)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = icmp.ult v5, v0
  v9 = call.i64 @pick(v5) : (i64) -> i64
  v10 = select.i64 v8, v6, v9
  v11 = add.i64 v5, v3
  jmp b1(v11, v10)
b3:
  ret v6
fn @scan
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = call.i64 @pad(v1, v1, v1, v1, v1, v1, v1, v1, v1, v1, v1, v1) : (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
  v5 = icmp.ult v2, v1
  br v5, b1(v2, v4), b4(v4)
b1(v6: i64, v7: i64):
  v8 = call.i8 @ok(v6) : (i64) -> i8
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 8
  v10 = load.i64 v9 align 3
  v11 = add.i64 v7, v10
  v12 = add.i64 v6, v3
  v13 = icmp.ult v12, v1
  br v13, b1(v12, v11), b4(v11)
b3: cold
  panic "index out of bounds"
b4(v14: i64):
  ret v14
)";

@test
fn loops_that_call_in_place_of_a_count_or_a_check_stay() {
    let (b, a) = optimized_for(CALLS_IN_LOOPS, VECTOR, 16, VOPS_ALL);
    let (_, v) = optimized(CALLS_IN_LOOPS, VERSION);
    for t in [0u64, 1, 7, 40] {
        let x: []u64 = [5, t];
        let want = run_value(&b, "count", x);
        assert_eq(run_value(&a, "count", x), want);
        assert_eq(run_value(&v, "count", x), want);
    }
    assert(
        text_of(&a, "count").contains("call.i64 @pick") && text_of(&v, "scan").contains("call.i8 @ok"),
        "the calls stay",
    );
}

// Vectors of one copy on a processor that predicates loads and stores (`Cpu.vpred`), or whose start-up
// finds SVE (`Package.sve_byte`), run what they leave as one masked iteration, a count's too: it adds the
// mask's lanes below the count left to the accumulators. After a full run of 255 vector iterations the
// accumulators hold no mask more, so the exit enters the guard again, which runs the rest (the masked
// iteration from zero when less than a vector is left). Without SVE at run time the scalar loop runs the
// rest.
@test
fn counts_of_flags_take_the_masked_last_iteration() {
    let single = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 1,
        interleave: 0,
        fin: 0,
    };
    let (b, a) = optimized_cpu(FLAG_COUNTS, single, false, 0, true);
    let (_, r) = optimized_sve(FLAG_COUNTS, single, false, 0, false, true);
    for name in ["flag", "step", "skip", "two"] {
        let t = text_of(&a, name);
        assert(t.contains("iconst.i64 4080") && t.contains("vsel.v16i8") && count(&t, "icmp.eq") == 1, t.as_str());
        assert(text_of(&r, name).contains("sys.sve"), text_of(&r, name).as_str());
    }
    let trips: [u64; 16] = [0, 1, 15, 16, 17, 4079, 4080, 4081, 4095, 4096, 4097, 8159, 8160, 8161, 8175, 8176];
    for t in trips {
        for k in [255u64, 0] {
            let x: []u64 = [t, k];
            for name in ["flag", "step", "skip", "two"] {
                let want = flag_count_ref(name, x);
                if t <= 17 {
                    assert_eq(run_value(&b, name, x), want);
                }
                assert_eq(run_value(&a, name, x), want);
                for sve in [true, false] {
                    let mut e = leval::Eval::new(&r);
                    e.sve = sve;
                    let o = e.run(r.find_symbol(name), x);
                    assert(o.kind == leval::EV_OK && o.value == want, o.msg.as_str());
                }
            }
        }
    }
}

// Sums that are no counts keep accumulators of their own lanes, with no bound on the vector iterations.
// Each is the loop of `takes` (a count) but for one fact: a flag's extension that two sums read (`shared`),
// a select of 3 and 0 (`weight`), a chain of two units, 1 and -1 (`mixed`), and an extension of a byte that
// is no flag (`plain`). Each trip count gives the loop's sums.
@test
fn sums_of_other_values_are_no_counts() {
    // Each function: a loop from 0 while `i <u n` of sums `v6` and `v7`; its body follows the byte lane
    // `v10` of the counter and its flag `v11`, and defines `v12` to `v16`.
    let open = M"(
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 -1
  jmp b1(v2, v2, v2)
b1(v5: i64, v6: i64, v7: i64):
  v8 = icmp.ult v5, v0
  br v8, b2, b3
b2:
  v9 = add.i64 v5, v3
  v10 = trunc.i8 v5
  v11 = icmp.ult v10, v1
)";
    let close = M"(  jmp b1(v9, v15, v16)
b3:
  v17 = shl.i64 v6, v3
  v18 = xor.i64 v17, v7
  ret v18
)";
    let bodies: [(str, str); 5] = [
        (
            "takes",
            M"(  v12 = zext.i64 v11
  v13 = icmp.eq v10, v1
  v14 = icmp.ne v10, v1
  v15 = add.i64 v6, v12
  v16 = add.i64 v7, v3
)"
        ),
        (
            "shared",
            M"(  v12 = zext.i64 v11
  v13 = icmp.eq v10, v1
  v14 = icmp.ne v10, v1
  v15 = add.i64 v6, v12
  v16 = xor.i64 v7, v12
)"
        ),
        (
            "weight",
            M"(  v12 = iconst.i64 3
  v13 = select.i64 v11, v12, v2
  v14 = icmp.ne v10, v1
  v15 = add.i64 v6, v13
  v16 = add.i64 v7, v3
)"
        ),
        (
            "mixed",
            M"(  v12 = icmp.eq v10, v1
  v13 = select.i64 v11, v4, v2
  v14 = select.i64 v12, v3, v13
  v15 = add.i64 v6, v14
  v16 = add.i64 v7, v3
)"
        ),
        (
            "plain",
            M"(  v12 = and.i8 v10, v1
  v13 = zext.i64 v12
  v14 = icmp.ne v10, v1
  v15 = add.i64 v6, v13
  v16 = add.i64 v7, v3
)"
        ),
    ];
    let mut src = String::from_str("lir ptr 8\n");
    for q in 0..5usize {
        src.format_into("sym @{} fn global\n", unsafe bodies[q].0);
    }
    for q in 0..5usize {
        let (name, body) = unsafe bodies[q];
        src.format_into("fn @{}{}{}{}", name, open, body, close);
    }
    let (b, a) = optimized_for(&src, VECTOR, 16, VOPS_ALL);
    for q in 0..5usize {
        let name = unsafe bodies[q].0;
        let t = text_of(&a, name);
        assert_eq(t.contains(": v16i8") && t.contains("iconst.i64 8160"), q == 0);
        // The others vectorize with accumulators of the sum's lanes.
        let wide = t.contains(": v2i64") && !t.contains(": v16i8") && !t.contains("iconst.i64 8160");
        assert(wide == (q != 0), t.as_str());
        for n in [0u64, 33, 8161, 8300] {
            for k in [255u64, 0, 100] {
                let x: []u64 = [n, k];
                assert_eq(run_value(&a, name, x), run_value(&b, name, x));
            }
        }
    }
}

// The count of a comparison's mask bits that something else also reads: of 16 lanes of 4 bytes (four
// registers) the bits' count stays (`opt` `bits_kept`), as a second sum of the lane masks takes more
// instructions; of 4 lanes (one register) the count is the lane masks' sum (`mask_count`). Each returns
// the bits and the count as before.
@test
fn a_count_of_mask_bits_read_elsewhere_stays_a_count() {
    let src = M"(lir ptr 8
sym @wide fn global noinline
sym @narrow fn global noinline
sym @drive fn global
fn @wide
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.v16f32 v0 align 2
  v3 = load.v16f32 v1 align 2
  v4 = vop.gt.i16 (v2, v3)
  v5 = zext.i64 v4
  v6 = popcnt.i64 v5
  v7 = iconst.i64 16
  v8 = shl.i64 v5, v7
  v9 = or.i64 v8, v6
  ret v9
fn @narrow
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 2
  v3 = load.v4f32 v1 align 2
  v4 = vop.gt.i8 (v2, v3)
  v5 = zext.i64 v4
  v6 = popcnt.i64 v5
  v7 = iconst.i64 16
  v8 = shl.i64 v5, v7
  v9 = or.i64 v8, v6
  ret v9
fn @drive
  sig (i64) -> i64
  slot s0 size 64 align 4
  slot s1 size 64 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 16
  v6 = iconst.i64 7
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v5
  br v8, b2, b3
b2:
  v9 = mul.i64 v7, v0
  v10 = and.i64 v9, v6
  v11 = sitofp.f32 v10
  v12 = ptradd v1, v7 * 4
  store v11, v12 align 2
  v13 = sitofp.f32 v7
  v14 = ptradd v2, v7 * 4
  store v13, v14 align 2
  v15 = add.i64 v7, v4
  jmp b1(v15)
b3:
  v16 = call.i64 @wide(v1, v2) : (ptr, ptr) -> i64
  v17 = call.i64 @narrow(v1, v2) : (ptr, ptr) -> i64
  v18 = iconst.i64 32
  v19 = shl.i64 v17, v18
  v20 = xor.i64 v16, v19
  ret v20
)";
    let (b, a) = optimized_for(src, NO_LOOPS, 16, VOPS_ALL);
    let w = text_of(&a, "wide");
    assert(w.contains("popcnt"), w.as_str());
    let n = text_of(&a, "narrow");
    assert(!n.contains("popcnt"), n.as_str());
    for k in 0..9u64 {
        let args: []u64 = [k];
        same_as(&b, &a, "drive", args);
    }
}

// The count of a comparison of 16 byte lanes on a target without a movemask: the bits' sum widens the
// lane masks to 2 bytes (`opt` `mask_sum`), and the count sums the comparison's own byte lanes
// (`mask_count`), no widened ones (`count`). The count of an `and`, an `or` and a complement of masks' bits
// sums those operations of the lane masks (`counted_mask`, `both`); an `xor` with the bits of half the
// lanes is no complement, and its count stays (`half`). Each returns the count as before.
@test
fn a_count_of_mask_lanes_sums_the_narrow_masks() {
    let src = M"(lir ptr 8
sym @count fn global noinline
sym @both fn global noinline
sym @half fn global noinline
sym @drive fn global
fn @count
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vop.eq.i16 (v2, v3)
  v5 = zext.i64 v4
  v6 = popcnt.i64 v5
  ret v6
fn @both
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vop.ge.i16 (v2, v3)
  v5 = vop.ne.i16 (v2, v3)
  v6 = and.i16 v4, v5
  v7 = iconst.i16 -1
  v8 = xor.i16 v6, v7
  v9 = vop.lt.i16 (v3, v2)
  v10 = iconst.i8 1
  v11 = splat.v16i8 v10
  v12 = vop.eq.i16 (v2, v11)
  v13 = or.i16 v9, v12
  v14 = and.i16 v8, v13
  v15 = zext.i64 v14
  v16 = popcnt.i64 v15
  ret v16
fn @half
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vop.eq.i16 (v2, v3)
  v5 = iconst.i16 255
  v6 = xor.i16 v4, v5
  v7 = zext.i64 v6
  v8 = popcnt.i64 v7
  ret v8
fn @drive
  sig (i64) -> i64
  slot s0 size 16 align 4
  slot s1 size 16 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 16
  v6 = iconst.i64 3
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v5
  br v8, b2, b3
b2:
  v9 = mul.i64 v7, v0
  v10 = and.i64 v9, v6
  v11 = trunc.i8 v10
  v12 = ptradd v1, v7 * 1
  store v11, v12 align 0
  v13 = and.i64 v7, v6
  v14 = trunc.i8 v13
  v15 = ptradd v2, v7 * 1
  store v14, v15 align 0
  v16 = add.i64 v7, v4
  jmp b1(v16)
b3:
  v17 = call.i64 @count(v1, v2) : (ptr, ptr) -> i64
  v18 = call.i64 @both(v1, v2) : (ptr, ptr) -> i64
  v19 = call.i64 @half(v1, v2) : (ptr, ptr) -> i64
  v20 = iconst.i64 8
  v21 = shl.i64 v18, v20
  v22 = iconst.i64 16
  v23 = shl.i64 v19, v22
  v24 = xor.i64 v17, v21
  v25 = xor.i64 v24, v23
  ret v25
)";
    let (b, a) = optimized_for(src, NO_LOOPS, 16, VOPS_ALL);
    let c = text_of(&a, "count");
    assert(c.contains("vop.reduce_add.i8") && !c.contains("v8i16") && !c.contains("popcnt"), c.as_str());
    let both = text_of(&a, "both");
    assert(both.contains("and.v16i8") && both.contains("or.v16i8") && both.contains("not.v16i8"), both.as_str());
    assert(both.contains("vop.reduce_add.i8") && !both.contains("v8i16") && !both.contains("popcnt"), both.as_str());
    assert(text_of(&a, "half").contains("popcnt"), "half the lanes' bits are no complement");
    for k in 0..6u64 {
        let args: []u64 = [k];
        same_as(&b, &a, "drive", args);
    }
}

// A vector wider than a register splits into register-wide parts (`lir::wide`): its loads, its lane-wise
// operations and its stores by parts, a splat once; loads and lane-wise operations in a row part by part
// (`riders`) when their parts may not fit the registers (`crowded`). A choice by a comparison's mask bits
// selects by the
// parts' lane masks (`opt` `mask_choose`); without a movemask the bits returned are the lanes' bits
// summed (`mask_sum`).
@test
fn wide_vectors_split_into_registers() {
    let src = M"(lir ptr 8
sym @axpy fn global noinline
sym @pick fn global noinline
sym @drive fn global
fn @pick
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.v8f32 v0 align 2
  v3 = load.v8f32 v1 align 2
  v4 = vop.gt.i8 (v2, v3)
  v5 = vop.lt.i8 (v2, v3)
  v6 = or.i8 v4, v5
  v7 = vop.choose.v8f32 (v4, v2, v3)
  store v7, v0 align 2
  v8 = zext.i64 v6
  ret v8
fn @axpy
  sig (ptr, ptr, f32) -> void
b0(v0: ptr, v1: ptr, v2: f32):
  v3 = splat.v16f32 v2
  v4 = load.v16f32 v1 align 2
  v5 = load.v16f32 v0 align 2
  v6 = fmul.v16f32 v3, v4
  v7 = fadd.v16f32 v6, v5
  store v7, v0 align 2
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 64 align 4
  slot s1 size 64 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 16
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v5
  br v7, b2, b3
b2:
  v8 = add.i64 v6, v0
  v9 = sitofp.f32 v8
  v10 = ptradd v1, v6 * 4
  store v9, v10 align 2
  v11 = ptradd v2, v6 * 4
  store v9, v11 align 2
  v12 = add.i64 v6, v4
  jmp b1(v12)
b3:
  v13 = fconst.f32 0x40000000
  call @axpy(v1, v2, v13) : (ptr, ptr, f32) -> void
  v14 = load.f32 v1+60 align 2
  v15 = fptosi.i64 v14
  v16 = ptradd v2, v0 * 4
  v17 = fconst.f32 0x41000000
  store v17, v16 align 2
  v18 = call.i64 @pick(v1, v2) : (ptr, ptr) -> i64
  v19 = iconst.i64 8
  v20 = shl.i64 v18, v19
  v21 = load.f32 v1+12 align 2
  v22 = fptosi.i64 v21
  v23 = add.i64 v15, v20
  v24 = add.i64 v23, v22
  ret v24
)";
    let (b, a) = optimized_for(src, NO_LOOPS, 16, 0);
    let t = text_of(&a, "axpy");
    assert(
        count(&t, "load.v4f32") == 8 && count(&t, "fadd.v4f32") == 4 && count(&t, "splat.v4f32") == 1 && !t.contains(
            "v16f32",
        ),
        t.as_str(),
    );
    // With 8 registers for reductions (16 in all), the 20 parts the loads and the lane-wise operations
    // read or make go part by part: a part's sum comes before the next part's loads. A target that states
    // none keeps them instruction by instruction.
    let fa = t.as_str().find("fadd.v4f32");
    assert(fa >= 0 && !t.as_str().slice(fa as usize, t.len()).contains("load.v4f32"), t.as_str());
    let (_, few) = optimized_with(src, NO_LOOPS, 16, 0, 8, false);
    let tf = text_of(&few, "axpy");
    let ff = tf.as_str().find("fadd.v4f32");
    assert(ff >= 0 && tf.as_str().slice(ff as usize, tf.len()).contains("load.v4f32"), tf.as_str());
    let p = text_of(&a, "pick");
    assert(count(&p, "vcmp.ogt.v4i32") == 2 && count(&p, "vsel.v4f32") == 2, p.as_str());
    assert(!p.contains("vop.choose") && !p.contains("v8f32"), p.as_str());
    let ks: [u64; 3] = [0, 3, 6];
    for k in 0..3usize {
        let args: []u64 = [unsafe ks[k]];
        same_as(&b, &a, "drive", args);
    }
}

// A choice by bits that are no comparison's mask selects by a lane mask made of the bits (`opt`
// `bits_lanes`): the bits in every lane, ANDed with each lane's bit and compared with it; 8-byte lanes
// through two 4-byte ones each, 16 byte lanes through 16-bit ones. A loop that keeps the bits makes the
// mask before it. Each mask chooses as before.
@test
fn a_choice_by_bits_selects_by_their_lane_mask() {
    let src = M"(lir ptr 8
sym @f4 fn global noinline
sym @d2 fn global noinline
sym @b16 fn global noinline
sym @drive fn global
fn @f4
  sig (i64, ptr, ptr, i64) -> void
b0(v0: i64, v1: ptr, v2: ptr, v3: i64):
  v4 = trunc.i8 v0
  v5 = iconst.i64 0
  v6 = iconst.i64 4
  jmp b1(v5)
b1(v7: i64):
  v8 = icmp.ult v7, v3
  br v8, b2, b3
b2:
  v9 = ptradd v1, v7 * 4
  v10 = ptradd v2, v7 * 4
  v11 = load.v4f32 v9 align 2
  v12 = load.v4f32 v10 align 2
  v13 = vop.choose.v4f32 (v4, v11, v12)
  store v13, v9 align 2
  v14 = add.i64 v7, v6
  jmp b1(v14)
b3:
  ret
fn @d2
  sig (i64, ptr, ptr) -> void
b0(v0: i64, v1: ptr, v2: ptr):
  v3 = trunc.i8 v0
  v4 = load.v2f64 v1 align 3
  v5 = load.v2f64 v2 align 3
  v6 = vop.choose.v2f64 (v3, v4, v5)
  store v6, v1 align 3
  ret
fn @b16
  sig (i64, ptr, ptr) -> void
b0(v0: i64, v1: ptr, v2: ptr):
  v3 = trunc.i16 v0
  v4 = load.v16i8 v1 align 0
  v5 = load.v16i8 v2 align 0
  v6 = vop.choose.v16i8 (v3, v4, v5)
  store v6, v1 align 0
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 16 align 4
  slot s1 size 16 align 4
  slot s2 size 16 align 4
  slot s3 size 16 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = iconst.i64 578437695752307201
  v6 = iconst.i64 1157159078456920585
  v7 = iconst.i64 8174723217654970232
  v8 = iconst.i64 8753444600359583584
  store v5, v1 align 3
  store v6, v1+8 align 3
  store v5, v3 align 3
  store v6, v3+8 align 3
  store v5, v4 align 3
  store v6, v4+8 align 3
  store v7, v2 align 3
  store v8, v2+8 align 3
  v9 = iconst.i64 4
  call @f4(v0, v1, v2, v9) : (i64, ptr, ptr, i64) -> void
  v10 = lshr.i64 v0, v9
  call @d2(v10, v3, v2) : (i64, ptr, ptr) -> void
  call @b16(v0, v4, v2) : (i64, ptr, ptr) -> void
  v11 = load.i64 v1 align 3
  v12 = load.i64 v1+8 align 3
  v13 = load.i64 v3 align 3
  v14 = load.i64 v3+8 align 3
  v15 = load.i64 v4 align 3
  v16 = load.i64 v4+8 align 3
  v17 = iconst.i64 1000003
  v18 = mul.i64 v11, v17
  v19 = add.i64 v18, v12
  v20 = mul.i64 v19, v17
  v21 = add.i64 v20, v13
  v22 = mul.i64 v21, v17
  v23 = add.i64 v22, v14
  v24 = mul.i64 v23, v17
  v25 = add.i64 v24, v15
  v26 = mul.i64 v25, v17
  v27 = add.i64 v26, v16
  ret v27
)";
    let (b, a) = optimized_for(src, ROTATE, 16, 0);
    let f = text_of(&a, "f4");
    assert(!f.contains("vop.choose") && f.contains("splat.v4i32") && f.contains("vcmp.eq.v4i32"), f.as_str());
    // The loop's block (the one that selects) makes no mask.
    let mut rest = f.as_str();
    let mut found = false;
    // Each step takes one block.
    while rest.len() != 0 {
        let e = rest.slice(1, rest.len()).find("\nb");
        let blk = if e >= 0 {
            rest.slice(0, e as usize + 1)
        } else {
            rest
        };
        if blk.contains("vsel.v4f32") {
            assert(!blk.contains("vcmp") && !blk.contains("splat"), f.as_str());
            found = true;
        }
        rest = if e >= 0 {
            rest.slice(e as usize + 1, rest.len())
        } else {
            ""
        };
    }
    assert(found, f.as_str());
    let d = text_of(&a, "d2");
    assert(
        !d.contains("vop.choose") && d.contains("vcmp.eq.v4i32") && d.contains("bitcast.v2i64") && d.contains(
            "vsel.v2f64",
        ),
        d.as_str(),
    );
    let c = text_of(&a, "b16");
    assert(!c.contains("vop.choose") && count(&c, "vcmp.eq.v8i16") == 2 && c.contains("vsel.v16i8"), c.as_str());
    for k in 0..48u64 {
        let args: []u64 = [k * 40503 % 65536];
        same_as(&b, &a, "drive", args);
    }
}

// A masked access through a pointer under a constant mask of lane 0 alone is the lane's scalar load into
// the fallback or the store of the vector's lane 0 (`opt` `lane0_access`), which here is the loaded scalar
// itself; where the target moves one lane at an address in one instruction (`Package.lane_mem`) both stay.
@test
fn a_masked_access_of_lane_0_is_a_scalar_access() {
    let src = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4f32 v2 align 0
  v4 = iconst.i8 1
  v5 = vop.load_masked_ptr.v4f32 (v0, v4, v3)
  vop.store_masked_ptr (v1, v4, v5)
  ret
)";
    let mut err = String::new();
    for mem in [false, true] {
        let mut after = lparse::parse(src, &mut err).unwrap();
        after.cpu.vector = 16;
        after.vops = VOPS_ALL;
        after.lane_mem = mem;
        let none = Vector::<bool>::new();
        lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: NO_LOOPS });
        let mut v = verify::Verifier::new();
        let fb = after.syms[after.find_symbol("f") as usize].def;
        assert(v.check(&after, "f", &after.bodies[fb as usize]), v.err.as_str());
        let t = text_of(&after, "f");
        assert_eq(t.contains("load_masked_ptr") && t.contains("store_masked_ptr"), mem);
        assert_eq(t.contains("load.f32") && !t.contains("vop."), !mem);
    }
}

// A store on one side of a branch stores the lanes its condition picks (`store_masked_ptr`; the other side
// the complement), so no element the loop leaves is written; the loop runs the rest with its branch. Each
// count runs as before.
@test
fn a_conditional_store_vectorizes_masked() {
    let src = M"(lir ptr 8
sym @clip fn global noinline
sym @drive fn global
fn @clip
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b5
b2:
  v8 = ptradd v0, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = icmp.slt v9, v5
  br v10, b3, b4
b3:
  store v5, v8 align 2
  jmp b4
b4:
  v11 = ptradd v1, v6 * 4
  v12 = add.i32 v9, v9
  store v12, v11 align 2
  v13 = add.i64 v6, v4
  jmp b1(v13)
b5:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 256 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 64
  v6 = iconst.i32 7
  v7 = iconst.i32 200
  jmp b1(v3)
b1(v8: i64):
  v9 = icmp.ult v8, v5
  br v9, b2, b3
b2:
  v10 = trunc.i32 v8
  v11 = mul.i32 v10, v6
  v12 = urem.i32 v11, v7
  v13 = iconst.i32 100
  v14 = sub.i32 v12, v13
  v15 = ptradd v1, v8 * 4
  store v14, v15 align 2
  v16 = ptradd v2, v8 * 4
  store v13, v16 align 2
  v17 = add.i64 v8, v4
  jmp b1(v17)
b3:
  call @clip(v1, v2, v0) : (ptr, ptr, i64) -> void
  jmp b4(v3, v3)
b4(v18: i64, v19: i64):
  v20 = icmp.ult v18, v5
  br v20, b5, b6
b5:
  v21 = ptradd v1, v18 * 4
  v22 = load.i32 v21 align 2
  v23 = ptradd v2, v18 * 4
  v24 = load.i32 v23 align 2
  v25 = sext.i64 v22
  v26 = sext.i64 v24
  v27 = mul.i64 v25, v18
  v28 = add.i64 v19, v27
  v29 = xor.i64 v28, v26
  v30 = add.i64 v18, v4
  jmp b4(v30, v29)
b6:
  ret v19
)";
    let (b, a) = optimized_cpu(src, VECTOR, false, 0, true);
    let c = text_of(&a, "clip");
    assert(c.contains("store_masked_ptr") && (c.contains("vcmp.slt") || c.contains("vop.lt.s")), c.as_str());
    let lens: [u64; 6] = [0, 1, 7, 8, 33, 64];
    for k in 0..6usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// Where the target predicates vector loads and stores (`Cpu.vpred`), what vectors of at least TAIL_LANES lanes
// leave runs as one masked vector iteration instead of the scalar loop: the interleaved loop's rest
// vectorizes once more (`BLOCK_EPI`) with a masked last iteration, whose load reads the elements left alone
// (the evaluator checks each lane it reads) through the lane comparison itself (`Opt::pred_reads`), and whose
// sum takes 0 in the other lanes (`zero_lanes`). A sum of 4 lanes keeps its scalar rest.
@test
fn remainders_run_as_one_masked_iteration() {
    let src = M"(lir ptr 8
sym @h data global
sym @w data global
sym @sum16 fn global
sym @sum32 fn global
data @h size 80 align 2 bytes 0100020003000400050006000700080009000a000b000c000d000e000f0010001100120013001400150016001700180019001a001b001c001d001e001f00200021002200230024002500260027002800
data @w size 100 align 2 bytes 0100000002000000030000000400000005000000060000000700000008000000090000000a0000000b0000000c0000000d0000000e0000000f00000010000000110000001200000013000000140000001500000016000000170000001800000019000000
fn @sum16
  sig (i64) -> i16
b0(v0: i64):
  v1 = symaddr @h
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i16 0
  jmp b1(v2, v4)
b1(v5: i64, v6: i16):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = ptradd v1, v5 * 2
  v9 = load.i16 v8 align 1
  v10 = add.i16 v6, v9
  v11 = add.i64 v5, v3
  jmp b1(v11, v10)
b3:
  ret v6
fn @sum32
  sig (i64) -> i32
b0(v0: i64):
  v1 = symaddr @w
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 0
  jmp b1(v2, v4)
b1(v5: i64, v6: i32):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = ptradd v1, v5 * 4
  v9 = load.i32 v8 align 2
  v10 = add.i32 v6, v9
  v11 = add.i64 v5, v3
  jmp b1(v11, v10)
b3:
  ret v6
)";
    let (b, a) = optimized_cpu(src, VECTOR, false, 0, true);
    let s = text_of(&a, "sum16");
    assert(count(&s, "load_masked_ptr") == 1 && s.contains("vop.lt.") && !s.contains("vsel"), s.as_str());
    let s32 = text_of(&a, "sum32");
    assert(!s32.contains("masked"), s32.as_str());
    for n in 0..41u64 {
        let x: []u64 = [n];
        same_outcome(&b, &a, "sum16", x, n * (n + 1) / 2, false);
        if n < 26 {
            same_outcome(&b, &a, "sum32", x, n * (n + 1) / 2, false);
        }
    }
}

// Where the start-up tests SVE (`Package.sve_byte`) and the body lacks it, the masked last iteration runs
// under that test (`sys.sve`), its accesses marked to run only there (`.pred`); elsewhere the scalar loop runs
// the rest, as without it. Both ways end as the scalar loop does.
@test
fn masked_last_iterations_run_where_the_start_up_finds_sve() {
    let src = M"(lir ptr 8
sym @a data global
sym @b data global
sym @add8 fn global
data @a size 40 align 3 bytes 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f2021222324252627
data @b size 40 align 3 bytes 302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09
fn @add8
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = symaddr @a
  v3 = symaddr @b
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v0
  br v7, b2, b3
b2:
  v8 = ptradd v2, v6 * 1
  v9 = load.i8 v8 align 0
  v10 = ptradd v3, v6 * 1
  v11 = load.i8 v10 align 0
  v12 = add.i8 v9, v11
  store v12, v8 align 0
  v13 = add.i64 v6, v5
  jmp b1(v13)
b3:
  v14 = ptradd v2, v1 * 1
  v15 = load.i8 v14 align 0
  ret v15
)";
    let (b, a) = optimized_sve(src, VECTOR, false, 0, false, true);
    let s = text_of(&a, "add8");
    assert(
        s.contains("sys.sve") && count(&s, "load_masked_ptr.pred") == 2 && s.contains("store_masked_ptr.pred"),
        s.as_str(),
    );
    let (_, n) = optimized_sve(src, VECTOR, false, 0, false, false);
    assert(!text_of(&n, "add8").contains("masked"), text_of(&n, "add8").as_str());
    for c in 0..41u64 {
        for j in [0u64, 7, 15, 16, 31, 39] {
            let x: []u64 = [c, j];
            let mut e = leval::Eval::new(&b);
            let o = e.run(b.find_symbol("add8"), x);
            for sve in [true, false] {
                let mut e2 = leval::Eval::new(&a);
                e2.sve = sve;
                let o2 = e2.run(a.find_symbol("add8"), x);
                assert(o2.kind == leval::EV_OK && o2.value == o.value, o2.msg.as_str());
            }
        }
    }
}

// The masked last iteration's other forms: a map of bytes in place (a store through the base it loads, so no
// overlapping iteration), an unsigned minimum (a select's reduction) and an `or` of values not 0 past the count
// (each keeps its other lanes by a lane select), and an update in place on one side of a branch (its lanes
// both masks pick; vectors of one copy, since the rest of interleaved ones, `BLOCK_EPI`, vectorizes only a
// body of one block).
// Each runs every count from 0 to 40 as the scalar loop does.
@test
fn masked_last_iterations_map_select_or_and_pick() {
    let src = M"(lir ptr 8
sym @a8 data global
sym @b8 data global
sym @hu data global
sym @x16 data global
sym @y16 data global
sym @map fn global
sym @minu fn global
sym @ors fn global
sym @pick fn global
data @a8 size 40 align 3 bytes 0b30557a9fc4e90e33587da2c7ec11365b80a5caef14395e83a8cdf2173c6186abd0f51a3f6489ae
data @b8 size 40 align 3 bytes 05121f2c394653606d7a8794a1aebbc8d5e2effc091623303d4a5764717e8b98a5b2bfccd9e6f300
data @hu size 80 align 3 bytes 03007b07f30e6b166c06e40d5c155d05d50c4d144e04c60b3e133f03b70a2f123002a809201121019908111012008a07020f7a167b06f30d6b156c05e40c5c145d04d50b4d134e03c60a3e123f02b709
data @x16 size 80 align 3 bytes d4fef9fe1eff43ff68ff8dffb2ffd7fffcff210046006b009000b500da00ff00240149016e019301b801dd01020227024c0271029602bb02e00205032a034f0374039903be03e30308042d0452047704
data @y16 size 80 align 3 bytes d8fffefff7fff9ffe9ffe2ff1a00d4ffcdff3b00bfffb8ff5c00aaffa3ff7d0095ff8eff9e0080ff79ffbf006bff64ffe00056ff4fff010141ff3aff22012cff25ff430117ff10ff640102fffbfe8501
fn @map
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = symaddr @a8
  v3 = symaddr @b8
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i8 3
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v0
  br v8, b2, b3
b2:
  v9 = ptradd v2, v7 * 1
  v10 = load.i8 v9 align 0
  v11 = mul.i8 v10, v6
  v12 = ptradd v3, v7 * 1
  v13 = load.i8 v12 align 0
  v14 = add.i8 v11, v13
  store v14, v9 align 0
  v15 = add.i64 v7, v5
  jmp b1(v15)
b3:
  v16 = ptradd v2, v1 * 1
  v17 = load.i8 v16 align 0
  ret v17
fn @minu
  sig (i64) -> i16
b0(v0: i64):
  v1 = symaddr @hu
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i16 -1
  jmp b1(v2, v4)
b1(v5: i64, v6: i16):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = ptradd v1, v5 * 2
  v9 = load.i16 v8 align 1
  v10 = icmp.ult v9, v6
  v11 = select.i16 v10, v9, v6
  v12 = add.i64 v5, v3
  jmp b1(v12, v11)
b3:
  ret v6
fn @ors
  sig (i64) -> i8
b0(v0: i64):
  v1 = symaddr @a8
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i8 0
  v5 = iconst.i8 1
  jmp b1(v2, v4)
b1(v6: i64, v7: i8):
  v8 = icmp.ult v6, v0
  br v8, b2, b3
b2:
  v9 = ptradd v1, v6 * 1
  v10 = load.i8 v9 align 0
  v11 = add.i8 v10, v5
  v12 = or.i8 v7, v11
  v13 = add.i64 v6, v3
  jmp b1(v13, v12)
b3:
  ret v7
fn @pick
  sig (i64, i64) -> i16
b0(v0: i64, v1: i64):
  v2 = symaddr @x16
  v3 = symaddr @y16
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i16 0
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v0
  br v8, b2, b5
b2:
  v9 = ptradd v3, v7 * 2
  v10 = load.i16 v9 align 1
  v11 = icmp.sgt v10, v6
  v12 = ptradd v2, v7 * 2
  v13 = load.i16 v12 align 1
  br v11, b3, b4
b3:
  v14 = add.i16 v13, v10
  store v14, v12 align 1
  jmp b4
b4:
  v15 = add.i64 v7, v5
  jmp b1(v15)
b5:
  v16 = ptradd v2, v1 * 2
  v17 = load.i16 v16 align 1
  ret v17
)";
    let (b, a) = optimized_cpu(src, VECTOR, false, 0, true);
    for name in ["map", "minu", "ors"] {
        let s = text_of(&a, name);
        assert(s.contains("load_masked_ptr"), s.as_str());
    }
    assert(text_of(&a, "map").contains("store_masked_ptr"), text_of(&a, "map").as_str());
    assert(text_of(&a, "minu").contains("vsel") && text_of(&a, "ors").contains("vsel"), text_of(&a, "ors").as_str());
    let one = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 1,
        interleave: 0,
        fin: 0,
    };
    let (_, a1) = optimized_cpu(src, one, false, 0, true);
    let sp = text_of(&a1, "pick");
    assert(count(&sp, "load_masked_ptr") == 2 && count(&sp, "store_masked_ptr") == 2, sp.as_str());
    for n in 0..41u64 {
        for j in [0u64, 7, 8, 15, 16, 23, 31, 39] {
            let x: []u64 = [n, j];
            let mut e = leval::Eval::new(&b);
            let o = e.run(b.find_symbol("map"), x);
            same_outcome(&b, &a, "map", x, o.value, false);
            let mut e2 = leval::Eval::new(&b);
            let o2 = e2.run(b.find_symbol("pick"), x);
            same_outcome(&b, &a1, "pick", x, o2.value, false);
        }
        let y: []u64 = [n];
        let mut e3 = leval::Eval::new(&b);
        let o3 = e3.run(b.find_symbol("minu"), y);
        same_outcome(&b, &a, "minu", y, o3.value, false);
        let mut e4 = leval::Eval::new(&b);
        let o4 = e4.run(b.find_symbol("ors"), y);
        same_outcome(&b, &a, "ors", y, o4.value, false);
    }
}

// A branch on the counter (`if i < m { c[i] = a[i] + 2 }`, the element loaded before it) linearizes: the
// counter's lanes compared (`vector_ctr`) into the mask of the store, on both of the test's forms.
const COUNTER_BRANCH: str = M"(lir ptr 8
sym @below fn global noinline
sym @from fn global noinline
sym @drive fn global
fn @below
  sig (ptr, ptr, i64, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 2
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v3
  br v8, b2, b5
b2:
  v9 = ptradd v1, v7 * 4
  v10 = load.i32 v9 align 2
  v11 = icmp.ult v7, v2
  br v11, b3, b4
b3:
  v12 = add.i32 v10, v6
  v13 = ptradd v0, v7 * 4
  store v12, v13 align 2
  jmp b4
b4:
  v14 = add.i64 v7, v5
  jmp b1(v14)
b5:
  ret
fn @from
  sig (ptr, ptr, i64, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b5
b2:
  v8 = ptradd v1, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = icmp.ugt v2, v6
  br v10, b4, b3
b3:
  v11 = ptradd v0, v6 * 4
  store v9, v11 align 2
  jmp b4
b4:
  v12 = add.i64 v6, v5
  jmp b1(v12)
b5:
  ret
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 512 align 3
  slot s1 size 512 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 128
  v7 = iconst.i32 -1640531535
  v8 = iconst.i32 9
  jmp b1(v4)
b1(v9: i64):
  v10 = icmp.ult v9, v6
  br v10, b2, b3
b2:
  v11 = trunc.i32 v9
  v12 = mul.i32 v11, v7
  v13 = ptradd v2, v9 * 4
  store v12, v13 align 2
  v14 = ptradd v3, v9 * 4
  store v8, v14 align 2
  v15 = add.i64 v9, v5
  jmp b1(v15)
b3:
  call @below(v3, v2, v1, v0) : (ptr, ptr, i64, i64) -> void
  v16 = ptradd v3+256
  call @from(v16, v2, v1, v0) : (ptr, ptr, i64, i64) -> void
  jmp b4(v4, v4)
b4(v17: i64, v18: i64):
  v19 = icmp.ult v17, v6
  br v19, b5, b6
b5:
  v20 = ptradd v3, v17 * 4
  v21 = load.i32 v20 align 2
  v22 = zext.i64 v21
  v23 = iconst.i64 1000003
  v24 = mul.i64 v18, v23
  v25 = xor.i64 v24, v22
  v26 = add.i64 v17, v5
  jmp b4(v26, v25)
b6:
  ret v18
)";

@test
fn a_branch_on_the_counter_linearizes() {
    let (b, a) = optimized_pred(COUNTER_BRANCH, VECTOR, 16, VOPS_ALL, 0);
    let w = text_of(&a, "below");
    assert(w.contains("store_masked_ptr") && w.contains("add.v2i64"), w.as_str());
    let f = text_of(&a, "from");
    assert(f.contains("store_masked_ptr"), f.as_str());
    let lens: [u64; 7] = [0, 1, 3, 4, 9, 17, 64];
    let bounds: [u64; 5] = [0, 1, 6, 63, 1000];
    for k in 0..7usize {
        for q in 0..5usize {
            let args: []u64 = [unsafe lens[k], unsafe bounds[q]];
            same_as(&b, &a, "drive", args);
        }
    }
}

// A count beside a masked store (`if c[i] > k { c[i] = k; n += 1 }`): the count's step is a select of 1
// and the body's constant 0 (`cond_step`), which is no load a store may write (`vchecks`).
const COUNTED_STORE: str = M"(lir ptr 8
sym @clamp fn global noinline
sym @drive fn global
fn @clamp
  sig (ptr, i64, i32) -> i64
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v1
  br v7, b2, b5
b2:
  v8 = ptradd v0, v5 * 4
  v9 = load.i32 v8 align 2
  v10 = icmp.sgt v9, v2
  br v10, b3, b4(v6)
b3:
  store v2, v8 align 2
  v11 = add.i64 v6, v4
  jmp b4(v11)
b4(v12: i64):
  v13 = add.i64 v5, v4
  jmp b1(v13, v12)
b5:
  ret v6
fn @drive
  sig (i64, i32) -> i64
  slot s0 size 512 align 3
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 128
  v6 = iconst.i32 37
  v7 = iconst.i32 101
  jmp b1(v3)
b1(v8: i64):
  v9 = icmp.ult v8, v5
  br v9, b2, b3
b2:
  v10 = trunc.i32 v8
  v11 = mul.i32 v10, v6
  v12 = srem.i32 v11, v7
  v13 = ptradd v2, v8 * 4
  store v12, v13 align 2
  v14 = add.i64 v8, v4
  jmp b1(v14)
b3:
  v15 = call.i64 @clamp(v2, v0, v1) : (ptr, i64, i32) -> i64
  jmp b4(v3, v15)
b4(v16: i64, v17: i64):
  v18 = icmp.ult v16, v5
  br v18, b5, b6
b5:
  v19 = ptradd v2, v16 * 4
  v20 = load.i32 v19 align 2
  v21 = sext.i64 v20
  v22 = iconst.i64 1000003
  v23 = mul.i64 v17, v22
  v24 = xor.i64 v23, v21
  v25 = add.i64 v16, v4
  jmp b4(v25, v24)
b6:
  ret v17
)";

@test
fn a_count_beside_a_masked_store_vectorizes() {
    let (b, a) = optimized_pred(COUNTED_STORE, VECTOR, 16, VOPS_ALL, 0);
    let c = text_of(&a, "clamp");
    assert(c.contains("store_masked_ptr") && c.contains("reduce_add"), c.as_str());
    let lens: [u64; 7] = [0, 1, 3, 4, 9, 17, 128];
    let bounds: [u64; 4] = [0, 50, 100, 0xFFFFFFFF];
    for k in 0..7usize {
        for q in 0..4usize {
            let args: []u64 = [unsafe lens[k], unsafe bounds[q]];
            same_as(&b, &a, "drive", args);
        }
    }
}

// A flag that a comparison sets for good (`f = f || x > k`, from 0) or clears for good (`f = f && x < k`,
// from 1) is a reduction (`bool_red`): the comparisons' masks or'ed or and'ed into its lanes, reduced and
// and'ed with 1 after the loop. An i64 comparison's mask narrows to the flag's i8 lanes, an i8 load extends
// to i64 and an i64 one truncates to i8 (8 times the width, `vconv_ok`), each in steps of twice or half the
// width (`vconv`, `vmask`), which split by parts in registers (`lir::wide`): no slot in any loop.
const FLAGS_AND_WIDTHS: str = M"(lir ptr 8
sym @any64 fn global noinline
sym @allf fn global noinline
sym @widen fn global noinline
sym @narrow fn global noinline
sym @drive fn global
fn @any64
  sig (ptr, i64, i64) -> i8
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i8 0
  jmp b1(v3, v5)
b1(v6: i64, v7: i8):
  v8 = icmp.ult v6, v1
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 8
  v10 = load.i64 v9 align 3
  v11 = icmp.sgt v10, v2
  v12 = select.i8 v7, v7, v11
  v13 = add.i64 v6, v4
  jmp b1(v13, v12)
b3:
  ret v7
fn @allf
  sig (ptr, i64, f32) -> i8
b0(v0: ptr, v1: i64, v2: f32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i8 1
  jmp b1(v3, v5)
b1(v6: i64, v7: i8):
  v8 = icmp.ult v6, v1
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 4
  v10 = load.f32 v9 align 2
  v11 = fcmp.olt v10, v2
  v12 = select.i8 v7, v11, v7
  v13 = add.i64 v6, v4
  jmp b1(v13, v12)
b3:
  ret v7
fn @widen
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 1
  v8 = load.i8 v7 align 0
  v9 = sext.i64 v8
  v10 = ptradd v0, v5 * 8
  store v9, v10 align 3
  v11 = add.i64 v5, v4
  jmp b1(v11)
b3:
  ret
fn @narrow
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 8
  v8 = load.i64 v7 align 3
  v9 = trunc.i8 v8
  v10 = ptradd v0, v5 * 1
  store v9, v10 align 0
  v11 = add.i64 v5, v4
  jmp b1(v11)
b3:
  ret
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 1024 align 3
  slot s1 size 512 align 3
  slot s2 size 1024 align 3
  slot s3 size 128 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = slotaddr s3
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  v8 = iconst.i64 128
  v9 = iconst.i64 2654435761
  v10 = iconst.i64 101
  jmp b1(v6)
b1(v11: i64):
  v12 = icmp.ult v11, v8
  br v12, b2, b3
b2:
  v13 = mul.i64 v11, v9
  v14 = ptradd v2, v11 * 8
  store v13, v14 align 3
  v15 = srem.i64 v13, v10
  v16 = sitofp.f32 v15
  v17 = ptradd v3, v11 * 4
  store v16, v17 align 2
  v18 = add.i64 v11, v7
  jmp b1(v18)
b3:
  v19 = call.i8 @any64(v2, v0, v1) : (ptr, i64, i64) -> i8
  v20 = sitofp.f32 v1
  v21 = call.i8 @allf(v3, v0, v20) : (ptr, i64, f32) -> i8
  call @widen(v4, v2, v0) : (ptr, ptr, i64) -> void
  call @narrow(v5, v2, v0) : (ptr, ptr, i64) -> void
  v22 = zext.i64 v19
  v23 = zext.i64 v21
  v24 = iconst.i64 1000003
  v25 = mul.i64 v22, v24
  v26 = add.i64 v25, v23
  jmp b4(v6, v26)
b4(v27: i64, v28: i64):
  v29 = icmp.ult v27, v0
  br v29, b5, b6
b5:
  v30 = ptradd v4, v27 * 8
  v31 = load.i64 v30 align 3
  v32 = ptradd v5, v27 * 1
  v33 = load.i8 v32 align 0
  v34 = sext.i64 v33
  v35 = mul.i64 v28, v24
  v36 = xor.i64 v35, v31
  v37 = mul.i64 v36, v24
  v38 = xor.i64 v37, v34
  v39 = add.i64 v27, v7
  jmp b4(v39, v38)
b6:
  ret v28
)";

@test
fn flags_and_eightfold_conversions_vectorize_in_registers() {
    let (b, a) = optimized_for(FLAGS_AND_WIDTHS, VECTOR, 16, VOPS_ALL);
    let any = text_of(&a, "any64");
    assert(any.contains("vcmp.sgt.v2i64") && any.contains("or.v") && !any.contains("slotaddr"), any.as_str());
    let all = text_of(&a, "allf");
    assert(all.contains("vcmp.olt.v4i32") && all.contains("and.v") && !all.contains("slotaddr"), all.as_str());
    let w = text_of(&a, "widen");
    assert(w.contains(".v2i64") && !w.contains("slotaddr"), w.as_str());
    let n = text_of(&a, "narrow");
    assert(n.contains("load.v2i64") && n.contains("vunzip") && !n.contains("slotaddr"), n.as_str());
    let lens: [u64; 7] = [0, 1, 3, 9, 17, 64, 128];
    let ks: [u64; 4] = [0, 50, 200, 1099511627776];
    for q in 0..7usize {
        for j in 0..4usize {
            let args: []u64 = [unsafe lens[q], unsafe ks[j]];
            same_as(&b, &a, "drive", args);
        }
    }
}

// A count of byte matches in 2- and 4-byte counters (`n += (x == k) as u16`, `as u32`): the byte masks
// added to byte accumulators, with and without widening sums, in runs of at most 255 vector iterations.
@test
fn counts_of_matches_in_wider_counters_vectorize() {
    let src = M"(lir ptr 8
sym @c16 fn global
sym @c32 fn global
sym @w data local
fn @c16
  sig (i64, i8) -> i16
b0(v0: i64, v1: i8):
  v2 = symaddr @w
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i16 0
  jmp b1(v3, v5)
b1(v6: i64, v7: i16):
  v8 = icmp.ult v6, v0
  br v8, b2, b3
b2:
  v9 = ptradd v2, v6 * 1
  v10 = load.i8 v9 align 0
  v11 = icmp.eq v10, v1
  v12 = zext.i16 v11
  v13 = add.i16 v7, v12
  v14 = add.i64 v6, v4
  jmp b1(v14, v13)
b3:
  ret v7
fn @c32
  sig (i64, i8) -> i32
b0(v0: i64, v1: i8):
  v2 = symaddr @w
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  jmp b1(v3, v5)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v0
  br v8, b2, b3
b2:
  v9 = ptradd v2, v6 * 1
  v10 = load.i8 v9 align 0
  v11 = icmp.slt v10, v1
  v12 = zext.i32 v11
  v13 = add.i32 v7, v12
  v14 = add.i64 v6, v4
  jmp b1(v14, v13)
b3:
  ret v7
data @w size 128 align 3 bytes 21c0a9dc5920318c312059dca9c021ccc100895c79e0918cd160395cc98081cc614069dc99a0f18c71a019dce940e1cc0180495cb960518c11e0f95c090041cca1c029dcd920b18cb120d9dc29c0a1cc4100095cf9e0118c5160b95c498001cce140e9dc19a0718cf1a099dc694061cc8180c95c3960d18c91e0795c8900c1cc
)";
    for no_sumw in [false, true] {
        let (b, a) = optimized_with(src, VECTOR, 16, VOPS_ALL, 0, no_sumw);
        let c16 = text_of(&a, "c16");
        let c32 = text_of(&a, "c32");
        assert(c16.contains("vcmp.eq.v16i8") && c16.contains("add.v16i8") && c16.contains("trunc.i16"), c16.as_str());
        assert(c32.contains("vcmp.slt.v16i8") && c32.contains("add.v16i8") && c32.contains("trunc.i32"), c32.as_str());
        assert_eq(c16.contains("vsumw.v2i64"), !no_sumw);
        assert(c16.contains("iconst.i64 8160") && c32.contains("iconst.i64 8160"), c16.as_str());
        let ks: [u64; 3] = [0x21, 0, 0xC0];
        for n in 0..129u64 {
            for q in 0..3usize {
                let args: []u64 = [n, unsafe ks[q]];
                same_as(&b, &a, "c16", args);
                same_as(&b, &a, "c32", args);
            }
        }
    }
}

// A comparison's flag stored (`c[i] = a[i] > k` into bools) vectorizes: the mask's lanes narrowed to bytes
// (`vmask`), negated to 0 or 1. Of i64 and of i32 lanes; each count and bound runs as before.
@test
fn stored_comparison_flags_vectorize() {
    let src = M"(lir ptr 8
sym @flags fn global noinline
sym @drive fn global
fn @flags
  sig (ptr, ptr, ptr, i64, i64) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64, v4: i64):
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = trunc.i32 v4
  jmp b1(v5)
b1(v8: i64):
  v9 = icmp.ult v8, v3
  br v9, b2, b3
b2:
  v10 = ptradd v2, v8 * 8
  v11 = load.i64 v10 align 3
  v12 = icmp.sgt v11, v4
  v13 = ptradd v0, v8 * 1
  store v12, v13 align 0
  v14 = trunc.i32 v11
  v15 = icmp.ult v14, v7
  v16 = ptradd v1, v8 * 1
  store v15, v16 align 0
  v17 = add.i64 v8, v6
  jmp b1(v17)
b3:
  ret
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 1024 align 3
  slot s1 size 128 align 3
  slot s2 size 128 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 128
  v8 = iconst.i64 -7046029254386353131
  jmp b1(v5)
b1(v9: i64):
  v10 = icmp.ult v9, v7
  br v10, b2, b3
b2:
  v11 = mul.i64 v9, v8
  v12 = ptradd v2, v9 * 8
  store v11, v12 align 3
  v13 = add.i64 v9, v6
  jmp b1(v13)
b3:
  call @flags(v3, v4, v2, v0, v1) : (ptr, ptr, ptr, i64, i64) -> void
  v14 = iconst.i64 3
  jmp b4(v5, v5)
b4(v15: i64, v16: i64):
  v17 = icmp.ult v15, v0
  br v17, b5, b6
b5:
  v18 = ptradd v3, v15 * 1
  v19 = load.i8 v18 align 0
  v20 = ptradd v4, v15 * 1
  v21 = load.i8 v20 align 0
  v22 = zext.i64 v19
  v23 = zext.i64 v21
  v24 = mul.i64 v16, v14
  v25 = add.i64 v24, v22
  v26 = mul.i64 v25, v14
  v27 = add.i64 v26, v23
  v28 = add.i64 v15, v6
  jmp b4(v28, v27)
b6:
  ret v16
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let f = text_of(&a, "flags");
    assert(f.contains("vcmp.sgt.v2i64") && f.contains("neg.v") && !f.contains("slotaddr"), f.as_str());
    let lens: [u64; 6] = [0, 1, 7, 16, 33, 128];
    let ks: [u64; 3] = [0, 0x7FFFFFFF00000000, 0xFFFFFFFFFFFFFF00];
    for k in 0..6usize {
        for q in 0..3usize {
            let args: []u64 = [unsafe lens[k], unsafe ks[q]];
            same_as(&b, &a, "drive", args);
        }
    }
}

// A branch inside a side (TSVC s279, `if a[i] > 0 { b[i] *= 2; if b[i] > a[i] { c[i] += a[i] } } else {
// c[i] = 7 }`): the inner block's store takes the lanes both conditions pick (`lin_nest`, `lcc2`), the
// other stores their side's lanes, and the loop vectorizes. Each count gives the elements it gave.
@test
fn a_branch_inside_a_side_if_converts() {
    let src = M"(lir ptr 8
sym @nest fn global noinline
sym @drive fn global
fn @nest
  sig (ptr, ptr, ptr, i64) -> void
  ref p0 512 noalias
  ref p1 512 noalias
  ref p2 512 noalias
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 0
  v7 = iconst.i32 7
  jmp b1(v4)
b1(v8: i64):
  v9 = icmp.ult v8, v3
  br v9, b2, b7
b2:
  v10 = ptradd v0, v8 * 4
  v11 = load.i32 v10 align 2
  v12 = ptradd v1, v8 * 4
  v13 = load.i32 v12 align 2
  v14 = ptradd v2, v8 * 4
  v15 = load.i32 v14 align 2
  v16 = icmp.sgt v11, v6
  br v16, b3, b5
b3:
  v17 = add.i32 v13, v13
  store v17, v12 align 2
  v18 = icmp.sgt v17, v11
  br v18, b4, b6
b4:
  v19 = add.i32 v15, v11
  store v19, v14 align 2
  jmp b6
b5:
  store v7, v14 align 2
  jmp b6
b6:
  v20 = add.i64 v8, v5
  jmp b1(v20)
b7:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 3
  slot s1 size 512 align 3
  slot s2 size 512 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 131
  v7 = iconst.i32 7
  v8 = iconst.i32 5
  v9 = iconst.i64 128
  v10 = iconst.i32 2
  jmp b1(v4)
b1(v11: i64):
  v12 = icmp.ult v11, v9
  br v12, b2, b3
b2:
  v13 = trunc.i32 v11
  v14 = mul.i32 v13, v7
  v15 = and.i32 v14, v8
  v16 = sub.i32 v15, v10
  v17 = ptradd v1, v11 * 4
  store v16, v17 align 2
  v18 = and.i32 v13, v8
  v19 = sub.i32 v18, v10
  v20 = ptradd v2, v11 * 4
  store v19, v20 align 2
  v21 = ptradd v3, v11 * 4
  store v13, v21 align 2
  v22 = add.i64 v11, v5
  jmp b1(v22)
b3:
  call @nest(v1, v2, v3, v0) : (ptr, ptr, ptr, i64) -> void
  jmp b4(v4, v4)
b4(v23: i64, v24: i64):
  v25 = icmp.ult v23, v9
  br v25, b5, b6
b5:
  v26 = ptradd v2, v23 * 4
  v27 = load.i32 v26 align 2
  v28 = ptradd v3, v23 * 4
  v29 = load.i32 v28 align 2
  v30 = add.i32 v27, v29
  v31 = sext.i64 v30
  v32 = mul.i64 v24, v6
  v33 = add.i64 v32, v31
  v34 = add.i64 v23, v5
  jmp b4(v34, v33)
b6:
  ret v24
)";
    let (b, a) = optimized_pred(
        src,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 2,
            interleave: 2,
            fin: 0,
        },
        16,
        VOPS_ALL,
        0,
    );
    let t = text_of(&a, "nest");
    assert(t.contains("store_masked") && t.contains("v4i32"), t.as_str());
    let ns: [u64; 7] = [0, 1, 3, 4, 8, 9, 37];
    for k in 0..7usize {
        let args: []u64 = [unsafe ns[k]];
        same_as(&b, &a, "drive", args);
    }
}

// A side's load of a slice whose length is one of three a loop counts to the least of (`a.len().min(b.len())
// .min(n)`): the least of the least reads no element past the slice's end (`counted_at`, `min_of_len`), so
// the side may load in every lane and the loop vectorizes. Each count gives the elements it gave.
@test
fn a_side_load_under_the_least_of_three_lengths_vectorizes() {
    let src = M"(lir ptr 8
sym @side fn global noinline
sym @drive fn global
fn @side
  sig (ptr, ptr, ptr, i64) -> void
  ref p0 512 noalias
  ref p1 16 readonly
  ref p2 16 readonly
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 0
  v7 = load.ptr v1 align 3
  v8 = load.i64 v1+8 align 3
  v9 = load.ptr v2 align 3
  v10 = load.i64 v2+8 align 3
  v11 = icmp.ult v8, v10
  v12 = select.i64 v11, v8, v10
  v13 = icmp.ult v12, v3
  v14 = select.i64 v13, v12, v3
  jmp b1(v4)
b1(v15: i64):
  v16 = icmp.ult v15, v14
  br v16, b2, b4
b2:
  v17 = ptradd v7, v15 * 4
  v18 = load.i32 v17 align 2
  v19 = icmp.sgt v18, v6
  br v19, b3, b5
b3:
  v20 = ptradd v9, v15 * 4
  v21 = load.i32 v20 align 2
  v22 = add.i32 v21, v18
  v23 = ptradd v0, v15 * 4
  store v22, v23 align 2
  jmp b5
b4:
  ret
b5:
  v24 = add.i64 v15, v5
  jmp b1(v24)
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 512 align 3
  slot s1 size 512 align 3
  slot s2 size 512 align 3
  slot s3 size 32 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = slotaddr s3
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  v8 = iconst.i64 131
  v9 = iconst.i32 7
  v10 = iconst.i32 3
  v11 = iconst.i64 128
  store v3, v5 align 3
  store v0, v5+8 align 3
  store v4, v5+16 align 3
  store v1, v5+24 align 3
  jmp b1(v6)
b1(v12: i64):
  v13 = icmp.ult v12, v11
  br v13, b2, b3
b2:
  v14 = trunc.i32 v12
  v15 = mul.i32 v14, v9
  v16 = and.i32 v15, v10
  v17 = sub.i32 v10, v16
  v18 = ptradd v3, v12 * 4
  store v17, v18 align 2
  v19 = ptradd v4, v12 * 4
  store v15, v19 align 2
  v20 = ptradd v2, v12 * 4
  store v14, v20 align 2
  v21 = add.i64 v12, v7
  jmp b1(v21)
b3:
  v22 = ptradd v5+16
  call @side(v2, v5, v22, v11) : (ptr, ptr, ptr, i64) -> void
  jmp b4(v6, v6)
b4(v23: i64, v24: i64):
  v25 = icmp.ult v23, v11
  br v25, b5, b6
b5:
  v26 = ptradd v2, v23 * 4
  v27 = load.i32 v26 align 2
  v28 = sext.i64 v27
  v29 = mul.i64 v24, v8
  v30 = add.i64 v29, v28
  v31 = add.i64 v23, v7
  jmp b4(v31, v30)
b6:
  ret v24
)";
    let (b, a) = optimized_pred(
        src,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 2,
            interleave: 2,
            fin: 0,
        },
        16,
        VOPS_ALL,
        0,
    );
    let t = text_of(&a, "side");
    assert(t.contains("store_masked") && t.contains("v4i32"), t.as_str());
    // (a.len, b.len): either the least, at and past a vector's width.
    let cs: [[u64; 2]; 6] = [[0, 9], [9, 0], [3, 17], [17, 3], [37, 40], [128, 64]];
    for k in 0..6usize {
        let c = unsafe cs[k];
        let args: []u64 = [c[0], c[1]];
        same_as(&b, &a, "drive", args);
    }
}

// A body of one block that stores through a select of two pointers (TSVC s278 once `opt` merged its two
// sides): the copy stores each pointer's element under the lanes the select picks it in (`linearize`,
// `split_store`); the accesses keep the alias classes of the pointers' other accesses
// (`base_access`), so no overlap check is needed. Each count gives the elements it gave.
@test
fn a_store_through_a_select_of_two_pointers_vectorizes_as_two_masked_stores() {
    let src = M"(lir ptr 8
sym @pick fn global noinline
sym @drive fn global
fn @pick
  sig (ptr, ptr, ptr, i64) -> void
  ref p0 512 noalias
  ref p1 512 noalias
  ref p2 512 noalias
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 0
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v3
  br v8, b2, b3
b2:
  v9 = ptradd v0, v7 * 4
  v10 = load.i32 v9 align 2
  v11 = icmp.sgt v10, v6
  v12 = select.ptr v11, v1, v2
  v13 = ptradd v12, v7 * 4
  v14 = add.i32 v10, v10
  v15 = sub.i32 v14, v6
  store v15, v13 align 2
  v16 = ptradd v1, v7 * 4
  v17 = load.i32 v16 align 2
  v18 = ptradd v2, v7 * 4
  v19 = load.i32 v18 align 2
  v20 = add.i32 v17, v19
  store v20, v9 align 2
  v21 = add.i64 v7, v5
  jmp b1(v21)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 3
  slot s1 size 512 align 3
  slot s2 size 512 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 131
  v7 = iconst.i32 7
  v8 = iconst.i32 5
  v9 = iconst.i64 128
  v10 = iconst.i32 2
  jmp b1(v4)
b1(v11: i64):
  v12 = icmp.ult v11, v9
  br v12, b2, b3
b2:
  v13 = trunc.i32 v11
  v14 = mul.i32 v13, v7
  v15 = and.i32 v14, v8
  v16 = sub.i32 v15, v10
  v17 = ptradd v1, v11 * 4
  store v16, v17 align 2
  v18 = ptradd v2, v11 * 4
  store v14, v18 align 2
  v19 = ptradd v3, v11 * 4
  store v13, v19 align 2
  v20 = add.i64 v11, v5
  jmp b1(v20)
b3:
  call @pick(v1, v2, v3, v0) : (ptr, ptr, ptr, i64) -> void
  jmp b4(v4, v4)
b4(v21: i64, v22: i64):
  v23 = icmp.ult v21, v9
  br v23, b5, b6
b5:
  v24 = ptradd v1, v21 * 4
  v25 = load.i32 v24 align 2
  v26 = ptradd v2, v21 * 4
  v27 = load.i32 v26 align 2
  v28 = ptradd v3, v21 * 4
  v29 = load.i32 v28 align 2
  v30 = mul.i32 v27, v7
  v31 = xor.i32 v30, v29
  v32 = add.i32 v31, v25
  v33 = sext.i64 v32
  v34 = mul.i64 v22, v6
  v35 = add.i64 v34, v33
  v36 = add.i64 v21, v5
  jmp b4(v36, v35)
b6:
  ret v22
)";
    let (b, a) = optimized_pred(
        src,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 2,
            interleave: 2,
            fin: 0,
        },
        16,
        VOPS_ALL,
        0,
    );
    let t = text_of(&a, "pick");
    // No overlap check (an `or` of two address comparisons): the noalias classes hold.
    assert(t.contains("store_masked") && t.contains("v4i32") && !t.contains(" = or.i8"), t.as_str());
    let ns: [u64; 7] = [0, 1, 3, 4, 8, 9, 37];
    for k in 0..7usize {
        let args: []u64 = [unsafe ns[k]];
        same_as(&b, &a, "drive", args);
    }
}

// A count of 2-byte lanes stored as 4-byte ones: vectors of 8 bytes, whose byte lookups hold 8 of the 16
// nibbles' counts, count by bit-parallel sums, not by the table (`by_table`); each count as before.
const NARROW_POP: str = M"(lir ptr 8
sym @pop fn global noinline
sym @fill fn global noinline
sym @drive fn global
fn @pop
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 2
  v8 = load.i16 v7 align 1
  v9 = popcnt.i16 v8
  v10 = zext.i32 v9
  v11 = ptradd v1, v5 * 4
  store v10, v11 align 2
  v12 = add.i64 v5, v4
  jmp b1(v12)
b3:
  ret
fn @fill
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i16 -24575
  jmp b1(v2)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = trunc.i16 v5
  v8 = mul.i16 v7, v4
  v9 = ptradd v0, v5 * 2
  store v8, v9 align 1
  v10 = add.i64 v5, v3
  jmp b1(v10)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 512 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 128
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  call @fill(v1, v3) : (ptr, i64) -> void
  call @pop(v1, v2, v0) : (ptr, ptr, i64) -> void
  jmp b1(v4, v4)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v0
  br v8, b2, b3
b2:
  v9 = ptradd v2, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = zext.i64 v10
  v12 = mul.i64 v7, v3
  v13 = add.i64 v12, v11
  v14 = add.i64 v6, v5
  jmp b1(v14, v13)
b3:
  ret v7
)";

@test
fn narrow_counts_of_8_byte_vectors_take_no_byte_lookups() {
    let mut err = String::new();
    let b = lparse::parse(NARROW_POP, &mut err).unwrap();
    let mut a = lparse::parse(NARROW_POP, &mut err).unwrap();
    a.cpu.vector = 16;
    a.vops = VOPS_ALL;
    a.cpu.vec_bits = 0;
    a.cpu.vtbl = true;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut a, &none, lopt::Config { inline: il::SPEED, loops: VECTOR });
    for n in 0..100u64 {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
    let t = text_of(&a, "pop");
    assert(t.contains(".v4i16") && !t.contains("swizzle_or_zero.v8i8"), t.as_str());
}

// The bits of a comparison of vectors that 16-byte registers hold in parts (`wide` `mask_packs`): the parts'
// lane masks narrow by pairs (`vunzip`) until one vector or byte lanes are left, whose signs are the bits.
// Sixteen 4-byte lanes: three narrowings and one mask operation, no shift; thirty-two 2-byte lanes: two
// narrowings, two mask operations and one shift; eight 8-byte lanes: three narrowings and one mask
// operation; eight 4-byte lanes: one of each. Each returns the bits as before.
@test
fn the_bits_of_a_split_comparison_join_through_narrowed_masks() {
    let src = M"(lir ptr 8
sym @f4 fn global noinline
sym @i2 fn global noinline
sym @d8 fn global noinline
sym @h4 fn global noinline
sym @drive fn global
fn @f4
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.v16f32 v0 align 2
  v3 = load.v16f32 v1 align 2
  v4 = vop.gt.i16 (v2, v3)
  v5 = zext.i64 v4
  ret v5
fn @i2
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.v32i16 v0 align 2
  v3 = load.v32i16 v1 align 2
  v4 = vop.lt.s.i32 (v2, v3)
  v5 = zext.i64 v4
  ret v5
fn @d8
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.v8i64 v0 align 2
  v3 = load.v8i64 v1 align 2
  v4 = vop.ge.s.i8 (v2, v3)
  v5 = zext.i64 v4
  ret v5
fn @h4
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.v8f32 v0 align 2
  v3 = load.v8f32 v1 align 2
  v4 = vop.le.i8 (v2, v3)
  v5 = zext.i64 v4
  ret v5
fn @drive
  sig (i64) -> i64
  slot s0 size 64 align 4
  slot s1 size 64 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 16
  v6 = iconst.i64 7
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v5
  br v8, b2, b3
b2:
  v9 = mul.i64 v7, v0
  v10 = and.i64 v9, v6
  v11 = sitofp.f32 v10
  v12 = ptradd v1, v7 * 4
  store v11, v12 align 2
  v13 = and.i64 v7, v6
  v14 = sitofp.f32 v13
  v15 = ptradd v2, v7 * 4
  store v14, v15 align 2
  v16 = add.i64 v7, v4
  jmp b1(v16)
b3:
  v17 = call.i64 @f4(v1, v2) : (ptr, ptr) -> i64
  v18 = call.i64 @i2(v1, v2) : (ptr, ptr) -> i64
  v19 = call.i64 @d8(v1, v2) : (ptr, ptr) -> i64
  v20 = call.i64 @h4(v1, v2) : (ptr, ptr) -> i64
  v21 = shl.i64 v18, v5
  v22 = iconst.i64 48
  v23 = shl.i64 v19, v22
  v24 = iconst.i64 56
  v25 = shl.i64 v20, v24
  v26 = xor.i64 v17, v21
  v27 = xor.i64 v26, v23
  v28 = xor.i64 v27, v25
  ret v28
)";
    let mut err = String::new();
    let before = lparse::parse(src, &mut err).unwrap();
    let mut after = lparse::parse(src, &mut err).unwrap();
    after.cpu.vector = 16;
    after.vops = VOPS_ALL;
    after.cmp_bits = true;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: NO_LOOPS });
    // Per body: the narrowings, the mask operations and the shifts that join the bits.
    let want: [(str<'static>, u32, u32, u32); 4] = [("f4", 3, 1, 0), ("i2", 2, 2, 1), ("d8", 3, 1, 0), ("h4", 1, 1, 0)];
    for k in 0..4 {
        let (name, packs, masks, shifts) = want[k];
        let mut v = verify::Verifier::new();
        let d = after.syms[after.find_symbol(name) as usize].def;
        assert(v.check(&after, name, &after.bodies[d as usize]), v.err.as_str());
        let t = text_of(&after, name);
        assert(
            count(&t, "= vunzip.") == packs && count(&t, "= vop.") == masks && count(&t, "= shl.") == shifts,
            t.as_str(),
        );
    }
    for k in 0..9u64 {
        let args: []u64 = [k];
        same_as(&before, &after, "drive", args);
    }
}

// Mask `xor` (`m1 ^ m2`) and boolean NOT (`m ^ 1` -> `not` on lane mask) vectorize cleanly in both
// selects and flag counts.
@test
fn mask_xor_and_not_vectorize() {
    let src = M"(lir ptr 8
sym @mask_ops fn global
sym @drive fn global
fn @mask_ops
  sig (ptr, ptr, ptr, i64) -> i64
  ref p0 0 noalias
  ref p1 0 noalias
  ref p2 0 noalias
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 0
  v7 = iconst.i8 1
  jmp b1(v4, v4)
b1(v8: i64, v9: i64):
  v10 = icmp.ult v8, v3
  br v10, b2, b3
b2:
  v11 = ptradd v1, v8 * 4
  v12 = load.i32 v11 align 2
  v13 = ptradd v2, v8 * 4
  v14 = load.i32 v13 align 2
  v15 = icmp.slt v12, v6
  v16 = icmp.slt v14, v6
  v17 = xor.i8 v15, v16
  v18 = xor.i8 v17, v7
  v19 = select.i32 v18, v12, v14
  v20 = ptradd v0, v8 * 4
  store v19, v20 align 2
  v21 = zext.i64 v18
  v22 = add.i64 v9, v21
  v23 = add.i64 v8, v5
  jmp b1(v23, v22)
b3:
  ret v9
fn @drive
  sig (i64) -> i64
  slot s0 size 80 align 4
  slot s1 size 80 align 4
  slot s2 size 80 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 20
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v6
  br v8, b2, b3
b2:
  v9 = trunc.i32 v7
  v10 = iconst.i32 9
  v11 = sub.i32 v9, v10
  v12 = iconst.i32 5
  v13 = sub.i32 v12, v9
  v14 = ptradd v2, v7 * 4
  store v11, v14 align 2
  v15 = ptradd v3, v7 * 4
  store v13, v15 align 2
  v16 = ptradd v1, v7 * 4
  v17 = iconst.i32 0
  store v17, v16 align 2
  v18 = add.i64 v7, v5
  jmp b1(v18)
b3:
  v19 = call.i64 @mask_ops(v1, v2, v3, v0) : (ptr, ptr, ptr, i64) -> i64
  jmp b4(v4, v19)
b4(v20: i64, v21: i64):
  v22 = icmp.ult v20, v0
  br v22, b5, b6
b5:
  v23 = ptradd v1, v20 * 4
  v24 = load.i32 v23 align 2
  v25 = sext.i64 v24
  v26 = iconst.i64 131
  v27 = mul.i64 v21, v26
  v28 = add.i64 v27, v25
  v29 = add.i64 v20, v5
  jmp b4(v29, v28)
b6:
  ret v21
)";
    let (b, a) = optimized(src, VECTOR);
    let t = text_of(&a, "mask_ops");
    assert(t.contains("xor.v4i32") && t.contains("not.v4i32") && t.contains("vsel.v4i32"), t.as_str());
    for n in [0u64, 1, 3, 4, 7, 15, 20] {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// AVX-512 (`cpu.vector = 64, cpu.vpred = true`, `sve_byte = false`): loops emit predicated masked
// remainders (`load_masked_ptr` / `store_masked_ptr` / `vsel`) without `sys.sve` and match scalar
// evaluation across all remainder lengths up to 65 elements.
@test
fn avx512_vpred_emits_masked_last_without_sys_sve() {
    let src = M"(lir ptr 8
sym @a32 data global
sym @b32 data global
sym @map32 fn global
sym @sumf64 fn global
sym @fd data global
data @a32 size 280 align 4 bytes 0100000002000000030000000400000005000000060000000700000008000000090000000a0000000b0000000c0000000d0000000e0000000f000000100000001100000012000000130000001400000015000000160000001700000018000000190000001a0000001b0000001c0000001d0000001e0000001f00000020000000
data @b32 size 280 align 4 bytes 100000001100000012000000130000001400000015000000160000001700000018000000190000001a0000001b0000001c0000001d0000001e0000001f000000200000002100000022000000230000002400000025000000260000002700000028000000290000002a0000002b0000002c0000002d0000002e0000002f000000
data @fd size 256 align 4 bytes 000000000000f03f000000000000004000000000000008400000000000001040000000000000144000000000000018400000000000001c40000000000000204000000000000022400000000000002440000000000000264000000000000028400000000000002a400000000000002c400000000000002e400000000000003040
fn @map32
  sig (i64, i64) -> i32
b0(v0: i64, v1: i64):
  v2 = symaddr @a32
  v3 = symaddr @b32
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v0
  br v7, b2, b3
b2:
  v8 = ptradd v2, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = ptradd v3, v6 * 4
  v11 = load.i32 v10 align 2
  v12 = add.i32 v9, v11
  store v12, v8 align 2
  v13 = add.i64 v6, v5
  jmp b1(v13)
b3:
  v14 = ptradd v2, v1 * 4
  v15 = load.i32 v14 align 2
  ret v15
fn @sumf64
  sig (i64) -> f64
b0(v0: i64):
  v1 = symaddr @fd
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = fconst.f64 0x0
  jmp b1(v2, v4)
b1(v5: i64, v6: f64):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = ptradd v1, v5 * 8
  v9 = load.f64 v8 align 3
  v10 = fadd.f64 v6, v9
  v11 = add.i64 v5, v3
  jmp b1(v11, v10)
b3:
  ret v6
)";
    let mut err = String::new();
    let q = lparse::parse(src, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    let mut after = lparse::parse(src, &mut err).unwrap();
    after.cpu.vector = 64;
    after.cpu.vpred = true;
    after.sve_byte = false;
    after.fmath = FM_ASSOC;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: VECTOR });
    let mut v = verify::Verifier::new();
    for i in 0..after.syms.len() {
        let s = after.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            let b = &after.bodies[s.def as usize];
            assert(v.check(&after, after.spell(s.name), b), v.err.as_str());
        }
    }
    let tm = text_of(&after, "map32");
    let tf = text_of(&after, "sumf64");
    assert(
        !tm.contains("sys.sve") && count(&tm, "load_masked_ptr") >= 2 && tm.contains("store_masked_ptr"),
        tm.as_str(),
    );
    assert(!tf.contains("sys.sve") && tf.contains("load_masked_ptr") && tf.contains("vsel."), tf.as_str());
    for n in [0u64, 1, 3, 7, 15, 16, 17, 25, 31, 32] {
        for j in [0u64, 7, 15, 16, 31] {
            let args: []u64 = [n, j];
            same_as(&before, &after, "map32", args);
        }
    }
    for n in [0u64, 1, 3, 7, 8, 9, 15, 16] {
        let args: []u64 = [n];
        same_as(&before, &after, "sumf64", args);
    }
}
