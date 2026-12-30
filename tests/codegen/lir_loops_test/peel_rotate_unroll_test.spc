// LIR loop peeling, unswitching, rotation, partial unrolling, scalar interleaving,
// unroll-and-jam, reduction splitting, and cold-trap unrolling tests.
import tests::codegen::lir_loops_test::helpers as *;
import lir::ir as *;
import lir::verify as verify;
import lir::parse as lparse;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;

// `x` times 0 + 1 + ... + (`bound` - 1), by a loop counted from 0 by 1 while `i <u bound`, the bound the
// text's.
fn counted(bound: u32) String {
    return format(
        M"(lir ptr 8
sym @tri fn global
fn @tri
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 {}
  jmp b1(v1, v1)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v3
  br v6, b2, b3
b2:
  v7 = mul.i64 v4, v0
  v8 = add.i64 v5, v7
  v9 = add.i64 v4, v2
  jmp b1(v9, v8)
b3:
  ret v5
)",
        bound,
    );
}

// A loop whose trip count the constants fix peels that many times: no comparison is left, and the sum
// the exit block reads leaves through the landing block.
@test
fn a_counted_loop_peels_into_straight_code() {
    let src = counted(5);
    let (b, a) = optimized(&src, PEEL);
    let t = text_of(&a, "tri");
    assert(!t.contains("icmp"), t.as_str());
    let x: []u64 = [3];
    same_outcome(&b, &a, "tri", x, 30, false);
}

// The budget counts what a copy keeps once its counter is a constant: a loop over the 8 bytes of a word
// whose shift amounts and their checks the counter alone decides peels within 40 instructions, though its
// 9 copies of 10 instructions pass them.
@test
fn a_counted_loop_peels_by_what_its_copies_keep() {
    let src = M"(lir ptr 8
sym @bytes fn global
fn @bytes
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 8
  v4 = iconst.i64 3
  v5 = iconst.i64 255
  v6 = iconst.i64 64
  jmp b1(v1, v1)
b1(v7: i64, v8: i64):
  v9 = icmp.ult v7, v3
  br v9, b2, b5
b2:
  v10 = shl.i64 v7, v4
  v11 = icmp.uge v10, v6
  br v11, b3, b4
b3: cold
  panic "attempt to shift right with overflow"
b4:
  v12 = lshr.i64 v0, v10
  v13 = and.i64 v12, v5
  v14 = add.i64 v8, v13
  v15 = add.i64 v7, v2
  jmp b1(v15, v14)
b5:
  ret v8
)";
    let (b, a) = optimized(
        src,
        lu::Budgets {
            peel: 40,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 0,
        },
    );
    let t = text_of(&a, "bytes");
    assert(!t.contains("icmp") && !t.contains("panic"), t.as_str());
    let x: []u64 = [0x0102030405060708];
    same_outcome(&b, &a, "bytes", x, 36, false);
}

// Past the budget, or without one, the loop stays.
@test
fn a_loop_past_its_budget_stays() {
    let src = counted(1000);
    let (b, a) = optimized(&src, PEEL);
    assert(text_of(&a, "tri").contains("icmp"), "a thousand copies pass the budget");
    let x: []u64 = [2];
    same_outcome(&b, &a, "tri", x, 999000, false);
    let small = counted(5);
    let (b2, a2) = optimized(&small, NO_LOOPS);
    assert(text_of(&a2, "tri").contains("icmp"), "no budget, no peeling");
    same_outcome(&b2, &a2, "tri", x, 20, false);
}

// A loop with a check that panics leaves through two exits: the sum leaves into the one block that
// returns it; the checks of each copy keep their panics.
@test
fn a_loop_with_two_exits_peels() {
    let src = M"(lir ptr 8
sym @sum fn global
fn @sum
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 4
  jmp b1(v1, v1)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v3
  br v6, b2, b5
b2:
  v7 = icmp.ult v4, v0
  br v7, b3, b4
b3:
  v8 = add.i64 v5, v4
  v9 = add.i64 v4, v2
  jmp b1(v9, v8)
b4: cold
  panic "index out of bounds"
b5:
  ret v5
)";
    let (b, a) = optimized(src, PEEL);
    let t = text_of(&a, "sum");
    assert(count(&t, "icmp.ugt v0") >= 1 && !t.contains("jmp b1("), t.as_str());
    let ok: []u64 = [10];
    same_outcome(&b, &a, "sum", ok, 6, false);
    let short: []u64 = [2];
    same_outcome(&b, &a, "sum", short, 0, true);
}

// A branch on a value the loop does not change splits the loop in two, one per side, the test before
// them.
@test
fn an_invariant_branch_unswitches_the_loop() {
    let src = M"(lir ptr 8
sym @mix fn global
fn @mix
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v0
  br v6, b2, b6
b2:
  br v1, b3, b4
b3:
  v7 = add.i64 v5, v4
  jmp b5(v7)
b4:
  v8 = sub.i64 v5, v4
  v9 = udiv.i64 v8, v0
  jmp b5(v9)
b5(v10: i64):
  v11 = add.i64 v4, v3
  jmp b1(v11, v10)
b6:
  ret v5
)";
    let (b, a) = optimized(src, UNSWITCH);
    let t = text_of(&a, "mix");
    // The input tests v1 once inside its one loop; unswitched, it tests v1 once before two copies of the
    // loop, each with its own exit test and only its own side.
    let test = t.find("br v1,");
    assert(count(&t, "br v1,") == 1 && test >= 0 && test < t.find("icmp.ult"), t.as_str());
    assert(count(&t, "icmp.ult") == 2 && count(&t, "udiv.i64") == 1, t.as_str());
    let plus: []u64 = [4, 1];
    same_outcome(&b, &a, "mix", plus, 6, false);
    let minus: []u64 = [4, 0];
    same_outcome(&b, &a, "mix", minus, 0x3FFFFFFFFFFFFFF, false);
}

// The sides of a branch on a value the loop does not change whose instructions differ in form (an
// addition, a call) do not merge, and their operands are read by the form of each: the call's signature
// and arguments, past the body's last instruction in its pool (the long call before the loop), are no
// values.
@test
fn sides_of_different_forms_stay_apart() {
    let mut params = String::new();
    let mut types = String::new();
    let mut args = String::new();
    for q in 0..40 {
        params.format_into(
            "{}v{}: i64",
            if q == 0 {
                ""
            } else {
                ", "
            },
            q,
        );
        types.push_str(
            if q == 0 {
                "i64"
            } else {
                ", i64"
            },
        );
        args.push_str(
            if q == 0 {
                "v3"
            } else {
                ", v3"
            },
        );
    }
    let src = format(
        M"(lir ptr 8
sym @mark fn global noinline
sym @next fn global noinline
sym @mix fn global
fn @mark
  sig ({}) -> void
b0({}):
  ret
fn @next
  sig (i64) -> i64
b0(v0: i64):
  v1 = mul.i64 v0, v0
  ret v1
fn @mix
  sig (i64, i64, i8) -> i64
b0(v0: i64, v1: i64, v2: i8):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  call @mark({}) : ({}) -> void
  jmp b1(v3, v0)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v1
  br v7, b2, b6
b2:
  br v2, b3, b4
b3:
  v8 = add.i64 v6, v4
  jmp b5(v8)
b4:
  v9 = call.i64 @next(v6) : (i64) -> i64
  jmp b5(v9)
b5(v10: i64):
  v11 = add.i64 v5, v4
  jmp b1(v11, v10)
b6:
  ret v6
)",
        types.as_str(),
        params.as_str(),
        args.as_str(),
        types.as_str(),
    );
    let (b, a) = optimized(&src, UNSWITCH);
    let plus: []u64 = [5, 3, 1];
    same_outcome(&b, &a, "mix", plus, 8, false);
    let squares: []u64 = [2, 2, 0];
    same_outcome(&b, &a, "mix", squares, 16, false);
}

// The sides of a branch on a value the loop does not change that differ in one constant take one side
// over the select of the constants before the loop: `bump` adds 3 or subtracts 3 from each element (each
// side loads the array's address), `scale` multiplies by 3 or 5. Neither branch is left.
@test
fn sides_that_differ_in_a_constant_merge() {
    let src = M"(lir ptr 8
sym @bump fn global
sym @scale fn global
sym @drive fn global
fn @bump
  sig (ptr, i64, i8) -> void
b0(v0: ptr, v1: i64, v2: i8):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 3
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v1
  br v7, b2, b6
b2:
  br v2, b3, b4
b3:
  v8 = load.ptr v0 align 3
  v9 = ptradd v8, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = add.i32 v10, v5
  store v11, v9 align 2
  jmp b5
b4:
  v12 = load.ptr v0 align 3
  v13 = ptradd v12, v6 * 4
  v14 = load.i32 v13 align 2
  v15 = sub.i32 v14, v5
  store v15, v13 align 2
  jmp b5
b5:
  v16 = add.i64 v6, v4
  jmp b1(v16)
b6:
  ret
fn @scale
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 3
  v5 = iconst.i64 5
  jmp b1(v2, v3)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v0
  br v8, b2, b6
b2:
  br v1, b3, b4
b3:
  v9 = mul.i64 v7, v4
  jmp b5(v9)
b4:
  v10 = mul.i64 v7, v5
  jmp b5(v10)
b5(v11: i64):
  v12 = add.i64 v6, v3
  jmp b1(v12, v11)
b6:
  ret v7
fn @drive
  sig (i64, i8) -> i64
  slot s0 size 256 align 3
  slot s1 size 8 align 3
b0(v0: i64, v1: i8):
  v2 = slotaddr s0
  v3 = slotaddr s1
  store v2, v3 align 3
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 64
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v6
  br v8, b2, b3
b2:
  v9 = ptradd v2, v7 * 4
  v10 = trunc.i32 v7
  store v10, v9 align 2
  v11 = add.i64 v7, v5
  jmp b1(v11)
b3:
  call @bump(v3, v0, v1) : (ptr, i64, i8) -> void
  jmp b4(v4, v4)
b4(v12: i64, v13: i64):
  v14 = icmp.ult v12, v6
  br v14, b5, b6
b5:
  v15 = ptradd v2, v12 * 4
  v16 = load.i32 v15 align 2
  v17 = sext.i64 v16
  v18 = mul.i64 v17, v12
  v19 = add.i64 v13, v18
  v20 = add.i64 v12, v5
  jmp b4(v20, v19)
b6:
  ret v13
)";
    let (b, a) = optimized(src, UNSWITCH);
    let u = text_of(&a, "bump");
    assert(!u.contains("br v2,") && u.contains("select.i32"), u.as_str());
    let s = text_of(&a, "scale");
    assert(!s.contains("br v1,") && s.contains("select.i64"), s.as_str());
    let up: []u64 = [4, 1];
    same_outcome(&b, &a, "scale", up, 81, false);
    let down: []u64 = [4, 0];
    same_outcome(&b, &a, "scale", down, 625, false);
    let lens: [u64; 3] = [0, 5, 64];
    for k in 0..3usize {
        for f in 0..2u64 {
            let args: []u64 = [unsafe lens[k], f];
            same_as(&b, &a, "drive", args);
        }
    }
}

// A loop whose header tests before each iteration rotates: the test runs once before the loop and again
// at the end of each iteration, which branches back into the body; a value the header computes that the
// body reads enters the body from both tests. A header longer than the budget stays.
@test
fn a_loop_rotates_its_header_test_to_the_latch() {
    let src = M"(lir ptr 8
sym @sum fn global
sym @squares fn global
fn @sum
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.ult v3, v0
  br v5, b2, b3
b2:
  v6 = add.i64 v4, v3
  v7 = add.i64 v3, v2
  jmp b1(v7, v6)
b3:
  ret v4
fn @squares
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = mul.i64 v3, v3
  v6 = icmp.ult v3, v0
  br v6, b2, b3
b2:
  v7 = add.i64 v4, v5
  v8 = add.i64 v3, v2
  jmp b1(v8, v7)
b3:
  ret v4
)";
    let (b, a) = optimized(src, ROTATE);
    let t = text_of(&a, "sum");
    // The latch branches back; the exit passes the sum the back edge passes too, so it keeps it on the branch
    // (`split_exits` gives it no block).
    assert(count(&t, "icmp.ne v0") == 1 && count(&t, "icmp.ult") == 1 && count(&t, "jmp") == 0, t.as_str());
    let none: []u64 = [0];
    same_outcome(&b, &a, "sum", none, 0, false);
    let four: []u64 = [4];
    same_outcome(&b, &a, "sum", four, 6, false);
    let q = text_of(&a, "squares");
    // The test before the loop folds its `0 * 0`; the body takes the square as a parameter.
    assert(
        count(&q, "icmp.ne v0") == 1 && count(&q, "icmp.ult") == 1 && count(&q, "mul.i64") == 1 && count(&q, "jmp") == 0,
        q.as_str(),
    );
    same_outcome(&b, &a, "squares", four, 14, false);
    let (b2, a2) = optimized(
        src,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 1,
            vector: 0,
            interleave: 0,
            fin: 0,
        },
    );
    let q2 = text_of(&a2, "squares");
    assert(count(&q2, "icmp.ult") == 1 && q2.contains("jmp"), q2.as_str());
    same_outcome(&b2, &a2, "squares", four, 14, false);
}

// A counted loop of unknown trip count unrolls partially: a loop of 4 copies of its body runs while 4
// iterations are left, a signed counter from below zero too, then the loop runs the rest. A body that
// calls, or one past the budget at 2 copies, stays.
@test
fn a_counted_loop_unrolls_partially() {
    let text = M"(lir ptr 8
sym @g fn global noinline
sym @mix fn global
sym @calls fn global
fn @g
  sig (i32) -> i32
b0(v0: i32):
  ret v0
fn @mix
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  jmp b1(v0, v0)
b1(v2: i32, v3: i32):
  v4 = icmp.slt v2, v1
  br v4, b2, b3
b2:
  v5 = mul.i32 v3, v3
  v6 = xor.i32 v5, v2
  v7 = iconst.i32 1
  v8 = add.i32 v2, v7
  jmp b1(v8, v6)
b3:
  ret v3
fn @calls
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  jmp b1(v1, v1)
b1(v2: i32, v3: i32):
  v4 = icmp.ult v2, v0
  br v4, b2, b3
b2:
  v5 = call.i32 @g(v3) : (i32) -> i32
  v6 = add.i32 v5, v2
  v7 = iconst.i32 1
  v8 = add.i32 v2, v7
  jmp b1(v8, v6)
b3:
  ret v3
)";
    let (before, after) = optimized(text, PARTIAL);
    let m = text_of(&after, "mix");
    assert_eq(count(&m, "mul.i32"), 5);
    assert_eq(count(&m, "and.i32"), 1);
    let c = text_of(&after, "calls");
    assert_eq(count(&c, "call.i32"), 1);
    let neg: u64 = 0xFFFFFFFD;
    let starts: [u64; 3] = [0, 2, neg];
    let ends: [u64; 6] = [0, 1, 3, 4, 9, 13];
    for s in starts {
        for n in ends {
            let args: [u64; 2] = [s, n];
            same_as(&before, &after, "mix", args);
        }
    }
    let (_, small) = optimized(
        text,
        lu::Budgets {
            peel: 0,
            partial: 5,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 0,
        },
    );
    let s = text_of(&small, "mix");
    assert_eq(count(&s, "mul.i32"), 1);
}

// A counted loop whose body ends in a second exit test, not a jump back, does not unroll partially (the
// copies would take the back edge's arguments from the branch): it keeps its one copy and its outcome.
@test
fn a_counted_loop_with_an_exit_at_its_end_does_not_unroll() {
    let text = M"(lir ptr 8
sym @scan fn global
fn @scan
  sig (i64, i64) -> i32
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  v4 = iconst.i64 1
  v5 = iconst.i32 3
  jmp b1(v2, v3)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v0
  br v8, b2, b3(v7)
b2:
  v9 = trunc.i32 v6
  v10 = xor.i32 v9, v7
  v11 = mul.i32 v10, v5
  v12 = add.i64 v6, v4
  v13 = icmp.ult v12, v1
  br v13, b1(v12, v11), b3(v11)
b3(v14: i32):
  ret v14
)";
    let (before, after) = optimized(text, PARTIAL);
    let s = text_of(&after, "scan");
    assert_eq(count(&s, "mul.i32"), 1);
    let ns: [u64; 5] = [0, 1, 4, 9, 13];
    for n in ns {
        for m in ns {
            let args: [u64; 2] = [n, m];
            same_as(&before, &after, "scan", args);
        }
    }
}

// Partial unrolling alone, within 64 instructions: 4 copies of a body of up to 16.
const UNROLL: lu::Budgets = lu::Budgets {
    peel: 0,
    partial: 64,
    version: 0,
    version_checks: u32::MAX,
    unswitch: 0,
    rotate: 0,
    vector: 0,
    interleave: 0,
    fin: 0,
};

// A counted loop whose counter steps up by a constant other than 1 unrolls partially too. The guard
// counts the iterations before the test first fails, `(n - i0 - 1) / c + 1`: a shift for a power of 2, a
// division otherwise, with a signed test, an unsigned one and `!=`. The loop runs the rest, also where an
// 8-bit counter wraps past its bound and runs on (`narrow`: from 20 by 60 below 250 the unrolled loop's
// end is 260, which is 4), and a counter that steps down under `<` stays as it is. Each trip count from
// none to more than 2 unrolled iterations, with bounds between two steps, runs as before.
@test
fn a_loop_that_steps_by_a_constant_unrolls_partially() {
    let text = M"(lir ptr 8
sym @by3 fn global
sym @by16 fn global
sym @narrow fn global
sym @ne4 fn global
sym @down fn global
fn @by3
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 3
  jmp b1(v0, v0)
b1(v3: i64, v4: i64):
  v5 = icmp.slt v3, v1
  br v5, b2, b3
b2:
  v6 = mul.i64 v4, v4
  v7 = xor.i64 v6, v3
  v8 = add.i64 v3, v2
  jmp b1(v8, v7)
b3:
  ret v4
fn @by16
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 16
  jmp b1(v0, v0)
b1(v3: i64, v4: i64):
  v5 = icmp.ult v3, v1
  br v5, b2, b3
b2:
  v6 = mul.i64 v4, v4
  v7 = xor.i64 v6, v3
  v8 = add.i64 v3, v2
  jmp b1(v8, v7)
b3:
  ret v4
fn @narrow
  sig (i8, i8) -> i32
b0(v0: i8, v1: i8):
  v2 = iconst.i8 60
  v3 = iconst.i32 1
  jmp b1(v0, v3)
b1(v4: i8, v5: i32):
  v6 = icmp.ult v4, v1
  br v6, b2, b3
b2:
  v7 = zext.i32 v4
  v8 = mul.i32 v5, v5
  v9 = add.i32 v8, v7
  v10 = add.i8 v4, v2
  jmp b1(v10, v9)
b3:
  ret v5
fn @ne4
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 4
  v3 = iconst.i32 7
  jmp b1(v1, v3)
b1(v4: i32, v5: i32):
  v6 = icmp.ne v4, v0
  br v6, b2, b3
b2:
  v7 = mul.i32 v5, v5
  v8 = sub.i32 v7, v4
  v9 = add.i32 v4, v2
  jmp b1(v9, v8)
b3:
  ret v5
fn @down
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 -2
  jmp b1(v0, v0)
b1(v3: i64, v4: i64):
  v5 = icmp.slt v3, v1
  br v5, b2, b3
b2:
  v6 = mul.i64 v4, v4
  v7 = xor.i64 v6, v3
  v8 = add.i64 v3, v2
  jmp b1(v8, v7)
b3:
  ret v4
)";
    let (before, after) = optimized(text, UNROLL);
    let t3 = text_of(&after, "by3");
    // The division by 3 is a high product (`opt::divide`).
    assert(count(&t3, "xor.i64") == 5 && count(&t3, "mulhu.i64") == 1, t3.as_str());
    let t16 = text_of(&after, "by16");
    assert(count(&t16, "mul.i64") == 5 && count(&t16, "lshr.i64") == 1 && !t16.contains("mulhu"), t16.as_str());
    let tn = text_of(&after, "narrow");
    assert_eq(count(&tn, "mul.i32"), 5);
    let te = text_of(&after, "ne4");
    assert_eq(count(&te, "mul.i32"), 5);
    let td = text_of(&after, "down");
    assert_eq(count(&td, "mul.i64"), 1);
    let neg: u64 = 0xFFFFFFFFFFFFFFF9;
    let starts: [u64; 3] = [0, 2, neg];
    // From 0 by 3: 0, 1, 3, 4, 5, 8 and 9 iterations, and bounds between two steps.
    let ends: [u64; 9] = [0, 1, 9, 10, 12, 13, 15, 24, 25];
    for s in starts {
        for n in ends {
            let args: [u64; 2] = [s, n];
            same_as(&before, &after, "by3", args);
        }
    }
    // By 16 from 0 or 5: 0, 1, 3, 4, 5 and 9 iterations.
    let ends16: [u64; 8] = [0, 1, 16, 48, 49, 64, 80, 140];
    for s in 0..2u64 {
        for n in ends16 {
            let args: [u64; 2] = [s * 5, n];
            same_as(&before, &after, "by16", args);
        }
    }
    let narrow: [[u64; 2]; 5] = [[0, 250], [20, 250], [10, 250], [200, 250], [250, 20]];
    for args in narrow {
        same_as(&before, &after, "narrow", args);
    }
    let ends4: [u64; 6] = [0, 4, 12, 16, 20, 36];
    for n in ends4 {
        let args: [u64; 1] = [n];
        same_as(&before, &after, "ne4", args);
    }
}

// `r = r OP x` over a counter that steps by 2 from 0 below the first argument, `x` the counter times a
// constant or-ed with `mask` (0: the product itself), `r` from the second argument.
fn reduced(op: str, mask: i32) String {
    return format(
        M"(lir ptr 8
sym @r fn global
fn @r
  sig (i64, i32) -> i32
b0(v0: i64, v1: i32):
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  v4 = iconst.i32 -1640531527
  v5 = iconst.i32 {}
  jmp b1(v2, v1)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v0
  br v8, b2, b3
b2:
  v9 = trunc.i32 v6
  v10 = mul.i32 v9, v4
  v11 = or.i32 v10, v5
  v12 = {}.i32 v11, v7
  v13 = add.i64 v6, v3
  jmp b1(v13, v12)
b3:
  ret v7
)",
        mask,
        op,
    );
}

// The copies of an unrolled loop each keep an accumulator of their own for a reduction, and a block on
// the unrolled loop's exit combines them: 4 copies, 3 combinations and the loop's own. A sum and an `xor`
// start the other accumulators at 0; an `and`, an `or`, a minimum and a maximum (a select on a comparison,
// either way round) start them at the accumulator's own start. Every count and start gives the loop's bits.
@test
fn an_unrolled_reduction_keeps_an_accumulator_per_copy() {
    let ops: [str; 4] = ["add", "xor", "and", "or"];
    let masks: [i32; 4] = [0, 0, -987136, 0];
    let starts: [u64; 3] = [0, 0xFFFFFFFF, 0x1234ABCD];
    let counts: [u64; 7] = [0, 2, 6, 8, 10, 17, 40];
    for k in 0..4usize {
        let src = reduced(unsafe ops[k], unsafe masks[k]);
        let (before, after) = optimized(&src, UNROLL);
        let t = text_of(&after, "r");
        let pat = format("= {}.i32", unsafe ops[k]);
        assert(count(&t, &pat) == 8 && count(&t, "= mul.i32") == 5, t.as_str());
        for s in starts {
            for n in counts {
                let args: [u64; 2] = [n, s];
                same_as(&before, &after, "r", args);
            }
        }
    }
    let text = M"(lir ptr 8
sym @lo fn global
sym @hi fn global
fn @lo
  sig (i64, i32) -> i32
b0(v0: i64, v1: i32):
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  v4 = iconst.i32 -1640531527
  jmp b1(v2, v1)
b1(v5: i64, v6: i32):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = trunc.i32 v5
  v9 = mul.i32 v8, v4
  v10 = icmp.slt v9, v6
  v11 = select.i32 v10, v9, v6
  v12 = add.i64 v5, v3
  jmp b1(v12, v11)
b3:
  ret v6
fn @hi
  sig (i64, i32) -> i32
b0(v0: i64, v1: i32):
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  v4 = iconst.i32 -1640531527
  jmp b1(v2, v1)
b1(v5: i64, v6: i32):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = trunc.i32 v5
  v9 = mul.i32 v8, v4
  v10 = icmp.ule v6, v9
  v11 = select.i32 v10, v9, v6
  v12 = add.i64 v5, v3
  jmp b1(v12, v11)
b3:
  ret v6
)";
    let (before, after) = optimized(text, UNROLL);
    let names: [str; 2] = ["lo", "hi"];
    for name in names {
        let t = text_of(&after, name);
        assert(count(&t, "select.i32") == 8 && count(&t, "mul.i32") == 5, t.as_str());
        for s in starts {
            for n in counts {
                let args: [u64; 2] = [n, s];
                same_as(&before, &after, name, args);
            }
        }
    }
}

// Vector accumulators split too, one register each: a wrapping sum, an `xor`, a signed minimum and an
// unsigned maximum of integer lanes. The accumulators of all the copies and the vectors from before the
// loop that the body reads are within the registers the target gives the values that live past their block
// (`Package.vec_homes`; `vec_homes_call` in a body that calls): `vi` reads constant vector `v5`, `own`
// reads none, `calls` is `own` and calls after its loop. With 20 registers `vi` has 4 copies (16
// accumulators and `v5`); with 8, `own` has 2 copies and `vi` chains its 4 (8 accumulators and `v5` are 9
// values); with 6 in a body that calls, `calls` chains them.
@test
fn unrolled_vector_reductions_split_within_the_registers() {
    let vi = reductions("vi", "v5", "zext.i64 v32");
    let own = reductions("own", "v15", "zext.i64 v32");
    let calls = reductions("calls", "v15", "call.i64 @next(v32) : (i32) -> i64");
    // The operations left: 4 copies and 3 combinations of their accumulators, or 2 and 1, and the loop's
    // own; 4 chained copies and the loop's own.
    reductions_run(&vi, "vi", 20, 20, 10, 8);
    reductions_run(&own, "own", 8, 6, 6, 4);
    reductions_run(&vi, "vi", 8, 6, 6, 5);
    reductions_run(&calls, "calls", 8, 6, 6, 5);
    reductions_run(&calls, "calls", 8, 8, 6, 4);
}

// `reductions` optimized for a target with `homes` vector registers for the values that live past their
// block (`calls` in a body that calls) and `temps` beside: `n` of each of the four operations are left,
// and every count and start gives the loop's value.
fn reductions_run(text: &String, name: str, homes: u32, calls: u32, temps: u32, n: u32) {
    let (before, after) = optimized_regs(text.as_str(), UNROLL, 16, 0, 8, false, VMIN_EXACT, homes, calls, temps);
    let t = text_of(&after, name);
    assert(
        count(&t, "= add.v4i32") == n && count(&t, "= xor.v4i32") == n && count(&t, "= vop.min.s.v4i32") == n && count(
            &t,
            "= vop.max.v4i32",
        ) == n,
        t.as_str(),
    );
    let starts: [u64; 3] = [0, 0x7FFFFFFF, 0x80000001];
    let counts: [u64; 7] = [0, 4, 12, 16, 20, 33, 80];
    for s in starts {
        for c in counts {
            let args: [u64; 2] = [c, s];
            same_as(&before, &after, name, args);
        }
    }
}

// Function `name`: four reductions of the lanes `splat(i * c) * by` over the counter's steps of 4 below
// the first argument, from the second argument's lanes; `last` makes the result of their mix `v32`.
fn reductions(name: str, by: str, last: str) String {
    return format(
        M"(lir ptr 8
sym @{} fn global
sym @next fn global noinline
fn @next
  sig (i32) -> i64
b0(v0: i32):
  v1 = sext.i64 v0
  v2 = iconst.i64 -7046029254386353131
  v3 = mul.i64 v1, v2
  ret v3
fn @{}
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = iconst.i64 0
  v3 = iconst.i64 4
  v4 = iconst.i32 -1640531527
  v5 = wconst.v4i32 0xfffffffb00010000, 0x0000004d7fff0003
  v6 = splat.v4i32 v1
  jmp b1(v2, v6, v6, v6, v6)
b1(v7: i64, v8: v4i32, v9: v4i32, v10: v4i32, v11: v4i32):
  v12 = icmp.ult v7, v0
  br v12, b2, b3
b2:
  v13 = trunc.i32 v7
  v14 = mul.i32 v13, v4
  v15 = splat.v4i32 v14
  v16 = mul.v4i32 v15, {}
  v17 = add.v4i32 v8, v16
  v18 = xor.v4i32 v16, v9
  v19 = vop.min.s.v4i32 (v10, v16)
  v20 = vop.max.v4i32 (v16, v11)
  v21 = add.i64 v7, v3
  jmp b1(v21, v17, v18, v19, v20)
b3:
  v22 = vop.reduce_add.i32 (v8)
  v23 = vop.reduce_add.i32 (v9)
  v24 = vop.reduce_add.i32 (v10)
  v25 = vop.reduce_add.i32 (v11)
  v26 = iconst.i32 31
  v27 = mul.i32 v22, v26
  v28 = add.i32 v27, v23
  v29 = mul.i32 v28, v26
  v30 = add.i32 v29, v24
  v31 = mul.i32 v30, v26
  v32 = add.i32 v31, v25
  v33 = {}
  ret v33
)",
        name,
        name,
        by,
        last,
    );
}

// The minimum and the maximum of float lanes over `x` from the first argument's element, 4 at a time
// below the second argument, the accumulators from the bits of the last two; `fmin` and `fmax` the
// operations' flags, `ops` the minimum's operands, `xv` the maximum's second one (`v15` the loaded lanes,
// `v16` them quieted). `x` holds numbers, zeros of both signs, infinities and NaNs of both kinds, from
// element 32 on only zeros and NaNs, from 48 on only NaNs.
fn extremes(fmin: str, ops: str, fmax: str, xv: str) String {
    return format(
        M"(lir ptr 8
sym @fm fn global noinline
sym @drive fn global
sym @x data global
fn @fm
  sig (ptr, i64, i32, i32) -> i64
b0(v0: ptr, v1: i64, v2: i32, v3: i32):
  v4 = iconst.i64 0
  v5 = iconst.i64 4
  v6 = bitcast.f32 v2
  v7 = bitcast.f32 v3
  v8 = splat.v4f32 v6
  v9 = splat.v4f32 v7
  jmp b1(v4, v8, v9)
b1(v10: i64, v11: v4f32, v12: v4f32):
  v13 = icmp.ult v10, v1
  br v13, b2, b3
b2:
  v14 = ptradd v0, v10 * 4
  v15 = load.v4f32 v14 align 2
  v16 = vop.max.num.v4f32 (v15, v15)
  v17 = vop.min{}.v4f32 ({})
  v18 = vop.max{}.v4f32 (v12, {})
  v19 = add.i64 v10, v5
  jmp b1(v19, v17, v18)
b3:
  v20 = bitcast.v4i32 v11
  v21 = bitcast.v4i32 v12
  v22 = wconst.v4i32 0x0000000300000001, 0x0000000700000005
  v23 = mul.v4i32 v20, v22
  v24 = vop.reduce_add.i32 (v23)
  v25 = mul.v4i32 v21, v22
  v26 = vop.reduce_add.i32 (v25)
  v27 = zext.i64 v24
  v28 = zext.i64 v26
  v29 = iconst.i64 32
  v30 = shl.i64 v27, v29
  v31 = or.i64 v30, v28
  ret v31
fn @drive
  sig (i64, i64, i32, i32) -> i64
b0(v0: i64, v1: i64, v2: i32, v3: i32):
  v4 = symaddr @x
  v5 = ptradd v4, v0 * 4
  v6 = call.i64 @fm(v5, v1, v2, v3) : (ptr, i64, i32, i32) -> i64
  ret v6
data @x size 256 align 4 bytes 0000c03f000010c000000000000000800000c07f00004040000030c10000a07f0000803e00000080000000000000f0402301c0ff000000bf000010410100807f0000807f000000400100c07f000060c0000000800000000000004041000040c10000a07f00008040000080ff0000c07f0000003e000000be000000000000008000000000000000800000c07f0000000000000080000000800000a07f0000000000000000000000002301c0ff0000008000000080000000000100807f000000800000c07f0000a07f2301c0ff0100c07f0100807f0000c07f0000c07f0000a07f2301c0ff2301c0ff0100c07f0100807f0000a07f0000c07f0100c07f2301c0ff
)",
        fmin,
        ops,
        fmax,
        xv,
    );
}

// `extremes` optimized for a target that computes minimums as `vminnum` gives: `mins` and `maxs` of the
// two operations are left (8: an accumulator per copy, 4 copies, 3 combinations and the loop's own; 5: the
// copies chained), and every window of `x` gives the loop's bits from the starts `lo` and `hi`.
fn extremes_split(fmin: str, ops: str, fmax: str, xv: str, vminnum: u8, mins: u32, maxs: u32, lo: u64, hi: u64) {
    let src = extremes(fmin, ops, fmax, xv);
    let (before, after) = optimized_regs(&src, UNROLL, 16, 0, 8, false, vminnum, 8, 6, 6);
    let t = text_of(&after, "fm");
    let pmin = format("= vop.min{}.v4f32", fmin);
    let pmax = format("= vop.max{}.v4f32", fmax);
    assert(count(&t, &pmin) == mins && count(&t, &pmax) == maxs, t.as_str());
    let offs: [u64; 5] = [0, 3, 30, 32, 48];
    let counts: [u64; 7] = [0, 4, 12, 16, 20, 30, 32];
    for o in offs {
        for n in counts {
            if o + (n + 3) / 4 * 4 <= 64 {
                let args: [u64; 4] = [o, n, lo, hi];
                same_as(&before, &after, "drive", args);
            }
        }
    }
}

// A minimum or maximum of float lanes splits only where every order gives the same bits: the accumulator
// is operand 0 and holds no NaN (`.number`), so each copy's accumulator is a number, the least or greatest
// of what it took. C's (`.num`) on a target whose instruction gives a NaN for a signaling one
// (VMIN_QUIET) needs the other operand quieted. Without the number flag, or with the accumulator second,
// the copies chain. NaNs, signed zeros and infinities at every offset give the loop's bits.
@test
fn unrolled_float_extremes_split_where_no_order_shows() {
    let inf: u64 = 0x7F800000;
    let ninf: u64 = 0xFF800000;
    let nan: u64 = 0x7FC00000;
    let c = ".num.number.first";
    extremes_split(c, "v11, v15", c, "v15", VMIN_NUM, 8, 8, inf, ninf);
    extremes_split(".number", "v11, v15", ".number", "v15", VMIN_EXACT, 8, 8, inf, ninf);
    extremes_split(c, "v11, v16", c, "v16", VMIN_QUIET, 8, 8, inf, ninf);
    extremes_split(c, "v11, v15", c, "v15", VMIN_QUIET, 5, 5, inf, ninf);
    // The minimum's accumulators split, the maximum's value chains.
    extremes_split(c, "v11, v15", ".num.first", "v15", VMIN_NUM, 8, 5, inf, ninf);
    extremes_split(".num.first", "v11, v15", ".num.first", "v15", VMIN_NUM, 5, 5, nan, nan);
    extremes_split("", "v15, v11", "", "v15", VMIN_EXACT, 5, 5, nan, ninf);
}

// A float sum and a float product split only where the function reassociates (FM_ASSOC): the other
// accumulators start at -0.0 and 1.0. Without the flag the copies chain. The terms are small integers,
// so every order gives the same bits.
@test
fn unrolled_float_sums_split_only_where_reassociation_is_allowed() {
    let text = M"(lir ptr 8
sym @fs fn global
fn @fs
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  v4 = iconst.i64 4
  v5 = iconst.i64 1
  v6 = sitofp.f64 v1
  jmp b1(v2, v6, v6)
b1(v7: i64, v8: f64, v9: f64):
  v10 = icmp.ult v7, v0
  br v10, b2, b3
b2:
  v11 = sitofp.f64 v7
  v12 = fadd.f64 v8, v11
  v13 = and.i64 v7, v4
  v14 = or.i64 v13, v5
  v15 = sitofp.f64 v14
  v16 = fmul.f64 v15, v9
  v17 = add.i64 v7, v3
  jmp b1(v17, v12, v16)
b3:
  v18 = fsub.f64 v8, v9
  v19 = bitcast.i64 v18
  ret v19
)";
    let flags: [u8; 2] = [FM_ASSOC, 0];
    for fm in flags {
        let (before, after) = optimized_fm(text, UNROLL, false, fm);
        let t = text_of(&after, "fs");
        let n: u32 = if fm != 0 {
            8
        } else {
            5
        };
        assert(count(&t, "= fadd.f64") == n && count(&t, "= fmul.f64") == n, t.as_str());
        let ids = t.contains("0x8000000000000000") && t.contains("0x3ff0000000000000");
        assert(ids == (fm != 0), t.as_str());
        let starts: [u64; 3] = [0, 3, 0xFFFFFFFFFFFFFFFE];
        let counts: [u64; 7] = [0, 2, 6, 8, 10, 17, 40];
        for s in starts {
            for c in counts {
                let args: [u64; 2] = [c, s];
                same_as(&before, &after, "fs", args);
            }
        }
    }
}

// A parameter the body reads other than by its one update is no reduction: `both`'s sum, which the `xor`
// reads, chains through the 4 copies (the `xor` of its values splits). A loop that leaves from its body
// with the sum does not unroll (`out`). A float value the copies chain takes a register, and another while
// the next copy makes its own: `chain`, with two and a block's own values up to two, unrolls where 4
// registers hold them besides the 2 for a block's own values, not where 3 do.
@test
fn an_unrolled_loop_chains_what_is_no_reduction() {
    let text = M"(lir ptr 8
sym @both fn global
sym @out fn global
sym @chain fn global
fn @both
  sig (i64, i32) -> i32
b0(v0: i64, v1: i32):
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  v4 = iconst.i32 -1640531527
  jmp b1(v2, v1, v1)
b1(v5: i64, v6: i32, v7: i32):
  v8 = icmp.ult v5, v0
  br v8, b2, b3
b2:
  v9 = trunc.i32 v5
  v10 = mul.i32 v9, v4
  v11 = add.i32 v6, v10
  v12 = xor.i32 v7, v6
  v13 = add.i64 v5, v3
  jmp b1(v13, v11, v12)
b3:
  v14 = sub.i32 v6, v7
  ret v14
fn @out
  sig (i64, i64) -> i32
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  v4 = iconst.i32 -1640531527
  v5 = iconst.i32 0
  jmp b1(v2, v5)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v0
  br v8, b2, b3(v7)
b2:
  v9 = trunc.i32 v6
  v10 = mul.i32 v9, v4
  v11 = add.i32 v7, v10
  v12 = add.i64 v6, v3
  v13 = icmp.ult v12, v1
  br v13, b1(v12, v11), b3(v11)
b3(v14: i32):
  ret v14
fn @chain
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  v4 = sitofp.f64 v1
  jmp b1(v2, v4, v4)
b1(v5: i64, v6: f64, v7: f64):
  v8 = icmp.ult v5, v0
  br v8, b2, b3
b2:
  v9 = sitofp.f64 v5
  v10 = fmul.f64 v6, v9
  v11 = fadd.f64 v10, v7
  v12 = fsub.f64 v7, v6
  v13 = add.i64 v5, v3
  jmp b1(v13, v11, v12)
b3:
  v14 = fadd.f64 v6, v7
  v15 = bitcast.i64 v14
  ret v15
)";
    let (before, after) = optimized(text, UNROLL);
    let tb = text_of(&after, "both");
    assert(count(&tb, "= add.i32") == 5 && count(&tb, "= xor.i32") == 8, tb.as_str());
    let to = text_of(&after, "out");
    assert_eq(count(&to, "= mul.i32"), 1);
    let counts: [u64; 7] = [0, 2, 6, 8, 10, 17, 40];
    for n in counts {
        let args: [u64; 2] = [n, 7];
        same_as(&before, &after, "both", args);
        let lim: [u64; 2] = [n, 12];
        same_as(&before, &after, "out", lim);
    }
    let homes: [u32; 2] = [4, 3];
    for a in homes {
        let (b2, a2) = optimized_regs(text, UNROLL, 16, 0, 8, false, VMIN_EXACT, a, a, 2);
        let tc = text_of(&a2, "chain");
        let n: u32 = if a == 4 {
            5
        } else {
            1
        };
        assert_eq(count(&tc, "= fmul.f64"), n);
        for c in counts {
            let args: [u64; 2] = [c, 3];
            same_as(&b2, &a2, "chain", args);
        }
    }
}

// A loop around an inner loop that does not vectorize (it reads a column: a stride the call gives) unrolls
// and jams: 4 iterations of the outer loop run their inner loops as one, and the 4 sums and their
// stores pack into vectors. The output (`noalias`) is apart from what the loops read; without that the
// loops stay as they are. Each count runs as before (0, fewer than 4, not a multiple of 4).
@test
fn an_outer_loop_unrolls_and_jams_into_vectors() {
    let body = M"(  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i32 0
  jmp b1(v5)
b1(v8: i64):
  v9 = icmp.ult v8, v3
  br v9, b2, b6
b2:
  v10 = ptradd v0, v8 * 4
  jmp b3(v5, v7)
b3(v11: i64, v12: i32):
  v13 = icmp.ult v11, v4
  br v13, b4, b5
b4:
  v14 = mul.i64 v11, v3
  v15 = ptradd v10, v14 * 4
  v16 = load.i32 v15 align 2
  v17 = ptradd v1, v11 * 4
  v18 = load.i32 v17 align 2
  v19 = mul.i32 v16, v18
  v20 = add.i32 v12, v19
  v21 = add.i64 v11, v6
  jmp b3(v21, v20)
b5:
  v22 = ptradd v2, v8 * 4
  store v12, v22 align 2
  v23 = add.i64 v8, v6
  jmp b1(v23)
b6:
  ret
)";
    let drive = M"(fn @drive
  sig (i64, i64) -> i64
  slot s0 size 4096 align 3
  slot s1 size 256 align 3
  slot s2 size 256 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 1024
  v8 = iconst.i32 7
  v9 = iconst.i32 300
  v10 = iconst.i64 63
  jmp b1(v5)
b1(v11: i64):
  v12 = icmp.ult v11, v7
  br v12, b2, b3
b2:
  v13 = trunc.i32 v11
  v14 = mul.i32 v13, v8
  v15 = sub.i32 v14, v9
  v16 = ptradd v2, v11 * 4
  store v15, v16 align 2
  v17 = and.i64 v11, v10
  v18 = ptradd v3, v17 * 4
  store v13, v18 align 2
  v19 = add.i64 v11, v6
  jmp b1(v19)
b3:
  call @mv(v2, v3, v4, v0, v1) : (ptr, ptr, ptr, i64, i64) -> void
  jmp b4(v5, v5)
b4(v20: i64, v21: i64):
  v22 = icmp.ult v20, v0
  br v22, b5, b6
b5:
  v23 = ptradd v4, v20 * 4
  v24 = load.i32 v23 align 2
  v25 = sext.i64 v24
  v26 = add.i64 v20, v6
  v27 = mul.i64 v25, v26
  v28 = add.i64 v21, v27
  jmp b4(v26, v28)
b6:
  ret v21
)";
    let jam = lu::Budgets {
        peel: 0,
        partial: 32,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 2,
        interleave: 2,
        fin: 0,
    };
    for excl in 0..2usize {
        let src = format(
            "lir ptr 8\nsym @mv fn global noinline\nsym @drive fn global\nfn @mv\n  sig (ptr, ptr, ptr, i64, i64) -> void\n{}b0(v0: ptr, v1: ptr, v2: ptr, v3: i64, v4: i64):\n{}{}",
            if excl == 1 {
                "  ref p2 256 noalias\n"
            } else {
                ""
            },
            body,
            drive,
        );
        let (b, a) = optimized(&src, jam);
        let m = text_of(&a, "mv");
        assert(excl == 1 == (m.contains("mul.v4i32") && m.contains("add.v4i32") && m.contains("store v")), m.as_str());
        let ns: [u64; 5] = [0, 3, 4, 13, 64];
        let ms: [u64; 3] = [0, 1, 9];
        for x in 0..5usize {
            for y in 0..3usize {
                let args: []u64 = [unsafe ns[x], unsafe ms[y]];
                same_as(&b, &a, "drive", args);
            }
        }
    }
}

// A loop that its outer loop's branch enters gets a preheader (LLVM's LoopSimplify), so a nest of
// counted loops peels from the inside out: the 4 x 4 sum over a matrix leaves no comparison.
@test
fn a_counted_nest_peels_through_its_preheaders() {
    let src = M"(lir ptr 8
sym @grid fn global noinline
sym @top fn global
fn @grid
  sig (ptr) -> i64
  ref p0 128
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 4
  v4 = iconst.i64 2
  jmp b1(v1, v1)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v3
  br v7, b2(v1, v6), b4
b2(v8: i64, v9: i64):
  v10 = icmp.ult v8, v3
  br v10, b3, b5
b3:
  v11 = shl.i64 v5, v4
  v12 = add.i64 v11, v8
  v13 = ptradd v0, v12 * 8
  v14 = load.i64 v13 align 3
  v15 = add.i64 v9, v14
  v16 = add.i64 v8, v2
  jmp b2(v16, v15)
b4:
  ret v6
b5:
  v17 = add.i64 v5, v2
  jmp b1(v17, v9)
fn @top
  sig (i64) -> i64
  slot s0 size 128 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 16
  jmp b1(v2)
b1(v5: i64):
  v6 = icmp.ult v5, v4
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 8
  v8 = mul.i64 v5, v0
  store v8, v7 align 3
  v9 = add.i64 v5, v3
  jmp b1(v9)
b3:
  v10 = call.i64 @grid(v1) : (ptr) -> i64
  ret v10
)";
    let (b, a) = optimized(src, PEEL);
    let t = text_of(&a, "grid");
    assert(!t.contains("icmp"), t.as_str());
    let x: []u64 = [3];
    same_outcome(&b, &a, "top", x, 360, false);
}

// A body with a 64-bit product of two values, which no vector unit of the targets multiplies, runs `vector`
// scalar copies of itself, each instruction's copies together; a load of one place its stores keep apart
// from (the exclusive view's elements) is loaded once before them.
@test
fn a_loop_without_vector_lanes_interleaves_scalar_copies() {
    let src = M"(lir ptr 8
sym @f fn global
fn @f
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, ptr) -> i64
  ref p0 0 inner noalias
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 0
  v3 = iconst.i64 11
  v4 = iconst.i64 1
  v5 = load.i64 v0+8 align 3 tbaa 4
  v6 = load.ptr v0 align 3 tbaa 8
  jmp b1(v2, v2)
b1(v7: i64, v8: i64):
  v9 = icmp.ult v7, v5
  br v9, b2, b3
b2:
  v10 = ptradd v6, v7 * 8
  v11 = load.i64 v10 align 3 tbaa 4
  v12 = mul.i64 v11, v11
  store v12, v10 align 3 tbaa 4
  v13 = load.i64 v1 align 3 tbaa 4
  v14 = add.i64 v8, v13
  v15 = add.i64 v7, v4
  jmp b1(v15, v14)
b3:
  ret v8
)";
    let (b, a) = optimized(src, VECTOR);
    let t = text_of(&a, "f");
    // Two copies and the loop for the rest; the place loaded once before the copies, and in the rest.
    assert(count(&t, "mul.i64") == 3 && count(&t, "load.i64 v1 ") == 2 && t.contains("novec"), t.as_str());
    let _ = b;
}

// Scalar copies of a loop that counts down to 0 while it multiplies: each copy reads its own counter (a
// factorial), the copies' products combined after them; a product by a value from before the loop
// through a 32-bit counter (a power) takes twice the copies, the value's fourth power once per iteration
// of the four, squared twice before them; its counter feeds only its step and the exit test, so the copies'
// loop counts its steps left down to 0 (`counter_free`), where the factorial's compares its counter with
// the copies' end. The loop runs the rest.
@test
fn a_product_counting_down_interleaves_scalar_copies() {
    let src = M"(lir ptr 8
sym @fact fn global
sym @pow fn global
fn @fact
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 0
  jmp b1(v0, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.eq v3, v2
  br v5, b3, b2
b2:
  v6 = mul.i64 v4, v3
  v7 = sub.i64 v3, v1
  jmp b1(v7, v6)
b3:
  ret v4
fn @pow
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = iconst.i64 1
  v3 = iconst.i32 0
  v4 = iconst.i32 1
  jmp b1(v1, v2)
b1(v5: i32, v6: i64):
  v7 = icmp.eq v5, v3
  br v7, b3, b2
b2:
  v8 = mul.i64 v6, v0
  v9 = sub.i32 v5, v4
  jmp b1(v9, v8)
b3:
  ret v6
)";
    let (b, a) = optimized(src, VECTOR);
    let tf = text_of(&a, "fact");
    let tp = text_of(&a, "pow");
    assert(count(&tf, "mul.i64") == 4 && tf.contains("novec"), tf.as_str());
    assert(count(&tp, "mul.i64") == 4 && tp.contains("mul.i64 v0, v0") && tp.contains("novec"), tp.as_str());
    assert(!tp.contains("icmp.ugt") && tf.contains("icmp.ugt"), tp.as_str());
    let n0: []u64 = [0];
    let n5: []u64 = [5];
    let n7: []u64 = [7];
    same_outcome(&b, &a, "fact", n0, 1, false);
    same_outcome(&b, &a, "fact", n5, 120, false);
    same_outcome(&b, &a, "fact", n7, 5040, false);
    let p0: []u64 = [3, 0];
    let p5: []u64 = [3, 5];
    let p7: []u64 = [2, 7];
    same_outcome(&b, &a, "pow", p0, 1, false);
    same_outcome(&b, &a, "pow", p5, 243, false);
    same_outcome(&b, &a, "pow", p7, 128, false);
    let p20: []u64 = [3, 20];
    let p17: []u64 = [2, 17];
    same_outcome(&b, &a, "pow", p20, 3486784401, false);
    same_outcome(&b, &a, "pow", p17, 131072, false);
}

// A loop whose counter starts at a constant and shifts right (`x.pow(5)`'s square and multiply) runs a
// count of iterations its evaluation gives: fully unrolled, no loop is left.
@test
fn a_counter_that_shifts_right_unrolls_fully() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @pow5 fn global
fn @pow5
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 5
  v2 = iconst.i32 1
  jmp b1(v1, v2, v0)
b1(v3: i32, v4: i32, v5: i32):
  v6 = and.i32 v3, v2
  v7 = icmp.eq v6, v2
  v8 = mul.i32 v4, v5
  v9 = select.i32 v7, v8, v4
  v10 = lshr.i32 v3, v2
  v11 = mul.i32 v5, v5
  v12 = icmp.ugt v10, v2
  br v12, b1(v10, v9, v11), b2
b2:
  v13 = mul.i32 v9, v11
  ret v13
)",
        PEEL,
    );
    let t = text_of(&a, "pow5");
    assert(!t.contains("br ") && !t.contains("jmp ") && count(&t, "mul.") == 3, t.as_str());
    let xs: [u64; 4] = [0, 1, 3, 7];
    for i in 0..4 {
        let x: []u64 = [xs[i]];
        let want = xs[i] * xs[i] * xs[i] * xs[i] * xs[i];
        same_outcome(&b, &a, "pow5", x, want, false);
    }
}

// A counted loop of 64 iterations, within the peeling budget, that fills two vectors or more vectorizes
// first: its product of an invariant and the counter reads the counter's lanes (the counter in every lane
// plus the lane's iteration). The stores then are vector stores, not 64 scalar ones. The vector iterations
// divide the count, so the vector loop ends with them (no overlapping last one) and peels: 16 stores, no
// branch, and each iteration's counter lanes a constant.
@test
fn a_loop_that_fills_vectors_vectorizes_before_it_peels() {
    let (b, a) = optimized_for(
        M"(lir ptr 8
sym @fill fn global
fn @fill
  sig (ptr, i32) -> void
  ref p0 256 noalias
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 64
  v4 = iconst.i32 1
  jmp b1(v2)
b1(v5: i32):
  v6 = icmp.slt v5, v3
  br v6, b3, b2
b2:
  ret
b3:
  v7 = mul.i32 v1, v5
  v8 = zext.i64 v5
  v9 = ptradd v0, v8 * 4 inbounds
  store v7, v9 align 2
  v10 = add.i32 v5, v4
  jmp b1(v10)
)",
        lu::Budgets {
            peel: 300,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 1,
            interleave: 1,
            fin: 0,
        },
        16,
        0,
    );
    let f = text_of(&a, "fill");
    assert(
        f.contains("mul.v4i32") && count(&f, "store") == 16 && !f.contains("br ") && !f.contains("add.v4i32"),
        f.as_str(),
    );
    let _ = b;
}

// A strip-mined outer loop (`IN_CHUNK` around an early-exit inner loop) whose constant initial chunk
// budget covers the entire bound collapses to the inner loop alone without preemption checks; a bound
// of 2048 exceeds the 2047-tick chunk budget and stays strip-mined.
@test
fn single_trip_strip_mine_outer_loop_collapses() {
    let src = M"(lir ptr 8
sym @__sc_preempt_check fn global
sym @strip32 fn global noinline
sym @strip2048 fn global noinline
fn @strip32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 32
  v3 = iconst.i32 2097152
  v4 = iconst.i64 32
  v5 = iconst.i32 1
  v6 = iconst.i32 21
  v7 = iconst.i64 1
  v8 = iconst.i32 4194304
  jmp b1(v1, v1, v0)
b1(v9: i32, v10: i32, v11: i32):
  v12 = icmp.slt v9, v2
  br v12, b2, b9
b2:
  v13 = sub.i32 v10, v3
  v14 = icmp.eq v13, v1
  br v14, b8, b3
b3:
  v15 = sext.i64 v9
  v16 = sub.i64 v4, v15
  v17 = sub.i32 v10, v8
  v18 = lshr.i32 v17, v6
  v19 = add.i32 v18, v5
  v20 = sext.i64 v19
  v21 = icmp.ugt v16, v20
  v22 = select.i64 v21, v20, v16
  v23 = sub.i64 v22, v7
  v24 = trunc.i32 v23
  v25 = shl.i32 v24, v6
  v26 = sub.i32 v13, v25
  v27 = add.i64 v15, v22
  v28 = trunc.i32 v27
  v29 = icmp.slt v9, v28
  br v29, b4(v11, v9), b1(v9, v26, v11)
b4(v30: i32, v31: i32):
  v32 = icmp.eq v30, v1
  br v32, b10, b5
b5:
  v33 = sub.i32 v30, v5
  v34 = add.i32 v31, v5
  v35 = icmp.slt v34, v28
  br v35, b4(v33, v34), b6
b6:
  jmp b1(v34, v26, v33)
b7(v36: i32):
  ret v36
b8: unlikely
  v37 = call.i32 @__sc_preempt_check() : () -> i32
  jmp b3
b9:
  jmp b7(v11)
b10:
  jmp b7(v30)
fn @strip2048
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 2048
  v3 = iconst.i32 2097152
  v4 = iconst.i64 2048
  v5 = iconst.i32 1
  v6 = iconst.i32 21
  v7 = iconst.i64 1
  v8 = iconst.i32 4194304
  jmp b1(v1, v1, v0)
b1(v9: i32, v10: i32, v11: i32):
  v12 = icmp.slt v9, v2
  br v12, b2, b9
b2:
  v13 = sub.i32 v10, v3
  v14 = icmp.eq v13, v1
  br v14, b8, b3
b3:
  v15 = sext.i64 v9
  v16 = sub.i64 v4, v15
  v17 = sub.i32 v10, v8
  v18 = lshr.i32 v17, v6
  v19 = add.i32 v18, v5
  v20 = sext.i64 v19
  v21 = icmp.ugt v16, v20
  v22 = select.i64 v21, v20, v16
  v23 = sub.i64 v22, v7
  v24 = trunc.i32 v23
  v25 = shl.i32 v24, v6
  v26 = sub.i32 v13, v25
  v27 = add.i64 v15, v22
  v28 = trunc.i32 v27
  v29 = icmp.slt v9, v28
  br v29, b4(v11, v9), b1(v9, v26, v11)
b4(v30: i32, v31: i32):
  v32 = icmp.eq v30, v1
  br v32, b10, b5
b5:
  v33 = sub.i32 v30, v5
  v34 = add.i32 v31, v5
  v35 = icmp.slt v34, v28
  br v35, b4(v33, v34), b6
b6:
  jmp b1(v34, v26, v33)
b7(v36: i32):
  ret v36
b8: unlikely
  v37 = call.i32 @__sc_preempt_check() : () -> i32
  jmp b3
b9:
  jmp b7(v11)
b10:
  jmp b7(v30)
)";
    let fin_only = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 0,
        interleave: 0,
        fin: 512,
    };
    let (b, a) = optimized(src, fin_only);
    let t32 = text_of(&a, "strip32");
    assert(!t32.contains("__sc_preempt_check") && !t32.contains("select.i64"), t32.as_str());
    let t2048 = text_of(&a, "strip2048");
    assert(t2048.contains("__sc_preempt_check"), t2048.as_str());
    for p in [0u64, 1, 10, 31, 32, 50] {
        let args: []u64 = [p];
        same_as(&b, &a, "strip32", args);
    }
    for p in [0u64, 5, 2048, 2050] {
        let args: []u64 = [p];
        same_as(&b, &a, "strip2048", args);
    }
}

// Outer loops (including one whose body starts at an inner loop header), loops without a preheader (from a
// conditional branch or two outside entries), and multi-latch loops all rotate into bottom-tested form
// while staying within the compact header cap.
@test
fn outer_no_preheader_and_multi_latch_loops_rotate() {
    let src = M"(lir ptr 8
sym @nested_direct fn global
sym @nested_body fn global
sym @from_branch fn global
sym @two_entries fn global
sym @multi_latch fn global
sym @tick_and_ovf fn global
sym @outer_cap fn global
sym @outer_call fn global
sym @helper fn global noinline
sym @triple_nested fn global
fn @helper
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = add.i64 v0, v1
  ret v2
fn @nested_direct
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v0
  br v6, b2(v2, v5), b5
b2(v7: i64, v8: i64):
  v9 = icmp.ult v7, v1
  br v9, b3, b4
b3:
  v10 = add.i64 v8, v4
  v11 = add.i64 v10, v7
  v12 = add.i64 v7, v3
  jmp b2(v12, v11)
b4:
  v13 = add.i64 v4, v3
  jmp b1(v13, v8)
b5:
  ret v5
fn @nested_body
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v0
  br v6, b2, b6
b2:
  v7 = add.i64 v5, v3
  jmp b3(v2, v7)
b3(v8: i64, v9: i64):
  v10 = icmp.ult v8, v1
  br v10, b4, b5
b4:
  v11 = add.i64 v9, v8
  v12 = add.i64 v8, v3
  jmp b3(v12, v11)
b5:
  v13 = add.i64 v4, v3
  jmp b1(v13, v9)
b6:
  ret v5
fn @from_branch
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.ne v1, v2
  br v4, b1(v2, v2), b3(v2)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b3(v6)
b2:
  v8 = add.i64 v6, v5
  v9 = add.i64 v5, v3
  jmp b1(v9, v8)
b3(v10: i64):
  ret v10
fn @two_entries
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 2
  v5 = icmp.ne v1, v2
  br v5, b1, b2
b1:
  jmp b3(v2, v3)
b2:
  jmp b3(v3, v4)
b3(v6: i64, v7: i64):
  v8 = icmp.ult v6, v0
  br v8, b4, b5
b4:
  v9 = add.i64 v7, v6
  v10 = add.i64 v6, v3
  jmp b3(v10, v9)
b5:
  ret v7
fn @multi_latch
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 3
  jmp b1(v1, v1)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v0
  br v6, b2, b5
b2:
  v7 = and.i64 v4, v2
  v8 = icmp.eq v7, v1
  br v8, b3, b4
b3:
  v9 = add.i64 v4, v2
  jmp b1(v9, v5)
b4:
  v10 = add.i64 v5, v4
  v11 = add.i64 v10, v3
  v12 = add.i64 v4, v2
  jmp b1(v12, v11)
b5:
  ret v5
fn @tick_and_ovf
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.ne v1, v2
  br v4, b1(v2, v2, v1), b6(v2)
b1(v5: i64, v6: i64, v7: i64):
  v8 = icmp.ult v5, v0
  br v8, b2, b6(v6)
b2:
  v9 = sub.i64 v7, v3
  v10 = icmp.eq v9, v2
  br v10, b3, b4(v9)
b3:
  v11 = add.i64 v9, v1
  jmp b4(v11)
b4(v12: i64):
  v13 = add.i64 v6, v5
  v14, v15 = addo.u.i64 v5, v3
  br v15, b5, b1(v14, v13, v12)
b5:
  panic "overflow"
b6(v16: i64):
  ret v16
fn @outer_cap
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 7
  jmp b1(v2, v2)
b1(v5: i64, v6: i64):
  v7 = add.i64 v5, v3
  v8 = mul.i64 v7, v4
  v9 = xor.i64 v8, v5
  v10 = add.i64 v9, v3
  v11 = sub.i64 v10, v5
  v12 = or.i64 v11, v3
  v13 = add.i64 v12, v8
  v14 = xor.i64 v13, v4
  v15 = icmp.ult v5, v0
  br v15, b2(v2, v6), b5
b2(v16: i64, v17: i64):
  v18 = icmp.ult v16, v1
  br v18, b3, b4
b3:
  v19 = add.i64 v17, v14
  v20 = add.i64 v16, v3
  jmp b2(v20, v19)
b4:
  v21 = add.i64 v5, v3
  jmp b1(v21, v17)
b5:
  ret v6
fn @outer_call
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = call.i64 @helper(v4) : (i64) -> i64
  v7 = icmp.ult v6, v0
  br v7, b2(v2, v5), b5
b2(v8: i64, v9: i64):
  v10 = icmp.ult v8, v1
  br v10, b3, b4
b3:
  v11 = add.i64 v9, v6
  v12 = add.i64 v8, v3
  jmp b2(v12, v11)
b4:
  v13 = add.i64 v4, v3
  jmp b1(v13, v9)
b5:
  ret v5
fn @triple_nested
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2(v3, v6), b7
b2(v8: i64, v9: i64):
  v10 = icmp.ult v8, v1
  br v10, b3(v3, v9), b6
b3(v11: i64, v12: i64):
  v13 = icmp.ult v11, v2
  br v13, b4, b5
b4:
  v14 = add.i64 v12, v5
  v15 = add.i64 v14, v8
  v16 = add.i64 v15, v11
  v17 = add.i64 v11, v4
  jmp b3(v17, v16)
b5:
  v18 = add.i64 v8, v4
  jmp b2(v18, v12)
b6:
  v19 = add.i64 v5, v4
  jmp b1(v19, v9)
b7:
  ret v6
)";
    let (b, a) = optimized(src, ROTATE);
    // Nested loops (direct entry into inner header and body before inner loop): both outer and inner rotate,
    // leaving folded `icmp.ne` entry guards and bottom-tested `icmp.ult` latches with no loop back-edge `jmp`.
    let nd = text_of(&a, "nested_direct");
    assert(count(&nd, "icmp.ne") == 2 && count(&nd, "icmp.ult") == 2 && count(&nd, "jmp ") <= 1, nd.as_str());
    let nb = text_of(&a, "nested_body");
    assert(count(&nb, "icmp.ne") == 3 && count(&nb, "icmp.ult") == 1 && count(&nb, "jmp ") <= 1, nb.as_str());
    // Loops without a preheader (from a conditional branch or two outside entries) rotate to bottom-tested form.
    let fb = text_of(&a, "from_branch");
    assert(count(&fb, "jmp ") == 0 && count(&fb, "icmp.ult") == 1, fb.as_str());
    let te = text_of(&a, "two_entries");
    assert(count(&te, "icmp.ult") == 2 && !te.contains("jmp b3"), te.as_str());
    // Multi-latch loop rotates: initial `0 < v0` folds to `icmp.ne v0, 0` before the loop.
    let ml = text_of(&a, "multi_latch");
    assert(count(&ml, "icmp.ne v0") == 1 && count(&ml, "icmp.ult") == 1, ml.as_str());
    // Loop without preheader whose body holds a tick check and checked-add latch rotates.
    let to = text_of(&a, "tick_and_ovf");
    assert(count(&to, "icmp.ne v0") == 1 && count(&to, "icmp.ult") == 1, to.as_str());
    // Outer loop with 9-instruction header or a call in the header stays unrotated (inner loop still rotates).
    let oc = text_of(&a, "outer_cap");
    assert(count(&oc, "mul.i64") == 1 && count(&oc, "xor.i64") == 2, oc.as_str());
    let ocl = text_of(&a, "outer_call");
    assert(count(&ocl, "call.i64 @helper") == 1, ocl.as_str());
    // Three-level nested loop rotates every level cleanly.
    let tn = text_of(&a, "triple_nested");
    assert(count(&tn, "icmp.ne") == 3 && count(&tn, "icmp.ult") == 3 && count(&tn, "jmp ") <= 2, tn.as_str());
    for pair in [(0u64, 0u64), (0, 3), (3, 0), (1, 1), (4, 5)] {
        let args: []u64 = [pair.0, pair.1];
        same_as(&b, &a, "nested_direct", args);
        same_as(&b, &a, "nested_body", args);
        same_as(&b, &a, "from_branch", args);
        same_as(&b, &a, "two_entries", args);
        same_as(&b, &a, "outer_cap", args);
        same_as(&b, &a, "outer_call", args);
    }
    for n in [0u64, 1, 2, 5, 10] {
        let a1: []u64 = [n];
        same_as(&b, &a, "multi_latch", a1);
        let a2: []u64 = [n, 3];
        same_as(&b, &a, "tick_and_ovf", a2);
    }
    let a0: []u64 = [4, 0];
    same_as(&b, &a, "tick_and_ovf", a0);
    for t in [(0u64, 2u64, 3u64), (2, 0, 3), (2, 3, 0), (3, 4, 2)] {
        let args: []u64 = [t.0, t.1, t.2];
        same_as(&b, &a, "triple_nested", args);
    }
}

// Nested rotation closes loop values read past an outer exit (including an inner loop that breaks directly
// out of the outer loop) without out-of-bounds dominator lookups on landing blocks, and caps multi-latch
// headers at 4 instructions without calls.
@test
fn nested_loop_rotation_preserves_exit_values_and_caps() {
    let src = M"(lir ptr 8
sym @inner_break_outer fn global
sym @multi_latch_cap fn global
fn @inner_break_outer
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2(v3, v6), b7
b2(v8: i64, v9: i64):
  v10 = icmp.ult v8, v1
  br v10, b3, b5
b3:
  v11 = add.i64 v5, v8
  v12 = icmp.eq v11, v2
  br v12, b6, b4
b4:
  v13 = add.i64 v9, v8
  v14 = add.i64 v8, v4
  jmp b2(v14, v13)
b5:
  v15 = add.i64 v5, v4
  jmp b1(v15, v9)
b6:
  v16 = add.i64 v9, v5
  v17 = add.i64 v16, v8
  ret v17
b7:
  ret v6
fn @multi_latch_cap
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 5
  jmp b1(v1, v1)
b1(v4: i64, v5: i64):
  v6 = add.i64 v4, v2
  v7 = mul.i64 v6, v3
  v8 = xor.i64 v7, v4
  v9 = add.i64 v8, v2
  v10 = sub.i64 v9, v4
  v11 = or.i64 v10, v2
  v12 = add.i64 v11, v7
  v13 = xor.i64 v12, v3
  v14 = icmp.ult v4, v0
  br v14, b2, b5
b2:
  v15 = and.i64 v4, v2
  v16 = icmp.eq v15, v1
  br v16, b3, b4
b3:
  v17 = add.i64 v4, v2
  jmp b1(v17, v5)
b4:
  v18 = add.i64 v5, v13
  v19 = add.i64 v4, v2
  jmp b1(v19, v18)
b5:
  ret v5
)";
    let (b, a) = optimized(src, ROTATE);
    let ibo = text_of(&a, "inner_break_outer");
    assert(count(&ibo, "icmp.ult") == 2 && count(&ibo, "icmp.ne") == 2, ibo.as_str());
    // Multi-latch loop with a 9-instruction header stays unrotated (mul/xor not duplicated).
    let mlc = text_of(&a, "multi_latch_cap");
    assert(count(&mlc, "mul.i64") == 1 && count(&mlc, "xor.i64") == 2, mlc.as_str());
    for t in [(0u64, 3u64, 1u64), (3, 0, 1), (4, 4, 2), (4, 4, 99), (5, 3, 5)] {
        let args: []u64 = [t.0, t.1, t.2];
        same_as(&b, &a, "inner_break_outer", args);
    }
    for n in [0u64, 1, 2, 7] {
        let args: []u64 = [n];
        same_as(&b, &a, "multi_latch_cap", args);
    }
}

// Rotating an outer loop moves reads of an inner loop's value from an outside exit block onto an exit edge
// inside the outer loop; rotating that inner loop in the same pass must still close those moved reads.
@test
fn outer_close_then_inner_rotate_preserves_inner_param() {
    let src = M"(lir ptr 8
sym @outer_inner_exit fn global
fn @outer_inner_exit
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2)
b1(v4: i64):
  v5 = icmp.ult v4, v0
  br v5, b2, b7
b2:
  jmp b3(v2, v2)
b3(v6: i64, v7: i64):
  v8 = icmp.ult v6, v1
  br v8, b4, b5
b4:
  v9 = add.i64 v6, v3
  v10 = add.i64 v7, v9
  jmp b3(v9, v10)
b5:
  v11 = icmp.eq v4, v3
  br v11, b8, b6
b6:
  v12 = add.i64 v4, v3
  jmp b1(v12)
b7:
  ret v2
b8:
  ret v7
)";
    let (b, a) = optimized(src, ROTATE);
    let t = text_of(&a, "outer_inner_exit");
    assert(count(&t, "icmp.ult") == 2 && count(&t, "icmp.ne") == 2, t.as_str());
    for p in [(0u64, 3u64), (1, 4), (2, 0), (2, 1), (2, 5), (4, 3)] {
        let args: []u64 = [p.0, p.1];
        same_as(&b, &a, "outer_inner_exit", args);
    }
}

// Conditional subtraction reductions (`if cond { acc -= x }`) vectorize (`cond_red`), and integer product
// reductions (`prod *= x`) split into independent accumulators under partial unrolling (`reduction`).
@test
fn conditional_sub_reduction_and_mul_unroll_split() {
    let src = M"(lir ptr 8
sym @csub fn global
sym @mul_red fn global
sym @drive fn global
fn @csub
  sig (ptr, i64, i32) -> i32
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  jmp b1(v3, v2)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v1
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = icmp.sgt v10, v5
  v12 = sub.i32 v7, v10
  v13 = select.i32 v11, v12, v7
  v14 = add.i64 v6, v4
  jmp b1(v14, v13)
b3:
  ret v7
fn @mul_red
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v3)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v4 * 8
  v8 = load.i64 v7 align 3
  v9 = mul.i64 v5, v8
  v10 = add.i64 v4, v3
  jmp b1(v10, v9)
b3:
  ret v5
fn @drive
  sig (i64) -> i64
  slot s0 size 80 align 4
  slot s1 size 160 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 20
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v5
  br v7, b2, b3
b2:
  v8 = trunc.i32 v6
  v9 = iconst.i32 7
  v10 = sub.i32 v8, v9
  v11 = ptradd v1, v6 * 4
  store v10, v11 align 2
  v12 = iconst.i64 3
  v13 = add.i64 v6, v12
  v14 = ptradd v2, v6 * 8
  store v13, v14 align 3
  v15 = add.i64 v6, v4
  jmp b1(v15)
b3:
  v16 = iconst.i32 1000
  v17 = call.i32 @csub(v1, v0, v16) : (ptr, i64, i32) -> i32
  v18 = call.i64 @mul_red(v2, v0) : (ptr, i64) -> i64
  v19 = sext.i64 v17
  v20 = xor.i64 v18, v19
  ret v20
)";
    let (b, a) = optimized(src, VECTOR);
    let tc = text_of(&a, "csub");
    assert(tc.contains("sub.v4i32") && tc.contains("reduce_add"), tc.as_str());
    let (bp, ap) = optimized(src, PARTIAL);
    let tm = text_of(&ap, "mul_red");
    // 4-way unroll with 4 independent accumulators + 3 combine multiplies + 1 remainder multiply = 8.
    assert(count(&tm, "mul.i64") >= 7, tm.as_str());
    for n in [0u64, 1, 3, 4, 7, 15, 20] {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
        same_as(&bp, &ap, "drive", args);
    }
}

// Gap 2: counted loops whose only early exits are cold trap blocks (e.g. checked arithmetic overflow
// traps) are unrolled by `unroll_chain` while preserving exact trap and value semantics.
@test
fn unroll_counted_loop_with_cold_trap_exit() {
    let src = M"(lir ptr 8
sym @trap fn global ext
sym @sum_checked fn global
sym @drive fn global
fn @sum_checked
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 0
  jmp b1(v2, v4)
b1(v5: i64, v6: i32):
  v7 = icmp.ult v5, v1
  br v7, b2, b5(v6)
b2:
  v8 = ptradd v0, v5 * 4
  v9 = load.i32 v8 align 2
  v10, v11 = addo.u.i32 v6, v9
  br v11, b4, b3
b3:
  v12 = add.i64 v5, v3
  jmp b1(v12, v10)
b4: cold
  call @trap() : () -> void
  unreachable
b5(v13: i32):
  ret v13
fn @drive
  sig (i64) -> i32
  slot s0 size 256 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 64
  jmp b1(v2)
b1(v5: i64):
  v6 = icmp.ult v5, v4
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 4
  v8 = trunc.i32 v5
  store v8, v7 align 2
  v9 = add.i64 v5, v3
  jmp b1(v9)
b3:
  v10 = call.i32 @sum_checked(v1, v0) : (ptr, i64) -> i32
  ret v10
)";
    let (b, a) = optimized_with(src, PARTIAL, 16, VOPS_ALL, 4, false);
    let tf = text_of(&a, "sum_checked");
    // Unrolling duplicates the body so more than one `addo.u.i32` appears in the unrolled loop.
    assert(count(&tf, "addo.u.i32") >= 2, tf.as_str());
    for n in [0u64, 1, 3, 4, 7, 16, 33, 64] {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// Regression: `trap_chain` must not unroll when a cold trap block directly reads a value defined inside the
// loop (jumping from the unrolled copies to that shared trap block would break SSA dominance).
@test
fn unroll_trap_chain_rejects_loop_defined_cold_exit_use() {
    let src = M"(lir ptr 8
sym @trap_with fn global ext
sym @sum_checked_val fn global
sym @drive fn global
fn @sum_checked_val
  sig (ptr, i64) -> i32
  slot s0 size 4 align 2
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 0
  v5 = slotaddr s0
  jmp b1(v2, v4)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v1
  br v8, b2, b5(v7)
b2:
  v9 = ptradd v0, v6 * 4
  v10 = load.i32 v9 align 2
  v11, v12 = addo.u.i32 v7, v10
  br v12, b4, b3
b3:
  v13 = add.i64 v6, v3
  jmp b1(v13, v11)
b4: cold
  store v10, v5 align 2
  call @trap_with(v5) : (ptr) -> void
  unreachable
b5(v14: i32):
  ret v14
fn @drive
  sig (i64) -> i32
  slot s0 size 256 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 64
  jmp b1(v2)
b1(v5: i64):
  v6 = icmp.ult v5, v4
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 4
  v8 = trunc.i32 v5
  store v8, v7 align 2
  v9 = add.i64 v5, v3
  jmp b1(v9)
b3:
  v10 = call.i32 @sum_checked_val(v1, v0) : (ptr, i64) -> i32
  ret v10
)";
    let (b, a) = optimized_with(src, PARTIAL, 16, VOPS_ALL, 4, false);
    let tf = text_of(&a, "sum_checked_val");
    assert(count(&tf, "addo.u.i32") == 1, tf.as_str());
    for n in [0u64, 1, 4, 17, 64] {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// Local non-escaping stack slot element `a[i]` updated in an inner loop with a cold overflow trap is
// promoted to a loop-carried register while preserving exact results and overflow panics.
@test
fn gap3_promote_local_slot_across_cold_trap() {
    let src = M"(lir ptr 8
sym @acc_slot fn global
fn @acc_slot
  sig (i64, i32) -> i32
  slot s0 size 32 align 2
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 8
  v6 = iconst.i32 0
  v7 = ptradd v2, v0 * 4
  store v6, v7 align 2
  jmp b1(v3)
b1(v8: i64):
  v9 = icmp.ult v8, v5
  br v9, b2, b5
b2:
  v10 = load.i32 v7 align 2
  v11, v12 = addo.u.i32 v10, v1
  br v12, b4, b3
b3:
  store v11, v7 align 2
  v13 = add.i64 v8, v4
  jmp b1(v13)
b4: cold
  panic "overflow"
b5:
  v14 = load.i32 v7 align 2
  ret v14
)";
    let (b, a) = optimized(src, FIN_ONLY);
    let tf = text_of(&a, "acc_slot");
    assert(count(&tf, "load.i32") == 0, tf.as_str());
    let a1: []u64 = [3, 5];
    same_outcome(&b, &a, "acc_slot", a1, 40, false);
    let a2: []u64 = [2, 0x40000000];
    same_outcome(&b, &a, "acc_slot", a2, 0, true);
}

// A small constant-trip outer loop whose counter seeds an inner loop's start peels so each
// resulting inner loop gets a constant trip count and fully unrolls into straight-line code.
@test
fn triangular_nested_loops_peel_and_unroll() {
    let src = M"(lir ptr 8
sym @tri fn global
fn @tri
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 5
  jmp b1(v1, v0)
b1(v4: i64, v5: i64):
  v6 = icmp.slt v4, v3
  br v6, b2, b6
b2:
  v7 = add.i64 v4, v2
  jmp b3(v7, v5)
b3(v8: i64, v9: i64):
  v10 = icmp.slt v8, v3
  br v10, b4, b5
b4:
  v11 = add.i64 v4, v2
  v12 = add.i64 v8, v2
  v13 = mul.i64 v11, v12
  v14 = add.i64 v9, v13
  v15 = add.i64 v8, v2
  jmp b3(v15, v14)
b5:
  v16 = add.i64 v4, v2
  jmp b1(v16, v9)
b6:
  ret v5
)";
    let (b, a) = optimized(src, PEEL);
    let t = text_of(&a, "tri");
    assert(!t.contains("br ") && !t.contains("jmp "), t.as_str());
    // Sum over 0 <= i < j < 5 of (i + 1) * (j + 1) = 85.
    for x in [0u64, 7, 100] {
        let args: []u64 = [x];
        same_outcome(&b, &a, "tri", args, x + 85, false);
    }
}

// Outer-loop FP reduction jam (`jam_factor`) widens to 2x target vector width (`2*v4f32` on 16B,
// `2*v8f32` on 32B) and post-SLP partial unroll (`unroll_slp`) unrolls the inner loop 4x, packing
// scalar tap loads into vector loads on post-increment NEON targets.
@test
fn fir_outer_jam_and_post_slp_unroll() {
    let src = M"(lir ptr 8
sym @fir fn global noinline
sym @drive fn global
fn @fir
  sig (ptr, ptr, ptr, i64, i64) -> void
  ref p0 4 readonly
  ref p1 4 readonly
  ref p2 4 noalias
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64, v4: i64):
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = fconst.f32 0x0
  jmp b1(v5)
b1(v8: i64):
  v9 = icmp.ult v8, v3
  br v9, b2(v5, v7), b5
b2(v10: i64, v11: f32):
  v12 = icmp.ult v10, v4
  br v12, b3, b4
b3:
  v13 = add.i64 v8, v10
  v14 = ptradd v0, v13 * 4
  v15 = load.f32 v14 align 2
  v16 = ptradd v1, v10 * 4
  v17 = load.f32 v16 align 2
  v18 = fmul.f32 v15, v17
  v19 = fadd.f32 v11, v18
  v20 = add.i64 v10, v6
  jmp b2(v20, v19)
b4:
  v21 = ptradd v2, v8 * 4
  store v11, v21 align 2
  v22 = add.i64 v8, v6
  jmp b1(v22)
b5:
  ret
fn @drive
  sig (i64, i64) -> i32
  slot s0 size 256 align 2
  slot s1 size 128 align 2
  slot s2 size 128 align 2
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 64
  v8 = iconst.i64 32
  v9 = fconst.f32 0x3e000000
  v10 = fconst.f32 0x3d800000
  jmp b1(v5)
b1(v11: i64):
  v12 = icmp.ult v11, v7
  br v12, b2, b3(v5)
b2:
  v13 = sitofp.f32 v11
  v14 = fmul.f32 v13, v9
  v15 = ptradd v2, v11 * 4
  store v14, v15 align 2
  v16 = add.i64 v11, v6
  jmp b1(v16)
b3(v17: i64):
  v18 = icmp.ult v17, v8
  br v18, b4, b5
b4:
  v19 = sitofp.f32 v17
  v20 = fmul.f32 v19, v10
  v21 = ptradd v3, v17 * 4
  store v20, v21 align 2
  v22 = add.i64 v17, v6
  jmp b3(v22)
b5:
  call @fir(v2, v3, v4, v0, v1) : (ptr, ptr, ptr, i64, i64) -> void
  v23 = iconst.i32 0
  jmp b6(v5, v23)
b6(v24: i64, v25: i32):
  v26 = icmp.ult v24, v0
  br v26, b7, b8
b7:
  v27 = ptradd v4, v24 * 4
  v28 = load.f32 v27 align 2
  v29 = bitcast.i32 v28
  v30 = xor.i32 v25, v29
  v31 = add.i64 v24, v6
  jmp b6(v31, v30)
b8:
  ret v25
)";
    let mut err = String::new();
    let before = lparse::parse(src, &mut err).unwrap();
    let none = Vector::<bool>::new();
    let full = lu::Budgets {
        peel: 128,
        partial: 64,
        version: 64,
        version_checks: 8,
        unswitch: 32,
        rotate: 48,
        vector: 2,
        interleave: 2,
        fin: 64,
    };
    // 16B ARM64-like target: 8-output jam (`2*v4f32`), 4x inner unroll, packed `load.v4f32` + `vextract`.
    let mut a16 = lparse::parse(src, &mut err).unwrap();
    a16.cpu.vector = 16;
    a16.vops = VOPS_ALL;
    a16.postinc = true;
    lrun::optimize(&mut a16, &none, lopt::Config { inline: il::SPEED, loops: full });
    let mut v = verify::Verifier::new();
    for i in 0..a16.syms.len() {
        let s = a16.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(&a16, a16.spell(s.name), &a16.bodies[s.def as usize]), v.err.as_str());
        }
    }
    let t16 = text_of(&a16, "fir");
    assert(t16.contains("vextract.3.f32") && count(&t16, "fmul.v4f32") >= 8, t16.as_str());
    // 32B AVX2-like target: 16-output jam (`2*v8f32`), 4x inner unroll keeping scalar tap loads.
    let mut a32 = lparse::parse(src, &mut err).unwrap();
    a32.cpu.vector = 32;
    a32.vops = VOPS_ALL;
    a32.postinc = false;
    lrun::optimize(&mut a32, &none, lopt::Config { inline: il::SPEED, loops: full });
    for i in 0..a32.syms.len() {
        let s = a32.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(&a32, a32.spell(s.name), &a32.bodies[s.def as usize]), v.err.as_str());
        }
    }
    let t32 = text_of(&a32, "fir");
    assert(count(&t32, "fmul.v8f32") >= 8, t32.as_str());
    for pair in [(0u64, 0u64), (1, 1), (7, 3), (8, 4), (9, 5), (16, 16), (17, 17)] {
        let args: []u64 = [pair.0, pair.1];
        same_as(&before, &a16, "drive", args);
        same_as(&before, &a32, "drive", args);
    }
}

// A pre-tested 3-iteration `f64` loop (`trip = 4`, `last = 1`, `vlanes = 2`) has only 3 body
// iterations (`n - last = 3 < 2 * vlanes`), so it must peel completely instead of vectorizing with VF=2.
@test
fn pre_tested_three_trip_f64_peels_not_vectorizes() {
    let src = M"(lir ptr 8
sym @add3 fn global noinline
sym @drive fn global
fn @add3
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 3
  v5 = iconst.i64 1
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v4
  br v7, b2, b3
b2:
  v8 = ptradd v0, v6 * 8
  v9 = load.f64 v8 align 3
  v10 = ptradd v1, v6 * 8
  v11 = load.f64 v10 align 3
  v12 = fadd.f64 v9, v11
  v13 = ptradd v2, v6 * 8
  store v12, v13 align 3
  v14 = add.i64 v6, v5
  jmp b1(v14)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 24 align 3
  slot s1 size 24 align 3
  slot s2 size 24 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = sitofp.f64 v0
  v5 = fconst.f64 0x3ff0000000000000
  v6 = fadd.f64 v4, v5
  v7 = fadd.f64 v6, v5
  store v4, v1 align 3
  store v6, v1+8 align 3
  store v7, v1+16 align 3
  store v5, v2 align 3
  store v4, v2+8 align 3
  store v6, v2+16 align 3
  call @add3(v1, v2, v3) : (ptr, ptr, ptr) -> void
  v8 = load.f64 v3 align 3
  v9 = load.f64 v3+8 align 3
  v10 = load.f64 v3+16 align 3
  v11 = fadd.f64 v8, v9
  v12 = fadd.f64 v11, v10
  v13 = fptosi.i64 v12
  ret v13
)";
    let bu = lu::Budgets {
        peel: 200,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 4,
        interleave: 4,
        fin: 0,
    };
    let (before, after) = optimized_with(src, bu, 16, VOPS_ALL, 4, false);
    let t = text_of(&after, "add3");
    assert(!t.contains("br ") && !t.contains("v2f64"), t.as_str());
    let args: []u64 = [5];
    same_as(&before, &after, "drive", args);
}

// Peeling refuses to duplicate warm `call` loops when `n > 1`, and `peel_small_outer` refuses to
// peel an outer loop over a multi-exit inner loop (such as insertion sort).
@test
fn peeling_skips_warm_calls_and_multi_exit_inner_loops() {
    // 1. Counted loop containing a warm `noinline` call stays a single loop.
    let call_src = M"(lir ptr 8
sym @sink fn global noinline
sym @loop_calls fn global
fn @sink
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = add.i64 v0, v1
  ret v2
fn @loop_calls
  sig () -> i64
b0:
  v0 = iconst.i64 0
  v1 = iconst.i64 1
  v2 = iconst.i64 6
  jmp b1(v0, v0)
b1(v3: i64, v4: i64):
  v5 = icmp.ult v3, v2
  br v5, b2, b3
b2:
  v6 = call.i64 @sink(v3) : (i64) -> i64
  v7 = add.i64 v4, v6
  v8 = add.i64 v3, v1
  jmp b1(v8, v7)
b3:
  ret v4
)";
    let (cb, ca) = optimized(call_src, PEEL);
    let ct = text_of(&ca, "loop_calls");
    assert_eq(count(&ct, "call.i64 @sink"), 1u32);
    assert(ct.contains("icmp"), ct.as_str());
    let no_args: []u64 = [];
    same_outcome(&cb, &ca, "loop_calls", no_args, 21, false);

    // 2. Outer counted loop `1..6` around a multi-exit insertion-sort inner loop does not peel.
    let sort_src = M"(lir ptr 8
sym @isort6 fn global
sym @drive_isort fn global
fn @isort6
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i64 1
  v2 = iconst.i64 6
  v3 = iconst.i64 0
  jmp b1(v1)
b1(v4: i64):
  v5 = icmp.ult v4, v2
  br v5, b2, b7
b2:
  v6 = ptradd v0, v4 * 8
  v7 = load.i64 v6 align 3
  jmp b3(v4)
b3(v8: i64):
  v9 = icmp.ugt v8, v3
  br v9, b4, b6
b4:
  v10 = sub.i64 v8, v1
  v11 = ptradd v0, v10 * 8
  v12 = load.i64 v11 align 3
  v13 = icmp.sgt v12, v7
  br v13, b5, b6
b5:
  v14 = ptradd v0, v8 * 8
  store v12, v14 align 3
  jmp b3(v10)
b6:
  v15 = ptradd v0, v8 * 8
  store v7, v15 align 3
  v16 = add.i64 v4, v1
  jmp b1(v16)
b7:
  ret
fn @drive_isort
  sig () -> i64
  slot s0 size 48 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 42
  v2 = iconst.i64 7
  v3 = iconst.i64 19
  v4 = iconst.i64 3
  v5 = iconst.i64 25
  v6 = iconst.i64 11
  store v1, v0 align 3
  store v2, v0+8 align 3
  store v3, v0+16 align 3
  store v4, v0+24 align 3
  store v5, v0+32 align 3
  store v6, v0+40 align 3
  call @isort6(v0) : (ptr) -> void
  v7 = load.i64 v0 align 3
  v8 = load.i64 v0+40 align 3
  v9 = add.i64 v7, v8
  ret v9
)";
    let (sb, sa) = optimized(sort_src, PEEL);
    let st = text_of(&sa, "isort6");
    assert(count(&st, "icmp.sgt") <= 2, st.as_str());
    same_outcome(&sb, &sa, "drive_isort", no_args, 45, false);
}

// Tiny warm-call loops (`n <= 4`) peel when each iteration specializes a read-only constant-indexed
// load, while larger warm-call loops (`n > 4`) stay rolled so call code does not bloat.
@test
fn warm_call_tiny_peel_only_when_specializing() {
    let no_args: []u64 = [];
    let src = M"(lir ptr 8
sym @consume fn global noinline
sym @tiny_peel fn global
sym @six_stay_rolled fn global
fn @consume
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = add.i64 v0, v1
  ret v2
fn @tiny_peel
  sig () -> i64
  slot s0 size 16 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 10
  v2 = iconst.i64 20
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 2
  store v1, v0 align 3
  store v2, v0+8 align 3
  jmp b1(v3, v3)
b1(v6: i64, v7: i64):
  v8 = ptradd v0, v6 * 8
  v9 = load.i64 v8 align 3
  v10 = call.i64 @consume(v9) : (i64) -> i64
  v11 = add.i64 v7, v10
  v12 = add.i64 v6, v4
  v13 = icmp.ult v12, v5
  br v13, b1(v12, v11), b2(v11)
b2(v14: i64):
  ret v14
fn @six_stay_rolled
  sig () -> i64
  slot s0 size 48 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 1
  v2 = iconst.i64 0
  v3 = iconst.i64 6
  store v1, v0 align 3
  store v1, v0+8 align 3
  store v1, v0+16 align 3
  store v1, v0+24 align 3
  store v1, v0+32 align 3
  store v1, v0+40 align 3
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = ptradd v0, v4 * 8
  v7 = load.i64 v6 align 3
  v8 = call.i64 @consume(v7) : (i64) -> i64
  v9 = add.i64 v5, v8
  v10 = add.i64 v4, v1
  v11 = icmp.ult v10, v3
  br v11, b1(v10, v9), b2(v9)
b2(v12: i64):
  ret v12
)";
    let (b, a) = optimized(src, PEEL);
    let tt = text_of(&a, "tiny_peel");
    assert(!tt.contains("br "), tt.as_str());
    same_outcome(&b, &a, "tiny_peel", no_args, 32, false);
    let st = text_of(&a, "six_stay_rolled");
    assert(st.contains("br "), st.as_str());
    same_outcome(&b, &a, "six_stay_rolled", no_args, 12, false);
}
