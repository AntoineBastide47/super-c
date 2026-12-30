// LIR optimizer tests for CFG simplification, threading, and switches.
import tests::codegen::lir_opt_test::helpers as *;
import lir::ir as *;
import lir::parse as lparse;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;
import tests::codegen::lir_harness as lh;

// Two exit tests become one (`merge_exits`): the second's copy reads the values the walk gave its operands
// before it (the slot's load is the stored `n`), not the instructions they replaced: the store a later one
// overwrote goes, and the load would read the later value.
@test
fn merged_exit_tests_read_the_forwarded_values() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sink fn global noinline
sym @g fn global noinline
sym @drive fn global
fn @sink
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  store v3, v0 align 3
  ret
fn @g
  sig (i64, i64, i64) -> i32
  slot s0 size 8 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  store v2, v3 align 3
  v4 = load.i64 v3 align 3
  v5 = iconst.i64 7
  store v5, v3 align 3
  call @sink(v3) : (ptr) -> void
  v6 = icmp.ugt v0, v1
  br v6, b2, b1
b1:
  v7 = icmp.ugt v1, v4
  br v7, b2, b3
b2:
  v8 = iconst.i32 1
  ret v8
b3:
  v9 = iconst.i32 0
  ret v9
fn @drive
  sig () -> i32
b0:
  v0 = iconst.i64 1
  v1 = iconst.i64 8
  v2 = iconst.i64 10
  v3 = call.i32 @g(v0, v1, v2) : (i64, i64, i64) -> i32
  ret v3
)",
    );
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 0);
}

// A jump to a block that only returns returns itself: the value the edge passes (`arms`, whose calls then
// end their blocks), a value from before the block (`outer`), nothing (`none`).
@test
fn jumps_to_returns_return() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @arms fn global
sym @outer fn global
sym @none fn global
sym @g fn global noinline
fn @g
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 3
  v2 = mul.i32 v0, v1
  ret v2
fn @arms
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  switch v0 [0 -> b1, 1 -> b2] else b3(v1)
b1:
  v2 = call.i32 @g(v1) : (i32) -> i32
  jmp b3(v2)
b2:
  v3 = iconst.i32 5
  v4 = add.i32 v1, v3
  v5 = call.i32 @g(v4) : (i32) -> i32
  jmp b3(v5)
b3(v6: i32):
  ret v6
fn @outer
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v0, v2
  v4 = mul.i32 v1, v1
  br v3, b1, b2
b1:
  v5 = call.i32 @g(v0) : (i32) -> i32
  v6 = icmp.eq v5, v2
  br v6, b2, b3
b2:
  ret v4
b3:
  ret v5
fn @none
  sig (i32) -> void
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  v3 = call.i32 @g(v0) : (i32) -> i32
  jmp b2
b2:
  ret
)",
    );
    let s = text_of(&a, "arms");
    assert(!s.contains("jmp"), s.as_str());
    let x: []u64 = [0, 4];
    same_result(&b, &a, "arms", x, 12);
    let y: []u64 = [1, 4];
    same_result(&b, &a, "arms", y, 27);
    let z: []u64 = [7, 4];
    same_result(&b, &a, "arms", z, 4);
    let o: []u64 = [0, 6];
    same_result(&b, &a, "outer", o, 36);
    let q: []u64 = [2, 6];
    same_result(&b, &a, "outer", q, 36);
    let n = text_of(&a, "none");
    assert(!n.contains("jmp"), n.as_str());
}

// `a && b && c` of comparisons: the inner `&&` becomes an `and`, then the outer branch's sides both
// return (the false side the first comparison, which is false there), so it returns an `and` too.
@test
fn a_chain_of_ands_returns_one_value() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i32, i32, i32) -> i8
b0(v0: i32, v1: i32, v2: i32):
  v3 = iconst.i32 3
  v4 = iconst.i32 9
  v5 = iconst.i32 0
  v6 = icmp.eq v0, v3
  br v6, b1, b2(v6)
b1:
  v7 = icmp.ult v1, v4
  jmp b2(v7)
b2(v8: i8):
  br v8, b3, b4(v8)
b3:
  v9 = icmp.ne v2, v5
  jmp b4(v9)
b4(v10: i8):
  ret v10
)",
    );
    let t = text_of(&a, "f");
    assert(!t.contains("br ") && count_of(&t, "and.i8") == 2, t.as_str());
    let x: []u64 = [3, 4, 1];
    same_result(&b, &a, "f", x, 1);
    let y: []u64 = [3, 9, 1];
    same_result(&b, &a, "f", y, 0);
    let z: []u64 = [2, 4, 1];
    same_result(&b, &a, "f", z, 0);
}

@test
fn return_diamonds_are_selects() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @max fn global
sym @abs fn global
sym @clamp fn global
sym @call fn global
sym @g fn global noinline
fn @g
  sig (i32) -> i32
b0(v0: i32):
  ret v0
fn @max
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = icmp.sgt v0, v1
  br v2, b2, b1
b1:
  ret v1
b2:
  ret v0
fn @abs
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.slt v0, v1
  br v2, b2, b1
b1:
  ret v0
b2:
  v3 = sub.i32 v1, v0
  ret v3
fn @clamp
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = icmp.slt v0, v1
  br v3, b4, b1
b1:
  v4 = icmp.sgt v0, v2
  br v4, b3, b2
b2:
  ret v0
b3:
  ret v2
b4:
  ret v1
fn @call
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.slt v0, v1
  br v2, b2, b1
b1:
  ret v0
b2:
  v3 = call.i32 @g(v0) : (i32) -> i32
  ret v3
)",
    );
    let names: []str = ["max", "abs", "clamp"];
    for k in 0..names.len() {
        let s = text_of(&a, names[k]);
        assert(!s.contains("br ") && s.contains("select"), s.as_str());
    }
    let c = text_of(&a, "call");
    assert(c.contains("br "), c.as_str());
    let x: []u64 = [5, 0xFFFFFFFD];
    same_result(&b, &a, "max", x, 5);
    let y: []u64 = [0xFFFFFFF9];
    same_result(&b, &a, "abs", y, 7);
    let z: []u64 = [50, 10, 20];
    same_result(&b, &a, "clamp", z, 20);
    let w: []u64 = [0xFFFFFFFF, 10, 20];
    same_result(&b, &a, "clamp", w, 10);
    let v: []u64 = [15, 10, 20];
    same_result(&b, &a, "clamp", v, 15);
}

// A branch on a condition a dominating branch decided jumps: the edge into its block fixed the value (the
// one branch left may become a select of the two returns).
@test
fn a_branch_a_dominating_branch_decided_jumps() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @k fn global
fn @k
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  br v2, b3, b4
b3:
  ret v1
b4:
  v3 = add.i64 v0, v1
  ret v3
)",
    );
    let t = text_of(&a, "k");
    let first = t.as_str().find("br ");
    assert(
        (first < 0 || t.as_str().slice(first as usize + 3, t.len()).find("br ") < 0) && !t.contains("ret v1"),
        t.as_str(),
    );
    let lo: []u64 = [1, 3];
    same_result(&b, &a, "k", lo, 1);
    let hi: []u64 = [5, 3];
    same_result(&b, &a, "k", hi, 8);
}

// Jump threading: a `&&` of comparisons stays a diamond, which becomes an `and` and a select (threading its
// sides apart would leave branches); an `Option` tag a side fixes skips its test (a small join of pure
// instructions its switch alone reads), while the side whose target reads the join's values keeps it.
@test
fn an_edge_that_decides_a_join_passes_it() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @both fn global
sym @tag fn global
fn @both
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ne v0, v2
  br v3, b1, b2(v3)
b1:
  v4 = icmp.ne v1, v2
  jmp b2(v4)
b2(v5: i8):
  br v5, b3, b4
b3:
  ret v0
b4:
  ret v1
fn @tag
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 10
  v2 = iconst.i8 0
  v3 = iconst.i8 1
  v4 = icmp.ult v0, v1
  br v4, b1, b2
b1:
  v5 = add.i64 v0, v1
  jmp b3(v3, v5)
b2:
  jmp b3(v2, v0)
b3(v6: i8, v7: i64):
  v8 = zext.i32 v6
  switch v8 [0 -> b4] else b5
b4:
  ret v1
b5:
  ret v7
)",
    );
    let t = text_of(&a, "both");
    assert(!t.contains(": i8)") && count_of(&t, "br ") == 0 && t.contains("and.i8"), t.as_str());
    let x: []u64 = [1, 2];
    same_result(&b, &a, "both", x, 1);
    let y: []u64 = [0, 2];
    same_result(&b, &a, "both", y, 2);
    let z: []u64 = [3, 0];
    same_result(&b, &a, "both", z, 0);
    let g = text_of(&a, "tag");
    assert(!g.contains("switch"), g.as_str());
    let some: []u64 = [3];
    same_result(&b, &a, "tag", some, 13);
    let none: []u64 = [12];
    same_result(&b, &a, "tag", none, 10);
}

// If-conversion takes sides of up to SPEC_MAX instructions that cannot fault (a load inside a reference
// parameter's bytes), and a join's parameter every edge passes one value for is that value; a load a
// diamond between two of them leaves unwritten is the first one's value, and a store of the value its
// place holds goes.
@test
fn speculated_sides_and_unwritten_memory_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @len fn global noinline
sym @twice fn global noinline
sym @self_copy fn global noinline
sym @drive fn global
fn @len
  sig (ptr) -> i64
  ref p0 24 noalias
b0(v0: ptr):
  v1 = iconst.i8 -128
  v2 = iconst.i8 0
  v3 = load.i8 v0+23 align 0
  v4 = and.i8 v3, v1
  v5 = icmp.ne v4, v2
  br v5, b1, b2
b1:
  v6 = load.i64 v0+8 align 3
  jmp b3(v6, v0)
b2:
  v7 = zext.i64 v3
  jmp b3(v7, v0)
b3(v8: i64, v9: ptr):
  v10 = load.i8 v9+23 align 0
  v11 = zext.i64 v10
  v12 = add.i64 v8, v11
  ret v12
fn @twice
  sig (ptr, i64, i64) -> i64
  ref p0 8
b0(v0: ptr, v1: i64, v2: i64):
  v3 = load.i64 v0 align 3
  v4 = iconst.i64 0
  v5 = icmp.ne v2, v4
  br v5, b1, b2
b1:
  v6 = udiv.i64 v1, v2
  jmp b3(v6)
b2:
  jmp b3(v1)
b3(v7: i64):
  v8 = load.i64 v0 align 3
  v9 = add.i64 v7, v8
  v10 = add.i64 v9, v3
  ret v10
fn @self_copy
  sig (ptr) -> i64
  ref p0 16
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+8 align 3
  store v1, v0 align 3
  store v2, v0+8 align 3
  v3 = add.i64 v1, v2
  ret v3
fn @drive
  sig (i64, i64, i64) -> i64
  slot s0 size 24 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = iconst.i64 7
  store v4, v3 align 3
  store v4, v3+8 align 3
  v5 = trunc.i8 v0
  store v5, v3+23 align 0
  v6 = call.i64 @len(v3) : (ptr) -> i64
  v7 = call.i64 @twice(v3, v1, v2) : (ptr, i64, i64) -> i64
  v8 = call.i64 @self_copy(v3) : (ptr) -> i64
  v9 = load.i64 v3 align 3
  v10 = add.i64 v6, v7
  v11 = add.i64 v10, v8
  v12 = add.i64 v11, v9
  ret v12
)",
    );
    let l = text_of(&a, "len");
    assert(!l.contains("br ") && l.contains("select.i64") && count_of(&l, "load.i8") == 1, l.as_str());
    let w = text_of(&a, "twice");
    assert(w.contains("udiv") && count_of(&w, "load.i64") == 1, w.as_str());
    assert(!text_of(&a, "self_copy").contains("store"), text_of(&a, "self_copy").as_str());
    // An inline length 5 (5 + 5), 10 / 2 (5 + 7 + 7), 7 + 7, and the slot's first word 7.
    let inline: []u64 = [5, 10, 2];
    same_result(&b, &a, "drive", inline, 10 + 19 + 14 + 7);
    // A heap length 7 with the tag byte 0x80 (7 + 128), and no division by 0 (10 + 7 + 7).
    let heap: []u64 = [0x80, 10, 0];
    same_result(&b, &a, "drive", heap, 135 + 24 + 14 + 7);
}

// A branch whose sides join a block other edges enter too becomes a select on its own edge; a loop
// header's constant leaves the loop.
@test
fn a_diamond_joins_a_shared_block_and_a_header_constant_leaves() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @three fn global
sym @cnt fn global
fn @three
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 100
  v4 = icmp.eq v1, v2
  br v4, b4(v3), b1
b1:
  v5 = icmp.ult v0, v1
  br v5, b2, b3
b2:
  jmp b4(v0)
b3:
  jmp b4(v1)
b4(v6: i64):
  ret v6
fn @cnt
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  jmp b1(v1, v1)
b1(v2: i64, v3: i64):
  v4 = iconst.i64 3
  v5 = icmp.ult v2, v0
  br v5, b2, b3
b2:
  v6 = add.i64 v3, v4
  v7 = iconst.i64 1
  v8 = add.i64 v2, v7
  jmp b1(v8, v6)
b3:
  ret v3
)",
    );
    let t = text_of(&a, "three");
    assert(t.contains("select.i64"), t.as_str());
    let zero: []u64 = [5, 0];
    same_result(&b, &a, "three", zero, 100);
    let lesser: []u64 = [2, 7];
    same_result(&b, &a, "three", lesser, 2);
    let greater: []u64 = [9, 7];
    same_result(&b, &a, "three", greater, 7);
    let c = text_of(&a, "cnt");
    let k = c.as_str().find("iconst.i64 3");
    assert(k >= 0 && k < c.as_str().find("b1("), c.as_str());
    let four: []u64 = [4];
    same_result(&b, &a, "cnt", four, 12);
}

// A branch a constant decides leaves one edge into the join: its argument, defined in a block that does
// not dominate the join, is not final when the walk enters the join (here a load the copy before it
// forwards, which leaves the copy's store dead), so the join's parameter keeps its edges.
@test
fn a_join_keeps_an_argument_its_block_does_not_dominate() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @mk fn global noinline
sym @f fn global
fn @mk
  layout l0 size 16 align 3 [0 i8, 8 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i8 0
  store v2, v1 align 0
  store v0, v1+8 align 3
  ret
fn @f
  layout l0 size 16 align 3 [0 i8, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
  slot s2 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 16
  v5 = iconst.i64 8
  v6 = iconst.i64 0
  call @mk(v0, v1) : (i64) -> l0
  memcpy.overlap v2, v1, v4
  v7 = ptradd v2+8
  memcpy.overlap v3, v7, v5
  v8 = icmp.eq v5, v6
  br v8, b2(v6), b1
b1:
  v9 = load.i64 v3 align 3
  jmp b2(v9)
b2(v10: i64):
  ret v10
)",
    );
    let x: []u64 = [42];
    same_result(&b, &a, "f", x, 42);
}

// A probe loop that stops on a match or an empty slot (its control byte 0), then a merge that tests that
// byte for `None`: every edge into the merge settles the test (the loop runs only with a byte the branch
// into it found nonzero; the other edges leave on a byte found 0), so the test goes. Without the branch
// into the loop (`open`) the loop's byte is unknown and the test stays.
@test
fn an_option_test_the_branches_into_its_block_settle_goes() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @find fn global
sym @open fn global
fn @find
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i8 0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 3
  v6 = trunc.i8 v0
  v7 = icmp.ne v6, v2
  br v7, b1(v3, v6), b3(v6, v3)
b1(v8: i64, v9: i8):
  v10 = mul.i64 v8, v5
  v11 = icmp.eq v10, v1
  br v11, b3(v9, v8), b2
b2:
  v12 = add.i64 v8, v4
  v13 = sub.i64 v0, v12
  v14 = trunc.i8 v13
  v15 = icmp.ne v14, v2
  br v15, b1(v12, v14), b3(v14, v12)
b3(v16: i8, v17: i64):
  v18 = icmp.eq v16, v2
  br v18, b4, b5
b4:
  v19 = iconst.i64 -1
  ret v19
b5:
  ret v17
fn @open
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i8 0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 3
  v6 = trunc.i8 v0
  v7 = iconst.i64 7
  jmp b1(v3, v6)
b1(v8: i64, v9: i8):
  v10 = mul.i64 v8, v5
  v11 = icmp.eq v10, v1
  br v11, b3(v9, v8), b2
b2:
  v12 = add.i64 v8, v4
  v13 = sub.i64 v0, v12
  v14 = trunc.i8 v13
  v15 = icmp.ne v14, v2
  br v15, b1(v12, v14), b3(v14, v12)
b3(v16: i8, v17: i64):
  v18 = icmp.eq v16, v2
  br v18, b4, b5
b4:
  v19 = iconst.i64 -1
  ret v19
b5:
  ret v17
)",
    );
    let t = text_of(&a, "find");
    assert(count_of(&t, "icmp.eq") == 1, t.as_str());
    let o = text_of(&a, "open");
    assert(count_of(&o, "icmp.eq") >= 2, o.as_str());
    // (n, key, want): the slot whose key (3 times its index) matches, or -1 past the n used slots.
    let cases: []u64 = [
        10,
        9,
        3,
        10,
        10,
        (-1i64) as u64,
        0,
        0,
        (-1i64) as u64,
        10,
        27,
        9,
        10,
        30,
        (-1i64) as u64,
        300,
        9,
        3,
    ];
    for k in 0..cases.len() / 3 {
        let x: []u64 = [cases[3 * k], cases[3 * k + 1]];
        same_result(&b, &a, "find", x, cases[3 * k + 2]);
    }
    // `open` probes its first slot on any byte: a match there with the byte 0 is still `None`.
    let y: []u64 = [0, 0];
    same_result(&b, &a, "open", y, (-1i64) as u64);
    let z: []u64 = [10, 9];
    same_result(&b, &a, "open", z, 3);
}

// `x == 32 || x == 9 || x == 10 || x == 13` (the `||` diamonds made selects, not threaded apart, then an
// `or` of equalities): a range test and a shift of the set's mask.
@test
fn an_or_of_equalities_is_a_bit_test() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 32
  v2 = iconst.i8 9
  v3 = iconst.i8 10
  v4 = iconst.i8 13
  v5 = icmp.eq v0, v1
  br v5, b2(v5), b1
b1:
  v6 = icmp.eq v0, v2
  jmp b2(v6)
b2(v7: i8):
  br v7, b4(v7), b3
b3:
  v8 = icmp.eq v0, v3
  jmp b4(v8)
b4(v9: i8):
  br v9, b6(v9), b5
b5:
  v10 = icmp.eq v0, v4
  jmp b6(v10)
b6(v11: i8):
  ret v11
)",
    );
    let t = text_of(&a, "f");
    assert(t.contains("lshr.i64") && !t.contains("br ") && !t.contains("icmp.eq"), t.as_str());
    let xs: [u64; 9] = [9, 10, 13, 32, 0, 8, 11, 41, 255];
    for i in 0..9 {
        let x: [u64; 1] = [xs[i]];
        same_result(&b, &a, "f", x, (i < 4) as u64);
    }
}

// Switches lowered (`Package.switch_tree`): a dense one whose edges pass constants to one block left a
// switch (the backends read a table), one of sparse ranges to range tests, one of three values whose edges
// pass constants to one block (one through a block that only jumps there) to a table in a register, and
// one of few sparse values left a switch. For a backend without tables (`Package.switch_tables`, wasm32's
// `br_table`) the dense one lowers too, as does one whose cases reach the block through blocks that only
// jump there (`classf`: no case passes an argument before the first walk merges those blocks); their two
// letter ranges, which differ in bit 5 alone, are one test of the value without it (`and.i8`).
@test
fn switches_become_range_tests_and_tables() {
    let src = M"(lir ptr 8
sym @class fn global
sym @classf fn global
sym @ranges fn global
sym @table fn global
sym @sparse fn global
fn @class
  sig (i8) -> i32
b0(v0: i8):
  v1 = iconst.i32 0
  v2 = iconst.i32 2
  v3 = iconst.i32 1
  v4 = iconst.i32 3
  switch v0 [48 -> b1(v2), 49 -> b1(v2), 50 -> b1(v2), 51 -> b1(v2), 52 -> b1(v2), 53 -> b1(v2), 54 -> b1(v2), 55 -> b1(v2), 56 -> b1(v2), 57 -> b1(v2), 65 -> b1(v3), 66 -> b1(v3), 67 -> b1(v3), 68 -> b1(v3), 69 -> b1(v3), 70 -> b1(v3), 71 -> b1(v3), 72 -> b1(v3), 73 -> b1(v3), 74 -> b1(v3), 75 -> b1(v3), 76 -> b1(v3), 77 -> b1(v3), 78 -> b1(v3), 79 -> b1(v3), 80 -> b1(v3), 81 -> b1(v3), 82 -> b1(v3), 83 -> b1(v3), 84 -> b1(v3), 85 -> b1(v3), 86 -> b1(v3), 87 -> b1(v3), 88 -> b1(v3), 89 -> b1(v3), 90 -> b1(v3), 97 -> b1(v3), 98 -> b1(v3), 99 -> b1(v3), 100 -> b1(v3), 101 -> b1(v3), 102 -> b1(v3), 103 -> b1(v3), 104 -> b1(v3), 105 -> b1(v3), 106 -> b1(v3), 107 -> b1(v3), 108 -> b1(v3), 109 -> b1(v3), 110 -> b1(v3), 111 -> b1(v3), 112 -> b1(v3), 113 -> b1(v3), 114 -> b1(v3), 115 -> b1(v3), 116 -> b1(v3), 117 -> b1(v3), 118 -> b1(v3), 119 -> b1(v3), 120 -> b1(v3), 121 -> b1(v3), 122 -> b1(v3), 9 -> b1(v4), 10 -> b1(v4), 32 -> b1(v4)] else b1(v1)
b1(v5: i32):
  ret v5
fn @classf
  sig (i8) -> i32
b0(v0: i8):
  v1 = iconst.i32 0
  v2 = iconst.i32 2
  v3 = iconst.i32 1
  v4 = iconst.i32 3
  switch v0 [48 -> b2, 49 -> b2, 50 -> b2, 51 -> b2, 52 -> b2, 53 -> b2, 54 -> b2, 55 -> b2, 56 -> b2, 57 -> b2, 65 -> b3, 66 -> b3, 67 -> b3, 68 -> b3, 69 -> b3, 70 -> b3, 71 -> b3, 72 -> b3, 73 -> b3, 74 -> b3, 75 -> b3, 76 -> b3, 77 -> b3, 78 -> b3, 79 -> b3, 80 -> b3, 81 -> b3, 82 -> b3, 83 -> b3, 84 -> b3, 85 -> b3, 86 -> b3, 87 -> b3, 88 -> b3, 89 -> b3, 90 -> b3, 97 -> b3, 98 -> b3, 99 -> b3, 100 -> b3, 101 -> b3, 102 -> b3, 103 -> b3, 104 -> b3, 105 -> b3, 106 -> b3, 107 -> b3, 108 -> b3, 109 -> b3, 110 -> b3, 111 -> b3, 112 -> b3, 113 -> b3, 114 -> b3, 115 -> b3, 116 -> b3, 117 -> b3, 118 -> b3, 119 -> b3, 120 -> b3, 121 -> b3, 122 -> b3, 9 -> b4, 10 -> b4, 32 -> b4] else b5
b1(v5: i32):
  ret v5
b2:
  jmp b1(v2)
b3:
  jmp b1(v3)
b4:
  jmp b1(v4)
b5:
  jmp b1(v1)
fn @ranges
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 2
  v3 = iconst.i32 1
  switch v0 [48 -> b1(v2), 49 -> b1(v2), 50 -> b1(v2), 51 -> b1(v2), 52 -> b1(v2), 53 -> b1(v2), 54 -> b1(v2), 55 -> b1(v2), 56 -> b1(v2), 57 -> b1(v2), 1000 -> b1(v3), 1001 -> b1(v3), 1002 -> b1(v3), 1003 -> b1(v3), 1004 -> b1(v3), 1005 -> b1(v3), 1006 -> b1(v3), 1007 -> b1(v3), 1008 -> b1(v3), 1009 -> b1(v3), 1010 -> b1(v3)] else b1(v1)
b1(v4: i32):
  ret v4
fn @table
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 7
  v3 = iconst.i32 33
  v4 = iconst.i32 10
  switch v0 [0 -> b1(v4), 1 -> b1(v3), 2 -> b2] else b3
b1(v5: i32):
  ret v5
b2:
  jmp b1(v2)
b3:
  jmp b1(v1)
fn @sparse
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 3
  v3 = iconst.i32 9
  v4 = iconst.i32 4
  switch v0 [1 -> b1(v2), 1000 -> b1(v3), 77777 -> b1(v4)] else b2
b1(v5: i32):
  ret v5
b2:
  v6 = iconst.i32 6
  v7 = mul.i32 v0, v6
  ret v7
)";
    let none = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 0,
        interleave: 0,
        fin: 0,
    };
    let (b, a) = optimized_split(src, 0, false, il::SPEED, none, false, true);
    let tc = text_of(&a, "class");
    assert(tc.contains("switch"), tc.as_str());
    let mut err = String::new();
    let mut w = lparse::parse(src, &mut err).unwrap();
    w.switch_tree = true;
    w.switch_tables = false;
    let no = Vector::<bool>::new();
    lrun::optimize(&mut w, &no, lopt::Config { inline: il::SPEED, loops: none });
    for name in ["class", "classf"] {
        let tw = text_of(&w, name);
        assert(!tw.contains("switch") && tw.contains("icmp.ule") && tw.contains("and.i8 v0"), tw.as_str());
    }
    for x in 0..256u64 {
        let c = x as u8;
        let want: u64 = if c >= 48 && c <= 57 {
            2
        } else if c >= 65 && c <= 90 || c >= 97 && c <= 122 {
            1
        } else if c == 9 || c == 10 || c == 32 {
            3
        } else {
            0
        };
        let xs: [u64; 1] = [x];
        same_result(&b, &a, "class", xs, want);
        same_result(&b, &w, "class", xs, want);
        same_result(&b, &w, "classf", xs, want);
    }
    let tr = text_of(&a, "ranges");
    assert(!tr.contains("switch") && tr.contains("icmp.ule"), tr.as_str());
    for x in 0..1100u64 {
        let want: u64 = if x >= 48 && x <= 57 {
            2
        } else if x >= 1000 && x <= 1010 {
            1
        } else {
            0
        };
        let xs: [u64; 1] = [x];
        same_result(&b, &a, "ranges", xs, want);
    }
    let tt = text_of(&a, "table");
    assert(!tt.contains("switch") && !tt.contains("br ") && tt.contains("select"), tt.as_str());
    let want: [u64; 5] = [10, 33, 7, 0, 0];
    for x in 0..5u64 {
        let xs: [u64; 1] = [x];
        same_result(&b, &a, "table", xs, want[x as usize]);
    }
    let big: [u64; 1] = [0xFFFFFFFF];
    same_result(&b, &a, "table", big, 0);
    let ts = text_of(&a, "sparse");
    assert(ts.contains("switch"), ts.as_str());
}

// A load of an enum's tag carries its greatest discriminant (`range`): a comparison that every value up to
// it answers alike folds (a signed one too, the bound clear of the sign bit), and a switch on it lowered
// to a table in a register spans to the bound, with no range test. The same code on a load without the
// bound keeps both.
@test
fn bounded_loads_decide_comparisons_and_switch_tables() {
    let (b, a) = optimized_split(
        M"(lir ptr 8
sym @cmp fn global noinline
sym @plain fn global noinline
sym @name fn global noinline
sym @plain_name fn global noinline
sym @drive fn global
sym @TAG data global
fn @cmp
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i8 v0 align 0 range 3
  v2 = zext.i32 v1
  v3 = iconst.i32 4
  v4 = icmp.slt v2, v3
  v5 = iconst.i8 7
  v6 = icmp.ne v1, v5
  v7 = and.i8 v4, v6
  v8 = zext.i32 v7
  ret v8
fn @plain
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = zext.i32 v1
  v3 = iconst.i32 4
  v4 = icmp.slt v2, v3
  v5 = iconst.i8 7
  v6 = icmp.ne v1, v5
  v7 = and.i8 v4, v6
  v8 = zext.i32 v7
  ret v8
fn @name
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i8 v0 align 0 range 3
  v2 = iconst.i32 10
  v3 = iconst.i32 27
  v4 = iconst.i32 33
  v5 = iconst.i32 41
  switch v1 [0 -> b1(v2), 1 -> b1(v3), 2 -> b1(v4)] else b1(v5)
b1(v6: i32):
  ret v6
fn @plain_name
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = iconst.i32 10
  v3 = iconst.i32 27
  v4 = iconst.i32 33
  v5 = iconst.i32 41
  switch v1 [0 -> b1(v2), 1 -> b1(v3), 2 -> b1(v4)] else b1(v5)
b1(v6: i32):
  ret v6
fn @drive
  sig (i8) -> i32
b0(v0: i8):
  v1 = symaddr @TAG
  store v0, v1 align 0
  v2 = call.i32 @name(v1) : (ptr) -> i32
  v3 = call.i32 @cmp(v1) : (ptr) -> i32
  v4 = call.i32 @plain(v1) : (ptr) -> i32
  v5 = call.i32 @plain_name(v1) : (ptr) -> i32
  v6 = iconst.i32 100
  v7 = mul.i32 v2, v6
  v8 = add.i32 v7, v3
  v9 = mul.i32 v8, v6
  v10 = add.i32 v9, v4
  v11 = mul.i32 v10, v6
  v12 = add.i32 v11, v5
  ret v12
data @TAG size 1 align 0
)",
        0,
        false,
        il::SPEED,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 0,
        },
        false,
        true,
    );
    let tc = text_of(&a, "cmp");
    assert(!tc.contains("icmp") && !tc.contains("load"), tc.as_str());
    let tp = text_of(&a, "plain");
    assert(tp.contains("icmp"), tp.as_str());
    let tn = text_of(&a, "name");
    assert(!tn.contains("icmp") && !tn.contains("select") && tn.contains("lshr"), tn.as_str());
    let tq = text_of(&a, "plain_name");
    assert(tq.contains("icmp") && tq.contains("select"), tq.as_str());
    let names: [u64; 4] = [10, 27, 33, 41];
    for x in 0..4u64 {
        let xs: [u64; 1] = [x];
        same_result(&b, &a, "drive", xs, ((names[x as usize] * 100 + 1) * 100 + 1) * 100 + names[x as usize]);
    }
}

// A branch edge into a block that only returns its parameter returns from a block of its own, but one edge
// into that block stays.
@test
fn branch_edges_into_a_return_return_at_once() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @g fn global noinline
sym @f fn global
fn @g
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 9
  v2 = mul.i64 v0, v1
  ret v2
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 10
  v2 = iconst.i64 20
  v3 = iconst.i64 5
  v4 = iconst.i64 7
  v5 = icmp.ult v0, v1
  br v5, b1(v3), b2
b1(v6: i64):
  ret v6
b2:
  v7 = call.i64 @g(v0) : (i64) -> i64
  v8 = icmp.ult v7, v2
  br v8, b1(v4), b3
b3:
  v9 = call.i64 @g(v7) : (i64) -> i64
  ret v9
)",
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "ret ") == 3 && t.contains("ret v3") && t.contains("b1(v4)"), t.as_str());
    let x: []u64 = [3];
    same_result(&b, &a, "f", x, 5);
    let y: []u64 = [11];
    same_result(&b, &a, "f", y, 891);
    let z: []u64 = [1];
    same_result(&b, &a, "f", z, 5);
}

// A branch between two blocks that compute the same values and jump alike is a jump to one (`twins`):
// the flag that chose between them is then dead. A block that differs in one constant stays.
@test
fn identical_branch_targets_merge() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
sym @g fn global
fn @f
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i8 1
  jmp b1(v0, v2, v1)
b1(v5: i64, v6: i64, v7: i8):
  v8 = icmp.eq v5, v2
  br v8, b5, b2
b2:
  br v7, b3, b4
b3:
  v9 = sub.i64 v5, v3
  v10 = add.i64 v6, v5
  v11 = xor.i8 v7, v4
  jmp b1(v9, v10, v11)
b4:
  v12 = sub.i64 v5, v3
  v13 = add.i64 v6, v5
  v14 = xor.i8 v7, v4
  jmp b1(v12, v13, v14)
b5:
  ret v6
fn @g
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i8 1
  jmp b1(v0, v2, v1)
b1(v5: i64, v6: i64, v7: i8):
  v8 = icmp.eq v5, v2
  br v8, b5, b2
b2:
  br v7, b3, b4
b3:
  v9 = sub.i64 v5, v3
  v10 = add.i64 v6, v5
  v11 = xor.i8 v7, v4
  jmp b1(v9, v10, v11)
b4:
  v12 = sub.i64 v5, v3
  v13 = add.i64 v6, v3
  v14 = add.i64 v13, v3
  v15 = xor.i8 v7, v4
  jmp b1(v12, v14, v15)
b5:
  ret v6
)",
    );
    let t = text_of(&a, "f");
    assert(!t.contains("xor."), t.as_str());
    let u = text_of(&a, "g");
    assert(u.contains("xor."), u.as_str());
    let x: []u64 = [10, 0];
    same_result(&b, &a, "f", x, 55);
    let y: []u64 = [10, 1];
    same_result(&b, &a, "f", y, 55);
    let z: []u64 = [5, 1];
    same_result(&b, &a, "g", z, 5 + 2 + 3 + 2 + 1);
}

// A select whose arm is a select on a condition the outer one decides takes that arm's decided side: the
// same comparison, its opposite, its mirror (`b > a` for `a < b`), one it implies (`a < b` gives
// `a <= b`); a comparison of the other signedness decides nothing.
@test
fn selects_on_decided_conditions_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @opp fn global
sym @mir fn global
sym @weak fn global
sym @sign fn global
fn @opp
  sig (i32, i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32, v3: i32):
  v4 = icmp.ult v0, v1
  v5 = select.i32 v4, v2, v3
  v6 = icmp.uge v0, v1
  v7 = select.i32 v6, v5, v2
  ret v7
fn @mir
  sig (i32, i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32, v3: i32):
  v4 = icmp.slt v0, v1
  v5 = select.i32 v4, v2, v3
  v6 = icmp.sgt v1, v0
  v7 = select.i32 v6, v5, v3
  ret v7
fn @weak
  sig (i32, i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32, v3: i32):
  v4 = icmp.sle v0, v1
  v5 = select.i32 v4, v2, v3
  v6 = icmp.slt v0, v1
  v7 = select.i32 v6, v5, v3
  ret v7
fn @sign
  sig (i32, i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32, v3: i32):
  v4 = icmp.ult v0, v1
  v5 = select.i32 v4, v2, v3
  v6 = icmp.slt v0, v1
  v7 = select.i32 v6, v5, v3
  ret v7
)",
    );
    let o = text_of(&a, "opp");
    assert(count_of(&o, "select") == 1 && count_of(&o, "icmp") == 1, o.as_str());
    let m = text_of(&a, "mir");
    assert(count_of(&m, "select") == 1, m.as_str());
    let w = text_of(&a, "weak");
    assert(count_of(&w, "select") == 1 && w.contains("icmp.slt"), w.as_str());
    let s = text_of(&a, "sign");
    assert(count_of(&s, "select") == 2, s.as_str());
    let x: []u64 = [1, 2, 10, 20];
    let y: []u64 = [2, 1, 10, 20];
    let z: []u64 = [0xFFFFFFFF, 1, 10, 20];
    same_result(&b, &a, "opp", x, 10);
    same_result(&b, &a, "opp", y, 20);
    same_result(&b, &a, "mir", x, 10);
    same_result(&b, &a, "mir", y, 20);
    same_result(&b, &a, "weak", x, 10);
    same_result(&b, &a, "weak", y, 20);
    same_result(&b, &a, "sign", z, 20);
}

// A parameter compared with a constant takes each edge's comparison result instead (`param_cmp`), and
// the comparison reads that result: a jump whose target only returns returns the right arm
// (`ret_folded`, which reads the target's instructions as they stand).
@test
fn a_compared_parameter_returns_through_its_edges() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @calls data global
sym @tag fn global
sym @g fn global noinline
fn @g
  sig () -> void
b0:
  v0 = symaddr @calls
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  store v3, v0 align 3
  ret
fn @tag
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i8 0
  v2 = iconst.i8 1
  v3 = iconst.i32 0
  v4 = iconst.i32 4
  v5 = icmp.ne v0, v3
  br v5, b2, b1
b1:
  call @g() : () -> void
  jmp b3(v1)
b2:
  call @g() : () -> void
  jmp b3(v2)
b3(v6: i8):
  v7 = icmp.eq v6, v1
  v8 = select.i32 v7, v3, v4
  ret v8
data @calls size 8 align 3
)",
    );
    let tt = text_of(&a, "tag");
    assert(!tt.contains("select"), tt.as_str());
    let c1: [u64; 1] = [1];
    let c0: [u64; 1] = [0];
    same_result(&b, &a, "tag", c1[0..1], 4);
    same_result(&b, &a, "tag", c0[0..1], 0);
}

// A dense switch that passes one block a function's address per case reads it from a read-only table
// (`symbol_tables`): the default's address fills a hole, values past the table take the default's edge.
@test
fn a_switch_of_function_addresses_reads_a_table() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f0 fn global noinline
sym @f1 fn global noinline
sym @f2 fn global noinline
sym @pick fn global
sym @run fn global
fn @f0
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = add.i32 v0, v1
  ret v2
fn @f1
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 3
  v2 = mul.i32 v0, v1
  ret v2
fn @f2
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 7
  v2 = xor.i32 v0, v1
  ret v2
fn @pick
  sig (i32) -> ptr
b0(v0: i32):
  switch v0 [2 -> b1, 3 -> b2, 4 -> b3, 6 -> b2] else b4
b1:
  v1 = symaddr @f0
  jmp b5(v1)
b2:
  v2 = symaddr @f1
  jmp b5(v2)
b3:
  v3 = symaddr @f2
  jmp b5(v3)
b4:
  v4 = symaddr @f2
  jmp b5(v4)
b5(v5: ptr):
  ret v5
fn @run
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = call.ptr @pick(v0) : (i32) -> ptr
  v3 = call.ind.i32 v2(v1) : (i32) -> i32
  ret v3
)",
    );
    let tp = text_of(&a, "pick");
    assert(!tp.contains("switch") && tp.contains("load.ptr"), tp.as_str());
    let want: [u64; 10] = [13, 13, 11, 30, 13, 13, 30, 13, 13, 13];
    for x in 0..10u64 {
        let args: [u64; 2] = [x, 10];
        same_result(&b, &a, "run", args[0..2], want[x as usize]);
    }
}

// Branches that share one edge record into a block whose parameter a comparison with a constant reads:
// `param_cmp` passes the comparison's result along that edge once, not once per branch.
@test
fn a_shared_edge_passes_a_compared_parameter_once() {
    let text = M"(lir ptr 8
sym @g fn global noinline
sym @f fn global
fn @g
  sig () -> void
b0:
  ret
fn @f
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i8 0
  v4 = iconst.i8 1
  v5 = iconst.i32 5
  v6 = iconst.i32 6
  v7 = icmp.eq v0, v2
  br v7, b1, b2
b1:
  call @g() : () -> void
  v8 = icmp.eq v1, v5
  br v8, b5(v4), b3
b2:
  call @g() : () -> void
  v9 = icmp.eq v1, v6
  br v9, b5(v4), b4
b3:
  jmp b5(v3)
b4:
  v10 = iconst.i32 40
  ret v10
b5(v11: i8):
  v12 = icmp.eq v11, v3
  br v12, b6, b7
b6:
  v13 = iconst.i32 10
  ret v13
b7:
  v14 = iconst.i32 20
  ret v14
)";
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    let mut after = lparse::parse(text, &mut err).unwrap();
    for k in 0..after.bodies.len() {
        lh::share_edges(after.bodies.index_mut(k));
    }
    let none = Vector::<bool>::new();
    lrun::optimize(
        &mut after,
        &none,
        lopt::Config {
            inline: il::SPEED,
            loops: lu::Budgets {
                peel: 0,
                partial: 0,
                version: 0,
                version_checks: u32::MAX,
                unswitch: 0,
                rotate: 0,
                vector: 0,
                interleave: 0,
                fin: 0,
            },
        },
    );
    let c05: [u64; 2] = [0, 5];
    let c06: [u64; 2] = [1, 6];
    let c07: [u64; 2] = [0, 7];
    let c17: [u64; 2] = [1, 7];
    same_result(&before, &after, "f", c05[0..2], 20);
    same_result(&before, &after, "f", c06[0..2], 20);
    same_result(&before, &after, "f", c07[0..2], 10);
    same_result(&before, &after, "f", c17[0..2], 40);
}

// A loop exit whose arguments the back edge passes too keeps them on the branch: `split_exits` gives it no
// block of its own, and the back edge's moves before the branch serve it.
@test
fn exits_that_share_the_back_edge_keep_their_arguments() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @gcd fn global
fn @gcd
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b2(v0), b1(v0, v1)
b1(v4: i32, v5: i32):
  v6 = urem.i32 v4, v5
  v7 = icmp.eq v6, v2
  br v7, b2(v5), b1(v5, v6)
b2(v8: i32):
  ret v8
)",
    );
    let g = text_of(&a, "gcd");
    assert(g.contains("br v7, b2(v5), b1(v5, v6)"), g.as_str());
    for (x, y, r) in [(12u64, 18u64, 6u64), (7, 0, 7), (0, 5, 5), (35, 14, 7)] {
        let args: []u64 = [x, y];
        same_result(&b, &a, "gcd", args, r);
    }
}

// A rewrite along one edge of a branch leaves the terminators that share the edge as they were: the jumps
// through `@thread`'s empty `b3` share its edge into `b4`, the true path's too, so the branch's comparison
// becomes 0 along its false edge alone, and `@thread` still returns 1 where it holds.
@test
fn edge_rewrites_keep_shared_edges() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @thread fn global noinline
sym @one fn global
sym @two fn global
sym @x data global
fn @thread
  sig (i32, ptr) -> i32
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 1
  v3 = icmp.eq v0, v2
  br v3, b1, b2
b1:
  store v0, v1 align 2
  jmp b3
b2:
  jmp b3
b3:
  jmp b4(v3)
b4(v4: i8):
  v5 = zext.i32 v4
  ret v5
fn @one
  sig () -> i64
b0:
  v0 = symaddr @x
  v1 = iconst.i32 1
  v2 = call.i32 @thread(v1, v0) : (i32, ptr) -> i32
  v3 = zext.i64 v2
  ret v3
fn @two
  sig () -> i64
b0:
  v0 = symaddr @x
  v1 = iconst.i32 2
  v2 = call.i32 @thread(v1, v0) : (i32, ptr) -> i32
  v3 = zext.i64 v2
  ret v3
data @x size 4 align 2 bytes 00000000
)",
    );
    let none: []u64 = [];
    same_result(&b, &a, "one", none, 1);
    same_result(&b, &a, "two", none, 0);
}

// Block parameters that pass one another around a loop and its join, every other value they take one
// constant (a flag only a constant sets), are that constant (`param_cycles`): its test folds. A cycle that
// also takes another value stays.
@test
fn parameter_cycles_of_one_value_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @flag fn global
sym @mixed fn global
fn @flag
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i8 0
  jmp b1(v1, v1, v3)
b1(v4: i64, v5: i64, v6: i8):
  v7 = icmp.ult v4, v0
  br v7, b2, b5
b2:
  v8 = and.i64 v4, v2
  v9 = icmp.ne v8, v1
  br v9, b3, b4(v6)
b3:
  jmp b4(v3)
b4(v10: i8):
  v11 = zext.i64 v10
  v12 = add.i64 v5, v4
  v13 = add.i64 v12, v11
  v14 = add.i64 v4, v2
  jmp b1(v14, v13, v10)
b5:
  ret v5
fn @mixed
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i8 0
  jmp b1(v2, v2, v1)
b1(v5: i64, v6: i64, v7: i8):
  v8 = icmp.ult v5, v0
  br v8, b2, b5
b2:
  v9 = icmp.ne v7, v4
  br v9, b3, b4(v7)
b3:
  v10 = add.i64 v6, v3
  jmp b4(v4)
b4(v11: i8):
  v12 = add.i64 v6, v5
  v13 = select.i64 v9, v10, v12
  v14 = add.i64 v5, v3
  jmp b1(v14, v13, v11)
b5:
  ret v6
)",
    );
    let f = text_of(&a, "flag");
    assert(!f.contains("i8"), f.as_str());
    let m = text_of(&a, "mixed");
    assert(m.contains("icmp.ne"), m.as_str());
    let x: [u64; 1] = [5];
    same_result(&b, &a, "flag", x[0..1], 10);
    let y: [u64; 2] = [5, 1];
    same_result(&b, &a, "mixed", y[0..2], 11);
}

// A stepping iterator's loop: a flag only the first iteration sees set, an `Option` slot its `next`
// writes as a tag byte (`None`) or as its tag widened to a word over that byte (`Some`). The word's
// store spans the tag's field, so the slot becomes values (`lir::promote`); the jump that only passes
// them on and the test of the tag thread away (`Opt::thread`): no slot access and no tag test is left.
// In `wide`, a word load reads bytes only the word's store writes: its slot keeps its memory.
@test
fn a_tag_stored_as_a_word_over_its_byte_promotes_and_threads() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @steps fn global
sym @wide fn global
fn @steps
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = iconst.i8 0
  v2 = iconst.i64 0
  v3 = slotaddr s0
  v4 = iconst.i64 1
  v5 = iconst.i64 3
  v6 = iconst.i8 1
  jmp b1(v2, v2, v6)
b1(v7: i64, v8: i64, v9: i8):
  v10 = xor.i8 v9, v6
  br v10, b2, b6(v8)
b2:
  v11 = icmp.ult v8, v0
  br v11, b3, b5(v8)
b3:
  v12 = sub.i64 v0, v8
  v13 = icmp.uge v12, v5
  br v13, b4, b5(v0)
b4:
  v14 = add.i64 v8, v5
  jmp b6(v14)
b5(v15: i64):
  store v6, v3 align 0
  store v2, v3+8 align 0
  jmp b9(v15, v9)
b6(v16: i64):
  v17 = icmp.ult v16, v0
  br v17, b7, b8(v6, v2, v16)
b7:
  v18 = add.i64 v16, v4
  jmp b8(v1, v16, v18)
b8(v19: i8, v20: i64, v21: i64):
  v22 = zext.i64 v19
  store v22, v3 align 0
  store v20, v3+8 align 0
  jmp b9(v21, v1)
b9(v23: i64, v24: i8):
  v25 = load.i8 v3 align 0
  v26 = icmp.eq v25, v1
  br v26, b11, b10
b10:
  ret v7
b11:
  v27 = load.i64 v3+8 align 3
  v28 = add.i64 v7, v27
  jmp b1(v28, v23, v24)
fn @wide
  sig (i64, i8) -> i64
  slot s0 size 8 align 3
b0(v0: i64, v1: i8):
  v2 = slotaddr s0
  v3 = iconst.i8 1
  br v1, b1, b2
b1:
  store v3, v2 align 0
  jmp b3
b2:
  store v0, v2 align 3
  jmp b3
b3:
  v4 = load.i8 v2 align 0
  v5 = load.i64 v2 align 3
  v6 = zext.i64 v4
  v7 = add.i64 v5, v6
  ret v7
)",
    );
    let s = text_of(&a, "steps");
    assert(!s.contains("load") && !s.contains("store"), s.as_str());
    assert(!s.contains("icmp.eq"), s.as_str());
    let cases: [u64; 4] = [0, 1, 5, 10];
    let want: [u64; 4] = [0, 0, 4, 12];
    for c in 0..4 {
        let x: [u64; 1] = [cases[c]];
        same_result(&b, &a, "steps", x[0..1], want[c]);
    }
    let y: [u64; 2] = [0x123456789, 0];
    same_result(&b, &a, "wide", y[0..2], 0x123456789 + 0x89);
}

// The same loop once its slot is values: a block that only jumps on with the values it takes (the
// join of a branch whose sides differ in three of them, too many selects) is threaded through; then
// every edge into the tag's test passes a constant tag, the test threads along each, though blocks
// below its `Some` side read its other parameters (`Opt::apart`: one block only that side enters
// dominates them). No tag test is left.
@test
fn jumps_that_pass_parameters_on_thread() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @steps fn global
fn @steps
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i8 0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 3
  v5 = iconst.i8 1
  jmp b1(v2, v2, v5)
b1(v6: i64, v7: i64, v8: i8):
  v9 = xor.i8 v8, v5
  br v9, b2, b6(v7)
b2:
  v10 = icmp.ult v7, v0
  br v10, b3, b5(v7)
b3:
  v11 = sub.i64 v0, v7
  v12 = icmp.uge v11, v4
  br v12, b4, b5(v0)
b4:
  v13 = add.i64 v7, v4
  jmp b6(v13)
b5(v14: i64):
  jmp b9(v14, v8, v5, v2)
b6(v15: i64):
  v16 = icmp.ult v15, v0
  br v16, b7, b8(v5, v2, v15)
b7:
  v17 = add.i64 v15, v3
  jmp b8(v1, v15, v17)
b8(v18: i8, v19: i64, v20: i64):
  jmp b9(v20, v1, v18, v19)
b9(v21: i64, v22: i8, v23: i8, v24: i64):
  v25 = icmp.eq v23, v1
  br v25, b11, b10
b10:
  ret v6
b11:
  v26 = icmp.ult v24, v0
  br v26, b12, b10
b12:
  v27 = add.i64 v6, v24
  jmp b1(v27, v21, v22)
)",
    );
    let s = text_of(&a, "steps");
    assert(!s.contains("icmp.eq"), s.as_str());
    let cases: [u64; 4] = [0, 1, 5, 10];
    let want: [u64; 4] = [0, 0, 4, 12];
    for c in 0..4 {
        let x: [u64; 1] = [cases[c]];
        same_result(&b, &a, "steps", x[0..1], want[c]);
    }
}

// A rare block that only jumps on holds the mark of its edge (a hinted branch's rare side into a block
// the other side enters too): the edge from the warm block is not threaded through it, so the mark
// stays.
@test
fn a_rare_block_that_only_jumps_is_not_threaded_through() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @leaf fn global noinline
sym @hinted fn global
fn @leaf
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 3
  v2 = mul.i64 v0, v1
  ret v2
fn @hinted
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = icmp.sgt v0, v1
  br v3, b1, b2
b1:
  v4 = call.i64 @leaf(v0) : (i64) -> i64
  jmp b3(v4)
b2: unlikely
  jmp b3(v2)
b3(v5: i64):
  v6 = add.i64 v5, v2
  ret v6
)",
    );
    let s = text_of(&a, "hinted");
    assert(s.contains(": unlikely"), s.as_str());
    let cases: [u64; 2] = [5, 0];
    let want: [u64; 2] = [16, 2];
    for c in 0..2 {
        let x: [u64; 1] = [cases[c]];
        same_result(&b, &a, "hinted", x[0..1], want[c]);
    }
}

// A branch on a parameter every edge into its block passes as a constant threads along each edge,
// though two blocks below its taken side read the block's other parameters: the block only that side
// enters dominates both (`Opt::apart`, the readers' nearest common dominator). No block is left that
// branches on the parameter alone.
@test
fn a_branch_threads_past_readers_its_side_dominates() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @found fn global
fn @found
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i8 0
  v2 = iconst.i8 1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 3
  jmp b1(v3, v3, v2)
b1(v6: i64, v7: i64, v8: i8):
  v9 = xor.i8 v8, v2
  br v9, b2, b5(v7)
b2:
  v10 = icmp.ult v7, v0
  br v10, b3, b7(v7, v8, v1, v3)
b3:
  v11 = sub.i64 v0, v7
  v12 = icmp.uge v11, v5
  br v12, b4, b7(v0, v8, v1, v3)
b4:
  v13 = add.i64 v7, v5
  jmp b5(v13)
b5(v14: i64):
  v15 = icmp.ult v14, v0
  br v15, b6, b7(v14, v1, v1, v3)
b6:
  v16 = add.i64 v14, v4
  jmp b7(v16, v1, v2, v14)
b7(v17: i64, v18: i8, v19: i8, v20: i64):
  br v19, b9, b8
b8:
  ret v6
b9:
  v21 = icmp.uge v20, v0
  br v21, b11, b10
b10:
  v22 = add.i64 v6, v20
  jmp b1(v22, v17, v18)
b11:
  ret v3
)",
    );
    let s = text_of(&a, "found");
    assert(!s.contains("i8, v"), s.as_str());
    let cases: [u64; 4] = [0, 1, 5, 10];
    let want: [u64; 4] = [0, 0, 4, 12];
    for c in 0..4 {
        let x: [u64; 1] = [cases[c]];
        same_result(&b, &a, "found", x[0..1], want[c]);
    }
}

// A chain of branches to one block, each block between them one `==` test of one value, is one branch on
// their `or` (`common_true`), which the bit test of the constants' mask then decides: at most one `br`, a
// shift, no `icmp.eq`. The value is the same for each input.
@test
fn an_or_chain_of_equalities_is_one_bit_test() {
    let (before, after) = optimized(
        M"(lir ptr 8
sym @chain fn global
fn @chain
  sig (i8) -> i32
b0(v0: i8):
  v1 = iconst.i8 12
  v2 = icmp.eq v0, v1
  br v2, b4, b1
b1:
  v3 = iconst.i8 13
  v4 = icmp.eq v0, v3
  br v4, b4, b2
b2:
  v5 = iconst.i8 14
  v6 = icmp.eq v0, v5
  br v6, b4, b3
b3:
  v7 = iconst.i8 21
  v8 = icmp.eq v0, v7
  br v8, b4, b5
b4:
  v9 = iconst.i32 7
  ret v9
b5:
  v10 = iconst.i32 0
  ret v10
)",
    );
    let t = text_of(&after, "chain");
    assert(count_of(&t, " br ") <= 1 && t.as_str().contains("lshr") && !t.as_str().contains("icmp.eq"), t.as_str());
    for x in 0..70u64 {
        let want: u64 = if x == 12 || x == 13 || x == 14 || x == 21 {
            7
        } else {
            0
        };
        same_result(&before, &after, "chain", [x], want);
    }
}

// A chain `c == a || c == b || c == d` whose edges pass the tests' values into a join merges into one branch
// on their `or` (`common_true`); the merged branch's false edge enters the join from a block the walk's
// predecessor list does not hold, so the join's parameter is not taken as the one value the listed edges
// pass (`same_args`): codes outside both chains stay false.
@test
fn a_merged_chain_leaves_its_join_its_false_edge() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
sym @core__SIMD_REDUCE_AND data global
sym @core__SIMD_REDUCE_OR data global
sym @core__SIMD_REDUCE_XOR data global
sym @core__SIMD_REDUCE_ADD data global
sym @core__SIMD_REDUCE_MIN data global
sym @core__SIMD_REDUCE_MAX data global
data @core__SIMD_REDUCE_AND size 1 align 0 ro bytes 4d
data @core__SIMD_REDUCE_OR size 1 align 0 ro bytes 4e
data @core__SIMD_REDUCE_XOR size 1 align 0 ro bytes 4f
data @core__SIMD_REDUCE_ADD size 1 align 0 ro bytes 3f
data @core__SIMD_REDUCE_MIN size 1 align 0 ro bytes 47
data @core__SIMD_REDUCE_MAX size 1 align 0 ro bytes 48
fn @f
  sig (i8, i8, i8, i8, i8, i32, i8, i32, i32) -> i8
b0(v0: i8, v1: i8, v2: i8, v3: i8, v4: i8, v5: i32, v6: i8, v7: i32, v8: i32):
  v9 = iconst.i32 0
  v10 = iconst.i32 8
  v11 = iconst.i32 16
  v12 = iconst.i8 1
  v13 = symaddr @core__SIMD_REDUCE_OR
  v14 = symaddr @core__SIMD_REDUCE_XOR
  v15 = symaddr @core__SIMD_REDUCE_ADD
  v16 = symaddr @core__SIMD_REDUCE_MIN
  v17 = symaddr @core__SIMD_REDUCE_MAX
  v18 = iconst.i32 2
  v19 = iconst.i8 0
  v20 = symaddr @core__SIMD_REDUCE_AND
  v21 = or.i8 v3, v3
  v22 = or.i8 v4, v4
  br v22, b1, b3(v22)
b1:
  v23 = or.i32 v5, v5
  v24 = icmp.eq v23, v10
  br v24, b3(v24), b2
b2:
  v25 = or.i32 v5, v5
  v26 = icmp.eq v25, v11
  jmp b3(v26)
b3(v27: i8):
  v28 = xor.i8 v27, v12
  br v28, b5(v28), b4
b4:
  v29 = or.i8 v6, v6
  jmp b5(v29)
b5(v30: i8):
  br v30, b7(v30), b6
b6:
  v31 = or.i32 v7, v7
  v32 = or.i32 v8, v8
  v33 = icmp.ne v31, v32
  jmp b7(v33)
b7(v34: i8):
  br v34, b23, b8
b8:
  v35 = or.i32 v8, v8
  v36 = or.i32 v5, v5
  v37 = icmp.eq v35, v9
  br v37, b24, b25
b9:
  v38 = load.i8 v13 align 0
  v39 = icmp.eq v0, v38
  jmp b10(v39)
b10(v40: i8):
  br v40, b12(v40), b11
b11:
  v41 = load.i8 v14 align 0
  v42 = icmp.eq v0, v41
  jmp b12(v42)
b12(v43: i8):
  br v43, b22(v43), b13
b13:
  v44 = load.i8 v15 align 0
  v45 = icmp.eq v0, v44
  br v45, b15(v45), b14
b14:
  v46 = load.i8 v16 align 0
  v47 = icmp.eq v0, v46
  jmp b15(v47)
b15(v48: i8):
  br v48, b17(v48), b16
b16:
  v49 = load.i8 v17 align 0
  v50 = icmp.eq v0, v49
  jmp b17(v50)
b17(v51: i8):
  br v51, b18, b22(v51)
b18:
  v52 = icmp.eq v35, v10
  br v52, b19, b21(v52)
b19:
  v53 = load.i8 v15 align 0
  v54 = icmp.ne v0, v53
  br v54, b21(v54), b20
b20:
  v55 = icmp.ne v59, v18
  jmp b21(v55)
b21(v56: i8):
  v57 = xor.i8 v56, v12
  jmp b22(v57)
b22(v58: i8):
  ret v58
b23:
  ret v19
b24: cold
  panic "attempt to divide by zero"
b25:
  v59 = udiv.i32 v36, v35
  v60 = load.i8 v20 align 0
  v61 = icmp.eq v0, v60
  br v61, b10(v61), b9)",
    );
    for c in [0u64, 62, 63, 64, 70, 71, 72, 73, 76, 77, 78, 79, 80] {
        let want: u64 = if c == 63 || c == 71 || c == 72 || c == 77 || c == 78 || c == 79 {
            1
        } else {
            0
        };
        same_result(&b, &a, "f", [c, 17, 1, 1, 1, 16, 0, 2, 2], want);
    }
}

// `a && b` decides between four loads from consecutive addresses and four constants for a join's
// parameters: the block that tests `a` and the block that tests `b` take the one edge of the block that
// only jumped to the join with the constants (one record for both), the parameters pack into two
// vectors, and each block passes a wide constant that its own edge can read (the body verifies: each use
// is dominated by its definition).
@test
fn a_packed_joins_constants_dominate_each_edge() {
    let text = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 -4294967296
  v6 = iconst.i64 1
  v7 = load.i64 v2+16 align 3
  v8 = icmp.ne v7, v6
  br v8, b1, b7
b1:
  v9 = load.i64 v1 align 0
  v10 = load.i64 v1+8 align 0
  v11 = load.i64 v1+16 align 0
  v12 = load.i64 v1+24 align 0
  v13 = icmp.eq v3, v4
  br v13, b2, b4
b2:
  v14 = load.i64 v2 align 3
  v15 = icmp.uge v3, v14
  br v15, b6, b3
b3:
  v16 = load.i64 v2+8 align 3
  v17 = icmp.eq v16, v3
  br v17, b5(v9, v10, v11, v12), b4
b4:
  jmp b5(v4, v4, v5, v4)
b5(v18: i64, v19: i64, v20: i64, v21: i64):
  store v18, v0 align 0
  store v19, v0+8 align 0
  store v20, v0+16 align 0
  store v21, v0+24 align 0
  ret
b6: unlikely
  unreachable
b7:
  ret
)";
    let mut err = String::new();
    let mut p = lparse::parse(text, &mut err).unwrap();
    p.cpu.vector = 16;
    p.apairs = false;
    let none = Vector::<bool>::new();
    lrun::optimize(
        &mut p,
        &none,
        lopt::Config {
            inline: il::SPEED,
            loops: lu::Budgets {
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
        },
    );
    verified(&p);
    let t = text_of(&p, "f");
    assert(t.contains("load.v2i64"), t.as_str());
}

// Two blocks that end the program the same way (the failure paths of two copies of one checked access:
// each fills a slot of its own and calls the same function with it) are one block, which both branches
// enter. The second block's slot address comes from a block that does not reach the first branch: the
// shared block reads a copy of it in the entry. `other` fails with another value: its two blocks stay.
@test
fn blocks_that_end_the_program_alike_are_one() {
    let (_, a) = optimized(
        M"(lir ptr 8
sym @fail fn global ext
sym @f fn global
sym @other fn global
fn @f
  sig (i64, i64, i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = icmp.uge v0, v2
  br v3, b2, b1
b1:
  v4 = slotaddr s1
  v5 = icmp.uge v1, v2
  br v5, b4, b3
b2: unlikely
  v6 = slotaddr s0
  v7 = iconst.i64 7
  store v7, v6 align 3
  store v7, v6+8 align 3
  call @fail(v6) : (ptr) -> void
  unreachable
b3:
  v8 = add.i64 v0, v1
  ret v8
b4: unlikely
  v9 = iconst.i64 7
  store v9, v4 align 3
  store v9, v4+8 align 3
  call @fail(v4) : (ptr) -> void
  unreachable
fn @other
  sig (i64, i64, i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = icmp.uge v0, v2
  br v3, b2, b1
b1:
  v4 = icmp.uge v1, v2
  br v4, b4, b3
b2: unlikely
  v5 = slotaddr s0
  v6 = iconst.i64 7
  store v6, v5 align 3
  call @fail(v5) : (ptr) -> void
  unreachable
b3:
  v7 = add.i64 v0, v1
  ret v7
b4: unlikely
  v8 = slotaddr s1
  v9 = iconst.i64 8
  store v9, v8 align 3
  call @fail(v8) : (ptr) -> void
  unreachable
)",
    );
    verified(&a);
    let f = text_of(&a, "f");
    assert_eq(count_of(&f, "call @fail"), 1);
    assert_eq(count_of(&f, "slot s"), 1);
    let o = text_of(&a, "other");
    assert_eq(count_of(&o, "call @fail"), 2);
}

// Two branches that take one edge (what `thread` leaves of two edges through a block that only jumps),
// which passes a pointer's `ptrtoint` to a parameter every edge passes one to: the parameter becomes a
// pointer and each edge passes the pointer itself, the shared edge's argument rewritten once
// (`ptr_params`). `@pick` reads through the pointer its two arguments select.
@test
fn a_shared_edges_pointer_argument_is_rewritten_once() {
    let src = M"(lir ptr 8
sym @cell fn global
sym @pick fn global
fn @cell
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = ptradd v0+8
  v4 = ptrtoint.i64 v3
  v5 = ptradd v0+16
  v6 = ptrtoint.i64 v5
  v7 = iconst.i64 0
  v8 = icmp.ne v1, v7
  br v8, b1, b3(v4)
b1:
  v9 = load.ptr v0 align 3
  v10 = load.i64 v9 align 3
  v11 = icmp.ne v10, v7
  br v11, b2, b3(v4)
b2:
  store v2, v0+24 align 3
  jmp b3(v6)
b3(v12: i64):
  v13 = inttoptr.ptr v12
  v14 = load.i64 v13 align 3
  ret v14
fn @pick
  slot s0 size 32 align 3
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = ptradd v2+24
  v4 = iconst.i64 11
  v5 = iconst.i64 22
  store v3, v2 align 3
  store v4, v2+8 align 3
  store v5, v2+16 align 3
  store v1, v2+24 align 3
  v6 = call.i64 @cell(v2, v0, v1) : (ptr, i64, i64) -> i64
  ret v6
)";
    let mut err = String::new();
    let b = lparse::parse(src, &mut err).unwrap();
    let mut a = lparse::parse(src, &mut err).unwrap();
    // The second branch takes the first one's edge into the last block.
    let cell = a.find_symbol("cell");
    let body = a.bodies.index_mut(a.syms[cell as usize].def as usize);
    let mut edge = NONE;
    for i in 0..body.insts.len() {
        if body.insts[i].op == O_BR {
            if edge == NONE {
                edge = body.insts[i].c;
            } else {
                body.insts.index_mut(i).c = edge;
            }
        }
    }
    let none = Vector::<bool>::new();
    lrun::optimize(
        &mut a,
        &none,
        lopt::Config {
            inline: il::NONE_INLINES,
            loops: lu::Budgets {
                peel: 0,
                partial: 0,
                version: 0,
                version_checks: u32::MAX,
                unswitch: 0,
                rotate: 0,
                vector: 0,
                interleave: 0,
                fin: 0,
            },
        },
    );
    verified(&a);
    let a00: [u64; 2] = [0, 0];
    let a10: [u64; 2] = [1, 0];
    let a11: [u64; 2] = [1, 1];
    same_result(&b, &a, "pick", a00[0..2], 11);
    same_result(&b, &a, "pick", a10[0..2], 11);
    same_result(&b, &a, "pick", a11[0..2], 22);
    let text = text_of(&a, "cell");
    assert(text.as_str().find("inttoptr") < 0 && text.as_str().find("ptrtoint") < 0, text.as_str());
}

// A branch on a flag's `xor` with 1 (`!f`) is a branch on the flag, its edges swapped: `@neg` tests its
// `bool` parameter itself and no `xor` is left. A parameter that is no `bool` keeps the `xor` (`@raw`: 2
// gives 3, which is true). Each argument gives what it gave.
@test
fn a_branch_on_a_negated_flag_tests_the_flag() {
    let src = M"(lir ptr 8
sym @neg fn global
sym @raw fn global
sym @run fn global
fn @neg
  sig (i8, ptr) -> i64
  bool p0
b0(v0: i8, v1: ptr):
  v2 = iconst.i8 1
  v3 = xor.i8 v0, v2
  br v3, b1, b2
b1:
  v4 = iconst.i64 7
  store v4, v1 align 3
  ret v4
b2:
  v5 = iconst.i64 9
  ret v5
fn @raw
  sig (i8, ptr) -> i64
b0(v0: i8, v1: ptr):
  v2 = iconst.i8 1
  v3 = xor.i8 v0, v2
  br v3, b1, b2
b1:
  v4 = iconst.i64 7
  store v4, v1 align 3
  ret v4
b2:
  v5 = iconst.i64 9
  ret v5
fn @run
  slot s0 size 8 align 3
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  store v3, v2 align 3
  v4 = trunc.i8 v0
  v5 = icmp.ne v1, v3
  br v5, b1, b2
b1:
  v6 = call.i64 @raw(v4, v2) : (i8, ptr) -> i64
  jmp b3(v6)
b2:
  v7 = call.i64 @neg(v4, v2) : (i8, ptr) -> i64
  jmp b3(v7)
b3(v8: i64):
  v9 = load.i64 v2 align 3
  v10 = add.i64 v8, v9
  ret v10
)";
    let mut err = String::new();
    let b = lparse::parse(src, &mut err).unwrap();
    let mut a = lparse::parse(src, &mut err).unwrap();
    let none = Vector::<bool>::new();
    lrun::optimize(
        &mut a,
        &none,
        lopt::Config {
            inline: il::NONE_INLINES,
            loops: lu::Budgets {
                peel: 0,
                partial: 0,
                version: 0,
                version_checks: u32::MAX,
                unswitch: 0,
                rotate: 0,
                vector: 0,
                interleave: 0,
                fin: 0,
            },
        },
    );
    verified(&a);
    let neg = text_of(&a, "neg");
    assert(neg.as_str().find("xor") < 0 && neg.as_str().find("br v0, ") >= 0, neg.as_str());
    let raw = text_of(&a, "raw");
    assert(raw.as_str().find("xor.i8 v0") >= 0, raw.as_str());
    let n0: [u64; 2] = [0, 0];
    let n1: [u64; 2] = [1, 0];
    let r0: [u64; 2] = [0, 1];
    let r2: [u64; 2] = [2, 1];
    same_result(&b, &a, "run", n0[0..2], 14);
    same_result(&b, &a, "run", n1[0..2], 9);
    same_result(&b, &a, "run", r0[0..2], 14);
    same_result(&b, &a, "run", r2[0..2], 14);
}

// The join of an `||` chain returns its parameter: each side of the chain's last branch returns as a
// return diamond takes it, though the join has other predecessors, and the second range test becomes one
// comparison (`range_placed`): `c - '0' <=u 9 || c - 'a' <=u 5` with no branch.
@test
fn a_range_test_of_an_or_chain_join_is_one_comparison() {
    let src = M"(lir ptr 8
sym @hex fn global
fn @hex
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 48
  v2 = sub.i8 v0, v1
  v3 = iconst.i8 9
  v4 = icmp.ule v2, v3
  v5 = iconst.i8 1
  br v4, b3(v5), b1
b1:
  v6 = iconst.i8 97
  v7 = icmp.uge v0, v6
  v8 = iconst.i8 0
  br v7, b2, b3(v8)
b2:
  v9 = iconst.i8 102
  v10 = icmp.ule v0, v9
  jmp b3(v10)
b3(v11: i8):
  ret v11
)";
    let (b, a) = optimized(src);
    let tt = text_of(&a, "hex");
    let t = tt.as_str();
    assert(t.find(" br ") < 0, tt.as_str());
    assert(t.find("icmp.uge") < 0, tt.as_str());
    let cs: [u64; 10] = [48, 57, 97, 102, 103, 47, 58, 96, 0, 255];
    let want: [u64; 10] = [1, 1, 1, 1, 0, 0, 0, 0, 0, 0];
    for k in 0..10usize {
        let x: [u64; 1] = [cs[k]];
        same_result(&b, &a, "hex", x[0..1], want[k]);
    }
}

// A loop diamond whose arms shift by counts proved below the width in the branching block's scope
// (`gcd_u64` pattern) drops its shift traps and if-converts into selects; a shift guarded only by the
// branch itself, an unguarded `a == b` difference, or a shift fed by a guarded load stays branched.
@test
fn diamond_if_converts_bounded_shifts_and_keeps_unguarded_ones() {
    let (before, after) = optimized(
        M"(lir ptr 8
sym @gcd fn global noinline
sym @guarded_shift fn global noinline
sym @may_eq_diamond fn global noinline
sym @guarded_load_shift fn global noinline
fn @gcd
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 64
  v4 = iconst.i32 0
  v5 = iconst.i32 1
  v6 = iconst.i32 128
  v7 = icmp.eq v0, v2
  br v7, b11, b1
b1:
  v8 = icmp.eq v1, v2
  br v8, b12, b2
b2:
  v9 = ctz.i64 v0
  v10 = ctz.i64 v1
  v11 = icmp.ult v9, v10
  v12 = select.i64 v11, v9, v10
  v13 = lshr.i64 v0, v9
  v14 = lshr.i64 v1, v10
  jmp b3(v13, v14, v4)
b3(v15: i64, v16: i64, v17: i32):
  v18 = icmp.slt v17, v6
  br v18, b4, b13(v15)
b4:
  v19 = icmp.eq v15, v16
  br v19, b13(v15), b5
b5:
  v20 = icmp.ugt v15, v16
  br v20, b6, b8
b6:
  v21 = sub.i64 v15, v16
  v22 = ctz.i64 v21
  v23 = icmp.uge v22, v3
  br v23, b14, b7
b7:
  v24 = lshr.i64 v21, v22
  jmp b10(v24, v16)
b8:
  v25 = sub.i64 v16, v15
  v26 = ctz.i64 v25
  v27 = icmp.uge v26, v3
  br v27, b14, b9
b9:
  v28 = lshr.i64 v25, v26
  jmp b10(v15, v28)
b10(v29: i64, v30: i64):
  v31 = add.i32 v17, v5
  jmp b3(v29, v30, v31)
b11:
  ret v1
b12:
  ret v0
b13(v32: i64):
  v33 = icmp.uge v12, v3
  br v33, b14, b15
b14: cold
  panic "shift"
b15:
  v34 = shl.i64 v32, v12
  ret v34
fn @guarded_shift
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 64
  v3 = iconst.i64 0
  v4 = icmp.ult v1, v2
  br v4, b1, b2
b1:
  v5 = lshr.i64 v0, v1
  jmp b3(v5)
b2:
  jmp b3(v3)
b3(v6: i64):
  ret v6
fn @may_eq_diamond
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ugt v0, v1
  br v2, b1, b2
b1:
  v3 = sub.i64 v0, v1
  v4 = ctz.i64 v3
  v5 = lshr.i64 v3, v4
  jmp b3(v5)
b2:
  v6 = iconst.i64 0
  jmp b3(v6)
b3(v7: i64):
  ret v7
fn @guarded_load_shift
  sig (ptr, i8, i8) -> i8
  ref p0 1 readonly
b0(v0: ptr, v1: i8, v2: i8):
  v3 = iconst.i8 0
  v4 = icmp.ne v2, v3
  br v4, b1, b2
b1:
  v5 = load.i8 v0 align 0 range 3
  v6 = lshr.i8 v1, v5
  jmp b3(v6)
b2:
  jmp b3(v3)
b3(v7: i8):
  ret v7
)",
    );
    let g = text_of(&after, "gcd");
    assert(!g.contains("panic"), g.as_str());
    assert(count_of(&g, "select.i64") >= 3, g.as_str());
    let gs = text_of(&after, "guarded_shift");
    assert(!gs.contains("select"), gs.as_str());
    let me = text_of(&after, "may_eq_diamond");
    assert(!me.contains("select"), me.as_str());
    let gl = text_of(&after, "guarded_load_shift");
    assert(!gl.contains("select"), gl.as_str());
    same_result(&before, &after, "gcd", [48, 18], 6);
    same_result(&before, &after, "gcd", [0, 7], 7);
    same_result(&before, &after, "gcd", [7, 0], 7);
    same_result(&before, &after, "gcd", [1071, 462], 21);
    same_result(&before, &after, "gcd", [17, 13], 1);
    same_result(&before, &after, "gcd", [1u64 << 63, 1u64 << 60], 1u64 << 60);
    same_result(&before, &after, "guarded_shift", [0xFF00, 8], 0xFF);
    same_result(&before, &after, "guarded_shift", [0xFF00, 64], 0);
    same_result(&before, &after, "guarded_shift", [0xFF00, 100], 0);
    same_result(&before, &after, "may_eq_diamond", [20, 12], 1);
    same_result(&before, &after, "may_eq_diamond", [12, 12], 0);
}

// Identical differing parameter pairs in a diamond deduplicate into one select (folding 3+
// sign-extension words into one `ashr`), `trunc+icmp.eq 0` join blocks thread `addo`/`mulo`
// overflow flags directly and fold edge-arg selects, and `ctz(b - a)` reuses `ctz(a - b)`.
@test
fn r2_2_dedup_diamond_sign_select_trunc_thread_and_ctz_sub() {
    let lir = M"(lir ptr 8
sym @slow fn global noinline
sym @sign3 fn global
sym @checked_join fn global
sym @gcd_step fn global
fn @slow
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 99
  v2 = xor.i64 v0, v1
  ret v2
fn @sign3
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 -1
  v3 = icmp.slt v0, v1
  br v3, b1, b2
b1:
  jmp b3(v2, v2, v2)
b2:
  jmp b3(v1, v1, v1)
b3(v4: i64, v5: i64, v6: i64):
  v7 = add.i64 v4, v5
  v8 = add.i64 v7, v6
  ret v8
fn @checked_join
  sig (i64, i64, i8) -> i64
b0(v0: i64, v1: i64, v2: i8):
  v3 = iconst.i8 0
  v4 = iconst.i64 0
  br v2, b2, b1
b1:
  v5, v6 = addo.s.i64 v0, v1
  v7 = select.i64 v6, v4, v5
  v8 = zext.i64 v6
  jmp b3(v8, v7)
b2:
  v9, v10 = mulo.s.i64 v0, v1
  v11 = select.i64 v10, v4, v9
  v12 = zext.i64 v10
  jmp b3(v12, v11)
b3(v13: i64, v14: i64):
  v15 = trunc.i8 v13
  v16 = icmp.eq v15, v3
  br v16, b5, b4
b4:
  v17 = call.i64 @slow(v0) : (i64) -> i64
  ret v17
b5:
  v18 = iconst.i64 1
  v19 = add.i64 v14, v18
  ret v19
fn @gcd_step
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = sub.i64 v0, v1
  v3 = ctz.i64 v2
  v4 = lshr.i64 v2, v3
  v5, v6 = subo.u.i64 v1, v0
  v7 = ctz.i64 v5
  v8 = lshr.i64 v5, v7
  v9 = select.i64 v6, v4, v8
  ret v9
)";
    let (before, after) = optimized(lir);
    let s3 = text_of(&after, "sign3");
    assert(s3.contains("ashr.i64") && !s3.contains("br "), s3.as_str());
    let cj = text_of(&after, "checked_join");
    assert(!cj.contains("trunc.i8") && !cj.contains("select.i64"), cj.as_str());
    let gs = text_of(&after, "gcd_step");
    assert(count_of(&gs, "ctz.i64") == 1, gs.as_str());
    let neg: []u64 = [(-5i64) as u64];
    same_result(&before, &after, "sign3", neg, (-3i64) as u64);
    let pos: []u64 = [5];
    same_result(&before, &after, "sign3", pos, 0);
    let cj1: []u64 = [10, 20, 0];
    same_result(&before, &after, "checked_join", cj1, 31);
    let cj2: []u64 = [10, 20, 1];
    same_result(&before, &after, "checked_join", cj2, 201);
    let cj3: []u64 = [0x7FFFFFFFFFFFFFFFu64, 2, 0];
    same_result(&before, &after, "checked_join", cj3, 0x7FFFFFFFFFFFFFFFu64 ^ 99);
    let g1: []u64 = [48, 16];
    same_result(&before, &after, "gcd_step", g1, 1);
    let g2: []u64 = [16, 48];
    same_result(&before, &after, "gcd_step", g2, 1);
}

// Inside a loop, a compound comparison (`ar > au || (ar == au && r < u)`) selecting 3 values into a
// non-jump join merges via `common_true` and if-converts via `diamond` into 3 selects with no inner
// branch.
@test
fn r2_3_loop_compound_three_select_diamond() {
    let lir = M"(lir ptr 8
sym @sift fn global
fn @sift
  sig (i64, i32, i32, i64, i32, i32) -> i64
b0(v0: i64, v1: i32, v2: i32, v3: i64, v4: i32, v5: i32):
  v6 = iconst.i32 0
  v7 = iconst.i32 1
  jmp b1(v6, v0, v1, v2)
b1(v8: i32, v9: i64, v10: i32, v11: i32):
  v12 = icmp.ult v8, v5
  br v12, b2, b7
b2:
  v13 = icmp.ugt v3, v9
  br v13, b4, b3
b3:
  v14 = icmp.eq v3, v9
  v15 = icmp.ult v4, v10
  v16 = and.i8 v14, v15
  br v16, b4, b5(v9, v10, v11)
b4:
  v17 = add.i32 v11, v7
  jmp b5(v3, v4, v17)
b5(v18: i64, v19: i32, v20: i32):
  v21 = add.i32 v8, v7
  v22 = icmp.ult v21, v5
  br v22, b1(v21, v18, v19, v20), b6
b6:
  v23 = zext.i64 v19
  v24 = zext.i64 v20
  v25 = xor.i64 v18, v23
  v26 = xor.i64 v25, v24
  ret v26
b7:
  ret v9
)";
    let (before, after) = optimized(lir);
    let s = text_of(&after, "sift");
    assert(count_of(&s, "select.") == 3 && s.contains("or.i8"), s.as_str());
    let a1: []u64 = [10, 5, 1, 20, 3, 2];
    same_result(&before, &after, "sift", a1, 20 ^ 3 ^ 2);
    let a2: []u64 = [20, 5, 1, 20, 3, 2];
    same_result(&before, &after, "sift", a2, 20 ^ 3 ^ 2);
    let a3: []u64 = [20, 2, 1, 20, 3, 2];
    same_result(&before, &after, "sift", a3, 20 ^ 2 ^ 1);
}

// Identical cold/rare error tail blocks across multiple branches merge into one shared tail block
// (`dedup_tails`), eliminating duplicate cold call sequences.
@test
fn r3_6b_dedup_tails_merges_identical_cold_error_blocks() {
    let lir = M"(lir ptr 8
sym @fail fn global noinline
sym @f fn global noinline
sym @drive fn global
fn @fail
  sig (i64, i64) -> void
b0(v0: i64, v1: i64):
  panic "fail"
fn @f
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 10
  v4 = icmp.ugt v0, v3
  br v4, b1, b2
b1: unlikely
  v5 = iconst.i64 1
  v6 = iconst.i64 2
  call @fail(v5, v6) : (i64, i64) -> void
  unreachable
b2:
  v7 = icmp.ugt v1, v3
  br v7, b3, b4
b3: unlikely
  v8 = iconst.i64 1
  v9 = iconst.i64 2
  call @fail(v8, v9) : (i64, i64) -> void
  unreachable
b4:
  v10 = icmp.ugt v2, v3
  br v10, b5, b6
b5: unlikely
  v11 = iconst.i64 1
  v12 = iconst.i64 2
  call @fail(v11, v12) : (i64, i64) -> void
  unreachable
b6:
  v13 = add.i64 v0, v1
  v14 = add.i64 v13, v2
  ret v14
fn @drive
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = call.i64 @f(v0, v1, v2) : (i64, i64, i64) -> i64
  ret v3
)";
    let (before, after) = optimized(lir);
    let tf = text_of(&after, "f");
    assert_eq(count_of(&tf, "call @fail"), 1);
    let ok: []u64 = [2, 3, 4];
    same_result(&before, &after, "drive", ok, 9);
}

// `Opt::thread` must not assume a non-boolean `O_BR` condition equals `1` on the true edge.
@test
fn thread_branch_non_boolean_i8_does_not_fold_eq_one() {
    let lir = M"(lir ptr 8
sym @f fn global noinline
sym @drive fn global
fn @f
  sig (i8) -> i64
b0(v0: i8):
  br v0, b1, b2
b1:
  v1 = iconst.i8 1
  v2 = icmp.eq v0, v1
  br v2, b3, b4
b2:
  v3 = iconst.i64 30
  ret v3
b3:
  v4 = iconst.i64 10
  ret v4
b4:
  v5 = iconst.i64 20
  ret v5
fn @drive
  sig (i64) -> i64
b0(v0: i64):
  v1 = trunc.i8 v0
  v2 = call.i64 @f(v1) : (i8) -> i64
  ret v2
)";
    let (before, after) = optimized(lir);
    let a0: []u64 = [0];
    same_result(&before, &after, "drive", a0, 30);
    let a1: []u64 = [1];
    same_result(&before, &after, "drive", a1, 10);
    let a2: []u64 = [2];
    same_result(&before, &after, "drive", a2, 20);
}

// `bit_set` folds >= 3 `icmp.eq` leaves inside an `O_OR` tree that also contains a range test
// (`icmp.uge`) or shares equality leaves with another `O_OR` chain.
@test
fn bit_set_folds_mixed_or_chain_and_shared_leaves() {
    let lir = M"(lir ptr 8
sym @f fn global noinline
sym @drive fn global
fn @f
  sig (i8) -> i64
b0(v0: i8):
  v1 = iconst.i8 16
  v2 = iconst.i8 25
  v3 = iconst.i8 26
  v4 = iconst.i8 39
  v5 = iconst.i8 0
  v6 = iconst.i8 32
  v7 = icmp.eq v0, v1
  v8 = icmp.eq v0, v2
  v9 = icmp.eq v0, v3
  v10 = icmp.eq v0, v4
  v11 = or.i8 v7, v8
  v12 = or.i8 v11, v9
  v13 = or.i8 v12, v10
  v14 = icmp.eq v0, v5
  v15 = icmp.uge v0, v6
  v16 = or.i8 v14, v7
  v17 = or.i8 v16, v8
  v18 = or.i8 v17, v15
  v19 = zext.i64 v13
  v20 = zext.i64 v18
  v21 = iconst.i64 1
  v22 = shl.i64 v20, v21
  v23 = or.i64 v19, v22
  ret v23
fn @drive
  sig (i64) -> i64
b0(v0: i64):
  v1 = trunc.i8 v0
  v2 = call.i64 @f(v1) : (i8) -> i64
  ret v2
)";
    let (before, after) = optimized(lir);
    let tf = text_of(&after, "f");
    assert(count_of(&tf, "lshr.i64") >= 2, "both OR chains fold to bitmask tests");
    let cases: [u64; 8] = [0, 5, 16, 25, 26, 31, 32, 39];
    for x in cases {
        let a: []u64 = [x];
        let want1 = (x == 16 || x == 25 || x == 26 || x == 39) as u64;
        let want2 = (x == 0 || x == 16 || x == 25 || x >= 32) as u64;
        same_result(&before, &after, "drive", a, want1 | want2 << 1);
    }
}

// `merge_exits` must not bitwise-AND a non-0/1 byte branch condition with a 0/1 comparison: an even
// non-zero byte such as 0x76 ('v') has bit 0 == 0, so `0x76 & 1` would wrongly branch as false.
@test
fn merge_exits_keeps_non_bool_branch_condition() {
    let lir = M"(lir ptr 8
sym @f fn global noinline
fn @f
  sig (i8) -> i64
b0(v0: i8):
  v1 = iconst.i8 59
  v2 = iconst.i8 0
  v3 = icmp.eq v0, v1
  v4 = select.i8 v3, v2, v0
  br v4, b1, b3
b1:
  v5 = iconst.i8 33
  v6 = icmp.ne v4, v5
  br v6, b2, b3
b2:
  v7 = iconst.i64 1
  ret v7
b3:
  v8 = iconst.i64 0
  ret v8
)";
    let (before, after) = optimized(lir);
    let tv: []u64 = [0x76];
    let tw: []u64 = [0x77];
    let tb: []u64 = [0x21];
    let tz: []u64 = [0x00];
    let ts: []u64 = [0x3b];
    same_result(&before, &after, "f", tv, 1);
    same_result(&before, &after, "f", tw, 1);
    same_result(&before, &after, "f", tb, 0);
    same_result(&before, &after, "f", tz, 0);
    same_result(&before, &after, "f", ts, 0);
}

// `merge_exits` widens `k -> x` after `join_out` already ran on `k` and turns `s -> x` dead: `x`'s
// `JoinFact` must be invalidated (`JOIN_BAD`) so `join_in` does not prove `v10 != 0` and delete `b6`.
@test
fn merge_exits_invalidates_join_facts() {
    let lir = M"(lir ptr 8
sym @f fn global noinline
fn @f
  sig (i64, i64) -> i64
  slot s0 size 1 align 0
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  jmp b1(v1)
b1(v3: i64):
  v4 = iconst.i64 0
  v5 = icmp.eq v3, v4
  br v5, b2, b4(v3)
b2:
  v6 = iconst.i64 24
  v7 = icmp.ult v0, v6
  br v7, b3, b4(v3)
b3:
  v8 = iconst.i64 8
  jmp b4(v8)
b4(v9: i64):
  v10 = iconst.i64 0
  v11 = icmp.eq v9, v10
  br v11, b6, b5
b5:
  v12 = iconst.i8 0
  store v12, v2 align 0
  jmp b7
b6:
  v13 = iconst.i8 1
  store v13, v2 align 0
  jmp b7
b7:
  v14 = load.i8 v2 align 0
  br v14, b9, b8
b8:
  v15 = iconst.i64 1
  v16 = sub.i64 v9, v15
  jmp b1(v16)
b9:
  ret v9
)";
    let (before, after) = optimized(lir);
    let a0: []u64 = [24, 0];
    let a1: []u64 = [24, 3];
    same_result(&before, &after, "f", a0, 0);
    same_result(&before, &after, "f", a1, 0);
}

// Jump threading pushes live-through join-block parameters down into the decided target block so hot
// preemption-tick edges bypass the join's cancel branch completely.
@test
fn jump_thread_live_through_params() {
    let lir = M"(lir ptr 8
sym @__sc_preempt_check fn global ext
sym @__sc_cancel_tick fn global ext
sym @tick_loop fn global noinline
sym @tick_both_use fn global noinline
fn @tick_loop
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  jmp b1(v1, v2, v2)
b1(v3: i64, v4: i64, v5: i64):
  v6 = icmp.slt v5, v0
  br v6, b2, b7
b2:
  v7 = iconst.i64 1
  v8 = sub.i64 v3, v7
  v9 = iconst.i64 0
  v10 = icmp.eq v8, v9
  v11 = iconst.i32 0
  br v10, b3, b4(v8, v11)
b3: unlikely
  v12 = call.i32 @__sc_preempt_check() : () -> i32
  v13 = call.i32 @__sc_cancel_tick() : () -> i32
  v14 = sext.i64 v12
  jmp b4(v14, v13)
b4(v15: i64, v16: i32):
  v17 = iconst.i32 1
  v18 = icmp.eq v16, v17
  br v18, b5, b6
b5:
  v19 = iconst.i64 -1
  ret v19
b6:
  v20 = add.i64 v4, v5
  v21 = iconst.i64 1
  v22 = add.i64 v5, v21
  jmp b1(v15, v20, v22)
b7:
  v23 = add.i64 v4, v3
  ret v23
fn @tick_both_use
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  jmp b1(v1, v2, v2)
b1(v3: i64, v4: i64, v5: i64):
  v6 = icmp.slt v5, v0
  br v6, b2, b7
b2:
  v7 = iconst.i64 1
  v8 = sub.i64 v3, v7
  v9 = iconst.i64 0
  v10 = icmp.eq v8, v9
  v11 = iconst.i32 0
  br v10, b3, b4(v8, v11)
b3: unlikely
  v12 = call.i32 @__sc_preempt_check() : () -> i32
  v13 = call.i32 @__sc_cancel_tick() : () -> i32
  v14 = sext.i64 v12
  jmp b4(v14, v13)
b4(v15: i64, v16: i32):
  v17 = iconst.i32 1
  v18 = icmp.eq v16, v17
  br v18, b5, b6
b5:
  ret v15
b6:
  v19 = add.i64 v4, v5
  v20 = iconst.i64 1
  v21 = add.i64 v5, v20
  jmp b1(v15, v19, v21)
b7:
  v22 = add.i64 v4, v3
  ret v22
)";
    let (before, after) = optimized(lir);
    let a1: [u64; 2] = [5, 10];
    let a2: [u64; 2] = [5, 2];
    same_result(&before, &after, "tick_loop", a1, 15);
    same_result(&before, &after, "tick_loop", a2, 2055);
    same_result(&before, &after, "tick_both_use", a1, 15);
    same_result(&before, &after, "tick_both_use", a2, 2055);
    // In both functions, the hot decrement branch skips `b4`'s cancel check and passes `tick1` directly
    // to the loop body, eliminating the `(i64, i32)` join block (`b4`) completely so only the cold
    // preempt path tests the cancel flag.
    for nm in ["tick_loop", "tick_both_use"] {
        let tf = text_of(&after, nm);
        assert(!tf.contains(": i32)"), tf.as_str());
    }
}

@test
fn switches_subbyte_bitmap_linear_and_covered_range_eliminate() {
    let none = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 0,
        interleave: 0,
        fin: 0,
    };
    let (b, a) = optimized_split(
        M"(lir ptr 8
sym @bool12 fn global
sym @linear fn global
fn @bool12
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i8 0
  v2 = iconst.i8 1
  switch v0 [0 -> b1(v2), 2 -> b1(v2), 5 -> b1(v2), 9 -> b1(v2), 11 -> b1(v2), 15 -> b1(v2), 20 -> b1(v2), 25 -> b1(v2), 30 -> b1(v2), 35 -> b1(v2), 40 -> b1(v2), 45 -> b1(v2)] else b1(v1)
b1(v3: i8):
  ret v3
fn @linear
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 100
  v3 = iconst.i32 104
  v4 = iconst.i32 108
  v5 = iconst.i32 112
  v6 = iconst.i32 116
  v7 = iconst.i32 120
  v8 = iconst.i32 124
  v9 = iconst.i32 128
  v10 = iconst.i32 132
  switch v0 [10 -> b1(v2), 11 -> b1(v3), 12 -> b1(v4), 13 -> b1(v5), 14 -> b1(v6), 15 -> b1(v7), 16 -> b1(v8), 17 -> b1(v9), 18 -> b1(v10)] else b1(v1)
b1(v11: i32):
  ret v11
)",
        0,
        false,
        il::SPEED,
        none,
        false,
        true,
    );
    let tb = text_of(&a, "bool12");
    assert(!tb.contains("switch") && !tb.contains("br ") && tb.contains("lshr.i64"), tb.as_str());
    let tl = text_of(&a, "linear");
    assert(!tl.contains("switch") && !tl.contains("br ") && tl.contains("shl.i32"), tl.as_str());
    for x in 0..50u64 {
        let xs: [u64; 1] = [x];
        let want_b: u64 = (x == 0 || x == 2 || x == 5 || x == 9 || x == 11 || x == 15 || x == 20 || x == 25 || x == 30 || x == 35 || x == 40 || x == 45) as u64;
        same_result(&b, &a, "bool12", xs, want_b);
        let want_l: u64 = if x >= 10 && x <= 18 {
            100 + 4 * (x - 10)
        } else {
            0
        };
        same_result(&b, &a, "linear", xs, want_l);
    }
}

// Regression test: `param_cycles` sets `prepl[p] = v` before the walk visits `v`'s definition; when the
// walk later forwards `v` (`repl[v] = w`), `Opt::val(p)` must follow `prepl -> repl` transitively so uses
// of `p` take `w` instead of keeping a dangling load of a dead-stored slot `v`.
@test
fn param_cycles_follows_forwarded_load_replacement() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i32, i64) -> i64
  slot s0 size 8 align 3
b0(v0: i32, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i32 31
  v4 = iconst.i32 29
  v5 = iconst.i64 0
  store v1, v2 align 3
  v6 = load.i64 v2 align 3
  v7 = icmp.eq v0, v3
  br v7, b3(v7, v5, v6), b1
b1:
  v8 = icmp.eq v0, v4
  br v8, b2, b3(v8, v5, v6)
b2:
  v9 = icmp.ne v6, v5
  jmp b3(v9, v5, v6)
b3(v10: i8, v11: i64, v12: i64):
  v13 = select.i64 v10, v11, v12
  ret v13
)";
    let (before, after) = optimized(lir);
    verified(&after);
    let tf = text_of(&after, "f");
    assert(!tf.contains("slot "), tf.as_str());
    let a0: []u64 = [20, 2032];
    same_result(&before, &after, "f", a0, 2032);
    let a1: []u64 = [31, 2032];
    same_result(&before, &after, "f", a1, 0);
    let a2: []u64 = [29, 2032];
    same_result(&before, &after, "f", a2, 0);
    let a3: []u64 = [29, 0];
    same_result(&before, &after, "f", a3, 0);
}

@test
fn val_param_cycle_forwarded_load() {
    let lir = M"(lir ptr 8
sym @pick_i64 fn global
sym @param_cycle_forwarded_load fn global
fn @pick_i64
  sig (i8, i64, i64) -> i64
  bool p0
b0(v0: i8, v1: i64, v2: i64):
  br v0, b1(v1), b1(v2)
b1(v3: i64):
  ret v3
fn @param_cycle_forwarded_load
  sig (i8, i64) -> i64
  bool p0
  slot s0 size 8 align 3
b0(v0: i8, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  store v1, v2 align 3
  v4 = load.i64 v2 align 3
  v5 = call.i64 @pick_i64(v0, v3, v4) : (i8, i64, i64) -> i64
  ret v5
)";
    let (before, after) = optimized(lir);
    verified(&after);
    let f_args: []u64 = [0, 2056];
    same_result(&before, &after, "param_cycle_forwarded_load", f_args, 2056);
    let t_args: []u64 = [1, 2056];
    same_result(&before, &after, "param_cycle_forwarded_load", t_args, 0);
}

@test
fn nonzero_add_zext_threads_past_zero_check() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @ext fn global
sym @probe fn global
fn @probe
  sig (i32, i32) -> i64
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i64 0
  v4 = iconst.i64 3
  v5 = iconst.i64 2
  v6 = zext.i64 v0
  v7 = add.i64 v6, v4
  v8 = icmp.ne v1, v2
  br v8, b1, b2
b1:
  v9 = add.i64 v7, v5
  jmp b3(v9)
b2:
  v10 = call.i64 @ext(v7) : (i64) -> i64
  jmp b3(v10)
b3(v11: i64):
  v12 = icmp.ne v11, v3
  br v12, b4, b5
b4:
  v13 = add.i64 v11, v4
  ret v13
b5:
  ret v3
)",
    );
    verified(&a);
    let t = text_of(&a, "probe");
    // `b1` (`zext(u32) + 3 + 2`) is provably nonzero and must thread past the `!= 0` check straight to
    // the return-add block, collapsing `b3` into `b2` (5 blocks `b0..b4` instead of 6).
    assert(!t.contains("b5:"), t.as_str());
    assert(t.contains("v11 = icmp.ne v10, v4"), t.as_str());
    let _ = b;
}

// A dominating `(v & k) == c` branch records `k & ~c` as known-zero bits on `v` (`order_facts` -> `note_kzero`),
// folding dominated bit-tests (`v & m`), redundant masks (`v & ~zero_bits`), and impossible equalities (`v == d`).
@test
fn branch_known_zero_folds_dominated_masks_and_eq() {
    let text = M"(lir ptr 8
sym @zero_branch fn global
sym @partial_branch fn global
fn @zero_branch
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 3221225472
  v2 = and.i32 v0, v1
  v3 = iconst.i32 0
  v4 = icmp.eq v2, v3
  br v4, b1, b4
b1:
  v5 = iconst.i32 4294967295
  v6 = icmp.eq v0, v5
  br v6, b2, b3
b2:
  v7 = iconst.i32 99
  ret v7
b3:
  v8 = iconst.i32 2147483648
  v9 = and.i32 v0, v8
  v10 = iconst.i32 2147483647
  v11 = and.i32 v0, v10
  v12 = add.i32 v9, v11
  ret v12
b4:
  v13 = iconst.i32 7
  ret v13
fn @partial_branch
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 3221225472
  v2 = and.i32 v0, v1
  v3 = iconst.i32 1073741824
  v4 = icmp.eq v2, v3
  br v4, b1, b2
b1:
  v5 = iconst.i32 2147483648
  v6 = and.i32 v0, v5
  v7 = iconst.i32 2147483647
  v8 = and.i32 v0, v7
  v9 = add.i32 v6, v8
  ret v9
b2:
  v10 = iconst.i32 11
  ret v10
)";
    let (before, after) = optimized(text);
    let inputs: [u64; 5] = [0u64, 42u64, 0x40000005u64, 0x80000009u64, 0xFFFFFFFFu64];
    let want_zero: [u64; 5] = [0u64, 42u64, 7u64, 7u64, 7u64];
    let want_part: [u64; 5] = [11u64, 11u64, 0x40000005u64, 11u64, 11u64];
    for q in 0..5usize {
        let args: [u64; 1] = [inputs[q]];
        same_result(&before, &after, "zero_branch", args[0..1], want_zero[q]);
        same_result(&before, &after, "partial_branch", args[0..1], want_part[q]);
    }
    let zt = text_of(&after, "zero_branch");
    assert(!zt.contains("4294967295"), zt.as_str());
    assert(!zt.contains("2147483647"), zt.as_str());
    assert(!zt.contains("add.i32"), zt.as_str());
    let pt = text_of(&after, "partial_branch");
    assert(!pt.contains("2147483647"), pt.as_str());
    assert(!pt.contains("add.i32"), pt.as_str());
}

// Variable-vs-variable comparisons implied by dominating branches (including across a diamond and
// through a `zext` in the join block) jump-thread so redundant post-loop exit checks fold away.
@test
fn implied_icmp_threads_loop_exit_comparison() {
    let src = M"(lir ptr 8
sym @scan fn global
fn @scan
  sig (i32, i64, i32) -> i64
b0(v0: i32, v1: i64, v2: i32):
  v3 = zext.i64 v0
  v4 = icmp.ult v3, v1
  br v4, b1, b6
b1:
  v5 = iconst.i32 0
  v6 = icmp.eq v2, v5
  br v6, b2, b3
b2:
  jmp b3
b3:
  v7 = iconst.i32 1
  v8 = icmp.eq v2, v7
  br v8, b4(v0), b5(v0)
b4(v9: i32):
  v10 = iconst.i32 1
  v11 = add.i32 v9, v10
  v12 = zext.i64 v11
  v13 = icmp.ult v12, v1
  br v13, b8, b5(v11)
b5(v14: i32):
  v15 = zext.i64 v14
  v16 = icmp.ult v15, v1
  br v16, b7, b6
b6:
  v17 = iconst.i64 99
  ret v17
b7:
  v18 = zext.i64 v14
  ret v18
b8:
  jmp b5(v11)
)";
    let (before, after) = optimized(src);
    let a0: [u64; 3] = [2u64, 5u64, 0u64];
    let a1: [u64; 3] = [2u64, 5u64, 1u64];
    let a2: [u64; 3] = [4u64, 5u64, 1u64];
    let a3: [u64; 3] = [5u64, 5u64, 0u64];
    same_result(&before, &after, "scan", a0[0..3], 2u64);
    same_result(&before, &after, "scan", a1[0..3], 3u64);
    same_result(&before, &after, "scan", a2[0..3], 99u64);
    same_result(&before, &after, "scan", a3[0..3], 99u64);
    // Only the two original `icmp.ult` checks remain (`b0` and `b4`); the redundant `b5` check threads away.
    let sbody = &after.bodies[after.syms[after.find_symbol("scan") as usize].def as usize];
    let mut n_ult: u32 = 0;
    for i in 0..sbody.insts.len() {
        let t = sbody.insts[i];
        if t.op == O_ICMP && t.aux == C_ULT {
            n_ult += 1;
        }
    }
    assert(n_ult == 2, text_of(&after, "scan").as_str());
}

@test
fn bit_set_folds_two_leaf_adjacent_and_one_bit_diff() {
    let src = M"(lir ptr 8
sym @adj fn global
sym @bit1 fn global
sym @zero1_ne fn global
fn @adj
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 23
  v2 = iconst.i8 24
  v3 = icmp.eq v0, v1
  v4 = icmp.eq v0, v2
  v5 = or.i8 v3, v4
  ret v5
fn @bit1
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 65
  v2 = iconst.i8 97
  v3 = icmp.eq v0, v1
  v4 = icmp.eq v0, v2
  v5 = or.i8 v3, v4
  ret v5
fn @zero1_ne
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 0
  v2 = iconst.i8 1
  v3 = icmp.ne v0, v1
  v4 = icmp.ne v0, v2
  v5 = and.i8 v3, v4
  ret v5
)";
    let (before, after) = optimized(src);
    for x in [0u64, 1, 2, 22, 23, 24, 25, 64, 65, 66, 96, 97, 98, 255] {
        let a: [u64; 1] = [x];
        same_result(
            &before,
            &after,
            "adj",
            a[0..1],
            if x == 23 || x == 24 {
                1
            } else {
                0
            },
        );
        same_result(
            &before,
            &after,
            "bit1",
            a[0..1],
            if x == 65 || x == 97 {
                1
            } else {
                0
            },
        );
        same_result(
            &before,
            &after,
            "zero1_ne",
            a[0..1],
            if x != 0 && x != 1 {
                1
            } else {
                0
            },
        );
    }
    assert(text_of(&after, "adj").as_str().contains("icmp.ule"), text_of(&after, "adj").as_str());
    assert(!text_of(&after, "adj").as_str().contains("or.i8"), text_of(&after, "adj").as_str());
    assert(text_of(&after, "bit1").as_str().contains("or.i8"), text_of(&after, "bit1").as_str());
    assert(text_of(&after, "zero1_ne").as_str().contains("icmp.ugt"), text_of(&after, "zero1_ne").as_str());
    assert(!text_of(&after, "zero1_ne").as_str().contains("and.i8"), text_of(&after, "zero1_ne").as_str());
}

// When `pk.ccmp` is enabled, `merge_exits` clones one cheap integer ALU op (`sub`) from `s` into `k` so
// `cand < ip && (ip - cand) <= w` fuses into one conditional-compare branch (`subs + ccmp`).
@test
fn merge_exits_clones_cheap_alu_for_ccmp() {
    let src = M"(lir ptr 8
sym @probe fn global
fn @probe
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = icmp.ult v0, v1
  br v3, b1, b3
b1:
  v4 = sub.i64 v1, v0
  v5 = icmp.ule v4, v2
  br v5, b2(v4), b3
b2(v6: i64):
  v7 = iconst.i64 1
  v8 = add.i64 v6, v7
  ret v8
b3:
  v9 = iconst.i64 0
  ret v9
)";
    let mut err = String::new();
    let before = lparse::parse(src, &mut err).unwrap();
    let mut with_ccmp = lparse::parse(src, &mut err).unwrap();
    with_ccmp.ccmp = true;
    let mut no_ccmp = lparse::parse(src, &mut err).unwrap();
    no_ccmp.ccmp = false;
    let none = Vector::<bool>::new();
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 0,
        interleave: 0,
        fin: 0,
    };
    lrun::optimize(&mut with_ccmp, &none, lopt::Config { inline: il::SPEED, loops: bu });
    lrun::optimize(&mut no_ccmp, &none, lopt::Config { inline: il::SPEED, loops: bu });
    verified(&with_ccmp);
    verified(&no_ccmp);
    let tc = text_of(&with_ccmp, "probe");
    assert(tc.contains("and.i8"), tc.as_str());
    let tn = text_of(&no_ccmp, "probe");
    assert(!tn.contains("and.i8"), tn.as_str());
    let hit: [u64; 3] = [10, 25, 32];
    let too_far: [u64; 3] = [10, 60, 32];
    let ge: [u64; 3] = [30, 25, 32];
    same_result(&before, &with_ccmp, "probe", hit[0..3], 16);
    same_result(&before, &with_ccmp, "probe", too_far[0..3], 0);
    same_result(&before, &with_ccmp, "probe", ge[0..3], 0);
}
