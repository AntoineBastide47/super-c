// LIR loop versioning, bounds/range/offset checks, overflow-check hoisting,
// and runtime overlap/no-alias guard tests.
import tests::codegen::lir_loops_test::helpers as *;
import lir::ir as *;
import lir::verify as verify;
import lir::parse as lparse;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;

// `i <u len` checks on the counter of a loop that runs while `i <u n` hold wherever `i <u min(n, len)`:
// a loop that sums gets a copy without them that runs to that bound (a select of the two), then the loop
// with the checks at its end where `len <u n`, whose check fails there: its back edge is unreachable.
// With `n` past `len` it panics as before, after the same iterations.
@test
fn bounds_checks_clip_a_reduction() {
    let src = M"(lir ptr 8
sym @sum fn global
fn @sum
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v0
  br v6, b2, b5
b2:
  v7 = icmp.ult v4, v1
  br v7, b3, b4
b3:
  v8 = add.i64 v5, v4
  v9 = add.i64 v4, v3
  jmp b1(v9, v8)
b4: cold
  panic "index out of bounds"
b5:
  ret v5
)";
    let (b, a) = optimized(src, VERSION);
    let t = text_of(&a, "sum");
    assert(
        t.contains("select.i64") && t.contains("unreachable") && !t.contains("icmp.ule") && count(&t, "panic") == 1,
        t.as_str(),
    );
    let fits: []u64 = [5, 10];
    same_outcome(&b, &a, "sum", fits, 10, false);
    let exact: []u64 = [5, 5];
    same_outcome(&b, &a, "sum", exact, 10, false);
    let past: []u64 = [5, 3];
    same_outcome(&b, &a, "sum", past, 0, true);
    let none: []u64 = [0, 0];
    same_outcome(&b, &a, "sum", none, 0, false);
}

// A value of the loop that only the failure path reads (a panic message's slot) leaves through the
// normal exit too once the loop is closed, but no final value replaces it there: no round spins on that
// change the walk takes back, and the checks clip the loop. A loop entered where a guard `n <=u
// len` holds is no versioned copy with checks: its signed counter's checks version too.
@test
fn values_only_a_failure_path_reads_leave_the_checks_to_versioning() {
    let src = M"(lir ptr 8
sym @report fn global noinline
sym @sum fn global
sym @signed fn global
fn @report
  sig (ptr) -> void
b0(v0: ptr):
  panic "index out of bounds"
fn @sum
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 7
  jmp b1(v2, v2)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b5
b2:
  v8 = slotaddr s0
  v9 = icmp.ult v5, v1
  br v9, b3, b4
b3:
  v10 = xor.i64 v6, v5
  v11 = add.i64 v5, v3
  jmp b1(v11, v10)
b4: cold
  store v4, v8 align 3
  call @report(v8) : (ptr) -> void
  unreachable
b5:
  ret v6
fn @signed
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.ule v0, v1
  br v4, b1, b6
b1:
  jmp b2(v2, v2)
b2(v5: i64, v6: i64):
  v7 = icmp.slt v5, v0
  br v7, b3, b5
b3:
  v8 = icmp.ult v5, v1
  br v8, b4, b7
b4:
  v9 = add.i64 v6, v5
  v10 = add.i64 v5, v3
  jmp b2(v10, v9)
b5:
  ret v6
b6:
  ret v2
b7: cold
  panic "index out of bounds"
)";
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 200,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 0,
        interleave: 0,
        fin: 200,
    };
    let (b, a) = optimized(src, bu);
    let t = text_of(&a, "sum");
    assert(t.contains("select.i64") && count(&t, "call @report") == 1, t.as_str());
    let fits: []u64 = [5, 10];
    same_outcome(&b, &a, "sum", fits, 4, false);
    let past: []u64 = [5, 3];
    same_outcome(&b, &a, "sum", past, 0, true);
    let none: []u64 = [0, 0];
    same_outcome(&b, &a, "sum", none, 0, false);
    let s = text_of(&a, "signed");
    assert(!s.contains("panic"), s.as_str());
    let inside: []u64 = [5, 10];
    same_outcome(&b, &a, "signed", inside, 10, false);
    let outside: []u64 = [10, 5];
    same_outcome(&b, &a, "signed", outside, 0, false);
}

// A check of `i - 1 <u len` of a counter from 1 by 1 versions under `n <=u len + 1` (every `i` is at least
// 1); one of a counter from 0 does not (its first `i - 1` wraps); one of `(i + c) - 1`, `c` from before
// the loop, versions as `i + (c - 1)`, wrapping or not: with the checked copy, or (where the walk first
// makes the sum `i + (c - 1)` in the loop) clipped to the iteration that fails, both with a block the
// guard makes unlikely. Each panics or sums as before.
@test
fn checks_of_a_counter_less_a_constant_version() {
    let src = M"(lir ptr 8
sym @neg fn global
sym @zero fn global
sym @base fn global
fn @neg
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 0
  jmp b1(v2, v3)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v0
  br v6, b2, b5
b2:
  v7 = sub.i64 v4, v2
  v8 = icmp.ult v7, v1
  br v8, b3, b4
b3:
  v9 = add.i64 v5, v7
  v10 = add.i64 v4, v2
  jmp b1(v10, v9)
b4: cold
  panic "index out of bounds"
b5:
  ret v5
fn @zero
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 0
  jmp b1(v3, v3)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v0
  br v6, b2, b5
b2:
  v7 = sub.i64 v4, v2
  v8 = icmp.ult v7, v1
  br v8, b3, b4
b3:
  v9 = add.i64 v5, v4
  v10 = add.i64 v4, v2
  jmp b1(v10, v9)
b4: cold
  panic "index out of bounds"
b5:
  ret v5
fn @base
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 1
  v4 = iconst.i64 0
  jmp b1(v4, v4)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b5
b2:
  v8 = add.i64 v2, v5
  v9 = sub.i64 v8, v3
  v10 = icmp.ult v9, v1
  br v10, b3, b4
b3:
  v11 = add.i64 v6, v5
  v12 = add.i64 v5, v3
  jmp b1(v12, v11)
b4: cold
  panic "index out of bounds"
b5:
  ret v6
)";
    let (b, a) = optimized(src, VERSION);
    assert(text_of(&a, "neg").contains("novec"), text_of(&a, "neg").as_str());
    assert(!text_of(&a, "zero").contains("novec"), text_of(&a, "zero").as_str());
    assert(text_of(&a, "base").contains("unlikely"), text_of(&a, "base").as_str());
    let fits: []u64 = [6, 5];
    same_outcome(&b, &a, "neg", fits, 10, false);
    let past: []u64 = [7, 5];
    same_outcome(&b, &a, "neg", past, 0, true);
    let none: []u64 = [0, 0];
    same_outcome(&b, &a, "neg", none, 0, false);
    let first: []u64 = [3, 10];
    same_outcome(&b, &a, "zero", first, 0, true);
    let inside: []u64 = [4, 10, 3];
    same_outcome(&b, &a, "base", inside, 6, false);
    let over: []u64 = [5, 6, 3];
    same_outcome(&b, &a, "base", over, 0, true);
    let wraps: []u64 = [4, 10, 0];
    same_outcome(&b, &a, "base", wraps, 0, true);
    let low: []u64 = [4, 10, 1];
    same_outcome(&b, &a, "base", low, 6, false);
}

// A check of `i + c`, `c` from before the loop, of a counter from 3 versions, and from 0 it versions as
// the loop clipped to the iteration that fails. From 3, with `c` past `len` (`c` wraps: -3), `i + c` is
// below `len` again: the loop runs to its end as before, the clip would have taken its first iteration
// for one that fails. So would it for `i + 5` from -2, which wraps to 3. Under a constant exit bound
// (16) no `i + 1` wraps: from any start, the loop is clipped.
@test
fn checks_of_a_counter_plus_a_value_clip_only_where_no_sum_wraps() {
    let src = M"(lir ptr 8
sym @three fn global
sym @zero fn global
sym @far fn global
sym @bound fn global
fn @three
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 1
  v4 = iconst.i64 3
  v5 = iconst.i64 0
  jmp b1(v4, v5)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v0
  br v8, b2, b5
b2:
  v9 = add.i64 v6, v2
  v10 = icmp.ult v9, v1
  br v10, b3, b4
b3:
  v11 = add.i64 v7, v9
  v12 = add.i64 v6, v3
  jmp b1(v12, v11)
b4: cold
  panic "index out of bounds"
b5:
  ret v7
fn @zero
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 1
  v4 = iconst.i64 0
  jmp b1(v4, v4)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b5
b2:
  v8 = add.i64 v5, v2
  v9 = icmp.ult v8, v1
  br v9, b3, b4
b3:
  v10 = add.i64 v6, v8
  v11 = add.i64 v5, v3
  jmp b1(v11, v10)
b4: cold
  panic "index out of bounds"
b5:
  ret v6
fn @far
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 -2
  v4 = iconst.i64 5
  v5 = iconst.i64 0
  jmp b1(v3, v5)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v0
  br v8, b2, b5
b2:
  v9 = add.i64 v6, v4
  v10 = icmp.ult v9, v1
  br v10, b3, b4
b3:
  v11 = add.i64 v7, v9
  v12 = add.i64 v6, v2
  jmp b1(v12, v11)
b4: cold
  panic "index out of bounds"
b5:
  ret v7
fn @bound
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 16
  v4 = iconst.i64 0
  jmp b1(v0, v4)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v3
  br v7, b2, b5
b2:
  v8 = add.i64 v5, v2
  v9 = icmp.ult v8, v1
  br v9, b3, b4
b3:
  v10 = add.i64 v6, v8
  jmp b1(v8, v10)
b4: cold
  panic "index out of bounds"
b5:
  ret v6
)";
    let (b, a) = optimized(src, VERSION);
    assert(text_of(&a, "bound").contains("unreachable"), text_of(&a, "bound").as_str());
    let room: []u64 = [3, 17];
    same_outcome(&b, &a, "bound", room, 130, false);
    let short: []u64 = [3, 16];
    same_outcome(&b, &a, "bound", short, 0, true);
    let none: []u64 = [20, 5];
    same_outcome(&b, &a, "bound", none, 0, false);
    let early: []u64 = [0, 10];
    same_outcome(&b, &a, "bound", early, 0, true);
    let far: []u64 = [18446744073709551615, 10];
    same_outcome(&b, &a, "far", far, 3, false);
    assert(text_of(&a, "three").contains("novec"), text_of(&a, "three").as_str());
    assert(text_of(&a, "zero").contains("unreachable"), text_of(&a, "zero").as_str());
    let wraps: []u64 = [60, 64, 18446744073709551613];
    same_outcome(&b, &a, "three", wraps, 1596, false);
    let past: []u64 = [70, 64, 18446744073709551613];
    same_outcome(&b, &a, "three", past, 0, true);
    let fits: []u64 = [50, 64, 10];
    same_outcome(&b, &a, "three", fits, 1692, false);
    let over: []u64 = [60, 64, 10];
    same_outcome(&b, &a, "three", over, 0, true);
    let first: []u64 = [5, 3, 18446744073709551615];
    same_outcome(&b, &a, "zero", first, 0, true);
    let inside: []u64 = [3, 10, 2];
    same_outcome(&b, &a, "zero", inside, 9, false);
    let ends: []u64 = [4, 5, 2];
    same_outcome(&b, &a, "zero", ends, 0, true);
}

// A check of an index its form bounds, whatever the counter (`capped`), versions on that bound below
// `len`: `(i * x) & 15` on `15 <u len`, `i & m` on `m <u len`, `i % m` on `m <=u len`, `i % 10` divided by
// its multiplier on `9 <u len`, also under a `!=` exit test with no check of the counter. A multiplier
// that is not the quotient's keeps its checks. Where the guard fails the loop with the checks runs: it
// panics at an index past `len` only.
@test
fn checks_of_an_index_its_form_bounds_version() {
    let src = M"(lir ptr 8
sym @mask fn global
sym @inv fn global
sym @rem fn global
sym @div fn global
sym @wrong fn global
sym @ne fn global
fn @mask
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 15
  v6 = iconst.i64 10
  v7 = iconst.i64 -3689348814741910323
  v8 = iconst.i64 3
  v9 = iconst.i64 -3689348814741910528
  jmp b1(v3, v3)
b1(v10: i64, v11: i64):
  v12 = icmp.ult v10, v1
  br v12, b2, b5
b2:
  v13 = mul.i64 v10, v2
  v14 = and.i64 v13, v5
  v15 = add.i64 v14, v3
  v16 = add.i64 v15, v3
  v17 = icmp.ult v16, v0
  br v17, b3, b4
b3:
  v18 = add.i64 v11, v16
  v19 = add.i64 v10, v4
  jmp b1(v19, v18)
b4: cold
  panic "index out of bounds"
b5:
  ret v11
fn @inv
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 15
  v6 = iconst.i64 10
  v7 = iconst.i64 -3689348814741910323
  v8 = iconst.i64 3
  v9 = iconst.i64 -3689348814741910528
  jmp b1(v3, v3)
b1(v10: i64, v11: i64):
  v12 = icmp.ult v10, v1
  br v12, b2, b5
b2:
  v13 = add.i64 v10, v3
  v14 = add.i64 v13, v3
  v15 = add.i64 v14, v3
  v16 = and.i64 v15, v2
  v17 = icmp.ult v16, v0
  br v17, b3, b4
b3:
  v18 = add.i64 v11, v16
  v19 = add.i64 v10, v4
  jmp b1(v19, v18)
b4: cold
  panic "index out of bounds"
b5:
  ret v11
fn @rem
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 15
  v6 = iconst.i64 10
  v7 = iconst.i64 -3689348814741910323
  v8 = iconst.i64 3
  v9 = iconst.i64 -3689348814741910528
  jmp b1(v3, v3)
b1(v10: i64, v11: i64):
  v12 = icmp.ult v10, v1
  br v12, b2, b5
b2:
  v13 = add.i64 v10, v3
  v14 = add.i64 v13, v3
  v15 = add.i64 v14, v3
  v16 = urem.i64 v15, v2
  v17 = icmp.ult v16, v0
  br v17, b3, b4
b3:
  v18 = add.i64 v11, v16
  v19 = add.i64 v10, v4
  jmp b1(v19, v18)
b4: cold
  panic "index out of bounds"
b5:
  ret v11
fn @div
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 15
  v6 = iconst.i64 10
  v7 = iconst.i64 -3689348814741910323
  v8 = iconst.i64 3
  v9 = iconst.i64 -3689348814741910528
  jmp b1(v3, v3)
b1(v10: i64, v11: i64):
  v12 = icmp.ult v10, v1
  br v12, b2, b5
b2:
  v13 = mulhu.i64 v10, v7
  v14 = lshr.i64 v13, v8
  v15 = mul.i64 v14, v6
  v16 = sub.i64 v10, v15
  v17 = icmp.ult v16, v0
  br v17, b3, b4
b3:
  v18 = add.i64 v11, v16
  v19 = add.i64 v10, v4
  jmp b1(v19, v18)
b4: cold
  panic "index out of bounds"
b5:
  ret v11
fn @wrong
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 15
  v6 = iconst.i64 10
  v7 = iconst.i64 -3689348814741910323
  v8 = iconst.i64 3
  v9 = iconst.i64 -3689348814741910528
  jmp b1(v3, v3)
b1(v10: i64, v11: i64):
  v12 = icmp.ult v10, v1
  br v12, b2, b5
b2:
  v13 = mulhu.i64 v10, v9
  v14 = lshr.i64 v13, v8
  v15 = mul.i64 v14, v6
  v16 = sub.i64 v10, v15
  v17 = icmp.ult v16, v0
  br v17, b3, b4
b3:
  v18 = add.i64 v11, v16
  v19 = add.i64 v10, v4
  jmp b1(v19, v18)
b4: cold
  panic "index out of bounds"
b5:
  ret v11
fn @ne
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 15
  v6 = iconst.i64 10
  v7 = iconst.i64 -3689348814741910323
  v8 = iconst.i64 3
  v9 = iconst.i64 -3689348814741910528
  jmp b1(v3, v3)
b1(v10: i64, v11: i64):
  v12 = icmp.ne v10, v1
  br v12, b2, b5
b2:
  v13 = mul.i64 v10, v2
  v14 = and.i64 v13, v5
  v15 = add.i64 v14, v3
  v16 = add.i64 v15, v3
  v17 = icmp.ult v16, v0
  br v17, b3, b4
b3:
  v18 = add.i64 v11, v16
  v19 = add.i64 v10, v4
  jmp b1(v19, v18)
b4: cold
  panic "index out of bounds"
b5:
  ret v11
)";
    let (b, a) = optimized(src, VERSION);
    for f in ["mask", "inv", "rem", "div", "ne"] {
        let t = text_of(&a, f);
        assert(t.contains("novec"), t.as_str());
    }
    let w = text_of(&a, "wrong");
    assert(!w.contains("novec"), w.as_str());
    // (len, n, x).
    let fits: []u64 = [16, 40, 7];
    same_as(&b, &a, "mask", fits);
    let short: []u64 = [15, 40, 7];
    same_outcome(&b, &a, "mask", short, 0, true);
    let zero: []u64 = [15, 40, 0];
    same_outcome(&b, &a, "mask", zero, 0, false);
    let below: []u64 = [8, 20, 7];
    same_as(&b, &a, "inv", below);
    let at: []u64 = [8, 20, 8];
    same_outcome(&b, &a, "inv", at, 0, true);
    let top: []u64 = [5, 3, 0xFFFF_FFFF_FFFF_FFFF];
    same_outcome(&b, &a, "inv", top, 3, false);
    let whole: []u64 = [5, 20, 5];
    same_outcome(&b, &a, "rem", whole, 40, false);
    let past: []u64 = [5, 20, 6];
    same_outcome(&b, &a, "rem", past, 0, true);
    let few: []u64 = [5, 4, 6];
    same_outcome(&b, &a, "rem", few, 6, false);
    let ten: []u64 = [10, 25, 0];
    same_outcome(&b, &a, "div", ten, 100, false);
    let nine: []u64 = [9, 25, 0];
    same_outcome(&b, &a, "div", nine, 0, true);
    // Its remainder of 10 is 10.
    same_outcome(&b, &a, "wrong", ten, 0, true);
    same_as(&b, &a, "ne", fits);
    same_outcome(&b, &a, "ne", short, 0, true);
}

// With `version_checks` 1 (`-O2`) a loop with one bounds check versions and a loop with two keeps both,
// also two into one failure block (one test against the least of the lengths); with no limit (`-O3`) all
// version. Each sums or panics as before.
@test
fn versioning_takes_loops_of_at_most_its_number_of_checks() {
    let src = M"(lir ptr 8
sym @one fn global
sym @two fn global
sym @merged fn global
fn @one
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v1
  br v6, b2, b4
b2:
  v7 = icmp.ult v4, v0
  br v7, b3, b5
b3:
  v8 = add.i64 v5, v4
  v9 = add.i64 v4, v3
  jmp b1(v9, v8)
b4:
  ret v5
b5: cold
  panic "index out of bounds"
fn @two
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v1
  br v7, b2, b5
b2:
  v8 = icmp.ult v5, v0
  br v8, b3, b6
b3:
  v9 = icmp.ult v5, v2
  br v9, b4, b7
b4:
  v10 = add.i64 v6, v5
  v11 = add.i64 v5, v4
  jmp b1(v11, v10)
b5:
  ret v6
b6: cold
  panic "index out of bounds"
b7: cold
  panic "second index out of bounds"
fn @merged
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v1
  br v7, b2, b5
b2:
  v8 = icmp.ult v5, v0
  br v8, b3, b6
b3:
  v9 = icmp.ult v5, v2
  br v9, b4, b6
b4:
  v10 = add.i64 v6, v5
  v11 = add.i64 v5, v4
  jmp b1(v11, v10)
b5:
  ret v6
b6: cold
  panic "index out of bounds"
)";
    // A loop that versions (or clips) differs from the one no versioning budget leaves.
    let mut bu = VERSION;
    bu.version_checks = 1;
    let (b, a) = optimized(src, bu);
    let mut off = VERSION;
    off.version = 0;
    let (_, none) = optimized(src, off);
    let (_, all) = optimized(src, VERSION);
    let o = text_of(&a, "one");
    assert(o.as_str() != text_of(&none, "one").as_str(), o.as_str());
    let t = text_of(&a, "two");
    assert(t.as_str() == text_of(&none, "two").as_str(), t.as_str());
    let t2 = text_of(&all, "two");
    assert(t2.as_str() != text_of(&none, "two").as_str(), t2.as_str());
    // Two checks into one failure block, one test against the least of the lengths (`bound_min`, made
    // before the loop): two checks.
    let m = text_of(&a, "merged");
    assert(m.as_str() == text_of(&none, "merged").as_str(), m.as_str());
    let m2 = text_of(&all, "merged");
    assert(m2.as_str() != text_of(&none, "merged").as_str(), m2.as_str());
    let fits: []u64 = [5, 5];
    same_outcome(&b, &a, "one", fits, 10, false);
    let past: []u64 = [4, 5];
    same_outcome(&b, &a, "one", past, 0, true);
    let both: []u64 = [5, 5, 6];
    same_outcome(&b, &a, "two", both, 10, false);
    let second: []u64 = [6, 5, 4];
    same_outcome(&b, &a, "two", second, 0, true);
    same_outcome(&b, &all, "merged", both, 10, false);
    same_outcome(&b, &all, "merged", second, 0, true);
}

// The remainder by 7 divided with the multiplier one bit wider (`(n - h) >> 1 + h`), the remainder by 10
// of a 32-bit value through its 64-bit product, and `i % m` with `m` from the loop at most 15 (`(y & 15) |
// 1`) bound the index: their checks version. A 64-bit value shifted by 1 bounds it only past 2^32: its
// checks stay; one of 16 bits shifted by 7 bounds it at 511, `(y & 2) | 1` at 3, `14 % m` below `m`. Each
// sums or panics as before.
@test
fn checks_of_a_remainder_or_shift_its_form_bounds_version() {
    let src = M"(lir ptr 8
sym @seven fn global
sym @narrow fn global
sym @inner fn global
sym @wide fn global
sym @low fn global
sym @orr fn global
sym @top fn global
fn @seven
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 15
  v6 = iconst.i64 7
  v7 = iconst.i64 2635249153387078803
  v8 = iconst.i64 2
  v9 = iconst.i64 65535
  jmp b1(v3, v3)
b1(v10: i64, v11: i64):
  v12 = icmp.ult v10, v1
  br v12, b2, b5
b2:
  v13 = mulhu.i64 v10, v7
  v14 = sub.i64 v10, v13
  v15 = lshr.i64 v14, v4
  v16 = add.i64 v15, v13
  v17 = lshr.i64 v16, v8
  v18 = mul.i64 v17, v6
  v19 = sub.i64 v10, v18
  v20 = icmp.ult v19, v0
  br v20, b3, b4
b3:
  v21 = add.i64 v11, v19
  v22 = add.i64 v10, v4
  jmp b1(v22, v21)
b4: cold
  panic "index out of bounds"
b5:
  ret v11
fn @narrow
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 3435973837
  v6 = iconst.i64 35
  v7 = iconst.i32 10
  jmp b1(v3, v3)
b1(v8: i64, v9: i64):
  v10 = icmp.ult v8, v1
  br v10, b2, b5
b2:
  v11 = trunc.i32 v8
  v12 = zext.i64 v11
  v13 = mul.i64 v12, v5
  v14 = lshr.i64 v13, v6
  v15 = trunc.i32 v14
  v16 = mul.i32 v15, v7
  v17 = sub.i32 v11, v16
  v18 = zext.i64 v17
  v19 = icmp.ult v18, v0
  br v19, b3, b4
b3:
  v20 = add.i64 v9, v18
  v21 = add.i64 v8, v4
  jmp b1(v21, v20)
b4: cold
  panic "index out of bounds"
b5:
  ret v9
fn @inner
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 15
  v6 = iconst.i64 7
  v7 = iconst.i64 2635249153387078803
  v8 = iconst.i64 2
  v9 = iconst.i64 65535
  jmp b1(v3, v3)
b1(v10: i64, v11: i64):
  v12 = icmp.ult v10, v1
  br v12, b2, b5
b2:
  v13 = mul.i64 v10, v2
  v14 = and.i64 v13, v5
  v15 = or.i64 v14, v4
  v16 = urem.i64 v10, v15
  v17 = icmp.ult v16, v0
  br v17, b3, b4
b3:
  v18 = add.i64 v11, v16
  v19 = add.i64 v10, v4
  jmp b1(v19, v18)
b4: cold
  panic "index out of bounds"
b5:
  ret v11
fn @wide
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 15
  v6 = iconst.i64 7
  v7 = iconst.i64 2635249153387078803
  v8 = iconst.i64 2
  v9 = iconst.i64 65535
  jmp b1(v3, v3)
b1(v10: i64, v11: i64):
  v12 = icmp.ult v10, v1
  br v12, b2, b5
b2:
  v13 = mul.i64 v10, v2
  v14 = lshr.i64 v13, v4
  v15 = icmp.ult v14, v0
  br v15, b3, b4
b3:
  v16 = add.i64 v11, v14
  v17 = add.i64 v10, v4
  jmp b1(v17, v16)
b4: cold
  panic "index out of bounds"
b5:
  ret v11
fn @low
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 15
  v6 = iconst.i64 7
  v7 = iconst.i64 2635249153387078803
  v8 = iconst.i64 2
  v9 = iconst.i64 65535
  jmp b1(v3, v3)
b1(v10: i64, v11: i64):
  v12 = icmp.ult v10, v1
  br v12, b2, b5
b2:
  v13 = mul.i64 v10, v2
  v14 = and.i64 v13, v9
  v15 = lshr.i64 v14, v6
  v16 = icmp.ult v15, v0
  br v16, b3, b4
b3:
  v17 = add.i64 v11, v15
  v18 = add.i64 v10, v4
  jmp b1(v18, v17)
b4: cold
  panic "index out of bounds"
b5:
  ret v11
fn @orr
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 15
  v6 = iconst.i64 7
  v7 = iconst.i64 2635249153387078803
  v8 = iconst.i64 2
  v9 = iconst.i64 65535
  jmp b1(v3, v3)
b1(v10: i64, v11: i64):
  v12 = icmp.ult v10, v1
  br v12, b2, b5
b2:
  v13 = mul.i64 v10, v2
  v14 = and.i64 v13, v8
  v15 = or.i64 v14, v4
  v16 = icmp.ult v15, v0
  br v16, b3, b4
b3:
  v17 = add.i64 v11, v15
  v18 = add.i64 v10, v4
  jmp b1(v18, v17)
b4: cold
  panic "index out of bounds"
b5:
  ret v11
fn @top
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 15
  v6 = iconst.i64 7
  v7 = iconst.i64 2635249153387078803
  v8 = iconst.i64 2
  v9 = iconst.i64 65535
  jmp b1(v3, v3)
b1(v10: i64, v11: i64):
  v12 = icmp.ult v10, v1
  br v12, b2, b5
b2:
  v13 = mul.i64 v10, v2
  v14 = and.i64 v13, v5
  v15 = or.i64 v14, v4
  v16 = add.i64 v6, v6
  v17 = urem.i64 v16, v15
  v18 = icmp.ult v17, v0
  br v18, b3, b4
b3:
  v19 = add.i64 v11, v17
  v20 = add.i64 v10, v4
  jmp b1(v20, v19)
b4: cold
  panic "index out of bounds"
b5:
  ret v11
)";
    let (b, a) = optimized(src, VERSION);
    for f in ["seven", "narrow", "inner", "low", "orr", "top"] {
        let t = text_of(&a, f);
        assert(t.contains("novec"), t.as_str());
    }
    let w = text_of(&a, "wide");
    assert(!w.contains("novec"), w.as_str());
    // (len, n, x).
    let seven: []u64 = [7, 30, 0];
    same_as(&b, &a, "seven", seven);
    let six: []u64 = [6, 30, 0];
    same_outcome(&b, &a, "seven", six, 0, true);
    let ten: []u64 = [10, 25, 0];
    same_outcome(&b, &a, "narrow", ten, 100, false);
    let nine: []u64 = [9, 25, 0];
    same_outcome(&b, &a, "narrow", nine, 0, true);
    let fifteen: []u64 = [15, 40, 3];
    same_as(&b, &a, "inner", fifteen);
    let few: []u64 = [3, 40, 3];
    same_outcome(&b, &a, "inner", few, 0, true);
    let small: []u64 = [512, 40, 1700];
    same_as(&b, &a, "low", small);
    let short: []u64 = [400, 40, 1700];
    same_outcome(&b, &a, "low", short, 0, true);
    let two: []u64 = [512, 2, 1000];
    same_outcome(&b, &a, "wide", two, 500, false);
    same_outcome(&b, &a, "wide", small, 0, true);
    // `(i * x & 2) | 1` reaches 3, past both operands' bounds.
    let four: []u64 = [4, 10, 1];
    same_as(&b, &a, "orr", four);
    let three: []u64 = [3, 10, 1];
    same_outcome(&b, &a, "orr", three, 0, true);
    // `14 % m` is 14 where `m` is 15.
    let whole: []u64 = [15, 40, 3];
    same_as(&b, &a, "top", whole);
    let fourteen: []u64 = [14, 40, 3];
    same_outcome(&b, &a, "top", fourteen, 0, true);
}

// A rotated loop (the zero-trip test before it, the exit test `i + 1 <u n` at the latch) whose header's
// branch is the check `i <u len` versions on `n <= len` and a start below `n` (the first iteration runs
// before any test): the header's branch is no exit test. It panics or sums as before.
@test
fn a_rotated_loop_whose_header_is_a_check_versions() {
    let src = M"(lir ptr 8
sym @rot fn global
sym @start fn global
fn @rot
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.ne v1, v2
  br v4, b1(v2, v2), b4(v2)
b1(v5: i64, v6: i64):
  v7 = icmp.uge v5, v0
  br v7, b3, b2
b2:
  v8 = add.i64 v6, v5
  v9 = add.i64 v5, v3
  v10 = icmp.ult v9, v1
  br v10, b1(v9, v8), b4(v8)
b3: cold
  panic "index out of bounds"
b4(v11: i64):
  ret v11
fn @start
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v2, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.uge v5, v0
  br v7, b3, b2
b2:
  v8 = add.i64 v6, v5
  v9 = add.i64 v5, v4
  v10 = icmp.ult v9, v1
  br v10, b1(v9, v8), b4(v8)
b3: cold
  panic "index out of bounds"
b4(v11: i64):
  ret v11
)";
    let (b, a) = optimized(src, VERSION);
    let t = text_of(&a, "rot");
    assert(t.contains("novec") && count(&t, "panic") == 1, t.as_str());
    // (len, n).
    let fits: []u64 = [5, 5];
    same_outcome(&b, &a, "rot", fits, 10, false);
    let short: []u64 = [9, 4];
    same_outcome(&b, &a, "rot", short, 6, false);
    let past: []u64 = [4, 6];
    same_outcome(&b, &a, "rot", past, 0, true);
    let none: []u64 = [0, 0];
    same_outcome(&b, &a, "rot", none, 0, false);
    let st = text_of(&a, "start");
    assert(st.contains("novec"), st.as_str());
    // (len, n, start): a start at or past `n` runs one iteration.
    let from: []u64 = [6, 5, 2];
    same_outcome(&b, &a, "start", from, 9, false);
    let late: []u64 = [6, 5, 7];
    same_outcome(&b, &a, "start", late, 0, true);
    let once: []u64 = [8, 5, 7];
    same_outcome(&b, &a, "start", once, 7, false);
}

// A check of `i - c <u len`, `c` from before the loop, of a counter from `s` by 1 versions under `c <=u s`
// and `n <=u len + c` (the type's greatest value where the sum wraps). Each panics or sums as before.
@test
fn checks_of_a_counter_less_a_value_version() {
    let src = M"(lir ptr 8
sym @val fn global
fn @val
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 1
  v5 = iconst.i64 0
  jmp b1(v3, v5)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v0
  br v8, b2, b5
b2:
  v9 = sub.i64 v6, v2
  v10 = icmp.ult v9, v1
  br v10, b3, b4
b3:
  v11 = add.i64 v7, v9
  v12 = add.i64 v6, v4
  jmp b1(v12, v11)
b4: cold
  panic "index out of bounds"
b5:
  ret v7
)";
    let (b, a) = optimized(src, VERSION);
    let t = text_of(&a, "val");
    assert(t.contains("novec") && count(&t, "panic") == 1, t.as_str());
    let fits: []u64 = [7, 5, 2, 2];
    same_outcome(&b, &a, "val", fits, 10, false);
    let late: []u64 = [7, 5, 2, 4];
    same_outcome(&b, &a, "val", late, 9, false);
    let early: []u64 = [7, 5, 2, 1];
    same_outcome(&b, &a, "val", early, 0, true);
    let past: []u64 = [8, 5, 2, 2];
    same_outcome(&b, &a, "val", past, 0, true);
    let top: []u64 = [0xFFFF_FFFF_FFFF_FFFF, 5, 0xFFFF_FFFF_FFFF_FFFD, 0xFFFF_FFFF_FFFF_FFFD];
    same_outcome(&b, &a, "val", top, 1, false);
    let short: []u64 = [0xFFFF_FFFF_FFFF_FFFF, 1, 0xFFFF_FFFF_FFFF_FFFD, 0xFFFF_FFFF_FFFF_FFFD];
    same_outcome(&b, &a, "val", short, 0, true);
    let none: []u64 = [0, 0, 3, 0];
    same_outcome(&b, &a, "val", none, 0, false);
}

// A check of `i * w + c <u len`, `w` and `c` from before the loop, versions under `(n - 1) * w + c <u len`
// with the product and the sum checked. A last index at the length, a product or a sum that wraps
// panic as before.
@test
fn checks_of_a_counter_times_a_value_version() {
    let src = M"(lir ptr 8
sym @col fn global
fn @col
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 1
  v5 = iconst.i64 0
  jmp b1(v5, v5)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v3
  br v8, b2, b5
b2:
  v9 = mul.i64 v6, v1
  v10 = add.i64 v9, v2
  v11 = icmp.ult v10, v0
  br v11, b3, b4
b3:
  v12 = add.i64 v7, v10
  v13 = add.i64 v6, v4
  jmp b1(v13, v12)
b4: cold
  panic "index out of bounds"
b5:
  ret v7
)";
    let (b, a) = optimized(src, VERSION);
    let t = text_of(&a, "col");
    assert(t.contains("novec") && t.contains("mulo") && count(&t, "panic") == 1, t.as_str());
    // (len, w, c, n).
    let top: u64 = 0xFFFF_FFFF_FFFF_FFFF;
    let fits: []u64 = [20, 3, 2, 6];
    same_outcome(&b, &a, "col", fits, 57, false);
    let zero: []u64 = [3, 0, 2, 1000];
    same_outcome(&b, &a, "col", zero, 2000, false);
    let none: []u64 = [0, 3, 2, 0];
    same_outcome(&b, &a, "col", none, 0, false);
    let last: []u64 = [17, 3, 2, 6];
    same_outcome(&b, &a, "col", last, 0, true);
    let product: []u64 = [10, 0x8000_0000_0000_0000, 0, 3];
    same_outcome(&b, &a, "col", product, 0, true);
    let sum: []u64 = [10, 1, top - 1, 3];
    same_outcome(&b, &a, "col", sum, 0, true);
}

// The checks of `i + c <u len`, `c` from before the loop, clip a loop that sums at `len > c ? len - c :
// 0`: past it `i + c` is `len`, or `c` past `len` from the start, and the check fails.
@test
fn offset_checks_clip_a_reduction() {
    let src = M"(lir ptr 8
sym @sum fn global
fn @sum
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b5
b2:
  v8 = add.i64 v5, v2
  v9 = icmp.ult v8, v1
  br v9, b3, b4
b3:
  v10 = add.i64 v6, v8
  v11 = add.i64 v5, v4
  jmp b1(v11, v10)
b4: cold
  panic "index out of bounds"
b5:
  ret v6
)";
    let (b, a) = optimized(src, VERSION);
    let t = text_of(&a, "sum");
    assert(t.contains("unreachable") && count(&t, "panic") == 1, t.as_str());
    let fits: []u64 = [5, 10, 3];
    same_outcome(&b, &a, "sum", fits, 25, false);
    let exact: []u64 = [5, 8, 3];
    same_outcome(&b, &a, "sum", exact, 25, false);
    let past: []u64 = [5, 7, 3];
    same_outcome(&b, &a, "sum", past, 0, true);
    let before: []u64 = [5, 2, 3];
    same_outcome(&b, &a, "sum", before, 0, true);
    let none: []u64 = [0, 0, 9];
    same_outcome(&b, &a, "sum", none, 0, false);
}

// A signed loop test versions only from a start of at least 0 by steps of 1: from -1 its counter would
// pass `i <u len` as a huge value.
@test
fn a_signed_counter_from_below_zero_does_not_version() {
    let src = M"(lir ptr 8
sym @sum fn global
fn @sum
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 -1
  v3 = iconst.i64 1
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.slt v4, v0
  br v6, b2, b5
b2:
  v7 = icmp.ult v4, v1
  br v7, b3, b4
b3:
  v8 = add.i64 v5, v4
  v9 = add.i64 v4, v3
  jmp b1(v9, v8)
b4: cold
  panic "index out of bounds"
b5:
  ret v5
)";
    let (b, a) = optimized(src, VERSION);
    assert(!text_of(&a, "sum").contains("icmp.ule"), "no guard");
    let args: []u64 = [3, 10];
    same_outcome(&b, &a, "sum", args, 0, true);
}

// A loop while `i + 4 <=u a && i + 4 <=u b`, by steps of 4, whose range checks of `s[i..i + 4]` branch
// twice into one failure block (`i >u len`, then `len - i <u 4`): the copy without them runs where the
// least bound is at most `len` and at most the type's maximum less a step. Past the maximum `i + 4` wraps
// to a small value, the test holds and the second check fails: the loop with the checks runs and panics.
@test
fn range_checks_under_an_offset_test_version_the_loop() {
    let src = M"(lir ptr 8
sym @sum fn global
fn @sum
  sig (i8, i8, i8) -> i8
b0(v0: i8, v1: i8, v2: i8):
  v3 = iconst.i8 0
  v4 = iconst.i8 4
  jmp b1(v3, v3)
b1(v5: i8, v6: i8):
  v7 = add.i8 v5, v4
  v8 = icmp.ule v7, v0
  v9 = icmp.ule v7, v1
  v10 = and.i8 v8, v9
  br v10, b2, b6
b2:
  v11 = icmp.ugt v5, v2
  br v11, b5, b3
b3:
  v12 = sub.i8 v2, v5
  v13 = icmp.ult v12, v4
  br v13, b5, b4
b4:
  v14 = add.i8 v6, v5
  jmp b1(v7, v14)
b5: cold
  panic "index out of bounds"
b6:
  ret v6
)";
    let (b, a) = optimized(src, VERSION);
    let t = text_of(&a, "sum");
    assert(count(&t, "sub.i8 v2,") == 1 && count(&t, "panic") == 1 && t.contains("iconst.i8 -5"), t.as_str());
    let fits: [[u64; 3]; 4] = [[40, 60, 50], [100, 30, 30], [0, 9, 0], [251, 251, 251]];
    for k in 0..4usize {
        let args: []u64 = [unsafe fits[k][0], unsafe fits[k][1], unsafe fits[k][2]];
        same_as(&b, &a, "sum", args);
    }
    let past: [[u64; 3]; 3] = [[60, 60, 50], [30, 100, 27], [255, 255, 255]];
    for k in 0..3usize {
        let args: []u64 = [unsafe past[k][0], unsafe past[k][1], unsafe past[k][2]];
        same_outcome(&b, &a, "sum", args, 0, true);
    }
}

// An exit test of two comparisons of one value from outside the loop (no counter plus a constant) is no
// offset test: the loop stays as it is.
@test
fn an_exit_test_of_an_outside_value_is_no_offset_test() {
    let src = M"(lir ptr 8
sym @inv fn global
fn @inv
  sig (i8, i8, i8, i8) -> i8
b0(v0: i8, v1: i8, v2: i8, v3: i8):
  v4 = iconst.i8 0
  v5 = iconst.i8 1
  jmp b1(v4, v4)
b1(v6: i8, v7: i8):
  v8 = icmp.ult v0, v1
  v9 = icmp.ult v0, v2
  v10 = and.i8 v8, v9
  br v10, b2, b3(v7)
b2:
  v11 = add.i8 v7, v6
  v12 = add.i8 v6, v5
  v13 = icmp.eq v12, v3
  br v13, b3(v11), b1(v12, v11)
b3(v14: i8):
  ret v14
)";
    let (b, a) = optimized(src, VERSION);
    let cases: [[u64; 4]; 3] = [[1, 5, 6, 4], [7, 5, 9, 4], [0, 1, 1, 10]];
    for k in 0..3usize {
        let args: []u64 = [unsafe cases[k][0], unsafe cases[k][1], unsafe cases[k][2], unsafe cases[k][3]];
        same_as(&b, &a, "inv", args);
    }
}

// A vectorized loop's guard tests the count of iterations by a branch of its own, and checks that the
// stored range is apart from the loaded one in a block that branch alone enters: with too few iterations
// no range is computed. `drive` runs `map` from `w` into `w` at an offset: ranges that overlap run the
// loop, and every count and offset gives the loop's words.
@test
fn a_vector_guard_tests_the_count_before_its_range_checks() {
    let src = M"(lir ptr 8
sym @map fn global noinline
sym @drive fn global
sym @w data global
fn @map
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 3
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v0, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = mul.i32 v9, v5
  v11 = ptradd v1, v6 * 4
  store v10, v11 align 2
  v12 = add.i64 v6, v4
  jmp b1(v12)
b3:
  ret
fn @drive
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = symaddr @w
  v3 = ptradd v2, v1 * 4
  call @map(v2, v3, v0) : (ptr, ptr, i64) -> void
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 25
  v7 = iconst.i64 31
  jmp b1(v4, v4)
b1(v8: i64, v9: i64):
  v10 = icmp.ult v8, v6
  br v10, b2, b3
b2:
  v11 = ptradd v2, v8 * 4
  v12 = load.i32 v11 align 2
  v13 = zext.i64 v12
  v14 = mul.i64 v9, v7
  v15 = add.i64 v14, v13
  v16 = add.i64 v8, v5
  jmp b1(v16, v15)
b3:
  ret v9
data @w size 100 align 2 bytes 0100000002000000030000000400000005000000060000000700000008000000090000000a0000000b0000000c0000000d0000000e0000000f00000010000000110000001200000013000000140000001500000016000000170000001800000019000000
)";
    let (before, after) = optimized(src, VECTOR);
    let b = &after.bodies[after.syms[after.find_symbol("map") as usize].def as usize];
    // The block of the range checks, its predecessors, and the last of them.
    let mut checks = NONE;
    for k in 0..b.blocks.len() as u32 {
        let bk = b.blocks[k as usize];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op == O_ICMP && t.aux == C_ULE && b.type_of(t.a) == T_PTR {
                assert(checks == NONE || checks == k, "the range checks are in one block");
                checks = k;
            }
        }
    }
    let t = text_of(&after, "map");
    assert(checks != NONE && t.contains("mul.v4i32"), t.as_str());
    let mut preds: u32 = 0;
    let mut guard = NONE;
    let mut edges = Vector::<u32>::new();
    for k in 0..b.blocks.len() as u32 {
        b.succ_edges(term(b, k), &mut edges);
        for e in 0..edges.len() {
            if b.edge_target(edges[e]) == checks {
                preds += 1;
                guard = k;
            }
        }
    }
    assert(preds == 1, t.as_str());
    // That predecessor branches on the count: into the checks when the vectors have iterations.
    let tg = term(b, guard);
    assert(tg.op == O_BR && b.edge_target(tg.b) == checks, t.as_str());
    let c = b.insts[tg.a as usize];
    assert(c.op == O_ICMP && c.aux == C_NE && b.type_of(c.a) == T_I64, t.as_str());
    let counts: [u64; 7] = [0, 1, 3, 4, 7, 8, 20];
    let offs: [u64; 5] = [0, 1, 2, 4, 5];
    for n in counts {
        for o in offs {
            let args: [u64; 2] = [n, o];
            same_as(&before, &after, "drive", args);
        }
    }
}

// A by-value `[]mut T` parameter (`ref inner noalias`) is the only path to its elements: a loop that
// stores through it and loads through another view vectorizes without a guard on the two ranges. When
// the element pointer escapes (stored to memory another pointer reaches), the guard stays.
@test
fn an_exclusive_view_needs_no_overlap_guard() {
    let src = M"(lir ptr 8
sym @axv fn global noinline
sym @leak fn global noinline
sym @drive fn global
fn @axv
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (i32, l0, l0, i64) -> void
  ref p1 0 inner noalias
b0(v0: i32, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = load.ptr v1 align 3
  v7 = load.ptr v2 align 3
  jmp b1(v4)
b1(v8: i64):
  v9 = icmp.ult v8, v3
  br v9, b2, b3
b2:
  v10 = ptradd v7, v8 * 4
  v11 = load.i32 v10 align 2
  v12 = mul.i32 v0, v11
  v13 = ptradd v6, v8 * 4
  v14 = load.i32 v13 align 2
  v15 = add.i32 v12, v14
  store v15, v13 align 2
  v16 = add.i64 v8, v5
  jmp b1(v16)
b3:
  ret
fn @leak
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (i32, l0, l0, i64, ptr) -> void
  ref p1 0 inner noalias
b0(v0: i32, v1: ptr, v2: ptr, v3: i64, v4: ptr):
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = load.ptr v1 align 3
  v8 = load.ptr v2 align 3
  store v7, v4 align 3
  jmp b1(v5)
b1(v9: i64):
  v10 = icmp.ult v9, v3
  br v10, b2, b3
b2:
  v11 = ptradd v8, v9 * 4
  v12 = load.i32 v11 align 2
  v13 = mul.i32 v0, v12
  v14 = ptradd v7, v9 * 4
  v15 = load.i32 v14 align 2
  v16 = add.i32 v13, v15
  store v16, v14 align 2
  v17 = add.i64 v9, v6
  jmp b1(v17)
b3:
  ret
fn @drive
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 16 align 3
  slot s2 size 16 align 3
  slot s3 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 32
  v8 = iconst.i32 3
  jmp b1(v5)
b1(v9: i64):
  v10 = icmp.ult v9, v7
  br v10, b2, b3
b2:
  v11 = ptradd v1, v9 * 8
  store v9, v11 align 3
  v12 = add.i64 v9, v6
  jmp b1(v12)
b3:
  v13 = ptradd v1+128
  store v1, v2 align 3
  store v0, v2+8 align 3
  store v13, v3 align 3
  store v0, v3+8 align 3
  call @axv(v8, v2, v3, v0) : (i32, l0, l0, i64) -> void
  call @leak(v8, v2, v3, v0, v4) : (i32, l0, l0, i64, ptr) -> void
  v14 = load.i64 v1 align 3
  v15 = load.i64 v1+40 align 3
  v16 = add.i64 v14, v15
  ret v16
)";
    let (b, a) = optimized(src, VECTOR);
    let g = text_of(&a, "axv");
    assert(g.contains("mul.v4i32") && !g.contains("icmp.ule"), g.as_str());
    let l = text_of(&a, "leak");
    assert(l.contains("mul.v4i32") && l.contains("icmp.ule"), l.as_str());
    let args: []u64 = [20];
    let r = run_value(&b, "drive", args);
    same_outcome(&b, &a, "drive", args, r, false);
}

// Two allocations' blocks are two objects (`Classes.obj`): addresses stay in their objects, so a loop that
// reads one and stores into the other vectorizes without a guard on the two ranges, also when both
// blocks' addresses escape (stored where another pointer reaches them).
@test
fn two_allocations_need_no_overlap_guard() {
    let src = M"(lir ptr 8
sym @malloc fn global
sym @fresh fn global
sym @KEEP data global
fn @fresh
  sig (i64) -> i32
b0(v0: i64):
  v1 = iconst.i64 4
  v2 = mul.i64 v0, v1
  v3 = call.ptr @malloc(v2) : (i64) -> ptr
  v4 = call.ptr @malloc(v2) : (i64) -> ptr
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i32 3
  jmp b1(v5)
b1(v8: i64):
  v9 = icmp.ult v8, v0
  br v9, b2, b3(v5)
b2:
  v10 = ptradd v4, v8 * 4 inbounds
  v11 = trunc.i32 v8
  store v11, v10 align 2
  v12 = add.i64 v8, v6
  jmp b1(v12)
b3(v13: i64):
  v14 = icmp.ult v13, v0
  br v14, b4, b5
b4:
  v15 = ptradd v4, v13 * 4 inbounds
  v16 = load.i32 v15 align 2
  v17 = mul.i32 v16, v7
  v18 = ptradd v3, v13 * 4 inbounds
  v19 = load.i32 v18 align 2
  v20 = add.i32 v17, v19
  store v20, v18 align 2
  v21 = add.i64 v13, v6
  jmp b3(v21)
b5:
  v22 = ptradd v3+8 inbounds
  v23 = load.i32 v22 align 2
  v24 = symaddr @KEEP
  store v3, v24 align 3
  store v4, v24+8 align 3
  ret v23
data @KEEP size 16 align 3
)";
    let (b, a) = optimized(src, VECTOR);
    let g = text_of(&a, "fresh");
    assert(g.contains("mul.v4i32") && !g.contains("icmp.ule"), g.as_str());
    let args: []u64 = [40];
    let r = run_value(&b, "fresh", args);
    same_outcome(&b, &a, "fresh", args, r, false);
}

// A bounds check of `2i` and one of `2i + 1` (an `or`, an `add`) version the loop on
// `n <= ((len - c - 1) >> 1) + 1`: the copy without them interleaves its stores, and a count past the
// length panics as before, at the same store.
@test
fn affine_bounds_checks_version_the_loop() {
    let src = M"(lir ptr 8
sym @dup fn global noinline
sym @drive fn global
fn @dup
  sig (ptr, i64, ptr, i64) -> i64
b0(v0: ptr, v1: i64, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b6
b2:
  v8 = ptradd v2, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = shl.i64 v6, v5
  v11 = icmp.uge v10, v1
  br v11, b5, b3
b3:
  v12 = ptradd v0, v10 * 4
  store v9, v12 align 2
  v13 = or.i64 v10, v5
  v14 = icmp.uge v13, v1
  br v14, b5, b4
b4:
  v15 = ptradd v0, v13 * 4
  v16 = add.i32 v9, v9
  store v16, v15 align 2
  v17 = add.i64 v6, v5
  jmp b1(v17)
b5: cold
  panic "index out of bounds"
b6:
  v18 = load.i32 v0+4 align 2
  v19 = sext.i64 v18
  ret v19
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 128 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 32
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v6
  br v8, b2, b3
b2:
  v9 = trunc.i32 v7
  v10 = ptradd v3, v7 * 4
  store v9, v10 align 2
  v11 = add.i64 v7, v5
  jmp b1(v11)
b3:
  v12 = call.i64 @dup(v2, v1, v3, v0) : (ptr, i64, ptr, i64) -> i64
  ret v12
)";
    let both = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 200,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 2,
        interleave: 2,
        fin: 0,
    };
    let (b, a) = optimized(src, both);
    let t = text_of(&a, "dup");
    assert(t.contains("vziplo.v4i32") && count(&t, "panic") == 1, t.as_str());
    // Counts within the output's 64 elements, then counts past its length.
    let fits: [[u64; 2]; 4] = [[1, 2], [8, 16], [13, 64], [32, 64]];
    for k in 0..4usize {
        let args: []u64 = [unsafe fits[k][0], unsafe fits[k][1]];
        same_as(&b, &a, "drive", args);
    }
    let past: [[u64; 2]; 3] = [[9, 16], [9, 17], [32, 63]];
    for k in 0..3usize {
        let args: []u64 = [unsafe past[k][0], unsafe past[k][1]];
        same_outcome(&b, &a, "drive", args, 0, true);
    }
}

// A bounds check of a row's element `y * w + x` in the loop over `x` versions that loop on
// `w <= (len > y * w ? len - y * w : 0)`, and the copy without it vectorizes through the row's start; a
// row past the length, a product that wraps, and a count past the length panic as before.
@test
fn row_bounds_checks_version_the_inner_loop() {
    let src = M"(lir ptr 8
sym @rows fn global noinline
sym @drive fn global
fn @rows
  sig (ptr, i64, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 0
  jmp b1(v4, v6)
b1(v7: i64, v8: i32):
  v9 = icmp.ult v7, v3
  br v9, b2, b8
b2:
  v10 = mul.i64 v7, v2
  jmp b3(v4, v8)
b3(v11: i64, v12: i32):
  v13 = icmp.ult v11, v2
  br v13, b4, b7
b4:
  v14 = add.i64 v10, v11
  v15 = icmp.uge v14, v1
  br v15, b6, b5
b5:
  v16 = ptradd v0, v14 * 4
  v17 = load.i32 v16 align 2
  v18 = add.i32 v12, v17
  v19 = add.i64 v11, v5
  jmp b3(v19, v18)
b6: cold
  panic "index out of bounds"
b7:
  v20 = add.i64 v7, v5
  jmp b1(v20, v12)
b8:
  v21 = sext.i64 v8
  ret v21
fn @drive
  sig (i64, i64, i64) -> i64
  slot s0 size 256 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 64
  v7 = iconst.i32 7
  jmp b1(v4)
b1(v8: i64):
  v9 = icmp.ult v8, v6
  br v9, b2, b3
b2:
  v10 = trunc.i32 v8
  v11 = mul.i32 v10, v7
  v12 = ptradd v3, v8 * 4
  store v11, v12 align 2
  v13 = add.i64 v8, v5
  jmp b1(v13)
b3:
  v14 = call.i64 @rows(v3, v0, v1, v2) : (ptr, i64, i64, i64) -> i64
  ret v14
)";
    let both = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 200,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 2,
        interleave: 2,
        fin: 0,
    };
    let (b, a) = optimized(src, both);
    let t = text_of(&a, "rows");
    assert(t.contains("load.v4i32") && count(&t, "panic") == 1, t.as_str());
    // (len, w, h): rows within the 64 elements, then a row past the length, a product that wraps to row 0,
    // and widths past it.
    let fits: [[u64; 3]; 5] = [[64, 8, 8], [64, 13, 4], [60, 30, 2], [64, 0, 9], [5, 64, 0]];
    for k in 0..5usize {
        let args: []u64 = [unsafe fits[k][0], unsafe fits[k][1], unsafe fits[k][2]];
        same_as(&b, &a, "drive", args);
    }
    let past: [[u64; 3]; 4] = [[64, 13, 5], [59, 30, 2], [64, 0x8000000000000000, 2], [64, 65, 1]];
    for k in 0..4usize {
        let args: []u64 = [unsafe past[k][0], unsafe past[k][1], unsafe past[k][2]];
        same_outcome(&b, &a, "drive", args, 0, true);
    }
}

// A bounds check of `a[i - c]`, `c` from before the loop, versions on `c <=u start` and `n <=u len + c`;
// the copy without it steps through `a - c` (`split_base`) and vectorizes. A start below `c`, a count past
// the length and a length short of a sum that wraps panic as before.
@test
fn checks_less_a_value_version_and_vectorize() {
    let src = M"(lir ptr 8
sym @from fn global noinline
sym @drive fn global
fn @from
  sig (ptr, i64, i64, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64, v3: i64, v4: i64):
  v5 = iconst.i64 1
  v6 = iconst.i32 0
  jmp b1(v3, v6)
b1(v7: i64, v8: i32):
  v9 = icmp.ult v7, v4
  br v9, b2, b5
b2:
  v10 = sub.i64 v7, v2
  v11 = icmp.uge v10, v1
  br v11, b4, b3
b3:
  v12 = ptradd v0, v10 * 4
  v13 = load.i32 v12 align 2
  v14 = add.i32 v8, v13
  v15 = add.i64 v7, v5
  jmp b1(v15, v14)
b4: cold
  panic "index out of bounds"
b5:
  v16 = sext.i64 v8
  ret v16
fn @drive
  sig (i64, i64, i64, i64) -> i64
  slot s0 size 256 align 3
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = slotaddr s0
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 64
  v8 = iconst.i32 7
  jmp b1(v5)
b1(v9: i64):
  v10 = icmp.ult v9, v7
  br v10, b2, b3
b2:
  v11 = trunc.i32 v9
  v12 = mul.i32 v11, v8
  v13 = ptradd v4, v9 * 4
  store v12, v13 align 2
  v14 = add.i64 v9, v6
  jmp b1(v14)
b3:
  v15 = call.i64 @from(v4, v0, v1, v2, v3) : (ptr, i64, i64, i64, i64) -> i64
  ret v15
)";
    let both = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 200,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 2,
        interleave: 2,
        fin: 0,
    };
    let (b, a) = optimized(src, both);
    let t = text_of(&a, "from");
    assert(t.contains("load.v4i32") && count(&t, "panic") == 1, t.as_str());
    // (len, c, start, n).
    let top: u64 = 0xFFFF_FFFF_FFFF_FFFF;
    let fits: [[u64; 4]; 5] = [
        [64, 3, 3, 67],
        [64, 0, 0, 64],
        [64, 5, 9, 40],
        [64, 5, 5, 5],
        [2, top - 2, top - 2, top],
    ];
    for k in 0..5usize {
        let args: []u64 = [unsafe fits[k][0], unsafe fits[k][1], unsafe fits[k][2], unsafe fits[k][3]];
        same_as(&b, &a, "drive", args);
    }
    let past: [[u64; 4]; 3] = [[64, 3, 3, 68], [64, 5, 4, 40], [1, top - 2, top - 2, top]];
    for k in 0..3usize {
        let args: []u64 = [unsafe past[k][0], unsafe past[k][1], unsafe past[k][2], unsafe past[k][3]];
        same_outcome(&b, &a, "drive", args, 0, true);
    }
}

// The slot and symbol addresses an inlined check passes to its failure call leave the loop as constants
// do, so the loop of the check `i & 63 <u len` vectorizes; each count fails or ends as before.
@test
fn a_checks_failure_arguments_leave_its_loop() {
    let src = M"(lir ptr 8
sym @mix fn global noinline
sym @fail fn global noinline
sym @drive fn global
sym @MSG data global
fn @fail
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  panic "index out of bounds"
fn @mix
  sig (ptr, ptr) -> void
  ref p0 4 inner noalias
  ref p1 4 inner readonly
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: ptr, v1: ptr):
  v2 = load.ptr v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = load.ptr v1 align 3
  v5 = load.i64 v1+8 align 3
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  v8 = iconst.i64 63
  jmp b1(v6)
b1(v9: i64):
  v10 = icmp.ult v9, v3
  br v10, b2, b5
b2:
  v11 = and.i64 v9, v8
  v12 = slotaddr s0
  v13 = symaddr @MSG
  v14 = slotaddr s1
  v15 = icmp.uge v11, v5
  br v15, b4, b3
b3:
  v16 = ptradd v4, v11 * 4
  v17 = load.i32 v16 align 2
  v18 = ptradd v2, v9 * 4
  v19 = load.i32 v18 align 2
  v20 = add.i32 v19, v17
  store v20, v18 align 2
  v21 = add.i64 v9, v7
  jmp b1(v21)
b4: cold
  store v13, v12 align 3
  store v5, v12+8 align 3
  store v13, v14 align 3
  store v11, v14+8 align 3
  call @fail(v12, v14) : (ptr, ptr) -> void
  unreachable
b5:
  ret
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 512 align 3
  slot s1 size 512 align 3
  slot s2 size 16 align 3
  slot s3 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = slotaddr s3
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  v8 = iconst.i64 128
  jmp b1(v6)
b1(v9: i64):
  v10 = icmp.ult v9, v8
  br v10, b2, b3
b2:
  v11 = trunc.i32 v9
  v12 = ptradd v3, v9 * 4
  store v11, v12 align 2
  v13 = ptradd v2, v9 * 4
  v14 = mul.i32 v11, v11
  store v14, v13 align 2
  v15 = add.i64 v9, v7
  jmp b1(v15)
b3:
  store v2, v4 align 3
  store v1, v4+8 align 3
  store v3, v5 align 3
  store v0, v5+8 align 3
  call @mix(v5, v4) : (ptr, ptr) -> void
  jmp b4(v6, v6)
b4(v16: i64, v17: i64):
  v18 = icmp.ult v16, v8
  br v18, b5, b6
b5:
  v19 = ptradd v3, v16 * 4
  v20 = load.i32 v19 align 2
  v21 = sext.i64 v20
  v22 = mul.i64 v17, v8
  v23 = add.i64 v22, v21
  v24 = add.i64 v16, v7
  jmp b4(v24, v23)
b6:
  ret v17
data @MSG size 16 align 3
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let m = text_of(&a, "mix");
    assert(m.contains("vcmp.uge.v2i64") && m.contains("add.v2i32"), m.as_str());
    let ns: [u64; 6] = [0, 3, 37, 64, 100, 128];
    let lens: [u64; 3] = [40, 64, 128];
    for k in 0..6usize {
        for j in 0..3usize {
            let args: []u64 = [unsafe ns[k], unsafe lens[j]];
            let fails = unsafe ns[k] > unsafe lens[j] && unsafe lens[j] < 64;
            if fails {
                same_outcome(&b, &a, "drive", args, 0, true);
            } else {
                same_as(&b, &a, "drive", args);
            }
        }
    }
}

// A read-only view (`ref p1 0 inner readonly`, a `[]T` of a `T` without `UnsafeCell`) keeps its elements
// unchanged during the call: a loop that loads through it and stores through any other pointer
// vectorizes without a guard on the two ranges. Without the flag the guard stays.
@test
fn a_read_only_view_needs_no_overlap_guard() {
    let src = M"(lir ptr 8
sym @addto fn global noinline
sym @plain fn global noinline
fn @addto
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (ptr, l0, i64) -> void
  ref p1 0 inner readonly
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = load.ptr v1 align 3
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v5, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = ptradd v0, v6 * 4
  v11 = load.i32 v10 align 2
  v12 = add.i32 v11, v9
  store v12, v10 align 2
  v13 = add.i64 v6, v4
  jmp b1(v13)
b3:
  ret
fn @plain
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (ptr, l0, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = load.ptr v1 align 3
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v5, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = ptradd v0, v6 * 4
  v11 = load.i32 v10 align 2
  v12 = add.i32 v11, v9
  store v12, v10 align 2
  v13 = add.i64 v6, v4
  jmp b1(v13)
b3:
  ret
)";
    let (_, a) = optimized(src, VECTOR);
    let t = text_of(&a, "addto");
    assert(t.contains("add.v4i32") && !t.contains("icmp.ule"), t.as_str());
    let p = text_of(&a, "plain");
    assert(p.contains("add.v4i32") && p.contains("icmp.ule"), p.as_str());
}

// Two stores of constants to adjacent bytes merge into one twice as wide, which is untagged: its bytes
// hold two values of the narrower type, and a tag names the stored type alone (the verifier checks it).
@test
fn adjacent_constant_stores_merge_untagged() {
    let src = M"(lir ptr 8
sym @reset fn global noinline
fn @reset
  sig (ptr) -> void
  ref p0 56 noalias
b0(v0: ptr):
  v1 = iconst.i32 0
  store v1, v0+32 align 2 tbaa 3
  store v1, v0+36 align 2 tbaa 3
  store v1, v0+40 align 2 tbaa 3
  ret
)";
    let (_, a) = optimized(src, NO_LOOPS);
    let t = text_of(&a, "reset");
    assert(count(&t, "store") == 2 && t.contains("iconst.i64 0"), t.as_str());
}

// Two data symbols the package defines are two objects, and a slot whose address only addresses
// accesses (private) is reached by no other pointer: a loop between such accesses vectorizes without an
// overlap guard. Two unknown pointers keep it.
@test
fn data_symbols_and_private_slots_need_no_overlap_guard() {
    let src = M"(lir ptr 8
sym @src data global
sym @dst data global
sym @copy fn global noinline
sym @fill fn global noinline
sym @plain fn global noinline
sym @drive fn global
data @src size 256 align 3
data @dst size 256 align 3
fn @copy
  sig (i64) -> void
b0(v0: i64):
  v1 = symaddr @src
  v2 = symaddr @dst
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v0
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 4
  v8 = load.i32 v7 align 2
  v9 = ptradd v2, v5 * 4
  store v8, v9 align 2
  v10 = add.i64 v5, v4
  jmp b1(v10)
b3:
  ret
fn @fill
  sig (ptr, i64) -> i32
  slot s0 size 256 align 2
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 4
  v8 = load.i32 v7 align 2
  v9 = ptradd v2, v5 * 4
  store v8, v9 align 2
  v10 = add.i64 v5, v4
  jmp b1(v10)
b3:
  v11 = load.i32 v2+4 align 2
  ret v11
fn @plain
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 4
  v8 = load.i32 v7 align 2
  v9 = ptradd v1, v5 * 4
  store v8, v9 align 2
  v10 = add.i64 v5, v4
  jmp b1(v10)
b3:
  ret
fn @drive
  sig (i64) -> i64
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
  v10 = call.i32 @fill(v1, v0) : (ptr, i64) -> i32
  v11 = zext.i64 v10
  ret v11
)";
    let (b, a) = optimized(src, VECTOR);
    let c = text_of(&a, "copy");
    assert(c.contains("v4i32") && !c.contains("icmp.ule"), c.as_str());
    let f = text_of(&a, "fill");
    assert(f.contains("v4i32") && !f.contains("icmp.ule"), f.as_str());
    let p = text_of(&a, "plain");
    assert(p.contains("v4i32") && p.contains("icmp.ule"), p.as_str());
    let ns: [u64; 3] = [2, 17, 64];
    for k in 0..3usize {
        let args: []u64 = [unsafe ns[k]];
        same_outcome(&b, &a, "drive", args, 1, false);
    }
}

// An `@owned` pointer field (`owned p0 <offset>`) of an exclusive parameter's referent: the buffer it
// points to is its own class, apart from another owned field's, so a loop between the two buffers
// vectorizes without an overlap guard. Not when the parameter goes to a call, which could reach the field
// another way, nor when the body stores the field. Through a read-only parameter, the buffer is read-only:
// apart from a store through any other pointer.
@test
fn owned_buffers_need_no_overlap_guard() {
    let body = M"(
b0(v0: ptr, v1: ptr):
  v2 = load.ptr v0 align 3
  v3 = load.ptr v0+8 align 3
  v4 = load.i64 v0+16 align 3
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  jmp b1(v5)
b1(v7: i64):
  v8 = icmp.ult v7, v4
  br v8, b2, b3
b2:
  v9 = ptradd v3, v7 * 8
  v10 = load.i64 v9 align 3
  v11 = add.i64 v10, v6
  v12 = ptradd v2, v7 * 8
  store v11, v12 align 3
  v13 = add.i64 v7, v6
  jmp b1(v13)
b3:
)";
    let mut src = String::from_str(
        M"(lir ptr 8
sym @looked data global
sym @own fn global noinline
sym @called fn global noinline
sym @stored fn global noinline
sym @plain fn global noinline
sym @shared fn global noinline
sym @look fn global noinline
fn @look
  sig (ptr) -> void
b0(v0: ptr):
  v1 = symaddr @looked
  store v0, v1 align 3
  ret
fn @own
  sig (ptr, ptr) -> void
  ref p0 24 noalias
  owned p0 0
  owned p0 8)",
    );
    src.push_str(body);
    src.push_str(M"(  ret
fn @called
  sig (ptr, ptr) -> void
  ref p0 24 noalias
  owned p0 0
  owned p0 8)");
    src.push_str(body);
    src.push_str(
        M"(  call @look(v0) : (ptr) -> void
  ret
fn @stored
  sig (ptr, ptr) -> void
  ref p0 24 noalias
  owned p0 0
  owned p0 8)",
    );
    src.push_str(body);
    src.push_str(M"(  store v3, v0 align 3
  ret
fn @plain
  sig (ptr, ptr) -> void
  ref p0 24 noalias)");
    src.push_str(body);
    src.push_str(
        M"(  ret
fn @shared
  sig (ptr, ptr) -> void
  ref p0 24 readonly
  owned p0 8
b0(v0: ptr, v1: ptr):
  v2 = load.ptr v0+8 align 3
  v3 = load.i64 v0+16 align 3
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b3
b2:
  v8 = ptradd v2, v6 * 8
  v9 = load.i64 v8 align 3
  v10 = ptradd v1, v6 * 8
  store v9, v10 align 3
  v11 = add.i64 v6, v5
  jmp b1(v11)
b3:
  ret
data @looked size 8 align 3
)",
    );
    let (_, a) = optimized(&src, VECTOR);
    let names: [str; 2] = ["own", "shared"];
    for k in 0..2usize {
        let t = text_of(&a, unsafe names[k]);
        assert(t.contains("v2i64") && !t.contains("icmp.ule"), t.as_str());
    }
    let kept: [str; 3] = ["called", "stored", "plain"];
    for k in 0..3usize {
        let t = text_of(&a, unsafe kept[k]);
        assert(t.contains("v2i64") && t.contains("icmp.ule"), t.as_str());
    }
}

// A load the loop does not change through an address from before it, which its stores may write, versions
// the loop on it (`vchecks`, `vrange`): the vector loop reads it once when its bytes lie apart from the
// stores' range, the scalar loop runs when they do not. Each count runs as before with the place outside
// the stores, in their range, at their first and last element, and just past them.
@test
fn an_invariant_load_a_store_may_write_versions_the_loop() {
    let src = M"(lir ptr 8
sym @addk fn global noinline
sym @drive fn global
fn @addk
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 3
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v0, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = mul.i32 v9, v5
  v11 = load.i32 v1 align 2
  v12 = add.i32 v10, v11
  store v12, v8 align 2
  v13 = add.i64 v6, v4
  jmp b1(v13)
b3:
  ret
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 1024 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 256
  v6 = iconst.i32 7
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v5
  br v8, b2, b3
b2:
  v9 = trunc.i32 v7
  v10 = xor.i32 v9, v6
  v11 = ptradd v2, v7 * 4
  store v10, v11 align 2
  v12 = add.i64 v7, v4
  jmp b1(v12)
b3:
  v13 = ptradd v2+64
  v14 = ptradd v2, v1 * 4
  call @addk(v13, v14, v0) : (ptr, ptr, i64) -> void
  v15 = iconst.i64 1000003
  jmp b4(v3, v3)
b4(v16: i64, v17: i64):
  v18 = icmp.ult v16, v5
  br v18, b5, b6
b5:
  v19 = ptradd v2, v16 * 4
  v20 = load.i32 v19 align 2
  v21 = sext.i64 v20
  v22 = mul.i64 v17, v15
  v23 = xor.i64 v22, v21
  v24 = add.i64 v16, v4
  jmp b4(v24, v23)
b6:
  ret v17
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let f = text_of(&a, "addk");
    assert(f.contains("mul.v4i32") && f.contains("icmp.ule"), f.as_str());
    // The stores write elements 16 up to 16 + n of the slot; the place is element `at`.
    let lens: [u64; 4] = [3, 8, 37, 100];
    let ats: [u64; 6] = [0, 15, 16, 30, 52, 116];
    for k in 0..4usize {
        for j in 0..6usize {
            let args: []u64 = [unsafe lens[k], unsafe ats[j]];
            same_as(&b, &a, "drive", args);
        }
    }
}

// A counter stepping by 4 from 0 under a test against a multiple of 4 (`n & -4`) reaches fewer values
// than the test alone allows, and the guard of the copy without checks counts that (`checks`, `step_of`,
// `mult_of`, `gred`). Under `i <u n` its last value is `n - 4`: a check `i + 3 <u len` holds wherever
// `n <= len` does (`st`). Under `i + 1 <u n` the same (`near`: the test's bound is `n - 1`, which the
// guard compares with `len - 1`, no `len - 3`). Under `i + 3 <u n` and `i + 4 <=u n` the last value is
// `n - 4` too, and a check `i + 7 <u len` needs `n <= len - 4` (`far`, `ahead`): the guard keeps the whole
// offset. Each count and length stores or panics as before.
@test
fn a_stepped_counters_check_holds_to_its_last_value() {
    let src = M"(lir ptr 8
sym @st fn global noinline
sym @near fn global noinline
sym @far fn global noinline
sym @ahead fn global noinline
sym @drive_st fn global
sym @drive_near fn global
sym @drive_far fn global
sym @drive_ahead fn global
fn @st
  sig (ptr, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 4
  v5 = iconst.i64 3
  v6 = iconst.i64 -4
  v7 = and.i64 v1, v6
  jmp b1(v3)
b1(v8: i64):
  v9 = icmp.ult v8, v7
  br v9, b2, b5
b2:
  v10 = add.i64 v8, v5
  v11 = icmp.ult v10, v2
  br v11, b3, b4
b3:
  v12 = ptradd v0, v10 * 4
  v13 = trunc.i32 v8
  store v13, v12 align 2
  v14 = add.i64 v8, v4
  jmp b1(v14)
b4: cold
  panic "index out of bounds"
b5:
  ret
fn @near
  sig (ptr, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 4
  v5 = iconst.i64 3
  v6 = iconst.i64 -4
  v7 = and.i64 v1, v6
  v8 = iconst.i64 1
  jmp b1(v3)
b1(v9: i64):
  v10 = add.i64 v9, v8
  v11 = icmp.ult v10, v7
  br v11, b2, b5
b2:
  v12 = add.i64 v9, v5
  v13 = icmp.ult v12, v2
  br v13, b3, b4
b3:
  v14 = ptradd v0, v12 * 4
  v15 = trunc.i32 v9
  store v15, v14 align 2
  v16 = add.i64 v9, v4
  jmp b1(v16)
b4: cold
  panic "index out of bounds"
b5:
  ret
fn @far
  sig (ptr, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 4
  v5 = iconst.i64 7
  v6 = iconst.i64 -4
  v7 = and.i64 v1, v6
  v8 = iconst.i64 3
  jmp b1(v3)
b1(v9: i64):
  v10 = add.i64 v9, v8
  v11 = icmp.ult v10, v7
  br v11, b2, b5
b2:
  v12 = add.i64 v9, v5
  v13 = icmp.ult v12, v2
  br v13, b3, b4
b3:
  v14 = ptradd v0, v12 * 4
  v15 = trunc.i32 v9
  store v15, v14 align 2
  v16 = add.i64 v9, v4
  jmp b1(v16)
b4: cold
  panic "index out of bounds"
b5:
  ret
fn @ahead
  sig (ptr, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 4
  v5 = iconst.i64 7
  v6 = iconst.i64 -4
  v7 = and.i64 v1, v6
  v8 = iconst.i64 4
  jmp b1(v3)
b1(v9: i64):
  v10 = add.i64 v9, v8
  v11 = icmp.ule v10, v7
  br v11, b2, b5
b2:
  v12 = add.i64 v9, v5
  v13 = icmp.ult v12, v2
  br v13, b3, b4
b3:
  v14 = ptradd v0, v12 * 4
  v15 = trunc.i32 v9
  store v15, v14 align 2
  v16 = add.i64 v9, v4
  jmp b1(v16)
b4: cold
  panic "index out of bounds"
b5:
  ret
)";
    let names: [str; 4] = ["st", "near", "far", "ahead"];
    let drives: [str; 4] = ["drive_st", "drive_near", "drive_far", "drive_ahead"];
    let mut full = String::from_str(src);
    for k in 0..4usize {
        full.format_into(
            "fn @{}\n  sig (i64, i64) -> i64\n  slot s0 size 256 align 3\nb0(v0: i64, v1: i64):\n  v2 = slotaddr s0\n  v3 = iconst.i64 0\n  v4 = iconst.i64 1\n  v5 = iconst.i64 64\n  jmp b1(v3)\nb1(v6: i64):\n  v7 = icmp.ult v6, v5\n  br v7, b2, b3\nb2:\n  v8 = trunc.i32 v6\n  v9 = ptradd v2, v6 * 4\n  store v8, v9 align 2\n  v10 = add.i64 v6, v4\n  jmp b1(v10)\nb3:\n  call @{}(v2, v0, v1) : (ptr, i64, i64) -> void\n  v11 = load.i32 v2+12 align 2\n  v12 = load.i32 v2+28 align 2\n  v13 = load.i32 v2+44 align 2\n  v14 = load.i32 v2+172 align 2\n  v15 = sext.i64 v11\n  v16 = sext.i64 v12\n  v17 = sext.i64 v13\n  v18 = sext.i64 v14\n  v19 = iconst.i64 8\n  v20 = shl.i64 v16, v19\n  v21 = iconst.i64 16\n  v22 = shl.i64 v17, v21\n  v23 = iconst.i64 24\n  v24 = shl.i64 v18, v23\n  v25 = xor.i64 v15, v20\n  v26 = xor.i64 v25, v22\n  v27 = xor.i64 v26, v24\n  ret v27\n",
            drives[k],
            names[k],
        );
    }
    let (b, a) = optimized_for(&full, VERSION, 16, VOPS_ALL);
    for k in 0..4usize {
        // What the guard takes off `len` (`v2`): nothing (`st`), the test's offset (`near`: not the
        // check's, `v5`), the check's offset (`far`), the check's less the test's (`ahead`: 4, `v4`).
        let t = text_of(&a, names[k]);
        let cs: [str; 2] = ["7", "4"];
        let ks: [usize; 2] = [2, 3];
        for j in 0..2usize {
            let pat = format(" = iconst.i64 {}\n", cs[j]);
            let ts = t.as_str();
            let pos = ts.find(&pat);
            let mut found = false;
            if pos >= 0 {
                let e = pos as usize;
                let mut s = e;
                while s > 0 && ts[s - 1] != b'\n' && ts[s - 1] != b' ' {
                    s -= 1;
                }
                let sub = format("sub.i64 v2, {}", ts.slice(s, e));
                found = t.contains(&sub);
            }
            assert(found == (k == ks[j]), t.as_str());
        }
        for n in [0u64, 3, 4, 7, 8, 13, 16, 40] {
            for len in [0u64, 3, 4, 7, 8, 11, 12, 16, 40, 43, 44, 64] {
                let args: []u64 = [n, len];
                // The greatest index a run stores at: the last counter value plus the check's offset.
                let m = n & ~3u64;
                let off: u64 = if k >= 2 {
                    7
                } else {
                    3
                };
                let panics = m >= 4 && m - 4 + off >= len;
                let want = if panics {
                    0u64
                } else {
                    run_value(&b, drives[k], args)
                };
                same_outcome(&b, &a, drives[k], args, want, panics);
            }
        }
    }
}

// Reversed accesses (`VK_RADDR`) version with a runtime overlap check (`vchecks`, `vrange`): both
// `dst[i] = src[n - 1 - i]` and in-place half-range swap `a[i] <-> a[n - 1 - i]` vectorize, while
// overlapping inputs safely fall back to the scalar loop.
@test
fn reversed_accesses_version_with_runtime_overlap_check() {
    let src = M"(lir ptr 8
sym @rev_copy fn global
sym @rev_swap fn global
sym @drive fn global
fn @rev_copy
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = sub.i64 v2, v4
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = sub.i64 v5, v6
  v9 = ptradd v1, v8 * 4
  v10 = load.i32 v9 align 2
  v11 = ptradd v0, v6 * 4
  store v10, v11 align 2
  v12 = add.i64 v6, v4
  jmp b1(v12)
b3:
  ret
fn @rev_swap
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = sub.i64 v1, v3
  v5 = lshr.i64 v1, v3
  jmp b1(v2)
b1(v6: i64):
  v7 = icmp.ult v6, v5
  br v7, b2, b3
b2:
  v8 = ptradd v0, v6 * 4
  v9 = sub.i64 v4, v6
  v10 = ptradd v0, v9 * 4
  v11 = load.i32 v8 align 2
  v12 = load.i32 v10 align 2
  store v12, v8 align 2
  store v11, v10 align 2
  v13 = add.i64 v6, v3
  jmp b1(v13)
b3:
  ret
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 128 align 4
  slot s1 size 128 align 4
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 32
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v6
  br v8, b2, b3
b2:
  v9 = trunc.i32 v7
  v10 = iconst.i32 7
  v11 = add.i32 v9, v10
  v12 = ptradd v2, v7 * 4
  store v11, v12 align 2
  v13 = ptradd v3, v7 * 4
  store v11, v13 align 2
  v14 = add.i64 v7, v5
  jmp b1(v14)
b3:
  v15 = icmp.eq v1, v4
  br v15, b4, b5
b4:
  call @rev_copy(v3, v2, v0) : (ptr, ptr, i64) -> void
  jmp b8
b5:
  v16 = icmp.eq v1, v5
  br v16, b6, b7
b6:
  call @rev_copy(v2, v2, v0) : (ptr, ptr, i64) -> void
  jmp b8
b7:
  call @rev_swap(v2, v0) : (ptr, i64) -> void
  jmp b8
b8:
  jmp b9(v4, v4)
b9(v17: i64, v18: i64):
  v19 = icmp.ult v17, v6
  br v19, b10, b11
b10:
  v20 = ptradd v2, v17 * 4
  v21 = load.i32 v20 align 2
  v22 = ptradd v3, v17 * 4
  v23 = load.i32 v22 align 2
  v24 = zext.i64 v21
  v25 = zext.i64 v23
  v26 = iconst.i64 31
  v27 = mul.i64 v18, v26
  v28 = add.i64 v27, v24
  v29 = add.i64 v28, v25
  v30 = add.i64 v17, v5
  jmp b9(v30, v29)
b11:
  ret v18
)";
    let (b, a) = optimized(src, VECTOR);
    let tc = text_of(&a, "rev_copy");
    let ts = text_of(&a, "rev_swap");
    assert(tc.contains("load.v4i32") && tc.contains("swizzle"), tc.as_str());
    assert(ts.contains("load.v4i32") && ts.contains("swizzle"), ts.as_str());
    for mode in 0u64..3 {
        for n in [0u64, 1, 3, 4, 7, 16, 25] {
            let args: []u64 = [n, mode];
            same_as(&b, &a, "drive", args);
        }
    }
}

// Two local non-escaping `@owned` buffer slots whose pointers are swapped each outer iteration are
// statically disjoint, so an inner copy loop vectorizes without emitting a runtime pointer-overlap check.
@test
fn gap11a_swapped_owned_slot_buffers_disjoint() {
    let src = M"(lir ptr 8
sym @swap_copy fn global
fn @swap_copy
  sig (i64, i64) -> i32
  slot s0 size 24 align 3 owned 1
  slot s1 size 24 align 3 owned 1
  slot s2 size 128 align 2
  slot s3 size 128 align 2
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = slotaddr s3
  store v4, v2 align 3
  store v5, v3 align 3
  v6 = load.ptr v2 align 3
  v7 = load.ptr v3 align 3
  v8 = iconst.i64 0
  v9 = iconst.i64 1
  v10 = iconst.i32 7
  jmp b1(v8)
b1(v11: i64):
  v12 = icmp.ult v11, v1
  br v12, b2, b3(v8, v6, v7)
b2:
  v13 = trunc.i32 v11
  v14 = ptradd v6, v11 * 4
  store v13, v14 align 2
  v15 = add.i64 v11, v9
  jmp b1(v15)
b3(v16: i64, v17: ptr, v18: ptr):
  v19 = icmp.ult v16, v0
  br v19, b4(v8), b7
b4(v20: i64):
  v21 = icmp.ult v20, v1
  br v21, b5, b6
b5:
  v22 = ptradd v17, v20 * 4
  v23 = load.i32 v22 align 2
  v24 = add.i32 v23, v10
  v25 = ptradd v18, v20 * 4
  store v24, v25 align 2
  v26 = add.i64 v20, v9
  jmp b4(v26)
b6:
  v27 = add.i64 v16, v9
  jmp b3(v27, v18, v17)
b7:
  v28 = load.i32 v17 align 2
  ret v28
)";
    let (b, a) = optimized_with(src, VECTOR, 16, VOPS_ALL, 1, false);
    let tf = text_of(&a, "swap_copy");
    assert(count(&tf, "v4i32") > 0, tf.as_str());
    // No runtime pointer-overlap check (`ptrtoint` on buffer pointers) is emitted.
    assert(count(&tf, "ptrtoint") == 0, tf.as_str());
    for rows in [1u64, 2, 5] {
        for n in [1u64, 4, 8, 17, 32] {
            let args: []u64 = [rows, n];
            same_as(&b, &a, "swap_copy", args);
        }
    }
}

// Bounds-check loop versioning marks the slow-path fallback loop blocks `cold` so the hot fast loop
// stays inline in machine-code block layout.
@test
fn gap12_versioned_fallback_loop_marked_cold() {
    let src = M"(lir ptr 8
sym @sum_checked_bounds fn global
fn @sum_checked_bounds
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 15
  jmp b1(v3, v3)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v1
  br v8, b2, b5
b2:
  v9 = mul.i64 v6, v2
  v10 = and.i64 v9, v5
  v11 = icmp.ult v10, v0
  br v11, b3, b4
b3:
  v12 = add.i64 v7, v10
  v13 = add.i64 v6, v4
  jmp b1(v13, v12)
b4: cold
  panic "oob"
b5:
  ret v7
)";
    let (b, a) = optimized(src, VERSION);
    let tf = text_of(&a, "sum_checked_bounds");
    // Slow-path versioned fallback loop blocks are marked `cold` alongside the panic block.
    assert(tf.contains("novec") && count(&tf, " cold") >= 3, tf.as_str());
    let ok: []u64 = [16, 20, 3];
    same_as(&b, &a, "sum_checked_bounds", ok);
    let oob: []u64 = [4, 20, 3];
    same_outcome(&b, &a, "sum_checked_bounds", oob, 0, true);
}

// Proved `Body.rels` (`v0 == v1`), `Body.field_rels` (`p0.len == p1.len`), and `Body.field_ranges`
// (`p0.len >= 16`) let `lir::loops` eliminate loop bounds checks in place without cloning the loop
// and seed trip-count bounds for vectorization.
@test
fn proved_rels_field_rels_and_field_ranges_optimize_loops() {
    let src = M"(lir ptr 8
sym @buf_a data global
sym @buf_b data global
sym @sum_eq_lens fn global
sym @sum_slice_eq fn global
sym @sum_field_range fn global
data @buf_a size 128 align 4 bytes 0100000002000000030000000400000005000000060000000700000008000000090000000a0000000b0000000c0000000d0000000e0000000f0000001000000011000000120000001300000014000000
data @buf_b size 128 align 4 bytes 100000002000000030000000400000005000000060000000700000008000000090000000a0000000b0000000c0000000d0000000e0000000f00000000100000002000000030000000400000005000000
fn @sum_eq_lens
  sig (i64, i64) -> i32
b0(v0: i64, v1: i64):
  v2 = symaddr @buf_a
  v3 = symaddr @buf_b
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 0
  jmp b1(v4, v6)
b1(v7: i64, v8: i32):
  v9 = icmp.ult v7, v0
  br v9, b2, b5
b2:
  v10 = icmp.ult v7, v1
  br v10, b3, b4
b3:
  v11 = ptradd v2, v7 * 4
  v12 = load.i32 v11 align 2
  v13 = ptradd v3, v7 * 4
  v14 = load.i32 v13 align 2
  v15 = add.i32 v12, v14
  v16 = add.i32 v8, v15
  v17 = add.i64 v7, v5
  jmp b1(v17, v16)
b4: cold
  panic "index out of bounds"
b5:
  ret v8
fn @sum_slice_eq
  sig (ptr, ptr) -> i32
  ref p0 16 readonly
  ref p1 16 readonly
b0(v0: ptr, v1: ptr):
  v2 = load.ptr v0 align 3
  v3 = ptradd v0+8
  v4 = load.i64 v3 align 3
  v5 = load.ptr v1 align 3
  v6 = ptradd v1+8
  v7 = load.i64 v6 align 3
  v8 = iconst.i64 0
  v9 = iconst.i64 1
  v10 = iconst.i32 0
  jmp b1(v8, v10)
b1(v11: i64, v12: i32):
  v13 = icmp.ult v11, v4
  br v13, b2, b5
b2:
  v14 = icmp.ult v11, v7
  br v14, b3, b4
b3:
  v15 = ptradd v2, v11 * 4
  v16 = load.i32 v15 align 2
  v17 = ptradd v5, v11 * 4
  v18 = load.i32 v17 align 2
  v19 = add.i32 v16, v18
  v20 = add.i32 v12, v19
  v21 = add.i64 v11, v9
  jmp b1(v21, v20)
b4: cold
  panic "index out of bounds"
b5:
  ret v12
fn @sum_field_range
  sig (ptr) -> i32
  ref p0 16 readonly
b0(v0: ptr):
  v1 = load.ptr v0 align 3
  v2 = ptradd v0+8
  v3 = load.i64 v2 align 3
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 0
  jmp b1(v4, v6)
b1(v7: i64, v8: i32):
  v9 = icmp.ult v7, v3
  br v9, b2, b3
b2:
  v10 = ptradd v1, v7 * 4
  v11 = load.i32 v10 align 2
  v12 = add.i32 v8, v11
  v13 = add.i64 v7, v5
  jmp b1(v13, v12)
b3:
  ret v8
)";
    let mut err = String::new();
    let qb = lparse::parse(src, &mut err);
    assert(qb.is_some(), err.as_str());
    let before = qb.unwrap();
    let mut after = lparse::parse(src, &mut err).unwrap();
    // Seed `sum_eq_lens` with `v0 == v1` (`REL_EQ`, unsigned).
    let d1 = after.syms[after.find_symbol("sum_eq_lens") as usize].def as usize;
    after.bodies.index_mut(d1).rels.push(0u64 << 36 | 1u64 << 12 | REL_EQ);
    // Seed `sum_slice_eq` with `(p0 + 8) == (p1 + 8)` (`REL_EQ`, unsigned i64).
    let d2 = after.syms[after.find_symbol("sum_slice_eq") as usize].def as usize;
    after.bodies.index_mut(d2).field_rels.push(
        FREL_IS_FIELD | 0u64 << FREL_K_SHIFT | 8u64 << FREL_OFF_SHIFT | T_I64 as u64 << 9 | REL_EQ,
    );
    after.bodies.index_mut(d2).field_rels.push(FREL_IS_FIELD | 1u64 << FREL_K_SHIFT | 8u64 << FREL_OFF_SHIFT);
    // Seed `sum_field_range` with `(p0 + 8)` in `[16, 64]` (unsigned i64).
    let d3 = after.syms[after.find_symbol("sum_field_range") as usize].def as usize;
    after.bodies.index_mut(d3).field_ranges.push(0u64 << 40 | 8u64 << 8 | T_I64 as u64 << 1);
    after.bodies.index_mut(d3).field_ranges.push(16u64);
    after.bodies.index_mut(d3).field_ranges.push(64u64);
    let none = Vector::<bool>::new();
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: VERSION });
    let mut v = verify::Verifier::new();
    for i in 0..after.syms.len() {
        let s = after.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            let b = &after.bodies[s.def as usize];
            assert(v.check(&after, after.spell(s.name), b), v.err.as_str());
        }
    }
    let t1 = text_of(&after, "sum_eq_lens");
    assert(!t1.contains("panic") && !t1.contains("select"), t1.as_str());
    let t2 = text_of(&after, "sum_slice_eq");
    assert(!t2.contains("panic") && !t2.contains("select"), t2.as_str());
    // Run `sum_eq_lens` under evaluator on equal lengths to confirm identical semantics.
    for n in [0u64, 1, 4, 15, 16, 20] {
        let args: []u64 = [n, n];
        same_as(&before, &after, "sum_eq_lens", args);
    }
    // Also verify `field_ranges` enables vectorization cleanly on `sum_field_range`.
    let mut vec_after = lparse::parse(src, &mut err).unwrap();
    let dv3 = vec_after.syms[vec_after.find_symbol("sum_field_range") as usize].def as usize;
    vec_after.bodies.index_mut(dv3).field_ranges.push(0u64 << 40 | 8u64 << 8 | T_I64 as u64 << 1);
    vec_after.bodies.index_mut(dv3).field_ranges.push(16u64);
    vec_after.bodies.index_mut(dv3).field_ranges.push(64u64);
    lrun::optimize(&mut vec_after, &none, lopt::Config { inline: il::SPEED, loops: VECTOR });
    let b3 = &vec_after.bodies[dv3];
    assert(v.check(&vec_after, "sum_field_range", b3), v.err.as_str());
    let t3 = text_of(&vec_after, "sum_field_range");
    assert(t3.contains("v4i32"), t3.as_str());
}

// Guarded versioning of bounded-summand `O_ADDO` reductions (`version_bounded_addo`), widened `u64`
// speculative accumulation for pure read-only `T_I32` unsigned `O_ADDO` sums (`widen_checked_sum`),
// `and(vcmp.sgt(x, 0), x) -> vop.max.s` (`vec_and_minmax`), and 4-way outer-loop jamming over strict-order
// FP inner reductions (`jam` + `rotate_loop` keeping `BLOCK_NOVEC` for SLP).
@test
fn checked_sum_versioning_widen_and_minmax_and_fir_jam() {
    let src = M"(lir ptr 8
sym @u8_sum fn global noinline
sym @u32_sum fn global noinline
sym @cond_sum fn global noinline
sym @fir4 fn global noinline
sym @drive_u8 fn global
sym @drive_u32 fn global
sym @drive_cond fn global
sym @drive_fir fn global

fn @u8_sum
  sig (ptr, i64) -> i32
  ref p0 1 readonly
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  v4 = iconst.i64 1
  jmp b1(v2, v3)
b1(v5: i64, v6: i32):
  v7 = icmp.ult v5, v1
  br v7, b2, b5
b2:
  v8 = ptradd v0, v5 * 1 inbounds
  v9 = load.i8 v8 align 0
  v10 = zext.i32 v9
  v11, v12 = addo.u.i32 v6, v10
  br v12, b3, b4
b3: cold
  panic "attempt to add with overflow"
b4:
  v13 = add.i64 v5, v4
  jmp b1(v13, v11)
b5:
  ret v6

fn @u32_sum
  sig (ptr, i64) -> i32
  ref p0 4 readonly
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  v4 = iconst.i64 1
  jmp b1(v2, v3)
b1(v5: i64, v6: i32):
  v7 = icmp.ult v5, v1
  br v7, b2, b5
b2:
  v8 = ptradd v0, v5 * 4 inbounds
  v9 = load.i32 v8 align 2
  v10, v11 = addo.u.i32 v6, v9
  br v11, b3, b4
b3: cold
  panic "attempt to add with overflow"
b4:
  v12 = add.i64 v5, v4
  jmp b1(v12, v10)
b5:
  ret v6

fn @cond_sum
  sig (ptr, i64) -> i32
  ref p0 4 readonly
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  v4 = iconst.i64 1
  jmp b1(v2, v3)
b1(v5: i64, v6: i32):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 4 inbounds
  v9 = load.i32 v8 align 2
  v10 = icmp.sgt v9, v3
  v11 = select.i32 v10, v9, v3
  v12 = add.i32 v6, v11
  v13 = add.i64 v5, v4
  jmp b1(v13, v12)
b3:
  ret v6

fn @fir4
  sig (ptr, ptr, ptr, i64) -> void
  ref p0 4 readonly
  ref p1 4 readonly
  ref p2 4 noalias
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 16
  v7 = fconst.f32 0x0
  jmp b1(v4)
b1(v8: i64):
  v9 = icmp.ult v8, v3
  br v9, b2, b6
b2:
  jmp b3(v4, v7)
b3(v10: i64, v11: f32):
  v12 = icmp.ult v10, v6
  br v12, b4, b5
b4:
  v13 = add.i64 v8, v10
  v14 = ptradd v0, v13 * 4
  v15 = ptradd v1, v10 * 4
  v16 = load.f32 v14 align 2
  v17 = load.f32 v15 align 2
  v18 = fmul.f32 v16, v17
  v19 = fadd.f32 v11, v18
  v20 = add.i64 v10, v5
  jmp b3(v20, v19)
b5:
  v21 = ptradd v2, v8 * 4
  store v11, v21 align 2
  v22 = add.i64 v8, v5
  jmp b1(v22)
b6:
  ret

fn @drive_u8
  sig (i64) -> i32
  slot s0 size 80 align 0
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 80
  jmp b1(v2)
b1(v5: i64):
  v6 = icmp.ult v5, v4
  br v6, b2, b3
b2:
  v7 = trunc.i8 v5
  v8 = ptradd v1, v5 * 1
  store v7, v8 align 0
  v9 = add.i64 v5, v3
  jmp b1(v9)
b3:
  v10 = call.i32 @u8_sum(v1, v0) : (ptr, i64) -> i32
  ret v10

fn @drive_u32
  sig (i64, i32) -> i32
  slot s0 size 128 align 2
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 32
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v5
  br v7, b2, b3
b2:
  v8 = trunc.i32 v6
  v9 = add.i32 v8, v1
  v10 = ptradd v2, v6 * 4
  store v9, v10 align 2
  v11 = add.i64 v6, v4
  jmp b1(v11)
b3:
  v12 = call.i32 @u32_sum(v2, v0) : (ptr, i64) -> i32
  ret v12

fn @drive_cond
  sig (i64) -> i32
  slot s0 size 128 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 32
  v5 = iconst.i32 15
  jmp b1(v2)
b1(v6: i64):
  v7 = icmp.ult v6, v4
  br v7, b2, b3
b2:
  v8 = trunc.i32 v6
  v9 = sub.i32 v8, v5
  v10 = ptradd v1, v6 * 4
  store v9, v10 align 2
  v11 = add.i64 v6, v3
  jmp b1(v11)
b3:
  v12 = call.i32 @cond_sum(v1, v0) : (ptr, i64) -> i32
  ret v12

fn @drive_fir
  sig (i64) -> i32
  slot s0 size 160 align 2
  slot s1 size 64 align 2
  slot s2 size 96 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 40
  v7 = iconst.i64 16
  v8 = fconst.f32 0x3e000000
  jmp b1(v4)
b1(v9: i64):
  v10 = icmp.ult v9, v6
  br v10, b2, b3(v4)
b2:
  v11 = sitofp.f32 v9
  v12 = fmul.f32 v11, v8
  v13 = ptradd v1, v9 * 4
  store v12, v13 align 2
  v14 = add.i64 v9, v5
  jmp b1(v14)
b3(v15: i64):
  v16 = icmp.ult v15, v7
  br v16, b4, b5
b4:
  v17 = sitofp.f32 v15
  v18 = fmul.f32 v17, v8
  v19 = ptradd v2, v15 * 4
  store v18, v19 align 2
  v20 = add.i64 v15, v5
  jmp b3(v20)
b5:
  call @fir4(v1, v2, v3, v0) : (ptr, ptr, ptr, i64) -> void
  v21 = iconst.i32 0
  jmp b6(v4, v21)
b6(v22: i64, v23: i32):
  v24 = icmp.ult v22, v0
  br v24, b7, b8
b7:
  v25 = ptradd v3, v22 * 4
  v26 = load.f32 v25 align 2
  v27 = bitcast.i32 v26
  v28 = xor.i32 v23, v27
  v29 = add.i64 v22, v5
  jmp b6(v29, v28)
b8:
  ret v23
)";
    let mut err = String::new();
    let before = lparse::parse(src, &mut err).unwrap();
    let mut after = lparse::parse(src, &mut err).unwrap();
    after.cpu.vector = 16;
    after.vops = VOPS_ALL;
    after.vec_sumw = 0x8CE;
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
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: full });
    let mut v = verify::Verifier::new();
    for i in 0..after.syms.len() {
        let s = after.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(&after, after.spell(s.name), &after.bodies[s.def as usize]), v.err.as_str());
        }
    }
    let tu8 = text_of(&after, "u8_sum");
    assert(tu8.contains("vsumw.v4i32") && tu8.contains("16843009"), tu8.as_str());
    let tu32 = text_of(&after, "u32_sum");
    assert(tu32.contains("vsumw.v2i64") && tu32.contains("4294967295"), tu32.as_str());
    let tcond = text_of(&after, "cond_sum");
    assert(tcond.contains("vop.max.s.v4i32") && !tcond.contains("vcmp."), tcond.as_str());
    let tfir = text_of(&after, "fir4");
    assert(tfir.contains("load.v4f32") && tfir.contains("fmul.v4f32") && tfir.contains("fadd.v4f32"), tfir.as_str());
    for n in [0u64, 1, 7, 16, 33, 65] {
        let a1: []u64 = [n];
        same_as(&before, &after, "drive_u8", a1);
    }
    for n in [0u64, 1, 5, 16, 21] {
        let a2: []u64 = [n, 100];
        same_as(&before, &after, "drive_u32", a2);
        let ac: []u64 = [n];
        same_as(&before, &after, "drive_cond", ac);
        let af: []u64 = [n];
        same_as(&before, &after, "drive_fir", af);
    }
    // Overflow case: `u32_sum` must fall back to the checked scalar loop and panic identically.
    let ov_args: []u64 = [17, 0x2000_0000];
    same_outcome(&before, &after, "drive_u32", ov_args, 0, true);
}

// Explicit-SIMD `while i + 2 <= n` loop over three slices (`a`, `b`, `out`) with an unsigned `addo`
// counter: unique non-tautological BCE guard counting versions it even under `version_checks: 2`,
// `offset_test` rewrites the `addo` header test, `args_apart` drops the redundant `i + 2` header IV,
// and partial unrolling widens the loop body 4x.
@test
fn ovf_head_explicit_simd_versions_and_unrolls() {
    let src = M"(lir ptr 8
sym @u64_add_xor_v fn global noinline
sym @drive fn global
fn @u64_add_xor_v
  sig (ptr, i64, ptr, i64, ptr, i64) -> void
b0(v0: ptr, v1: i64, v2: ptr, v3: i64, v4: ptr, v5: i64):
  v6 = iconst.i64 0
  v7 = iconst.i64 2
  jmp b1(v6)
b1(v8: i64):
  v9, v10 = addo.u.i64 v8, v7
  br v10, b11, b2
b2:
  v11 = icmp.ule v9, v1
  br v11, b3, b10
b3:
  v12 = icmp.ule v8, v1
  br v12, b4, b11
b4:
  v13 = sub.i64 v1, v8
  v14 = icmp.ule v7, v13
  br v14, b5, b11
b5:
  v15 = icmp.ule v8, v3
  br v15, b6, b11
b6:
  v16 = sub.i64 v3, v8
  v17 = icmp.ule v7, v16
  br v17, b7, b11
b7:
  v18 = icmp.ule v8, v5
  br v18, b8, b11
b8:
  v19 = sub.i64 v5, v8
  v20 = icmp.ule v7, v19
  br v20, b9, b11
b9:
  v21 = ptradd v0, v8 * 8
  v22 = load.v2i64 v21 align 3
  v23 = ptradd v2, v8 * 8
  v24 = load.v2i64 v23 align 3
  v25 = add.v2i64 v22, v24
  v26 = xor.v2i64 v25, v24
  v27 = ptradd v4, v8 * 8
  store v26, v27 align 3
  jmp b1(v9)
b10:
  ret
b11: cold
  panic "bounds"
fn @drive
  sig (i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 256 align 3
  slot s2 size 256 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 32
  v7 = iconst.i64 3
  v8 = iconst.i64 7
  jmp b1(v4)
b1(v9: i64):
  v10 = icmp.ult v9, v6
  br v10, b2, b3
b2:
  v11 = mul.i64 v9, v7
  v12 = add.i64 v11, v8
  v13 = ptradd v1, v9 * 8
  store v11, v13 align 3
  v14 = ptradd v2, v9 * 8
  store v12, v14 align 3
  v15 = ptradd v3, v9 * 8
  store v4, v15 align 3
  v16 = add.i64 v9, v5
  jmp b1(v16)
b3:
  call @u64_add_xor_v(v1, v0, v2, v0, v3, v0) : (ptr, i64, ptr, i64, ptr, i64) -> void
  jmp b4(v4, v4)
b4(v17: i64, v18: i64):
  v19 = icmp.ult v17, v0
  br v19, b5, b6
b5:
  v20 = ptradd v3, v17 * 8
  v21 = load.i64 v20 align 3
  v22 = xor.i64 v18, v21
  v23 = add.i64 v17, v5
  jmp b4(v23, v22)
b6:
  ret v18
)";
    let mut err = String::new();
    let before = lparse::parse(src, &mut err).unwrap();
    let mut after = lparse::parse(src, &mut err).unwrap();
    after.cpu.vector = 16;
    after.vops = VOPS_ALL;
    after.postinc = true;
    let none = Vector::<bool>::new();
    let tight = lu::Budgets {
        peel: 128,
        partial: 48,
        version: 64,
        version_checks: 2,
        unswitch: 32,
        rotate: 48,
        vector: 2,
        interleave: 2,
        fin: 64,
    };
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: tight });
    let mut v = verify::Verifier::new();
    for i in 0..after.syms.len() {
        let s = after.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(&after, after.spell(s.name), &after.bodies[s.def as usize]), v.err.as_str());
        }
    }
    let t = text_of(&after, "u64_add_xor_v");
    assert(count(&t, "add.v2i64") >= 4, t.as_str());
    for n in [0u64, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 32] {
        let args: []u64 = [n];
        same_as(&before, &after, "drive", args);
    }
}

// A bounded non-strict `<=u` slice-range end check (`zext((x & 511) + 512) <=u len` and
// `zext((x & 127) << 2) <=u len`) hoists out of a loop via `cap_const` (`O_ADD`, `O_SHL`) and `checks`.
@test
fn bounded_slice_range_end_check_hoists_out_of_loop() {
    let src = M"(lir ptr 8
sym @work fn global noinline
sym @scan fn global
sym @drive fn global
fn @work
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 3
  v2 = add.i64 v0, v1
  ret v2
fn @scan
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 511
  v6 = iconst.i32 512
  v7 = iconst.i32 127
  v8 = iconst.i32 2
  jmp b1(v3, v3)
b1(v9: i64, v10: i64):
  v11 = icmp.ult v9, v1
  br v11, b2, b6
b2:
  v12 = ptradd v0, v9 * 4
  v13 = load.i32 v12 align 2
  v14 = and.i32 v13, v5
  v15 = add.i32 v14, v6
  v16 = zext.i64 v15
  v17 = icmp.ule v16, v2
  br v17, b3, b5
b3:
  v18 = and.i32 v13, v7
  v19 = shl.i32 v18, v8
  v20 = zext.i64 v19
  v21 = icmp.ule v20, v2
  br v21, b4, b5
b4:
  v22 = call.i64 @work(v16) : (i64) -> i64
  v23 = add.i64 v10, v22
  v24 = add.i64 v9, v4
  jmp b1(v24, v23)
b5: cold
  panic "slice range out of bounds"
b6:
  ret v10
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 64 align 2
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 16
  v6 = iconst.i32 97
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v5
  br v8, b2, b3
b2:
  v9 = trunc.i32 v7
  v10 = mul.i32 v9, v6
  v11 = ptradd v2, v7 * 4
  store v10, v11 align 2
  v12 = add.i64 v7, v4
  jmp b1(v12)
b3:
  v13 = call.i64 @scan(v2, v0, v1) : (ptr, i64, i64) -> i64
  ret v13
)";
    let (b, a) = optimized(src, VERSION);
    let t = text_of(&a, "scan");
    assert(t.contains("iconst.i64 1023") && (t.contains("icmp.ule") || t.contains("icmp.uge")), t.as_str());
    for pair in [(0u64, 0u64), (16, 1023), (16, 2048)] {
        let args: []u64 = [pair.0, pair.1];
        same_as(&b, &a, "drive", args);
    }
    let bad: []u64 = [16, 600];
    same_outcome(&b, &a, "drive", bad, 0, true);
}
