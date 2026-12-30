// LIR optimizer tests for overflow elimination and integer value ranges.
import tests::codegen::lir_opt_test::helpers as *;
import lir::ir as *;
import lir::parse as lparse;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;
import tests::harness as h;

// A parameter's range for the call (`range`: a pattern type, a proved `requires`) settles a compare and
// an overflow check of it, unsigned and signed; the same body without the range keeps both.
@test
fn parameter_ranges_settle_compares_and_overflow_checks() {
    let body = M"(  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 3
  v3, v4 = mulo.u.i32 v0, v2
  br v4, b3, b1
b1:
  v5 = iconst.i32 200
  v6 = icmp.ult v0, v5
  br v6, b2, b4
b2:
  v7 = iconst.i32 -10
  v8 = icmp.slt v1, v7
  v9 = zext.i32 v8
  v10 = add.i32 v3, v9
  ret v10
b3: cold
  panic "attempt to multiply with overflow"
b4:
  v11 = iconst.i32 7
  ret v11
)";
    let text = format(
        "lir ptr 8\nsym @ranged fn global noinline\nsym @plain fn global noinline\nsym @drive fn global\nfn @ranged\n  range p0 u 1 99\n  range p1 s -5 5\n{}fn @plain\n{}fn @drive\n  sig () -> i32\nb0:\n  v0 = iconst.i32 4\n  v1 = iconst.i32 -2\n  v2 = call.i32 @ranged(v0, v1) : (i32, i32) -> i32\n  v3 = call.i32 @plain(v0, v1) : (i32, i32) -> i32\n  v4 = add.i32 v2, v3\n  ret v4\n",
        body,
        body,
    );
    let (b, a) = optimized(&text);
    let r = text_of(&a, "ranged");
    assert(r.contains("range p0 u 1 99") && r.contains("range p1 s -5 5"), "the ranges print");
    assert(!r.contains("icmp") && !r.contains("mulo") && !r.contains("panic"), r.as_str());
    let p = text_of(&a, "plain");
    assert(p.contains("icmp.ult") && p.contains("mulo") && p.contains("icmp.slt"), p.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 24);
}

// A copy of no byte goes, and checked arithmetic on constants folds with its branch.
@test
fn an_empty_copy_goes_and_checked_constants_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @fold fn global
fn @fold
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 0
  memcpy v0, v1, v2
  v3 = iconst.i64 1
  v4 = iconst.i64 2
  v5, v6 = addo.s.i64 v3, v4
  br v6, b1, b2
b1:
  panic "attempt to add with overflow"
b2:
  ret v5
)",
    );
    let t = text_of(&a, "fold");
    assert(
        !t.contains("memcpy") && !t.contains("addo") && !t.contains("panic") && t.contains("iconst.i64 3"),
        t.as_str(),
    );
    let p: []u64 = [0, 0];
    same_result(&b, &a, "fold", p, 3);
}

// A checked sum a dominating block computed (std's checked `x + 1` of a 128-bit integer: its overflow test's
// branch recomputes the words' sums) is that sum: its value and its flag (`checked_plain`), one carry chain.
@test
fn a_checked_sum_a_dominating_one_computed_is_its_value_and_flag() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @inc fn global
fn @inc
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3, v4 = addo.u.i64 v0, v2
  v5 = zext.i64 v4
  v6, v7 = addo.u.i64 v1, v5
  v8 = iconst.i64 0
  v9 = icmp.eq v1, v8
  br v9, b1, b2
b1:
  v10, v11 = addo.u.i64 v0, v2
  v12 = zext.i64 v11
  v13, v14 = addo.u.i64 v1, v12
  v15 = xor.i64 v10, v13
  ret v15
b2:
  v16 = xor.i64 v3, v6
  ret v16
)",
    );
    let t = text_of(&a, "inc");
    assert_eq(count_of(&t, "addo"), 2);
    let p: []u64 = [u64::MAX, 0];
    same_result(&b, &a, "inc", p, 1);
}

// Inside `i < 1000`, the bound decides: `i % 4096` is `i`, `i / 2000` is 0, `i >> 10` is 0, `i & 1023` is
// `i`, `i < 5000` holds; `i % 500` stays (its one magic product).
@test
fn a_bound_the_loop_test_sets_folds_remainders_shifts_and_masks() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig () -> i64
b0:
  v0 = iconst.i64 0
  v1 = iconst.i64 1
  v2 = iconst.i64 1000
  v3 = iconst.i64 4096
  v4 = iconst.i64 2000
  v5 = iconst.i64 10
  v6 = iconst.i64 1023
  v7 = iconst.i64 5000
  v8 = iconst.i64 500
  jmp b1(v0, v0)
b1(v9: i64, v10: i64):
  v11 = icmp.ult v9, v2
  br v11, b2, b3
b2:
  v12 = urem.i64 v9, v3
  v13 = udiv.i64 v9, v4
  v14 = lshr.i64 v9, v5
  v15 = and.i64 v9, v6
  v16 = icmp.ult v9, v7
  v17 = zext.i64 v16
  v18 = urem.i64 v9, v8
  v19 = add.i64 v12, v13
  v20 = add.i64 v19, v14
  v21 = add.i64 v20, v15
  v22 = add.i64 v21, v17
  v23 = add.i64 v22, v18
  v24 = add.i64 v10, v23
  v25 = add.i64 v9, v1
  jmp b1(v25, v24)
b3:
  ret v10
)",
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "mulhu") == 1 && count_of(&t, "udiv") == 0 && count_of(&t, "icmp.ult") <= 1, t.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "f", none, 1249500);
}

// A truncation keeps its operand's bound when the narrower type holds it: `trunc.i8 (x & 7) < 8` holds;
// `trunc.i8 (x & 496)` may be any multiple of 16, so its `< 200` stays.
@test
fn a_truncation_keeps_the_bound_its_type_holds() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i32) -> i64
b0(v0: i32):
  v1 = iconst.i32 7
  v2 = iconst.i8 8
  v3 = iconst.i32 496
  v4 = iconst.i8 200
  v5 = and.i32 v0, v1
  v6 = trunc.i8 v5
  v7 = icmp.ult v6, v2
  v8 = and.i32 v0, v3
  v9 = trunc.i8 v8
  v10 = icmp.ult v9, v4
  v11 = zext.i64 v7
  v12 = zext.i64 v10
  v13 = add.i64 v11, v12
  ret v13
)",
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "icmp.ult") == 1, t.as_str());
    let small: []u64 = [0x2C];
    same_result(&b, &a, "f", small, 2);
    let big: []u64 = [0xF0];
    same_result(&b, &a, "f", big, 1);
}

// A branch bounds its operand from below too: past `x <=u 1`, `x - 1` is not 0, so its leading zeros are
// below the width and `clz(x - 1) >=u 32` fails (`@f`); past `0 <u x`, `ctz(x) <u 32` holds
// (`@h`). Past `x <=u 0` alone `x - 1` may be 0, so `@g`'s test stays. Past `x != 0`, `31 - clz(x)` clears
// bits of 31 alone: an `xor` (`@l`, whose 0 aborts); so does `-1 - x` of 64 bits, whose mask is every bit (`@n`).
@test
fn a_lower_bound_decides_tests_of_leading_and_trailing_zeros() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
sym @g fn global
sym @h fn global
sym @l fn global
sym @n fn global
sym @abort fn global
fn @f
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = iconst.i32 -1
  v3 = iconst.i32 32
  v4 = iconst.i32 99
  v5 = icmp.ule v0, v1
  br v5, b1, b2
b1:
  ret v1
b2:
  v6 = add.i32 v0, v2
  v7 = clz.i32 v6
  v8 = icmp.uge v7, v3
  br v8, b3, b4
b3:
  ret v4
b4:
  ret v7
fn @g
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 -1
  v3 = iconst.i32 32
  v4 = iconst.i32 99
  v5 = icmp.ule v0, v1
  br v5, b1, b2
b1:
  ret v1
b2:
  v6 = add.i32 v0, v2
  v7 = clz.i32 v6
  v8 = icmp.uge v7, v3
  br v8, b3, b4
b3:
  ret v4
b4:
  ret v7
fn @h
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 32
  v3 = iconst.i32 99
  v4 = icmp.ult v1, v0
  br v4, b1, b2
b1:
  v5 = ctz.i32 v0
  v6 = icmp.ult v5, v2
  br v6, b3, b2
b2:
  ret v3
b3:
  ret v5
fn @l
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 31
  v3 = icmp.ne v0, v1
  br v3, b1, b2
b1:
  v4 = clz.i32 v0
  v5 = sub.i32 v2, v4
  ret v5
b2:
  call @abort() : () -> void
  unreachable
fn @n
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -1
  v2 = sub.i64 v1, v0
  ret v2
)",
    );
    let l = text_of(&a, "l");
    let n = text_of(&a, "n");
    assert(!n.contains("sub"), n.as_str());
    assert(l.contains("xor.i32") && !l.contains("sub"), l.as_str());
    let f = text_of(&a, "f");
    let g = text_of(&a, "g");
    let h = text_of(&a, "h");
    assert(count_of(&f, "icmp") == 1 && !f.contains("99"), f.as_str());
    assert(count_of(&g, "icmp") == 2, g.as_str());
    assert(count_of(&h, "icmp") == 1, h.as_str());
    let xs: [u64; 6] = [0, 1, 2, 3, 0x80000000, 0xFFFFFFFF];
    let fw: [u64; 6] = [1, 1, 31, 30, 1, 0];
    let gw: [u64; 6] = [0, 99, 31, 30, 1, 0];
    let hw: [u64; 6] = [99, 0, 1, 0, 31, 0];
    let lw: [u64; 6] = [0, 0, 1, 1, 31, 31];
    for k in 0..6usize {
        let one: [u64; 1] = [xs[k]];
        same_result(&b, &a, "f", one[0..1], fw[k]);
        same_result(&b, &a, "g", one[0..1], gw[k]);
        same_result(&b, &a, "h", one[0..1], hw[k]);
        same_result(&b, &a, "n", one[0..1], ~xs[k]);
        // 0 calls `abort`.
        if k != 0 {
            same_result(&b, &a, "l", one[0..1], lw[k]);
        }
    }
}

// A `bool` payload read only under its tag's test is 0 or 1 there alone: `Err(2)`'s payload byte is 2,
// so the read leaves its test without its bound where promotion reads it at the copy (`@copied`), where
// if-conversion moves it (`@moved`, whose slot a call takes) and where it leaves a loop (`@looped`), and
// `x ? 0 : f` stays a choice.
@test
fn a_payload_read_leaves_its_test_without_its_bound() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @peek fn global noinline
sym @copied fn global noinline
sym @moved fn global noinline
sym @looped fn global noinline
sym @drive fn global
fn @peek
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i8 0
  store v1, v0+8 align 0
  ret
fn @copied
  sig (ptr) -> i8
  slot s0 size 12 align 2
  slot s1 size 1 align 0
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = iconst.i64 12
  memcpy v1, v0, v2
  v3 = load.i8 v1 align 0 range 1
  v4 = iconst.i8 0
  v5 = icmp.ne v3, v4
  v6 = slotaddr s1
  br v5, b2, b1
b1:
  v7 = load.i8 v1+4 align 0 bool
  store v7, v6 align 0
  jmp b3
b2:
  store v4, v6 align 0
  jmp b3
b3:
  v8 = load.i8 v6 align 0
  ret v8
fn @moved
  sig (ptr) -> i8
  slot s0 size 12 align 2
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = iconst.i64 12
  memcpy v1, v0, v2
  call @peek(v1) : (ptr) -> void
  v3 = load.i8 v1 align 0 range 1
  v4 = iconst.i8 0
  v5 = icmp.ne v3, v4
  br v5, b2, b1
b1:
  v6 = load.i8 v1+4 align 0 bool
  jmp b3(v6)
b2:
  jmp b3(v4)
b3(v7: i8):
  ret v7
fn @looped
  sig (ptr, i64) -> i8
  slot s0 size 12 align 2
  slot s1 size 1 align 0
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 12
  memcpy v2, v0, v3
  call @peek(v2) : (ptr) -> void
  v4 = load.i8 v2 align 0 range 1
  v5 = iconst.i8 0
  v6 = icmp.ne v4, v5
  v7 = iconst.i64 0
  v8 = slotaddr s1
  jmp b1(v7, v5)
b1(v9: i64, v10: i8):
  v11 = icmp.ult v9, v1
  br v11, b2, b6
b2:
  br v6, b4, b3
b3:
  v12 = load.i8 v2+4 align 0 bool
  store v12, v8 align 0
  jmp b5
b4:
  store v5, v8 align 0
  jmp b5
b5:
  v13 = load.i8 v8 align 0
  v14 = or.i8 v10, v13
  v15 = iconst.i64 1
  v16 = add.i64 v9, v15
  jmp b1(v16, v14)
b6:
  ret v10
fn @drive
  sig () -> i8
  slot s0 size 12 align 2
b0:
  v0 = slotaddr s0
  v1 = iconst.i8 1
  store v1, v0 align 0
  v2 = iconst.i32 2
  store v2, v0+4 align 2
  v3 = call.i8 @copied(v0) : (ptr) -> i8
  v4 = call.i8 @moved(v0) : (ptr) -> i8
  v5 = iconst.i64 3
  v6 = call.i8 @looped(v0, v5) : (ptr, i64) -> i8
  v7 = or.i8 v3, v4
  v8 = or.i8 v7, v6
  ret v8
)",
    );
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 0);
}

// A branch whose sides reach one block through empty blocks becomes a select; a loop over the lesser of
// two lengths drops its counter's checks against each (`i <u min(a, b)` decides `i <u a`, `i >=u b`), not
// against the greater one; a side with an instruction that may trap stays a branch.
@test
fn a_minimum_becomes_a_select_whose_bound_decides_checks() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sum fn global
sym @big fn global
sym @arm fn global
fn @sum
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.ult v0, v1
  br v4, b1, b2
b1:
  jmp b3(v0)
b2:
  jmp b3(v1)
b3(v5: i64):
  jmp b4(v2, v2)
b4(v6: i64, v7: i64):
  v8 = icmp.ult v6, v5
  br v8, b5, b9
b5:
  v9 = icmp.ult v6, v0
  br v9, b6, b8
b6:
  v10 = icmp.uge v6, v1
  br v10, b8, b7
b7:
  v11 = add.i64 v7, v6
  v12 = add.i64 v6, v3
  jmp b4(v12, v11)
b8: cold
  panic "index out of bounds"
b9:
  ret v7
fn @big
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.ult v0, v1
  br v4, b1, b2
b1:
  jmp b3(v1)
b2:
  jmp b3(v0)
b3(v5: i64):
  jmp b4(v2, v2)
b4(v6: i64, v7: i64):
  v8 = icmp.ult v6, v5
  br v8, b5, b8
b5:
  v9 = icmp.ult v6, v0
  br v9, b6, b7
b6:
  v10 = add.i64 v7, v6
  v11 = add.i64 v6, v3
  jmp b4(v11, v10)
b7: cold
  panic "index out of bounds"
b8:
  ret v7
fn @arm
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = icmp.ult v0, v1
  br v3, b1, b2
b1:
  v4 = udiv.i64 v0, v1
  jmp b3(v4)
b2:
  jmp b3(v1)
b3(v5: i64):
  ret v5
)",
    );
    let s = text_of(&a, "sum");
    assert(s.contains("select.i64") && !s.contains("panic") && count_of(&s, "icmp") == 2, s.as_str());
    let short_first: []u64 = [3, 5];
    same_result(&b, &a, "sum", short_first, 3);
    let short_second: []u64 = [5, 3];
    same_result(&b, &a, "sum", short_second, 3);
    let g = text_of(&a, "big");
    assert(g.contains("select.i64") && g.contains("panic") && count_of(&g, "icmp") == 3, g.as_str());
    let equal: []u64 = [4, 4];
    same_result(&b, &a, "big", equal, 6);
    let r = text_of(&a, "arm");
    assert(!r.contains("select") && r.contains("br "), r.as_str());
    let greater: []u64 = [9, 7];
    same_result(&b, &a, "arm", greater, 7);
    let lesser: []u64 = [2, 7];
    same_result(&b, &a, "arm", lesser, 0);
}

// `y | 1` is at least 1 (`lbound`), so its test against 0 before a division folds; `y & 1` may be 0 and
// keeps its test.
@test
fn a_value_or_a_nonzero_constant_is_no_zero_divisor() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @set fn global
sym @mask fn global
fn @set
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 0
  v4 = or.i64 v1, v2
  v5 = icmp.eq v4, v3
  br v5, b1, b2
b1: cold
  panic "attempt to divide by zero"
b2:
  v6 = udiv.i64 v0, v4
  ret v6
fn @mask
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 0
  v4 = and.i64 v1, v2
  v5 = icmp.eq v4, v3
  br v5, b1, b2
b1: cold
  panic "attempt to divide by zero"
b2:
  v6 = udiv.i64 v0, v4
  ret v6
)",
    );
    let t = text_of(&a, "set");
    assert(!t.contains("panic"), t.as_str());
    let m = text_of(&a, "mask");
    assert(m.contains("panic"), m.as_str());
    let even: []u64 = [12, 4];
    same_result(&b, &a, "set", even, 2);
    same_panic(&b, &a, "mask", even);
    let odd: []u64 = [12, 3];
    same_result(&b, &a, "mask", odd, 12);
}

// The sign of `(x ^ s) & (y ^ s)` for `s = x + y`, and of `(x ^ y) & (x ^ s)` for `s = x - y`, is the
// signed overflow of `addo` and `subo`; a select by a sign of `~c` or `c` is a shift and an `xor`; a plain
// product beside the checked one on its operands is that one's value.
@test
fn signed_overflow_idioms_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sat fn global
sym @dif fn global
sym @prod fn global
fn @sat
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 2147483647
  v4 = iconst.i32 -2147483648
  v5 = add.i32 v0, v1
  v6 = xor.i32 v0, v5
  v7 = xor.i32 v5, v1
  v8 = and.i32 v6, v7
  v9 = icmp.sge v8, v2
  v10 = icmp.slt v1, v2
  v11 = select.i32 v10, v4, v3
  v12 = select.i32 v9, v5, v11
  ret v12
fn @dif
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = sub.i64 v0, v1
  v4 = xor.i64 v1, v0
  v5 = xor.i64 v0, v3
  v6 = and.i64 v4, v5
  v7 = icmp.slt v6, v2
  ret v7
fn @prod
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = mul.i64 v0, v1
  v4, v5 = mulo.u.i64 v0, v1
  v6 = select.i64 v5, v2, v3
  ret v6
)",
    );
    let s = text_of(&a, "sat");
    assert(
        s.contains("addo.s.i32") && s.contains("ashr") && !s.contains("icmp") && count_of(&s, "select") == 1,
        s.as_str(),
    );
    let d = text_of(&a, "dif");
    assert(d.contains("subo.s.i64") && !d.contains("icmp"), d.as_str());
    let p = text_of(&a, "prod");
    assert(count_of(&p, "mul") == 1, p.as_str());
    let sv: [[u64; 2]; 4] = [[3, 4], [0x7FFFFFFF, 1], [0x80000000, 0xFFFFFFFF], [0xFFFFFFFE, 1]];
    let sw: [u64; 4] = [7, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF];
    for q in 0..4 {
        let x: []u64 = [sv[q][0], sv[q][1]];
        same_result(&b, &a, "sat", x, sw[q]);
    }
    let dv: [[u64; 2]; 3] = [[5, 3], [0x8000000000000000, 1], [0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF]];
    let dw: [u64; 3] = [0, 1, 1];
    for q in 0..3 {
        let x: []u64 = [dv[q][0], dv[q][1]];
        same_result(&b, &a, "dif", x, dw[q]);
    }
    let m: []u64 = [6, 7];
    same_result(&b, &a, "prod", m, 42);
    let n: []u64 = [0x100000000, 0x100000000];
    same_result(&b, &a, "prod", n, 0);
}

// A subtraction floored at 0 (`n - a` when `a <u n`, else 0) whose `a` is at most `n` on every edge into
// its block (0, or `n` masked) is the subtraction alone (`floor_sub`): `rem` takes it either way round the
// select. `open`'s `a` comes from the caller, which may pass more than `n`: the select stays.
@test
fn subtractions_floored_at_zero_drop_a_select_a_bound_settles() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @rem fn global
sym @open fn global
fn @rem
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 -16
  v3 = and.i64 v0, v2
  v4 = iconst.i64 0
  v5 = icmp.ne v1, v4
  br v5, b1(v3), b1(v4)
b1(v6: i64):
  v7 = sub.i64 v0, v6
  v8 = icmp.ult v6, v0
  v9 = select.i64 v8, v7, v4
  v10 = icmp.uge v6, v0
  v11 = select.i64 v10, v4, v7
  v12 = add.i64 v9, v11
  ret v12
fn @open
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = sub.i64 v0, v1
  v4 = icmp.ult v1, v0
  v5 = select.i64 v4, v3, v2
  ret v5
)",
    );
    let tr = text_of(&a, "rem");
    let to = text_of(&a, "open");
    assert(!tr.contains("icmp.ult") && !tr.contains("icmp.uge"), tr.as_str());
    assert(to.contains("select"), to.as_str());
    let r1: [u64; 2] = [37, 1];
    let r0: [u64; 2] = [37, 0];
    let o1: [u64; 2] = [5, 9];
    let o2: [u64; 2] = [9, 5];
    same_result(&b, &a, "rem", r1[0..2], 10);
    same_result(&b, &a, "rem", r0[0..2], 74);
    same_result(&b, &a, "open", o1[0..2], 0);
    same_result(&b, &a, "open", o2[0..2], 4);
}

// A count read only where its operand is not 0 is `.nz`: `@guard`'s `clz`, the arm for `x != 0` of a
// select on `x == 0`; `@above`'s `ctz` of `x - 1` after `x >u 1` (a store keeps the branch); `@plain`'s
// (no test) stays, and so does `@bit`'s narrowed `ctz` of `x | 2^32` (`x` may be 0); `@wide`'s count of a
// zero extension narrows marked. The results stay.
@test
fn counts_of_operands_above_zero_are_marked() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @guard fn global noinline
sym @above fn global noinline
sym @plain fn global noinline
sym @top fn global noinline
sym @bit fn global noinline
sym @wide fn global noinline
sym @run fn global
sym @cell data global
fn @guard
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  br v2, b2, b1
b1:
  v3 = clz.i32 v0
  ret v3
b2:
  v4 = iconst.i32 99
  ret v4
fn @above
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = icmp.ule v0, v1
  br v2, b2, b1
b1:
  v3 = sub.i64 v0, v1
  v4 = ctz.i64 v3
  ret v4
b2:
  v5 = iconst.i64 77
  v6 = symaddr @cell
  store v5, v6 align 3
  ret v5
fn @plain
  sig (i32) -> i32
b0(v0: i32):
  v1 = clz.i32 v0
  ret v1
fn @wide
  sig (i32) -> i64
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  br v2, b2, b1
b1:
  v3 = zext.i64 v0
  v4 = clz.i64 v3
  ret v4
b2: unlikely
  v5 = call.i32 @plain(v0) : (i32) -> i32
  unreachable
fn @bit
  sig (i32) -> i64
b0(v0: i32):
  v1 = zext.i64 v0
  v2 = iconst.i64 4294967296
  v3 = or.i64 v1, v2
  v4 = ctz.nz.i64 v3
  ret v4
fn @top
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 31
  v3 = icmp.eq v0, v1
  br v3, b2, b1
b1:
  v4 = clz.i32 v0
  v5 = xor.i32 v4, v2
  ret v5
b2: unlikely
  v6 = call.i32 @plain(v0) : (i32) -> i32
  unreachable
fn @run
  sig () -> i64
b0:
  v0 = iconst.i32 0
  v1 = iconst.i32 4096
  v2 = iconst.i64 1
  v3 = iconst.i64 9
  v4 = call.i32 @guard(v0) : (i32) -> i32
  v5 = call.i32 @guard(v1) : (i32) -> i32
  v6 = call.i64 @above(v2) : (i64) -> i64
  v7 = call.i64 @above(v3) : (i64) -> i64
  v8 = call.i32 @plain(v0) : (i32) -> i32
  v9 = iconst.i64 1000
  v10 = zext.i64 v4
  v11 = mul.i64 v10, v9
  v12 = zext.i64 v5
  v13 = add.i64 v11, v12
  v14 = mul.i64 v13, v9
  v15 = add.i64 v14, v6
  v16 = mul.i64 v15, v9
  v17 = add.i64 v16, v7
  v18 = mul.i64 v17, v9
  v19 = zext.i64 v8
  v20 = add.i64 v18, v19
  ret v20
data @cell size 8 align 3 bytes 0000000000000000
)",
    );
    let g = text_of(&a, "guard");
    let o = text_of(&a, "above");
    let p = text_of(&a, "plain");
    assert(g.contains("clz.nz.i32"), g.as_str());
    assert(o.contains("ctz.nz.i64"), o.as_str());
    assert(!p.contains(".nz"), p.as_str());
    let q = text_of(&a, "top");
    assert(q.contains("clz.nz.i32"), q.as_str());
    let w = text_of(&a, "wide");
    assert(w.contains("clz.nz.i32"), w.as_str());
    let n = text_of(&a, "bit");
    assert(n.contains("ctz.i32") && !n.contains(".nz"), n.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "run", none, 99019077003032);
}

// `W - (x & (W - 1))` under `x & (W - 1) != 0` lies in `1..W - 1`, so its shift-bounds trap folds away;
// without the nonzero guard `W - 0 == W` still traps.
@test
fn shift_width_minus_masked_nonzero_drops_trap() {
    let (before, after) = optimized(
        M"(lir ptr 8
sym @guarded fn global
sym @unguarded fn global
fn @guarded
  sig (i64, i64, i8) -> i64
b0(v0: i64, v1: i64, v2: i8):
  v3 = iconst.i64 63
  v4 = iconst.i64 64
  v5 = iconst.i64 0
  v6 = and.i64 v1, v3
  v7 = icmp.ne v6, v5
  v8 = sub.i64 v4, v6
  v9 = icmp.uge v8, v4
  v10 = and.i8 v7, v2
  br v10, b1, b4(v5)
b1:
  br v9, b2, b3
b2: cold
  panic "shift overflow"
b3:
  v11 = lshr.i64 v0, v8
  jmp b4(v11)
b4(v12: i64):
  ret v12
fn @unguarded
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 63
  v3 = iconst.i64 64
  v4 = and.i64 v1, v2
  v5 = sub.i64 v3, v4
  v6 = icmp.uge v5, v3
  br v6, b1, b2
b1: cold
  panic "shift overflow"
b2:
  v7 = lshr.i64 v0, v5
  ret v7
)",
    );
    let g = text_of(&after, "guarded");
    assert(!g.contains("panic"), g.as_str());
    let u = text_of(&after, "unguarded");
    assert(u.contains("panic"), u.as_str());
    for n in [0u64, 1, 7, 63, 64, 65] {
        let s = n & 63;
        let want = if s != 0 {
            0xF000000000000000u64 >> 64 - s
        } else {
            0u64
        };
        let args1: [u64; 3] = [0xF000000000000000u64, n, 1u64];
        let args0: [u64; 3] = [0xF000000000000000u64, n, 0u64];
        same_result(&before, &after, "guarded", args1[0..3], want);
        same_result(&before, &after, "guarded", args0[0..3], 0u64);
    }
}

// Dominating equality (`x == 0`), complement bounds (`4 - (ls + 1)` and `4 - (ls + 2)` under `4 - (ls + 1) != 0`),
// and non-wrapping upper bounds (`ls + 3 < 4` -> `ls == 0`) fold post-unroll dead checks and `neg(0)`.
@test
fn pinned_zero_and_complement_bounds_fold_post_unroll_checks() {
    let (before, after) = optimized(
        M"(lir ptr 8
sym @neg_zero fn global
sym @complement_bounds fn global
sym @add_upper_back fn global
fn @neg_zero
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 4
  v3 = icmp.ne v0, v1
  br v3, b4(v0), b1
b1:
  v4 = neg.i64 v0
  v5 = icmp.uge v4, v2
  br v5, b4(v2), b2
b2:
  v6 = icmp.ne v4, v1
  br v6, b4(v2), b3
b3:
  v7 = iconst.i64 7
  jmp b4(v7)
b4(v8: i64):
  ret v8
fn @complement_bounds
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 256
  v2 = iconst.i64 6
  v3 = iconst.i64 1
  v4 = iconst.i64 2
  v5 = iconst.i64 4
  v6 = iconst.i64 0
  v7 = icmp.uge v0, v1
  br v7, b5(v6), b1
b1:
  v8 = lshr.i64 v0, v2
  v9 = add.i64 v8, v3
  v10 = add.i64 v8, v4
  v11 = sub.i64 v5, v9
  v12 = icmp.uge v11, v5
  br v12, b5(v5), b2
b2:
  v13 = icmp.ne v11, v6
  br v13, b3, b5(v11)
b3:
  v14 = sub.i64 v5, v10
  v15 = icmp.uge v14, v5
  br v15, b5(v5), b4
b4:
  jmp b5(v14)
b5(v16: i64):
  ret v16
fn @add_upper_back
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 256
  v2 = iconst.i64 6
  v3 = iconst.i64 3
  v4 = iconst.i64 4
  v5 = iconst.i64 0
  v6 = icmp.uge v0, v1
  br v6, b3(v5), b1
b1:
  v7 = lshr.i64 v0, v2
  v8 = add.i64 v7, v3
  v9 = icmp.uge v8, v4
  br v9, b3(v7), b2
b2:
  v10 = add.i64 v7, v4
  v11 = icmp.ult v10, v4
  v12 = zext.i64 v11
  jmp b3(v12)
b3(v13: i64):
  ret v13
)",
    );
    let nz = text_of(&after, "neg_zero");
    assert(!nz.contains("neg.") && count_of(&nz, "icmp.") == 1, nz.as_str());
    for x in [0u64, 1, 2] {
        let a: [u64; 1] = [x];
        same_result(
            &before,
            &after,
            "neg_zero",
            a[0..1],
            if x == 0 {
                7
            } else {
                x
            },
        );
    }
    let cb = text_of(&after, "complement_bounds");
    assert(count_of(&cb, "icmp.uge") == 1, cb.as_str());
    for x in [0u64, 63, 64, 128, 192, 255, 256] {
        let want = if x >= 256 {
            0u64
        } else {
            let ls = x >> 6;
            let s1 = 3 - ls;
            if s1 != 0 {
                2 - ls
            } else {
                0
            }
        };
        let a: [u64; 1] = [x];
        same_result(&before, &after, "complement_bounds", a[0..1], want);
    }
    let ab = text_of(&after, "add_upper_back");
    assert(!ab.contains("addo.") && !ab.contains("icmp.ult"), ab.as_str());
    for x in [0u64, 63, 64, 192, 255, 256] {
        let want = if x >= 256 || x >> 6 == 0 {
            0u64
        } else {
            x >> 6
        };
        let a: [u64; 1] = [x];
        same_result(&before, &after, "add_upper_back", a[0..1], want);
    }
}

// Differences and xors of values proved unequal (`!=`, `<u`, `>s`) are nonzero (`lbound`), so their
// `ctz`/`clz` counts stay below the bit width (`ubound`) and shift-bounds checks fold away; a select of
// bounded counts keeps their bound (`ubound`). When equality is not ruled out, the check stays.
@test
fn unequal_diff_and_select_counts_drop_shift_traps() {
    let (before, after) = optimized(
        M"(lir ptr 8
sym @ne_ctz fn global noinline
sym @ult_clz fn global noinline
sym @sgt_ctz fn global noinline
sym @ne_xor_clz fn global noinline
sym @min_ctz fn global noinline
sym @may_eq fn global noinline
fn @ne_ctz
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 64
  v3 = icmp.eq v0, v1
  br v3, b3, b1
b1:
  v4 = sub.i64 v1, v0
  v5 = ctz.i64 v4
  v6 = icmp.uge v5, v2
  br v6, b4, b2
b2:
  v7 = lshr.i64 v4, v5
  ret v7
b3:
  ret v0
b4: cold
  panic "shift"
fn @ult_clz
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 64
  v3 = icmp.ult v0, v1
  br v3, b1, b3
b1:
  v4 = sub.i64 v1, v0
  v5 = clz.i64 v4
  v6 = icmp.uge v5, v2
  br v6, b4, b2
b2:
  v7 = shl.i64 v4, v5
  ret v7
b3:
  ret v0
b4: cold
  panic "shift"
fn @sgt_ctz
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 64
  v3 = icmp.sgt v0, v1
  br v3, b1, b3
b1:
  v4 = sub.i64 v0, v1
  v5 = ctz.i64 v4
  v6 = icmp.uge v5, v2
  br v6, b4, b2
b2:
  v7 = lshr.i64 v4, v5
  ret v7
b3:
  ret v0
b4: cold
  panic "shift"
fn @ne_xor_clz
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 64
  v3 = icmp.ne v0, v1
  br v3, b1, b3
b1:
  v4 = xor.i64 v0, v1
  v5 = clz.i64 v4
  v6 = icmp.uge v5, v2
  br v6, b4, b2
b2:
  v7 = shl.i64 v4, v5
  ret v7
b3:
  ret v0
b4: cold
  panic "shift"
fn @min_ctz
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 64
  v4 = icmp.eq v0, v2
  br v4, b5, b1
b1:
  v5 = icmp.eq v1, v2
  br v5, b5, b2
b2:
  v6 = ctz.i64 v0
  v7 = ctz.i64 v1
  v8 = icmp.ult v6, v7
  v9 = select.i64 v8, v6, v7
  v10 = icmp.uge v9, v3
  br v10, b4, b3
b3:
  v11 = shl.i64 v0, v9
  ret v11
b4: cold
  panic "shift"
b5:
  ret v2
fn @may_eq
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 64
  v3 = sub.i64 v0, v1
  v4 = ctz.i64 v3
  v5 = icmp.uge v4, v2
  br v5, b2, b1
b1:
  v6 = lshr.i64 v3, v4
  ret v6
b2: cold
  panic "shift"
)",
    );
    for name in ["ne_ctz", "ult_clz", "sgt_ctz", "ne_xor_clz", "min_ctz"] {
        let t = text_of(&after, name);
        assert(!t.contains("panic"), t.as_str());
    }
    let me = text_of(&after, "may_eq");
    assert(me.contains("panic"), me.as_str());
    same_result(&before, &after, "ne_ctz", [12, 20], 1);
    same_result(&before, &after, "ne_ctz", [20, 12], 0x1FFFFFFFFFFFFFFF);
    same_result(&before, &after, "ult_clz", [4, 20], 0x8000000000000000);
    // Negative signed inputs: -2 >s -10, difference is 8, 8 >> 3 == 1.
    same_result(&before, &after, "sgt_ctz", [(-2i64) as u64, (-10i64) as u64], 1);
    same_result(&before, &after, "ne_xor_clz", [0x10, 0x18], 0x8000000000000000);
    same_result(&before, &after, "min_ctz", [48, 24], 48 << 3);
    same_result(&before, &after, "may_eq", [12, 4], 1);
}

// `nonnull` folds null checks on `symaddr`, `inbounds` `ptradd` of a nonnull base, `ptr.n`
// (`SIG_NONNULL`) call results, and `select` of two nonnull arms; `umax_of` consumes `Body.ranges`.
@test
fn nonnull_and_param_range_fold_checks() {
    let lir = M"(lir ptr 8
sym @g data global
sym @ref_ret fn global ext
sym @f fn global noinline
sym @rng fn global noinline
data @g size 8 align 3
fn @f
  sig (i8, i64) -> i8
b0(v0: i8, v1: i64):
  v2 = symaddr @g
  v3 = ptradd v2, v1 * 1 inbounds
  v4 = call.ptr @ref_ret() : () -> ptr.n
  v5 = select.ptr v0, v3, v4
  v6 = iconst.ptr 0
  v7 = icmp.ne v5, v6
  ret v7
fn @rng
  sig (i8) -> i8
  range p0 u 0 3
b0(v0: i8):
  v1 = iconst.i8 10
  v2 = icmp.ult v0, v1
  ret v2
)";
    let (_, after) = optimized(lir);
    let tf = text_of(&after, "f");
    assert(!tf.contains("icmp.ne"), tf.as_str());
    let tr = text_of(&after, "rng");
    assert(!tr.contains("icmp.ult"), tr.as_str());
}

// Proved `Body.rels` entry relations (`k1 <u k2`) seed `Opt` GVN so redundant comparisons fold to constants,
// and `RET_RANGE_PARAM` in `Body.ranges` feeds `BodySum` (`RET_RANGE`) for callers.
@test
fn prover_entry_rels_and_ret_range_fold_in_lir_opt() {
    let lir = M"(lir ptr 8
sym @bounded fn local noinline
sym @caller fn global
fn @bounded
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  v3 = iconst.i64 99
  ret v3
fn @caller
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = call.i64 @bounded(v0, v1) : (i64, i64) -> i64
  v3 = iconst.i64 100
  v4 = icmp.slt v2, v3
  ret v4
)";
    let mut err = String::new();
    let mut pk = lparse::parse(lir, &mut err).unwrap();
    let s_b = pk.find_symbol("bounded");
    let bd = pk.syms[s_b as usize].def as usize;
    // Seed `v0 <u v1` (`REL_LT`, unsigned) and proved `ensures` return range `[0, 50]` on `bounded`.
    pk.bodies.index_mut(bd).rels.push(0u64 << 36 | 1u64 << 12 | REL_LT);
    pk.bodies.index_mut(bd).ranges.push(RET_RANGE_PARAM << 1 | 1u64);
    pk.bodies.index_mut(bd).ranges.push(0u64);
    pk.bodies.index_mut(bd).ranges.push(50u64);
    let sealed = Vector::<bool>::new();
    lrun::optimize(
        &mut pk,
        &sealed,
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
            jobs: 1,
        },
    );
    // `bounded`'s `icmp.ult v0, v1` folds to true, leaving one block returning v0.
    let b_after = &pk.bodies[pk.syms[s_b as usize].def as usize];
    assert_eq(b_after.blocks.len(), 1);
    // `caller`'s `v2 <s 100` folds to constant 1 using `bounded`'s proved `RET_RANGE_PARAM` `[0, 50]`.
    let s_c = pk.find_symbol("caller");
    let c_after = &pk.bodies[pk.syms[s_c as usize].def as usize];
    let mut has_icmp = false;
    for i in 0..c_after.insts.len() {
        if c_after.insts[i].op == O_ICMP {
            has_icmp = true;
        }
    }
    assert(!has_icmp, "proved return range [0, 50] folds caller's `< 100` comparison");
}

// Helper for overflow-check elimination tests: counts remaining O_ADDO/O_SUBO/O_MULO in `sym_name`.
const fn count_checked_ops(pk: &Package, sym_name: str) usize {
    let s = pk.find_symbol(sym_name);
    let b = &pk.bodies[pk.syms[s as usize].def as usize];
    let mut n: usize = 0;
    for i in 0..b.insts.len() {
        let op = b.insts[i].op;
        if op == O_ADDO || op == O_SUBO || op == O_MULO {
            n += 1;
        }
    }
    return n;
}

fn opt_lir_no_loops(lir: str) Package {
    let mut err = String::new();
    let mut pk = lparse::parse(lir, &mut err).unwrap();
    let sealed = Vector::<bool>::new();
    lrun::optimize(
        &mut pk,
        &sealed,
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
            jobs: 1,
        },
    );
    return pk;
}

// Rule 1: unsigned `subo` eliminates when `a >=u b` is proved by `lbound`, `rel`, transitive `note_le`,
// structural monotone ops (`&`, `%u`, `>>u`), or equality; unproved subtractions keep `subo`.
@test
fn overflow_elim_unsigned_subo() {
    let lir = M"(lir ptr 8
sym @sub_gt_zero fn global
sym @sub_ge fn global
sym @sub_lt fn global
sym @sub_chain fn global
sym @sub_rem fn global
sym @sub_eq fn global
sym @sub_unproved fn global
sym @sub_unsafe_zero fn global
fn @sub_gt_zero
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.ugt v0, v1
  br v2, b1, b3
b1:
  v3 = iconst.i64 1
  v4, v5 = subo.u.i64 v0, v3
  br v5, b2, b4
b2: cold
  panic "attempt to subtract with overflow"
b3:
  ret v1
b4:
  ret v4
fn @sub_ge
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.uge v0, v1
  br v2, b1, b3
b1:
  v3, v4 = subo.u.i64 v0, v1
  br v4, b2, b4
b2: cold
  panic "attempt to subtract with overflow"
b3:
  v5 = iconst.i64 0
  ret v5
b4:
  ret v3
fn @sub_lt
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  br v2, b1, b3
b1:
  v3, v4 = subo.u.i64 v1, v0
  br v4, b2, b4
b2: cold
  panic "attempt to subtract with overflow"
b3:
  v5 = iconst.i64 0
  ret v5
b4:
  ret v3
fn @sub_chain
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = icmp.ule v0, v1
  br v3, b1, b4
b1:
  v4 = icmp.ule v1, v2
  br v4, b2, b4
b2:
  v5, v6 = subo.u.i64 v2, v0
  br v6, b3, b5
b3: cold
  panic "attempt to subtract with overflow"
b4:
  v7 = iconst.i64 0
  ret v7
b5:
  ret v5
fn @sub_rem
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 4
  v2 = urem.i64 v0, v1
  v3, v4 = subo.u.i64 v0, v2
  br v4, b1, b2
b1: cold
  panic "attempt to subtract with overflow"
b2:
  ret v3
fn @sub_eq
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.eq v0, v1
  br v2, b1, b3
b1:
  v3, v4 = subo.u.i64 v0, v1
  br v4, b2, b4
b2: cold
  panic "attempt to subtract with overflow"
b3:
  ret v0
b4:
  ret v3
fn @sub_unproved
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2, v3 = subo.u.i64 v0, v1
  br v3, b1, b2
b1: cold
  panic "attempt to subtract with overflow"
b2:
  ret v2
fn @sub_unsafe_zero
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  br v2, b1, b3
b1:
  v3 = iconst.i64 1
  v4, v5 = subo.u.i64 v0, v3
  br v5, b2, b4
b2: cold
  panic "attempt to subtract with overflow"
b3:
  ret v0
b4:
  ret v4
)";
    let pk = opt_lir_no_loops(lir);
    assert_eq(count_checked_ops(&pk, "sub_gt_zero"), 0);
    assert_eq(count_checked_ops(&pk, "sub_ge"), 0);
    assert_eq(count_checked_ops(&pk, "sub_lt"), 0);
    assert_eq(count_checked_ops(&pk, "sub_chain"), 0);
    assert_eq(count_checked_ops(&pk, "sub_rem"), 0);
    assert_eq(count_checked_ops(&pk, "sub_eq"), 0);
    assert_eq(count_checked_ops(&pk, "sub_unproved"), 1);
    assert_eq(count_checked_ops(&pk, "sub_unsafe_zero"), 1);
}

// Rule 2: signed `addo` / `subo` / `mulo` eliminate via `srange` in `i128` and strict `<s` bounds,
// while ranges that can exceed `[tmin, tmax]` keep their checks.
@test
fn overflow_elim_signed_ranges() {
    let lir = M"(lir ptr 8
sym @signed_bounded fn global
sym @signed_nonneg_sub fn global
sym @signed_lt_inc_dec fn global
sym @signed_le_keeps fn global
sym @signed_i8_overflow_keeps fn global
sym @signed_min_neg1_keeps fn global
fn @signed_bounded
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 -1000
  v3 = iconst.i64 1000
  v4 = icmp.sge v0, v2
  br v4, b1, b7
b1:
  v5 = icmp.sle v0, v3
  br v5, b2, b7
b2:
  v6 = icmp.sge v1, v2
  br v6, b3, b7
b3:
  v7 = icmp.sle v1, v3
  br v7, b4, b7
b4:
  v8, v9 = addo.s.i64 v0, v1
  br v9, b8, b5
b5:
  v10, v11 = subo.s.i64 v8, v1
  br v11, b8, b6
b6:
  v12, v13 = mulo.s.i64 v10, v1
  br v13, b8, b9
b7:
  v14 = iconst.i64 0
  ret v14
b8: cold
  panic "attempt to add with overflow"
b9:
  ret v12
fn @signed_nonneg_sub
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.sge v0, v2
  br v3, b1, b4
b1:
  v4 = icmp.sge v1, v2
  br v4, b2, b4
b2:
  v5, v6 = subo.s.i64 v0, v1
  br v6, b3, b5
b3: cold
  panic "attempt to subtract with overflow"
b4:
  ret v2
b5:
  ret v5
fn @signed_lt_inc_dec
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.slt v0, v1
  br v2, b1, b4
b1:
  v3 = iconst.i64 1
  v4, v5 = addo.s.i64 v0, v3
  br v5, b3, b2
b2:
  v6, v7 = subo.s.i64 v1, v3
  br v7, b3, b5
b3: cold
  panic "attempt to add with overflow"
b4:
  ret v0
b5:
  v8 = xor.i64 v4, v6
  ret v8
fn @signed_le_keeps
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.sle v0, v1
  br v2, b1, b3
b1:
  v3 = iconst.i64 1
  v4, v5 = addo.s.i64 v0, v3
  br v5, b2, b4
b2: cold
  panic "attempt to add with overflow"
b3:
  ret v0
b4:
  ret v4
fn @signed_i8_overflow_keeps
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = iconst.i8 0
  v3 = iconst.i8 100
  v4 = icmp.sge v0, v2
  br v4, b1, b5
b1:
  v5 = icmp.sle v0, v3
  br v5, b2, b5
b2:
  v6 = icmp.sge v1, v2
  br v6, b3, b5
b3:
  v7 = icmp.sle v1, v3
  br v7, b4, b5
b4:
  v8, v9 = addo.s.i8 v0, v1
  br v9, b6, b7
b5:
  ret v2
b6: cold
  panic "attempt to add with overflow"
b7:
  ret v8
fn @signed_min_neg1_keeps
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.sle v0, v1
  br v2, b1, b3
b1:
  v3 = iconst.i64 -1
  v4, v5 = mulo.s.i64 v0, v3
  br v5, b2, b4
b2: cold
  panic "attempt to multiply with overflow"
b3:
  ret v0
b4:
  ret v4
)";
    let pk = opt_lir_no_loops(lir);
    assert_eq(count_checked_ops(&pk, "signed_bounded"), 0);
    assert_eq(count_checked_ops(&pk, "signed_nonneg_sub"), 0);
    assert_eq(count_checked_ops(&pk, "signed_lt_inc_dec"), 0);
    assert_eq(count_checked_ops(&pk, "signed_le_keeps"), 1);
    assert_eq(count_checked_ops(&pk, "signed_i8_overflow_keeps"), 1);
    assert_eq(count_checked_ops(&pk, "signed_min_neg1_keeps"), 1);
}

// Rule 3: loop counter steps (`i + 1` under `<u`, `<s`, `!=` from 0; `i - 1` under `>u 0` / `>s lo`)
// lose their overflow checks; `<=u n` keeps its check because `n` can be `u64::MAX`.
@test
fn overflow_elim_loop_counters() {
    let lir = M"(lir ptr 8
sym @loop_ult fn global
sym @loop_slt fn global
sym @loop_ne_from_zero fn global
sym @loop_down_u fn global
sym @loop_down_s fn global
sym @loop_ule_keeps fn global
fn @loop_ult
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.ult v3, v0
  br v5, b2, b4
b2:
  v6 = xor.i64 v4, v3
  v7, v8 = addo.u.i64 v3, v2
  br v8, b3, b1(v7, v6)
b3: cold
  panic "attempt to add with overflow"
b4:
  ret v4
fn @loop_slt
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.slt v3, v0
  br v5, b2, b4
b2:
  v6 = xor.i64 v4, v3
  v7, v8 = addo.s.i64 v3, v2
  br v8, b3, b1(v7, v6)
b3: cold
  panic "attempt to add with overflow"
b4:
  ret v4
fn @loop_ne_from_zero
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.ne v3, v0
  br v5, b2, b4
b2:
  v6 = xor.i64 v4, v3
  v7, v8 = addo.u.i64 v3, v2
  br v8, b3, b1(v7, v6)
b3: cold
  panic "attempt to add with overflow"
b4:
  ret v4
fn @loop_down_u
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v0, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.ugt v3, v1
  br v5, b2, b4
b2:
  v6 = xor.i64 v4, v3
  v7, v8 = subo.u.i64 v3, v2
  br v8, b3, b1(v7, v6)
b3: cold
  panic "attempt to subtract with overflow"
b4:
  ret v4
fn @loop_down_s
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v0, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.sgt v4, v1
  br v6, b2, b4
b2:
  v7 = xor.i64 v5, v4
  v8, v9 = subo.s.i64 v4, v3
  br v9, b3, b1(v8, v7)
b3: cold
  panic "attempt to subtract with overflow"
b4:
  ret v5
fn @loop_ule_keeps
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.ule v3, v0
  br v5, b2, b4
b2:
  v6 = xor.i64 v4, v3
  v7, v8 = addo.u.i64 v3, v2
  br v8, b3, b1(v7, v6)
b3: cold
  panic "attempt to add with overflow"
b4:
  ret v4
)";
    let pk = opt_lir_no_loops(lir);
    assert_eq(count_checked_ops(&pk, "loop_ult"), 0);
    assert_eq(count_checked_ops(&pk, "loop_slt"), 0);
    assert_eq(count_checked_ops(&pk, "loop_ne_from_zero"), 0);
    assert_eq(count_checked_ops(&pk, "loop_down_u"), 0);
    assert_eq(count_checked_ops(&pk, "loop_down_s"), 0);
    assert_eq(count_checked_ops(&pk, "loop_ule_keeps"), 1);
}

// Rule 4: bit-mask, extension, shift, rem, div and select bounds prove safe arithmetic overflow-free,
// while masks/shifts that can still overflow keep their checks.
@test
fn overflow_elim_bitmask_ext_shift_bounds() {
    let lir = M"(lir ptr 8
sym @zext_u32_add fn global
sym @zext_u16_mul fn global
sym @sext_i32_ops fn global
sym @and_mask_add fn global
sym @lshr_u_s_add fn global
sym @ashr_s_add fn global
sym @urem_udiv_sel fn global
sym @and_high_bit_keeps fn global
sym @lshr1_signed_keeps fn global
fn @zext_u32_add
  sig (i32, i32) -> i64
b0(v0: i32, v1: i32):
  v2 = zext.i64 v0
  v3 = zext.i64 v1
  v4, v5 = addo.u.i64 v2, v3
  br v5, b1, b2
b1: cold
  panic "attempt to add with overflow"
b2:
  v6, v7 = addo.s.i64 v2, v3
  br v7, b1, b3
b3:
  v8 = xor.i64 v4, v6
  ret v8
fn @zext_u16_mul
  sig (i16, i16) -> i64
b0(v0: i16, v1: i16):
  v2 = zext.i64 v0
  v3 = zext.i64 v1
  v4, v5 = mulo.u.i64 v2, v3
  br v5, b1, b2
b1: cold
  panic "attempt to multiply with overflow"
b2:
  v6, v7 = mulo.s.i64 v2, v3
  br v7, b1, b3
b3:
  v8 = xor.i64 v4, v6
  ret v8
fn @sext_i32_ops
  sig (i32, i32) -> i64
b0(v0: i32, v1: i32):
  v2 = sext.i64 v0
  v3 = sext.i64 v1
  v4, v5 = addo.s.i64 v2, v3
  br v5, b1, b2
b1: cold
  panic "attempt to add with overflow"
b2:
  v6, v7 = subo.s.i64 v2, v3
  br v7, b1, b3
b3:
  v8, v9 = mulo.s.i64 v2, v3
  br v9, b1, b4
b4:
  v10 = xor.i64 v4, v6
  v11 = xor.i64 v10, v8
  ret v11
fn @and_mask_add
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 65535
  v3 = and.i64 v0, v2
  v4 = and.i64 v1, v2
  v5, v6 = addo.u.i64 v3, v4
  br v6, b1, b2
b1: cold
  panic "attempt to add with overflow"
b2:
  v7, v8 = addo.s.i64 v3, v4
  br v8, b1, b3
b3:
  v9 = xor.i64 v5, v7
  ret v9
fn @lshr_u_s_add
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = lshr.i64 v0, v2
  v4 = lshr.i64 v1, v2
  v5, v6 = addo.u.i64 v3, v4
  br v6, b1, b2
b1: cold
  panic "attempt to add with overflow"
b2:
  v7 = iconst.i64 2
  v8 = lshr.i64 v0, v7
  v9 = lshr.i64 v1, v7
  v10, v11 = addo.s.i64 v8, v9
  br v11, b1, b3
b3:
  v12 = xor.i64 v5, v10
  ret v12
fn @ashr_s_add
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = ashr.i64 v0, v2
  v4 = ashr.i64 v1, v2
  v5, v6 = addo.s.i64 v3, v4
  br v6, b1, b2
b1: cold
  panic "attempt to add with overflow"
b2:
  ret v5
fn @urem_udiv_sel
  sig (i8, i64, i64) -> i64
b0(v0: i8, v1: i64, v2: i64):
  v3 = iconst.i64 1000
  v4 = urem.i64 v1, v3
  v5 = iconst.i64 2
  v6 = udiv.i64 v2, v5
  v7, v8 = addo.u.i64 v4, v6
  br v8, b1, b2
b1: cold
  panic "attempt to add with overflow"
b2:
  v9 = select.i64 v0, v4, v3
  v10, v11 = addo.s.i64 v9, v3
  br v11, b1, b3
b3:
  v12 = xor.i64 v7, v10
  ret v12
fn @and_high_bit_keeps
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 -2147483648
  v3 = and.i32 v0, v2
  v4 = and.i32 v1, v2
  v5, v6 = addo.u.i32 v3, v4
  br v6, b1, b2
b1: cold
  panic "attempt to add with overflow"
b2:
  ret v5
fn @lshr1_signed_keeps
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = lshr.i64 v0, v2
  v4 = lshr.i64 v1, v2
  v5, v6 = addo.s.i64 v3, v4
  br v6, b1, b2
b1: cold
  panic "attempt to add with overflow"
b2:
  ret v5
)";
    let pk = opt_lir_no_loops(lir);
    assert_eq(count_checked_ops(&pk, "zext_u32_add"), 0);
    assert_eq(count_checked_ops(&pk, "zext_u16_mul"), 0);
    assert_eq(count_checked_ops(&pk, "sext_i32_ops"), 0);
    assert_eq(count_checked_ops(&pk, "and_mask_add"), 0);
    assert_eq(count_checked_ops(&pk, "lshr_u_s_add"), 0);
    assert_eq(count_checked_ops(&pk, "ashr_s_add"), 0);
    assert_eq(count_checked_ops(&pk, "urem_udiv_sel"), 0);
    assert_eq(count_checked_ops(&pk, "and_high_bit_keeps"), 1);
    assert_eq(count_checked_ops(&pk, "lshr1_signed_keeps"), 1);
}

// Regression tests for JoinFact.z0 soundness (`join(0, i <u cap)` when `cap == 0`), wrap-around
// `edge_bound`/`edge_below`, `ptradd.inbounds` null simplification, reflexive equality threading,
// `masked_eq_cmp`, and nested `O_AND` `bit_set` merging.
@test
fn join_zero_soundness_and_opt_folds() {
    let lir = M"(lir ptr 8
sym @join_zero_cap fn global
sym @wrap_select_bound fn global
sym @ptradd_inbounds_null fn global
sym @masked_eq_fold fn global
sym @bit_set_and_merge fn global
sym @scoped_loop_body fn global
sym @scoped_loop_run fn global noinline
sym @scoped_loop_drive fn global
fn @join_zero_cap
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.ne v1, v2
  br v4, b1(v2, v2), b4
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = add.i64 v5, v3
  v9 = add.i64 v6, v3
  v10 = icmp.ult v8, v0
  br v10, b1(v8, v9), b3
b3:
  ret v6
b4:
  ret v2
fn @wrap_select_bound
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.eq v0, v2
  br v4, b5, b1
b1:
  v5 = sub.i64 v0, v3
  v6 = and.i64 v1, v5
  jmp b2(v6, v0)
b2(v7: i64, v8: i64):
  v9 = icmp.ult v7, v0
  br v9, b3, b6
b3:
  v10 = add.i64 v7, v3
  v11 = icmp.uge v10, v0
  v12 = select.i64 v11, v2, v10
  v13 = sub.i64 v8, v3
  v14 = icmp.ne v13, v2
  br v14, b2(v12, v13), b4
b4:
  ret v12
b5:
  ret v2
b6:
  panic "oob"
fn @ptradd_inbounds_null
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i64 16
  v3 = iconst.i64 7
  v4 = iconst.i64 9
  v5 = iconst.ptr 0
  v6 = icmp.eq v0, v5
  br v6, b2, b1
b1:
  v7 = ptradd v0, v2 * 1 inbounds
  v8 = ptrtoint.i64 v7
  v9 = icmp.eq v8, v1
  br v9, b2, b3
b2:
  ret v3
b3:
  ret v4
fn @masked_eq_fold
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = iconst.i8 1
  v3 = and.i8 v0, v2
  v4 = and.i8 v1, v2
  v5 = icmp.ne v3, v4
  ret v5
fn @bit_set_and_merge
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 4
  v3 = iconst.i64 2
  v4 = icmp.uge v0, v1
  v5 = icmp.ule v0, v2
  v6 = and.i8 v4, v5
  v7 = icmp.ne v0, v3
  v8 = and.i8 v6, v7
  ret v8
fn @scoped_loop_body
  sig (ptr, i64) -> void
  ref p0 24 noalias
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 8
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  store v2, v0+16 align 3
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = load.i64 v0+16 align 3
  v8 = add.i64 v7, v2
  store v8, v0+16 align 3
  v9 = add.i64 v5, v4
  jmp b1(v9)
b3:
  ret
fn @scoped_loop_run
  sig (ptr, i64) -> void
  ref p0 24 noalias
b0(v0: ptr, v1: i64):
  call @scoped_loop_body(v0, v1) : (ptr, i64) -> void
  ret
fn @scoped_loop_drive
  sig (i64) -> i64
  slot s0 size 24 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  store v2, v1 align 3
  store v2, v1+8 align 3
  store v2, v1+16 align 3
  call @scoped_loop_run(v1, v0) : (ptr, i64) -> void
  v3 = load.i64 v1+16 align 3
  ret v3
)";
    let (before, after) = optimized(lir);
    verified(&after);
    // JoinFact.z0 soundness: `cap == 0` must return 0, not treat `0 <u 0` as true.
    let z_args: []u64 = [0, 1];
    same_result(&before, &after, "join_zero_cap", z_args, 0);
    let nz_args: []u64 = [4, 1];
    same_result(&before, &after, "join_zero_cap", nz_args, 3);
    // Wrap-around select eliminates the redundant `i <u cap` panic check.
    let wt = text_of(&after, "wrap_select_bound");
    assert(!wt.as_str().contains("panic"), wt.as_str());
    let w_args: []u64 = [8, 11];
    same_result(&before, &after, "wrap_select_bound", w_args, 3);
    // `ptradd.inbounds` null check simplifies to base null check and folds after dominating `v0 != 0`.
    let pt = text_of(&after, "ptradd_inbounds_null");
    assert(!pt.as_str().contains("ptradd"), pt.as_str());
    let p0: []u64 = [0];
    same_result(&before, &after, "ptradd_inbounds_null", p0, 7);
    let p1: []u64 = [64];
    same_result(&before, &after, "ptradd_inbounds_null", p1, 9);
    // `masked_eq_fold`: `(x & 1) != (y & 1)` -> `((x ^ y) & 1) != 0`.
    let mt = text_of(&after, "masked_eq_fold");
    assert(mt.as_str().contains("xor.i8"), mt.as_str());
    for pair in [(0u64, 0u64, 0u64), (0, 1, 1), (2, 3, 1), (3, 5, 0)] {
        let a: []u64 = [pair.0, pair.1];
        same_result(&before, &after, "masked_eq_fold", a, pair.2);
    }
    // `bit_set_and_merge`: `(x >= 1 && x <= 4) && x != 2` preserves exact membership.
    for pair in [(0u64, 0u64), (1, 1), (2, 0), (3, 1), (4, 1), (5, 0)] {
        let a: []u64 = [pair.0];
        same_result(&before, &after, "bit_set_and_merge", a, pair.1);
    }
    // `loop_carry` must respect scope alias classes when inlined body stores to a field inside a loop.
    let sl3: []u64 = [3];
    same_result(&before, &after, "scoped_loop_drive", sl3, 32);
}

@test
fn signed_and_unsigned_checked_range_and_sub_self_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sadd fn global
sym @smul fn global
sym @usub fn global
sym @subself fn global
fn @sadd
  sig (i16, i16) -> i32
b0(v0: i16, v1: i16):
  v2 = sext.i32 v0
  v3 = sext.i32 v1
  v4, v5 = addo.s.i32 v2, v3
  br v5, b1, b2
b1:
  panic "overflow"
b2:
  ret v4
fn @smul
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 255
  v3 = and.i32 v0, v2
  v4 = and.i32 v1, v2
  v5, v6 = mulo.s.i32 v3, v4
  br v6, b1, b2
b1:
  panic "overflow"
b2:
  ret v5
fn @usub
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 100
  v3 = iconst.i32 50
  v4 = icmp.uge v0, v2
  br v4, b1, b4
b1:
  v5 = icmp.ule v1, v3
  br v5, b2, b4
b2:
  v6, v7 = subo.u.i32 v0, v1
  br v7, b3, b5
b3:
  panic "overflow"
b4:
  v8 = iconst.i32 0
  ret v8
b5:
  ret v6
fn @subself
  sig (i64) -> i64
b0(v0: i64):
  v1, v2 = subo.s.i64 v0, v0
  br v2, b1, b2
b1:
  panic "overflow"
b2:
  ret v1
)",
    );
    for name in ["sadd", "smul", "usub", "subself"] {
        let t = text_of(&a, name);
        assert(!t.contains("panic") && !t.contains("addo") && !t.contains("mulo") && !t.contains("subo"), t.as_str());
    }
    let a1: [u64; 2] = [0x8000, 0x8000];
    same_result(&b, &a, "sadd", a1, 0xFFFF0000);
    let a2: [u64; 2] = [0x123456FF, 0x765432FF];
    same_result(&b, &a, "smul", a2, 255 * 255);
    let a3: [u64; 2] = [120, 45];
    same_result(&b, &a, "usub", a3, 75);
    let a4: [u64; 1] = [0x8000000000000000];
    same_result(&b, &a, "subself", a4, 0);
}

// Gap 2: `common_true` must not merge two overflow flag branches (`VFLAG`) with `or` into one branch.
@test
fn common_true_preserves_separate_overflow_flag_branches() {
    let lir = M"(lir ptr 8
sym @trap fn global ext
sym @checked_pair fn global
fn @checked_pair
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3, v4 = addo.u.i32 v0, v1
  br v4, b2, b1
b1:
  v5, v6 = addo.u.i32 v3, v2
  br v6, b2, b3
b2: unlikely
  call @trap() : () -> void
  unreachable
b3:
  ret v5
)";
    let (before, after) = optimized(lir);
    verified(&after);
    let tf = text_of(&after, "checked_pair");
    assert(!tf.contains("or.i8"), tf.as_str());
    let a0: []u64 = [10, 20, 30];
    same_result(&before, &after, "checked_pair", a0, 60);
}

// Gap 8: `frozen` propagates read-only pointers through non-entry block parameters (enabling LICM
// across writes to a disjoint buffer), and `j - 1 <u j` folds under a `j >= 1` loop bound.
@test
fn frozen_block_param_and_sub_range_fold() {
    let lir = M"(lir ptr 8
sym @trap fn global ext
sym @hoist_and_fold fn global
fn @hoist_and_fold
  sig (ptr, ptr, ptr, i64, i64) -> i64
  ref p0 8 readonly
  ref p1 8 readonly
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64, v4: i64):
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = icmp.eq v3, v5
  br v7, b1, b2
b1:
  store v6, v2 align 3
  jmp b3(v0)
b2:
  store v5, v2 align 3
  jmp b3(v1)
b3(v8: ptr):
  jmp b4(v6, v5)
b4(v9: i64, v10: i64):
  v11 = load.i64 v8 align 3
  v12 = icmp.ult v9, v4
  br v12, b5, b8(v10)
b5:
  v13 = sub.i64 v9, v6
  v14 = icmp.ult v13, v4
  br v14, b6, b7
b6:
  v15 = ptradd v2, v9 * 8
  store v11, v15 align 3
  v16 = add.i64 v10, v11
  v17 = add.i64 v9, v6
  jmp b4(v17, v16)
b7: unlikely
  call @trap() : () -> void
  unreachable
b8(v18: i64):
  ret v18
)";
    let after = optimized_only(lir);
    verified(&after);
    let tf = text_of(&after, "hoist_and_fold");
    assert(!tf.contains("@trap"), tf.as_str());
    // `load.i64 v8` must be hoisted into preheader `b3` (before loop header `b4`, not in loop latch `b5`).
    let bf = body_of(&after, "hoist_and_fold");
    let mut load_blk: u32 = NONE;
    let mut loop_store_blk: u32 = NONE;
    for k in 0..bf.blocks.len() {
        let bk = bf.blocks[k];
        let mut back_edge = false;
        let term = bf.insts[(bk.start + bk.len - 1) as usize];
        for e in 0..edge_count(term) {
            if bf.edge_target(edge_of(bf, term, e)) <= k as u32 {
                back_edge = true;
            }
        }
        for i in bk.start..bk.start + bk.len {
            if bf.insts[i as usize].op == O_LOAD {
                load_blk = k as u32;
            }
            if back_edge && bf.insts[i as usize].op == O_STORE {
                loop_store_blk = k as u32;
            }
        }
    }
    assert(load_blk != NONE && loop_store_blk != NONE && load_blk < loop_store_blk, tf.as_str());
}

// Associative unsigned `addo.u` tail-recursion elimination converts one branch of `fib(n-1) + fib(n-2)`
// into a loop while preserving overflow traps; signed `addo.s` is not rewritten because reordering
// signed additions can change whether an intermediate sum overflows.
@test
fn gap1_associative_addo_tre() {
    let lir = M"(lir ptr 8
sym @fib_u fn global noinline
sym @fib_s fn global noinline
fn @fib_u
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 2
  v2 = icmp.ult v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  v3 = iconst.i32 1
  v4 = sub.i32 v0, v3
  v5 = call.i32 @fib_u(v4) : (i32) -> i32
  v6 = sub.i32 v0, v1
  v7 = call.i32 @fib_u(v6) : (i32) -> i32
  v8, v9 = addo.u.i32 v5, v7
  br v9, b4, b3
b3:
  ret v8
b4: cold
  panic "overflow"
fn @fib_s
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 2
  v2 = icmp.slt v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  v3 = iconst.i32 1
  v4 = sub.i32 v0, v3
  v5 = call.i32 @fib_s(v4) : (i32) -> i32
  v6 = sub.i32 v0, v1
  v7 = call.i32 @fib_s(v6) : (i32) -> i32
  v8, v9 = addo.s.i32 v5, v7
  br v9, b4, b3
b3:
  ret v8
b4: cold
  panic "overflow"
)";
    let mut err = String::new();
    let before = lparse::parse(lir, &mut err).unwrap();
    let mut after = lparse::parse(lir, &mut err).unwrap();
    after.tail = true;
    let none = Vector::<bool>::new();
    let no_lu = lu::Budgets {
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
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: no_lu });
    verified(&after);
    let tu = text_of(&after, "fib_u");
    let ts = text_of(&after, "fib_s");
    assert(count_of(&tu, "call.i32 @fib_u") == 1, tu.as_str());
    assert(count_of(&ts, "call.i32 @fib_s") == 2, ts.as_str());
    let wants: []u64 = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55];
    for i in 0..wants.len() {
        let a: []u64 = [i as u64];
        same_result(&before, &after, "fib_u", a, wants[i]);
        same_result(&before, &after, "fib_s", a, wants[i]);
    }
}

// A branch that decides `x == c` lets `order_decided` fold dominated `icmp.eq`/`icmp.ne` on `x` and `c`.
@test
fn gap5b_order_decided_known_eq() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  v3 = icmp.ne v0, v1
  v4 = iconst.i32 10
  v5 = iconst.i32 20
  v6 = select.i32 v3, v4, v5
  ret v6
b2:
  v7 = icmp.eq v0, v1
  v8 = iconst.i32 30
  v9 = iconst.i32 40
  v10 = select.i32 v7, v8, v9
  ret v10
)";
    let (before, after) = optimized(lir);
    verified(&after);
    let tf = text_of(&after, "f");
    assert(count_of(&tf, "icmp.") == 1, tf.as_str());
    let a0: []u64 = [0];
    let a1: []u64 = [7];
    same_result(&before, &after, "f", a0, 20);
    same_result(&before, &after, "f", a1, 40);
}

@test
fn bounded_addo_eliminates_overflow_via_caller_range_and_inlined_loop() {
    let lir = M"(lir ptr 8
sym @sum_u8 fn local
sym @drive fn global
fn @sum_u8
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  jmp b1(v2, v3)
b1(v4: i64, v5: i32):
  v6 = icmp.ult v4, v1
  br v6, b2, b4
b2:
  v7 = ptradd v0, v4 * 1
  v8 = load.i8 v7 align 1
  v9 = zext.i32 v8
  v10, v11 = addo.u.i32 v5, v9
  br v11, b3, b5
b3: cold
  panic "overflow"
b4:
  ret v5
b5:
  v12 = iconst.i64 1
  v13 = add.i64 v4, v12
  jmp b1(v13, v10)
fn @drive
  sig (ptr, i64) -> i32
  range p1 u 0 1000
b0(v0: ptr, v1: i64):
  v2 = call.i32 @sum_u8(v0, v1) : (ptr, i64) -> i32
  ret v2
)";
    let (_, after) = optimized_loops(
        lir,
        0,
        false,
        lu::Budgets {
            peel: 0,
            partial: 2,
            version: 0,
            version_checks: 0,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 1,
        },
    );
    verified(&after);
    let td = text_of(&after, "drive");
    // Caller range `v1 <= 1000` + `zext.i32(load.i8) <= 255` proves `1000 * 255 <= u32::MAX`,
    // eliminating `addo.u.i32` and the overflow panic inside the inlined loop.
    assert(!td.contains("addo"), td.as_str());
    assert(!td.contains("panic"), td.as_str());
}
